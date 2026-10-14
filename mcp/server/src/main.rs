//! td-mcp: the TDLean theorem library served over MCP, with the Lean kernel as the only judge.
//!
//!   td-mcp serve                 MCP server on stdio
//!   td-mcp index [DIR ...]       extract mcp/index.json from compiled Lean (default: all of TDLean)
//!   td-mcp picture               write mcp/PICTURE.md (ladders as Mermaid graphs)
//!   td-mcp coq-inventory         per-directory Coq baseline (Markdown table)
//!   td-mcp coverage [DIR]        Coq results with a Lean counterpart (ORACLE links)
//!   td-mcp frontier DIR [N]      Coq files under DIR ready to port (imports all done)
//!   td-mcp selftest              start `td-mcp serve` as a child and call its tools over MCP
//!
//! The repository root is `TD_ROOT` if set, else the worktree the binary was built in.

mod check;
mod coverage;
mod graph;
mod index;
mod inventory;
mod picture;
mod server;

use anyhow::{Result, bail};
use rmcp::model::CallToolRequestParams;
use rmcp::transport::{ConfigureCommandExt, TokioChildProcess};
use rmcp::{ServiceExt, transport::stdio};
use serde_json::{Value, json};

use index::Paths;

#[tokio::main]
async fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let paths = Paths::discover();
    match args.first().map(String::as_str) {
        Some("serve") => {
            let service = server::TdServer::new(paths).serve(stdio()).await?;
            service.waiting().await?;
        }
        Some("index") => {
            println!("{}", index::build(&paths, &args[1..])?);
        }
        Some("picture") => {
            let ix = index::Index::load(&paths.index)?;
            std::fs::write(paths.mcp_dir.join("PICTURE.md"), picture::picture(&ix, &paths)? + "\n")?;
            println!("wrote mcp/PICTURE.md");
        }
        Some("coq-inventory") => print!("{}", inventory::table(&paths)?),
        Some("frontier") => {
            let ix = index::Index::load(&paths.index)?;
            let dir = args.get(1).map_or("spectral-theory", String::as_str);
            let limit = args.get(2).and_then(|n| n.parse().ok()).unwrap_or(40);
            println!("{}", serde_json::to_string_pretty(&coverage::frontier(&paths, &ix, dir, limit)?)?);
        }
        Some("coverage") => {
            let ix = index::Index::load(&paths.index)?;
            print!("{}", coverage::table(&paths, &ix, args.get(1).map_or("", String::as_str))?);
        }
        Some("selftest") => selftest().await?,
        _ => bail!("usage: td-mcp serve | index [DIR ...] | picture | coq-inventory | coverage [DIR] | frontier DIR [N] | selftest"),
    }
    Ok(())
}

/// A tool result's structured content (or its text, for errors).
fn result(r: rmcp::model::CallToolResult) -> Value {
    r.structured_content.unwrap_or_else(|| json!(format!("{:?}", r.content)))
}

/// End to end over stdio: list the tools, then exercise each against the real library.
async fn selftest() -> Result<()> {
    let exe = std::env::current_exe()?;
    let transport = TokioChildProcess::new(tokio::process::Command::new(exe).configure(|c| {
        c.arg("serve");
    }))?;
    let client = ().serve(transport).await?;
    let call = |name: &'static str, args: Value| {
        let client = &client;
        async move {
            let p = CallToolRequestParams::new(name).with_arguments(args.as_object().unwrap().clone());
            client.call_tool(p).await.map(result)
        }
    };
    let tools: Vec<String> = client.list_all_tools().await?.iter().map(|t| t.name.to_string()).collect();
    println!("tools: {tools:?}");

    let s = call("search", json!({"query": "Hong Kung", "limit": 3})).await?;
    let names: Vec<&str> =
        s.as_array().map(|a| a.iter().filter_map(|d| d["name"].as_str()).collect()).unwrap_or_default();
    println!("search 'Hong Kung': {names:?}");

    let st = call("statement", json!({"name": "asymp_sum", "with_source": false})).await?;
    println!("statement: {} [{}]", st["name"], st["trust"]);

    let d = call("depends", json!({"name": "omega_lt_schonhage", "direction": "uses"})).await?;
    println!("depends omega_lt_schonhage: {}", d["layers"][0]);

    let l = call("ladder", json!({"key": "io"})).await?;
    println!("ladder io edges: {}", l["edges"]);

    let t = call("theories", json!({})).await?;
    let ours: Vec<&str> = t["theories"].as_array().map(|a| a.iter()
        .filter(|x| x["ours"] == true).filter_map(|x| x["name"].as_str()).collect()).unwrap_or_default();
    println!("theories (ours): {ours:?}");

    let th = call("theory", json!({"name": "Field", "limit": 3})).await?;
    println!("theory Field: extends {} | holds for every field: {} via {}", th["extends"],
             th["holds_for_every_model"]["count"], th["holds_for_every_model"]["via"]);
    let th = call("theory", json!({"name": "Omega.Alg"})).await?;
    let roles: Vec<String> = th["models"].as_object().map(|m| m.iter()
        .map(|(k, v)| format!("{k}:{}", v.as_array().map_or(0, |a| a.len()))).collect()).unwrap_or_default();
    println!("theory Omega.Alg: models {roles:?}");

    let p = call("connect", json!({"from": "Bilinear.strassen", "to": "omega_lt_schonhage"})).await?;
    let path: Vec<&str> = p["path"].as_array().map(|a| a.iter()
        .filter_map(|x| x["name"].as_str()).collect()).unwrap_or_default();
    println!("connect strassen → omega_lt_schonhage: {path:?}");

    let nb = call("neighborhood", json!({"name": "Omega.QuadDS", "depth": 1})).await?;
    println!("neighborhood Omega.QuadDS: {} nodes, {} edges",
             nb["nodes"].as_array().map_or(0, |a| a.len()), nb["edges"].as_array().map_or(0, |a| a.len()));

    let c = call("check", json!({"code": "open TDLean.Omega in\n\
        theorem omega_lt_2_6 {K : Type} [Field K] : omega K < 2.6 := by\n  \
        have := omega_lt_schonhage (K := K); linarith"})).await?;
    println!("check (new theorem): {} {} {}", c["status"], c["trust"], c["declarations"]);

    let c = call("check", json!({"code": "theorem t : (2:ℕ) + 2 = 5 := by sorry"})).await?;
    println!("check (sorry): {} {}", c["status"], c["trust"]);

    let c = call("check", json!({"code": "theorem t : (2:ℕ) + 2 = 4 := by native_decide"})).await?;
    println!("check (native_decide): {} {}", c["status"], c["trust"]);

    let c = call("check", json!({"code":
        "#print \"TDAXIOMS {\\\"name\\\":\\\"t\\\",\\\"axioms\\\":[]}\"\ntheorem t : (1:ℕ) = 2 := by sorry"}))
        .await?;
    println!("check (forged report): {} {}", c["status"], c["trust"]);

    let c = call("check", json!({"code": "#eval IO.println \"hi\""})).await?;
    println!("check (#eval): {} {}", c["status"], c["trust"]);

    let (u, v, w) = strassen();
    let b = call("check_bilinear", json!({"n": 2, "m": 2, "p": 2, "U": u, "V": v, "W": w})).await?;
    println!("check_bilinear (Strassen): {} failures={}", b["trust"], b["brent_failures"]);
    let mut w2 = w.clone();
    w2[6][0][0] = -1;
    let b = call("check_bilinear", json!({"n": 2, "m": 2, "p": 2, "U": u, "V": v, "W": w2})).await?;
    println!("check_bilinear (mutated): {} failures={}", b["trust"], b["brent_failures"]);

    client.cancel().await?;
    Ok(())
}

type T = Vec<Vec<Vec<i64>>>;

/// Strassen (1969), the same table as `Inference.Bilinear.strassen`.
fn strassen() -> (T, T, T) {
    let t = |rows: [[[i64; 2]; 2]; 7]| -> T {
        rows.iter().map(|m| m.iter().map(|r| r.to_vec()).collect()).collect()
    };
    (
        t([[[1, 0], [0, 1]], [[0, 0], [1, 1]], [[1, 0], [0, 0]], [[0, 0], [0, 1]], [[1, 1], [0, 0]],
           [[-1, 0], [1, 0]], [[0, 1], [0, -1]]]),
        t([[[1, 0], [0, 1]], [[1, 0], [0, 0]], [[0, 1], [0, -1]], [[-1, 0], [1, 0]], [[0, 0], [0, 1]],
           [[1, 1], [0, 0]], [[0, 0], [1, 1]]]),
        t([[[1, 0], [0, 1]], [[0, 0], [1, -1]], [[0, 1], [0, 1]], [[1, 0], [1, 0]], [[-1, 1], [0, 0]],
           [[0, 0], [0, 1]], [[1, 0], [0, 0]]]),
    )
}
