//! The MCP endpoints. Lookups read the index; `check` and `check_bilinear` call Lean.

use std::sync::{Arc, Mutex};
use std::time::SystemTime;

use rmcp::handler::server::{router::tool::ToolRouter, wrapper::Parameters};
use rmcp::model::{CallToolResult, ContentBlock, Implementation, ServerCapabilities, ServerConfig};
use rmcp::{ErrorData as McpError, ServerHandler, tool, tool_handler, tool_router};
use schemars::JsonSchema;
use serde::Deserialize;
use serde_json::Value;

use crate::check;
use crate::coverage;
use crate::graph::Graph;
use crate::index::{self, Index, Paths};
use crate::picture;

const INSTRUCTIONS: &str = "A library of Lean 4 + mathlib theorems: matrix multiplication \
(the exponent ω, Strassen, Bini, Schönhage ω < 2.55, I/O lower bounds, floating-point error \
bounds, fast Kronecker transforms) and analytic number theory (the Riemann zeta function, its \
functional equation, Chebyshev bounds and Newman's route to the prime number theorem, the \
Bost–Connes operator relations, the primorial tower, rigorous quadrature). \
Each declaration records its place in the theory graph: the theory it inhabits, the classes it \
assumes, and the mathlib concepts it mentions. Use search/statement/depends to find results and their exact \
Lean statements; use check to have the Lean kernel verify new proofs against the library. Trust \
only labels: 'kernel-checked' means Lean accepted it with the standard axioms only; 'evidence' is \
a computation, not a proof.";

/// The loaded index, reloaded whenever index.json changes on disk.
struct Loaded {
    mtime: Option<SystemTime>,
    index: Option<Arc<Index>>,
}

#[derive(Clone)]
pub struct TdServer {
    paths: Paths,
    loaded: Arc<Mutex<Loaded>>,
    tool_router: ToolRouter<Self>,
}

fn ok(v: Value) -> Result<CallToolResult, McpError> {
    Ok(CallToolResult::structured(v))
}

fn fail(e: impl std::fmt::Display) -> Result<CallToolResult, McpError> {
    Ok(CallToolResult::error(vec![ContentBlock::text(e.to_string())]))
}

impl TdServer {
    pub fn new(paths: Paths) -> Self {
        TdServer {
            paths,
            loaded: Arc::new(Mutex::new(Loaded { mtime: None, index: None })),
            tool_router: Self::tool_router(),
        }
    }

    fn index(&self) -> anyhow::Result<Arc<Index>> {
        let mtime = std::fs::metadata(&self.paths.index).and_then(|m| m.modified()).ok();
        let mut l = self.loaded.lock().unwrap();
        if l.index.is_none() || l.mtime != mtime {
            l.index = Some(Arc::new(Index::load(&self.paths.index)?));
            l.mtime = mtime;
        }
        Ok(l.index.clone().unwrap())
    }
}

#[derive(Deserialize, JsonSchema)]
pub struct SearchArgs {
    /// Words to look for in declaration names, docstrings and Lean types.
    query: String,
    /// Optional filter: "theorem", "def" or "inductive".
    kind: Option<String>,
    /// Maximum number of results (default 10).
    limit: Option<usize>,
}

#[derive(Deserialize, JsonSchema)]
pub struct StatementArgs {
    /// Full name or a unique suffix, e.g. "omega_lt_schonhage".
    name: String,
    /// Include the Lean source (default true).
    with_source: Option<bool>,
}

#[derive(Deserialize, JsonSchema)]
pub struct DependsArgs {
    /// Full name or a unique suffix.
    name: String,
    /// "uses" (what it is built on, default) or "used_by" (what builds on it).
    direction: Option<String>,
    /// Number of hops (default 1).
    depth: Option<usize>,
}

#[derive(Deserialize, JsonSchema)]
pub struct CheckArgs {
    /// Lean 4 code. Without `import` lines all library modules are imported; names are fully
    /// qualified (e.g. TDLean.Omega.omega) unless opened.
    code: String,
    /// Seconds to wait for Lean (default 900).
    timeout: Option<u64>,
}

#[derive(Deserialize, JsonSchema)]
pub struct BilinearArgs {
    /// Rows of A.
    n: usize,
    /// Columns of A = rows of B.
    m: usize,
    /// Columns of B.
    p: usize,
    /// U[t][i][j]: product t's coefficient on A[i][j]. The rank r is len(U).
    #[serde(rename = "U")]
    u: Vec<Vec<Vec<i64>>>,
    /// V[t][j][l]: product t's coefficient on B[j][l].
    #[serde(rename = "V")]
    v: Vec<Vec<Vec<i64>>>,
    /// W[t][a][b]: product t's contribution to C[a][b].
    #[serde(rename = "W")]
    w: Vec<Vec<Vec<i64>>>,
    /// Generate and kernel-check a Lean certificate (default true).
    lean: Option<bool>,
}

#[derive(Deserialize, JsonSchema)]
pub struct LadderArgs {
    /// "omega", "io", "float" or "fourier" (default "omega").
    key: Option<String>,
}

#[derive(Deserialize, JsonSchema)]
pub struct TheoriesArgs {
    /// Include every theory in the extends-closure, not just those the library assumes,
    /// instantiates or defines (default false).
    all: Option<bool>,
}

#[derive(Deserialize, JsonSchema)]
pub struct TheoryArgs {
    /// A structure or class: full name or last components, e.g. "Field", "Omega.Alg".
    name: String,
    /// Maximum results listed under holds_for_every_model (default 20).
    limit: Option<usize>,
}

#[derive(Deserialize, JsonSchema)]
pub struct ConnectArgs {
    /// A theory, declaration or mathlib concept (full name or unique suffix).
    from: String,
    /// A theory, declaration or mathlib concept.
    to: String,
    /// Ignore proof dependencies (`uses`); connect only through structure (default false).
    structural_only: Option<bool>,
}

#[derive(Deserialize, JsonSchema)]
pub struct NeighborhoodArgs {
    /// A theory, declaration or mathlib concept.
    name: String,
    /// Hops (default 1).
    depth: Option<usize>,
    /// Edges followed from any one node, structural ones first (default 25).
    per_node: Option<usize>,
    /// Only these edge kinds: extends, instance, equiv, hom, operation, translation,
    /// construction, from, assumes, mentions, uses (default all).
    edges: Option<Vec<String>>,
}

#[derive(Deserialize, JsonSchema)]
pub struct CoverageArgs {
    /// A Coq directory, e.g. "number-theory", for per-file detail (missing results, Lean
    /// counterparts); omit for the per-directory summary.
    dir: Option<String>,
}

#[derive(Deserialize, JsonSchema)]
pub struct FrontierArgs {
    /// A Coq directory, e.g. "spectral-theory".
    dir: String,
    /// Maximum files listed (default 30).
    limit: Option<usize>,
}

#[tool_router]
impl TdServer {
    #[tool(description = "What to port next: the Coq files under dir that are not yet complete \
        in Lean but whose repository imports all are (or are retired), most-imported first, with \
        counts of complete / ready / blocked files. Complete = every result has a proved Lean \
        counterpart (ORACLE link; pending statements do not count).")]
    async fn frontier(&self, Parameters(a): Parameters<FrontierArgs>) -> Result<CallToolResult, McpError> {
        match self.index().and_then(|ix| coverage::frontier(&self.paths, &ix, &a.dir, a.limit.unwrap_or(30))) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "Migration coverage: which Coq results have a Lean counterpart, read \
        from the ORACLE links in the Lean sources. Without dir: per-directory totals. With dir: \
        per file, the results covered (with the Lean declarations), pending (stated in Lean but \
        not yet proved) and missing. Covered means a proved counterpart exists; its statement \
        and trust label say exactly what is proved.")]
    async fn coverage(&self, Parameters(a): Parameters<CoverageArgs>) -> Result<CallToolResult, McpError> {
        match self.index().and_then(|ix| coverage::coverage(&self.paths, &ix, a.dir.as_deref().unwrap_or(""))) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "The map of theories (structures and classes): ours, and the mathlib \
        ones the library assumes or instantiates. For each: what it extends, number of models \
        (declarations inhabiting it), results assuming it, and results holding for every model \
        (including those inherited from what it extends).")]
    async fn theories(&self, Parameters(a): Parameters<TheoriesArgs>) -> Result<CallToolResult, McpError> {
        match self.index() {
            Ok(ix) => ok(Graph::new(&ix).theories(a.all.unwrap_or(false))),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "One theory (structure/class): fields, what it extends (and all \
        ancestors), what extends it, its models grouped by role (instance, equiv, hom, \
        operation, translation, construction), the results that hold for every model -- \
        those assuming it or anything it extends, e.g. every CommRing result holds for every \
        Field -- and the theories below it with results only for those models.")]
    async fn theory(&self, Parameters(a): Parameters<TheoryArgs>) -> Result<CallToolResult, McpError> {
        match self.index().and_then(|ix| Graph::new(&ix).theory_info(&a.name, a.limit.unwrap_or(20))) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "How two things connect: the cheapest path between two theories, \
        declarations or mathlib concepts through extends, instance/equiv/hom/operation/\
        translation/construction, assumes, mentions and uses edges (either direction). \
        Passing through hubs like Real costs more, so the path favours specific mathematics. \
        Returns the path, each step's edge, and a Mermaid diagram.")]
    async fn connect(&self, Parameters(a): Parameters<ConnectArgs>) -> Result<CallToolResult, McpError> {
        match self.index().and_then(|ix| Graph::new(&ix).connect(&a.from, &a.to, a.structural_only.unwrap_or(false))) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "The theory graph around one node (theory, declaration or mathlib \
        concept) up to a number of hops: nodes with their kind, labelled edges, and a Mermaid \
        diagram. Hubs are capped (per_node), structural edges first; filter by edge kind.")]
    async fn neighborhood(&self, Parameters(a): Parameters<NeighborhoodArgs>) -> Result<CallToolResult, McpError> {
        let labels = a.edges.unwrap_or_default();
        match self.index().and_then(|ix| Graph::new(&ix).neighborhood(&a.name, a.depth.unwrap_or(1),
                                                                     a.per_node.unwrap_or(25), &labels)) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "Find declarations by words in their name, docstring or Lean type. \
        Returns name, kind, Lean type, trust label, file, line and the docstring's first paragraph.")]
    async fn search(&self, Parameters(a): Parameters<SearchArgs>) -> Result<CallToolResult, McpError> {
        match self.index() {
            Ok(ix) => ok(ix.search(&a.query, a.kind.as_deref(), a.limit.unwrap_or(10))),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "The full record of one declaration: exact Lean type, docstring, module, \
        file:line, the axioms it depends on, trust label, direct dependencies (uses) and dependents \
        (used_by), and optionally its Lean source.")]
    async fn statement(&self, Parameters(a): Parameters<StatementArgs>) -> Result<CallToolResult, McpError> {
        match self.index().and_then(|ix| ix.statement(&self.paths.root, &a.name, a.with_source.unwrap_or(true))) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "Walk the dependency graph from a declaration: down to what it uses, or \
        up to what uses it. Returns one layer of declarations per hop.")]
    async fn depends(&self, Parameters(a): Parameters<DependsArgs>) -> Result<CallToolResult, McpError> {
        let dir = a.direction.unwrap_or_else(|| "uses".into());
        match self.index().and_then(|ix| ix.depends(&a.name, &dir, a.depth.unwrap_or(1))) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "Compile Lean 4 code against the library and report what the kernel \
        accepted: status (ok/error/timeout/refused), Lean's messages, and for every declaration \
        the code adds its axioms and trust label. 'kernel-checked' = accepted using only propext, \
        Classical.choice, Quot.sound; sorry, native_decide and new axioms are reported, never \
        hidden. #eval/run_*/IO are refused. A check takes ~20 s or more.")]
    async fn check(&self, Parameters(a): Parameters<CheckArgs>) -> Result<CallToolResult, McpError> {
        let ix = match self.index() {
            Ok(ix) => ix,
            Err(e) => return fail(e),
        };
        ok(check::check(&self.paths, &ix.modules, &a.code, a.timeout.unwrap_or(900), false).await)
    }

    #[tool(description = "Verify a bilinear matrix multiplication scheme of rank r = len(U) for an \
        n×m times m×p product: product t is (Σ U[t][i][j]·A[i][j])·(Σ V[t][j][l]·B[j][l]) and \
        C[a][b] = Σ_t W[t][a][b]·product_t, integer coefficients. The Brent equations are checked \
        first (failures listed); if they hold, a Lean certificate proving cand.apply A B = A * B \
        over every ring is generated and kernel-checked, and returned.")]
    async fn check_bilinear(&self, Parameters(a): Parameters<BilinearArgs>) -> Result<CallToolResult, McpError> {
        match check::check_bilinear(&self.paths, a.n, a.m, a.p, &a.u, &a.v, &a.w,
                                    a.lean.unwrap_or(true), 900).await {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "A curated ladder of headline results as a dependency graph (edges \
        computed from the Lean environment), with open rungs marked. Returns the rungs with trust \
        labels, the edges, and a Mermaid diagram.")]
    async fn ladder(&self, Parameters(a): Parameters<LadderArgs>) -> Result<CallToolResult, McpError> {
        let key = a.key.unwrap_or_else(|| "omega".into());
        match self.index().and_then(|ix| picture::ladder(&ix, &self.paths, &key)) {
            Ok(v) => ok(v),
            Err(e) => fail(e),
        }
    }

    #[tool(description = "Re-extract the index from the compiled Lean library (after new modules \
        are built). Takes about a minute.")]
    async fn rebuild_index(&self) -> Result<CallToolResult, McpError> {
        let paths = self.paths.clone();
        match tokio::task::spawn_blocking(move || index::build(&paths, &[])).await {
            Ok(Ok(s)) => Ok(CallToolResult::success(vec![ContentBlock::text(s)])),
            Ok(Err(e)) => fail(e),
            Err(e) => fail(e),
        }
    }
}

#[tool_handler(router = self.tool_router)]
impl ServerHandler for TdServer {
    fn get_info(&self) -> ServerConfig {
        ServerConfig::new(ServerCapabilities::builder().enable_tools().build())
            .with_server_info(Implementation::new("td-theory", env!("CARGO_PKG_VERSION")))
            .with_instructions(INSTRUCTIONS)
    }
}
