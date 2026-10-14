# /// script
# requires-python = ">=3.10"
# dependencies = ["mcp>=2,<3"]
# ///
"""End-to-end test: start td_server.py over stdio, list the tools, call a few.

Run:  uv run mcp/selftest.py     (needs mcp/index.json: python3 mcp/build_index.py)
"""
import asyncio
import json
from pathlib import Path

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

SERVER = str(Path(__file__).resolve().parent / "td_server.py")


async def main():
    params = StdioServerParameters(command="uv", args=["run", "--quiet", SERVER])
    async with stdio_client(params) as (r, w):
        async with ClientSession(r, w) as s:
            await s.initialize()
            tools = await s.list_tools()
            print("tools:", [t.name for t in tools.tools])
            res = await s.call_tool("search", {"query": "Hong Kung", "limit": 3})
            print("search:", [json.loads(c.text)["name"] for c in res.content])
            res = await s.call_tool("statement", {"name": "asymp_sum", "with_source": False})
            d = json.loads(res.content[0].text)
            print("statement:", d["name"], d["trust"], d["type"][:90])
            res = await s.call_tool("ladder", {"key": "io"})
            print("ladder io edges:", json.loads(res.content[0].text)["edges"])
            res = await s.call_tool("check", {"code":
                "open TDLean.Omega in\n"
                "theorem omega_lt_2_6 {K : Type} [Field K] : omega K < 2.6 := by\n"
                "  have := omega_lt_schonhage (K := K); linarith"})
            d = json.loads(res.content[0].text)
            print("check:", d["status"], d["trust"], d["declarations"], d["messages"][:200])


asyncio.run(main())
