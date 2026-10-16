#!/bin/bash
# The daily newsletter: facts → editor agent → build.
#   kb/tools/daily.sh [YYYY-MM-DD]
# Needs an up-to-date mcp/index.json (lake build TDLean && td-mcp index) and Anthropic credentials
# (ANTHROPIC_API_KEY, or an `ant auth login` profile) for the editor. If the editor fails, the
# issue is still built from the computed sections.
set -euo pipefail
cd "$(dirname "$0")/../.."
DATE="${1:-$(date -u +%F)}"
node kb/tools/progress.mjs --date="$DATE"
node kb/tools/editor.ts --date="$DATE" || echo "editor: no editorial for $DATE; building the computed issue" >&2
node kb/tools/build.mjs --date="$DATE"
