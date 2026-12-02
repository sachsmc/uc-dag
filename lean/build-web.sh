#!/usr/bin/env bash
# Builds the website (Verso literate book + doc-gen4 API reference) into _site/.
# Needs Lean (via elan) and Node.js 18 or later. Preview: node scripts/serve-web.mjs
set -euo pipefail
cd "$(dirname "$0")"

# The build scripts (scripts/build-web.mjs, scripts/check-web.mjs) use Node 18+ syntax
# (optional chaining `?.`, String.prototype.replaceAll, Array.prototype.at), so check the
# Node version up front and fail with a readable message instead of a bare SyntaxError.
if ! command -v node >/dev/null 2>&1; then
  echo "build-web.sh: error: Node.js 18 or later is required, but 'node' was not found on PATH." >&2
  exit 1
fi
node_version="$(node --version 2>/dev/null || echo unknown)"
node_major="${node_version#v}"
node_major="${node_major%%.*}"
case "$node_major" in
  ''|*[!0-9]*)
    echo "build-web.sh: error: could not parse the Node.js major version from '$node_version' (need 18 or later)." >&2
    exit 1
    ;;
esac
if [ "$node_major" -lt 18 ]; then
  echo "build-web.sh: error: Node.js 18 or later is required, but found $node_version ($(command -v node))." >&2
  echo "             Install Node 18+ (for example \`nvm install 20\`) and put it on PATH, then retry." >&2
  exit 1
fi

exec node scripts/build-web.mjs "$@"
