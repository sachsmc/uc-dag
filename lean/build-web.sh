#!/usr/bin/env bash
# Builds the website (Verso literate book + doc-gen4 API reference) into _site/.
# Needs Lean (via elan) and Node.js 18 or later. Preview: node scripts/serve-web.mjs
set -euo pipefail
cd "$(dirname "$0")"
exec node scripts/build-web.mjs "$@"
