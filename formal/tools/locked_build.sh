#!/usr/bin/env bash
# Serialize Lake builds in this checkout.
#
# Multiple agent sessions share formal/.lake. Two concurrent `lake build`
# invocations can compile the same module into the same olean/ilean paths and
# both waste CPU. Serialize them with an advisory lock instead.
#
# Usage: tools/locked_build.sh [lake build arguments...]
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake
exec flock -w 3600 .lake/build.lock lake build "$@"
