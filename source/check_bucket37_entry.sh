#!/usr/bin/env bash
set -euo pipefail
tmp="$1" here="$2"
python3 -O "$here/check_bucket37.py" "$tmp/HybridCli.lean" "$here"
