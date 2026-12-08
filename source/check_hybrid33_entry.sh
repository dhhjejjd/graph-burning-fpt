#!/usr/bin/env bash
set -euo pipefail
python3 -O "$2/check_hybrid33.py" "$1/HybridCli.lean" "$2"
