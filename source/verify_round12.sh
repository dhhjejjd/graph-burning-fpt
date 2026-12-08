#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 -O check_round12.py
python3 -O check_round11.py
python3 -O -c 'import json,compact_cover; compact_cover.verify(json.load(open("compact_example.json")))'
