#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 -O certificate.py example_certificate.json
python3 -O check_round9.py
python3 -O check_round8.py
python3 check_boundaries.py
python3 reference_solver.py
python3 check_geometry.py
python3 -O check_large_graph.py
