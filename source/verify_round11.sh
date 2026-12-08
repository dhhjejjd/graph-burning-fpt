#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 -O certificate.py example_certificate.json
python3 -O certificate.py wide_certificate.json
python3 -O check_round11.py
python3 reference_solver.py
python3 check_geometry.py
