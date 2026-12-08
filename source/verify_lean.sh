#!/usr/bin/env bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
if [ "$#" -ne 1 ]; then echo "Pass a Mathlib Lake project" >&2; exit 2; fi
if [ -n "${BURNING_BUILD_DIR:-}" ]; then
  mkdir -p -- "$BURNING_BUILD_DIR"
  tmp="$(cd "$BURNING_BUILD_DIR" && pwd)"
  if [ -n "$(ls -A "$tmp")" ]; then
    echo "BURNING_BUILD_DIR must be empty" >&2; exit 2
  fi
else
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' EXIT
fi
cp "$here"/*.lean "$tmp/"
python3 "$here/make_fixtures.py" "$tmp/fixtures"
cd "$1"
export LEAN_PATH="$tmp"
for name in BurningSemantics CorridorRecovery RecordRecovery CheckedHugeExample ReplayCore ShortestRoutes ExpandedShortest PointDistance ReplayCheck ExactSpan ReplayComplete SemanticComplete MarkerContact ReplayJson JsonComplete NormalForm CorridorCapacity NormalFormIff CapacityEncoding Round7Arithmetic GlobalBudget MirrorArithmetic LinearBudget CompactArithmetic BatchArithmetic FirstFitReplay OrdinaryPacking OddStreams BatchFit BatchRuns BatchCount RunCenters ReserveRequests BinaryRefill ReserveLayout ReserveExec RefillExec BinLedger ExactOddPartition ExactExec Round6Theorem OddExec LargeGapBridge MixedCapacity DartCycle DartSections DartCorridors OrientedCorridors CollapseIso BurnTransport FiniteCorridors CorridorCounts CorridorLengthCount ComponentMarks OriginalGraphBurning LeafExtremal StarPacking HighDegreeBound MaxLeafCorridors LeafBoundary CapacityList CapacityPolicy MinimumPolicy AdaptiveCapacity CapacitySlots IntegerCapacity AffineCapacity LinearSlotClauses AffineGraphBridge OriginalAffine ProfileGuards AffineSplit CapacityAudit SymbolicAffine LinearFormula SymbolicGeometry SymbolicLayoutCore SymbolicLayout SymbolicInteger SymbolicBranch SlotLayout LayoutFormula AllocationFormula EmitSystems SparseSystems OriginalSparse SparseSmoke GuardedFormula ExpressionCircuit BoxedBranch CompactLayout CompactEmit CompactSize ColumnModel CompactIO CompactCli CompactSmoke SizeSeparation ModelDecode DecodedGeometry PayloadPlan ModelCli HistoryEngine HistoryCheck ArcEngine CorridorHistory HistoryIO HistoryCliIO ListCoverPlan ModelHistory SingleTail GrowModel HistoryWire ModelGroupAssembly TailArithmetic TailRecovery TailLedger MultiModel OddExecSmoke MultiTailSmoke OddChecked CompactOdd CompactCutoff CompactOddSize CompactOddCheck CompactOddCli CompactOddVerifyCli RunGraphPlan RunPointCover RunTailModel RunModelIO RunPlanCheck RunPlanWire RunEndToEnd RunModelCli OddGuardSmoke OwnerView OwnerCli HistoryCli HistorySmoke NamedTransport NamedIO NamedFallback NamedCliIO ReachExec DartExec RankedCollapse ExecCollapse NamedAuto AutoCounts NamedAutoText NamedBudget StandardBurning NamedCli RefuteCore RefuteGraph RefuteWire RefuteBox RefuteComplete RefuteBoxIO RefuteCli RefuteSearch RefutePropagation RefuteTighten RefuteLedger RefutePresolve RefuteFixpoint RefuteBranch RefuteBranchComplete RefutePropSmoke RefuteDecide RefuteOptimize RefuteOutput RefuteCodec RefuteExactCli RefuteOptimalNumber RefuteDepth NamedRunPlan CompactOptimal CompactOptimalWire CompactOptimalBisect CompactOptimalCli BallVolume WeightedVolume WeightedStrict ConnectedVolume FractionalVolume PairVolume NamedVolume HybridOptimal HybridWire HybridBisect CachedPair PairCosts FastPair PairOptimal ThreeDecide TinyDecide BoundedSearch BoundedCosts ResidualPrune ResidualMemo ResidualAudit PrunedRaw ResidualFuel LimitedRaw FuelThreshold AdaptiveSearch AdaptiveOptimal AdaptiveCosts BoundedCover WideAdaptive WideCosts CappedWide FuelExhaustion CompactMemo CompactMemoSpace CompactWork CompactBounds CompactRaw CompactCap CompactCapExact CompactCapMonotone CompactCapRange CompactCapRaw CompactPayload CompactAudit MemoryWide BucketIndex BucketSearch BucketBridge BucketSpace BucketTrace BucketWork BucketRaw ThinCorridor ThinLayout ThinLeaf ThinLeafQuot ThinLeafNative ThinOriginal ThinAudit ThinColumns ThinAllocation ThinGeometry ThinMatrix ThinRecovery ThinLedger ThinGroup ThinReplay ThinNamed ThinAccount ThinRawExact ThinConservation ThinRawBounds ThinStage ThinWire ThinCli HybridCli AdaptiveModelSmoke ThinRuns ThinRunIO ThinRunWire ThinRunRaw ThinRunSize ThinRunClosure ThinSparseWire ThinRunCli FiniteBand BandDP BandCounts BandTail BandSchedule BandOffers BandGraph BandRaw BandOfferILP BandPackingILP BandCompiler BandEnd BandBounds BandSmoke LeafSwap LeafLocal LeafLinear LeafBandClosure BandBranchLower MediumExact ThreeBandPacking FastBandEnd FastBandExec FastBandCount FastBandSmoke BandRecover MediumRecover FastRunLedger FastRunPhases FastRunBuild FastRunOrder FastRunPlacement FastRunGeometry FastRunProjection FastRunWire FastRunSize FastRunOutputSize FastRunSmoke FastRunCli GraphBurningVerified; do
  output="$(lake env lean -j 1 --root="$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean")"
  printf '%s\n' "$output"
  if grep -Eq "sorryAx|declaration uses .sorry." <<< "$output"; then exit 1; fi
done
lake env lean -j 1 --run "$tmp/ReplayCli.lean" "$here/round12_compact_example.json"
lake env lean -j 1 --run "$tmp/ReplaySuite.lean" "$tmp/fixtures/manifest.txt"
python3 "$here/check_distances.py" "$tmp/DistanceCli.lean" "$tmp"
lake env lean -j 1 --run "$tmp/SparseSmoke.lean"
lake env lean -j 1 --run "$tmp/CompactSmoke.lean"
lake env lean -j 1 --run "$tmp/CompactCli.lean" check "$here/compact_example_graph.json" "$here/compact_example_model.json"
lake env lean -j 1 --run "$tmp/CompactCli.lean" check "$here/compact_example_graph.json" "$here/compact_example_z3_model.json"
lake env lean -j 1 --run "$tmp/ModelCli.lean" "$here/compact_example_graph.json" "$here/compact_example_model.json"
bash "$here/check_history_io.sh" "$tmp" "$here"
lake env lean -j 1 --run "$tmp/OddExecSmoke.lean"
lake env lean -j 1 --run "$tmp/MultiTailSmoke.lean"
bash "$here/check_tail_io.sh" "$tmp" "$here"
lake env lean -j 1 --run "$tmp/CompactOddCli.lean" "$here/compact_odd_giant_input.json" > "$tmp/compact_odd_giant.json"
python3 -O "$here/check_compact_odd.py" "$here/compact_odd_giant_input.json" "$tmp/compact_odd_giant.json"
lake env lean -j 1 --run "$tmp/CompactOddVerifyCli.lean" "$here/compact_odd_giant_input.json" "$tmp/compact_odd_giant.json"
python3 -O "$here/check_compact_odd_suite.py" "$tmp/CompactOddVerifyCli.lean"
bash "$here/check_named_io.sh" "$tmp" "$here"
bash "$here/check_run_model_io.sh" "$tmp" "$here"
bash "$here/check_compact_optimal_replay.sh" "$tmp" "$here"
bash "$here/check_volume_io.sh" "$tmp" "$here"
bash "$here/check_hybrid33_entry.sh" "$tmp" "$here"
bash "$here/check_adaptive34_entry.sh" "$tmp" "$here"
bash "$here/check_prune35_entry.sh" "$tmp" "$here"
bash "$here/check_compact36_entry.sh" "$tmp" "$here"
bash "$here/check_bucket37_entry.sh" "$tmp" "$here"
if [ "${VERIFY_THIN39_RUNTIME:-0}" = 1 ]; then
  python3 -O "$here/check_thin39.py" "$tmp/ThinRunCli.lean" "$tmp/ThinCli.lean" "$here"
fi
if [ "${VERIFY_THIN_RUNTIME:-0}" = 1 ]; then
  python3 -O "$here/check_thin38.py" "$tmp/ThinCli.lean" "$here"
fi
bash "$here/check_refute_io.sh" "$tmp" "$here"
bash "$here/check_exact_refute_io.sh" "$tmp"
bash "$here/check_propagation_io.sh" "$tmp" "$here"
if [ "${KERNEL_REPLAY:-0}" = 1 ]; then
  for name in MinimumPolicy AdaptiveCapacity IntegerCapacity AffineCapacity AffineGraphBridge OriginalAffine ProfileGuards AffineSplit CapacityAudit SymbolicAffine LinearFormula SymbolicGeometry SymbolicLayoutCore SymbolicLayout SymbolicInteger SymbolicBranch SlotLayout LayoutFormula AllocationFormula EmitSystems SparseSystems OriginalSparse GuardedFormula ExpressionCircuit BoxedBranch CompactLayout CompactEmit CompactSize ColumnModel CompactIO SizeSeparation ModelDecode DecodedGeometry PayloadPlan HistoryEngine HistoryCheck ArcEngine CorridorHistory HistoryIO HistoryCliIO ListCoverPlan ModelHistory SingleTail GrowModel HistoryWire ReserveExec RefillExec ExactExec OddExec ModelGroupAssembly TailArithmetic TailRecovery TailLedger MultiModel OddChecked BatchFit BatchRuns BatchCount CompactOdd CompactCutoff CompactOddSize CompactOddCheck CompactOddVerifyCli RunCenters RunGraphPlan RunPointCover RunTailModel RunModelIO RunPlanCheck RunPlanWire RunEndToEnd OwnerView NamedTransport NamedIO NamedFallback NamedCliIO ReachExec DartExec RankedCollapse ExecCollapse NamedAuto AutoCounts NamedAutoText NamedBudget StandardBurning RefuteCore RefuteGraph RefuteWire RefuteBox RefuteComplete RefuteBoxIO RefuteSearch RefutePropagation RefuteTighten RefuteLedger RefutePresolve RefuteFixpoint RefuteBranch RefuteBranchComplete RefutePropSmoke RefuteDecide RefuteOptimize RefuteOutput RefuteCodec RefuteOptimalNumber RefuteDepth NamedRunPlan CompactOptimal CompactOptimalWire CompactOptimalBisect BallVolume WeightedVolume WeightedStrict ConnectedVolume FractionalVolume PairVolume NamedVolume HybridOptimal HybridWire HybridBisect CachedPair PairCosts FastPair PairOptimal ThreeDecide TinyDecide BoundedSearch BoundedCosts ResidualPrune ResidualMemo ResidualAudit PrunedRaw ResidualFuel LimitedRaw FuelThreshold AdaptiveSearch AdaptiveOptimal AdaptiveCosts BoundedCover WideAdaptive WideCosts CappedWide FuelExhaustion CompactMemo CompactMemoSpace CompactWork CompactBounds CompactRaw CompactCap CompactCapExact CompactCapMonotone CompactCapRange CompactCapRaw CompactPayload CompactAudit MemoryWide BucketIndex BucketSearch BucketBridge BucketSpace BucketTrace BucketWork BucketRaw ThinCorridor ThinLayout ThinLeaf ThinLeafQuot ThinLeafNative ThinOriginal ThinAudit ThinColumns ThinAllocation ThinGeometry ThinMatrix ThinRecovery ThinLedger ThinGroup ThinReplay ThinNamed ThinAccount ThinRawExact ThinConservation ThinRawBounds ThinStage ThinWire ThinCli ThinRuns ThinRunIO ThinRunWire ThinRunRaw ThinRunSize ThinRunClosure ThinSparseWire FiniteBand BandDP BandCounts BandTail BandSchedule BandOffers BandGraph BandRaw BandOfferILP BandPackingILP BandCompiler BandEnd BandBounds LeafSwap LeafLocal LeafLinear LeafBandClosure BandBranchLower MediumExact ThreeBandPacking FastBandEnd FastBandExec FastBandCount BandRecover MediumRecover FastRunLedger FastRunPhases FastRunBuild FastRunOrder FastRunPlacement FastRunGeometry FastRunProjection FastRunWire FastRunSize FastRunOutputSize GraphBurningVerified; do
    lake env leanchecker "$name"
    printf 'Kernel replay: %s\n' "$name"
  done
fi
