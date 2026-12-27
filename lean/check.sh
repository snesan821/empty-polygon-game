#!/usr/bin/env bash
# Offline, sequential elaboration. No fetching, Lake invocation or package build.
set -euo pipefail
if (( $# != 1 )); then
    echo "Usage: $0 PATH_TO_PACKAGES" >&2
    exit 2
fi
packages=$(cd -- "$1" && pwd -P)
cd -- "$(dirname -- "$0")"
ulimit -v 7000000
export LEAN_NUM_THREADS=1
if [[ ! -s "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Convex/Hull.olean" ]]; then
    echo 'Expected a packages directory containing precompiled Mathlib.' >&2
    exit 1
fi
modules=(
    Game Reduction Axis Far Near Shield Lines Placement Kits Station Collision
    Layout Frame Upper Fill Play Generic Concurrency Counting Square Join Array
    Sites Merge Dense Edges Secure Weight Many Polygon Extension Thin Fan Lift
    Lower Threshold Quota Rows Colored Prescribed Stars StarWeight Protect Stock
    Finish Complete Catalog Spoiled Branches Directions Six ExtendSix Split Chart
    Cones Panorama Opening Press FirstSplit Stage SecondSplit Hexagon
    Determination Strategies Results PaperChecks
)
diff -u <(printf '%s.lean\n' "${modules[@]}" | LC_ALL=C sort) <(printf '%s\n' *.lean | LC_ALL=C sort)
mkdir -p .check
export LEAN_PATH=.check
for lib in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
for module in "${modules[@]}"; do
    echo "Checking $module"
    log=".check/$module.log"
    nice -n 15 lean -j1 -s 8192 -DElab.async=false -DwarningAsError=true \
        -o ".check/$module.olean" "$module.lean" 2>&1 | tee "$log"
    grep -Eq 'depends on axioms:|does not depend on any axioms' "$log"
    if grep 'depends on axioms:' "$log" | grep -Ev '\[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$'; then
        echo "Review unexpected axiom list in $module" >&2
        exit 1
    fi
done
echo "Passed ${#modules[@]} modules."
