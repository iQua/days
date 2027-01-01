#!/usr/bin/env bash
# Shards of CI's debug test matrix (the `test-shard` jobs in .github/workflows/ci.yml).
#
#   .github/test-shards.sh plan          check the layout; print the shard names as a JSON array,
#                                        and each target's shard and each shard's commands to stderr
#   .github/test-shards.sh list          check the layout; print "shard package target" per target
#   .github/test-shards.sh run <shard>   check the layout; build Lean targets if needed; run the
#                                        shard's cargo commands in order and verify positive counts
#   .github/test-shards.sh inventory [backend...]
#                                        report runnable and ignored test counts by backend
#                                        (default: host; also supports cuda-planner, metal,
#                                        metal-hooks, cuda, cuda-hooks)
#
# Every mode first checks the layout below against `cargo metadata`: each target that
# `cargo test -p <package> <flags>` builds or runs (lib and bin unit tests, integration tests,
# examples, benches marked `test = true`, doctests) must belong to exactly one shard, and every
# workspace member must be either tested here or listed as untested. A new test file therefore
# lands in its package's whole-package or `rest` unit; the check fails on a target in no shard or
# in two, on a test target name that does not exist, on a new workspace member, and on any
# integration test calling `lean/.lake/build/bin` outside a `lean_shard`.
#
# Layout lines:
#   package <name> [<cargo test flags>...]   a tested package and the flags of its old CI line
#   untested <name>...                       workspace members CI does not test
#   lean_shard <name>...                     shards that build every LeanGuard executable first
#   shard <name> <unit>...                   one CI job; units run in the order given
# Units:
#   <package>              the package's whole default selection: `cargo test -p <package> <flags>`
#   <package>:<test>       one integration test target: `cargo test -p <package> <flags> --test <test>`
#   <package>:<test>+ignored
#                          same, also passing `--include-ignored`
#   <package>:rest         every target of the package not named in a `<package>:<test>` unit. It
#                          first runs the package's default build (`--no-run`), so it compiles every
#                          example and test target exactly as the unsharded command did, then runs
#                          the remaining targets, then the doctests (`--doc` cannot be combined with
#                          other target selections).
# Every test command passes `-- --show-output`, as the unsharded commands did. Lean shards also pass
# `--test-threads=1` so `/dev/stdin` checker probes never race.
set -euo pipefail

LAYOUT='
package days-executor
package days-sh --features test
package days-legacy --features test
package days-validation --features test
package xtask
lean_shard leanguard

shard validation days-validation
shard width-via-load days-sh:width_via_load_fixtures days-sh:aicb_scenario
shard roce-fixtures-executor days-sh:roce_fixtures days-executor
shard roce-collectives days-sh:roce_collectives days-sh:aicb_runs days-sh:executor_small_lookahead days-sh:roce_window
shard leanguard days-sh:leanguard_invalid_certificates days-sh:leanguard_pipeline days-sh:leanguard_csv_validation days-sh:leanguard_run_days days-sh:leanguard_testgen_seeds days-sh:leanguard_capture_manifest+ignored days-sh:leanguard_capture_transport+ignored days-sh:leanguard_capture_witnesses+ignored days-sh:leanguard_switch_replay+ignored days-sh:leanguard_roce_replay+ignored days-sh:leanguard_transport_replay+ignored days-sh:leanguard_collective_replay+ignored days-sh:leanguard_witness_derivation+ignored days-sh:leanguard_testgen_days days-sh:rendezvous
shard rubin-fixed-rate days-sh:rubin_nvl72_credit days-sh:rubin_nvl72 days-sh:roce_fixed_rate
shard partition-overlap days-sh:partition_cpu days-sh:overlap_schedule days-sh:leanguard_certificates
shard rest days-sh:rest days-legacy xtask
'

# Resolves the layout against the metadata on stdin into
#   {errors: [...], lean_shards: [...], shards: [{name, lean, commands: [[arg...]...]}], coverage: [[shard, package, target]...]}
# shellcheck disable=SC2016 # jq program, not shell.
RESOLVE='
def words: [splits(" +")] | map(select(. != ""));
def libkind: IN("lib", "rlib", "dylib", "cdylib", "staticlib", "proc-macro");

# Features enabled by `cargo test -p <package> <flags>`: default features plus `--features`,
# closed under intra-package feature implications.
def enabled_features($pkg_flags):
  .features as $fmap
  | ((if ($pkg_flags | index("--no-default-features")) != null then []
      elif ($fmap | has("default")) then ["default"]
      else [] end)
     + [range(0; ($pkg_flags | length)) as $i
        | select($pkg_flags[$i] == "--features" or $pkg_flags[$i] == "-F")
        | ($pkg_flags[$i + 1] // "") | splits("[, ]+") | select(length > 0)])
  | until(
      . as $cur
      | ([$cur[] | ($fmap[.] // [])[] | . as $f | select($fmap | has($f))] - $cur) | length == 0;
      . + [.[] | ($fmap[.] // [])[] | . as $f | select($fmap | has($f))] | unique
    );

# The targets `cargo test -p <package>` builds or runs, each with the arguments that select it
# for running (empty for an example that is only built). Targets whose `required-features` are
# not all enabled by `$pkg_flags` are skipped by Cargo, so omit them here too.
def default_targets($pkg_flags):
  .name as $p
  | enabled_features($pkg_flags) as $enabled
  | .targets[]
  | select((.["required-features"] // []) | all(. as $f | $enabled | index($f) != null))
  | if (.kind | any(libkind)) then
      (if .test then {id: "lib", run: ["--lib"]} else empty end),
      (if .doctest then {id: "doc", run: []} else empty end)
    elif .kind == ["bin"] then
      if .test then {id: "bin:\(.name)", run: ["--bin", .name]} else empty end
    elif .kind == ["test"] then
      if .test then {id: "test:\(.name)", run: ["--test", .name]} else empty end
    elif .kind == ["bench"] then
      if .test then {id: "bench:\(.name)", run: ["--bench", .name]} else empty end
    elif .kind == ["example"] then
      {id: "example:\(.name)", run: (if .test then ["--example", .name] else [] end)}
    elif .kind == ["custom-build"] then
      empty
    else
      {err: "\($p): target \(.name) has unknown kind \(.kind | join(","))"}
    end;

([$layout | splits("\n") | words | select(length > 0)]) as $rows
| ([$rows[] | select(.[0] == "package") | {key: .[1], value: .[2:]}] | from_entries) as $flags
| ([$rows[] | select(.[0] == "untested") | .[1:][]]) as $untested
| ([$rows[] | select(.[0] == "lean_shard") | .[1:][]]) as $lean_shards
| ([$rows[] | select(.[0] == "shard") | {name: .[1], units: .[2:]}]) as $shards
| ([.packages[] | default_targets($flags[.name] // []) | select(.err) | .err]) as $target_errors
| ([.packages[] | {key: .name, value: [default_targets($flags[.name] // []) | select(.err | not)]}] | from_entries) as $targets
| ([.packages[].name]) as $members
| ([$shards[].units[] | select(contains(":") and (endswith(":rest") | not)) | sub("\\+ignored$"; "")]) as $named
| def expand($shard; $unit):
    ($unit | endswith("+ignored")) as $incl_ignored
    | ($unit | sub("\\+ignored$"; "")) as $clean
    | ($clean | split(":")) as $u
    | $u[0] as $p
    | (if ($lean_shards | index($shard)) != null then ["--test-threads=1"] else [] end) as $extra
    | (if $incl_ignored then ["--include-ignored"] else [] end) as $ign
    | if ($flags | has($p) | not) then
        {err: "unit \($unit): \($p) is not a tested package"}
      elif ($u | length) == 1 then
        if $incl_ignored then
          {err: "unit \($unit): +ignored is supported only on <package>:<test> units"}
        else
          {targets: [$targets[$p][].id],
           commands: [["cargo", "test", "-p", $p] + $flags[$p] + ["--"] + $extra + ["--show-output"]]}
        end
      elif $u[1] == "rest" then
        if $incl_ignored then
          {err: "unit \($unit): +ignored is not supported on :rest"}
        else
          ([$named[] | select(startswith($p + ":")) | "test:" + split(":")[1]]) as $taken
          | [$targets[$p][] | select(.id as $id | $taken | index($id) | not)] as $rest
          | ([$rest[] | select(.id != "doc") | .run[]]) as $run
          | {targets: [$rest[].id],
             commands: (
               [["cargo", "test", "-p", $p] + $flags[$p] + ["--no-run"]]
               + (if ($run | length) > 0
                  then [["cargo", "test", "-p", $p] + $flags[$p] + $run + ["--"] + $extra + ["--show-output"]]
                  else [] end)
               + (if ($rest | any(.id == "doc"))
                  then [["cargo", "test", "-p", $p] + $flags[$p] + ["--doc", "--"] + $extra + ["--show-output"]]
                  else [] end))}
        end
      elif ([$targets[$p][].id] | index("test:" + $u[1])) == null then
        {err: "unit \($unit): \($p) has no integration test target \($u[1])"}
      else
        {targets: ["test:" + $u[1]],
         commands: [["cargo", "test", "-p", $p] + $flags[$p] + ["--test", $u[1], "--"] + $extra + $ign + ["--show-output"]]}
      end;
  ([$shards[] | .name as $s | .units[] | expand($s; .) as $e
    | if $e.err then {err: $e.err} else {shard: $s, unit: ., e: $e} end]) as $expanded
| ([$expanded[] | select(.err == null) | .shard as $s | (.unit | sub("\\+ignored$"; "") | split(":")[0]) as $p
    | .e.targets[] | [$s, $p, .]]) as $coverage
| ([$targets | to_entries[] | select(.key as $p | $flags | has($p)) | .key as $p
    | .value[] | [$p, .id]]) as $all
| {
    errors: (
      $target_errors
      + [$expanded[] | select(.err) | .err]
      + [$members[] | select(. as $m | ($flags | has($m)) or ($untested | index($m)) | not)
         | "workspace member \(.) is in no shard and not listed as untested"]
      + [($flags | keys[]), $untested[] | select(. as $m | $members | index($m) | not)
         | "\(.) is in the layout but is not a workspace member"]
      + [$untested[] | select(. as $m | $flags | has($m)) | "\(.) is both tested and untested"]
      + [$lean_shards[] | select(. as $ls | ([$shards[].name] | index($ls)) == null)
         | "lean_shard \(.) does not name a defined shard"]
      + [$shards[] | select((.name | test("^[a-z0-9-]+$") | not) or (.units | length) == 0)
         | "shard \(.name // "") needs a lowercase name and at least one unit"]
      + [$shards | group_by(.name)[] | select(length > 1) | "shard \(.[0].name) is defined twice"]
      + (if ($shards | length) == 0 then ["the layout defines no shard"] else [] end)
      + [$all[] as [$p, $t]
         | [$coverage[] | select(.[1] == $p and .[2] == $t) | .[0]] as $in
         | select(($in | length) != 1)
         | if ($in | length) == 0 then "\($p) \($t) is in no shard"
           else "\($p) \($t) is in more than one shard unit: \($in | join(", "))" end]
    ),
    lean_shards: $lean_shards,
    shards: [$shards[] | .name as $s
      | {name: $s,
         lean: (($lean_shards | index($s)) != null),
         commands: [$expanded[] | select(.shard == $s) | .e.commands[]]}],
    coverage: $coverage
  }
'

resolve() {
    local metadata
    metadata=$(cargo metadata --no-deps --format-version 1 --locked)
    jq --arg layout "$LAYOUT" "$RESOLVE" <<< "$metadata"
}

check_lean_ordering() {
    local bad=0
    local file name shard is_lean
    for file in tests/*.rs; do
        [ -e "$file" ] || continue
        if grep -Eq 'Command::new\([^)]*lean/\.lake/build/bin|\.join\("lean/\.lake/build/bin"\)|const [A-Z0-9_]+: &str = "lean/\.lake/build/bin/|mod leanguard_transport;' "$file"; then
            name=$(basename "$file" .rs)
            shard=$(jq -r --arg t "test:$name" '.coverage[] | select(.[1] == "days-sh" and .[2] == $t) | .[0]' <<< "$resolved")
            is_lean=$(jq -r --arg s "$shard" '.lean_shards | index($s) != null' <<< "$resolved")
            if [ "$is_lean" != "true" ]; then
                echo "::error::test shards: $file calls lean/.lake/build/bin/* but is in non-lean shard '${shard:-none}'" >&2
                bad=1
            fi
        fi
    done
    return "$bad"
}

resolved=$(resolve)
errors=$(jq -r '.errors[]' <<< "$resolved")
if [ -n "$errors" ]; then
    while IFS= read -r error; do
        echo "::error::test shards: $error" >&2
    done <<< "$errors"
    exit 1
fi
check_lean_ordering

count_list() {
    local count
    count=$(grep -c ': test$' || true)
    printf '%s' "$count"
}

inventory_backend() {
    local backend="$1"
    local total_all=0 total_ign=0 total_run=0
    local specs=()
    case "$backend" in
        host)
            specs=(
                "days-executor|"
                "days-sh|--features test"
                "days-legacy|--features test"
                "days-validation|--features test"
                "xtask|"
            )
            ;;
        cuda-planner)
            specs=(
                "days-executor|--features cuda-planner-test"
                "days-sh|--features cuda-planner-test"
            )
            ;;
        metal)
            if [ "$(uname -s)" != "Darwin" ]; then
                echo "record=test_inventory backend=metal status=unavailable_on_host"
                return 0
            fi
            specs=(
                "days-executor|--features metal,planner-test-hooks"
                "days-sh|--features test,metal"
                "days-validation|--features test,metal"
            )
            ;;
        metal-hooks)
            if [ "$(uname -s)" != "Darwin" ]; then
                echo "record=test_inventory backend=metal-hooks status=unavailable_on_host"
                return 0
            fi
            specs=(
                "days-executor|--features metal-test-hooks"
                "days-sh|--features test,metal-test-hooks"
            )
            ;;
        cuda)
            if ! command -v nvcc >/dev/null 2>&1; then
                echo "record=test_inventory backend=cuda status=unavailable_on_host"
                return 0
            fi
            specs=(
                "days-executor|--features cuda,planner-test-hooks"
                "days-sh|--features test,cuda"
                "days-validation|--features test,cuda"
            )
            ;;
        cuda-hooks)
            if ! command -v nvcc >/dev/null 2>&1; then
                echo "record=test_inventory backend=cuda-hooks status=unavailable_on_host"
                return 0
            fi
            specs=(
                "days-executor|--features cuda-test-hooks"
                "days-sh|--features test,cuda-test-hooks"
            )
            ;;
        *)
            echo "::error::test shards: unknown inventory backend '$backend'" >&2
            return 2
            ;;
    esac

    local spec pkg flags all ign run
    for spec in "${specs[@]}"; do
        pkg="${spec%%|*}"
        flags="${spec#*|}"
        # shellcheck disable=SC2086
        all=$(cargo test --locked -p "$pkg" $flags -- --list | count_list)
        # shellcheck disable=SC2086
        ign=$(cargo test --locked -p "$pkg" $flags -- --list --ignored | count_list)
        run=$((all - ign))
        total_all=$((total_all + all))
        total_ign=$((total_ign + ign))
        total_run=$((total_run + run))
        echo "record=test_inventory_package backend=$backend package=$pkg runnable=$run ignored=$ign total=$all"
    done
    echo "record=test_inventory backend=$backend status=ok runnable=$total_run ignored=$total_ign total=$total_all"
    if [ "$total_run" -le 0 ]; then
        echo "::error::test shards: backend $backend has 0 runnable tests" >&2
        return 1
    fi
}

case "${1:-}" in
    plan)
        jq -r '.coverage[] | @tsv' <<< "$resolved" >&2
        jq -r '.shards[] | .name as $s | .commands[] | "\($s): \(@sh)"' <<< "$resolved" >&2
        jq -c '[.shards[].name]' <<< "$resolved"
        ;;
    list)
        jq -r '.coverage[] | @tsv' <<< "$resolved"
        ;;
    inventory)
        shift
        if [ "$#" -eq 0 ]; then
            inventory_backend host
        else
            for backend in "$@"; do
                inventory_backend "$backend"
            done
        fi
        ;;
    run)
        shard=${2:?usage: test-shards.sh run <shard>}
        is_lean=$(jq -r --arg s "$shard" '.shards[] | select(.name == $s) | .lean' <<< "$resolved")
        commands=$(jq -r --arg s "$shard" '.shards[] | select(.name == $s) | .commands[] | @sh' \
            <<< "$resolved")
        if [ -z "$commands" ]; then
            echo "::error::test shards: no shard named $shard" >&2
            exit 1
        fi
        if [ "$is_lean" = "true" ]; then
            echo "+ bash lean/scripts/build-all-executables.sh"
            bash lean/scripts/build-all-executables.sh
        fi
        # Read every command before running any, so a test reading stdin cannot consume them.
        lines=()
        while IFS= read -r command; do
            lines+=("$command")
        done <<< "$commands"
        shard_passed=0
        shard_failed=0
        shard_ignored=0
        tmp_log=$(mktemp)
        trap 'rm -f "$tmp_log"' EXIT
        for command in "${lines[@]}"; do
            echo "+ $command"
            eval "$command" 2>&1 | tee "$tmp_log"
            if [[ "$command" != *"--no-run"* ]]; then
                read -r cmd_p cmd_f cmd_i < <(awk '
                    /^test result: (ok|FAILED)\./ {
                        p += $4; f += $6; i += $8
                    }
                    END { printf "%d %d %d\n", p+0, f+0, i+0 }
                ' "$tmp_log")
                shard_passed=$((shard_passed + cmd_p))
                shard_failed=$((shard_failed + cmd_f))
                shard_ignored=$((shard_ignored + cmd_i))
                if [[ ( "$command" == *"--test "* || "$command" == *"'--test' "* ) && "$command" != *"--doc"* ]] && [ "$cmd_p" -le 0 ]; then
                    echo "::error::test shards: command executed 0 tests: $command" >&2
                    exit 1
                fi
            fi
        done
        echo "record=test_shard_counts shard=$shard passed=$shard_passed failed=$shard_failed ignored=$shard_ignored"
        if [ "$shard_passed" -le 0 ]; then
            echo "::error::test shards: shard $shard executed 0 passing tests" >&2
            exit 1
        fi
        ;;
    *)
        echo "usage: test-shards.sh plan | list | run <shard> | inventory [backend...]" >&2
        exit 2
        ;;
esac
