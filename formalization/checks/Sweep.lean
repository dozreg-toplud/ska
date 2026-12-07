/-!
# Helpers of the moved sweeps (track T5, 2026-12-07)

The big sweeps of the heavy guard files live in `tools/sweeps/<Name>.lean` (runnable, in no library:
`tools/heavy.sh 8G lake env lean --run tools/sweeps/<Name>.lean` from `formalization/`); the guard files
keep small representative slices.  `sweep` evaluates one moved sweep and compares it with the value its
`#guard` compared; `stride k l` is the slice the guard files keep (every `k`-th element, from the first).
-/

namespace Formalization.Sweep

/-- Every `k`-th element of `l`, from the first. -/
def stride {α : Type} (k : Nat) (l : List α) : List α :=
  (l.zipIdx.filter fun (_, i) => i % k == 0).map (·.1)

/-- One moved sweep: evaluate it, compare with the value its `#guard` compared (by `eq`), print
`same` or `DIFF`, the name, the time and the value. -/
def sweep {α : Type} [Repr α] (name : String) (eq : α → α → Bool) (got : Unit → α) (want : α) :
    IO Bool := do
  let t0 ← IO.monoMsNow
  let v ← IO.lazyPure got
  let ok := eq v want
  let t1 ← IO.monoMsNow
  IO.println s!"{if ok then "same" else "DIFF"} {name} [{(t1 - t0) / 1000} s] {reprStr v}"
  (← IO.getStdout).flush
  return ok

/-- A moved `#guard xs.all p` (expected `true`), element by element: prints the indices where `p` fails
and the time of each element (`index:seconds`, those of at least one second), then the verdict as `sweep`
does.  `xs.all p` is the conjunction of the `p x`, so this is the same claim. -/
def sweepAll {α : Type} (name : String) (xs : List α) (p : α → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let mut bad : Array Nat := #[]
  let mut slow : Array String := #[]
  for (x, i) in xs.zipIdx do
    let s0 ← IO.monoMsNow
    let b ← IO.lazyPure fun _ => p x
    let s1 ← IO.monoMsNow
    if !b then bad := bad.push i
    if s1 - s0 ≥ 1000 then slow := slow.push s!"{i}:{(s1 - s0) / 1000}"
  let t1 ← IO.monoMsNow
  let ok := bad.isEmpty
  IO.println s!"{if ok then "same" else "DIFF"} {name} [{(t1 - t0) / 1000} s] {ok} ({xs.length} elements, failing at {bad.toList}; slow: {slow.toList})"
  (← IO.getStdout).flush
  return ok

/-- Run the sweeps in order, print the verdict; exit code 1 on a `DIFF`. -/
def runAll (ss : List (IO Bool)) : IO UInt32 := do
  let mut ok := true
  for s in ss do
    ok := (← s) && ok
  IO.println (if ok then "all same" else "SOME DIFF")
  return if ok then 0 else 1

end Formalization.Sweep
