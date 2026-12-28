import RM_BSD
open Lean Meta Elab Command

/-!
# Audit of the RM BSD chain

1. `#print axioms` for the main theorems.
2. A direct scan: every declaration of the namespaces `RMBSD` and `RMLogic` is checked for a
   constant of the `Classical` namespace in its own statement or proof term (paper, Section 2: excluded
   middle and description enter only as the named hypotheses of `RM_Logic.lean`). Uses of
   `Classical.choice` inside Mathlib (real numbers, `ENNReal`, cardinalities, analytic functions)
   are Mathlib's and are reported by `#print axioms`, not by this scan.
3. The list of hypotheses of `RMBSD.bsd`: what the theorem assumes.
-/

elab "#rm_direct_scan" : command => do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut hits : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if s.startsWith "RMBSD." || s.startsWith "RMLogic." then
      unless n.isInternal do
        decls := decls.push n
      let used := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      for c in used do
        if c.toString.startsWith "Classical." then hits := hits.push (n, c)
  logInfo m!"declarations scanned: {decls.size}; direct uses of Classical.*: {hits.size} {hits}"

#rm_direct_scan

#print axioms RMBSD.bsd
#print axioms RMBSD.bsd_rank_LSeries
#print axioms RMBSD.membership_finite
#print axioms RMBSD.legPiece_eq_zero_below
#print axioms RMLogic.least_spec
#check @RMBSD.bsd
