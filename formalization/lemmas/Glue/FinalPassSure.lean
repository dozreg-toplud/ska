import lemmas.Compiler.CompSccLoopSoft2T
import lemmas.Compiler.CompSccOfAny

/-! # F.2 on the model: at every state of the final pass `sure.cache` is what the sweeps left

Track K54 proved the model facts (`member_done_sure` .. `final_pass_sure`; they were in
`Glue/OneStatMem.lean`); track K55 moved them here, below the loop gate, and added
**`final_pass_sure_env`**: under the leaf `henv` (the callers' environment reads, at the members,
the `sure` the model's loop ends with) every state of the model's final pass has, at every member,
the entry `some (env.sure c)`.  That is the predicate `D` at which the `%done` leaf
`LoopOwn.doneCall` is asked (`Compiler.MemGateAt`), and this lemma is the `hD` of
`csi_gate_ranked_soft2T` in `loopGate_out` and `sccLoopOut_of_soft2T`. -/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Compiler SccLoop

/-- **THE FINAL PASS LEAVES AN ENTRY OF `sure.cache` AS IT IS** (track K54, F.2; Hoon lines 3549 to
3558: `?~  was  sur`, `?.  keep  sur`, `?:  done  u.was`): the `%done` compile of a member `b` with
`keep` changes no entry of `sure` once `b` has one. -/
theorem member_done_sure {B N : Type} [DecidableEq B] [DecidableEq N] (c : Cfg B N) (top : B → N) (b k : B)
    (st : St B N) (h : (st.sure b).isSome = true) :
    (member c top b Mode.done true st).2.sure k = st.sure k := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  by_cases hk : k = b
  · subst hk; simp [member, upd, hw, keptSur]
  · simp [member, upd, hk]

/-- **F.2, THE MODEL FACT: AT EVERY STATE OF THE FINAL PASS `sure.cache` IS WHAT THE SWEEPS LEFT**
(track K54).  The final pass with `keep` is the fold of the `%done` compiles over the members
(`final`); after any PREFIX `l` of it, from a state `st` with an entry at every member of `l`, every
entry of `sure` is the entry of `st`.  So the test `sof` of a `%done` compile at a MEMBER callee
(`+callee-sure`, line 4628: `(~(gut by sure.cache.gen) b-callee [%none ~])`) reads the entry the
sweeps left, and that entry is the final one (`l` the whole SCC: `final_keeps` without its
hypotheses on the sweeps).  The sweeps leave an entry at every member: `final_pass_sure`. -/
theorem final_prefix_sure {B N : Type} [DecidableEq B] [DecidableEq N] (c : Cfg B N) (top : B → N) :
    ∀ (l : List B) (st : St B N), (∀ b ∈ l, (st.sure b).isSome = true) → ∀ k,
      (l.foldl (fun st b => (member c top b Mode.done true st).2) st).sure k = st.sure k := by
  intro l
  induction l with
  | nil => intro st _ k; rfl
  | cons b l ih =>
    intro st h k
    have hb := h b (List.mem_cons_self ..)
    rw [List.foldl_cons, ih _ (fun b' hb' => by
      rw [member_done_sure c top b b' st hb]; exact h b' (List.mem_cons_of_mem _ hb')) k]
    exact member_done_sure c top b k st hb

/-- A sweep step removes no entry of `sure`. -/
theorem sweepStep_sure {B N : Type} [DecidableEq B] [DecidableEq N] (c : Cfg B N) (top : B → N) (st : St B N)
    (b k : B) (h : (st.sure k).isSome = true) : ((sweepStep c top st b).sure k).isSome = true := by
  unfold sweepStep
  split
  · show ((member c top b Mode.must (!free st b) st).2.sure k).isSome = true
    by_cases hk : k = b
    · subst hk; exact (member_ml_some c top k Mode.must _ st).2
    · rw [(member_ml_ne c top b Mode.must _ st hk).2.1]; exact h
  · exact h

/-- The sweep loop removes no entry of `sure`. -/
theorem loop_sure {B N : Type} [DecidableEq B] [DecidableEq N] (c : Cfg B N) (top : B → N) (k : B) :
    ∀ (n : Nat) (st s : St B N), loop c top n st = some s → (st.sure k).isSome = true →
      (s.sure k).isSome = true := by
  intro n
  induction n with
  | zero => intro st s h; simp [loop] at h
  | succ n ih =>
    intro st s h hk
    have hsw : ∀ (l : List B) (st : St B N), (st.sure k).isSome = true →
        ((l.foldl (sweepStep c top) st).sure k).isSome = true := by
      intro l
      induction l with
      | nil => intro st h; exact h
      | cons b l ihl => intro st h; exact ihl _ (sweepStep_sure c top st b k h)
    have h1 := hsw c.order st hk
    simp only [loop] at h
    split at h
    · exact ih _ s h h1
    · cases h; exact h1

/-- **F.2 ON THE MODEL, COMPLETE** (track K54): the sweeps (`sweepsOf`: the `%may` sweep, then the
loop) leave an entry of `sure` at every bell of `order`; so, where the members are in `order`, at
every state of the final pass (after any prefix `l` of the SCC) the entry of `sure` at ANY bell is
the one the sweeps left, and a member has one. -/
theorem final_pass_sure {B N : Type} [DecidableEq B] [DecidableEq N] (c : Cfg B N) (fuel : Nat) (st0 sl : St B N)
    (h : sweepsOf c fuel st0 = some sl) (hscc : ∀ b ∈ c.scc, b ∈ c.order) (top : B → N) (l : List B)
    (hl : ∀ b ∈ l, b ∈ c.scc) :
    (∀ k, (l.foldl (fun st b => (member c top b Mode.done true st).2) sl).sure k = sl.sure k) ∧
      ∀ k ∈ c.scc, (sl.sure k).isSome = true := by
  have hs : ∀ k ∈ c.order, (sl.sure k).isSome = true := fun k hk =>
    loop_sure c _ k fuel _ sl h
      (Compiler.foldl_member_sure_some c (fun _ => c.none) Mode.may false c.order st0 k (Or.inl hk))
  exact ⟨final_prefix_sure c top l sl (fun b hb => hs b (hscc b (hl b hb))), fun k hk => hs k (hscc k hk)⟩

/-- **THE PREMISE OF THE LEAF `doneCall` HOLDS AT EVERY STATE OF THE FINAL PASS** (track K55; K54's
1.2): if the environment `env` reads, at the members, the `sure` the model's loop ends with (the
`sure` half of the leaf `henv`), then after any prefix `pre` of the final pass, from the state `sw`
the sweeps left, the entry of `sure` at a member `cb` is `some (env.sure cb)`: `final_pass_sure`
at `pre` and at the whole SCC (the loop's final state is `final c true sw`,
`compileSccIn_sweeps`). -/
theorem final_pass_sure_env (c : Cfg Noun NeedOrd) (fuel : Nat) (st0 : St Noun NeedOrd) (env : Comp.CallEnv)
    (henv : ∀ s, compileSccIn c false fuel st0 = some s → ∀ b' : Bell, b'.toNoun ∈ c.scc →
      ∀ v, s.sure b'.toNoun = some v → env.sure b' = v)
    (sw : St Noun NeedOrd) (hsw : sweepsOf c fuel st0 = some sw) (hcov : ∀ b ∈ c.scc, b ∈ c.order)
    (pre post : List Noun) (e : c.scc = pre ++ post) (cb : Bell) (hcb : cb.toNoun ∈ c.scc) :
    (pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) sw).sure cb.toNoun
      = some (env.sure cb) := by
  have hpre : ∀ b ∈ pre, b ∈ c.scc := fun b hb => by rw [e]; exact List.mem_append_left _ hb
  obtain ⟨h1, h2⟩ := final_pass_sure c fuel st0 sw hsw hcov (fun _ => c.none) pre hpre
  obtain ⟨h3, -⟩ := final_pass_sure c fuel st0 sw hsw hcov (fun _ => c.none) c.scc (fun _ h => h)
  have hs : compileSccIn c false fuel st0 = some (final c true sw) := by rw [compileSccIn_sweeps, hsw]; rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h2 _ hcb)
  rw [h1, hv, henv _ hs cb hcb v (show (final c true sw).sure cb.toNoun = some v from (h3 _).trans hv)]

/-- **A STATE OF THE MODEL'S FINAL PASS** (track K55): `s` is what the final pass of the loop on
`c` from `st0` has made after some prefix `pre` of the SCC, from the state `sw` the sweeps left (at
some fuel at which the sweeps end).  The `%done` leaf `LoopOwn.doneCall` is asked at these states
only: the loop gate runs a `%done` compile with `keep` `&` nowhere else (`Compiler.MemGateAt`), and
the model's totality of the `%done` run (`Glue.DoneRunTotal`) is a statement about these states. -/
def FinalSt (c : Cfg Noun NeedOrd) (st0 s : St Noun NeedOrd) : Prop :=
  ∃ (fuel : Nat) (sw : St Noun NeedOrd) (pre post : List Noun), sweepsOf c fuel st0 = some sw ∧ c.scc = pre ++ post ∧
    s = pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) sw

#check @final_pass_sure_env
#check @FinalSt
#print axioms final_pass_sure_env

end Glue
end SkaModel
end Formalization
