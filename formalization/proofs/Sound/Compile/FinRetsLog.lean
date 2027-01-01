import proofs.Sound.Compile.FinRetsKeep
import proofs.Sound.Compile.FinEnvInv
import proofs.Sound.Rets.RetsSound

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Every compile of a driver run reads the `rets.cache` the run started with

The driver does not write `rets.cache` (`FinRetsKeep.lean`), and each compile it logs is logged with the cache it
ran in.  So every compile of the log of a run read the table of shapes of the cache the run started from:
`compileAll_log_rets`, `compileUnary_log_rets`.  The shape `mine` of a logged compile is an entry of that table or
`~`, so P1 of the table gives P1 of `mine` (`Ev.mine_sound`, `compileAll_mine_sound`).  The environment of a logged compile reads that table
(`Ev.env_rets`), which gives the two forms on environments, `compileAll_env_rets` and `compileUnary_env_rets`.

The use: the births of the converse (`NaryOKBL`, `MonoOKBL`, `proofs/Sound/Backward/BwdLiftTop.lean`) ask that the
shapes of the environment of the compile are in the table the oracle reads; with this file that is asked of the
start cache only.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- The cache and every compile of the log have the table of shapes `R`. -/
def LogRetsC (R : Tbl Rets) (c : Cache) (log : List Ev) : Prop :=
  c.rets = R ∧ ∀ e ∈ log, e.c.rets = R

theorem LogRetsC.cons {R : Tbl Rets} {c c' : Cache} {log : List Ev} (h : LogRetsC R c log) (hc : c'.rets = c.rets)
    {e : Ev} (he : e.c = c) : LogRetsC R c' (e :: log) :=
  ⟨hc.trans h.1, fun e' he' => by
    rcases List.mem_cons.1 he' with rfl | h'
    · rw [he]; exact h.1
    · exact h.2 e' h'⟩

/-- One member of the final pass. -/
theorem finalOne_logRetsC {R : Tbl Rets} {T : Tab} {scc : List Bell} {keep : Bool} {x y : FinSt} {b : Bell}
    (hx : LogRetsC R x.2.2.1 x.2.2.2) (h : finalOne T scc keep x b = some y) : LogRetsC R y.2.2.1 y.2.2.2 := by
  have hr := finalOne_rets h
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, -, rfl⟩ := h
  exact hx.cons hr rfl

/-- The final pass. -/
theorem final_logRetsC {R : Tbl Rets} {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache}
    {log : List Ev} {r : Tbl (Straight TM) × Cache × List Ev} (hx : LogRetsC R c log)
    (h : final T scc keep ml c log = some r) : LogRetsC R r.2.1 r.2.2 := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml', fin, c', log'⟩, hf, rfl⟩ := h
  exact foldlM_inv (finalOne T scc keep) (fun x : FinSt => LogRetsC R x.2.2.1 x.2.2.2)
    (fun _ _ _ hp hs => finalOne_logRetsC hp hs) scc (ml, [], c, log) (ml', fin, c', log') hx hf

/-- One member of a `%may` sweep. -/
theorem mayOne_logRetsC {R : Tbl Rets} {T : Tab} {scc : List Bell} {x y : SwSt} {b : Bell}
    (hx : LogRetsC R x.2.1 x.2.2) (h : mayOne T scc x b = some y) : LogRetsC R y.2.1 y.2.2 := by
  have hr := mayOne_rets h
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, -, rfl⟩ := h
  exact hx.cons hr rfl

/-- One member of a `%must` sweep. -/
theorem sweepOne_logRetsC {R : Tbl Rets} {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} {x y : Tick × SwSt}
    {b : Bell} (hx : LogRetsC R x.2.2.1 x.2.2.2) (h : sweepOne T scc top x b = some y) :
    LogRetsC R y.2.2.1 y.2.2.2 := by
  have hr := sweepOne_rets h
  unfold sweepOne at h
  cases hg : get x.1.ran b with
  | none =>
    simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, -, rfl⟩ := h
    exact hx.cons hr rfl
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hg, hd, Bool.not_false, ite_true] at h; cases h; exact hx
    | true =>
      simp only [hg, hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, -, rfl⟩ := h
      exact hx.cons hr rfl

/-- The sweep loop. -/
theorem sweepLoop_logRetsC {R : Tbl Rets} {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), LogRetsC R x.2.1 x.2.2 →
      sweepLoop T scc order top k st x = some x' → LogRetsC R x'.2.1 x'.2.2
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : LogRetsC R r.2.2.1 r.2.2.2 :=
      foldlM_inv (sweepOne T scc top) (fun y : Tick × SwSt => LogRetsC R y.2.2.1 y.2.2.2)
        (fun _ _ _ hp hs => sweepOne_logRetsC hp hs) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [ite_eq_left ha] at h; cases h; exact hx
    · rw [ite_eq_right ha] at h; exact sweepLoop_logRetsC k _ r.2 x' hr' h

/-- **`Drv.compileScc`.** -/
theorem compileScc_logRetsC {R : Tbl Rets} {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache}
    {log : List Ev} {r : Tbl (Straight TM) × Cache × List Ev} (hx : LogRetsC R c log)
    (h : compileScc T fuel scc order c log = some r) : LogRetsC R r.2.1 r.2.2 := by
  unfold compileScc at h
  by_cases h1 : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [ite_eq_left h1] at h; cases h; exact hx
  · rw [ite_eq_right h1] at h
    by_cases h2 : alone T scc = true
    · rw [ite_eq_left h2] at h; exact final_logRetsC hx h
    · rw [ite_eq_right h2] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hxs, h⟩ := h
      have e1 : LogRetsC R m.2.1 m.2.2 :=
        foldlM_inv (mayOne T scc) (fun y : SwSt => LogRetsC R y.2.1 y.2.2) (fun _ _ _ hp hs => mayOne_logRetsC hp hs)
          (order ++ order) ([], c, log) m hx hm
      have e2 : LogRetsC R x.2.1 x.2.2 := sweepLoop_logRetsC fuel _ ([], m.2.1, m.2.2) x e1 hxs
      exact final_logRetsC e2 h

/-- **`Drv.compileAll`.** -/
theorem compileAll_logRetsC {R : Tbl Rets} {T : Tab} {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev) (r : Cache × List Ev),
      LogRetsC R c log → compileAll T fuel l c log = some r → LogRetsC R r.1 r.2
  | [], _, _, _, hx, h => by cases h; exact hx
  | (scc, order) :: l, c, log, r, hx, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h⟩ := h
    exact compileAll_logRetsC l r1.2.1 r1.2.2 r (compileScc_logRetsC hx h1) h

/-- **`Drv.compileUnary`.** -/
theorem compileUnary_logRetsC {R : Tbl Rets} {T : Tab} {fuel : Nat} {scc order : List Bell} {func : Bell}
    {c : Cache} {log : List Ev} {r : Straight TM × Cache × List Ev} (hx : LogRetsC R c log)
    (h : compileUnary T fuel scc order func c log = some r) : LogRetsC R r.2.1 r.2.2 := by
  simp only [compileUnary, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨r1, h1, nm, -, s, -, rfl⟩ := h
  exact (compileScc_logRetsC hx h1).cons rfl rfl

/-- **Every compile of a run of `Drv.compileAll` from an empty log read the table of shapes of the start
cache.** -/
theorem compileAll_log_rets {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (h : compileAll T fuel l c0 [] = some (c, log)) : ∀ e ∈ log, e.c.rets = c0.rets :=
  (compileAll_logRetsC l c0 [] (c, log) ⟨rfl, fun _ he => by cases he⟩ h).2

/-- The same on the environments of the compiles. -/
theorem compileAll_env_rets {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (h : compileAll T fuel l c0 [] = some (c, log)) :
    ∀ e ∈ log, ∀ a r, (e.env T).rets a = some r → get c0.rets a = some r := by
  intro e he a r ha
  rw [Ev.env_rets, compileAll_log_rets h e he] at ha
  exact ha

/-- **Every compile of a run of `Drv.compileAll` from an empty log and of `Drv.compileUnary` behind it read the
table of shapes of the start cache**, on the environments. -/
theorem compileUnary_env_rets {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c0 cq : Cache}
    {logq : List Ev} (h : compileAll T fuel l c0 [] = some (cq, logq)) {scc order : List Bell} {func : Bell}
    {r : Straight TM × Cache × List Ev} (hu : compileUnary T fuel scc order func cq logq = some r) :
    ∀ e ∈ r.2.2, ∀ a v, (e.env T).rets a = some v → get c0.rets a = some v := by
  intro e he a v ha
  have h1 := compileAll_logRetsC l c0 [] (cq, logq) ⟨rfl, fun _ he => by cases he⟩ h
  rw [Ev.env_rets, (compileUnary_logRetsC h1 hu).2 e he] at ha
  exact ha

/-! ## The shape `mine` of a logged compile -/

/-- **The shape `mine` of a logged compile is true of the products of its bell** (P1, `RetsSound`), when every
shape of the table of the cache it ran in is: `mine` is `~` at `+compile-unary`, and at `member` the entry of the
bell in `rets.cache`, or `~` where the table has none. -/
theorem Ev.mine_sound {lib : Lib} (e : Ev) (hs : RetsAllSound lib (get e.c.rets)) : RetsSound lib e.b e.mine := by
  unfold Ev.mine
  split
  · exact retsSound_one lib e.b
  · unfold mineOf
    cases hq : get e.c.rets e.b with
    | none => exact retsSound_one lib e.b
    | some r => exact hs e.b r hq

/-- **The shape `mine` of every compile of a run of `Drv.compileAll` from an empty log is true of the products
of its bell**, when every shape of the table of the start cache is. -/
theorem compileAll_mine_sound {lib : Lib} {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Cache}
    {log : List Ev} (h : compileAll T fuel l c0 [] = some (c, log)) (hs : RetsAllSound lib (get c0.rets)) :
    ∀ e ∈ log, RetsSound lib e.b e.mine :=
  fun e he => e.mine_sound (by rw [compileAll_log_rets h e he]; exact hs)

end Drv
end Formalization.SkaModel.RunSpec
