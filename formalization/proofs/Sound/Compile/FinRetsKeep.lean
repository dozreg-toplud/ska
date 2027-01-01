import proofs.Sound.Compile.FinEnvDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The driver hands `rets.cache` back as it took it

`+compile-scc-in` computes `rets.cache` once, in front of the sweeps (`=.  cache  (rets-scc ..)`), and nothing
behind that line writes it: a member compile changes `sure.cache`, the final pass `nary.cache`.  In the model
the line `+rets-scc` is run by the caller of `Drv.compileScc` (the instance), so the model driver does not write
`rets.cache` at all.  This file says so for every part of the driver: `finalOne_rets`, `final_rets`,
`mayOne_rets`, `sweepOne_rets`, `sweepLoop_rets`, `compileScc_rets`, `compileAll_rets`, `compileUnary_rets`.

The use: `Drv.RetsCover T c bs` reads only `c.rets` (`RetsCover.of_rets`), so a cover stated at the cache in
front of a list of SCCs holds at the cache in front of each of them.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

/-- A fold whose every step keeps a reading of the state keeps it. -/
theorem foldlM_keep {σ α γ : Type} (f : σ → α → Option σ) (p : σ → γ)
    (hf : ∀ s a s', f s a = some s' → p s' = p s) :
    ∀ (l : List α) (s s' : σ), l.foldlM f s = some s' → p s' = p s
  | [], s, s', h => by rw [List.foldlM_nil] at h; cases h; rfl
  | a :: l, s, s', h => by
    rw [List.foldlM_cons] at h
    cases e : f s a with
    | none => rw [e] at h; cases h
    | some s1 => rw [e] at h; exact (foldlM_keep f p hf l s1 s' h).trans (hf s a s1 e)

/-- One member of the final pass keeps `rets.cache`. -/
theorem finalOne_rets {T : Tab} {scc : List Bell} {keep : Bool} {x y : FinSt} {b : Bell}
    (h : finalOne T scc keep x b = some y) : y.2.2.1.rets = x.2.2.1.rets := by
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  exact doneMember_rets hs

/-- The final pass keeps `rets.cache`. -/
theorem final_rets {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {r : Tbl (Straight TM) × Cache × List Ev} (h : final T scc keep ml c log = some r) : r.2.1.rets = c.rets := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml', fin, c', log'⟩, hx, rfl⟩ := h
  exact foldlM_keep (finalOne T scc keep) (fun x : FinSt => x.2.2.1.rets) (fun _ _ _ hs => finalOne_rets hs)
    scc (ml, [], c, log) (ml', fin, c', log') hx

/-- One member of a `%may` sweep keeps `rets.cache`. -/
theorem mayOne_rets {T : Tab} {scc : List Bell} {x y : SwSt} {b : Bell} (h : mayOne T scc x b = some y) :
    y.2.1.rets = x.2.1.rets := by
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  exact sweepMember_rets hs

/-- One member of a `%must` sweep keeps `rets.cache`. -/
theorem sweepOne_rets {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} {x y : Tick × SwSt} {b : Bell}
    (h : sweepOne T scc top x b = some y) : y.2.2.1.rets = x.2.2.1.rets := by
  unfold sweepOne at h
  cases hr : get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    exact sweepMember_rets hs
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, ite_true] at h; cases h; rfl
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      exact sweepMember_rets hs

/-- The sweep loop keeps `rets.cache`. -/
theorem sweepLoop_rets {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd} :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), sweepLoop T scc order top k st x = some x' → x'.2.1.rets = x.2.1.rets
  | 0, _, _, _, h => by cases h
  | k + 1, st, x, x', h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : r.2.2.1.rets = x.2.1.rets :=
      foldlM_keep (sweepOne T scc top) (fun y : Tick × SwSt => y.2.2.1.rets) (fun _ _ _ hs => sweepOne_rets hs)
        order (st, x) r hr
    by_cases ha : (!r.1.any) = true
    · rw [ite_eq_left ha] at h; cases h; rfl
    · rw [ite_eq_right ha] at h; exact (sweepLoop_rets k _ r.2 x' h).trans hr'

/-- **`Drv.compileScc` keeps `rets.cache`.** -/
theorem compileScc_rets {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {r : Tbl (Straight TM) × Cache × List Ev} (h : compileScc T fuel scc order c log = some r) :
    r.2.1.rets = c.rets := by
  unfold compileScc at h
  by_cases h1 : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [ite_eq_left h1] at h; cases h; rfl
  · rw [ite_eq_right h1] at h
    by_cases h2 : alone T scc = true
    · rw [ite_eq_left h2] at h; exact final_rets h
    · rw [ite_eq_right h2] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, h⟩ := h
      have e1 : m.2.1.rets = c.rets :=
        foldlM_keep (mayOne T scc) (fun y : SwSt => y.2.1.rets) (fun _ _ _ hs => mayOne_rets hs) (order ++ order)
          ([], c, log) m hm
      have e2 : x.2.1.rets = m.2.1.rets := sweepLoop_rets fuel _ ([], m.2.1, m.2.2) x hx
      exact (final_rets h).trans (e2.trans e1)

/-- **`Drv.compileAll` keeps `rets.cache`.** -/
theorem compileAll_rets {T : Tab} {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev) (r : Cache × List Ev),
      compileAll T fuel l c log = some r → r.1.rets = c.rets
  | [], _, _, _, h => by cases h; rfl
  | (scc, order) :: l, c, log, r, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h⟩ := h
    exact (compileAll_rets l r1.2.1 r1.2.2 r h).trans (compileScc_rets h1)

/-- A cover at the cache in front of a list of SCCs is a cover at the cache behind it. -/
theorem RetsCover.compileAll {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev}
    {r : Cache × List Ev} {bs : List Bell} (hR : RetsCover T c bs) (h : Drv.compileAll T fuel l c log = some r) :
    RetsCover T r.1 bs :=
  hR.of_rets (compileAll_rets l c log r h)

/-- **`Drv.compileUnary` keeps `rets.cache`.** -/
theorem compileUnary_rets {T : Tab} {fuel : Nat} {scc order : List Bell} {func : Bell} {c : Cache} {log : List Ev}
    {r : Straight TM × Cache × List Ev} (h : compileUnary T fuel scc order func c log = some r) :
    r.2.1.rets = c.rets := by
  simp only [compileUnary, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨r1, h1, nm, -, s, -, rfl⟩ := h
  exact compileScc_rets h1

end Drv
end Formalization.SkaModel.RunSpec
