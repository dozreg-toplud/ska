import lemmas.Ska.RunTotalCases
import lemmas.Compiler.CompRunSixLInv

/-!
# The run returns: `+leap` (phase L of `%6` under `%next`; track T, README Gaps 34)

`LeapOK S q r` (`RunTotalCases.lean`) on every two branches with no `%10` at axis `0`:

* `needCut_total`: `+need-cut` returns at an axis that is not `0`; `needCut_nb`: its two parts
  have the need's registers (K's `needCut_regs`).
* `lzS_sok`: the two sure needs `+lazy-leap` makes at a node are `SOK` again (`+gep` of two axes
  that are not `0` returns, `+need-from` at an axis that is not `0` returns, a look that goes to
  `by` is a `+peg` of two axes that are not `0`).
* **`lazyLeap_wf`** (with `leapForks_wf`, `leapBonds_wf`): `+lazy-leap` at a part with two axes
  that are not `0` returns two `LWf (SOK k)` needs, with the same labels and the same `π`.
* `leapLoop_wf`: the loop of `+leap` over parts with no axis `0`.
* `noAx0_of_runPre`: `RunPre` gives `Bake.NoAx0`.
* **`leapOK_of`**: `LeapOK S q r` from `Bake.NoAx0` of the branches: `+pass-both` returns parts
  with no axis `0` (`pbt_gate`), the loop returns well-formed needs, and a second `+leap` of the
  rest finds nothing (`leap_twice`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S]

/-- **`+need-cut` returns** at an axis that is not `0`. -/
theorem needCut_total : ∀ (ned : Need) (axe : Nat), axe ≠ 0 → ∃ c, needCut axe ned = some c
  | Need.none, axe, _ => ⟨_, needCut_none axe⟩
  | Need.this r, axe, _ => by simp only [needCut]; split <;> exact ⟨_, rfl⟩
  | Need.both r h t, axe, _ => by simp only [needCut]; split <;> exact ⟨_, rfl⟩
  | Need.pair p q, axe, ha => by
    by_cases h1 : axe = 1
    · subst h1; exact ⟨_, needCut_pair_one p q⟩
    · have h2 : 2 ≤ axe := by omega
      have hm : mas axe ≠ 0 := by have := mas_pos axe h2; omega
      rw [needCut_pair h2]
      split
      · obtain ⟨c, e⟩ := needCut_total p (mas axe) hm; exact ⟨_, by rw [e]; rfl⟩
      · obtain ⟨c, e⟩ := needCut_total q (mas axe) hm; exact ⟨_, by rw [e]; rfl⟩

/-- The two parts `+need-cut` returns have the need's registers. -/
theorem needCut_nb {ned d c : Need} {axe k : Nat} (h : needCut axe ned = some (some (d, c))) (hn : NB k ned) :
    NB k d ∧ NB k c := by
  have rc := Compiler.needCut_regs ned axe d c h
  have key : ∀ r, r ∈ flattenNeed d ++ flattenNeed c → NMem ned r := fun r hr =>
    (mem_flatten ned r).mp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hr) (rc r)))
  exact ⟨fun r hr => hn r (key r (List.mem_append_left _ ((mem_flatten d r).mpr hr))),
    fun r hr => hn r (key r (List.mem_append_right _ ((mem_flatten c r).mpr hr)))⟩

/-- **The two sure needs `+lazy-leap` makes at a node** from a cut of a good sure need, at two
axes that are not `0`, are there and good. -/
theorem lzS_sok {p s k : Nat} (hp : p ≠ 0) (hs : s ≠ 0) {sur : Sure S} (h : SOK k sur)
    {cut : Option (Need × Need)} (hc : needCut p sur.ned = some cut) :
    ∃ sb sr, lzS p s sur cut = some (sb, sr) ∧ SOK k sb ∧ SOK k sr := by
  cases cut with
  | none => exact ⟨_, _, rfl, sok_bunt k, h⟩
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    obtain ⟨nd, nc⟩ := needCut_nb hc h.2
    obtain ⟨lb, lr, el⟩ := leapLok_ok (p := p) (s := s) (lok := sur.lok) (fun a ha e => by
      rw [Compiler.gep_pos hp (h.1 a ha)] at e; cases e)
    obtain ⟨-, -, r3, r4, -⟩ := leapLok_spec el
    obtain ⟨nf, ef, nnf⟩ : ∃ nf, needFrom s don = some nf ∧ NB k nf := by
      by_cases hd : don = Need.none
      · exact ⟨_, by rw [needFrom, if_pos hd], nd⟩
      · exact ⟨_, by rw [needFrom, if_neg hd, if_neg hs], fun r hr => nd r (nmem_fromPath don s r hr)⟩
    refine ⟨⟨nf, lb⟩, ⟨rec, lr⟩, by simp only [lzS, el, ef, Option.bind_some, Option.map_some],
      ⟨fun y hy => ?_, nnf⟩, ⟨fun y hy => h.1 y (r3 y hy), nc⟩⟩
    obtain ⟨a, ha, d, hd, rfl⟩ := r4 y hy
    exact Compiler.pegF_ne hs (Compiler.lq_gep_ss hd)

section Leap
variable {Pl : Nat → Prop} {π : Nat → Nat} {p s k : Nat} (hp : p ≠ 0) (hs : s ≠ 0)
include hp hs

mutual
/-- **`+lazy-leap` at a part with two axes that are not `0` returns two `LWf` needs** (the same
labels, the same `π`). -/
theorem lazyLeap_wf : ∀ l : Lazy S, LWf (SOK k) Pl π l →
    ∃ b r, lazyLeap p s l = some (b, r) ∧ LWf (SOK k) Pl π b ∧ LWf (SOK k) Pl π r
  | mk sur fk bd, hw => by
    rw [LWf] at hw
    obtain ⟨cut, ec⟩ := needCut_total sur.ned p hp
    obtain ⟨sb, sr, es, wb, wr⟩ := lzS_sok hp hs hw.1 ec
    obtain ⟨fs, ef, wf1, wf2⟩ := leapForks_wf fk hw.2.1
    obtain ⟨bs, eb, wb1, wb2⟩ := leapBonds_wf bd hw.2.2
    exact ⟨_, _, by rw [lazyLeap_mk, ec, Option.bind_some, es, Option.bind_some, ef, Option.bind_some, eb]; rfl,
      lwf_prune ((lwf_mk _ _ _).mpr ⟨wb, wf1, wb1⟩), lwf_prune ((lwf_mk _ _ _).mpr ⟨wr, wf2, wb2⟩)⟩

theorem leapForks_wf : ∀ fk : List (ForkE S), FWf (SOK k) Pl π fk →
    ∃ fs, leapForks p s fk = some fs ∧ FWf (SOK k) Pl π (fs.map Prod.fst) ∧ FWf (SOK k) Pl π (fs.map Prod.snd)
  | [], _ => ⟨[], by unfold leapForks; rfl, by rw [List.map_nil, FWf]; trivial, by rw [List.map_nil, FWf]; trivial⟩
  | ((oy, y), (on, n)) :: rest, hw => by
    rw [FWf] at hw
    obtain ⟨yb, yr, ey, wyb, wyr⟩ := lazyLeap_wf y hw.2.1
    obtain ⟨nb, nr, en, wnb, wnr⟩ := lazyLeap_wf n hw.2.2.1
    obtain ⟨fs, ef, w1, w2⟩ := leapForks_wf rest hw.2.2.2
    refine ⟨(((oy, yb), (on, nb)), ((oy, yr), (on, nr))) :: fs,
      by simp only [leapForks, ey, en, ef, Option.bind_some, Option.map_some], ?_, ?_⟩
    · rw [List.map_cons, FWf]; exact ⟨hw.1, wyb, wnb, w1⟩
    · rw [List.map_cons, FWf]; exact ⟨hw.1, wyr, wnr, w2⟩

theorem leapBonds_wf : ∀ bd : List (Nat × Lazy S), BWf (SOK k) Pl π bd →
    ∃ bs, leapBonds p s bd = some bs ∧ BWf (SOK k) Pl π (bs.map Prod.fst) ∧ BWf (SOK k) Pl π (bs.map Prod.snd)
  | [], _ => ⟨[], by unfold leapBonds; rfl, by rw [List.map_nil, BWf]; trivial, by rw [List.map_nil, BWf]; trivial⟩
  | (o, l) :: rest, hw => by
    rw [BWf] at hw
    obtain ⟨b, r, e, wb, wr⟩ := lazyLeap_wf l hw.2.1
    obtain ⟨bs, eb, w1, w2⟩ := leapBonds_wf rest hw.2.2
    refine ⟨((o, b), (o, r)) :: bs, by simp only [leapBonds, e, eb, Option.bind_some, Option.map_some], ?_, ?_⟩
    · rw [List.map_cons, BWf]; exact ⟨hw.1, wb, w1⟩
    · rw [List.map_cons, BWf]; exact ⟨hw.1, wr, w2⟩
end

end Leap

/-- **The loop of `+leap` returns** over parts with no axis `0`, and what it returns is `LWf`:
the rest and every `by`. -/
theorem leapLoop_wf {Pl : Nat → Prop} {π : Nat → Nat} {k : Nat} (sur : Sure S) (hsur : SOK k sur) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S)), Compiler.PosL pas →
      LWf (SOK k) Pl π lab → (∀ b ∈ bys, LWf (SOK k) Pl π b) →
      ∃ res, leapLoop sur pas lab bys = some res ∧ ∀ rest out, res = some (rest, out) →
        LWf (SOK k) Pl π rest ∧ ∀ b ∈ out, LWf (SOK k) Pl π b
  | [], lab, bys, _, hl, hb => by
    simp only [leapLoop]
    split
    · exact ⟨_, rfl, fun _ _ e => by cases e⟩
    · refine ⟨_, rfl, fun rest out e => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [lwf_iff] at hl
      exact ⟨(lwf_mk _ _ _).mpr ⟨hsur, hl.2.1, hl.2.2⟩, hb⟩
  | (p, s) :: rest, lab, bys, hpos, hl, hb => by
    obtain ⟨b, r, e, wb, wr⟩ :=
      lazyLeap_wf (hpos _ List.mem_cons_self).1 (hpos _ List.mem_cons_self).2 lab hl
    have hrest : Compiler.PosL rest := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [leapLoop, e, Option.bind_some]
    split
    · exact leapLoop_wf sur hsur rest lab bys hrest hl hb
    · exact leapLoop_wf sur hsur rest r (b :: bys) hrest wr (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact wb
        · exact hb y hy)

/-- `RunPre` gives `Bake.NoAx0`: no `%10` of the nomm has axis `0`. -/
theorem noAx0_of_runPre {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mono : Bool} :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd mono sup nm → Bake.NoAx0 nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq sup h.2⟩
  | n0 _ => intro _ _; trivial
  | n1 _ => intro _ _; trivial
  | n2 p q info ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.2.1, ihq sup h.2.2⟩
  | n3 p ihp => intro sup h; rw [RunPre] at h; exact ihp sup h
  | n4 p ihp => intro sup h; rw [RunPre] at h; exact ihp sup h
  | n5 p q ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq sup h.2⟩
  | n6 p q r ihp ihq ihr => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq sup h.2.1, ihr sup h.2.2⟩
  | n7 p q ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq (some p) h.2⟩
  | n10 a v q ihv ihq => intro sup h; rw [RunPre] at h; exact ⟨h.1, ihv sup h.2.1, ihq sup h.2.2⟩
  | n11s tag q body ihq => intro sup h; rw [RunPre] at h; exact ihq sup h
  | n11d tag hh q body ihh ihq => intro sup h; rw [RunPre] at h; exact ⟨ihh sup h.1, ihq sup h.2⟩
  | n12 p q ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq sup h.2⟩
  | mean p b q body k ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.2.1, ihq sup h.2.2⟩

/-- **Phase L of `%6` under `%next`**: on two branches with no `%10` at axis `0`, `+leap` returns
on a well-formed need, what it returns is well-formed, and a second `+leap` of the rest finds
nothing. -/
theorem leapOK_of {q r : Nomm} (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r) : LeapOK S q r := by
  intro k Pl π laz hw
  obtain ⟨pas, hpb, hpos, -⟩ := Compiler.pbt_gate Compiler.passIn_compK q r hq hr
  have tw : LeapTwice laz q r := leap_twice fun pas' ep e he => by
    rw [hpb, Option.some.injEq] at ep
    subst ep
    exact (hpos e he).1
  rw [lwf_iff] at hw
  by_cases he : (laz.fork.isEmpty && laz.bond.isEmpty) = true
  · exact ⟨Option.none, by unfold leap; rw [if_pos he], fun _ _ e => by cases e⟩
  · obtain ⟨res, el, hres⟩ := leapLoop_wf (Pl := Pl) (π := π) laz.sure hw.1 pas (mk Sure.bunt laz.fork laz.bond) []
      hpos ((lwf_mk _ _ _).mpr ⟨sok_bunt k, hw.2.1, hw.2.2⟩) (fun _ h => absurd h List.not_mem_nil)
    have el' : leap laz q r = some res := by unfold leap; rw [if_neg he, hpb, Option.bind_some]; exact el
    refine ⟨res, el', fun rest bys e => ?_⟩
    subst e
    obtain ⟨w1, w2⟩ := hres rest bys rfl
    exact ⟨w1, w2, tw rest bys el'⟩

/-- Phase L at every `%6` of a nomm with `RunPre` (the first premise of `sixT_of`). -/
theorem leapOK_runPre {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mono : Bool} (sup : Option Nomm) (p q r : Nomm)
    (h : RunPre env snd mono sup (Nomm.n6 p q r)) : LeapOK S q r := by
  have h' := noAx0_of_runPre _ sup h
  exact leapOK_of h'.2.1 h'.2.2

/-- The rest of `+leap` keeps the root sure need (track W25). -/
theorem leapLoop_sure (sur : Sure S) : ∀ (ps : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S))
    {rest : Lazy S} {bys' : List (Lazy S)}, leapLoop sur ps lab bys = some (some (rest, bys')) → rest.sure = sur
  | [], lab, bys, rest, bys', e => by
    unfold leapLoop at e
    split at e
    · cases e
    · cases e; rfl
  | (p, s) :: ps, lab, bys, rest, bys', e => by
    unfold leapLoop at e
    cases h : lazyLeap p s lab with
    | none => rw [h] at e; cases e
    | some x =>
      obtain ⟨b, r⟩ := x
      rw [h, Option.bind_some] at e
      repeat' split at e
      all_goals exact leapLoop_sure sur ps _ _ e

theorem leap_sure {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)}
    (e : leap laz q r = some (some (rest, bys))) : rest.sure = laz.sure := by
  unfold leap at e
  split at e
  · cases e
  · cases h : passBoth q r with
    | none => rw [h] at e; cases e
    | some pas => rw [h, Option.bind_some] at e; exact leapLoop_sure _ pas _ [] e

/-- **`+leap` keeps (a-w)** (track W25): its rest has the root of the need, and an entry only at a
label where the need had one. -/
theorem leap_ntat {q r : Nomm} (hL : LeapOK S q r) {k : Nat} {Pl : Nat → Prop} {π : Nat → Nat} {laz rest : Lazy S}
    {bys : List (Lazy S)} (hw : LWf (SOK k) Pl π laz) (e : leap laz q r = some (some (rest, bys))) {x : Nat}
    (hn : NTat laz x) : NTat rest x := by
  by_cases hx : ∃ e ∈ entries laz, e.1 = x
  · exact ntat_none (by rw [leap_sure e]; exact hn hx) x
  · obtain ⟨res, e', hres⟩ := hL k _ π laz (LWf.entries_and (Q := (· ≠ x)) laz hw fun e he h => hx ⟨e, he, h⟩)
    rw [e] at e'
    cases e'
    exact fun ⟨e, he, h⟩ => absurd h ((lwf_nodes rest (hres rest bys rfl).1).2 e he).1.2

#check @leap_ntat

end Comp
end SkaModel
end Formalization
