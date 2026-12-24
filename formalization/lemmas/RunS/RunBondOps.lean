import lemmas.RunS.RunSoftCut
import lemmas.RunS.RunFlow
import lemmas.RunS.RunCopyNeed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Ops in front of the block of a bond, against requests at soft labels (track RN1, 2026-12-15)

`+lerf` at a soft entry (Hoon lines 4912 to 4924) puts moves in front of the body of the block of the bond of the
call and retires the label.  In `RunS` the block of a bond cuts the nouns of the requests at its labels on entry,
before its body.  So on the one side the cut holds the noun of the entry, and on the other side the cut does not
and the moves run after it.  This file has the layer for it.

1. `Loc`: a function on stores that writes registers of a set only, each from what it held.  Two such functions
   on sets apart commute at every register (`Loc.swap`).  `fillOwnC_loc`, `fillTries_loc`.
2. `FillRelK`, `Hook.RespK`: the hooks of two sides at a block, the code side with the ops `K` after its hook.
   `blockRestX_respK`: one block.  `lead_hookK`: the premise of `runSoft_lead` at such a block.
3. `MovesCut`: the ops `K` do what the cut of the nouns `G` does, and no try of the cut fails.
   `MovesCut.nil`, `MovesCut.append`.
4. `softX_respK`: **the hooks of two states at the block of a bond**, the first with the nouns `G` among the
   requests at its labels, the second without them and with ops in front of the block that are `MovesCut` for
   `G`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Functions on stores that write a set of registers -/

/-- `f` writes registers of `D` only, and what it leaves in a register depends only on what the register held. -/
structure Loc (D : Nat → Prop) (f : Regs → Regs) : Prop where
  out : ∀ m x, ¬ D x → HoonMap.get (f m) x = HoonMap.get m x
  loc : ∀ m m' x, HoonMap.get m x = HoonMap.get m' x → HoonMap.get (f m) x = HoonMap.get (f m') x

theorem Loc.id (D : Nat → Prop) : Loc D (fun m => m) := ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩

theorem Loc.comp {D : Nat → Prop} {f g : Regs → Regs} (hf : Loc D f) (hg : Loc D g) : Loc D (fun m => g (f m)) :=
  ⟨fun m x hx => (hg.out _ x hx).trans (hf.out m x hx), fun m m' x h => hg.loc _ _ x (hf.loc m m' x h)⟩

theorem Loc.mono {D E : Nat → Prop} {f : Regs → Regs} (hf : Loc D f) (h : ∀ x, D x → E x) : Loc E f :=
  ⟨fun m x hx => hf.out m x (fun hd => hx (h x hd)), hf.loc⟩

/-- **Two functions that write sets apart commute at every register.** -/
theorem Loc.swap {D E : Nat → Prop} {f g : Regs → Regs} (hf : Loc D f) (hg : Loc E g) (hDE : ∀ x, D x → ¬ E x)
    (m : Regs) (x : Nat) : HoonMap.get (g (f m)) x = HoonMap.get (f (g m)) x := by
  by_cases hd : D x
  · rw [hg.out _ x (hDE x hd)]
    exact hf.loc m (g m) x (hg.out m x (hDE x hd)).symm
  · rw [hf.out (g m) x hd]
    exact hg.loc _ _ x (hf.out m x hd)

/-- Under a function that reads each register from itself, two stores that are the same at a register stay so. -/
theorem Loc.ctx {D : Nat → Prop} {h : Regs → Regs} (hh : Loc D h) {a b : Regs}
    (hab : ∀ x, HoonMap.get a x = HoonMap.get b x) (x : Nat) : HoonMap.get (h a) x = HoonMap.get (h b) x :=
  hh.loc a b x (hab x)

theorem fillOwnC_cons (cal : List Nat) (x : Nat × Noun) (own : List (Nat × Noun)) (m : Regs) :
    fillOwnC cal (x :: own) m = fillOwnC cal own (if cal.contains x.1 then HoonMap.put m x.1 (some x.2) else m) := rfl

theorem fillOwnC_append (cal : List Nat) (a b : List (Nat × Noun)) (m : Regs) :
    fillOwnC cal (a ++ b) m = fillOwnC cal b (fillOwnC cal a m) := by
  unfold fillOwnC; rw [List.foldl_append]

theorem fillTries_append (a b : List (Nat × Noun × Need)) (m : Regs) :
    fillTries (a ++ b) m = fillTries b (fillTries a m) := by
  unfold fillTries; rw [List.foldl_append]

/-- `fillOwnC` writes the registers of its list. -/
theorem fillOwnC_loc (cal : List Nat) : ∀ (own : List (Nat × Noun)),
    Loc (fun x => ∃ y ∈ own, y.1 = x) (fillOwnC cal own)
  | [] => ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | y :: own => by
    have ih := fillOwnC_loc cal own
    constructor
    · intro m x hx
      rw [fillOwnC_cons, ih.out _ x (fun ⟨z, hz, e⟩ => hx ⟨z, List.mem_cons_of_mem _ hz, e⟩)]
      split
      · rw [HoonMap.get_put, if_neg (fun e => hx ⟨y, List.mem_cons_self .., e.symm⟩)]
      · rfl
    · intro m m' x h
      rw [fillOwnC_cons, fillOwnC_cons]
      refine ih.loc _ _ x ?_
      split
      · rw [HoonMap.get_put, HoonMap.get_put]
        split
        · rfl
        · exact h
      · exact h

/-- One try. -/
def tryStep (t : Nat × Noun × Need) (m : Regs) : Regs :=
  match fillNeed whole t.2.2 t.2.1 m with
  | some m' => m'
  | Option.none => rests (fun _ => A 0) (flattenNeed t.2.2) m

theorem fillTries_cons (t : Nat × Noun × Need) (tries : List (Nat × Noun × Need)) (m : Regs) :
    fillTries (t :: tries) m = fillTries tries (tryStep t m) := rfl

theorem tryStep_loc (t : Nat × Noun × Need) : Loc (fun x => x ∈ flattenNeed t.2.2) (tryStep t) := by
  constructor
  · intro m x hx
    unfold tryStep
    cases e : fillNeed whole t.2.2 t.2.1 m with
    | none => exact rests_get _ _ m x hx
    | some a => exact fillNeed_get whole t.2.2 t.2.1 m a e x hx
  · intro m m' x h
    unfold tryStep
    have h1 := fillNeed_isSome whole t.2.2 t.2.1 m
    have h2 := fillNeed_isSome whole t.2.2 t.2.1 m'
    cases e : fillNeed whole t.2.2 t.2.1 m with
    | none =>
      cases e' : fillNeed whole t.2.2 t.2.1 m' with
      | none => exact rests_rel _ _ m m' x (Or.inr h)
      | some a' => rw [e] at h1; rw [e', ← h1] at h2; cases h2
    | some a =>
      cases e' : fillNeed whole t.2.2 t.2.1 m' with
      | none => rw [e] at h1; rw [e', ← h1] at h2; cases h2
      | some a' => exact fillNeed_rel whole t.2.2 t.2.1 m m' a a' e e' x (Or.inr h)

/-- `fillTries` writes the registers of the needs of its tries. -/
theorem fillTries_loc : ∀ (tries : List (Nat × Noun × Need)),
    Loc (fun x => ∃ t ∈ tries, x ∈ flattenNeed t.2.2) (fillTries tries)
  | [] => ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | t :: tries => by
    have ih := (fillTries_loc tries).mono (E := fun x => ∃ t' ∈ t :: tries, x ∈ flattenNeed t'.2.2)
      (fun x ⟨z, hz, e⟩ => ⟨z, List.mem_cons_of_mem _ hz, e⟩)
    have h1 := (tryStep_loc t).mono (E := fun x => ∃ t' ∈ t :: tries, x ∈ flattenNeed t'.2.2)
      (fun x hx => ⟨t, List.mem_cons_self .., hx⟩)
    exact h1.comp ih

/-! ## 2. A block with ops in front, after a hook -/

/-- What the hooks of the two sides give on entry, the code side with the ops `K` after its hook: both stuck, both
a crash, or the ops return on the code side's store with stores that agree below `N`, the code side's meeting
`P`. -/
def FillRelK (O : Oracle σ) (scry : Noun) (N : Nat) (P : Regs → Prop) (K : List Pole) (st : σ) (tr : Trace) :
    Option (Option Regs) → Option (Option Regs) → Prop
  | none, none => True
  | some none, some none => True
  | some (some b), some (some b') =>
      ∃ m3' u, runOps O scry st b' tr K = some (Tone.zero u, m3', tr, st) ∧ Agree N b m3' ∧ P m3'
  | _, _ => False

/-- **The hooks of the two sides at the block `o`, the code side with the ops `K` in front of the body.** -/
structure Hook.RespK (O : Oracle σ) (scry : Noun) (N : Nat) (P : Regs → Prop) (J : Jmp → Prop) (K : List Pole)
    (X X' : Hook σ) (o : Nat) : Prop where
  fill : ∀ (st : σ) (tr : Trace) a a', Agree N a a' → P a' →
    FillRelK O scry N P K st tr (X.fill o a) (X'.fill o a')
  jump : ∀ (st : σ) (tr : Trace) a a', Agree N a a' → P a' → JumpRel N P J (X.jump o st a tr) (X'.jump o st a' tr)

/-- **A block with the ops `K` in front on the code side, with hooks that respect the stores up to `K`.** -/
theorem blockRestX_respK {N : Nat} {P : Regs → Prop} (hP : Stable N P) {J : Jmp → Prop} (O : Oracle σ)
    (scry : Noun) {X X' : Hook σ} {o : Nat} {K : List Pole} (hX : Hook.RespK O scry N P J K X X' o) (b : Blob)
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N) (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N)
    (rqs rqs' : List Req) (st : σ) (tr : Trace) (a a' : Regs)
    (hE : EntryRel O scry N P [] st tr (fills a rqs) a' rqs') :
    ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin ∨ J j)
      (blockRestX O scry X o b rqs st tr a) (blockRestX O scry X' o ⟨b.par, K ++ b.body, b.fin⟩ rqs' st tr a') := by
  unfold blockRestX
  unfold EntryRel at hE
  unfold fills at hE
  cases e : List.foldlM fillReq a rqs with
  | none =>
    rw [e] at hE
    rcases hE with h1 | ⟨m2', m3', h1, h2⟩
    · rw [h1]; exact rfl
    · simp [runOps] at h2
  | some m2 =>
    rw [e] at hE
    obtain ⟨m2', m3', h1, h2, hA, hPm⟩ := hE
    have e3 : m3' = m2' := by
      simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h2
      exact h2.2.1.symm
    subst e3
    rw [h1]
    simp only
    unfold restX
    have hf := hX.fill st tr m2 m3' hA hPm
    cases f1 : X.fill o m2 with
    | none =>
      cases f2 : X'.fill o m3' with
      | none => trivial
      | some y => rw [f1, f2] at hf; exact hf.elim
    | some en =>
      cases f2 : X'.fill o m3' with
      | none => rw [f1, f2] at hf; cases en <;> exact hf.elim
      | some en' =>
        rw [f1, f2] at hf
        simp only [Option.bind_some]
        cases en with
        | none =>
          cases en' with
          | none => exact rfl
          | some _ => exact hf.elim
        | some r3 =>
          cases en' with
          | none => exact hf.elim
          | some r3' =>
            obtain ⟨r4', u, hK, hA3, hP3⟩ := hf
            simp only
            rw [runOps_append, hK]
            simp only [Option.bind_some]
            rcases (runOps_agree O scry b.body hbody st r3 r4' tr hA3).cases with
              ⟨g1, g2⟩ | ⟨t, c, c', tr1, st1, g1, g2, hC, hV, hV'⟩
            · rw [g1, g2]; trivial
            · rw [g1, g2]
              simp only [Option.bind_some]
              cases t with
              | zero v =>
                simp only
                have hPc : P c' := hP _ _ hP3 hV'
                have hj := hX.jump st1 tr1 c c' hC hPc
                cases j1 : X.jump o st1 c tr1 with
                | none =>
                  cases j2 : X'.jump o st1 c' tr1 with
                  | none => trivial
                  | some y => rw [j1, j2] at hj; exact hj.elim
                | some w =>
                  cases j2 : X'.jump o st1 c' tr1 with
                  | none => rw [j1, j2] at hj; cases w <;> exact hj.elim
                  | some w' =>
                    rw [j1, j2] at hj
                    simp only [Option.bind_some]
                    cases w with
                    | none =>
                      cases w' with
                      | none =>
                        exact ORel.mono (fun x x' hx => by rw [hx.1, hx.2]; exact ⟨hC, hPc⟩) (fun _ hj => Or.inl hj)
                          (finStep_agree hC O scry b.fin st1 tr1 hfin)
                      | some _ => exact hj.elim
                    | some y =>
                      cases w' with
                      | none => exact hj.elim
                      | some y' =>
                        exact ORel.mono (R := fun b b' => Agree N b b' ∧ P b') (J := J) (fun _ _ h => h)
                          (fun _ h => Or.inr h) (x := some y) (y := some y') hj
              | one v => exact rfl
              | two v => exact rfl

/-- **The premise of `runSoft_lead` at the block of a bond that the code side holds with the ops `K` in front**,
where the two hooks respect the stores up to `K` (`Hook.RespK`). -/
theorem lead_hookK {N : Nat} {P : Regs → Prop} (hP : Stable N P) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    {X X' : Hook σ} {rq rq' : List Req} (Cn : Nat → Prop) (C : Jmp → Prop) (j : Jmp) (b : Blob) (K : List Pole)
    (hb : HoonMap.get bl j.there = some b) (hb' : HoonMap.get bl' j.there = some ⟨b.par, K ++ b.body, b.fin⟩)
    (hreg : RegsBelow N b)
    (hj : ∀ r ∈ j.args.filterMap id, r < N) (hcl : ∀ j' ∈ Opt.getJmps b.fin, C j')
    (hcl2 : ∀ j' : Jmp, Cn j'.there → j'.args = [] → C j')
    (hX : Hook.RespK O scry N P (fun j => Cn j.there ∧ j.args = []) K X X' j.there)
    (st : σ) (m m' : Regs) (tr : Trace) (hA : Agree N m m') (hPm : P m')
    (hE : ∀ a a', Agree N a a' → P a' →
      EntryRel O scry N P [] st tr (fills a (rq.filter (·.o == j.there))) a' (rq'.filter (·.o == j.there))) :
    (((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = none ∧
      runSoft O bl' X' rq' scry st m' tr j = none) ∨
    ∃ x b' x1 y,
      ((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = some x ∧
      HoonMap.get bl' j.there = some b' ∧
      stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j = some x1 ∧
      Flow O scry bl' X' rq' x1 y ∧ BRel (fun a a' => Agree N a a' ∧ P a') C x y := by
  refine lead_same C j b ⟨b.par, K ++ b.body, b.fin⟩ hb hb' st m m' tr ?_
  rw [stepX_rest, stepX_rest]
  rcases (evalPass_agree j.args b.par m m' hA hj hreg.par).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA', hV, hV'⟩
  · rw [e1, e2]; trivial
  · show ORel _ _ ((evalPass j.args b.par m).bind _) ((evalPass j.args b.par m').bind _)
    rw [e1, e2]
    have h := blockRestX_respK hP O scry hX b hreg.body hreg.fin _ _ st tr a a' (hE a a' hA' (hP _ _ hPm hV'))
    refine ORel.mono (fun _ _ h => h) (fun j' hj' => ?_) h
    rcases hj' with hj' | ⟨hj', ha⟩
    · exact hcl j' hj'
    · exact hcl2 j' hj' ha

theorem fillOwn_cons (x : Nat × Noun) (own : List (Nat × Noun)) (m : Regs) :
    fillOwn (x :: own) m = fillOwn own (HoonMap.put m x.1 (some x.2)) := rfl

theorem fillOwn_append (a b : List (Nat × Noun)) (m : Regs) : fillOwn (a ++ b) m = fillOwn b (fillOwn a m) := by
  unfold fillOwn; rw [List.foldl_append]

/-- `fillOwn` writes the registers of its list. -/
theorem fillOwn_loc : ∀ (own : List (Nat × Noun)), Loc (fun x => ∃ y ∈ own, y.1 = x) (fillOwn own)
  | [] => ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | y :: own => by
    have ih := fillOwn_loc own
    constructor
    · intro m x hx
      show HoonMap.get (fillOwn own (HoonMap.put m y.1 (some y.2))) x = _
      rw [ih.out _ x (fun ⟨z, hz, e⟩ => hx ⟨z, List.mem_cons_of_mem _ hz, e⟩), HoonMap.get_put,
        if_neg (fun e => hx ⟨y, List.mem_cons_self .., e.symm⟩)]
    · intro m m' x h
      show HoonMap.get (fillOwn own (HoonMap.put m y.1 (some y.2))) x =
        HoonMap.get (fillOwn own (HoonMap.put m' y.1 (some y.2))) x
      refine ih.loc _ _ x ?_
      rw [HoonMap.get_put, HoonMap.get_put]
      split
      · rfl
      · exact h

/-! ## 3. Ops that do what a cut does -/

/-- The registers of the needs of a list of nouns. -/
def TReg (G : List Taken) (x : Nat) : Prop := ∃ t ∈ G, x ∈ flattenNeed t.ned

theorem cut_own_loc (cal : List Nat) {sur : NeedOrd} {k : Sock} {G : List Taken} {c : Cut}
    (h : cutAll sur k G = some c) : Loc (TReg G) (fillOwnC cal c.own) :=
  (fillOwnC_loc cal c.own).mono (fun x ⟨y, hy, e⟩ => by rw [← e]; exact cutAll_own_regs h y hy)

theorem cut_tries_loc {sur : NeedOrd} {k : Sock} {G : List Taken} {c : Cut}
    (h : cutAll sur k G = some c) : Loc (TReg G) (fillTries c.tries) :=
  (fillTries_loc c.tries).mono (fun x ⟨t, ht, hx⟩ => cutAll_regs h t ht x hx)

/-- **The ops `K` do what the cut of the nouns `G` does.**  The cut of `G` is there and none of its tries fails.
On stores that agree below `N`, the code side's meeting `P`, the ops return on the code side's store, with a
store that agrees below `N` with the store that the cut fills, and meets `P`. -/
def MovesCut (N : Nat) (P : Regs → Prop) (cal : List Nat) (sur : NeedOrd) (k : Sock) (K : List Pole)
    (G : List Taken) : Prop :=
  ∃ c, cutAll sur k G = some c ∧ (∀ t ∈ c.tries, tryFails t = false) ∧
    ∀ m m', Agree N m m' → P m' →
      ∃ m3', lopS K m' = some m3' ∧ Agree N (fillTries c.tries (fillOwnC cal c.own m)) m3' ∧ P m3'

theorem cutAll_nil (sur : NeedOrd) (k : Sock) : cutAll sur k [] = some ⟨[], []⟩ := rfl

theorem MovesCut.nil (N : Nat) (P : Regs → Prop) (cal : List Nat) (sur : NeedOrd) (k : Sock) :
    MovesCut N P cal sur k [] [] :=
  ⟨⟨[], []⟩, cutAll_nil sur k, fun t ht => (by cases ht), fun m m' hA hp => ⟨m', rfl, hA, hp⟩⟩

/-- **Two lists of ops for two lists of nouns apart in their registers**: the ops put later run first. -/
theorem MovesCut.append {N : Nat} {P : Regs → Prop} {cal : List Nat} {sur : NeedOrd} {k : Sock}
    {K1 K2 : List Pole} {G1 G2 : List Taken} (h1 : MovesCut N P cal sur k K1 G1)
    (h2 : MovesCut N P cal sur k K2 G2) (hap : ∀ x, TReg G1 x → ¬ TReg G2 x) :
    MovesCut N P cal sur k (K2 ++ K1) (G1 ++ G2) := by
  obtain ⟨c1, hc1, hf1, hs1⟩ := h1
  obtain ⟨c2, hc2, hf2, hs2⟩ := h2
  refine ⟨⟨c1.own ++ c2.own, c1.tries ++ c2.tries⟩, by rw [cutAll_append, hc1, hc2]; rfl, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hf1 t ht
    · exact hf2 t ht
  · intro m m' hA hp
    obtain ⟨m3', e3, hA3, hp3⟩ := hs2 m m' hA hp
    obtain ⟨m4', e4, hA4, hp4⟩ := hs1 _ m3' hA3 hp3
    refine ⟨m4', by rw [lopS_append, e3]; exact e4, ?_, hp4⟩
    have o1 := cut_own_loc cal hc1
    have t1 := cut_tries_loc hc1
    have o2 := cut_own_loc cal hc2
    have t2 := cut_tries_loc hc2
    have E : ∀ x, HoonMap.get (fillTries (c1.tries ++ c2.tries) (fillOwnC cal (c1.own ++ c2.own) m)) x =
        HoonMap.get (fillTries c1.tries (fillOwnC cal c1.own (fillTries c2.tries (fillOwnC cal c2.own m)))) x := by
      intro x
      rw [fillTries_append, fillOwnC_append]
      have a1 : ∀ y, HoonMap.get (fillOwnC cal c2.own (fillOwnC cal c1.own m)) y =
          HoonMap.get (fillOwnC cal c1.own (fillOwnC cal c2.own m)) y := fun y => Loc.swap o1 o2 hap m y
      have a2 := Loc.ctx t2 (Loc.ctx t1 a1) x
      rw [a2]
      exact Loc.swap (o1.comp t1) t2 hap (fillOwnC cal c2.own m) x
    intro x hx
    rw [hA4 x hx, E x]

/-! ## 4. The hooks of two states at the block of a bond, moves for some of the nouns -/

/-- After the cut at the block of a bond: the callee on the subject of the failed tries `tom`, or the
terminator when none failed. -/
def jumpTom (O : Oracle σ) (scry : Noun) (e : SoftCall) (st : σ) (m : Regs) (tr : Trace) (tom : List (Nat × Noun)) :
    Option (Option (BOut σ)) :=
  if tom = [] then some Option.none else
  (subjectOf tom m e.ned 1 (softKno e)).bind fun S =>
    if e.kin = 1 then (O.call st e.b true [S] tr scry).map fun r => some (Sum.inl r)
    else if e.kin = 0 then
      (O.call st e.b true [S] tr scry).bind fun r =>
        (afterCall r.2 m tr e.pro r.1).map fun x =>
          some (match x.1 with
            | Tone.zero _ => Sum.inr (x.2.2.2, x.2.1, x.2.2.1, jmp0 e.out)
            | _ => Sum.inl (x.1, x.2.2.2))
    else if e.kin = 2 then some (some (Sum.inr (st, m, (Tag.mean, S) :: tr, jmp0 e.out)))
    else Option.none

theorem softJump_eq (O : Oracle σ) (scry : Noun) (s : GenSf TM) (rq : List Req) (o : Nat) (e : SoftCall) (st : σ)
    (m : Regs) (tr : Trace) :
    softJump O scry s rq o e st m tr = (takenAt s rq o e m).bind fun ts =>
      (cutAll e.sur e.b.less ts).bind fun c =>
        jumpTom O scry e st m tr ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) := rfl

/-- The step after the cut on two stores that agree below `N`. -/
theorem jumpTom_rel {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun) (e : SoftCall)
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → e.pro < N)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) (st : σ) (tr : Trace) (a a' : Regs) (hA : Agree N a a')
    (hPa : P a') (tom : List (Nat × Noun)) :
    JumpRel N P J (jumpTom O scry e st a tr tom) (jumpTom O scry e st a' tr tom) := by
  unfold jumpTom
  split
  · trivial
  · rw [subjectOf_agree hA _ e.ned 1 (softKno e) hned]
    cases hS : subjectOf tom a e.ned 1 (softKno e) with
    | none => trivial
    | some S =>
      simp only [Option.bind_some]
      by_cases hk1 : e.kin = 1
      · simp only [if_pos hk1]
        cases O.call st e.b true [S] tr scry with
        | none => trivial
        | some r => exact rfl
      · simp only [if_neg hk1]
        by_cases hk0 : e.kin = 0
        · simp only [if_pos hk0]
          cases O.call st e.b true [S] tr scry with
          | none => trivial
          | some r =>
            simp only [Option.bind_some]
            rcases (afterCall_agree hA r.2 tr (hpro hk0) r.1).cases with
              ⟨g1, g2⟩ | ⟨t, b, b', tr1, st1, g1, g2, hB, hV, hV'⟩
            · rw [g1, g2]; trivial
            · rw [g1, g2]
              simp only [Option.map_some]
              cases t with
              | zero v => exact ⟨rfl, rfl, rfl, ⟨hB, hP _ _ hPa hV'⟩, hJ hk1⟩
              | one v => exact rfl
              | two v => exact rfl
        · simp only [if_neg hk0]
          by_cases hk2 : e.kin = 2
          · simp only [if_pos hk2]
            exact ⟨rfl, rfl, rfl, ⟨hA, hPa⟩, hJ hk1⟩
          · simp only [if_neg hk2]; trivial

/-- The nouns of the recorded requests have the needs of the recorded requests. -/
theorem takeRec_regs {u : Nat → Nat} {a : Regs} {req : List (Nat × Need × Nat × Nat)} {A : List Taken}
    (h : req.mapM (takeRec u a) = some A) : ∀ t ∈ A, ∃ x ∈ req, t.ned = x.2.1 := by
  intro t ht
  obtain ⟨x, hx, hf⟩ := mapM_mem h t ht
  unfold takeRec at hf
  split at hf
  · cases hv : read (u x.1) a with
    | none => rw [hv] at hf; cases hf
    | some v =>
      rw [hv] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      exact ⟨x, hx, rfl⟩
  · cases hf

/-- **The hooks of two states at the block of the bond of a soft call that both have**, the first with the
nouns `G` in front of the requests at its labels, the second without them and with the ops `K` in front of the
body of the block, when `K` does what the cut of `G` does (`MovesCut`) and the registers of the needs of `G` are
apart from those of the recorded requests and of the other requests at the labels. -/
theorem softX_respK {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall} {K : List Pole} {G : List Taken}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some e)
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1)
    (hp : pend s rq o = (pend s' rq' o).map fun R => G ++ R)
    (hsrc : ∀ x ∈ e.req, unproxy s.g.cond x.1 < N)
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → e.pro < N)
    (hreq : ∀ x ∈ e.req, ∀ r ∈ flattenNeed x.2.1, r < N)
    (hpend : ∀ ts, pend s' rq' o = some ts → ∀ t ∈ ts, ∀ r ∈ flattenNeed t.ned, r < N)
    (hK : MovesCut N P (List.range N) e.sur e.b.less K G)
    (hGr : ∀ x, TReg G x → ∀ y ∈ e.req, x ∉ flattenNeed y.2.1)
    (hGp : ∀ ts, pend s' rq' o = some ts → ∀ x, TReg G x → ¬ TReg ts x)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.RespK O scry N P J K (softX O scry s rq) (softX O scry s' rq') o := by
  obtain ⟨cG, hcG, hfG, hsG⟩ := hK
  have hrec : ∀ a a', Agree N a a' → e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a') =
      e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
    intro a a' hA
    refine mapM_congr_mem (fun x hx => ?_)
    unfold takeRec
    rw [hu x (List.mem_reverse.1 hx), read_agree hA (hsrc x (List.mem_reverse.1 hx))]
  constructor
  · intro st tr a a' hA hPa
    simp only [softX, he, he', softFill]
    rw [takenAt_eq, takenAt_eq, hrec a a' hA, hp]
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases hR : pend s' rq' o with
      | none => trivial
      | some R =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, hcG]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcR : cutAll e.sur e.b.less R with
          | none => trivial
          | some cR =>
            simp only [Option.map_some, Option.bind_some]
            have hAr : ∀ x, TReg A1 x → x < N ∧ ¬ TReg G x := by
              intro x ⟨t, ht, hx⟩
              obtain ⟨y, hy, hn⟩ := takeRec_regs hA1 t ht
              rw [hn] at hx
              exact ⟨hreq y (List.mem_reverse.1 hy) x hx, fun hg => hGr x hg y (List.mem_reverse.1 hy) hx⟩
            have hRr : ∀ x, TReg R x → x < N ∧ ¬ TReg G x := by
              intro x ⟨t, ht, hx⟩
              exact ⟨hpend R hR t ht x hx, fun hg => hGp R hR x hg ⟨t, ht, hx⟩⟩
            have oA := cut_own_loc (List.range N) hcA
            have tA := cut_tries_loc hcA
            have oG := cut_own_loc (List.range N) hcG
            have tG := cut_tries_loc hcG
            have oR := cut_own_loc (List.range N) hcR
            have tR := cut_tries_loc hcR
            have hGA : ∀ x, TReg G x → ¬ TReg A1 x := fun x hg ha => (hAr x ha).2 hg
            have hGR : ∀ x, TReg G x → ¬ TReg R x := fun x hg hr => (hRr x hr).2 hg
            -- the store of the cut without `G`, on the two sides
            have hbase : Agree N (fillTries (cA.tries ++ cR.tries) (fillOwnC (List.range N) (cA.own ++ cR.own) a))
                (fillTries (cA.tries ++ cR.tries) (fillOwn (cA.own ++ cR.own) a')) :=
              fillTries_agree _ _ _ ((fillOwnC_agree _ _ _ _ hA).trans (fillOwn_C _ a').symm)
            have hPb : P (fillTries (cA.tries ++ cR.tries) (fillOwn (cA.own ++ cR.own) a')) := by
              refine hP _ _ hPa ((fillOwn_above _ a' (fun y hy => ?_)).trans
                (fillTries_above _ _ (fun t htt r hr => ?_)))
              · rcases List.mem_append.1 hy with hy | hy
                · exact (hAr _ (cutAll_own_regs hcA y hy)).1
                · exact (hRr _ (cutAll_own_regs hcR y hy)).1
              · rcases List.mem_append.1 htt with htt | htt
                · exact (hAr r (cutAll_regs hcA t htt r hr)).1
                · exact (hRr r (cutAll_regs hcR t htt r hr)).1
            obtain ⟨m3', el, hA3, hP3⟩ := hsG _ _ hbase hPb
            refine ⟨m3', A 0, runOps_lopS O scry st tr K _ _ el, ?_, hP3⟩
            have E : ∀ x, HoonMap.get (fillTries (cA.tries ++ (cG.tries ++ cR.tries))
                  (fillOwnC (List.range N) (cA.own ++ (cG.own ++ cR.own)) a)) x =
                HoonMap.get (fillTries cG.tries (fillOwnC (List.range N) cG.own
                  (fillTries (cA.tries ++ cR.tries) (fillOwnC (List.range N) (cA.own ++ cR.own) a)))) x := by
              intro x
              rw [fillTries_append, fillTries_append, fillOwnC_append, fillOwnC_append, fillTries_append,
                fillOwnC_append]
              -- the own registers of `G` after those of the rest
              have a1 : ∀ y, HoonMap.get (fillOwnC (List.range N) cR.own (fillOwnC (List.range N) cG.own
                    (fillOwnC (List.range N) cA.own a))) y =
                  HoonMap.get (fillOwnC (List.range N) cG.own (fillOwnC (List.range N) cR.own
                    (fillOwnC (List.range N) cA.own a))) y := fun y => Loc.swap oG oR hGR _ y
              have a2 := fun y => Loc.ctx tA a1 y
              -- the own registers of `G` after the tries of the recorded requests
              have a3 : ∀ y, HoonMap.get (fillTries cA.tries (fillOwnC (List.range N) cG.own
                    (fillOwnC (List.range N) cR.own (fillOwnC (List.range N) cA.own a)))) y =
                  HoonMap.get (fillOwnC (List.range N) cG.own (fillTries cA.tries
                    (fillOwnC (List.range N) cR.own (fillOwnC (List.range N) cA.own a)))) y :=
                fun y => Loc.swap oG tA hGA _ y
              have a4 : ∀ y, HoonMap.get (fillTries cA.tries (fillOwnC (List.range N) cR.own
                    (fillOwnC (List.range N) cG.own (fillOwnC (List.range N) cA.own a)))) y =
                  HoonMap.get (fillOwnC (List.range N) cG.own (fillTries cA.tries
                    (fillOwnC (List.range N) cR.own (fillOwnC (List.range N) cA.own a)))) y :=
                fun y => (a2 y).trans (a3 y)
              have a5 := Loc.ctx tR (fun y => Loc.ctx tG a4 y) x
              rw [a5]
              exact Loc.swap (oG.comp tG) tR hGR _ x
            intro x hx
            rw [hA3 x hx, ← E x]
            exact fillTries_agree _ _ _ (fillOwn_C _ a) x hx
  · intro st tr a a' hA hPa
    simp only [softX, he, he']
    rw [softJump_eq, softJump_eq, takenAt_eq, takenAt_eq, hrec a a' hA, hp]
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases hR : pend s' rq' o with
      | none => trivial
      | some R =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, hcG]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcR : cutAll e.sur e.b.less R with
          | none => trivial
          | some cR =>
            simp only [Option.map_some, Option.bind_some]
            have hnil : cG.tries.filter tryFails = [] :=
              List.filter_eq_nil_iff.2 (fun t ht => by rw [hfG t ht]; simp)
            have htom : (cA.tries ++ (cG.tries ++ cR.tries)).filter tryFails =
                (cA.tries ++ cR.tries).filter tryFails := by
              rw [List.filter_append, List.filter_append, hnil, List.nil_append, List.filter_append]
            rw [htom]
            exact jumpTom_rel hP O scry e hned hpro J hJ st tr a a' hA hPa _

end Formalization.SkaModel.RunSpec
