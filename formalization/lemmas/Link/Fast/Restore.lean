import lemmas.Link.Fast.Roll
import lemmas.Link.Fast.JugRead
import lemmas.Link.Gen.ColeUpd.L2

/-!
# `+ska-cole-restore` in a `%fast` poke with a reset (track FAST, run one, 2026-12-24)

```hoon
++  ska-cole-restore                                         ::  Hoon 1395
  |=  [lon=long-ska hot=(set ring)]
  =.  cole.jets.lon  [~ ~]
  =.  pend.jets.lon  ~
  (ska-cole-update lon ~(key by code.lon) hot)
```

The row `Gen.ColeUpd.«s8/ska-cole-restore».l2` (helper k22) is against `Link.coleRestoreR`, on typed registrations,
with the pair `[call back]` as a `ColeM`; `Link.coleRestoreR_call` says that its `call` is the model's
`Total.coleRestore`.  The model of the `%fast` poke (`Total.fastPokeN`) has `call` only, on registrations that are
nouns, and the state bridge writes `back.cole` as `Jug.backNoun call` (the inverse jug).  Here is the link in the
form track GATE asked for (G9), in plain `nock` at the pill's `ana`:

* `jug_ext`: two jugs with no empty set and the same members are equal; `noEmp_invJu`;
* `BackInv`, `backInv_step`, `backInv_fold`: the fold of `+ska-cole-update` keeps "`back` is the inverse of `call`"
  (`Compiler.ColeCohM`), with no hypothesis on the list of bells: a bell met twice gets the ring it has (the
  matcher is a function of the bell and of registrations that the fold does not change), so the second
  `+cole-put` changes nothing;
* **`back_eq_invJu`**: so `back` of the product IS `Jug.invJu call`;
* `restore_nock`: the row at `ana`, its `den`, `hl1`, `hl2`, `hlib` premises paid by the kernel;
* **`coleRestore_link`**: on registrations with `Total.RGN` (their `core` and `arms` read as typed jugs,
  `JugRead.lean`), where the model's `coleUpdate` returns `cole`, the Nock of the gate on
  `[long-ska ~]` returns the bridge's noun of the model's new `long-ska`, `pend.jets` emptied.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Fast

open Nock Pill Hoon SkaModel Formalization.SkaModel.Total Formalization.Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.Compiler.FastC Formalization.Compiler.FastM
open Formalization.SkaModel.Frame Formalization.SkaModel.Top Formalization.SkaModel.Jug
open Formalization.SkaModel.Glue (libP)

/-! ## Jugs with no empty set are determined by their members -/

section JugExt

variable {κ ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq ν] [TKey ν]

/-- No key of the jug holds an empty set. -/
def NoEmp (a : FinMap κ (FinMap ν Unit)) : Prop := ∀ k s, a.1 k = some s → ∃ v, s.1 v = some ()

theorem memJu_iff (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) :
    memJu a k v ↔ ∃ s, a.1 k = some s ∧ s.1 v = some () := by
  show ((a.1 k).getD FinMap.empty).1 v = some () ↔ _
  cases a.1 k with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨s, h, -⟩; cases h
  | some s =>
    constructor
    · intro h; exact ⟨s, rfl, h⟩
    · rintro ⟨s', h, hv⟩; cases h; exact hv

/-- **Two jugs with no empty set and the same members are equal.** -/
theorem jug_ext {a b : FinMap κ (FinMap ν Unit)} (ha : NoEmp a) (hb : NoEmp b)
    (h : ∀ k v, memJu a k v ↔ memJu b k v) : a = b := by
  have key : ∀ {a b : FinMap κ (FinMap ν Unit)}, NoEmp b → (∀ k v, memJu a k v ↔ memJu b k v) →
      ∀ k t, b.1 k = some t → ∃ s, a.1 k = some s ∧ ∀ v, t.1 v = some () → s.1 v = some () := by
    intro a b hb h k t eb
    obtain ⟨v0, hv0⟩ := hb k t eb
    obtain ⟨s, hs, -⟩ := (memJu_iff a k v0).mp ((h k v0).mpr ((memJu_iff b k v0).mpr ⟨t, eb, hv0⟩))
    refine ⟨s, hs, fun v hv => ?_⟩
    obtain ⟨s', hs', hv'⟩ := (memJu_iff a k v).mp ((h k v).mpr ((memJu_iff b k v).mpr ⟨t, eb, hv⟩))
    rw [hs] at hs'
    cases hs'
    exact hv'
  apply Subtype.ext
  funext k
  cases ea : a.1 k with
  | none =>
    cases eb : b.1 k with
    | none => rfl
    | some t =>
      obtain ⟨s, hs, -⟩ := key hb h k t eb
      rw [ea] at hs
      cases hs
  | some s =>
    obtain ⟨t, ht, hst⟩ := key ha (fun k v => (h k v).symm) k s ea
    rw [ht]
    obtain ⟨s', hs', hts⟩ := key hb h k t ht
    rw [ea] at hs'
    cases hs'
    congr 1
    apply Subtype.ext
    funext v
    cases es : s.1 v with
    | none =>
      cases et : t.1 v with
      | none => rfl
      | some u => cases u; rw [hts v et] at es; cases es
    | some u => cases u; rw [hst v es]

theorem noEmp_empty : NoEmp (Treap.empty : FinMap κ (FinMap ν Unit)) := by
  intro k s h
  cases h

theorem noEmp_putJu {a : FinMap κ (FinMap ν Unit)} (h : NoEmp a) (k : κ) (v : ν) : NoEmp (putJu a k v) := by
  intro k' s hs
  have hs' : (if k' = k then some (Treap.put (getJu a k) v ()) else a.1 k') = some s := hs
  by_cases e : k' = k
  · rw [if_pos e] at hs'
    cases hs'
    refine ⟨v, ?_⟩
    show (if v = v then some () else (getJu a k).1 v) = some ()
    rw [if_pos rfl]
  · rw [if_neg e] at hs'
    exact h k' s hs'

theorem noEmp_invFold : ∀ (l : List (ν × κ)) (a : FinMap κ (FinMap ν Unit)), NoEmp a →
    NoEmp (l.foldl (fun a p => putJu a p.2 p.1) a)
  | [], a, h => h
  | p :: l, a, h => noEmp_invFold l _ (noEmp_putJu h p.2 p.1)

/-- The inverse jug of a map has no empty set. -/
theorem noEmp_invJu (c : FinMap ν κ) : NoEmp (invJu c) :=
  noEmp_invFold _ _ noEmp_empty

end JugExt

/-! ## The fold of `+ska-cole-update` keeps `back` the inverse of `call` -/

/-- The invariant of the fold: `back` is the inverse of `call`; every bell with a ring has the ring that the
matcher gives it; no ring has an empty set. -/
structure BackInv (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit) (c : ColeM Bell Noun) : Prop where
  coh : ColeCohM c
  det : ∀ b r, c.call.get b = some r →
    ∃ sek, Treap.get seek b = some sek ∧ coleMatchR b sek core arms hot = some (some r)
  ne : NoEmp c.back

theorem backInv_empty (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit) :
    BackInv seek core arms hot ⟨Treap.empty, Treap.empty⟩ := by
  refine ⟨fun b r => ?_, fun b r h => ?_, noEmp_empty⟩
  · constructor
    · intro h; cases h
    · rintro ⟨S, h, -⟩; cases h
  · cases h

/-- `+cole-put` of a bell at the ring it has changes nothing. -/
theorem colePutM_same {c : ColeM Bell Noun} {b : Bell} {r : Noun} (hc : ColeCohM c) (hb : c.call.get b = some r) :
    colePutM b r c = c := by
  obtain ⟨S, hS, hSb⟩ := (hc b r).mp hb
  obtain ⟨call, back⟩ := c
  have hb' : call.1 b = some r := hb
  have hS' : back.1 r = some S := hS
  have hSb' : S.1 b = some () := hSb
  have e1 : call.put b r = call := by
    apply Subtype.ext
    funext k
    show (if k = b then some r else call.1 k) = call.1 k
    by_cases e : k = b
    · rw [if_pos e, e, hb']
    · rw [if_neg e]
  have e2 : S.put b () = S := by
    apply Subtype.ext
    funext k
    show (if k = b then some () else S.1 k) = S.1 k
    by_cases e : k = b
    · rw [if_pos e, e, hSb']
    · rw [if_neg e]
  have e3 : back.put r (((back.get r).getD FinMap.empty).put b ()) = back := by
    have e4 : (back.get r).getD FinMap.empty = S := by
      show (back.1 r).getD FinMap.empty = S
      rw [hS']
      rfl
    rw [e4, e2]
    apply Subtype.ext
    funext k
    show (if k = r then some S else back.1 k) = back.1 k
    by_cases e : k = r
    · rw [if_pos e, e, hS']
    · rw [if_neg e]
  show ColeM.mk (call.put b r) (back.put r (((back.get r).getD FinMap.empty).put b ())) = ColeM.mk call back
  rw [e1, e3]

/-- **A step of `+ska-cole-update` keeps the invariant.** -/
theorem backInv_step {seek : FinMap Bell Cape} {core : FinMap Noun (FinMap Sock Unit)}
    {arms : FinMap Noun (FinMap Noun Unit)} {hot : FinMap Noun Unit} {b : Bell} {c c' : ColeM Bell Noun}
    (h : BackInv seek core arms hot c) (hs : coleStepR seek core arms hot b c = some c') :
    BackInv seek core arms hot c' := by
  unfold coleStepR at hs
  cases hk : Treap.get seek b with
  | none => rw [hk] at hs; cases hs
  | some sek =>
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hm : coleMatchR b sek core arms hot with
    | none => rw [hm] at hs; cases hs
    | some ro =>
      rw [hm] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      cases ro with
      | none =>
        have e : c = c' := hs
        subst e
        exact h
      | some rg =>
        have e : colePutM b rg c = c' := hs
        subst e
        cases hb : c.call.get b with
        | some r0 =>
          obtain ⟨sek', hk', hm'⟩ := h.det b r0 hb
          rw [hk] at hk'
          cases hk'
          rw [hm] at hm'
          cases hm'
          rw [colePutM_same h.coh hb]
          exact h
        | none =>
          refine ⟨coleCohM_put rg h.coh hb, fun b' r hr => ?_, noEmp_putJu h.ne rg b⟩
          have hr' : (if b' = b then some rg else c.call.1 b') = some r := hr
          by_cases e : b' = b
          · rw [if_pos e] at hr'
            cases hr'
            subst e
            exact ⟨sek, hk, hm⟩
          · rw [if_neg e] at hr'
            exact h.det b' r hr'

/-- **The fold of `+ska-cole-update` keeps the invariant**, over any list of bells. -/
theorem backInv_fold {seek : FinMap Bell Cape} {core : FinMap Noun (FinMap Sock Unit)}
    {arms : FinMap Noun (FinMap Noun Unit)} {hot : FinMap Noun Unit} :
    ∀ (l : List (Bell × Unit)) (c r : ColeM Bell Noun), BackInv seek core arms hot c →
      l.foldlM (fun s p => coleStepR seek core arms hot p.1 s) c = some r → BackInv seek core arms hot r
  | [], c, r, h, hf => by
    have e : some c = some r := hf
    cases e
    exact h
  | p :: l, c, r, h, hf => by
    rw [List.foldlM_cons] at hf
    cases hs : coleStepR seek core arms hot p.1 c with
    | none =>
      rw [hs] at hf
      have e : (none : Option (ColeM Bell Noun)) = some r := hf
      cases e
    | some c1 =>
      rw [hs] at hf
      exact backInv_fold l c1 r (backInv_step h hs) hf

/-- **`back` of a pair with the invariant is the inverse jug of its `call`.** -/
theorem back_eq_invJu {c : ColeM Bell Noun} (hc : ColeCohM c) (hn : NoEmp c.back) : c.back = invJu c.call := by
  refine jug_ext hn (noEmp_invJu _) fun r b => ?_
  rw [memJu_invJu, memJu_iff]
  exact (hc b r).symm

/-- **`back` of the product of `+ska-cole-restore` is the inverse jug of its `call`.** -/
theorem coleRestoreR_back {ν : Type} {seek : FinMap Bell Cape} {core : FinMap Noun (FinMap Sock Unit)}
    {arms : FinMap Noun (FinMap Noun Unit)} {hot : FinMap Noun Unit} {code : FinMap Bell ν} {r : ColeM Bell Noun}
    (h : coleRestoreR seek core arms hot code = some r) : r.back = invJu r.call := by
  have hi := backInv_fold (Treap.rap (keySetT code)) _ r (backInv_empty seek core arms hot) h
  exact back_eq_invJu hi.coh hi.ne

/-! ## The row at the pill's core -/

/-- The arm `+ska-cole-restore` of the compiler's core `ana`. -/
noncomputable def crArm : Noun := (slot? 174 ana).getD (A 0)
/-- The bunt of the sample of its gate. -/
noncomputable def crSam : Noun := (slot? 13 crArm).getD (A 0)
/-- The battery of its gate. -/
noncomputable def crFol : Noun := (slot? 29 crArm).getD (A 0)

theorem ana_crArm : slot? 174 ana = some crArm := by kernel_rfl
theorem crArm_eq : crArm = gateArmS crSam crFol := by kernel_rfl
/-- The battery of the gate of `+ska-cole-restore` is the formula of row 7 of table `ColeUpd`. -/
theorem crFol_fol7 : crFol = Gen.ColeUpd.fol7 := by kernel_rfl

theorem ana_layer1 : slot? 16383 ana = some Pill.layer1 := by kernel_rfl

/-- The pill's core `ana` fits what the bell of `+ska-cole-restore` knows of its context. -/
theorem den_ana_cr : den Gen.ColeUpd.st Gen.ColeUpd.ska_cole_restore_ctxK ana := by
  den_fitH

/-- **`+ska-cole-restore` at the pill's core, with no ring hot**: the row in plain `nock`. -/
theorem restore_nock (rt bt pd me cs va cl : Noun) (seek : FinMap Bell Cape) (core : FinMap Noun (FinMap Sock Unit))
    (arms : FinMap Noun (FinMap Noun Unit)) (code : FinMap Bell Noun) (r : ColeM Bell Noun)
    (h : coleRestoreR seek core arms (Treap.empty : FinMap Noun Unit) code = some r) :
    nock (C crFol (C (C (C (C rt (C (Treap.toNoun Treap.setNoun core) (C bt (C (Treap.toNoun Treap.setNoun arms)
        (C pd cl))))) (C me (C (Treap.toNoun (fun x => x) code) (C cs (C va (Treap.toNoun Cape.toNoun seek))))))
        (A 0)) ana)) crFol =
      some (C (C rt (C (Treap.toNoun Treap.setNoun core) (C bt (C (Treap.toNoun Treap.setNoun arms)
        (C (A 0) (coleMN r)))))) (C me (C (Treap.toNoun (fun x => x) code) (C cs (C va
        (Treap.toNoun Cape.toNoun seek)))))) := by
  have hm := Gen.ColeUpd.«s8/ska-cole-restore».l2 libP den_ana_cr (fun x : Noun => x) rt bt pd me cs va cl seek core
    arms code (Treap.empty : FinMap Noun Unit) ana_layer1 FastC.ana_layer2 FastC.ana_lib r h (A 0) []
  have e0 : Treap.setNoun (Treap.empty : FinMap Noun Unit) = A 0 := Link.State.setNoun_empty
  rw [e0] at hm
  rw [crFol_fol7]
  exact nock_of_minkR hm

/-! ## The link -/

theorem keySetT_mapK {κ ν ν' : Type} [DecidableEq κ] [TKey κ] (g : κ → ν → ν') (m : FinMap κ ν) :
    keySetT (mapK g m) = keySetT m := by
  apply Subtype.ext
  funext k
  show ((m.1 k).map (g k)).map (fun _ => ()) = (m.1 k).map (fun _ => ())
  cases m.1 k <;> rfl

/-- `+ska-cole-restore` reads the code table by its keys only. -/
theorem coleRestoreR_mapK {ν ν' : Type} (g : Bell → ν → ν') (seek : FinMap Bell Cape)
    (core : FinMap Noun (FinMap Sock Unit)) (arms : FinMap Noun (FinMap Noun Unit)) (hot : FinMap Noun Unit)
    (code : FinMap Bell ν) :
    coleRestoreR seek core arms hot (mapK g code) = coleRestoreR seek core arms hot code := by
  unfold coleRestoreR
  rw [keySetT_mapK]

/-- **THE LINK OF `+ska-cole-restore`** (GATE's G9).  On registrations with the invariant, where the model's
`coleUpdate` over the bells of the code table returns `cole`, the Nock of the gate on `[long-ska ~]`, the
`long-ska` of the state with these registrations written in, returns the bridge's noun of the `long-ska` with
`call.cole = cole`, `back.cole` its inverse jug and `pend.jets = ~`. -/
theorem coleRestore_link (st : SX) (pend : Noun) (reg : Regs) (cole : FinMap Bell Noun) (hR : RGN reg)
    (hc : coleUpdate reg.core reg.arms (fun _ _ => false) (allSeeks st.long.code) Treap.empty = some cole) :
    nock (C crFol (C (C (longNoun st.long ⟨XN.fresh reg, st.jets.cole, st.jets.flags⟩ pend) (A 0)) ana)) crFol =
      some (longNoun st.long ⟨XN.fresh reg, cole, st.jets.flags⟩ (A 0)) := by
  obtain ⟨coreT, hcore⟩ := exists_jugSock hR
  obtain ⟨armsT, harms⟩ := exists_jugN hR.arms
  obtain ⟨root, core, batt, arms, new⟩ := reg
  have hcore' : coreT.toNoun FinMap.setNoun = core := hcore
  have harms' : armsT.toNoun FinMap.setNoun = arms := harms
  subst hcore' harms'
  have hcall := coleRestoreR_call st.long.code coreT armsT (Treap.empty : FinMap Noun Unit)
  have hfun : (fun (p : Noun) (a : Nat) => Treap.has (Treap.empty : FinMap Noun Unit) (C p (A a))) =
      fun _ _ => false := by
    funext p a
    rfl
  rw [hfun] at hcall
  have hc' : coleRestore (Treap.toNoun Treap.setNoun coreT) (Treap.toNoun Treap.setNoun armsT) (fun _ _ => false)
      st.long.code = some cole := hc
  rw [hc'] at hcall
  obtain ⟨r, hr, hrc⟩ := Option.map_eq_some_iff.mp hcall
  have hback := coleRestoreR_back hr
  obtain ⟨rcall, rback⟩ := r
  have hrc' : rcall = cole := hrc
  have hback' : rback = invJu rcall := hback
  subst hrc' hback'
  have hr2 := (coleRestoreR_mapK (fun b (e : VarEntry FinMap) => C e.nomm.toNoun (flagsNoun (st.jets.flags.1 b)))
    (mapV (fun e : VarEntry FinMap => e.seek) st.long.code) coreT armsT (Treap.empty : FinMap Noun Unit)
    st.long.code).trans hr
  have hn := restore_nock root batt pend (memoNoun st.long.memo)
    (FinMap.toNoun (fun e : VarEntry FinMap => FinMap.setNoun e.calls) st.long.code)
    (FinMap.toNoun FinMap.setNoun st.long.vars)
    (C (FinMap.toNoun (fun x => x) st.jets.cole) (backNoun st.jets.cole))
    (mapV (fun e : VarEntry FinMap => e.seek) st.long.code) coreT armsT _ _ hr2
  rw [show Treap.toNoun Cape.toNoun (mapV (fun e : VarEntry FinMap => e.seek) st.long.code) =
      FinMap.toNoun (fun e : VarEntry FinMap => e.seek.toNoun) st.long.code from mapV_toNoun _ _ _] at hn
  exact hn

end Fast
end Link
end Formalization

#print axioms Formalization.Link.Fast.jug_ext
#print axioms Formalization.Link.Fast.backInv_fold
#print axioms Formalization.Link.Fast.coleRestoreR_back
#print axioms Formalization.Link.Fast.restore_nock
#print axioms Formalization.Link.Fast.coleRestore_link
