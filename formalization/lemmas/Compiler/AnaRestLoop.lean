import lemmas.Compiler.PokeLinkLoopCut
import lemmas.Compiler.AnaRestEnd
import lemmas.Hoon.JabBy
import lemmas.Compiler.TreapSet
import lemmas.Run
import lemmas.Ska.PokeFlags
import lemmas.Link.Gen.Have.L2
import lemmas.Link.State.Inj

/-!
# Push 9 of `spRest`: the SCC loop of `+ska-poke` in the pill (track ANA, run two, 2026-12-24)

PORT of `lemmas/Compiler/PokeLinkLoopRun.lean` (old tree, lines 32 to 718) into the namespace `AnaR`, on the ported
`AnaRest*` files, with the leaf on `+eval-finalized` PAID by the generated row `Gen.Have.«s8/eval-finalized».l2`
(helper k25).  What changed against the old text (`S/ana/r2/mkloop.py` holds the replacements):

* the pieces of the old `Ska/PokeFlagsOf.lean`, `PokeLinkFlags.lean` and `PokeLinkLoop.lean` the loop reads are
  restated here: `nmOf`, `tabFlags` (a bell with no flags reads `[| |]`, as the state bridge's `flagsNoun`),
  `AddsTo` with `addsTo_add`, and `CoverSpec` (of the old `TarjanSpec` the loop reads only that the list has each
  key of `new-code` once and nothing else);
* the gate `+eval-finalized` returns `[s pure total]` since the Hoon rounds of 2026-12-22 (the old leaf said
  `[pure total]`): the leaf `EvalFinAt` and the gate of `+jab:by` in `lp_g2` follow the pill (axes 58, 59);
* the leaf is asked on a well formed accumulator only (`WF`: every value is the noun of a code entry), which the
  step `st2` of the noun-level model tests and `AccInv` gives; so the leaf follows from the generated row
  (**`evalFinAt`**: the accumulator is the noun of a `Link.CodeTab`, `typed_ex`; `Link.State.nomm_inj`).

**`loopRunAt`**: `LoopRunAtT` with no hypothesis on the pill: on the noun of a list of sets that covers `new-code`
once (`CoverSpec`), where the model's `sccLoop` from flags `F` (total on the old table, none elsewhere) returns `G`,
`srLoop` writes the code table of `addCode code nc` with the flags `G`.
-/

namespace Formalization
namespace Compiler
namespace AnaR


set_option maxRecDepth 100000

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM
open Formalization.SkaModel.Glue (libP)

/-! ## The pieces of the old tree the loop reads -/

/-- The nomms of a table. -/
noncomputable def nmOf (T : FinMap Bell (VarEntry FinMap)) : Bell → Option Nomm :=
  fun b => (FinMap.get T b).map (·.nomm)

/-- A flag table as `Flags` (the same for every table); a bell with no flags reads `[| |]`. -/
def tabFlags (G : FlagTab) : Flags := fun _ b =>
  match G b with
  | some p => flagNoun p
  | none => C (A 1) (A 1)

theorem flagNoun_flag (p : Bool × Bool) : flagNoun p = C (flag p.1) (flag p.2) := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> rfl

/-- `tabFlags` is the state bridge's `flagsNoun`. -/
theorem tabFlags_eq (G : FlagTab) : tabFlags G = fun _ b => SkaModel.Frame.flagsNoun (G b) := by
  funext T b
  unfold tabFlags
  cases G b with
  | none => rfl
  | some p => exact flagNoun_flag p

/-- **`T'` is `T` with the new entries `nc`**: old entries kept, new keys not old, nothing else. -/
structure AddsTo (T nc T' : FinMap Bell (VarEntry FinMap)) : Prop where
  old : ∀ b e, FinMap.get T b = some e → FinMap.get T' b = some e
  new : ∀ b e, FinMap.get nc b = some e → FinMap.get T b = none ∧ FinMap.get T' b = some e
  cov : ∀ b e, FinMap.get T' b = some e → FinMap.get T b = some e ∨ FinMap.get nc b = some e

theorem addsTo_add (code baked : FinMap Bell (VarEntry FinMap)) :
    AddsTo code (newCode code baked) (addCode code (newCode code baked)) := by
  refine ⟨fun b e hb => ?_, fun b e hb => ?_, fun b e hb => ?_⟩
  · have h := addCode_get code baked b
    rw [show Treap.get code b = some e from hb] at h
    exact h
  · have h := addCode_new (show Treap.get (newCode code baked) b = some e from hb)
    exact ⟨h.2, h.1⟩
  · have h := addCode_get code baked b
    rw [show Treap.get (addCode code (newCode code baked)) b = some e from hb] at h
    cases hc : Treap.get code b with
    | some e0 =>
      rw [hc] at h
      have h' : some e = some e0 := h
      left
      show Treap.get code b = some e
      rw [hc, h']
    | none =>
      rw [hc] at h
      have h' : some e = Treap.get baked b := h
      right
      show Treap.get (newCode code baked) b = some e
      rw [get_newCode]
      have hh : Treap.has code b = false := by
        unfold Treap.has
        rw [hc]
        rfl
      rw [hh]
      simpa using h'.symm

/-- What the loop reads of the list of SCCs: each key of `new-code` once, nothing else. -/
def CoverSpec (nc : FinMap Bell (VarEntry FinMap)) (L : List (List Bell)) : Prop :=
  L.flatten.Nodup ∧ ∀ b, b ∈ L.flatten ↔ ∃ e, FinMap.get nc b = some e

/-- A well formed accumulator: every value is the noun of a code entry. -/
def WF (M : FinMap Bell Noun) : Prop :=
  ∀ c v, FinMap.get M c = some v → ∃ e : Nomm × Bool × Bool, v = Link.codeEntNoun e


/-! ## `+jab:by` and `+rep:in` on the canonical nouns -/

/-- `+jab:by` with a gate that need only work on the value at the key
(`jab_gate_at` of `CompSect.lean`, restated here). -/
theorem jab_gate_at' {mug : Noun → Nat} (c : Noun) (hc : GorIn mug c) (B key fp fs fc : Noun)
    (g : Noun → Noun) (v : Noun) (hg : nock (C fp (C v fc)) fp = some (g v)) :
    ∀ (a out : Noun), getF mug key a = some (C (A 0) v) → jabF mug key g a = some out →
      nock (C by.jab.battery (C (C key (C fp (C fs fc))) (C B (C a c)))) by.jab.battery = some out := by
  intro a
  have hgor := gor_gate (mug := mug) c hc.2
  have hgo := hc.1
  fun_induction jabF mug key g a
  all_goals intro out hv h
  all_goals first
    | (simp at h; done)
    | skip
  all_goals simp [getF, *] at hv
  all_goals first
    | (cases h
       subst hv
       nock_open by.jab.battery
       simp [nock_exec, *]
       done)
    | (nock_open by.jab.battery
       simp_all [nock_exec])

/-- The arm `+jab:by` on a door whose map is a node (`jab_arm_node` of
`OptLinkAlBodyLoc.lean`, restated here). -/
theorem jab_arm_node' (B c p q l r : Noun) :
    nock (C B (C (C (C p q) (C l r)) c)) by.jab.arm
      = some (C by.jab.battery (C (C p (C (C (A 0) (A 15)) (C q (C q q)))) (C B (C (C (C p q) (C l r)) c)))) := by
  nock_open by.jab.arm; simp [nock_exec]

/-- A map noun with a pair in it is a node. -/
theorem node_of_getF {mug : Noun → Nat} {k t v : Noun} (hm : IsMap mug t) (h : getF mug k t = some (C (A 0) v)) :
    ∃ p q l r, t = C (C p q) (C l r) := by
  cases hm with
  | nil => simp [getF] at h
  | node => exact ⟨_, _, _, _, rfl⟩

namespace FinMap
open Formalization.Compiler.FinMap

variable {κ ν : Type} [DecidableEq κ] [TKey κ]

/-- **`+jab:by` keeps the canonical noun**: on the noun of `m`, at a key
with value `v`, a gate that maps `f v` to `f w` gives the noun of
`m.put k w`. -/
theorem jabF_toNoun (f : ν → Noun) (m : FinMap κ ν) (k : κ) {v w : ν} (g : Noun → Noun)
    (hv : m.get k = some v) (hg : g (f v) = f w) :
    jabF mugF (TKey.enc k) g (m.toNoun f) = some ((m.put k w).toNoun f) := by
  have hget : Get (m.toNoun f) (TKey.enc k) (f v) := (get_toNoun f m _ _).2 ⟨k, v, hv, rfl, rfl⟩
  obtain ⟨out, hp, hm, hg'⟩ := jabF_spec (TKey.enc k) g (isMap_toNoun f m) hget
  rw [hp, isMap_ext hm (isMap_toNoun f (m.put k w))]
  intro kn vn
  rw [hg', get_toNoun, get_toNoun, hg]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hne, k', v', h1, rfl, rfl⟩)
    · exact ⟨k, w, by simp [FinMap.put], rfl, rfl⟩
    · refine ⟨k', v', ?_, rfl, rfl⟩
      have : k' ≠ k := fun e => hne (e ▸ rfl)
      simp [FinMap.put, this, h1]
  · rintro ⟨k', v', h1, rfl, rfl⟩
    by_cases e : k' = k
    · subst e; simp only [FinMap.put, if_true, Option.some.injEq] at h1; subst h1; exact Or.inl ⟨rfl, rfl⟩
    · simp only [FinMap.put, e, if_false] at h1
      exact Or.inr ⟨fun h => e (TKey.enc_inj _ _ h), k', v', h1, rfl, rfl⟩

/-- The pre-order of `+rep:in` on the noun of a set lists its `rap`. -/
theorem preorder_setNoun' (m : FinMap κ Unit) :
    preorder m.setNoun = m.rap.map fun e => TKey.enc e.1 := by
  apply map_cell_inj (A 0)
  rw [← preorder_toMap, toMap_setNoun, preorder_toNoun, List.map_map]
  rfl

end FinMap


/-! ## `+rep` with a gate that may crash -/

/-- A fold that may crash. -/
def foldO {σ α : Type} (f : α → σ → Option σ) : List α → σ → Option σ
  | [], s => some s
  | x :: l, s => (f x s).bind (foldO f l)

theorem foldO_append {σ α : Type} (f : α → σ → Option σ) (l1 l2 : List α) (s : σ) :
    foldO f (l1 ++ l2) s = (foldO f l1 s).bind (foldO f l2) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.cons_append, foldO]
    cases f x s with
    | none => rfl
    | some t => exact ih t

theorem foldO_map {σ α β : Type} (f : β → σ → Option σ) (g : α → β) (l : List α) (s : σ) :
    foldO f (l.map g) s = foldO (fun x s => f (g x) s) l s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, foldO]; cases f (g x) s <;> simp [ih]

/-- The loop of `+rep` with a gate that may crash: where the fold returns,
the loop returns its noun. -/
theorem rep_loop_opt {σ : Type} (toN : σ → Noun) (gf : Noun → σ → Option σ) (B ctx bp e bc : Noun) :
    ∀ (a : Noun), Tree a → ∀ (s s' : σ), foldO gf (preorder a) s = some s' →
    (∀ x ∈ preorder a, ∀ s t, gf x s = some t → nock (C bp (C (C x (toN s)) bc)) bp = some (toN t)) →
    nock (C by.rep.loop (C by.rep.battery (C (C bp (C (C e (toN s)) bc)) (C B (C a ctx)))))
      by.rep.loop = some (toN s') := by
  intro a ha
  induction ha with
  | nil =>
    intro s s' h _
    simp only [preorder, foldO, Option.some.injEq] at h
    subst h
    nock_open by.rep.loop
    simp [nock_exec]
  | @node n l r _ _ ihl ihr =>
    intro s s' h hf
    simp only [preorder, foldO] at h
    cases h1 : gf n s with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1, Option.bind_some, foldO_append] at h
      cases h2 : foldO gf (preorder l) t1 with
      | none => rw [h2] at h; cases h
      | some t2 =>
        rw [h2, Option.bind_some] at h
        have hn := hf n (by simp [preorder]) s t1 h1
        have hl := ihl t1 t2 h2 (fun x hx s t => hf x (by simp [preorder, hx]) s t)
        have hr := ihr t2 s' h (fun x hx s t => hf x (by simp [preorder, hx]) s t)
        nock_open by.rep.loop
        simp [nock_exec, hn, hl, hr]

/-- `+rep` with a gate that may crash. -/
theorem rep_gate_opt {σ : Type} (toN : σ → Noun) (gf : Noun → σ → Option σ) (B ctx bp e bc : Noun)
    (a : Noun) (ha : Tree a) (s s' : σ) (h : foldO gf (preorder a) s = some s')
    (hf : ∀ x ∈ preorder a, ∀ s t, gf x s = some t → nock (C bp (C (C x (toN s)) bc)) bp = some (toN t)) :
    nock (C by.rep.battery (C (C bp (C (C e (toN s)) bc)) (C B (C a ctx)))) by.rep.battery = some (toN s') := by
  nock_open by.rep.battery
  simp only [nock_exec, rep_loop_opt toN gf B ctx bp e bc a ha s s' h hf]

/-! ## The noun-level model of the loop -/

/-- The flags of an entry `[nomm pure total]` (loobeans). -/
def decF : Noun → Option (Bool × Bool)
  | Noun.cell _ (Noun.cell (Noun.atom a) (Noun.atom t)) =>
    if a ≤ 1 ∧ t ≤ 1 then some (decide (a = 0), decide (t = 0)) else none
  | _ => none

/-- The flag table `+eval-finalized` reads from an accumulator. -/
noncomputable def accFt (M : FinMap Bell Noun) : FlagTab := fun c => (M.get c).bind decF

/-- The step of `loc1`: `b` put to `[nomm | |]`, the nomm from `new-code`. -/
noncomputable def st1 (nc : FinMap Bell (VarEntry FinMap)) (b : Bell) (M : FinMap Bell Noun) :
    Option (FinMap Bell Noun) :=
  (nc.get b).map fun e => M.put b (C e.nomm.toNoun (C (A 1) (A 1)))

open Classical in
/-- The step of `loc2`: `b`'s entry (with the nomm of `new-code`) gets the
flags of `+eval-finalized` on the accumulator. -/
noncomputable def st2 (nc : FinMap Bell (VarEntry FinMap)) (b : Bell) (M : FinMap Bell Noun) :
    Option (FinMap Bell Noun) :=
  (nc.get b).bind fun e =>
    if (∃ fb, M.get b = some (C e.nomm.toNoun fb)) ∧ WF M then
      (efGo (accFt M) b.less e.nomm).map fun r => M.put b (C e.nomm.toNoun (flagNoun r.2))
    else none

/-- One SCC: `loc1` then `loc2`, members in the given order. -/
noncomputable def accStep (nc : FinMap Bell (VarEntry FinMap)) (M : FinMap Bell Noun) (L : List Bell) :
    Option (FinMap Bell Noun) :=
  (foldO (st1 nc) L M).bind (foldO (st2 nc) L)

/-- **The loop on the accumulator**, SCC by SCC. -/
noncomputable def accLoop (nc : FinMap Bell (VarEntry FinMap)) (M : FinMap Bell Noun) :
    List (List Bell) → Option (FinMap Bell Noun)
  | [] => some M
  | L :: Ls => (accStep nc M L).bind fun M' => accLoop nc M' Ls

/-- **The leaf on `+eval-finalized`** (arm `0x57de` of `ana`, 1,066 cells):
the call `lpEf` (`(eval-finalized b acc)`: the arm pulled from `ana` at axis
`0x1fffff` of the subject, slammed on `[b acc]` at axes `28`, `29`), on an
accumulator `M` that holds `b` with the nomm `n` and is well formed (`WF`), where the model's trap
`efGo` on the flags of `M` returns, returns `[s pure total]`.  (Track ANA: the old leaf said `[pure total]`, the
product of the arm before the Hoon rounds of 2026-12-22, and had no `WF`.) -/
def EvalFinAt : Prop :=
  ∀ (M : FinMap Bell Noun) (b : Bell) (n : Nomm) (fb : Noun) (rr : Sock × Bool × Bool) (G0 Y : Noun),
    M.get b = some (C n.toNoun fb) → WF M → efGo (accFt M) b.less n = some rr →
    slot? 0x1fffff (C G0 (C (C (TKey.enc b) (M.toNoun id)) Y)) = some ana →
    nock (C G0 (C (C (TKey.enc b) (M.toNoun id)) Y)) lpEf = some (C rr.1.toNoun (flagNoun rr.2))

/-! ## The subjects of the loop -/

section Loop

variable (root : Ident) (r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN : Noun)
  (gr : Callgraph FinMap × Noun)
  (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)
  (ncN bakedN vr : Noun)

/-- The subject of `srLoop`: `[sccs [new-code [baked spine]]]` with the
noun `q` of `sccs` and `c` of `code.lon`. -/
noncomputable def lpS (q c : Noun) : Noun :=
  C q (C ncN (C bakedN (srSp root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r c vr)))

/-- The trap `scc-loop`: `[lpBat2 [lpTrapBat (lpS q c)]]`. -/
noncomputable def lpC2 (q c : Noun) : Noun :=
  C lpBat2 (C lpTrapBat (lpS root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c))

/-- The noun of `lon` with `code.lon = c`. -/
noncomputable def lpLon (c : Noun) : Noun :=
  C (C r1 (C r2 (C r3 (C r4 jRest)))) (C (memoNoun r.2.2.1) (C c (C callsN (C vr seekN))))

set_option maxHeartbeats 1000000 in
/-- **The gate of `loc1`** on `[b acc]`: `acc` with `b` put to `[nomm | |]`,
the nomm of `b` in `new-code`. -/
theorem lp_g1 (nc : FinMap Bell (VarEntry FinMap)) (b : Bell) (e : VarEntry FinMap) (he : nc.get b = some e)
    (s q c : Noun) (M : FinMap Bell Noun) :
    nock (C lpG1 (C (C (TKey.enc b) (M.toNoun id)) (C s
        (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r (nc.toNoun varEntryNoun) bakedN vr q c))))
      lpG1 = some ((M.put b (C e.nomm.toNoun (C (A 1) (A 1)))).toNoun id) := by
  have hgc : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  have hget : getF mugF (TKey.enc b) (nc.toNoun varEntryNoun) = some (C (A 0) (varEntryNoun e)) := by
    rw [FinMap.getF_toNoun, he]; rfl
  have hgot := got_gate layer2 hgc (TKey.enc b) _ _ hget
  have hput := put_gate (mug := mugF) layer2 gorIn_morIn_layer2 (TKey.enc b) (C e.nomm.toNoun (C (A 1) (A 1)))
    (M.toNoun id) _ (FinMap.putF_toNoun id M b _)
  unfold lpG1
  simp [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, nock_exec, ana_l2, by.arm_at, by_arm, by.got.arm_at, got_arm,
    by.put.arm_at, put_arm, hgot, hput, varEntryNoun]


/-- The bunt of `bell` the gates' samples start from (arm `382` of the tail
of `ana`). -/
def lpBellF : Noun := C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))

noncomputable def lpBell : Noun := (evalFuel 2000 ana lpBellF).getD (A 0)

theorem lp_bell : nock ana lpBellF = some lpBell := nock_of_evalFuel (fuel := 2000) (by kernel_rfl)

/-- The gate of `+jab:by` in `lpJab`: `code-entry(pure pure, total total)`. -/
def lpJabG (pt : Noun) : Noun → Noun
  | Noun.cell h _ => C h pt
  | x => x

set_option maxHeartbeats 2000000 in
/-- **The gate of `loc2`** on `[b acc]`: `b`'s entry gets the flags of
`+eval-finalized` (the leaf `EvalFinAt`), by `+jab:by`. -/
theorem lp_g2 (hE : EvalFinAt) (b : Bell) (n : Nomm) (fb : Noun) (rr : Sock × Bool × Bool) (M : FinMap Bell Noun)
    (hb : M.get b = some (C n.toNoun fb)) (hw : WF M) (he : efGo (accFt M) b.less n = some rr) (l1 s q c : Noun) :
    nock (C lpG2 (C (C (TKey.enc b) (M.toNoun id)) (C l1 (C s
        (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c))))) lpG2 =
      some ((M.put b (C n.toNoun (flagNoun rr.2))).toNoun id) := by
  have hef := hE M b n fb rr lpG2 (C l1 (C s
      (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c))) hb hw he
    (by simp [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, nock_exec])
  have hget : getF mugF (TKey.enc b) (M.toNoun id) = some (C (A 0) (C n.toNoun fb)) := by
    rw [FinMap.getF_toNoun, hb]; rfl
  have hjF := FinMap.jabF_toNoun id M b (lpJabG (flagNoun rr.2)) hb (w := C n.toNoun (flagNoun rr.2)) rfl
  have hjab := jab_gate_at' layer2 gorIn_morIn_layer2.1 by.battery (TKey.enc b)
    (C (A 10) (C (C (A 3) (C (C (A 0) (A 58)) (C (A 0) (A 59)))) (C (A 0) (A 6))))
    (C (C (A 0) (A 0)) (C (A 0) (A 0)))
    (C (C rr.1.toNoun (flagNoun rr.2)) (C lpG2 (C (C (TKey.enc b) (M.toNoun id)) (C l1 (C s
        (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c))))))
    (lpJabG (flagNoun rr.2)) (C n.toNoun fb) (by simp [nock_exec, lpJabG, flagNoun]) _ _ hget hjF
  simp only [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, flagNoun] at hjab
  obtain ⟨p0, q0, l0, r0, hN⟩ := node_of_getF (FinMap.isMap_toNoun id M) hget
  have hja := jab_arm_node' by.battery layer2 p0 q0 l0 r0
  rw [← hN] at hja
  nock_open lpG2
  rw [nock_op8, hef, Option.bind_some]
  unfold lpJab
  simp [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, nock_exec, ana_l2, by.arm_at, by_arm, by.jab.arm_at,
    hja, hjab, flagNoun]

/-- A step on bells run on the nouns of the set's pre-order. -/
noncomputable def onKey (g : Bell → FinMap Bell Noun → Option (FinMap Bell Noun)) (x : Noun) (M : FinMap Bell Noun) :
    Option (FinMap Bell Noun) :=
  match FinMap.decode? (κ := Bell) x with
  | some b => g b M
  | none => none

theorem foldO_onKey (g : Bell → FinMap Bell Noun → Option (FinMap Bell Noun)) (S : FinMap Bell Unit)
    (M : FinMap Bell Noun) :
    foldO (onKey g) (preorder S.setNoun) M = foldO g (S.rap.map Prod.fst) M := by
  rw [FinMap.preorder_setNoun', foldO_map, foldO_map]
  congr 1
  funext x s
  simp [onKey, FinMap.decode?_enc]

theorem mem_onKey {g : Bell → FinMap Bell Noun → Option (FinMap Bell Noun)} {S : FinMap Bell Unit} {x : Noun}
    (hx : x ∈ preorder S.setNoun) {s t : FinMap Bell Noun} (h : onKey g x s = some t) :
    ∃ b, x = TKey.enc b ∧ g b s = some t := by
  rw [FinMap.preorder_setNoun'] at hx
  obtain ⟨⟨b, u⟩, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨b, rfl, by simpa [onKey, FinMap.decode?_enc] using h⟩

set_option maxHeartbeats 2000000 in
/-- **`loc1`**: `~(rep in scc)` from `code.lon` with the gate of `loc1`. -/
theorem lp_loc1 (nc : FinMap Bell (VarEntry FinMap)) (S : FinMap Bell Unit) (M M1 : FinMap Bell Noun)
    (h : foldO (st1 nc) (S.rap.map Prod.fst) M = some M1) (q : Noun) :
    nock (C S.setNoun (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r (nc.toNoun varEntryNoun)
        bakedN vr q (M.toNoun id))) lpLoc1 = some (M1.toNoun id) := by
  have hf : ∀ x ∈ preorder S.setNoun, ∀ s t, onKey (st1 nc) x s = some t →
      nock (C lpG1 (C (C x (s.toNoun id)) (C S.setNoun (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN
        gr r (nc.toNoun varEntryNoun) bakedN vr q (M.toNoun id))))) lpG1 = some (t.toNoun id) := by
    intro x hx s t ht
    obtain ⟨b, rfl, hb⟩ := mem_onKey hx ht
    simp only [st1] at hb
    cases he : nc.get b with
    | none => rw [he] at hb; cases hb
    | some e =>
      rw [he] at hb
      cases hb
      exact lp_g1 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r bakedN vr nc b e he _ _ _ s
  have hr := rep_gate_opt (fun M : FinMap Bell Noun => M.toNoun id) (onKey (st1 nc)) in.battery layer2 lpG1
    lpBell _ S.setNoun (Tree.of_isSet (FinMap.isSet_setNoun S)) M M1 (by rw [foldO_onKey]; exact h) hf
  have hb := lp_bell
  unfold lpBellF at hb
  simp [nock_exec] at hb
  simp only [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0] at hr
  unfold lpLoc1 lpDoor1 lpBunt1
  simp [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, nock_exec, ana_l2, in.arm_at, in_arm, in.rep.arm_at, rep_arm,
    hb, hr]

set_option maxHeartbeats 2000000 in
/-- **`loc2`**: `~(rep in scc)` from `loc1` with the gate of `loc2`. -/
theorem lp_loc2 (hE : EvalFinAt) (nc : FinMap Bell (VarEntry FinMap)) (S : FinMap Bell Unit) (M1 M2 : FinMap Bell Noun)
    (h : foldO (st2 nc) (S.rap.map Prod.fst) M1 = some M2) (q c : Noun) :
    nock (C (M1.toNoun id) (C S.setNoun (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN
        bakedN vr q c))) lpLoc2 = some (M2.toNoun id) := by
  have hf : ∀ x ∈ preorder S.setNoun, ∀ s t, onKey (st2 nc) x s = some t →
      nock (C lpG2 (C (C x (s.toNoun id)) (C (M1.toNoun id) (C S.setNoun (lpC2 root r1 r2 r3 r4 jRest codeN callsN
        varsN seekN hotN gr r ncN bakedN vr q c))))) lpG2 = some (t.toNoun id) := by
    intro x hx s t ht
    obtain ⟨b, rfl, hb⟩ := mem_onKey hx ht
    simp only [st2] at hb
    cases he : nc.get b with
    | none => rw [he] at hb; cases hb
    | some e =>
      rw [he, Option.bind_some] at hb
      by_cases hx : (∃ fb, s.get b = some (C e.nomm.toNoun fb)) ∧ WF s
      · rw [if_pos hx] at hb
        obtain ⟨⟨fb, hfb⟩, hw⟩ := hx
        cases hg : efGo (accFt s) b.less e.nomm with
        | none => rw [hg] at hb; cases hb
        | some rr =>
          rw [hg] at hb
          cases hb
          exact lp_g2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr hE b e.nomm fb rr s
            hfb hw hg _ _ _ _
      · rw [if_neg hx] at hb; cases hb
  have hr := rep_gate_opt (fun M : FinMap Bell Noun => M.toNoun id) (onKey (st2 nc)) in.battery layer2 lpG2
    lpBell _ S.setNoun (Tree.of_isSet (FinMap.isSet_setNoun S)) M1 M2 (by rw [foldO_onKey]; exact h) hf
  have hb := lp_bell
  unfold lpBellF at hb
  simp [nock_exec] at hb
  simp only [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0] at hr
  unfold lpLoc2 lpDoor2 lpBunt2
  simp [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, nock_exec, ana_l2, in.arm_at, in_arm, in.rep.arm_at, rep_arm,
    hb, hr]

set_option maxHeartbeats 2000000 in
/-- **The branch of a nonempty `sccs`**: `scc` pushed, `loc1`, `loc2`, then
`code.lon` written and the trap run on `t.sccs`. -/
theorem lp_no (s q' c l1 l2 : Noun)
    (h1 : nock (C s (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr (C s q') c))
      lpLoc1 = some l1)
    (h2 : nock (C l1 (C s (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr (C s q') c)))
      lpLoc2 = some l2) :
    nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr (C s q') c) lpNo =
      nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q' l2) lpBat2 := by
  have hs : nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr (C s q') c)
      (C (A 0) (A 28)) = some s := by
    simp [lpC2, lpS, nock_exec]
  nock_open lpNo
  rw [nock_op8, hs, Option.bind_some, nock_op8, h1, Option.bind_some, nock_op8, h2, Option.bind_some]
  unfold lpTail
  simp [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, nock_exec]

set_option maxHeartbeats 1000000 in
/-- The trap on a nonempty `sccs` takes the branch `lpNo`. -/
theorem lp_cons (s q' c : Noun) :
    nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr (C s q') c) lpBat2 =
      nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr (C s q') c) lpNo := by
  have e : lpBat2 = C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14))))
      (C (C (A 0) (A 0x7fffa)) lpNo)))) := rfl
  conv => lhs; arg 2; rw [e]
  simp [lpC2, lpS, nock_exec]

set_option maxHeartbeats 1000000 in
/-- The trap on an empty `sccs` returns `lon`. -/
theorem lp_nil (c : Noun) :
    nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr (A 0) c) lpBat2 =
      some (lpLon r1 r2 r3 r4 jRest callsN seekN r vr c) := by
  have e : lpBat2 = C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14))))
      (C (C (A 0) (A 0x7fffa)) lpNo)))) := rfl
  conv => lhs; arg 2; rw [e]
  simp [lpC2, lpS, srSp, srS3x, srS0, spAfter, spT0, lpLon, nock_exec]

/-- **The trap `scc-loop`** against `accLoop`: on the noun of a list of SCC
sets and the noun of an accumulator `M`, where the model's loop returns
`M'`, the trap returns `lon` with `code.lon` the noun of `M'`. -/
theorem lp_trap (hE : EvalFinAt) (nc : FinMap Bell (VarEntry FinMap)) :
    ∀ (Ls : List (FinMap Bell Unit)) (M M' : FinMap Bell Noun),
    accLoop nc M (Ls.map fun S => S.rap.map Prod.fst) = some M' →
    nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r (nc.toNoun varEntryNoun) bakedN vr
        (listNoun FinMap.setNoun Ls) (M.toNoun id)) lpBat2 =
      some (lpLon r1 r2 r3 r4 jRest callsN seekN r vr (M'.toNoun id))
  | [], M, M', h => by
    simp only [List.map_nil, accLoop, Option.some.injEq] at h
    subst h
    exact lp_nil root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r _ bakedN vr _
  | S :: Ls, M, M', h => by
    simp only [List.map_cons, accLoop, accStep] at h
    cases h1 : foldO (st1 nc) (S.rap.map Prod.fst) M with
    | none => rw [h1] at h; cases h
    | some M1 =>
      rw [h1, Option.bind_some] at h
      cases h2 : foldO (st2 nc) (S.rap.map Prod.fst) M1 with
      | none => rw [h2] at h; cases h
      | some M2 =>
        rw [h2, Option.bind_some] at h
        simp only [listNoun]
        rw [lp_cons, lp_no root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r _ bakedN vr _ _ _ _ _
          (lp_loc1 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r bakedN vr nc S M M1 h1 _)
          (lp_loc2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r _ bakedN vr hE nc S M1 M2 h2 _ _)]
        exact lp_trap hE nc Ls M2 M' h

set_option maxHeartbeats 2000000 in
/-- **`srLoop`** on the loop's subject: where the trap returns `lon` with
code `c'`, the loop writes it back. -/
theorem lp_run (q c c' : Noun)
    (h : nock (lpC2 root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c) lpBat2 =
      some (lpLon r1 r2 r3 r4 jRest callsN seekN r vr c')) :
    nock (lpS root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c) srLoop =
      some (lpS root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c') := by
  have hb : nock (C lpTrapBat (lpS root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r ncN bakedN vr q c)) lpTrapBat =
      some (lpLon r1 r2 r3 r4 jRest callsN seekN r vr c') := by
    nock_open lpTrapBat
    simp only [nock_exec]
    exact h
  rw [srLoop_cut]
  unfold lpTop lpF
  simp only [lpS, srSp, srS3x, srS0, spAfter, spT0, lpLon] at hb ⊢
  simp [nock_exec, hb]

end Loop

/-! ## `accLoop` against the model's loop `sccLoop` -/

section Model

variable {T nc T' : FinMap Bell (VarEntry FinMap)}

theorem get_put' {ν : Type} (m : FinMap Bell ν) (k c : Bell) (v : ν) :
    FinMap.get (m.put k v) c = if c = k then some v else FinMap.get m c := by
  simp [FinMap.put, FinMap.get]

/-- **The accumulator against the model**: the keys `K` hold their nomm in
`T'` and the flags `ft`; the others are absent, with no flags. -/
def AccInv (T' : FinMap Bell (VarEntry FinMap)) (K : Bell → Prop) (M : FinMap Bell Noun) (ft : FlagTab) : Prop :=
  ∀ c, (K c → ∃ e p, FinMap.get T' c = some e ∧ ft c = some p ∧ FinMap.get M c = some (C e.nomm.toNoun (flagNoun p))) ∧
    (¬ K c → FinMap.get M c = none ∧ ft c = none)

theorem accInv_congr {K K' : Bell → Prop} {M : FinMap Bell Noun} {ft ft' : FlagTab} (hK : ∀ c, K c ↔ K' c)
    (hf : ∀ c, ft c = ft' c) (h : AccInv T' K M ft) : AccInv T' K' M ft' := by
  intro c
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨e, p, h1, h2, h3⟩ := (h c).1 ((hK c).2 hk); exact ⟨e, p, h1, (hf c) ▸ h2, h3⟩
  · obtain ⟨h1, h2⟩ := (h c).2 (fun h' => hk ((hK c).1 h')); exact ⟨h1, (hf c) ▸ h2⟩

theorem decF_flag (n : Noun) (p : Bool × Bool) : decF (C n (flagNoun p)) = some p := by
  obtain ⟨a, b⟩ := p; cases a <;> cases b <;> rfl

theorem accFt_of {K : Bell → Prop} {M : FinMap Bell Noun} {ft : FlagTab} (h : AccInv T' K M ft) : accFt M = ft := by
  funext c
  unfold accFt
  by_cases hk : K c
  · obtain ⟨e, p, -, hp, hm⟩ := (h c).1 hk; rw [hm, hp]; simp [decF_flag]
  · obtain ⟨hm, hf⟩ := (h c).2 hk; rw [hm, hf]; rfl

open Classical in
theorem st1_fold (hA : AddsTo T nc T') : ∀ (L : List Bell) (K : Bell → Prop) (M : FinMap Bell Noun) (ft : FlagTab),
    L.Nodup → (∀ b ∈ L, ¬ K b ∧ ∃ e, FinMap.get nc b = some e) → AccInv T' K M ft →
    ∃ M1, foldO (st1 nc) L M = some M1 ∧
      AccInv T' (fun c => K c ∨ c ∈ L) M1 (fun c => if c ∈ L then some (false, false) else ft c)
  | [], K, M, ft, _, _, h => ⟨M, rfl, accInv_congr (fun c => by simp) (fun c => by simp) h⟩
  | x :: L, K, M, ft, hd, hL, h => by
    obtain ⟨hxK, e, he⟩ := hL x List.mem_cons_self
    have hT' := (hA.new x e he).2
    have h1 : AccInv T' (fun c => K c ∨ c = x) (M.put x (C e.nomm.toNoun (C (A 1) (A 1))))
        (fun c => if c = x then some (false, false) else ft c) := by
      intro c
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · by_cases hc : c = x
        · subst hc; exact ⟨e, (false, false), hT', by simp, by rw [get_put']; simp; rfl⟩
        · obtain ⟨e', p, h1, h2, h3⟩ := (h c).1 (hk.resolve_right hc)
          exact ⟨e', p, h1, by simp [hc, h2], by rw [get_put', if_neg hc]; exact h3⟩
      · have hc : c ≠ x := fun e => hk (Or.inr e)
        obtain ⟨h1, h2⟩ := (h c).2 (fun h' => hk (Or.inl h'))
        exact ⟨by rw [get_put', if_neg hc]; exact h1, by simp [hc, h2]⟩
    have hd' := List.nodup_cons.1 hd
    obtain ⟨M1, hf, hinv⟩ := st1_fold hA L (fun c => K c ∨ c = x) _ _ hd'.2
      (fun b hb => ⟨fun h' => h'.elim (hL b (List.mem_cons_of_mem _ hb)).1 (fun e => hd'.1 (e ▸ hb)),
        (hL b (List.mem_cons_of_mem _ hb)).2⟩) h1
    refine ⟨M1, ?_, accInv_congr (fun c => ?_) (fun c => ?_) hinv⟩
    · simp only [foldO, st1, he, Option.map_some, Option.bind_some]; exact hf
    · simp only [List.mem_cons, or_assoc]
    · by_cases h1 : c ∈ L
      · simp [h1]
      · by_cases h2 : c = x
        · subst h2; simp [h1]
        · simp [h1, h2]

theorem wf_of_acc {K : Bell → Prop} {M : FinMap Bell Noun} {ft : FlagTab} (h : AccInv T' K M ft) : WF M := by
  intro c v hv
  by_cases hk : K c
  · obtain ⟨e, p, -, -, hm⟩ := (h c).1 hk
    rw [hm] at hv
    cases hv
    exact ⟨(e.nomm, p.1, p.2), by rw [flagNoun_flag]; rfl⟩
  · rw [((h c).2 hk).1] at hv
    cases hv

theorem foldl_none {α β : Type} (f : β → α → Option β) (L : List α) :
    L.foldl (fun acc b => acc.bind fun g => f g b) none = none := by
  induction L with
  | nil => rfl
  | cons x L ih => exact ih

theorem st2_fold (hA : AddsTo T nc T') : ∀ (L : List Bell) (K : Bell → Prop) (M : FinMap Bell Noun) (f G : FlagTab),
    (∀ b ∈ L, K b ∧ ∃ e, FinMap.get nc b = some e) → AccInv T' K M f →
    L.foldl (fun acc b => acc.bind fun f => (evalFin (nmOf T') f b).map fun pt =>
      fun c => if c = b then some pt else f c) (some f) = some G →
    ∃ M2, foldO (st2 nc) L M = some M2 ∧ AccInv T' K M2 G
  | [], K, M, f, G, _, h, hG => by
    simp only [List.foldl_nil, Option.some.injEq] at hG
    subst hG; exact ⟨M, rfl, h⟩
  | x :: L, K, M, f, G, hL, h, hG => by
    obtain ⟨hxK, e, he⟩ := hL x List.mem_cons_self
    have hT' := (hA.new x e he).2
    obtain ⟨e', p, h1, h2, h3⟩ := (h x).1 hxK
    rw [hT', Option.some.injEq] at h1
    subst h1
    simp only [List.foldl_cons, Option.bind_some] at hG
    unfold evalFin at hG
    simp only [nmOf, hT', Option.map_some, Option.bind_some] at hG
    cases hr : efGo f x.less e.nomm with
    | none => rw [hr] at hG; simp only [Option.map_none] at hG; rw [foldl_none] at hG; cases hG
    | some rr =>
      rw [hr] at hG
      simp only [Option.map_some, Option.map_some] at hG
      have h1 : AccInv T' K (M.put x (C e.nomm.toNoun (flagNoun rr.2)))
          (fun c => if c = x then some rr.2 else f c) := by
        intro c
        refine ⟨fun hk => ?_, fun hk => ?_⟩
        · by_cases hc : c = x
          · subst hc; exact ⟨e, rr.2, hT', by simp, by rw [get_put']; simp⟩
          · obtain ⟨e', p, h1, h2, h3⟩ := (h c).1 hk
            exact ⟨e', p, h1, by simp [hc, h2], by rw [get_put', if_neg hc]; exact h3⟩
        · have hc : c ≠ x := fun e => hk (e ▸ hxK)
          obtain ⟨h1, h2⟩ := (h c).2 hk
          exact ⟨by rw [get_put', if_neg hc]; exact h1, by simp [hc, h2]⟩
      obtain ⟨M2, hf, hinv⟩ := st2_fold hA L K _ _ G (fun b hb => hL b (List.mem_cons_of_mem _ hb)) h1 hG
      refine ⟨M2, ?_, hinv⟩
      have hex : (∃ fb, FinMap.get M x = some (C e.nomm.toNoun fb)) ∧ WF M := ⟨⟨_, h3⟩, wf_of_acc h⟩
      simp only [foldO, st2, he, Option.bind_some, if_pos hex, accFt_of h, hr, Option.map_some]
      exact hf

open Classical in
/-- **`accLoop` is the model's loop** on accumulators that agree with it. -/
theorem acc_loop (hA : AddsTo T nc T') : ∀ (Ls : List (List Bell)) (K : Bell → Prop) (M : FinMap Bell Noun) (ft G : FlagTab),
    Ls.flatten.Nodup → (∀ b ∈ Ls.flatten, ¬ K b ∧ ∃ e, FinMap.get nc b = some e) → AccInv T' K M ft →
    sccLoop (nmOf T') ft Ls = some G →
    ∃ M', accLoop nc M Ls = some M' ∧ AccInv T' (fun c => K c ∨ c ∈ Ls.flatten) M' G
  | [], K, M, ft, G, _, _, h, hG => by
    simp only [sccLoop, Option.some.injEq] at hG
    subst hG
    exact ⟨M, rfl, accInv_congr (fun c => by simp) (fun _ => rfl) h⟩
  | L :: Ls, K, M, ft, G, hd, hL, h, hG => by
    simp only [List.flatten_cons] at hd hL
    have hd1 := (List.nodup_append.1 hd).1
    have hd2 := (List.nodup_append.1 hd).2.1
    have hdis := (List.nodup_append.1 hd).2.2
    simp only [sccLoop] at hG
    cases hs : sccStep (nmOf T') ft L with
    | none => rw [hs] at hG; cases hG
    | some ft' =>
      rw [hs, Option.bind_some] at hG
      obtain ⟨M1, hf1, hi1⟩ := st1_fold hA L K M ft hd1
        (fun b hb => hL b (List.mem_append_left _ hb)) h
      obtain ⟨M2, hf2, hi2⟩ := st2_fold hA L (fun c => K c ∨ c ∈ L) M1 _ ft'
        (fun b hb => ⟨Or.inr hb, (hL b (List.mem_append_left _ hb)).2⟩) hi1 hs
      obtain ⟨M', hf', hi'⟩ := acc_loop hA Ls (fun c => K c ∨ c ∈ L) M2 ft' G hd2
        (fun b hb => ⟨fun h' => h'.elim (hL b (List.mem_append_right _ hb)).1
          (fun h'' => hdis b h'' b hb rfl), (hL b (List.mem_append_right _ hb)).2⟩) hi2 hG
      refine ⟨M', ?_, accInv_congr (fun c => ?_) (fun _ => rfl) hi'⟩
      · simp only [accLoop, accStep, hf1, Option.bind_some, hf2]; exact hf'
      · simp only [List.flatten_cons, List.mem_append, or_assoc]

end Model

/-- The accumulator of the old table: `code.lon` as a map of nouns. -/
noncomputable def accOf (F : FlagTab) (T : FinMap Bell (VarEntry FinMap)) : FinMap Bell Noun :=
  SkaModel.Frame.mapK (fun b e => C e.nomm.toNoun (tabFlags F T b)) T

/-- **The model's loop on the accumulators**: from the old table with total
flags `F`, over a `CoverSpec` list, where `sccLoop` returns `G`, `accLoop`
returns the accumulator of the new table with `G`, and `G` is total on it. -/
theorem acc_final {code nc : FinMap Bell (VarEntry FinMap)} (hA : AddsTo code nc (addCode code nc))
    {L : List (List Bell)} (hL : CoverSpec nc L) {F G : FlagTab}
    (hF0 : ∀ c, FinMap.get code c = none → F c = none)
    (hFt : ∀ c e, FinMap.get code c = some e → ∃ p, F c = some p)
    (hG : sccLoop (nmOf (addCode code nc)) F L = some G) :
    accLoop nc (accOf F code) L = some (accOf G (addCode code nc)) ∧
      ∀ c e, FinMap.get (addCode code nc) c = some e → ∃ p, G c = some p := by
  obtain ⟨hnd, hcov⟩ := hL
  have h0 : AccInv (addCode code nc) (fun c => ∃ e, FinMap.get code c = some e) (accOf F code) F := by
    intro c
    refine ⟨fun ⟨e, he⟩ => ?_, fun hk => ?_⟩
    · obtain ⟨p, hp⟩ := hFt c e he
      refine ⟨e, p, hA.old c e he, hp, ?_⟩
      show (FinMap.get code c).map _ = _
      rw [he]; simp [tabFlags, hp]
    · have hn : FinMap.get code c = none := by
        cases h : FinMap.get code c with
        | none => rfl
        | some e => exact absurd ⟨e, h⟩ hk
      refine ⟨?_, hF0 c hn⟩
      show (FinMap.get code c).map _ = _
      rw [hn]; rfl
  obtain ⟨M', hM', hinv⟩ := acc_loop hA L _ (accOf F code) F G hnd
    (fun b hb => by
      obtain ⟨e, he⟩ := (hcov b).1 hb
      exact ⟨fun ⟨e', he'⟩ => (by rw [(hA.new b e he).1] at he'; cases he'), e, he⟩) h0 hG
  have hK : ∀ c, ((∃ e, FinMap.get code c = some e) ∨ c ∈ L.flatten) ↔ ∃ e, FinMap.get (addCode code nc) c = some e := by
    intro c
    constructor
    · rintro (⟨e, he⟩ | hc)
      · exact ⟨e, hA.old c e he⟩
      · obtain ⟨e, he⟩ := (hcov c).1 hc; exact ⟨e, (hA.new c e he).2⟩
    · rintro ⟨e, he⟩
      rcases hA.cov c e he with h | h
      · exact Or.inl ⟨e, h⟩
      · exact Or.inr ((hcov c).2 ⟨e, h⟩)
  refine ⟨?_, fun c e he => ?_⟩
  · rw [hM']
    congr 1
    apply Subtype.ext
    funext c
    show FinMap.get M' c = (FinMap.get (addCode code nc) c).map _
    by_cases hk : (∃ e, FinMap.get code c = some e) ∨ c ∈ L.flatten
    · obtain ⟨e, p, h1, h2, h3⟩ := (hinv c).1 hk
      rw [h3, h1]; simp [tabFlags, h2]
    · have hn : FinMap.get (addCode code nc) c = none := by
        cases h : FinMap.get (addCode code nc) c with
        | none => rfl
        | some e => exact absurd ((hK c).2 ⟨e, h⟩) hk
      rw [(hinv c).2 hk |>.1, hn]; rfl
  · obtain ⟨e', p, -, h2, -⟩ := (hinv c).1 ((hK c).2 ⟨e, he⟩)
    exact ⟨p, h2⟩

section Top

variable (root : Ident) (r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN : Noun)
  (gr : Callgraph FinMap × Noun)
  (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)

/-- **`LoopRunAt` restated true** (`LoopRunAt` of `PokeLinkLoop.lean` is
false whenever `nc` is not empty: at `Ls = []` the model returns `F` and the
pill leaves `code.lon` unchanged, not the noun of `addCode code nc`): the
list is `CoverSpec`, `code.lon` is the old table with the flags `F`, `F`
total on the old keys. -/
def LoopRunAtT (code nc baked : FinMap Bell (VarEntry FinMap)) (vr : Noun) (F : FlagTab) : Prop :=
  ∀ (Ls : List (FinMap Bell Unit)) (G : FlagTab),
    CoverSpec nc (Ls.map fun S => (FinMap.rap S).map Prod.fst) →
    sccLoop (nmOf (addCode code nc)) F (Ls.map fun S => (FinMap.rap S).map Prod.fst) = some G →
    nock (C (listNoun FinMap.setNoun Ls) (C (nc.toNoun varEntryNoun) (C (baked.toNoun varEntryNoun)
        (srSp root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r (codeNoun (tabFlags F) code) vr)))) srLoop =
      some (C (listNoun FinMap.setNoun Ls) (C (nc.toNoun varEntryNoun) (C (baked.toNoun varEntryNoun)
        (srSp root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r
          (codeNoun (tabFlags G) (addCode code nc)) vr))))

/-- **`LoopRunAtT` from the leaf `EvalFinAt`**: the SCC loop of the pill is
the model's, on every old table with flags total on its keys. -/
theorem loopRunAtT (hE : EvalFinAt) {code nc : FinMap Bell (VarEntry FinMap)} (baked : FinMap Bell (VarEntry FinMap))
    (vr : Noun) (hA : AddsTo code nc (addCode code nc)) {F : FlagTab}
    (hF0 : ∀ c, FinMap.get code c = none → F c = none)
    (hFt : ∀ c e, FinMap.get code c = some e → ∃ p, F c = some p) :
    LoopRunAtT root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r code nc baked vr F := by
  intro Ls G hL hG
  have hacc := (acc_final hA hL hF0 hFt hG).1
  have ht := lp_trap root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r (baked.toNoun varEntryNoun) vr hE nc
    Ls _ _ hacc
  exact lp_run root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r _ _ vr _ _ _ ht

end Top

/-! ## The leaf on `+eval-finalized`, from the generated row -/

/-- The arm `+eval-finalized` of the compiler's core `ana`. -/
noncomputable def efArm : Noun := (slot? 0x57de ana).getD (A 0)
/-- The bunt of the sample of its gate. -/
noncomputable def efSam : Noun := (slot? 245 efArm).getD (A 0)
/-- The battery of its gate. -/
noncomputable def efFol : Noun := (slot? 493 efArm).getD (A 0)
/-- The clue of its hint `~%  %eval-finalized  ..ride  ~`. -/
noncomputable def efClue : Noun := (slot? 507 efArm).getD (A 0)

theorem ana_efArm : slot? 0x57de ana = some efArm := by kernel_rfl

theorem efArm_eq : efArm = C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C (C (A 1) efSam) (C (C (A 1) efFol) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) efClue)) (C (A 0) (A 1))))))) := by kernel_rfl

/-- The battery of the gate of `+eval-finalized` is the formula of row 3 of table `Have`. -/
theorem efFol_fol3 : efFol = Link.Gen.Have.fol3 := by kernel_rfl

/-- The arm builds its gate (the hint is a constant clue). -/
theorem efArm_run (d : Noun) : nock d efArm = some (C efFol (C efSam d)) := by
  rw [efArm_eq]
  generalize efFol = B
  generalize efSam = U
  generalize efClue = K
  simp [nock_exec]

/-- The pill's core `ana` fits what the bell of `+eval-finalized` knows of its context. -/
theorem den_ana_ef : Link.den Link.Gen.Have.st Link.Gen.Have.eval_finalized_ctxK ana := by
  den_fitH

open Classical in
/-- A code entry whose noun is `v`, when there is one. -/
noncomputable def decE (v : Noun) : Option (Nomm × Bool × Bool) :=
  if h : ∃ e, v = Link.codeEntNoun e then some (Classical.choose h) else none

theorem decE_spec {v : Noun} (h : ∃ e, v = Link.codeEntNoun e) : (decE v).map Link.codeEntNoun = some v := by
  unfold decE
  rw [dif_pos h, Option.map_some, ← Classical.choose_spec h]

/-- **A well formed accumulator is the noun-valued image of a code table.** -/
theorem typed_ex {M : FinMap Bell Noun} (hw : WF M) :
    ∃ tab : Link.CodeTab, ∀ c, M.1 c = (tab.1 c).map Link.codeEntNoun := by
  refine ⟨⟨fun c => (M.1 c).bind decE, ?_⟩, fun c => ?_⟩
  · obtain ⟨l, hl⟩ := M.2
    refine ⟨l, fun k hk => hl k ?_⟩
    intro h0
    apply hk
    show (M.1 k).bind decE = none
    rw [h0]
    rfl
  · show M.1 c = ((M.1 c).bind decE).map Link.codeEntNoun
    cases hc : M.1 c with
    | none => rfl
    | some v =>
      show some v = (decE v).map Link.codeEntNoun
      rw [decE_spec (hw c v hc)]

set_option maxHeartbeats 1000000 in
/-- **The leaf `EvalFinAt` is a theorem**: the call `(eval-finalized b acc)` of the loop, on a well formed
accumulator, is the model's `efGo` on the flags of the accumulator. -/
theorem evalFinAt : EvalFinAt := by
  intro M b n fb rr G0 Y hb hw he hs
  obtain ⟨tab, htab⟩ := typed_ex hw
  have hM : M.toNoun id = Link.codeTabNoun tab :=
    Link.finMap_noun_ext id Link.codeEntNoun M tab (fun k => by rw [htab k]; simp)
  have hfl : Link.CodeTab.flags tab = accFt M := by
    funext c
    show (tab.1 c).map (·.2) = (M.1 c).bind decF
    rw [htab c]
    cases tab.1 c with
    | none => rfl
    | some e =>
      obtain ⟨en, ep, et⟩ := e
      cases ep <;> cases et <;> rfl
  have hn : Link.CodeTab.nomm tab b = some n := by
    have h1 := htab b
    rw [show M.1 b = some (C n.toNoun fb) from hb] at h1
    show (tab.1 b).map Prod.fst = some n
    cases ht : tab.1 b with
    | none => rw [ht] at h1; cases h1
    | some e =>
      rw [ht] at h1
      obtain ⟨en, ep, et⟩ := e
      have h2 : C n.toNoun fb = C en.toNoun (C (flag ep) (flag et)) := Option.some.inj h1
      have h3 : n.toNoun = en.toNoun := (Noun.cell.inj h2).1
      rw [Link.State.nomm_inj h3]
      rfl
  have hef : Link.efFin tab b = some rr := by
    unfold Link.efFin
    rw [hn, hfl]
    exact he
  have hm := Link.Gen.Have.«s8/eval-finalized».l2 libP den_ana_ef b tab FastC.ana_lib Link.Fast.ana_layer1
    FastC.ana_layer2 rr hef (A 0) []
  have hk : nock (C efFol (C (C (TKey.enc b) (M.toNoun id)) ana)) efFol =
      some (C rr.1.toNoun (flagNoun rr.2)) := by
    rw [hM, flagNoun_flag, efFol_fol3]
    exact nock_of_minkR hm
  simp [nock_exec] at hs
  unfold lpEf
  simp [nock_exec, hs, ana_efArm, efArm_run, hk]

/-! ## The loop, with no hypothesis on the pill -/

/-- **Push 9**: `LoopRunAtT` at `nc = newCode code baked`, from flags `F` that are total on the old table and
none elsewhere. -/
theorem loopRunAt (root : Ident) (r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN : Noun)
    (gr : Callgraph FinMap × Noun)
    (r : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Noun)
    (code baked : FinMap Bell (VarEntry FinMap)) (vr : Noun) {F : FlagTab}
    (hF0 : ∀ c, FinMap.get code c = none → F c = none)
    (hFt : ∀ c e, FinMap.get code c = some e → ∃ p, F c = some p) :
    LoopRunAtT root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r code (newCode code baked) baked vr F :=
  loopRunAtT root r1 r2 r3 r4 jRest codeN callsN varsN seekN hotN gr r evalFinAt baked vr (addsTo_add code baked)
    hF0 hFt

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.evalFinAt
#print axioms Formalization.Compiler.AnaR.loopRunAt
