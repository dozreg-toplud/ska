import lemmas.RunS.RunJoin
import lemmas.RunS.RunEpiPath
import lemmas.RunS.RunFrontV

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `+kern` (track RN1, 2026-12-10)

`+kern` (Hoon line 5109) meets a lazy need from one new register `r`: `+walk-lazy` over the need with a gate that
puts, in front of the block of each entry, the ops of `+kern-need` (line 5141), which take the noun in `r` apart
into the registers of the entry.  In the block `o` the ops read `r`; in another lazy block they read a proxy of
`r` (`+proxy`, line 5124), which the open code reads as `r`.

The law: **the run of the new code from `o` with the request "`r` holds `v`" is the run of the old code from `o`
with the requests of the need about `v`.**

1. `KDo`: ops that fill a need from the noun in a register.  `kernLoop_sem`: **the ops of `+kern-need` fill the
   need from the noun in the source register**, up to new registers, or crash at the `%cel` where the noun lacks
   a cell that the need takes apart.
2. `kern_gate`: the law of the gate (`GateLaw` of `RunMede.lean`, so the walk is `walk_wk`).
3. `KernPost`, `kern_law`: what `+kern` leaves, and the law.
4. `twin_kern`: `+kern` reading `soft.gen` is `+kern` when no soft call is open after it.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The ops of `+kern-need` -/

theorem runOps_mov (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (s d : Nat) (rest : List Pole) (m : Regs)
    (v : Noun) (h : read s m = some v) :
    runOps O scry st m tr (Pole.mov s d :: rest) = runOps O scry st (HoonMap.put m d (some v)) tr rest := by
  simp [runOps, execPole, localPole, move, get_of_read h]

theorem runOps_cel_atom (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (d : Nat) (rest : List Pole) (m : Regs)
    (n : Nat) (h : read d m = some (Noun.atom n)) :
    runOps O scry st m tr (Pole.cel d :: rest) = some (Tone.two tr, m, tr, st) := by
  simp [runOps, execPole, localPole, h]

theorem runOps_cel_cell (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (d : Nat) (rest : List Pole) (m : Regs)
    (a b : Noun) (h : read d m = some (Noun.cell a b)) :
    runOps O scry st m tr (Pole.cel d :: rest) = runOps O scry st m tr rest := by
  simp [runOps, execPole, localPole, h]

theorem runOps_hed (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (d x : Nat) (rest : List Pole) (m : Regs)
    (a b : Noun) (h : read d m = some (Noun.cell a b)) :
    runOps O scry st m tr (Pole.hed d x :: rest) = runOps O scry st (HoonMap.put m x (some a)) tr rest := by
  simp [runOps, execPole, localPole, store, h]

theorem runOps_tal (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (d x : Nat) (rest : List Pole) (m : Regs)
    (a b : Noun) (h : read d m = some (Noun.cell a b)) :
    runOps O scry st m tr (Pole.tal d x :: rest) = runOps O scry st (HoonMap.put m x (some b)) tr rest := by
  simp [runOps, execPole, localPole, store, h]

/-- The ops `K` fill the need `ned` from the noun in the register `r`: where the need cannot be filled from it
they crash with the trace, and otherwise they give the store that filling gives, up to registers at or above
`B`. -/
def KDo (B : Nat) (r : Nat) (K : List Pole) (ned : Need) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (v : Noun), read r m = some v →
    match fillNeed whole ned v m with
    | none => ∃ m3, runOps O scry st m tr K = some (Tone.two tr, m3, tr, st)
    | some m2 => ∃ m3, runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st) ∧ Agree B m2 m3

/-- The ops that `+kern-need` puts behind a `%hed` or a `%tal`, with it; nothing when there are none. -/
def partOps (op : Pole) (K : List Pole) : List Pole := if K = [] then [] else op :: K

theorem ite_ops (op : Pole) (K ops : List Pole) :
    (if K ++ ops ≠ ops then op :: (K ++ ops) else K ++ ops) = partOps op K ++ ops := by
  unfold partOps
  by_cases h : K = []
  · subst h; simp
  · have hne : K ++ ops ≠ ops := fun e => h (by simpa using e)
    rw [if_pos hne, if_neg h]; rfl

theorem partOps_map (f : Pole → Pole) (op : Pole) (K : List Pole) :
    (partOps op K).map f = partOps (f op) (K.map f) := by
  unfold partOps
  by_cases h : K = []
  · subst h; rfl
  · rw [if_neg h, if_neg (by simpa using h)]; rfl

/-- **A part of a cell.**  The register `d` holds a cell; `op` puts a part of it into the new register `rx`, and
`Kx` fills the need `n` from `rx` (`partOps`).  Where the need cannot be filled from the part the ops crash;
otherwise they give the store that filling gives, up to registers at or above `B`, and `d` holds the cell
still. -/
theorem part_sem {B B' rx d : Nat} {Kx : List Pole} {n : Need} {part cellv : Noun} (op : Pole)
    (hK : KDo B' rx Kx n) (hB : B ≤ rx) (hBB : B ≤ B') (hdB : d < B') (hdn : d ∉ flattenNeed n) (hdx : d ≠ rx)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace)
    (hop : ∀ (m : Regs) (rest : List Pole), read d m = some cellv →
      runOps O scry st m tr (op :: rest) = runOps O scry st (HoonMap.put m rx (some part)) tr rest)
    (m : Regs) (rest : List Pole) (hd : read d m = some cellv) :
    match fillNeed whole n part m with
    | none => ∃ m3, runOps O scry st m tr (partOps op Kx ++ rest) = some (Tone.two tr, m3, tr, st)
    | some m2 => ∃ m3, Agree B m2 m3 ∧ read d m3 = some cellv ∧
        runOps O scry st m tr (partOps op Kx ++ rest) = runOps O scry st m3 tr rest := by
  have h1 := hK σ O scry st tr (HoonMap.put m rx (some part)) part (read_put m rx part)
  have hA1 : Agree B m (HoonMap.put m rx (some part)) := Agree.put_right (Agree.refl B m) rx _ hB
  have hF := FRel.fillNeed whole n part hA1
  unfold partOps
  by_cases hk : Kx = []
  · subst hk
    rw [if_pos rfl, List.nil_append]
    cases e1 : fillNeed whole n part (HoonMap.put m rx (some part)) with
    | none =>
      rw [e1] at h1
      obtain ⟨m3, h3⟩ := h1
      simp [runOps] at h3
    | some m2' =>
      rw [e1] at h1 hF
      obtain ⟨m3, h3, hA3⟩ := h1
      have e3 : m3 = HoonMap.put m rx (some part) := by
        simp only [runOps, Option.some.injEq, Prod.mk.injEq, true_and, and_true] at h3
        exact h3.symm
      subst e3
      cases e0 : fillNeed whole n part m with
      | none => rw [e0] at hF; exact hF.elim
      | some m2 =>
        rw [e0] at hF
        exact ⟨m, Agree.trans (Agree.trans hF (hA3.le hBB)) hA1.symm, hd, rfl⟩
  · rw [if_neg hk, List.cons_append, hop m _ hd, runOps_append]
    cases e1 : fillNeed whole n part (HoonMap.put m rx (some part)) with
    | none =>
      rw [e1] at h1 hF
      obtain ⟨m3, h3⟩ := h1
      rw [FRel.none_right hF]
      exact ⟨m3, by rw [h3]; rfl⟩
    | some m2' =>
      rw [e1] at h1 hF
      obtain ⟨m3, h3, hA3⟩ := h1
      cases e0 : fillNeed whole n part m with
      | none => rw [e0] at hF; exact hF.elim
      | some m2 =>
        rw [e0] at hF
        refine ⟨m3, Agree.trans hF (hA3.le hBB), ?_, by rw [h3]; rfl⟩
        rw [read_congr ((hA3 d hdB).trans ((fillNeed_get whole n part _ m2' e1 d hdn).trans
          (show HoonMap.get (HoonMap.put m rx (some part)) d = HoonMap.get m d by
            rw [HoonMap.get_put, if_neg hdx])))]
        exact hd

/-- What a loop of `+kern-need` for the need `ned` does, from the source register `r` with the ops `ops` so
far: only `re-gen` grows; it puts ops in front, which name registers below the new `re-gen` and which, read
through a renaming `u` that keeps the new registers, fill the need from the noun in `u r`. -/
def KernSpec (u : Nat → Nat) (ned : Need) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole), k r ops g = some (ops', g') →
    r < g.re → (∀ x ∈ flattenNeed ned, x < g.re) →
    ∃ K, ops' = K ++ ops ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g'.re) ∧
      ((∀ x, g.re ≤ x → x < g'.re → u x = x) → KDo g.re (u r) (K.map (renPole u)) ned)

/-- **The part of `+kern-need` for a cell** (lines 5153 to 5175): the tail's ops behind a `%tal`, the head's
behind a `%hed`, the `%cel` check, and the `%mov` into the need's register `d`. -/
theorem kernBoth_sem (u : Nat → Nat) {h t : Need} {kh kt : Nat → List Pole → CM TM (List Pole)}
    (hh : KernSpec u h kh) (ht : KernSpec u t kt) (r d : Nat) (ops : List Pole) (g g' : Gen TM)
    (ops' : List Pole) (hk : kernBoth r d kh kt ops g = some (ops', g')) (hr : r < g.re) (hd : d < g.re)
    (hdh : d ∉ flattenNeed h) (hdt : d ∉ flattenNeed t)
    (hlh : ∀ x ∈ flattenNeed h, x < g.re) (hlt : ∀ x ∈ flattenNeed t, x < g.re) :
    ∃ K, ops' = K ++ ops ∧ g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g'.re) ∧
      (u d = d → (∀ x, g.re ≤ x → x < g'.re → u x = x) →
        ∀ (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) (v : Noun),
          read (u r) m = some v →
          match v with
          | Noun.atom _ => ∃ m3, runOps O scry st m tr (K.map (renPole u)) = some (Tone.two tr, m3, tr, st)
          | Noun.cell a b =>
            match (fillNeed whole h a (HoonMap.put m d (some (Noun.cell a b)))).bind (fillNeed whole t b) with
            | none => ∃ m3, runOps O scry st m tr (K.map (renPole u)) = some (Tone.two tr, m3, tr, st)
            | some m2 => ∃ m3, runOps O scry st m tr (K.map (renPole u)) = some (Tone.zero (A 0), m3, tr, st) ∧
                Agree g.re m2 m3) := by
  unfold kernBoth at hk
  obtain ⟨rt, g1, e1, hk⟩ := bindC_some hk
  have e1' : some (g.re, { g with re := g.re + 1 }) = some (rt, g1) := e1
  cases e1'
  obtain ⟨opsT, g2, eT, hk⟩ := bindC_some hk
  obtain ⟨Kt, hoT, hg2, hre2, hregT, hsemT⟩ := ht g.re ops _ g2 opsT eT (Nat.lt_succ_self _)
    (fun x hx => Nat.lt_succ_of_lt (hlt x hx))
  subst hoT
  rw [ite_ops] at hk
  obtain ⟨rh, g3, e3, hk⟩ := bindC_some hk
  have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (rh, g3) := e3
  cases e3'
  obtain ⟨opsH, g4, eH, hk⟩ := bindC_some hk
  have hre2' : g.re + 1 ≤ g2.re := hre2
  obtain ⟨Kh, hoH, hg4, hre4, hregH, hsemH⟩ := hh g2.re _ _ g4 opsH eH (Nat.lt_succ_self _)
    (fun x hx => by have := hlh x hx; show x < g2.re + 1; omega)
  subst hoH
  rw [ite_ops] at hk
  have hre4' : g2.re + 1 ≤ g4.re := hre4
  by_cases hrd : r = d
  · rw [if_pos hrd] at hk; simp [crashM] at hk
  · rw [if_neg hrd] at hk
    have hk' : some (Pole.mov r d :: Pole.cel d :: (partOps (Pole.hed d g2.re) Kh ++
        (partOps (Pole.tal d g.re) Kt ++ ops)), g4) = some (ops', g') := hk
    cases hk'
    refine ⟨Pole.mov r d :: Pole.cel d :: (partOps (Pole.hed d g2.re) Kh ++ partOps (Pole.tal d g.re) Kt),
      by simp [List.append_assoc], ?_, by omega, ?_, ?_⟩
    · rw [hg4, hg2]
    · intro p hp x hx
      simp only [List.mem_cons, List.mem_append] at hp
      have hpart : ∀ (op : Pole) (K : List Pole), p ∈ partOps op K → p = op ∨ p ∈ K := by
        intro op K hp'
        unfold partOps at hp'
        split at hp'
        · cases hp'
        · exact List.mem_cons.1 hp'
      rcases hp with rfl | rfl | hp | hp
      · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; omega
      · rcases hpart _ _ hp with rfl | hp
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · exact hregH p hp x hx
      · rcases hpart _ _ hp with rfl | hp
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · have := hregT p hp x hx; omega
    · intro hud hu σ O scry st tr m v hv
      have hut : u g.re = g.re := hu g.re (Nat.le_refl _) (by omega)
      have huh : u g2.re = g2.re := hu g2.re (by omega) (by omega)
      have hKt := hsemT (fun x hx hx' => hu x (by have : g.re + 1 ≤ x := hx; omega) (by omega))
      have hKh := hsemH (fun x hx hx' => hu x (by have : g2.re + 1 ≤ x := hx; omega) hx')
      rw [hut] at hKt
      rw [huh] at hKh
      have hmap : (Pole.mov r d :: Pole.cel d :: (partOps (Pole.hed d g2.re) Kh ++
            partOps (Pole.tal d g.re) Kt)).map (renPole u) =
          Pole.mov (u r) d :: Pole.cel d :: (partOps (Pole.hed d g2.re) (Kh.map (renPole u)) ++
            (partOps (Pole.tal d g.re) (Kt.map (renPole u)) ++ [])) := by
        simp only [List.map_cons, List.map_append, partOps_map, renPole, hud, hut, huh, List.append_nil]
      rw [hmap, runOps_mov O scry st tr _ _ _ m v hv]
      have hda : read d (HoonMap.put m d (some v)) = some v := read_put m d v
      cases v with
      | atom n => exact ⟨_, runOps_cel_atom O scry st tr d _ _ n hda⟩
      | cell a b =>
        rw [runOps_cel_cell O scry st tr d _ _ a b hda]
        have pH := part_sem (B := g.re) (Pole.hed d g2.re) hKh (by omega) (show g.re ≤ g2.re + 1 by omega)
          (show d < g2.re + 1 by omega) hdh (by omega) O scry st tr
          (fun m rest hm => runOps_hed O scry st tr d g2.re rest m a b hm) _
          (partOps (Pole.tal d g.re) (Kt.map (renPole u)) ++ []) hda
        show match (fillNeed whole h a (HoonMap.put m d (some (Noun.cell a b)))).bind (fillNeed whole t b) with
          | none => _
          | some m2 => _
        cases eh : fillNeed whole h a (HoonMap.put m d (some (Noun.cell a b))) with
        | none =>
          rw [eh] at pH
          exact pH
        | some mh =>
          rw [eh] at pH
          obtain ⟨mc, hAc, hdc, hrun⟩ := pH
          rw [hrun]
          have pT := part_sem (B := g.re) (Pole.tal d g.re) hKt (Nat.le_refl _) (Nat.le_succ _)
            (show d < g.re + 1 by omega) hdt (by omega) O scry st tr
            (fun m rest hm => runOps_tal O scry st tr d g.re rest m a b hm) mc [] hdc
          have hF := FRel.fillNeed whole t b hAc
          show match fillNeed whole t b mh with
            | none => _
            | some m2 => _
          cases et : fillNeed whole t b mh with
          | none =>
            rw [et] at hF
            rw [FRel.none_left hF] at pT
            exact pT
          | some m2 =>
            rw [et] at hF
            cases ec : fillNeed whole t b mc with
            | none => rw [ec] at hF; exact hF.elim
            | some m2c =>
              rw [ec] at hF pT
              obtain ⟨me, hAe, _, hrun2⟩ := pT
              exact ⟨me, by rw [hrun2]; rfl, Agree.trans hF hAe⟩

/-- **The ops of `+kern-need`** (Hoon line 5141) for a need that names no register twice, read through a renaming
that keeps the registers of the need and the new ones: they fill the need from the noun in the source register,
up to new registers, and crash at a `%cel` where the noun is an atom and the need takes it apart. -/
theorem kernLoop_sem (u : Nat → Nat) : ∀ (ned : Need), (flattenNeed ned).Nodup → (∀ x ∈ flattenNeed ned, u x = x) →
    KernSpec u ned (fun r ops => kernLoop r ned ops)
  | Need.none, _, _ => by
    intro r ops g g' ops' h _ _
    simp only [kernLoop] at h
    have h' : some (ops, g) = some (ops', g') := h
    cases h'
    refine ⟨[], rfl, rfl, Nat.le_refl _, fun p hp => (by cases hp), fun _ σ O scry st tr m v _ => ?_⟩
    rw [fillNeed_none]
    exact ⟨m, rfl, Agree.refl _ _⟩
  | Need.this d, _, hu => by
    intro r ops g g' ops' h hr hlt
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · rw [if_pos hrd] at h; simp [crashM] at h
    · rw [if_neg hrd] at h
      have h' : some (Pole.mov r d :: ops, g) = some (ops', g') := h
      cases h'
      refine ⟨[Pole.mov r d], rfl, rfl, Nat.le_refl _, ?_, fun _ σ O scry st tr m v hv => ?_⟩
      · intro p hp x hx
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hr
        · exact hlt _ (by simp [flattenNeed])
      · rw [fillNeed_this]
        refine ⟨HoonMap.put m d (some v), ?_, Agree.refl _ _⟩
        simp only [List.map_cons, List.map_nil, renPole, hu d (by simp [flattenNeed])]
        rw [runOps_mov O scry st tr _ _ _ m v hv]; rfl
  | Need.pair p q, hnd, hu => by
    intro r ops g g' ops' h hr hlt
    simp only [kernLoop] at h
    obtain ⟨rn, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, { g with re := g.re + 1 }) = some (rn, g0) := e0
    cases e0'
    have hnd' : (flattenNeed p ++ flattenNeed q).Nodup := hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨hnp, hnq, _⟩ := hnd'
    have hlp : ∀ x ∈ flattenNeed p, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
    have hlq : ∀ x ∈ flattenNeed q, x < g.re := fun x hx => hlt x (by simp [flattenNeed, hx])
    obtain ⟨K, hops, hg, hre, hreg, hsem⟩ := kernBoth_sem u
      (kernLoop_sem u p hnp (fun x hx => hu x (by simp [flattenNeed, hx])))
      (kernLoop_sem u q hnq (fun x hx => hu x (by simp [flattenNeed, hx])))
      r g.re ops _ g' ops' h (Nat.lt_succ_of_lt hr) (Nat.lt_succ_self _)
      (fun e => Nat.lt_irrefl _ (hlp _ e)) (fun e => Nat.lt_irrefl _ (hlq _ e))
      (fun x hx => Nat.lt_succ_of_lt (hlp x hx)) (fun x hx => Nat.lt_succ_of_lt (hlq x hx))
    have hre' : g.re + 1 ≤ g'.re := hre
    refine ⟨K, hops, by rw [hg], by omega, hreg, fun hw σ O scry st tr m v hv => ?_⟩
    have hs := hsem (hw g.re (Nat.le_refl _) (by omega))
      (fun x hx hx' => hw x (by have : g.re + 1 ≤ x := hx; omega) hx') σ O scry st tr m v hv
    cases v with
    | atom n => exact hs
    | cell a b =>
      dsimp only at hs
      have hA : Agree g.re m (HoonMap.put m g.re (some (Noun.cell a b))) :=
        Agree.put_right (Agree.refl _ _) _ _ (Nat.le_refl _)
      have hF := FRel.bind whole q b (FRel.fillNeed whole p a hA)
      show match (fillNeed whole p a m).bind (fillNeed whole q b) with
        | none => _
        | some m2 => _
      cases e1 : (fillNeed whole p a m).bind (fillNeed whole q b) with
      | none =>
        rw [e1] at hF
        rw [FRel.none_left hF] at hs
        exact hs
      | some m2 =>
        rw [e1] at hF
        cases e2 : (fillNeed whole p a (HoonMap.put m g.re (some (Noun.cell a b)))).bind (fillNeed whole q b) with
        | none => rw [e2] at hF; exact hF.elim
        | some m2' =>
          rw [e2] at hF hs
          obtain ⟨m3, h3, hA3⟩ := hs
          exact ⟨m3, h3, Agree.trans hF (hA3.le (Nat.le_succ _))⟩
  | Need.both d hh t, hnd, hu => by
    intro r ops g g' ops' h hr hlt
    simp only [kernLoop] at h
    have hnd' : (d :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    obtain ⟨hdn, hnh, hnt, _⟩ := hnd'
    obtain ⟨K, hops, hg, hre, hreg, hsem⟩ := kernBoth_sem u
      (kernLoop_sem u hh hnh (fun x hx => hu x (by simp [flattenNeed, hx])))
      (kernLoop_sem u t hnt (fun x hx => hu x (by simp [flattenNeed, hx])))
      r d ops g g' ops' h hr (hlt d (by simp [flattenNeed]))
      (fun e => hdn (by simp [e])) (fun e => hdn (by simp [e]))
      (fun x hx => hlt x (by simp [flattenNeed, hx])) (fun x hx => hlt x (by simp [flattenNeed, hx]))
    refine ⟨K, hops, hg, hre, hreg, fun hw σ O scry st tr m v hv => ?_⟩
    have hs := hsem (hu d (by simp [flattenNeed])) hw σ O scry st tr m v hv
    cases v with
    | atom n => exact hs
    | cell a b => exact hs

  | Need.lax gg d hh t, hnd, hu => by
    intro r ops g g' ops' h hr hlt
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · rw [if_pos hrd] at h; simp [crashM] at h
    · rw [if_neg hrd] at h
      have h' : some (laxWholeOps r gg d hh t ++ ops, g) = some (ops', g') := h
      cases h'
      have hnd' : (gg :: d :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd
      rw [List.nodup_cons] at hnd'
      refine ⟨laxWholeOps r gg d hh t, rfl, rfl, Nat.le_refl _, ?_, fun _ σ O scry st tr m v hv => ?_⟩
      · intro p hp x hx
        rcases regs_laxWhole r gg d hh t p hp x hx with rfl | hx'
        · exact hr
        · exact hlt x hx'
      · have emap : (laxWholeOps r gg d hh t).map (renPole u) = laxWholeOps (u r) gg d hh t := by
          unfold laxWholeOps
          simp only [List.map_cons, List.map_map, renPole]
          rw [hu gg (by simp [flattenNeed]), hu d (by simp [flattenNeed])]
          congr 2
          refine List.map_congr_left fun x hx => ?_
          show Pole.imm (A 0) (u x) = Pole.imm (A 0) x
          rw [hu x (by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx))]
        rw [emap, fillNeed_lax_whole whole gg d hh t v m rfl]
        exact ⟨_, runOps_lopS O scry st tr _ m _
          (lopS_laxWhole (u r) gg d hh t m v hv (fun e => hnd'.1 (by simp [e]))), Agree.refl _ _⟩

/-! ## 2. The gate of `+kern` -/

theorem lookFold_ne : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → n ≠ Need.none → n' ≠ Need.none
  | [], n, lop, g, g', n', lop', h, hn => by cases h; exact hn
  | a :: l, n, lop, g, g', n', lop', h, hn => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    refine lookFold_ne l n1 lop1 g1 g' n' lop' h ?_
    unfold lookStep at hs
    by_cases ha1 : a = 1
    · subst ha1
      simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      exact hn
    · by_cases ha0 : a = 0
      · simp [ha0] at hs
      · simp only [ha1, ha0, if_false] at hs
        exact (lookPath_fits a (by omega) n lop g g1 n1 lop1 hs).1

theorem lookFold_none : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → n' = Need.none → lop' = lop
  | [], n, lop, g, g', n', lop', h, _ => by cases h; rfl
  | a :: l, n, lop, g, g', n', lop', h, hn => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have e1 := lookFold_none l n1 lop1 g1 g' n' lop' h hn
    unfold lookStep at hs
    by_cases ha1 : a = 1
    · subst ha1
      simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      exact e1
    · by_cases ha0 : a = 0
      · simp [ha0] at hs
      · simp only [ha1, ha0, if_false] at hs
        exact absurd hn (lookFold_ne l n1 lop1 g1 g' n' lop' h (lookPath_fits a (by omega) n lop g g1 n1 lop1 hs).1)

/-- `+sure-require-look` that leaves the need `%none` went into no `%lax` part: it has no ops. -/
theorem sureRequireLook_none (sur : Sure LS) (g g' : Gen TM) (lop : List Pole)
    (h : sureRequireLook sur g = some ((Need.none, lop), g')) : lop = [] := by
  rw [sureRequireLook_eq] at h
  exact lookFold_none _ _ _ g g' _ lop h rfl

/-- Moves and immediates leave a register that they do not name as it is. -/
theorem lopS_get : ∀ (K : List Pole) (m m2 : Regs), lopS K m = some m2 → ∀ x, (∀ p ∈ K, x ∉ Opt.poleRegs p) →
    HoonMap.get m2 x = HoonMap.get m x
  | [], m, m2, h, x, _ => by cases h; rfl
  | p :: K, m, m2, h, x, hx => by
    have hK : ∀ p ∈ K, x ∉ Opt.poleRegs p := fun p hp => hx p (by simp [hp])
    have hp := hx p (by simp)
    cases p with
    | imm n d =>
      simp only [lopS] at h
      rw [lopS_get K _ m2 h x hK, HoonMap.get_put, if_neg (fun e => hp (by simp [Opt.poleRegs, e]))]
    | mov s d =>
      simp only [lopS] at h
      cases e : read s m with
      | none => rw [e] at h; cases h
      | some v =>
        rw [e] at h
        rw [lopS_get K _ m2 h x hK, HoonMap.get_put, if_neg (fun e => hp (by simp [Opt.poleRegs, e]))]
    | _ => simp [lopS] at h

/-- A request filled by no ops: a need that `+sure-require-look` leaves `%none`. -/
theorem opsSem_noop {N : Nat} {P : Regs → Prop} {q : Req}
    (hsem : ∀ m m', Agree N m m' → FRel N (fillReq m q) (fillNeed whole Need.none q.v m')) : OpsSem N P [] [q] := by
  intro σ O scry st tr m m' hA hp
  have hf := hsem m m' hA
  rw [fillNeed_none] at hf
  rw [fills_one]
  cases e : fillReq m q with
  | none => rw [e] at hf; exact hf.elim
  | some m2 => rw [e] at hf; exact ⟨m', rfl, hf, hp⟩

/-- Ops that fill a need from the noun in `r` as a request does (up to new registers), and then the ops of the
looks into `%lax` parts, do what the request does, on a store where `r` holds the noun of the request, and leave
it there. -/
theorem opsSem_of_kdo {N B r : Nat} {K lop : List Pole} {ned' : Need} {q : Req} (hK : KDo B r K ned') (hNB : N ≤ B)
    (hrB : r < B) (hrn : r ∉ flattenNeed ned') (hlr : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x < B ∧ x ≠ r)
    (hfit : ∀ m m', (fillNeed whole ned' q.v m').isSome = (fillReq m q).isSome)
    (hsem : ∀ m m', Agree N m m' → FRel N (fillReq m q) ((fillNeed whole ned' q.v m').bind (lopS lop))) :
    OpsSem N (fun a => read r a = some q.v) (K ++ lop) [q] := by
  intro σ O scry st tr m m' hA hp
  rw [fills_one, runOps_append]
  have hf := hsem m m' hA
  have hi := hfit m m'
  have hk := hK σ O scry st tr m' q.v hp
  cases e1 : fillReq m q with
  | none =>
    rw [e1] at hi
    have e2 : fillNeed whole ned' q.v m' = none := by
      cases e : fillNeed whole ned' q.v m' with
      | none => rfl
      | some _ => rw [e] at hi; cases hi
    rw [e2] at hk
    obtain ⟨m3, h3⟩ := hk
    exact ⟨m3, by rw [h3]; rfl⟩
  | some m2 =>
    rw [e1] at hf
    cases e2 : fillNeed whole ned' q.v m' with
    | none => rw [e2] at hf; exact hf.elim
    | some m2' =>
      rw [e2] at hf hk
      obtain ⟨m4', e4', hA4'⟩ := hf.some_left
      obtain ⟨m3, h3, hA3⟩ := hk
      have hl := lopS_agree lop m2' m3 hA3 (fun p hp x hx => (hlr p hp x hx).1)
      have e4'' : lopS lop m2' = some m4' := e4'
      rw [e4''] at hl
      obtain ⟨m4, e4, hA4⟩ := hl.some_left
      rw [h3]
      refine ⟨m4, runOps_lopS O scry st tr lop m3 m4 e4, Agree.trans hA4' (hA4.le hNB), ?_⟩
      show read r m4 = some q.v
      rw [read_congr ((lopS_get lop m3 m4 e4 r (fun p hp hx => (hlr p hp r hx).2 rfl)).trans
        ((hA3 r hrB).trans (fillNeed_get whole ned' q.v m' m2' e2 r hrn)))]
      exact hp

/-! ### (DEFS) of `+kern-need` (2026-12-17, Fable 5.2, finding F-M) -/

theorem laxWholeOps_dfs {src g r : Nat} {h t : Need} {p : Pole} {x : Nat} (hp : p ∈ laxWholeOps src g r h t)
    (hx : Opt.aliasDst p = some x) : x ∈ flattenNeed (Need.lax g r h t) := by
  simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨y, hy, rfl⟩
  · simp [Opt.aliasDst] at hx; simp [flattenNeed, hx]
  · simp [Opt.aliasDst] at hx; simp [flattenNeed, hx]
  · simp [Opt.aliasDst] at hx; subst hx; simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hy)

theorem mem_ite_cons {α : Type} {c : Prop} [Decidable c] {a : α} {l : List α} {p : α}
    (h : p ∈ if c then a :: l else l) : p = a ∨ p ∈ l := by
  split at h
  · exact List.mem_cons.1 h
  · exact Or.inr h

/-- (DEFS) of `+kern-need`: an op that it adds defines a register of the need or a new one. -/
def KernDfs (ned : Need) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole), k r ops g = some (ops', g') →
    g.re ≤ g'.re ∧ ∀ p ∈ ops', p ∈ ops ∨
      ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned ∨ (g.re ≤ d ∧ d < g'.re)

theorem kernBoth_dfs {h t : Need} {kh kt : Nat → List Pole → CM TM (List Pole)}
    (hh : KernDfs h kh) (ht : KernDfs t kt) (r d : Nat) (ops : List Pole) (g g' : Gen TM)
    (ops' : List Pole) (hk : kernBoth r d kh kt ops g = some (ops', g')) :
    g.re ≤ g'.re ∧ ∀ p ∈ ops', p ∈ ops ∨ ∀ x, Opt.aliasDst p = some x →
      x = d ∨ x ∈ flattenNeed h ∨ x ∈ flattenNeed t ∨ (g.re ≤ x ∧ x < g'.re) := by
  unfold kernBoth at hk
  obtain ⟨rt, g1, e1, hk⟩ := bindC_some hk
  have e1' : some (g.re, { g with re := g.re + 1 }) = some (rt, g1) := e1
  cases e1'
  obtain ⟨opsT, g2, eT, hk⟩ := bindC_some hk
  obtain ⟨hre2, hT⟩ := ht g.re ops _ g2 opsT eT
  obtain ⟨rh, g3, e3, hk⟩ := bindC_some hk
  have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (rh, g3) := e3
  cases e3'
  obtain ⟨opsH, g4, eH, hk⟩ := bindC_some hk
  obtain ⟨hre4, hH⟩ := hh g2.re _ _ g4 opsH eH
  have hre2' : g.re + 1 ≤ g2.re := hre2
  have hre4' : g2.re + 1 ≤ g4.re := hre4
  by_cases hrd : r = d
  · rw [if_pos hrd] at hk; simp [crashM] at hk
  · rw [if_neg hrd] at hk
    have hk' : some ((_ : List Pole), g4) = some (ops', g') := hk
    cases hk'
    refine ⟨by omega, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr (fun x hx => by simp [Opt.aliasDst] at hx; exact Or.inl hx.symm)
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr (fun x hx => by simp [Opt.aliasDst] at hx)
    have hp1 : p = Pole.hed d g2.re ∨ p ∈ opsH := mem_ite_cons hp
    rcases hp1 with rfl | hp1
    · exact Or.inr (fun x hx => by
        simp [Opt.aliasDst] at hx; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    rcases hH p hp1 with hp2 | hd
    · have hp3 : p = Pole.tal d g.re ∨ p ∈ opsT := mem_ite_cons hp2
      rcases hp3 with rfl | hp3
      · exact Or.inr (fun x hx => by
          simp [Opt.aliasDst] at hx; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      rcases hT p hp3 with hp4 | hd
      · exact Or.inl hp4
      · exact Or.inr (fun x hx => (hd x hx).elim (fun h => Or.inr (Or.inr (Or.inl h)))
          (fun h => Or.inr (Or.inr (Or.inr ⟨by have : g.re + 1 ≤ x := h.1; omega, by omega⟩))))
    · exact Or.inr (fun x hx => (hd x hx).elim (fun h => Or.inr (Or.inl h))
        (fun h => Or.inr (Or.inr (Or.inr ⟨by have : g2.re + 1 ≤ x := h.1; omega, h.2⟩))))

theorem kernLoop_dfs : ∀ (ned : Need), KernDfs ned (fun r ops => kernLoop r ned ops)
  | Need.none => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    have h' : some (ops, g) = some (ops', g') := h
    cases h'
    exact ⟨Nat.le_refl _, fun p hp => Or.inl hp⟩
  | Need.this d => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · rw [if_pos hrd] at h; simp [crashM] at h
    · rw [if_neg hrd] at h
      have h' : some (Pole.mov r d :: ops, g) = some (ops', g') := h
      cases h'
      refine ⟨Nat.le_refl _, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inr (fun x hx => by simp [Opt.aliasDst] at hx; exact Or.inl (by simp [flattenNeed, hx]))
      · exact Or.inl hp
  | Need.pair p q => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    obtain ⟨rn, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, { g with re := g.re + 1 }) = some (rn, g0) := e0
    cases e0'
    obtain ⟨hre, hd⟩ := kernBoth_dfs (kernLoop_dfs p) (kernLoop_dfs q) r g.re ops _ g' ops' h
    have hre' : g.re + 1 ≤ g'.re := hre
    refine ⟨by omega, fun x hx => (hd x hx).imp id (fun h' d hdd => ?_)⟩
    rcases h' d hdd with h1 | h1 | h1 | h1
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by simp [flattenNeed, h1])
    · exact Or.inl (by simp [flattenNeed, h1])
    · exact Or.inr ⟨by have : g.re + 1 ≤ d := h1.1; omega, h1.2⟩
  | Need.both d hh t => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    obtain ⟨hre, hd⟩ := kernBoth_dfs (kernLoop_dfs hh) (kernLoop_dfs t) r d ops g g' ops' h
    refine ⟨hre, fun x hx => (hd x hx).imp id (fun h' y hy => ?_)⟩
    rcases h' y hy with h1 | h1 | h1 | h1
    · exact Or.inl (by simp [flattenNeed, h1])
    · exact Or.inl (by simp [flattenNeed, h1])
    · exact Or.inl (by simp [flattenNeed, h1])
    · exact Or.inr h1
  | Need.lax gg d hh t => by
    intro r ops g g' ops' h
    simp only [kernLoop] at h
    by_cases hrd : r = d
    · rw [if_pos hrd] at h; simp [crashM] at h
    · rw [if_neg hrd] at h
      have h' : some (laxWholeOps r gg d hh t ++ ops, g) = some (ops', g') := h
      cases h'
      refine ⟨Nat.le_refl _, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact Or.inr (fun x hx => Or.inl (laxWholeOps_dfs hp hx))
      · exact Or.inl hp

/-- **The gate of `+kern` at one entry**: ops in front of the block of the entry that, in the open code, do what
the request of the entry about `v` does with every `%lax` part whole, on a store where `r` holds `v`; and in a
block other than `o` a proxy of `r` with the tag of the block. -/
theorem kern_gate (r o : Nat) (v : Noun) :
    GateLaw r (fun a => read r a = some v) (fun x => x ≠ o)
      (fun g => r < g.re ∧ HoonMap.get g.cond r = none) (fun f => f = whole) v (kernGate r o) := by
  intro oL sur g g' h hJ hw
  obtain ⟨hrk, hcrk⟩ := hJ
  unfold kernGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨oL, sur, v, whole⟩ : Req)] := fun x hx => by simp [regsOf, hx]
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, hfit, X, _, hsem⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd
    (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re)
  have hsem' : ∀ (x : Nat) (m m' : Regs), Agree r m m' →
      FRel r (fillReq m ⟨x, sur, v, whole⟩) ((fillNeed whole ned' v m').bind (lopS lop)) := fun x m m' hA => by
    have := hsem r hw.re x whole v m m' hA
    rwa [turnF_whole] at this
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have ht1 : g1.tags = g.tags := by rw [hg1]
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some e' => have := hw.ck x e' e; omega
  -- the registers of the need returned are not proxies, and `r` is not one of them
  have hreg1 : ∀ x, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g1.re) →
      x < g1.re ∧ HoonMap.get g.cond x = none ∧ x ≠ r := by
    intro x hx
    rcases hx with h' | h'
    · have := hw.lt x (hin x h')
      exact ⟨by omega, hw.nc x (hin x h'), by omega⟩
    · exact ⟨h'.2, hnone x h'.1, by omega⟩
  have hned : ∀ x ∈ flattenNeed ned', x < g1.re ∧ HoonMap.get g.cond x = none ∧ x ≠ r :=
    fun x hx => hreg1 x (hreg' x hx)
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    have hgg : g1 = g' := by
      have h' : some ((), g1) = some ((), g') := h
      cases h'; rfl
    subst hgg
    subst hne
    have hl := sureRequireLook_none sur g g1 lop h1
    subst hl
    have hg' : ({ g1 with cond := g.cond } : Gen TM) = g1 := by rw [← hc1]
    refine ⟨⟨whole, fun _ => [], rfl, by rw [hg', hg1]; exact Prep.re g _ hre1, fun _ _ => by rw [hc1],
      fun _ _ h => Or.inl (by rw [hc1] at h; exact h), fun _ p hp => (by cases hp), fun _ _ => rfl, ?_,
      fun _ p hp => (by cases hp), ⟨fun _ _ => opsCel_nil, fun _ _ h => Or.inl (by rw [hc1] at h; exact h)⟩,
      OnceK.nil g⟩,
      Nat.lt_of_lt_of_le hrk hre1, by rw [hc1]; exact hcrk⟩
    intro x
    by_cases hxo : x = oL
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, v, whole⟩ : Req) []]
      exact opsSem_noop (q := ⟨x, sur, v, whole⟩) (fun m m' hA => by
        have := hsem' x m m' hA
        rwa [bind_lopS_nil] at this)
    · exact opsSem_other (q := ⟨oL, sur, v, whole⟩) hxo
  · rw [if_neg hne] at h
    obtain ⟨ua, ga, ha, h⟩ := bindC_some h
    obtain ⟨src, g2, h2, h⟩ := bindC_some h
    obtain ⟨ops, g3, h3, h4⟩ := bindC_some h
    -- the ops of the looks
    have hPa := prep_addOps g1 ga oL lop hd1 ha
    have hda : ga.drop = false := by rw [hPa.rest]; exact hd1
    have hca : ga.cond = g.cond := by rw [hPa.rest]; exact hc1
    have hta : ga.tags = g.tags := by rw [hPa.rest]; exact ht1
    have hrea : g1.re ≤ ga.re := hPa.re_le
    -- the source: `r`, or a proxy of it
    have hsrc : g2 = { ga with re := g2.re, cond := g2.cond } ∧ ga.re ≤ g2.re ∧ src < g2.re ∧
        (∀ k, k < ga.re → HoonMap.get g2.cond k = HoonMap.get g.cond k) ∧
        (∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
          (k = ga.re ∧ g2.re = ga.re + 1 ∧ oL ≠ o ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2)) ∧
        unproxy g2.cond src = r := by
      by_cases ho : oL = o
      · rw [if_pos ho] at h2
        have h2' : some (r, ga) = some (src, g2) := h2
        cases h2'
        refine ⟨rfl, Nat.le_refl _, by omega, fun k _ => by rw [hca],
          fun k e hk => Or.inl (by rw [hca] at hk; exact hk), ?_⟩
        unfold unproxy; rw [hca, hcrk]
      · rw [if_neg ho] at h2
        have h2' : (if ga.drop = true then some (ga.re, ({ ga with re := ga.re + 1 } : Gen TM)) else
            (HoonMap.get ga.tags oL).map fun tag =>
              (ga.re, ({ ga with re := ga.re + 1, cond := HoonMap.put ga.cond ga.re (r, tag) } : Gen TM))) =
            some (src, g2) := h2
        rw [if_neg (by rw [hda]; simp)] at h2'
        cases htag : HoonMap.get ga.tags oL with
        | none => rw [htag] at h2'; cases h2'
        | some tag =>
          rw [htag] at h2'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
          obtain ⟨rfl, rfl⟩ := h2'
          refine ⟨rfl, Nat.le_succ _, Nat.lt_succ_self _, fun k hk => ?_, fun k e hk => ?_, ?_⟩
          · show HoonMap.get (HoonMap.put ga.cond ga.re (r, tag)) k = _
            rw [HoonMap.get_put, if_neg (by omega), hca]
          · have hk' : HoonMap.get (HoonMap.put ga.cond ga.re (r, tag)) k = some e := hk
            rw [HoonMap.get_put] at hk'
            by_cases hkk : k = ga.re
            · rw [if_pos hkk] at hk'
              cases hk'
              exact Or.inr ⟨hkk, rfl, ho, rfl, by rw [← hta]; exact htag⟩
            · rw [if_neg hkk, hca] at hk'
              exact Or.inl hk'
          · show unproxy (HoonMap.put ga.cond ga.re (r, tag)) ga.re = r
            simp [unproxy, HoonMap.get_put]
    obtain ⟨hg2, hre2, hsl, hco, hcn, hur⟩ := hsrc
    have hd2 : g2.drop = false := by rw [hg2]; exact hda
    -- `+kern-need`
    have hfix : ∀ x, x < ga.re → HoonMap.get g.cond x = none → unproxy g2.cond x = x := by
      intro x hx hn
      unfold unproxy; rw [hco x hx, hn]
    obtain ⟨K, hops, hg3, hre3, hregK, hsemK⟩ := kernLoop_sem (unproxy g2.cond) ned' hnd'
      (fun x hx => hfix x (by have := (hned x hx).1; omega) (hned x hx).2.1) src [] g2 g3 ops h3 hsl
      (fun x hx => by have := (hned x hx).1; omega)
    have hops' : ops = K := by rw [hops, List.append_nil]
    subst hops'
    have hKDo := hsemK (fun x hx _ => by
      unfold unproxy
      cases e : HoonMap.get g2.cond x with
      | none => rfl
      | some e' =>
        exfalso
        rcases hcn x e' e with h' | h'
        · have := hw.ck x e' h'; omega
        · omega)
    rw [hur] at hKDo
    have hd3 : g3.drop = false := by rw [hg3]; exact hd2
    have hP4 := prep_addOps g3 g' oL ops hd3 h4
    have hc4 : g'.cond = g2.cond := by
      have e4 : g'.cond = g3.cond := by rw [hP4.rest]
      rw [e4, hg3]
    have hre4 : g3.re ≤ g'.re := hP4.re_le
    have heq3 : ({ g3 with cond := g.cond } : Gen TM) = { ga with re := g3.re } := by
      rw [hg3]
      show ({ g2 with re := g3.re, cond := g.cond } : Gen TM) = _
      rw [hg2]
      show ({ ga with re := g3.re, cond := g.cond } : Gen TM) = _
      rw [← hca]
    have hPre0 : Prep (fun _ => []) g g1 := by
      rw [hg1]; exact Prep.re g _ hre1
    have hPre : Prep (fun _ => []) ga { g3 with cond := g.cond } := by
      rw [heq3]; exact Prep.re ga _ (by omega)
    have hlfix : lop.map (renPole (unproxy g2.cond)) = lop := by
      refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id _)
      refine renPole_id _ p fun x hx => ?_
      have := hreg1 x (hlreg p hp x hx)
      exact hfix x (by omega) this.2.1
    -- (CEL), track W: the ops of the looks hold no split, those of `+kern-need` are guarded among themselves
    have hF : FrontCel g g' :=
      (((FrontCel.ofBlocks (g := g) (g' := g1) (by rw [hg1])).trans
        (frontCel_addOps ha (OpsCel.of_noSplit (sureRequireLook_noSplit h1)))).trans
        (FrontCel.ofBlocks (g := ga) (g' := g3) (by rw [hg3, hg2]))).trans
        (frontCel_addOps h4 (kernNeed_cel (r := src) (ned := ned') h3 hnd'
          (fun x hx => by have := (hned x hx).1; omega)).1)
    have hP0 := (((hPre0.trans hPa).trans hPre).trans (hP4.recond g.cond)).of_eq (K' := at1 oL (ops ++ lop))
      (fun x => by simp only [at1]; split <;> simp)
    -- (ONCE), track W: the ops of the looks, then those of `+kern-need` from the source
    obtain ⟨nK, leK, dK⟩ := kernNeed_once (r := src) (ned := ned') h3 hnd'
      (fun x hx => by have := (hned x hx).1; omega)
    have hO := frontO_look h1 hnd (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re) ha
      (gb := g2) (by rw [hg2]) hre2 (by omega)
      ((frontO_addOps (D := fun d => d ∈ flattenNeed ned' ∨ (g2.re ≤ d ∧ d < g'.re)) h4 nK
        (fun d hd => (dK d hd).imp id (fun h' => ⟨h'.1, by omega⟩))).congr (by rw [hg3]) rfl)
    refine ⟨⟨whole, at1 oL (ops ++ lop), rfl, hP0, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hF.opsCel hP0 rfl, fun k e hk => by
        rw [hc4] at hk
        rcases hcn k e hk with h' | ⟨_, _, _, e1, _⟩
        · exact Or.inl h'
        · exact Or.inr (by rw [e1, hc4, hco r (by omega)]; exact hcrk)⟩, (hO.once hP0 rfl).1⟩,
      by omega, by rw [hc4, hco r (by omega)]; exact hcrk⟩
    rotate_left 5
    · intro x p hp d hd
      have hp' : p ∈ ops ++ lop := by
        unfold at1 at hp
        split at hp
        · exact hp
        · cases hp
      have hdd : d ∈ flattenNeed sur.ned ∨ (g.re ≤ d ∧ d < g1.re) ∨ g2.re ≤ d := by
        rcases List.mem_append.1 hp' with hp' | hp'
        · rcases (kernLoop_dfs ned' src [] g2 g3 ops h3).2 p hp' with h0 | h0
          · cases h0
          · rcases h0 d hd with h1 | h1
            · exact (hreg' d h1).imp id Or.inl
            · exact Or.inr (Or.inr h1.1)
        · exact (hlreg p hp' d (aliasDst_mem hd)).imp id Or.inl
      refine ⟨?_, hdd.elim (fun h => Or.inr (hin d h)) (fun h => Or.inl (h.elim (fun h => h.1) (fun h => by omega)))⟩
      rw [hc4]
      cases e : HoonMap.get g2.cond d with
      | none => rfl
      | some e' =>
        exfalso
        rcases hcn d e' e with h' | h'
        · rcases hdd with h1 | h1 | h1
          · rw [hw.nc d (hin d h1)] at h'; cases h'
          · rw [hnone d h1.1] at h'; cases h'
          · have := hw.ck d e' h'; omega
        · rcases hdd with h1 | h1 | h1
          · have := hw.lt d (hin d h1); omega
          · omega
          · omega
    · intro k hk
      rw [hc4, hco k (by omega)]
    · intro k e hk
      rw [hc4] at hk
      rcases hcn k e hk with h' | ⟨a, b, c, d, t⟩
      · exact Or.inl h'
      · exact Or.inr ⟨by omega, by omega, by rw [d]; omega, ⟨oL, sur, v, whole⟩, by simp, c, t⟩
    · intro x p hp y hy
      have hp' : p ∈ ops ++ lop := by
        unfold at1 at hp
        split at hp
        · exact hp
        · cases hp
      rcases List.mem_append.1 hp' with hp' | hp'
      · exact Nat.lt_of_lt_of_le (hregK p hp' y hy) hre4
      · have := (hreg1 y (hlreg p hp' y hy)).1
        omega
    · intro x hx
      by_cases hxo : x = oL
      · subst hxo
        rw [filter_cons_eq (⟨x, sur, v, whole⟩ : Req) []] at hx
        cases hx
      · simp [at1, hxo]
    · intro x
      by_cases hxo : x = oL
      · subst hxo
        rw [filter_cons_eq (⟨x, sur, v, whole⟩ : Req) []]
        have e : at1 x (ops ++ lop) x = ops ++ lop := by simp [at1]
        rw [e, hc4, List.map_append, hlfix]
        exact opsSem_of_kdo (q := ⟨x, sur, v, whole⟩) hKDo (by omega) (by omega) (fun hx => (hned r hx).2.2 rfl)
          (fun p hp y hy => by
            have := hreg1 y (hlreg p hp y hy)
            exact ⟨by omega, this.2.2⟩)
          (fun m m' => hfit x whole whole v m m') (fun m m' hA => hsem' x m m' hA)
      · have e' : at1 oL (ops ++ lop) x = [] := by simp [at1, hxo]
        rw [e']
        exact opsSem_other (q := ⟨oL, sur, v, whole⟩) hxo

/-! ## 3. The law -/

/-- `walk_wk` for a gate that meets every `%lax` part whole. -/
theorem walk_wk_whole {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {J : Gen TM → Prop} {v : Noun}
    {f : Nat → Sure LS → CM TM Unit} (hf : GateLaw N P Q J (fun f => f = whole) v f) (o : Nat) (l : Lazy LS)
    (g g' : Gen TM) (h : walkLazy f o l g = some ((), g')) (hJ : J g) (hw : WalkPre N g (about v o l whole)) :
    (∃ K, Wk N P Q g g' (about v o l whole) K) ∧ J g' := by
  obtain ⟨⟨L', K, hRf, hwk⟩, hJ'⟩ := walk_wk hf o l g g' h hJ hw
  have hL' : L' = about v o l whole := hRf.whole (fun q hq => by
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · unfold entries at hq
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hq; rfl)
  subst hL'
  exact ⟨⟨K, hwk⟩, hJ'⟩

/-- The request that the register `r` holds the noun. -/
theorem fillReq_this (m : Regs) (o r : Nat) (v : Noun) (f : Form) :
    fillReq m ⟨o, ⟨Need.this r, HoonSet.empty⟩, v, f⟩ = some (HoonMap.put m r (some v)) := by
  have h : (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a)
  show (if (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a v).isSome) then
    fillNeed f (Need.this r) v m else none) = _
  rw [if_pos h]; exact fillNeed_this f r v m

/-- A request of the riders at a block is a request of one rider. -/
theorem riders_regs {t : Nat} {rs : List Rider} {e : Req} (he : e ∈ riders t rs) :
    ∃ r ∈ rs, ∀ x ∈ flattenNeed e.sur.ned, x ∈ lazyRegs r.1 := by
  simp only [riders, List.mem_flatMap] at he
  obtain ⟨r, hr, he⟩ := he
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [← regsOf_about r.2.1 t r.1 r.2.2]
  simp only [regsOf, List.mem_flatMap]
  exact ⟨e, he, hx⟩

/-- (JUMPS) of a state whose blocks are the old ones with ops in front, with the old soft calls. -/
theorem NoJmp.keepU {s : GenSf TM} {g' : Gen TM} {t : Nat} (h : NoJmp s t)
    (keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ K, HoonMap.get (unpM g') x = some ⟨b.par, K ++ b.body, b.fin⟩)
    (absent : ∀ x, HoonMap.get (unpM s.g) x = none → HoonMap.get (unpM g') x = none) :
    NoJmp (⟨g', s.soft, s.sofp⟩ : GenSf TM) t := by
  refine h.monoU (fun o b' hb' => ?_) (fun o c' hc' _ => Or.inl ⟨o, c', hc', rfl, rfl⟩)
  cases hg : HoonMap.get (unpM s.g) o with
  | none =>
    have hb'' : HoonMap.get (unpM g') o = some b' := hb'
    rw [absent o hg] at hb''; cases hb''
  | some b =>
    obtain ⟨K, hK⟩ := keep o b hg
    have hb'' : HoonMap.get (unpM g') o = some b' := hb'
    rw [hK] at hb''
    cases hb''
    exact Or.inl ⟨o, b, hg, rfl⟩

/-! ### The view facts of the walk of `+kern` (track W, run three, 2026-12-23) -/

/-- **`FrontW` of the gate of `+kern` at one entry**: (READ) / (COVER) from the model (`kernGate_frontV`), the
rest from the law of the gate. -/
theorem kernGate_fw (r o : Nat) (v : Noun) {oL : Nat} {sur : Sure LS} {g g' : Gen TM} (so : TM SoftCall)
    (sp : TM SoftPart) (h : kernGate r o oL sur g = some ((), g'))
    (hJ : r < g.re ∧ HoonMap.get g.cond r = none) (hw : WalkPre r g [⟨oL, sur, v, whole⟩]) :
    Total.FrontW (· = r) (Total.FrC oL sur) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ ∧
      (r < g'.re ∧ HoonMap.get g'.cond r = none) ∧
      ∃ K, Wk r (fun a => read r a = some v) (fun x => x ≠ o) g g' [⟨oL, sur, v, whole⟩] K := by
  obtain ⟨⟨fe, K, hΦ, w⟩, hJ'⟩ := kern_gate r o v oL sur g g' h hJ hw
  have hΦ' : fe = whole := hΦ
  subst hΦ'
  exact ⟨Total.FrontW.ofWk so sp w (Total.kernGate_frontV so sp h hw.drop hJ.2) (Total.FrontAt.ofWk1 w so sp),
    hJ', K, w⟩

/-- **`FrontW` of `+walk-lazy` with the gate of `+kern`**, entries at blocks: the sources are the register `r`,
the requests are the sure part at `o` and the entries at their blocks, no record is filed. -/
theorem kernWalk_fw (r o : Nat) (l : Lazy LS) (g g' : Gen TM) (so : TM SoftCall) (sp : TM SoftPart)
    (h : walkLazy (kernGate r o) o l g = some ((), g')) (hJ : r < g.re ∧ HoonMap.get g.cond r = none)
    (hw : WalkPre r g (about (A 0) o l whole)) :
    Total.FrontW (· = r) (Total.FrCL o l) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have h' : walkEnts (kernGate r o) (⟨o, [], l.sure⟩ :: l.ents) g = some ((), g') := h
  have hw1 : WalkPre r g ((⟨o, [], l.sure⟩ :: l.ents).map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) := hw
  obtain ⟨_, fw⟩ := Total.walkEnts_fw (S := (· = r)) so sp
    (fun es g => (r < g.re ∧ HoonMap.get g.cond r = none) ∧
      WalkPre r g (es.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)))
    (fun e rest g g1 hI h1 => by
      obtain ⟨hJ0, hw0⟩ := hI
      have hw' : WalkPre r g ([(⟨e.o, e.sure, A 0, whole⟩ : Req)] ++
          rest.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) := hw0
      obtain ⟨fw1, hJ1, K, w1⟩ := kernGate_fw (libS := Formalization.SkaModel.Comp.libRow) r o (A 0) so sp h1
        hJ0 hw'.left
      exact ⟨⟨hJ1, hw'.next w1⟩, fw1⟩)
    _ g g' h' ⟨hJ, hw1⟩
  exact fw.congr (Total.FrCL_iff o l) (fun c ρ => Iff.rfl)

/-- A register of a request of a need (`FrCL`) is a register of the need. -/
theorem frCL_regs {o : Nat} {l : Lazy LS} {x ρ : Nat} (h : Total.FrCL o l x ρ) : ρ ∈ lazyRegs l := by
  unfold lazyRegs
  rw [about_eq]
  rcases h with ⟨_, h⟩ | ⟨e, he, _, h⟩
  · exact List.mem_flatMap.2 ⟨⟨0, l.sure, A 0, whole⟩, List.mem_cons_self, h⟩
  · exact List.mem_flatMap.2 ⟨⟨e.o, e.sure, A 0, whole⟩,
      List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩), h⟩

/-- **What `+kern` at the block `o` leaves**, from the state `s` to `gb` with the register `r`. -/
structure KernPost (s : GenSf TM) (gb : Gen TM) (o : Nat) (laz : Lazy LS) (r : Nat) : Prop where
  ok : StOK ⟨gb, s.soft, s.sofp⟩
  r_eq : r = s.g.re
  re_lt : s.g.re < gb.re
  bo : gb.bo = s.g.bo
  tags : gb.tags = s.g.tags
  /-- a block other than `o` that holds no entry of the need has the same open code -/
  frame : ∀ x, x ≠ o → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → HoonMap.get (unpM gb) x = HoonMap.get (unpM s.g) x
  /-- every block has ops in front, and nothing else is new -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
    ∃ K, HoonMap.get (unpM gb) x = some ⟨b.par, K ++ b.body, b.fin⟩
  absent : ∀ x, HoonMap.get (unpM s.g) x = none → HoonMap.get (unpM gb) x = none
  /-- `r` is no proxy; a new proxy has the tag of the block of an entry of the need, other than `o` -/
  ncond : HoonMap.get gb.cond r = none
  cond : ∀ k e, HoonMap.get gb.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re < k ∧ ∃ q ∈ entries (A 0) laz whole, q.o ≠ o ∧ HoonMap.get s.g.tags q.o = some e.2)
  /-- an old register is a proxy after as before -/
  cond_old : ∀ k, k < s.g.re → HoonMap.get gb.cond k = HoonMap.get s.g.cond k
  /-- (DEFS), since 2026-12-17: the ops of `+kern` define registers of the need and new ones, and not `r` -/
  defs : Defs s ⟨gb, s.soft, s.sofp⟩ (fun x => x ∈ lazyRegs laz)
  nodef : NoDef ⟨gb, s.soft, s.sofp⟩ r
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s → BlkShape ⟨gb, s.soft, s.sofp⟩
  /-- (CEL-KEEP), since 2026-12-23 (run 46): the ops of `+kern` are guarded among themselves -/
  celKeep : CelKeep s ⟨gb, s.soft, s.sofp⟩
  parKeep : ParKeep s ⟨gb, s.soft, s.sofp⟩
  /-- (READ), (COVER), (DEFS-AT) of the walk, for the view (track W, run three, 2026-12-23): `FrontW` of
  `RunFrontV.lean`, in the consumer's text -/
  fw : Total.FrontW (· ∈ [r]) (Total.FrCL o laz) (Total.FrDs s.sofp laz.ents) s ⟨gb, s.soft, s.sofp⟩
  /-- beside `fw`, for the consumer's `hnd`, `hndR`, `hmede`: no front and no need of a new record defines `r`,
  and the source of every new record is `r` (`FrontK` of `RunFrontV.lean`) -/
  fk : Total.FrontK [r] s ⟨gb, s.soft, s.sofp⟩

/-- (G) of the goal at the new hop block, with the need of the goal (run 46, 2026-12-23): the new block has no
op; the entries are old. -/
theorem GoalN.celHop {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) (hok : StOK s) :
    CelG (hopS s th) laz (jmp0 s.g.bo) :=
  ⟨CelLab.emitS_new s opsCel_nil, fun q hq => (hG.cel.entC q hq).emitS_old (EntAt.lt hok (hG.ent q hq)) _,
    fun q hq => (hG.cel.entP q hq).emitS_old (EntAt.lt hok (hG.ent q hq)) _⟩

/-- **The law of `+kern`** (Hoon line 5109), whatever soft calls are open, at a block `o` without parameters
that is no block of a bond, for a need with no entry at a soft label whose registers are in the state, none
twice, none a proxy: the run of the new code from `o` with the request that `r` holds `v` is the run of the old
code from `o` with the requests of the need about `v`. -/
theorem kern_law (s : GenSf TM) (o : Nat) (laz : Lazy LS) (r : Nat) (gb : Gen TM)
    (hk : kern o laz s.g = some (r, gb)) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) (hns : NoSoftEnt s laz)
    (hOo : Own s o) :
    KernPost s gb o laz r ∧
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider), WOld w s (laz :: rs.map (·.1)) →
      NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 o) (about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f ++ riders o rs) =
        RunS (gul := gul) w s (jmp0 o) (about v o laz whole ++ riders o rs) := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft o = none := hG.th_soft
  have hnb : ∀ q ∈ entries (A 0) laz whole, HoonMap.get s.soft q.o = none := by
    intro q hq
    rcases hG.ent q hq with ⟨_, h⟩ | h
    · exact h
    · rw [hns.entries hq] at h; cases h
  -- `+kern`: the register, then the walk
  have hk' : walkLazy (kernGate s.g.re o) o laz { s.g with re := s.g.re + 1 } = some ((), gb) ∧ r = s.g.re := by
    unfold kern at hk
    obtain ⟨r', g1, e1, hk⟩ := bindC_some hk
    have e1' : some (s.g.re, { s.g with re := s.g.re + 1 }) = some (r', g1) := e1
    cases e1'
    have hk2 : (if ({ s.g with re := s.g.re + 1 } : Gen TM).drop = true then (pure s.g.re : CM TM Nat) else
        (walkLazy (kernGate s.g.re o) o laz >>= fun _ => pure s.g.re)) { s.g with re := s.g.re + 1 } =
          some (r, gb) := hk
    rw [if_neg (by show ¬ s.g.drop = true; rw [hok.nodrop]; simp)] at hk2
    obtain ⟨u, g2, hw, hp⟩ := bindC_some hk2
    have hp' : some (s.g.re, g2) = some (r, gb) := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hk'
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hregs : ∀ v, regsOf (about v o laz whole) = lazyRegs laz := fun v => regsOf_about v _ laz whole
  -- the view facts of the walk (track W, run three)
  have hfw : Total.FrontW (· ∈ [s.g.re]) (Total.FrCL o laz) (Total.FrDs s.sofp laz.ents) s
      ⟨gb, s.soft, s.sofp⟩ := by
    have h1 := kernWalk_fw s.g.re o laz _ gb s.soft s.sofp hw
      ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
      ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
    have h0 : Total.FrontW (· = s.g.re) (fun _ _ => False) (fun _ _ => False) s
        ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ := Total.FrontW.same _ rfl rfl rfl (Nat.le_succ _)
    exact ((h0.append h1).monoS (fun ρ hρ => List.mem_singleton.2 hρ)).congr
      (fun x ρ => ⟨Or.inr, fun h' => h'.elim False.elim id⟩)
      (fun c ρ => ⟨fun ⟨e, he, p, hp, _⟩ => (by rw [hns e he] at hp; cases hp),
        fun h' => h'.elim False.elim False.elim⟩)
  have hfk : Total.FrontK [s.g.re] s ⟨gb, s.soft, s.sofp⟩ := by
    have h1 := kernWalk_fw s.g.re o laz _ gb s.soft s.sofp hw
      ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
      ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
    have hne : ∀ ρ, ρ ∈ lazyRegs laz → ρ ∉ [s.g.re] := fun ρ hρ hm => by
      have := hG.regs ρ hρ
      rw [List.mem_singleton.1 hm] at this
      omega
    exact (Total.FrontK.ofAt (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) h1.fa
      (Total.FrontSrc.same _ rfl) (fun r hr => by rw [List.mem_singleton.1 hr]; exact Nat.lt_succ_self _)
      (fun x ρ hc => hne ρ (frCL_regs hc)) (fun _ _ hf => hf.elim)).base rfl rfl
  have walk : ∀ v, (∃ K0, Wk s.g.re (fun a => read s.g.re a = some v) (fun x => x ≠ o)
      { s.g with re := s.g.re + 1 } gb (about v o laz whole) K0) ∧ HoonMap.get gb.cond s.g.re = none := by
    intro v
    obtain ⟨hK, _, hc⟩ := walk_wk_whole (kern_gate s.g.re o v) o laz _ gb hw
      ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
      ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
    exact ⟨hK, hc⟩
  have aboutAt : ∀ (v : Noun) (x : Nat), x ≠ o →
      (about v o laz whole).filter (·.o == x) = (entries v laz whole).filter (·.o == x) := by
    intro v x hx
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
  -- the state
  have hpost : KernPost s gb o laz s.g.re := by
    obtain ⟨⟨K0, hwk⟩, hnc⟩ := walk (A 0)
    have hunp := Wk.unpM (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) hwk hok1
    have hre : s.g.re + 1 ≤ gb.re := hwk.re_le
    refine ⟨Wk.ok (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) hwk hok1 ⟨fun o' c hc => ⟨hwk.nil _ (by
        have hne : c.plain ≠ o := fun e => (hOo o' c hc).2.1 e.symm
        rw [aboutAt _ _ hne]
        exact filter_o_nil (fun q hq' => by
          obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
          rw [← ho]; exact (hG.own.ent q' hq'' o' c hc).2.1)), hwk.nil _ (by
        have hne : c.last ≠ o := fun e => (hOo o' c hc).1 e.symm
        rw [aboutAt _ _ hne]
        exact filter_o_nil (fun q hq' => by
          obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
          rw [← ho]; exact (hG.own.ent q' hq'' o' c hc).1))⟩,
        noPl2_of_nil hwk.nil (about_nb hG.th_soft (fun q hq => EntAt.soft_none hok (hG.ent q hq)) _ _)⟩, rfl, by omega, hwk.bo, hwk.tags,
      ?_, ?_, ?_, hnc, ?_, fun k hk => hwk.cond_old k (Nat.lt_succ_of_lt hk),
      (Defs.prepU (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) (s' := ⟨gb, s.soft, s.sofp⟩) rfl _ hunp
        (fun x p hp d hd => by
          have := hwk.defsK x p hp d hd
          rw [regsOf_about] at this; exact this)).base (Nat.le_succ _) rfl rfl rfl,
      NoDef.prepU (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) (s' := ⟨gb, s.soft, s.sofp⟩)
        ((NoDef.of_ge hok (Nat.le_refl _)).same rfl rfl rfl) rfl _ hunp (fun x p hp d hd e => by
          have := hwk.defsK x p hp d hd
          rw [regsOf_about] at this
          rcases this with h | h
          · have h' : s.g.re + 1 ≤ d := h
            omega
          · have := hG.regs d h; omega), fun hS => (BlkShape.same (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) hS rfl).wk hok1 hwk rfl rfl
            (celLab_about (fun q hq => (hG.cel.entC q hq).same rfl) (A 0) (hG.cel.thC.same rfl) whole)
            ((defFresh_about hG.defFresh (A 0) _ whole).same rfl),
          (CelKeep.same (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) rfl).trans
            (hwk.celKeep (s' := ⟨gb, s.soft, s.sofp⟩) rfl) (Nat.le_refl _),
          (ParKeep.same (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) rfl).trans
            (hwk.parKeep (s' := ⟨gb, s.soft, s.sofp⟩) rfl) (Nat.le_refl _), hfw, hfk⟩
    · intro x hx hq
      rw [hunp x, hwk.nil x (by rw [aboutAt _ x hx]; exact filter_o_nil hq)]
      show (HoonMap.get (unpM s.g) x).map _ = _
      cases HoonMap.get (unpM s.g) x <;> rfl
    · intro x b hb
      refine ⟨(K0 x).map (renPole (unproxy gb.cond)), ?_⟩
      rw [hunp x]
      show (HoonMap.get (unpM s.g) x).map _ = _
      rw [hb]; rfl
    · intro x hb
      rw [hunp x]
      show (HoonMap.get (unpM s.g) x).map _ = _
      rw [hb]; rfl
    · intro k e hk
      rcases hwk.cond_new k e hk with h' | ⟨a, _, _, q, hq, hQ, ht⟩
      · exact Or.inl h'
      · refine Or.inr ⟨a, q, ?_, hQ, ht⟩
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact (hQ rfl).elim
        · exact hq
  refine ⟨hpost, ?_⟩
  -- the run
  intro σ w v f rs hW hN hRA
  obtain ⟨⟨K0, hwk⟩, _⟩ := walk v
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy gb.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef]; exact hwk.unpM hok1 x
  have hsemK : ∀ x, OpsSem s.g.re (fun a => read s.g.re a = some v) (K x)
      ((about v o laz whole).filter (·.o == x)) := by
    intro x; rw [hKdef]; exact hwk.sem x
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
  -- the registers of the need, and those of the riders and the other frames
  have inLaz : ∀ q ∈ about v o laz whole, ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs laz := by
    intro q hq x hx
    rw [← hregs v]
    simp only [regsOf, List.mem_flatMap]
    exact ⟨q, hq, hx⟩
  have outR : ∀ t, ∀ e ∈ riders t rs, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := by
    intro t e he x hx
    obtain ⟨r, hr, hin⟩ := riders_regs he
    exact ⟨(hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x (hin x hx), fun hl => hRl r hr x hl (hin x hx)⟩
  have outF : ∀ e ∈ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := fun e he x hx =>
    ⟨((hW.frames e he).2 x hx).1, ((hW.frames e he).2 x hx).2 laz (by simp)⟩
  have outM : ∀ (x : Nat), ∀ e ∈ (riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x),
      ∀ y ∈ flattenNeed e.sur.ned, y < s.g.re ∧ y ∉ lazyRegs laz := by
    intro x e he y hy
    rcases List.mem_append.1 he with he | he
    · exact outR o e (List.mem_filter.1 he).1 y hy
    · exact outF e (List.mem_filter.1 he).1 y hy
  -- the requests at each block
  have habout : about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f =
      [⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v, f⟩] := rfl
  have fqx : ∀ x, ((about v o laz whole ++ riders o rs) ++ w.frames).filter (·.o == x) =
      (about v o laz whole).filter (·.o == x) ++ ((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x
    rw [List.filter_append, List.filter_append, List.append_assoc]
  have fq'x : ∀ x, x ≠ o →
      ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames).filter (·.o == x) =
        (riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
    intro x hx
    rw [habout, List.cons_append, List.nil_append, List.cons_append, filter_cons_ne (Ne.symm hx),
      List.filter_append]
  have fq'o : ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames).filter
      (·.o == o) = ⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v, f⟩ ::
        ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) := by
    rw [habout, List.cons_append, List.nil_append, List.cons_append,
      filter_cons_eq (⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v, f⟩ : Req), List.filter_append]
  have hswap : ∀ (x : Nat) (a : Regs), fills a (((about v o laz whole ++ riders o rs) ++ w.frames).filter (·.o == x)) =
      fills a (((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) ++
        (about v o laz whole).filter (·.o == x)) := by
    intro x a
    rw [fqx x]
    refine fills_swap _ _ a ?_
    intro q hq e he y hy hy'
    exact (outM x e he y hy').2 (inLaz q (List.mem_filter.1 hq).1 y hy)
  have hkeepP : ∀ (x : Nat) (a y : Regs),
      fills a ((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) = some y →
      HoonMap.get y s.g.re = HoonMap.get a s.g.re := by
    intro x a y hy
    exact fills_get _ a y hy s.g.re (fun q hq hin => Nat.lt_irrefl _ (outM x q hq _ hin).1)
  have hStable : Stable s.g.re (fun a : Regs => read s.g.re a = some v) := by
    intro a a' ha hab
    show read s.g.re a' = some v
    rw [read_congr (hab s.g.re (Nat.le_refl _))]; exact ha
  have hlabA : ∀ (L : List Req), (∀ q ∈ L, HoonMap.get s.sofp q.o = none) →
      labs s ((L ++ riders o rs) ++ w.frames) = labs s (ridersE rs) ++ labs s w.frames := by
    intro L hL
    rw [labs_append, labs_append, labs_riders hno rs, labs_nil_of hL, List.nil_append]
  have hlab : labs s ((about v o laz whole ++ riders o rs) ++ w.frames) =
      labs s (ridersE rs) ++ labs s w.frames := hlabA _ (fun q hq => by
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hno
    · exact hns.entries hq)
  have hlab' : labs s ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames) =
      labs s (ridersE rs) ++ labs s w.frames := hlabA _ (fun q hq => by
    rw [habout, List.mem_singleton] at hq
    rw [hq]; exact hno)
  refine RunS_prep (s' := ⟨gb, s.soft, s.sofp⟩) hok hStable K hunp rfl rfl
    (fun k hk => hwk.cond_old k (Nat.lt_succ_of_lt hk)) ?_ o ⟨bt, hbt, hpar⟩ hso w _ _
    (labsU_of_labs (hlab'.trans hlab.symm)) ?_ ?_ ?_
  · intro x e he
    have hxo : x ≠ o := fun h => by rw [h, hso] at he; cases he
    rw [hKdef, hwk.nil x (by
      rw [aboutAt _ x hxo]
      exact filter_o_nil (fun q hq hqx => by
        obtain ⟨q', hq', ho, _⟩ := entries_o hq
        rw [← hqx, ← ho, hnb q' hq'] at he; cases he))]
    rfl
  · intro q hq y hy
    rcases List.mem_append.1 (List.mem_filter.1 hq).1 with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact hG.regs y (inLaz q hq y hy)
      · exact (outR o q hq y hy).1
    · exact (outF q hq y hy).1
  · intro x hxo st tr a a' hA hp
    rw [fq'x x hxo]
    refine entryRel_of_sem (hsemK x) w.O gul st tr _ _ _ a a' (FRel.fills _ hA) ?_ (hswap x a)
    intro y hy
    show read s.g.re y = some v
    rw [read_congr (hkeepP x a' y hy)]; exact hp
  · rw [fq'o]
    refine entryRel_of_sem (hsemK o) w.O gul w.st w.trace _
      ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) _ w.store w.store ?_ ?_ (hswap o w.store)
    · rw [fills_cons, fillReq_this]
      exact FRel.fills _ (Agree.put_right (Agree.refl _ _) _ _ (Nat.le_refl _))
    · intro y hy
      rw [fills_cons, fillReq_this] at hy
      show read s.g.re y = some v
      rw [read_congr (hkeepP o _ y hy)]
      exact read_put _ _ _

/-! ## 4. `+kern` reading `soft.gen` -/

/-- The gate of `+kern` reading `sofp.gen` is the gate of `+kern` at a block that is no soft label. -/
theorem twin_kernGate {D : Nat → Prop} (r o oLaz : Nat) (sur : Sure LS) (hD : D oLaz) :
    Twin D (kernGateS r o oLaz sur) (kernGate r o oLaz sur) := by
  unfold kernGateS kernGate
  refine Twin.sofp oLaz hD ?_
  simp only [softLookA, Option.isSome_none, Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
  refine Twin.bind (Twin.lift _) (fun p => ?_)
  obtain ⟨ned, lop⟩ := p
  simp only
  by_cases hn : ned = Need.none
  · rw [if_pos hn, if_pos hn]; exact Twin.pure ()
  · rw [if_neg hn, if_neg hn]; exact Twin.lift _

/-- **`+kern` reading `sofp.gen` is `+kern`** where its block and the blocks of the entries are no soft labels. -/
theorem twin_kern {D : Nat → Prop} (o : Nat) (laz : Lazy LS) (ho : D o) (hl : ∀ e ∈ laz.ents, D e.o) :
    Twin D (kernS o laz) (kern o laz) := by
  unfold kernS kern
  refine Twin.bind (Twin.lift _) (fun r => Twin.get (fun s => ?_))
  by_cases hd : s.g.drop = true
  · simp only [hd, ↓reduceIte]; exact Twin.pure r
  · simp only [hd]
    exact Twin.bind (twin_walkLazy (fun o' sur ho' => twin_kernGate r o o' sur ho') o laz ho hl) (fun _ => Twin.pure r)

/-! ## 5. `+kerf`: a hop block and `+kern` at it -/

/-- **`+kerf` reading `sofp.gen` is `+kerf`** toward a need with no entry at a soft label: it leaves `soft.gen`
and `sofp.gen` as they were. -/
theorem twin_kerf (nex : NextL LS) {s s' : GenSf TM} {a : Nat × Nat} (hok : StOK s)
    (h : kerfS nex s = some (a, s')) (hl : NoSoftEnt s nex.laz) :
    s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ kerf nex s.g = some (a, s'.g) := by
  unfold kerfS at h
  unfold kerf
  exact Twin.emit (DL := fun x => ∃ e ∈ nex.laz.ents, e.o = x)
    (fun o => Twin.bind (twin_kern o nex.laz (Or.inl rfl) (fun e he => Or.inr ⟨e, he, rfl⟩)) fun r =>
      Twin.pure (o, r)) hok h (fun x ⟨e, he, hx⟩ => hx ▸ hl e he)

/-- **What `+kerf` leaves** (Hoon line 5078), from the state `s` to `s'` with the block `o` and the register `r`,
for the `next` of the need `laz` and the target `th`. -/
structure KerfPost (s s' : GenSf TM) (laz : Lazy LS) (th : Jmp) (o r : Nat) (gul : Noun := A 0) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  sofp : s'.sofp = s.sofp
  o_eq : o = s.g.bo
  r_eq : r = s.g.re
  bo : s'.g.bo = s.g.bo + 1
  re_lt : s.g.re < s'.g.re
  tags : s'.g.tags = s.g.tags
  /-- an old block that holds no entry of the need has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block has ops in front, and nothing else is new -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
    ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩
  /-- `o` is a block without parameters -/
  blk : ∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = []
  /-- `r` is no proxy; a new proxy has the tag of the block of an entry of the need -/
  ncond : HoonMap.get s'.g.cond r = none
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re < k ∧ ∃ q ∈ entries (A 0) laz whole, HoonMap.get s.g.tags q.o = some e.2)
  /-- an old register is a proxy after as before -/
  cond_old : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  /-- the run from `o` with the request that `r` holds `v` is the run of the old code from `th` with the requests
  of the need about `v` -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider), WOld w s (laz :: rs.map (·.1)) →
    NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    RunS (gul := gul) w s' (jmp0 o) (riders o ((ofSure ⟨Need.this r, HoonSet.empty⟩, v, f) :: rs)) =
      RunS (gul := gul) w s th (riders th.there ((laz, v, whole) :: rs))
  /-- (JUMPS), since 2026-12-17: the new block hops to the target, `+kern` puts ops in front of blocks -/
  jumps : Jmps s s' (fun t => t = th.there)
  /-- (EPI-DOM), since 2026-12-21 (run 34): the frame of the edges; the one new block hops to the target -/
  edges : EJ s.g.bo s s' (fun t => t = th.there)
  /-- (DEFS), since 2026-12-17: `+kerf` writes registers of the need and new ones, and not `r` -/
  defs : Defs s s' (fun x => x ∈ lazyRegs laz)
  nodef : NoDef s' r
  /-- (TH-NOJMP), since 2026-12-20: the new block is no jump target -/
  nojmp : NoJmp s o → NoJmp s' o
  /-- (OWN), since 2026-12-20: the new block belongs to no call -/
  own_o : Own s' o
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s → BlkShape s'
  /-- (CEL-KEEP), (CEL-G), since 2026-12-23 (run 46): the ops of `+kerf` are guarded among themselves, and the
  block `o` holds only them -/
  celKeep : CelKeep s s'
  parKeep : ParKeep s s'
  cel_o : CelLab s' o
  /-- (READ), (COVER), (DEFS-AT) of the walk of `+kern`, from the state after the hop block, for the view (track W,
  run three, 2026-12-23): `FrontW` of `RunFrontV.lean`, in the consumer's text -/
  fw : Total.FrontW (· ∈ [r]) (Total.FrCL o laz) (Total.FrDs s.sofp laz.ents) (hopS s th) s'
  /-- beside `fw`: `FrontK` of `RunFrontV.lean` -/
  fk : Total.FrontK [r] (hopS s th) s'

/-- The law of `+kerf` from its two steps: the hop block is `hopS s th`, and `+kern` runs at it. -/
theorem kerf_steps {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {r : Nat} {gb : Gen TM}
    (hk : kern s.g.bo laz (hopS s th).g = some (r, gb)) (hok : StOK s)
    (hG : GoalN s laz th) (hns : NoSoftEnt s laz) : KerfPost (gul := gul) s ⟨gb, s.soft, s.sofp⟩ laz th s.g.bo r := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      hok.soft_none (Nat.le_refl _),
      fun q hq => (hG.ent q hq).imp (fun h => ⟨by rw [old1 _ h.1]; exact h.1, h.2⟩) (fun h => h),
      hG.regs, hG.nodup, hG.ncond, hG.once.emit _ (by simp [Opt.blockDefs]),
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩,
      ⟨CelLab.emitS_new s opsCel_nil, fun q hq => (hG.cel.entC q hq).emitS_old (EntAt.lt hok (hG.ent q hq)) _,
    fun q hq => (hG.cel.entP q hq).emitS_old (EntAt.lt hok (hG.ent q hq)) _⟩⟩
  obtain ⟨KP, KR⟩ := kern_law (gul := gul) (hopS s th) s.g.bo laz r gb hk hok1 hG1 hns
    ((Own.of_ge hok (Nat.le_refl _)).same rfl)
  refine ⟨KP.ok, rfl, rfl, rfl, KP.r_eq, KP.bo, KP.re_lt, KP.tags, ?_, ?_, ?_, KP.ncond, ?_, KP.cond_old, ?_,
    fun t _ hn hj => (hj.emit _ (by simp [finTargets]; exact hn)).keepU KP.keep KP.absent,
    (EJ.emit hok (T := fun t => t = th.there) ⟨[], [], Termin.hop th⟩ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht)).trans
      (EJ.keepU (s := hopS s th) (s' := ⟨gb, s.soft, s.sofp⟩) hok1.elt (fun _ => False) rfl KP.keep KP.absent)
      (Nat.le_succ _) (fun _ hf => hf.elim),
    (Defs.emit hok (R := fun x => x ∈ lazyRegs laz) ⟨[], [], Termin.hop th⟩ (by simp [Opt.blockDefs])).trans
      KP.defs (Nat.le_refl _) (fun _ _ h => h), KP.nodef,
    fun hj => (hj.emit _ (fun hm => by
      have e : s.g.bo = th.there := List.mem_singleton.1 hm
      omega)).keepU KP.keep KP.absent, (Own.of_ge hok (Nat.le_refl _)).same rfl, fun hS => KP.shape (hS.emitHop hok.toLab [] hG.th_args ht (par_nil_of_unp hG.th_blk) hG.cel.thC),
    (CelKeep.emitS s _).trans KP.celKeep (Nat.le_succ _),
    (ParKeep.emitS s _).trans KP.parKeep (Nat.le_succ _),
    KP.celKeep s.g.bo (Nat.lt_succ_self _) (CelLab.emitS_new s opsCel_nil), KP.fw, KP.fk⟩
  · intro x hx hno
    show HoonMap.get (unpM gb) x = _
    rw [KP.frame x (Nat.ne_of_lt hx) hno, U1, if_neg (Nat.ne_of_lt hx)]
  · intro x b hb
    have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
    exact KP.keep x b (by rw [U1, if_neg (Nat.ne_of_lt hx)]; exact hb)
  · obtain ⟨K, hK⟩ := KP.keep s.g.bo _ (by rw [U1, if_pos rfl])
    exact ⟨_, hK, rfl⟩
  · intro k e hke
    rcases KP.cond k e hke with h' | ⟨hlt, q, hq, _, htag⟩
    · exact Or.inl h'
    · exact Or.inr ⟨hlt, q, hq, htag⟩
  · intro σ w v f rs hW hN hRA
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    have hRA' : RidersApart ((laz, v, whole) :: rs) :=
      (ridersApart_iff ((laz, v, whole) :: rs)).2 ((ridersApart_iff ((laz, A 0, whole) :: rs)).1 hRA)
    have hE : ∀ q ∈ ridersE ((laz, v, whole) :: rs), q.o < s.g.bo := by
      intro q hq
      rw [ridersE_cons] at hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨q', hq', ho, _⟩ := entries_o h
        rw [← ho]; exact EntAt.lt hok (hG.ent q' hq')
      · exact hN.ridersE_lt hok q h
    have hW1 : WOld w (hopS s th) (laz :: rs.map (·.1)) :=
      ⟨hW.store, fun q hq => ⟨by have := (hW.frames q hq).1; show q.o < s.g.bo + 1; omega, (hW.frames q hq).2⟩, by wold_good⟩
    have hN1 : NeedsOK (hopS s th) (rs.map (·.1)) := fun l hl =>
      ⟨(hN l hl).1, fun q hq => Nat.lt_succ_of_lt ((hN l hl).2 q hq)⟩
    rw [← hop_law hok th hG.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF, riders_cons, riders_cons]
    exact KR w v f rs hW1 hN1 hRA

/-- **`+kerf` is its two steps**: the hop block `hopS s th`, and `+kern` at it. -/
theorem kerf_open {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : liftS (kerf ⟨laz, th⟩) s = some ((o, r), s')) (hok : StOK s) :
    ∃ gb, kern s.g.bo laz (hopS s th).g = some (r, gb) ∧ o = s.g.bo ∧ s' = ⟨gb, s.soft, s.sofp⟩ := by
  unfold kerf at h
  rw [liftS_bind] at h
  obtain ⟨o', s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  rw [liftS_bind] at h
  obtain ⟨r', s2, hk, h⟩ := bind_some h
  simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨gb, hk0, rfl⟩ := liftS_some hk
  exact ⟨gb, hk0, rfl, rfl⟩

/-- **The law of `+kerf`** (Hoon line 5078), whatever soft calls are open, for a `next` that is a goal of the
state and whose need has no entry at a soft label. -/
theorem kerf_law {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : liftS (kerf ⟨laz, th⟩) s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hns : NoSoftEnt s laz) : KerfPost (gul := gul) s s' laz th o r := by
  obtain ⟨gb, hk0, rfl, rfl⟩ := kerf_open h hok
  exact kerf_steps (gul := gul) hk0 hok hG hns

#print axioms kernWalk_fw

end Formalization.SkaModel.RunSpec
