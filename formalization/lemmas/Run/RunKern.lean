import lemmas.Run.RunJoin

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

/-! ## 1. The ops of `+kern-need` -/

theorem Agree.le {N N' : Nat} {m m' : Regs} (h : Agree N m m') (hle : N' ≤ N) : Agree N' m m' :=
  fun x hx => h x (Nat.lt_of_lt_of_le hx hle)

theorem FRel.none_right {B : Nat} {x : Option Regs} (h : FRel B x none) : x = none := by
  cases x with
  | none => rfl
  | some _ => exact h.elim

theorem read_congr {m m' : Regs} {x : Nat} (h : HoonMap.get m' x = HoonMap.get m x) : read x m' = read x m := by
  unfold read; rw [h]

theorem get_of_read {m : Regs} {x : Nat} {v : Noun} (h : read x m = some v) : HoonMap.get m x = some (some v) := by
  unfold read at h
  split at h
  · cases h; assumption
  · cases h

theorem read_put (m : Regs) (x : Nat) (v : Noun) : read x (HoonMap.put m x (some v)) = some v := by
  simp [read, HoonMap.get_put]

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
    match fillNeed ned v m with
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
    match fillNeed n part m with
    | none => ∃ m3, runOps O scry st m tr (partOps op Kx ++ rest) = some (Tone.two tr, m3, tr, st)
    | some m2 => ∃ m3, Agree B m2 m3 ∧ read d m3 = some cellv ∧
        runOps O scry st m tr (partOps op Kx ++ rest) = runOps O scry st m3 tr rest := by
  have h1 := hK σ O scry st tr (HoonMap.put m rx (some part)) part (read_put m rx part)
  have hA1 : Agree B m (HoonMap.put m rx (some part)) := Agree.put_right (Agree.refl B m) rx _ hB
  have hF := FRel.fillNeed n part hA1
  unfold partOps
  by_cases hk : Kx = []
  · subst hk
    rw [if_pos rfl, List.nil_append]
    cases e1 : fillNeed n part (HoonMap.put m rx (some part)) with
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
      cases e0 : fillNeed n part m with
      | none => rw [e0] at hF; exact hF.elim
      | some m2 =>
        rw [e0] at hF
        exact ⟨m, Agree.trans (Agree.trans hF (hA3.le hBB)) hA1.symm, hd, rfl⟩
  · rw [if_neg hk, List.cons_append, hop m _ hd, runOps_append]
    cases e1 : fillNeed n part (HoonMap.put m rx (some part)) with
    | none =>
      rw [e1] at h1 hF
      obtain ⟨m3, h3⟩ := h1
      rw [FRel.none_right hF]
      exact ⟨m3, by rw [h3]; rfl⟩
    | some m2' =>
      rw [e1] at h1 hF
      obtain ⟨m3, h3, hA3⟩ := h1
      cases e0 : fillNeed n part m with
      | none => rw [e0] at hF; exact hF.elim
      | some m2 =>
        rw [e0] at hF
        refine ⟨m3, Agree.trans hF (hA3.le hBB), ?_, by rw [h3]; rfl⟩
        rw [read_congr ((hA3 d hdB).trans ((fillNeed_get n part _ m2' e1 d hdn).trans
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
            match (fillNeed h a (HoonMap.put m d (some (Noun.cell a b)))).bind (fillNeed t b) with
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
        show match (fillNeed h a (HoonMap.put m d (some (Noun.cell a b)))).bind (fillNeed t b) with
          | none => _
          | some m2 => _
        cases eh : fillNeed h a (HoonMap.put m d (some (Noun.cell a b))) with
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
          have hF := FRel.fillNeed t b hAc
          show match fillNeed t b mh with
            | none => _
            | some m2 => _
          cases et : fillNeed t b mh with
          | none =>
            rw [et] at hF
            rw [FRel.none_left hF] at pT
            exact pT
          | some m2 =>
            rw [et] at hF
            cases ec : fillNeed t b mc with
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
      have hF := FRel.bind q b (FRel.fillNeed p a hA)
      show match (fillNeed p a m).bind (fillNeed q b) with
        | none => _
        | some m2 => _
      cases e1 : (fillNeed p a m).bind (fillNeed q b) with
      | none =>
        rw [e1] at hF
        rw [FRel.none_left hF] at hs
        exact hs
      | some m2 =>
        rw [e1] at hF
        cases e2 : (fillNeed p a (HoonMap.put m g.re (some (Noun.cell a b)))).bind (fillNeed q b) with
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

/-! ## 2. The gate of `+kern` -/

/-- The gate that `+kern` walks the need with (Hoon lines 5113 to 5122), for the register `r` and the block
`o`. -/
def kernGate (r o : Nat) : Nat → Sure LS → CM TM Unit := fun oLaz sur => do
  let ned ← sureRequireLook sur
  if ned = Need.none then pure () else do
  let src ← (if oLaz = o then pure r else proxy r oLaz : CM TM Nat)
  if noSoft oLaz then fun _ => Option.none else do
  let ops ← kernNeed src ned
  addOps oLaz ops

/-- A request filled by no ops: a need that `+sure-require-look` leaves `%none`. -/
theorem opsSem_noop {N : Nat} {P : Regs → Prop} {q : Req}
    (hsem : ∀ m m', Agree N m m' → FRel N (fillReq m q) (fillNeed Need.none q.v m')) : OpsSem N P [] [q] := by
  intro σ O scry st tr m m' hA hp
  have hf := hsem m m' hA
  rw [fillNeed_none] at hf
  rw [fills_one]
  cases e : fillReq m q with
  | none => rw [e] at hf; exact hf.elim
  | some m2 => rw [e] at hf; exact ⟨m', rfl, hf, hp⟩

/-- Ops that fill a need from the noun in `r` as a request does (up to new registers) do what the request does,
on a store where `r` holds the noun of the request, and leave it there. -/
theorem opsSem_of_kdo {N B r : Nat} {K : List Pole} {ned' : Need} {q : Req} (hK : KDo B r K ned') (hNB : N ≤ B)
    (hrB : r < B) (hrn : r ∉ flattenNeed ned')
    (hsem : ∀ m m', Agree N m m' → FRel N (fillReq m q) (fillNeed ned' q.v m')) :
    OpsSem N (fun a => read r a = some q.v) K [q] := by
  intro σ O scry st tr m m' hA hp
  rw [fills_one]
  have hf := hsem m m' hA
  have hk := hK σ O scry st tr m' q.v hp
  cases e1 : fillReq m q with
  | none =>
    rw [e1] at hf
    rw [FRel.none_left hf] at hk
    exact hk
  | some m2 =>
    rw [e1] at hf
    cases e2 : fillNeed ned' q.v m' with
    | none => rw [e2] at hf; exact hf.elim
    | some m2' =>
      rw [e2] at hf hk
      obtain ⟨m3, h3, hA3⟩ := hk
      refine ⟨m3, h3, Agree.trans hf (hA3.le hNB), ?_⟩
      show read r m3 = some q.v
      rw [read_congr ((hA3 r hrB).trans (fillNeed_get ned' q.v m' m2' e2 r hrn))]
      exact hp

/-- **The gate of `+kern` at one entry**: ops in front of the block of the entry that, in the open code, do what
the request of the entry about `v` does, on a store where `r` holds `v`; and in a block other than `o` a proxy
of `r` with the tag of the block. -/
theorem kern_gate (r o : Nat) (v : Noun) :
    GateLaw r (fun a => read r a = some v) (fun x => x ≠ o)
      (fun g => r < g.re ∧ HoonMap.get g.cond r = none) v (kernGate r o) := by
  intro oL sur g g' h hJ hw
  obtain ⟨hrk, hcrk⟩ := hJ
  unfold kernGate at h
  obtain ⟨ned', g1, h1, h⟩ := bindC_some h
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨oL, sur, v⟩ : Req)] := fun x hx => by simp [regsOf, hx]
  obtain ⟨hg1, hre1, hnd', hreg', hsem⟩ := sureRequireLook_sem sur g g1 ned' h1 hnd
    (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re)
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have ht1 : g1.tags = g.tags := by rw [hg1]
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some e' => have := hw.ck x e' e; omega
  -- the registers of the need returned are not proxies, and `r` is not one of them
  have hned : ∀ x ∈ flattenNeed ned', x < g1.re ∧ HoonMap.get g.cond x = none ∧ x ≠ r := by
    intro x hx
    rcases hreg' x hx with h' | h'
    · have := hw.lt x (hin x h')
      exact ⟨by omega, hw.nc x (hin x h'), by omega⟩
    · exact ⟨h'.2, hnone x h'.1, by omega⟩
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    have hgg : g1 = g' := by
      have h' : some ((), g1) = some ((), g') := h
      cases h'; rfl
    subst hgg
    subst hne
    have hg' : ({ g1 with cond := g.cond } : Gen TM) = g1 := by rw [← hc1]
    refine ⟨⟨fun _ => [], by rw [hg', hg1]; exact Prep.re g _ hre1, fun _ _ => by rw [hc1],
      fun _ _ h => Or.inl (by rw [hc1] at h; exact h), fun _ p hp => (by cases hp), fun _ _ => rfl, ?_⟩,
      Nat.lt_of_lt_of_le hrk hre1, by rw [hc1]; exact hcrk⟩
    intro x
    by_cases hxo : x = oL
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, v⟩ : Req) []]
      exact opsSem_noop (q := ⟨x, sur, v⟩) (fun m m' hA => hsem r hw.re x v m m' hA)
    · exact opsSem_other (q := ⟨oL, sur, v⟩) hxo
  · rw [if_neg hne] at h
    obtain ⟨src, g2, h2, h⟩ := bindC_some h
    rw [if_neg (by simp [noSoft])] at h
    obtain ⟨ops, g3, h3, h4⟩ := bindC_some h
    -- the source: `r`, or a proxy of it
    have hsrc : g2 = { g1 with re := g2.re, cond := g2.cond } ∧ g1.re ≤ g2.re ∧ src < g2.re ∧
        (∀ k, k < g1.re → HoonMap.get g2.cond k = HoonMap.get g.cond k) ∧
        (∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
          (k = g1.re ∧ g2.re = g1.re + 1 ∧ oL ≠ o ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2)) ∧
        unproxy g2.cond src = r := by
      by_cases ho : oL = o
      · rw [if_pos ho] at h2
        have h2' : some (r, g1) = some (src, g2) := h2
        cases h2'
        refine ⟨rfl, Nat.le_refl _, Nat.lt_of_lt_of_le hrk hre1, fun k _ => by rw [hc1],
          fun k e hk => Or.inl (by rw [hc1] at hk; exact hk), ?_⟩
        unfold unproxy; rw [hc1, hcrk]
      · rw [if_neg ho] at h2
        have h2' : (if g1.drop = true then some (g1.re, ({ g1 with re := g1.re + 1 } : Gen TM)) else
            (HoonMap.get g1.tags oL).map fun tag =>
              (g1.re, ({ g1 with re := g1.re + 1, cond := HoonMap.put g1.cond g1.re (r, tag) } : Gen TM))) =
            some (src, g2) := h2
        rw [if_neg (by rw [hd1]; simp)] at h2'
        cases htag : HoonMap.get g1.tags oL with
        | none => rw [htag] at h2'; cases h2'
        | some tag =>
          rw [htag] at h2'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
          obtain ⟨rfl, rfl⟩ := h2'
          refine ⟨rfl, Nat.le_succ _, Nat.lt_succ_self _, fun k hk => ?_, fun k e hk => ?_, ?_⟩
          · show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = _
            rw [HoonMap.get_put, if_neg (by omega), hc1]
          · have hk' : HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = some e := hk
            rw [HoonMap.get_put] at hk'
            by_cases hkk : k = g1.re
            · rw [if_pos hkk] at hk'
              cases hk'
              exact Or.inr ⟨hkk, rfl, ho, rfl, by rw [← ht1]; exact htag⟩
            · rw [if_neg hkk, hc1] at hk'
              exact Or.inl hk'
          · show unproxy (HoonMap.put g1.cond g1.re (r, tag)) g1.re = r
            simp [unproxy, HoonMap.get_put]
    obtain ⟨hg2, hre2, hsl, hco, hcn, hur⟩ := hsrc
    have hd2 : g2.drop = false := by rw [hg2]; exact hd1
    -- `+kern-need`
    have hfix : ∀ x, x < g1.re → HoonMap.get g.cond x = none → unproxy g2.cond x = x := by
      intro x hx hn
      unfold unproxy; rw [hco x hx, hn]
    obtain ⟨K, hops, hg3, hre3, hregK, hsemK⟩ := kernLoop_sem (unproxy g2.cond) ned' hnd'
      (fun x hx => hfix x (hned x hx).1 (hned x hx).2.1) src [] g2 g3 ops h3 hsl
      (fun x hx => Nat.lt_of_lt_of_le (hned x hx).1 hre2)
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
    have heq3 : ({ g3 with cond := g.cond } : Gen TM) = { g with re := g3.re } := by
      rw [hg3]
      show ({ g2 with re := g3.re, cond := g.cond } : Gen TM) = _
      rw [hg2]
      show ({ g1 with re := g3.re, cond := g.cond } : Gen TM) = _
      rw [hg1]
    have hPre : Prep (fun _ => []) g { g3 with cond := g.cond } := by
      rw [heq3]; exact Prep.re g _ (by omega)
    refine ⟨⟨at1 oL ops, (hPre.trans (hP4.recond g.cond)).of_eq (fun x => by simp [at1]), ?_, ?_, ?_, ?_, ?_⟩,
      by omega, by rw [hc4, hco r (by omega)]; exact hcrk⟩
    · intro k hk
      rw [hc4, hco k (by omega)]
    · intro k e hk
      rw [hc4] at hk
      rcases hcn k e hk with h' | ⟨a, b, c, d, t⟩
      · exact Or.inl h'
      · exact Or.inr ⟨by omega, by omega, by rw [d]; omega, ⟨oL, sur, v⟩, by simp, c, t⟩
    · intro x p hp y hy
      have hp' : p ∈ ops := by
        unfold at1 at hp
        split at hp
        · exact hp
        · cases hp
      exact Nat.lt_of_lt_of_le (hregK p hp' y hy) hre4
    · intro x hx
      by_cases hxo : x = oL
      · subst hxo
        rw [filter_cons_eq (⟨x, sur, v⟩ : Req) []] at hx
        cases hx
      · simp [at1, hxo]
    · intro x
      by_cases hxo : x = oL
      · subst hxo
        rw [filter_cons_eq (⟨x, sur, v⟩ : Req) []]
        have e : at1 x ops x = ops := by simp [at1]
        rw [e, hc4]
        exact opsSem_of_kdo (q := ⟨x, sur, v⟩) hKDo (by omega) (by omega) (fun hx => (hned r hx).2.2 rfl)
          (fun m m' hA => hsem r hw.re x v m m' hA)
      · have e' : at1 oL ops x = [] := by simp [at1, hxo]
        rw [e']
        exact opsSem_other (q := ⟨oL, sur, v⟩) hxo

/-! ## 3. The law -/

/-- The request that the register `r` holds the noun. -/
theorem fillReq_this (m : Regs) (o r : Nat) (v : Noun) :
    fillReq m ⟨o, ⟨Need.this r, HoonSet.empty⟩, v⟩ = some (HoonMap.put m r (some v)) := by
  have h : (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a)
  show (if (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a v).isSome) then
    fillNeed (Need.this r) v m else none) = _
  rw [if_pos h]; exact fillNeed_this r v m

/-- A request of the riders at a block is a request of one rider. -/
theorem riders_regs {t : Nat} {rs : List (Lazy LS × Noun)} {e : Req} (he : e ∈ riders t rs) :
    ∃ r ∈ rs, ∀ x ∈ flattenNeed e.sur.ned, x ∈ lazyRegs r.1 := by
  simp only [riders, List.mem_flatMap] at he
  obtain ⟨r, hr, he⟩ := he
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [← regsOf_about r.2 t r.1]
  simp only [regsOf, List.mem_flatMap]
  exact ⟨e, he, hx⟩

/-- **What `+kern` at the block `o` leaves**, from the state `s` to `gb` with the register `r`. -/
structure KernPost (s : GenSf TM) (gb : Gen TM) (o : Nat) (laz : Lazy LS) (r : Nat) : Prop where
  ok : StOK ⟨gb, s.soft, s.sofp⟩
  r_eq : r = s.g.re
  re_lt : s.g.re < gb.re
  bo : gb.bo = s.g.bo
  tags : gb.tags = s.g.tags
  /-- a block other than `o` that holds no entry of the need has the same open code -/
  frame : ∀ x, x ≠ o → (∀ q ∈ entries (A 0) laz, q.o ≠ x) → HoonMap.get (unpM gb) x = HoonMap.get (unpM s.g) x
  /-- every block has ops in front, and nothing else is new -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
    ∃ K, HoonMap.get (unpM gb) x = some ⟨b.par, K ++ b.body, b.fin⟩
  absent : ∀ x, HoonMap.get (unpM s.g) x = none → HoonMap.get (unpM gb) x = none
  /-- `r` is no proxy; a new proxy has the tag of the block of an entry of the need, other than `o` -/
  ncond : HoonMap.get gb.cond r = none
  cond : ∀ k e, HoonMap.get gb.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re < k ∧ ∃ q ∈ entries (A 0) laz, q.o ≠ o ∧ HoonMap.get s.g.tags q.o = some e.2)

/-- **The law of `+kern`** (Hoon line 5109), in a state with no soft call open, at a block `o` without
parameters, for a need whose registers are in the state, none twice, none a proxy: the run of the new code from
`o` with the request that `r` holds `v` is the run of the old code from `o` with the requests of the need
about `v`. -/
theorem kern_law (s : GenSf TM) (o : Nat) (laz : Lazy LS) (r : Nat) (gb : Gen TM)
    (hk : kern o laz s.g = some (r, gb)) (hsf : softFree s = true) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) :
    KernPost s gb o laz r ∧
    ∀ {σ : Type} (w : World σ) (v : Noun) (rs : List (Lazy LS × Noun)), WOld w s (laz :: rs.map (·.1)) →
      NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0) :: rs) →
      Run w ⟨gb, s.soft, s.sofp⟩ (jmp0 o) (about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) ++ riders o rs) =
        Run w s (jmp0 o) (about v o laz ++ riders o rs) := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  obtain ⟨rank, hrank⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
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
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp)
  have hregs : ∀ v, regsOf (about v o laz) = lazyRegs laz := fun v => regsOf_about v _ laz
  have walk : ∀ v, (∃ K0, Wk s.g.re (fun a => read s.g.re a = some v) (fun x => x ≠ o)
      { s.g with re := s.g.re + 1 } gb (about v o laz) K0) ∧ HoonMap.get gb.cond s.g.re = none := by
    intro v
    obtain ⟨hK, _, hc⟩ := walk_wk (kern_gate s.g.re o v) o laz _ gb hw
      ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
      ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
    exact ⟨hK, hc⟩
  have aboutAt : ∀ (v : Noun) (x : Nat), x ≠ o →
      (about v o laz).filter (·.o == x) = (entries v laz).filter (·.o == x) := by
    intro v x hx
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
  -- the state
  have hpost : KernPost s gb o laz s.g.re := by
    obtain ⟨⟨K0, hwk⟩, hnc⟩ := walk (A 0)
    have hunp := Wk.unpM (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) hwk hok1
    have hre : s.g.re + 1 ≤ gb.re := hwk.re_le
    refine ⟨Wk.ok (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) hwk hok1, rfl, by omega, hwk.bo, hwk.tags,
      ?_, ?_, ?_, hnc, ?_⟩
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
  intro σ w v rs hW hN hRA
  obtain ⟨⟨K0, hwk⟩, _⟩ := walk v
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy gb.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef]; exact hwk.unpM hok1 x
  have hsemK : ∀ x, OpsSem s.g.re (fun a => read s.g.re a = some v) (K x)
      ((about v o laz).filter (·.o == x)) := by
    intro x; rw [hKdef]; exact hwk.sem x
  have hsfb : softFree (⟨gb, s.soft, s.sofp⟩ : GenSf TM) = true := hsf
  rw [Run_softFree _ _ _ _ hsfb, Run_softFree _ _ _ _ hsf]
  congr 1
  symm
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
  -- the registers of the need, and those of the riders and the other frames
  have inLaz : ∀ q ∈ about v o laz, ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs laz := by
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
  have habout : about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) =
      [⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v⟩] := rfl
  have fqx : ∀ x, ((about v o laz ++ riders o rs) ++ w.frames).filter (·.o == x) =
      (about v o laz).filter (·.o == x) ++ ((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x
    rw [List.filter_append, List.filter_append, List.append_assoc]
  have fq'x : ∀ x, x ≠ o →
      ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) ++ riders o rs) ++ w.frames).filter (·.o == x) =
        (riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
    intro x hx
    rw [habout, List.cons_append, List.nil_append, List.cons_append, filter_cons_ne (Ne.symm hx),
      List.filter_append]
  have fq'o : ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) ++ riders o rs) ++ w.frames).filter
      (·.o == o) = ⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v⟩ ::
        ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) := by
    rw [habout, List.cons_append, List.nil_append, List.cons_append,
      filter_cons_eq (⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v⟩ : Req), List.filter_append]
  have hswap : ∀ (x : Nat) (a : Regs), fills a (((about v o laz ++ riders o rs) ++ w.frames).filter (·.o == x)) =
      fills a (((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) ++
        (about v o laz).filter (·.o == x)) := by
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
  have hsucc : ∀ j ∈ Opt.getJmps bt.fin, j.there < s.g.bo ∧ rank j.there < rank o := by
    intro j hj
    exact htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
  have hreg : ∀ x b, (x < s.g.bo ∧ rank x < rank o) → HoonMap.get (unpM s.g) x = some b →
      RegsBelow s.g.re b ∧ ∀ j ∈ Opt.getJmps b.fin, j.there < s.g.bo ∧ rank j.there < rank o := by
    intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  refine runFrom_tail_prep hStable (fun x => x < s.g.bo ∧ rank x < rank o) K o bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt) hsucc (fun x _ => hunp x) hreg ?_ w.st w.store w.store w.trace ?_
  · intro x hx st tr a a' hA hp
    have hxo : x ≠ o := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
    rw [fq'x x hxo]
    refine entryRel_of_sem (hsemK x) w.O (A 0) st tr _ _ _ a a' (FRel.fills _ hA) ?_ (hswap x a)
    intro y hy
    show read s.g.re y = some v
    rw [read_congr (hkeepP x a' y hy)]; exact hp
  · rw [fq'o]
    refine entryRel_of_sem (hsemK o) w.O (A 0) w.st w.trace _
      ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) _ w.store w.store ?_ ?_ (hswap o w.store)
    · rw [fills_cons, fillReq_this]
      exact FRel.fills _ (Agree.put_right (Agree.refl _ _) _ _ (Nat.le_refl _))
    · intro y hy
      rw [fills_cons, fillReq_this] at hy
      show read s.g.re y = some v
      rw [read_congr (hkeepP o _ y hy)]
      exact read_put _ _ _

/-! ## 4. `+kern` reading `soft.gen` -/

/-- **`+kern` reading `soft.gen` is `+kern`** when no soft call is open after it. -/
theorem twin_kern (o : Nat) (laz : Lazy LS) : Twin (kernS o laz) (kern o laz) := by
  unfold kernS kern
  refine Twin.bind (Twin.lift _) (fun r => Twin.get (fun s => ?_))
  by_cases hd : s.g.drop = true
  · simp only [hd, ↓reduceIte]; exact Twin.pure r
  · simp only [hd]
    refine Twin.bind (twin_walkLazy (fun oLaz sur => Twin.bind (Twin.lift _) (fun ned => ?_)) o laz)
      (fun _ => Twin.pure r)
    by_cases hn : ned = Need.none
    · rw [if_pos hn, if_pos hn]; exact Twin.pure ()
    · rw [if_neg hn, if_neg hn]
      refine Twin.bind (f0 := (if oLaz = o then pure r else proxy r oLaz : CM TM Nat)) ?_ (fun src => ?_)
      · by_cases ho : oLaz = o
        · rw [if_pos ho, if_pos ho]; exact Twin.pure r
        · rw [if_neg ho, if_neg ho]; exact Twin.lift _
      · rw [if_neg (by simp [noSoft])]
        have e : (do let ops ← liftS (kernNeed src ned); liftS (addOps oLaz ops) : CMS TM Unit) =
            liftS (kernNeed src ned >>= fun ops => addOps oLaz ops) := (liftS_bind _ _).symm
        rw [e]
        exact Twin.withSoft oLaz (fun s a s' h hi => softAsk_notFree h hi)

/-! ## 5. `+kerf`: a hop block and `+kern` at it -/

/-- **`+kerf` reading `soft.gen` is `+kerf`** when no soft call is open after it. -/
theorem twin_kerf (nex : NextL LS) : Twin (kerfS nex) (kerf nex) :=
  Twin.bind (Twin.lift _) fun o => Twin.bind (twin_kern o nex.laz) fun r => Twin.pure (o, r)

/-- **What `+kerf` leaves** (Hoon line 5078), from the state `s` to `s'` with the block `o` and the register `r`,
for the `next` of the need `laz` and the target `th`. -/
structure KerfPost (s s' : GenSf TM) (laz : Lazy LS) (th : Jmp) (o r : Nat) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  o_eq : o = s.g.bo
  r_eq : r = s.g.re
  bo : s'.g.bo = s.g.bo + 1
  re_lt : s.g.re < s'.g.re
  tags : s'.g.tags = s.g.tags
  /-- an old block that holds no entry of the need has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block has ops in front, and nothing else is new -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
    ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩
  /-- `o` is a block without parameters -/
  blk : ∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = []
  /-- `r` is no proxy; a new proxy has the tag of the block of an entry of the need -/
  ncond : HoonMap.get s'.g.cond r = none
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re < k ∧ ∃ q ∈ entries (A 0) laz, HoonMap.get s.g.tags q.o = some e.2)
  /-- the run from `o` with the request that `r` holds `v` is the run of the old code from `th` with the requests
  of the need about `v` -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (rs : List (Lazy LS × Noun)), WOld w s (laz :: rs.map (·.1)) →
    NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0) :: rs) →
    Run w s' (jmp0 o) (riders o ((ofSure ⟨Need.this r, HoonSet.empty⟩, v) :: rs)) =
      Run w s th (riders th.there ((laz, v) :: rs))

/-- The law of `+kerf` from its two steps: the hop block is `hopS s th`, and `+kern` runs at it. -/
theorem kerf_steps {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {r : Nat} {gb : Gen TM}
    (hk : kern s.g.bo laz (hopS s th).g = some (r, gb)) (hsf : softFree s = true) (hok : StOK s)
    (hG : GoalN s laz th) : KerfPost s ⟨gb, s.soft, s.sofp⟩ laz th s.g.bo r := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args])
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      fun q hq => by rw [old1 _ (hG.ent q hq)]; exact hG.ent q hq, hG.regs, hG.nodup, hG.ncond⟩
  obtain ⟨KP, KR⟩ := kern_law (hopS s th) s.g.bo laz r gb hk hsf hok1 hG1
  refine ⟨KP.ok, rfl, rfl, KP.r_eq, KP.bo, KP.re_lt, KP.tags, ?_, ?_, ?_, KP.ncond, ?_, ?_⟩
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
  · intro σ w v rs hW hN hRA
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    have hRA' : RidersApart ((laz, v) :: rs) :=
      (ridersApart_iff ((laz, v) :: rs)).2 ((ridersApart_iff ((laz, A 0) :: rs)).1 hRA)
    have hE : ∀ q ∈ ridersE ((laz, v) :: rs), q.o < s.g.bo := by
      intro q hq
      rw [ridersE_cons] at hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨q', hq', ho, _⟩ := entries_o h
        rw [← ho]; exact unpM_lt hok (hG.ent q' hq')
      · exact hN.ridersE_lt hok q h
    have hW1 : WOld w (hopS s th) (laz :: rs.map (·.1)) :=
      ⟨hW.store, fun q hq => ⟨by have := (hW.frames q hq).1; show q.o < s.g.bo + 1; omega, (hW.frames q hq).2⟩⟩
    have hN1 : NeedsOK (hopS s th) (rs.map (·.1)) := fun l hl =>
      ⟨(hN l hl).1, fun q hq => by rw [old1 _ ((hN l hl).2 q hq)]; exact (hN l hl).2 q hq⟩
    rw [← hop_law hsf hok th hG.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF, riders_cons, riders_cons]
    exact KR w v rs hW1 hN1 hRA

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

/-- **The law of `+kerf`** (Hoon line 5078), in a state with no soft call open, for a `next` that is a goal of
the state. -/
theorem kerf_law {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : liftS (kerf ⟨laz, th⟩) s = some ((o, r), s')) (hsf : softFree s = true) (hok : StOK s)
    (hG : GoalN s laz th) : KerfPost s s' laz th o r := by
  obtain ⟨gb, hk0, rfl, rfl⟩ := kerf_open h hok
  exact kerf_steps hk0 hsf hok hG

end Formalization.SkaModel.RunSpec
