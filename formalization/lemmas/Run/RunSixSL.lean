import lemmas.Run.RunSixS
import lemmas.Run.RunSixLazy

/-! # The static law of `[%6 p q r]` toward a goal with lazy needs (track RN1, 2026-12-11)

The produce side of the shape of the code (`Struct`, `RunStruct.lean`) for the paths of the case `[%6 *]` of `$`
under `[%next laz then]` where `laz` has forks or bonds (Hoon lines 4186 to 4240; the model `sixNextLCS`).

1. `StatLawN`: the static law of a compiling step toward goals with a need (`StatLaw` of a run gives it).
2. `six_next_kerf`: **`+kerf`, then the step toward the one register** (Hoon lines 4211 to 4213).  For any step
   that has (RUN) and the static law: the composition has the static law.  The hop block of `+kerf` is a segment
   of one block with the requests of the goal's need at it (`StructP.block`); `+kern` turns them into the one
   request for its register (`StructP.kern`); the step is a later step toward the block (`StructP.seq0`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The static law of a step toward goals with a need -/

/-- The static law of the step `X` toward `[%next laz th]`: with no soft call open in the final state, from a
well formed state and goal, it leaves `Struct` and `StatOK`. -/
def StatLawN (X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    X laz th region sa = some (nex, sb) → softFree sb = true → StOK sa → GoalN sa laz th →
    StatPre sa (CGoalL.next laz th) region →
    Struct sa.g sb.g [laz] (· = th.there) region nex ∧ StatOK sb.g

theorem StatLaw.lawN {run : CGoalL LS → List Nat → CMS TM (NextL LS)} (h : StatLaw run) :
    StatLawN (fun laz th region => run (CGoalL.next laz th) region) :=
  fun laz th region sa sb nex hx hsf hok hG hpre => h (CGoalL.next laz th) region sa sb nex hx hsf hok hG hpre

/-- A register of the sure part of a need is in no request of an entry of the need. -/
theorem sure_not_entry {l : Lazy LS} (h : (lazyRegs l).Nodup) {d : Nat} (hd : d ∈ flattenNeed l.sure.ned)
    {q : Req} (hq : q ∈ entries (A 0) l) : d ∉ flattenNeed q.sur.ned := by
  intro hdq
  have h1 : (regsOf (about (A 0) 0 l)).Nodup := by rw [regsOf_about]; exact h
  rw [about_eq] at h1
  have h3 := (List.nodup_append.1 (h1 : (flattenNeed l.sure.ned ++ regsOf (entries (A 0) l)).Nodup)).2.2
  exact h3 d hd d (List.mem_flatMap.2 ⟨q, hq, hdq⟩) rfl

/-- **What `+kern` does not define**: a register up to `re-gen` (the register of `+kern` is `re-gen`) that no
block defined and that is no register of the need. -/
theorem kern_undef {sb : GenSf TM} {gc : Gen TM} {o r : Nat} {lz : Lazy LS} (hokb : StOK sb)
    (hk : kern o lz sb.g = some (r, gc)) {d : Nat} (hd : d ≤ sb.g.re) (hu : d < sb.g.re → Undef sb.g d)
    (hn : d ∉ lazyRegs lz) : Undef gc d := by
  obtain ⟨rfl, K, w⟩ := kern_stat hk hokb.nodrop (fun k e h => (hokb.cond k e h).1)
  intro x b' hb hdb
  rw [w.blocks] at hb
  cases e : HoonMap.get sb.g.blocks x with
  | none => rw [e] at hb; cases hb
  | some b =>
    rw [e] at hb
    obtain rfl := Option.some.inj hb
    rcases (blockDefs_prep b (K x) _).1 hdb with h | h
    · have := hokb.defs x b e _ (List.mem_append_right _ h)
      exact hu this x b e h
    · rcases w.dst x _ h with ⟨h1, _, _⟩ | ⟨q, hq, _, hdq⟩
      · have h1' : sb.g.re + 1 ≤ d := h1
        omega
      · exact hn (about_regs hq _ hdq)

/-! ## 2. `+kerf`, then the step toward the one register -/

set_option maxHeartbeats 1600000 in
/-- **(RUN) and the static law of `+kerf` of the goal, then the step toward `[%next [%this pro] out]`** (Hoon
lines 4211 to 4213), for any step that has (RUN) and the static law, with no soft call open at the end.  That
the two close no soft call is the first part of `kerf_then`.  `KS` is `+kerf` as the model has it (`kerfS` or
the lifted `kerf`). -/
theorem six_next_kerf {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    {X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)} (hX : LawN X env code nm) (SX : StatLawN X)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) {KS : CMS TM (Nat × Nat)} (tK : Twin KS (kerf ⟨laz, th⟩))
    (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : (do let (out, pro) ← KS
             X (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region : CMS TM (NextL LS)) s0 =
        some (nex, s7))
    (hsf7 : softFree s7 = true) (hok0 : StOK s0) (hG : GoalN s0 laz th)
    (hpre : StatPre s0 (CGoalL.next laz th) region) :
    (PostN s0 s7 laz th region nex ∧ RunEqN env code nm laz th s0 s7 nex) ∧
      Struct s0.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s0.g.bo ≤ nex.th.there := by
  have hwhole := h
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := bind_some h
  have hX1 := hX _ _ _ _ _ _ h
  obtain ⟨hsf0, hk'⟩ := tK.toLift hk (hX1.1 hsf7)
  have KF := kerf_law hk' hsf0 hok0 hG
  obtain ⟨gb, hk0, rfl, rfl⟩ := kerf_open hk' hok0
  obtain rfl := KF.r_eq
  have hre1 := KF.re_lt
  have hre1' : s0.g.re < gb.re := hre1
  have noent : ∀ q, q ∈ entries (A 0) (ofSure (⟨Need.this s0.g.re, HoonSet.empty⟩ : Sure LS)) → False :=
    fun q hq => by cases hq
  have G1 : GoalN ⟨gb, s0.soft, s0.sofp⟩ (ofSure ⟨Need.this s0.g.re, HoonSet.empty⟩) (jmp0 s0.g.bo) :=
    ⟨rfl, KF.blk, fun q hq => (noent q hq).elim, fun x hx => by rw [mem_regs_this hx]; exact hre1,
      by rw [lazyRegs_ofSure]; simp [flattenNeed], fun x hx => by rw [mem_regs_this hx]; exact KF.ncond⟩
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s0.g.bo := unpM_lt hok0 (by rw [hbt]; rfl)
  have htgt : ∀ t, t = th.there → t < s0.g.bo := fun t ht => by rw [ht]; exact htt
  have hok1 : StOK (hopS s0 th) := StOK_hop hok0 hG.th_args htt
  have hst1 : StatOK (hopS s0 th).g :=
    hpre.st.emit _ (fun r hr => by rw [defs_hop hG.th_args] at hr; cases hr)
  have hbR : ∀ r, r ∉ blobRegs (⟨[], [], Termin.hop th⟩ : Blob) := fun r hr => by
    rw [blobRegs_hop hG.th_args] at hr; cases hr
  have hone : ∀ {P : Lazy LS → Prop}, P laz → ∃ l ∈ [laz], P l := fun h => ⟨laz, List.mem_singleton.2 rfl, h⟩
  have hsur : ∀ d, SurOf [laz] d → d ∈ lazyRegs laz := fun d hd => mem_lazyRegs.2 (Or.inl (surOf_one.1 hd))
  have hthis : ∀ d, d ∈ flattenNeed (Need.this s0.g.re) → d = s0.g.re := fun d hd => by
    simpa [flattenNeed] using hd
  -- the hop block alone: the requests of the need are at it
  have B0 := StructP.block (s := s0) hok0 hpre.st ⟨[], [], Termin.hop th⟩ (RegOf [laz]) (SurOf [laz]) region
    (fun x d => ∃ q ∈ about (A 0) s0.g.bo laz, q.o = x ∧ d ∈ flattenNeed q.sur.ned) (SurOf [laz])
    (fun r hr => (hbR r hr).elim) (fun r hr => (hbR r hr).elim)
    (fun d hd => Or.inr ⟨_, about_o, rfl, surOf_one.1 hd⟩)
    (fun d hd => hpre.undef d (hone (hsur d hd)))
    (fun d hd x ⟨q, hq, hqo, hdq⟩ => by
      rw [about_eq] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hqo.symm
      · exact (sure_not_entry hG.nodup (surOf_one.1 hd) hq hdq).elim)
  have B1 : StructP s0.g (hopS s0 th).g (EntOf [laz]) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
      (· = s0.g.bo) (fun x d => (∃ q ∈ about (A 0) s0.g.bo laz, q.o = x ∧ d ∈ flattenNeed q.sur.ned) ∨ False)
      (SurOf [laz]) :=
    ((B0.congr (fun _ => Iff.rfl) (fun t => by simp [finTargets]) (fun _ => Iff.rfl) (fun _ h => h)
      (fun _ h => h)).ent_mono (fun _ h => h.elim)).congrR (fun _ h => h)
      (fun _ _ _ => ⟨Or.inl, fun h => h.elim id False.elim⟩)
  -- `+kern` at the hop block
  obtain ⟨-, K1⟩ := StructP.kern (Rr := fun _ _ => False) hok0 hok1 B1 hk0 (Nat.le_refl _) htgt
    (fun q hq => Or.inr (hone ⟨q, hq, rfl⟩))
    (fun x hx => ⟨hG.regs x hx, Or.inr (hone hx)⟩) hG.ncond
    (fun q hq t ht => Or.inr ⟨q.o, hone ⟨q, hq, rfl⟩, ht⟩)
    (fun d hd => hG.regs d (hsur d hd)) (fun _ _ h => h.elim)
  have hstk : StatOK gb := StatOK.kern hok1 hst1 hk0 hG.ncond hG.regs
  obtain ⟨-, Kk, w⟩ := kern_stat hk0 hok1.nodrop (fun k e h => (hok1.cond k e h).1)
  -- the step toward the register
  have hpre1 : StatPre ⟨gb, s0.soft, s0.sofp⟩
      (CGoalL.next (ofSure ⟨Need.this s0.g.re, HoonSet.empty⟩) (jmp0 s0.g.bo)) region :=
    StatPre.of_sure hstk (fun i hi => Nat.lt_of_lt_of_le (hpre.rid i hi) K1.loc.id_le) (fun d ⟨l, hl, hd⟩ => by
      rw [List.mem_singleton.1 hl] at hd
      rw [mem_regs_this hd]
      exact kern_undef hok1 hk0 (Nat.le_refl _) (fun h => absurd h (Nat.lt_irrefl _))
        (fun h => absurd (hG.regs _ h) (Nat.lt_irrefl _))) (by simp [NoPNN])
  obtain ⟨P, -⟩ := hX1.2 hsf7 KF.ok G1 hpre1
  obtain ⟨S2, hst7⟩ := SX _ _ region _ s7 nex h hsf7 KF.ok G1 hpre1
  have S2' := Struct.sure S2
  refine ⟨?run, StructP.seq0 (sb := ⟨gb, s0.soft, s0.sofp⟩) hok0 KF.ok P.ok K1 S2' htgt (fun t ht => ht) (fun h hh => hh)
    (fun h hh => Or.inl hh) (fun r hr => Or.inl (by rw [hthis r hr]; exact Nat.le_refl _))
    (fun d _ hr => Or.inr hr) (fun d hd => Or.inl (by rw [hthis d hd]; exact Nat.le_refl _))
    ?hO ?hR (fun x d _ _ h => h) ?hR1 (fun h hh hn => (hn hh).elim) ?hdrop, hst7, ?new⟩
  case new =>
    rcases P.th_new with h | h
    · have h1 := K1.loc.bo_le
      exact Nat.le_trans h1 h
    · have h' : nex.th.there = s0.g.bo := h
      omega
  case run =>
    exact (kerf_then hX laz th region tK s0 s7 nex hwhole (fun out' pro' s1' hk2 => by
      rw [hk] at hk2; cases hk2; exact hpre1)).2 hsf7 hok0 hG
  case hO =>
    rintro d (⟨k, tag, hk7, hn, hnr⟩ | hd)
    · cases e : HoonMap.get gb.cond k with
      | none => exact Or.inl (Or.inl ⟨k, tag, hk7, e, hnr⟩)
      | some e1 =>
        -- the proxy was made by `+kern`: its `def` is the register of `+kern`
        have h7 : HoonMap.get s7.g.cond k = HoonMap.get gb.cond k :=
          S2.loc.cond k (KF.ok.cond k e1 e).1 (fun h => h)
        rw [h7, e] at hk7
        obtain rfl := Option.some.inj hk7
        rcases w.pnew k _ e with h3 | ⟨_, _, h3, _⟩
        · have h3' : HoonMap.get s0.g.cond k = some (d, tag) := h3
          rw [hn] at h3'; cases h3'
        · exact Or.inr ⟨Or.inr h3, by have : d = s0.g.re := h3; omega⟩
    · exact Or.inr ⟨Or.inl hd, by have := hG.regs d (hsur d hd); omega⟩
  case hR =>
    rintro x d _ ⟨q, hq, hqo, hdq⟩
    refine Or.inl ⟨⟨q, hq, hqo, hdq⟩, ?_⟩
    rcases (P.regs d (about_regs hq d hdq)).1 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [mem_regs_this h]; simp [flattenNeed])
  case hR1 =>
    rintro x d _ (⟨_, rfl⟩ | hr)
    · exact Or.inr (Or.inr (by simp [flattenNeed]))
    · exact hr.elim
  case hdrop =>
    intro d _ h _ hh ht
    have := htgt h ht
    have : h = s0.g.bo := hh
    omega

end Formalization.SkaModel.RunSpec
