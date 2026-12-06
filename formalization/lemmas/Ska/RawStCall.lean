import lemmas.Ska.RawStSixNext
import lemmas.Ska.RawInvCLRunLD

/-!
# The two-run tail and the case `%2` with soft calls (track O11)

In the outer frame of `RawStSix.lean`:

* `pastL_th` (`+past` hands on its input's jump or a new hop), `o_simpleNextL` (`+simple-next`),
  `o_kerfHead` (`+simple-next`, then `+kerf` reading `soft.gen`: a new hop).
* **`o_twoRunCopy`**: the formula's run (or `pure`), `+past`, the subject's run, `+copy` (the
  tail of `%2`, and the shape of `%cons`, `%5`, `%10`, `%12`).
* `o_callTail`: the argument of a call (`+soft-bond` at a soft call block, or not) and the tail.
* **`post_callLS`**: `callLS` (the case `%2` of `runLCS2`) meets `OPost` from the run hypotheses of
  its two runs, on all four paths (no bell; a dropped pure call; a direct call, `%done` or not,
  with `+soft-new`; a memo-keyed call, `keyBlockS`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`+past`** hands on its input's jump or a new hop (the start's `bo`). -/
theorem pastL_th {cod : Bell → Option Bool} {nex nex' : NextL S} {nom : Nomm} {region : List Nat} {g g' : Comp.Gen Map}
    (e : (pastL cod nex nom region : CM Map (NextL S)) g = some (nex', g')) : nex'.th = nex.th ∨ nex'.th = jmp0 g.bo := by
  unfold pastL at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact Or.inl rfl
  · rcases hh : hinted cod nom with _ | _ | _
    · rw [hh] at e; cases e
    · rw [hh] at e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact Or.inl rfl
    · rw [hh] at e
      obtain ⟨o, g1, e1, e⟩ := bind_some e
      have ho := (emit_lab e1).1
      obtain ⟨_, g2, e2, e⟩ := bind_some e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact Or.inr (by rw [ho])

/-- **`+simple-next`** in the outer frame: the goal's own jump and lazy, or a new block. -/
theorem o_simpleNextL {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {nx : NextL S} {sm0 sm : Map SoftCall} (h0 : RG g0)
    (pre : RunPre goal g0 sm0) (O : OSt goal g0 g sm0 sm) (e : (simpleNextL goal : CM Map (NextL S)) g = some (nx, g')) :
    OSt goal g0 g' sm0 sm ∧ Fr (OT g0 goal) g g' ∧ OJ goal g0 g' nx.th ∧ OLz goal g0 g' nx.laz sm := by
  have G := oGoal_self h0 pre O
  have GF : GoalFit (OT g0 goal) goal g := by
    cases goal with
    | next laz th => exact ⟨G.1.1, G.1.2.2⟩
    | pick z o => exact ⟨⟨G.1.1, G.1.2.2⟩, ⟨G.2.1, G.2.2.2⟩, G.1.2.1, G.2.2.1⟩
    | done => trivial
  obtain ⟨O', F, J⟩ := O.trip (π := id) (hr_simpleNextL (T := OT g0 goal) (A := GEnt goal) goal) GF e
  have hb := O.fr.bo
  cases goal with
  | next laz th =>
    simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨O', F, G.1.fr F, G.2.le F.bo⟩
  | done =>
    unfold simpleNextL at e
    obtain ⟨r, g1, e1, e⟩ := bind_some e
    obtain ⟨o, g2, e2, e⟩ := bind_some e
    have ho := (emit_lab e2).1
    rw [re_apply] at e1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨O', F, ⟨J, rfl, Or.inr hb⟩, oLz_ofSure _⟩
  | pick z o' =>
    unfold simpleNextL at e
    obtain ⟨r, g1, e1, e⟩ := bind_some e
    obtain ⟨o, g2, e2, e⟩ := bind_some e
    have ho := (emit_lab e2).1
    rw [re_apply] at e1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨O', F, ⟨J, rfl, Or.inr hb⟩, oLz_ofSure _⟩

/-- **`+simple-next`, then `+kerf` reading `soft.gen`**: the hop out is new. -/
theorem o_kerfHead {goal : CGoalL S} {g : Comp.Gen Map} {s s1 s2 : GenSf Map} {nx : NextL S} {x : Nat × Nat}
    {sm0 sm : Map SoftCall} (h : RG g) (pre : RunPre goal g sm0) (O : OSt goal g s.g sm0 sm)
    (e1 : (simpleNextL goal : CM Map (NextL S)) s.g = some (nx, s1.g)) (e2 : (kerfS nx : CMS Map (Nat × Nat)) s1 = some (x, s2)) :
    OSt goal g s2.g sm0 sm ∧ OJ goal g s2.g (jmp0 x.1) := by
  obtain ⟨O1, F1, J1, -⟩ := o_simpleNextL h pre O e1
  obtain ⟨O2, -, JK⟩ := O1.trip (π := fun s : GenSf Map => s.g)
    (hr_kerfS (T := OT g goal) (A := GEnt goal) nx) ⟨J1.1, J1.2.2⟩ e2
  exact ⟨O2, oJ_new JK (by rw [kerfS_out e2]; exact O1.fr.bo)⟩

/-- **The tail of two runs and a `+copy`**: the formula's run (or its goal handed on unchanged),
`+past`, the subject's run, `+copy`. -/
theorem o_twoRunCopy {goal : CGoalL S} {cod : Bell → Option Bool} {p : Nomm} {region : List Nat}
    {g g1 g2 g3 g4 g' : Comp.Gen Map} {L1 L2 : Lazy S} {th1 : Jmp} {nexF nexF' nexS nex : NextL S}
    {sm0 sm1 sm2 sm3 : Map SoftCall}
    (h : RG g) (O : OSt goal g g1 sm0 sm1) (J1 : OJ goal g g1 th1) (Lz1 : OLz goal g g1 L1 sm1)
    (Lz2 : OLz goal g g1 L2 sm1)
    (HF : (nexF = ⟨L1, th1⟩ ∧ g2 = g1 ∧ sm2 = sm1) ∨
      (RG g1 → RunPre (CGoalL.next L1 th1) g1 sm1 → RunPost (CGoalL.next L1 th1) g1 g2 nexF sm1 sm2))
    (e3 : (pastL cod nexF p region : CM Map (NextL S)) g2 = some (nexF', g3))
    (HS : RG g3 → RunPre (CGoalL.next L2 nexF'.th) g3 sm2 → RunPost (CGoalL.next L2 nexF'.th) g3 g4 nexS sm2 sm3)
    (e : (copyL nexS nexF'.laz : CM Map (NextL S)) g4 = some (nex, g')) : OPost goal g g' nex sm0 sm3 := by
  have PF : OPost goal g g2 nexF sm0 sm2 ∧ g1.bo ≤ g2.bo ∧ ∀ x, PL sm2 x → PL sm1 x ∨ g1.bo ≤ x := by
    rcases HF with ⟨rfl, rfl, rfl⟩ | HF
    · exact ⟨⟨O, J1, Lz1⟩, Nat.le_refl _, fun _ hx => Or.inl hx⟩
    · obtain ⟨P, F, G⟩ := O.sub h HF ⟨J1, Lz1⟩
      exact ⟨P, F.bo, G⟩
  obtain ⟨⟨O2, J2, L2'⟩, b2, G2⟩ := PF
  obtain ⟨O3, F3, J3⟩ := O2.trip (π := id) (hr_pastL (T := OT g goal) (A := GEnt goal) cod nexF p region)
    ⟨J2.1, J2.2.2⟩ e3
  have OJ3 : OJ goal g g3 nexF'.th := by
    rcases pastL_th e3 with e' | e'
    · rw [e']; exact J2.fr F3
    · rw [e'] at J3 ⊢; exact oJ_new J3 O2.fr.bo
  have OL3 : OLz goal g g3 nexF'.laz sm2 :=
    OLz.hop L2' O2.rg.rk.1 O2.fr.bo F3.bo (fun _ hx => O2.plb hx) (fun hq ho => pastL_lab e3 hq ho)
  obtain ⟨P4, F4, G4⟩ := O3.sub h HS ⟨OJ3, (Lz2.grow G2 b2).le F3.bo⟩
  exact post_copyL P4.st P4.j P4.lz (OL3.grow G4 F4.bo) e

/-- **The argument of a call and the tail**: from a new call block `cb`, `+soft-bond` when it is
soft (`withSoft`), the formula's run (or `pure` when `+safe-fol-fol`), `+past`, the subject's run,
`+copy`. -/
theorem o_callTail {goal : CGoalL S} {cod : Bell → Option Bool} {p q : Nomm} {region : List Nat}
    {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} (hp : RunOK (fun s : GenSf Map => s.g) (fun _ => softNil) rp)
    (hq : RunOK (fun s : GenSf Map => s.g) (fun _ => softNil) rq) {g : Comp.Gen Map} {sB s1 s2 s3 s4 s' : GenSf Map} {cb : Nat}
    {subNed : Need} {nA nF nF' nS nex : NextL S}
    (h : RG g) (O : OSt goal g sB.g softNil softNil) (J : JFit sB.g (jmp0 cb)) (hcb : g.bo ≤ cb)
    (eA : (withSoft fun sf => if sf cb = true then softBond ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region
      else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : CMS Map (NextL S)) sB = some (nA, s1))
    (eF : (if safeFolFol q = true then pure ⟨ofSure Sure.bunt, nA.th⟩
      else rq (CGoalL.next (ofSure Sure.bunt) nA.th) region : CMS Map (NextL S)) s1 = some (nF, s2))
    (e3 : (pastL cod nF p region : CM Map (NextL S)) s2.g = some (nF', s3.g))
    (e4 : rp (CGoalL.next nA.laz nF'.th) region s3 = some (nS, s4))
    (e : (copyL nS nF'.laz : CM Map (NextL S)) s4.g = some (nex, s'.g)) : OPost goal g s'.g nex softNil softNil := by
  have A : OSt goal g s1.g softNil softNil ∧ OJ goal g s1.g nA.th ∧ OLz goal g s1.g nA.laz softNil := by
    unfold withSoft at eA
    dsimp only at eA
    split at eA
    · obtain ⟨O1, -, J1, a1, b1, L1⟩ := O.trip (π := fun s : GenSf Map => s.g)
        (hr_softBond (T := OT g goal) (A := GEnt goal) g.bo ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region)
        ⟨⟨J, Or.inr hcb⟩, O.fr.bo⟩ eA
      exact ⟨O1, ⟨J1, a1, Or.inr b1⟩, fun y hy => ⟨(L1 y hy).1, (L1 y hy).2.1, Or.inl (L1 y hy).2.2, pl_empty y⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eA)
      exact ⟨O, oJ_new J hcb, oLz_ofSure _⟩
  obtain ⟨O1, J1, L1⟩ := A
  refine o_twoRunCopy (g1 := s1.g) (g2 := s2.g) h O1 J1 (oLz_ofSure Sure.bunt) L1 ?_ e3
    (fun R P => hp _ _ _ _ _ e4 R P) e
  split at eF
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eF)
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr fun R P => hq _ _ _ _ _ eF R P

theorem finJumps_jumpOpR (b : Bell) (rin : Option Noun) (pes : Option Nat) (subV : List Nat) :
    finJumps (jumpOpR b rin pes subV) = [] := by
  unfold jumpOpR; split <;> rfl

/-- A quiet `CM` step lifted keeps `OSt`. -/
theorem OSt.liftQ {α : Type} {goal : CGoalL S} {g0 : Comp.Gen Map} {m : CM Map α} {s s' : GenSf Map} {x : α}
    {sm0 sm : Map SoftCall} (hm : QM m) (O : OSt goal g0 s.g sm0 sm) (e : liftS m s = some (x, s')) :
    OSt goal g0 s'.g sm0 sm ∧ Fr (OT g0 goal) s.g s'.g :=
  O.quiet (hm.q _ _ _ (liftS_run e).1)

-- The direct call of `post_callLS` (the drop is `none`), the same text under every goal.
set_option hygiene false in
macro "call_direct" : tactic => `(tactic| (
  rcases key with _ | k
  · rcases hn : env.need b with _ | bNed
    · simp only [hn] at e <;> cases e
    · simp only [hn] at e
      obtain ⟨subNed, s1, e1, e⟩ := sbind_some e
      obtain ⟨cb, s2, e2, e⟩ := sbind_some e
      obtain ⟨nA, s3, eA, e⟩ := sbind_some e
      obtain ⟨nF, s4, eF, e⟩ := sbind_some e
      obtain ⟨nF', s5, e5, e⟩ := sbind_some e
      obtain ⟨nS, s6, e6, e⟩ := sbind_some e
      obtain ⟨O1, -⟩ := O0.liftQ (kdl_qm_needOrd _) e1
      first
        | (obtain ⟨o, t1, f1, e2⟩ := sbind_some e2
           have q2 : Quiet t1.g s2.g ∧ cb = o := by
             split at e2
             · obtain ⟨u, t4, f4, e2⟩ := sbind_some e2
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               exact ⟨(qs_softNew _ _ _ _ _ _ _ _ _).q _ _ _ f4, rfl⟩
             · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               exact ⟨Quiet.refl _, rfl⟩
           obtain ⟨Ot1, -, Jt1, ht1⟩ := O1.emit rfl (fun j hj => by rw [finJumps_jumpOpR] at hj; cases hj)
             (liftS_run f1).1
           obtain ⟨Ot2, Ft2⟩ := Ot1.quiet q2.1
           rw [q2.2] at eA
           exact o_callTail hp hq h Ot2 (Jt1.fr Ft2) ht1 eA eF (liftS_run e5).1 e6 (liftS_run e).1)
        | (obtain ⟨nx, t1, f1, e2⟩ := sbind_some e2
           obtain ⟨⟨out, pro⟩, t2, f2, e2⟩ := sbind_some e2
           obtain ⟨o, t3, f3, e2⟩ := sbind_some e2
           have q4 : Quiet t3.g s2.g ∧ cb = o := by
             split at e2
             · obtain ⟨u, t4, f4, e2⟩ := sbind_some e2
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               exact ⟨(qs_softNew _ _ _ _ _ _ _ _ _).q _ _ _ f4, rfl⟩
             · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               exact ⟨Quiet.refl _, rfl⟩
           obtain ⟨Ot2, Jt2⟩ := o_kerfHead h pre O1 (liftS_run f1).1 f2
           obtain ⟨Ot3, -, Jt3, ht3⟩ := Ot2.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact Jt2)
             (liftS_run f3).1
           obtain ⟨Ot4, Ft4⟩ := Ot3.quiet q4.1
           rw [q4.2] at eA
           exact o_callTail hp hq h Ot4 (Jt3.fr Ft4) ht3 eA eF (liftS_run e5).1 e6 (liftS_run e).1)
  · rcases hm : memoNeed (some k) (env.need b) with _ | bNed
    · simp only [hm] at e <;> cases e
    · simp only [hm] at e
      obtain ⟨subNed, s1, e1, e⟩ := sbind_some e
      obtain ⟨cb, s2, e2, e⟩ := sbind_some e
      obtain ⟨nA, s3, eA, e⟩ := sbind_some e
      obtain ⟨nF, s4, eF, e⟩ := sbind_some e
      obtain ⟨nF', s5, e5, e⟩ := sbind_some e
      obtain ⟨nS, s6, e6, e⟩ := sbind_some e
      obtain ⟨O1, -⟩ := O0.liftQ (kdl_qm_needOrd _) e1
      unfold keyBlockS at e2
      obtain ⟨nx, t1, f1, e2⟩ := sbind_some e2
      obtain ⟨⟨out, pro⟩, t2, f2, e2⟩ := sbind_some e2
      obtain ⟨Ot2, Jt2⟩ := o_kerfHead h pre O1 (liftS_run f1).1 f2
      obtain ⟨Ot3, -, Jt3, ht3⟩ := Ot2.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact Jt2)
        (liftS_run e2).1
      exact o_callTail hp hq h Ot3 Jt3 ht3 eA eF (liftS_run e5).1 e6 (liftS_run e).1))

/-- **The case `%2` with soft calls** (`callLS`) meets `OPost`, from the run hypotheses of its two
runs. -/
theorem post_callLS {env : CallEnv} {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} {p q : Nomm}
    {info : Option (Bell × Option Noun)} {sup : Option Nomm} {goal : CGoalL S} {region : List Nat}
    (hp : RunOK (fun s : GenSf Map => s.g) (fun _ => softNil) rp) (hq : RunOK (fun s : GenSf Map => s.g) (fun _ => softNil) rq)
    {s s' : GenSf Map} {nex : NextL S} (h : RG s.g) (pre : RunPre goal s.g softNil)
    (e : callLS env rp rq p q info sup goal region s = some (nex, s')) : OPost goal s.g s'.g nex softNil softNil := by
  have O0 : OSt goal s.g s.g softNil softNil := OSt.start h pre
  unfold callLS at e
  rcases info with _ | ⟨b, key⟩
  · -- no bell: `%nok`
    obtain ⟨nx, s1, e1, e⟩ := sbind_some e
    obtain ⟨⟨out, pro⟩, s2, e2, e⟩ := sbind_some e
    obtain ⟨rSub, s3, e3, e⟩ := sbind_some e
    obtain ⟨rFol, s4, e4, e⟩ := sbind_some e
    obtain ⟨o, s5, e5, e⟩ := sbind_some e
    obtain ⟨nF, s6, e6, e⟩ := sbind_some e
    obtain ⟨nF', s7, e7, e⟩ := sbind_some e
    obtain ⟨nS, s8, e8, e⟩ := sbind_some e
    obtain ⟨O2, J2⟩ := o_kerfHead h pre O0 (liftS_run e1).1 e2
    obtain ⟨O3, F3⟩ := O2.liftQ QM.re' e3
    obtain ⟨O4, F4⟩ := O3.liftQ QM.re' e4
    obtain ⟨O5, -, J5, h5⟩ := O4.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact (J2.fr F3).fr F4)
      (liftS_run e5).1
    exact o_twoRunCopy (g1 := s5.g) (g2 := s6.g) h O5 (oJ_new J5 h5) (oLz_ofSure _) (oLz_ofSure _)
      (Or.inr fun R P => hq _ _ _ _ _ e6 R P) (liftS_run e7).1 (fun R P => hp _ _ _ _ _ e8 R P) (liftS_run e).1
  · cases goal with
    | next laz th =>
      dsimp only at e
      by_cases hc : (env.pure b && noneEquivalentL laz) = true
      · -- a dropped pure call: the goal's jump handed on
        rw [if_pos hc] at e
        dsimp only at e
        obtain ⟨nF, s2, eF, e⟩ := sbind_some e
        obtain ⟨nF', s3, e3, e⟩ := sbind_some e
        obtain ⟨nS, s4, e4, e⟩ := sbind_some e
        refine o_twoRunCopy (g1 := s.g) (g2 := s2.g) (L1 := ofSure Sure.bunt) h O0 (oJ_goal pre) (oLz_ofSure _)
          (oLz_ofSure _) ?_
          (liftS_run e3).1 (fun R P => hp _ _ _ _ _ e4 R P) (liftS_run e).1
        split at eF
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eF); exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr fun R P => hq _ _ _ _ _ eF R P
      · rw [if_neg hc] at e
        dsimp only at e
        call_direct
    | pick z o => dsimp only at e; call_direct
    | done => dsimp only at e; call_direct

#check @pastL_th
#check @o_simpleNextL
#check @o_kerfHead
#check @o_twoRunCopy
#check @o_callTail
#check @post_callLS

end Raw
end SkaModel
end Formalization
