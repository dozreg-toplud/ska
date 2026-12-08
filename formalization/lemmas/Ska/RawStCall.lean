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

/-- **`+simple-next`, then `+kerf` reading `soft.gen`**: the hop out is new; `+kerf`'s `+soft-ask`
changes only `req` (track O18). -/
theorem o_kerfHead {goal : CGoalL S} {g : Comp.Gen Map} {s s1 s2 : GenSf Map} {nx : NextL S} {x : Nat × Nat}
    {sm0 : Map SoftCall} (h : RG g) (pre : RunPre goal g sm0) (O : OSt goal g s.g sm0 s.soft)
    (e1 : liftS (simpleNextL goal : CM Map (NextL S)) s = some (nx, s1)) (e2 : (kerfS nx : CMS Map (Nat × Nat)) s1 = some (x, s2)) :
    OSt goal g s2.g sm0 s2.soft ∧ OJ goal g s2.g (jmp0 x.1) := by
  obtain ⟨O1, F1, J1, -⟩ := o_simpleNextL h pre O (liftS_run e1).1
  obtain ⟨O2, -, JK⟩ := O1.trip (π := fun s : GenSf Map => s.g)
    (hr_kerfS (T := OT g goal) (A := GEnt goal) nx) ⟨J1.1, J1.2.2⟩ e2
  exact ⟨(OSt.ask (fun M0 => Compiler.kcs_kerfS (keptAsk_softAs M0) _) e2 (O2.eqm (liftS_run e1).2)).1,
    oJ_new JK (by rw [kerfS_out e2]; exact O1.fr.bo)⟩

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

/-- `+soft-new` changes only the soft map: the entry at `o` (track O18). -/
theorem softNew_eq {o kin : Nat} {b : Bell} {rin : Option Noun} {ned : Need} {sur : NeedOrd} {pro out : Nat}
    {aux : Option (Nat × Noun)} {s s' : GenSf Map} {u : Unit}
    (e : (softNew o kin b rin ned sur pro out aux : CMS Map Unit) s = some (u, s')) :
    s'.g = s.g ∧ s'.soft = HoonMap.put s.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, []⟩ := by
  unfold softNew at e; cases e; exact ⟨rfl, rfl⟩

/-- **What `+soft-bond` does** (track O18): three new hops at `bo`, `bo + 1`, `bo + 2` (the first to
the call, each next to the one before), the old blocks kept, the entry of the call moved to the middle
hop with `head` the last hop and `last` the first. -/
theorem softBond_spec {nex : NextL S} {region : List Nat} {s s' : GenSf Map} {x : NextL S}
    (e : softBond nex region s = some (x, s')) (h : s.g.drop = false) :
    ∃ c, HoonMap.get s.soft nex.th.there = some c ∧
      s'.soft = HoonMap.put (HoonMap.del s.soft nex.th.there) (s.g.bo + 1)
        { c with head := s.g.bo + 2, last := s.g.bo } ∧
      s'.g.bo = s.g.bo + 3 ∧
      (∃ b, HoonMap.get s'.g.blocks s.g.bo = some b ∧ b.fin = Termin.hop nex.th) ∧
      (∀ y, y < s.g.bo → SameAt y s.g.blocks s'.g.blocks) ∧
      x = ⟨mk Sure.bunt [] [(s.g.bo + 1, ofSure nex.laz.sure)], jmp0 (s.g.bo + 2)⟩ := by
  unfold softBond at e
  obtain ⟨l, s1, e1, e⟩ := sbind_some e
  obtain ⟨o, s2, e2, e⟩ := sbind_some e
  obtain ⟨hb, s3, e3, e⟩ := sbind_some e
  obtain ⟨u, s4, e4, e⟩ := sbind_some e
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨f1, m1⟩ := liftS_run e1
  obtain ⟨f2, m2⟩ := liftS_run e2
  obtain ⟨f3, m3⟩ := liftS_run e3
  obtain ⟨f4, m4⟩ := liftS_run e4
  have q4 := (QM.setTag' _ _).q _ _ _ f4
  obtain ⟨rfl, g1⟩ := emit_lab f1
  obtain ⟨rfl, g2⟩ := emit_lab f2
  obtain ⟨rfl, g3⟩ := emit_lab f3
  have b1 : s1.g.bo = s.g.bo + 1 := by rw [g1, emitted_bo]
  have b2 : s2.g.bo = s.g.bo + 2 := by rw [g2, emitted_bo, b1]
  have b3 : s3.g.bo = s.g.bo + 3 := by rw [g3, emitted_bo, b2]
  have k1 : HoonMap.get s1.g.blocks s.g.bo = some ⟨[], [], Termin.hop nex.th⟩ := by
    rw [g1]; simp [Gen.emitted, h, HoonMap.get_put]
  have k3 : HoonMap.get s3.g.blocks s.g.bo = some ⟨[], [], Termin.hop nex.th⟩ := by
    rw [emit_get f3 (by omega), emit_get f2 (by omega), k1]
  obtain ⟨b', hb', -, hf'⟩ := (sameAt_quiet q4 (by omega : s.g.bo < s3.g.bo)).1 _ k3
  have old : ∀ y, y < s.g.bo → SameAt y s.g.blocks s4.g.blocks := fun y hy => by
    have : HoonMap.get s3.g.blocks y = HoonMap.get s.g.blocks y := by
      rw [emit_get f3 (by omega), emit_get f2 (by omega), emit_get f1 hy]
    exact SameAt.trans (⟨fun b hb => ⟨b, by rw [this]; exact hb, rfl, rfl⟩, fun hn => by rw [this]; exact hn⟩ :
      SameAt y s.g.blocks s3.g.blocks) (sameAt_quiet q4 (by omega))
  rw [m4, m3, m2, m1] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  refine ⟨c, hc, ?_, by show s4.g.bo = _; rw [q4.2, b3], ⟨b', hb', hf'⟩, old, ?_⟩
  · show HoonMap.put (HoonMap.del s4.soft _) s1.g.bo _ = _
    rw [m4, m3, m2, m1, b1, b2]
  · rw [b1, b2]

/-- **The soft map after the block `cb` of a call** (track O18): the frame's map `smB` (its keys and
labels below `cb`), or `smB` with the entry `c` that `+soft-new` puts at `cb`: `plain` is `cb`, its
block as `SoftEnt` asks, its epilogue old and no `plain` / `last` of `smB`. -/
def NewAt (g : Comp.Gen Map) (smB : Map SoftCall) (cb : Nat) (sm : Map SoftCall) : Prop :=
  (∀ k e, HoonMap.get smB k = some e → k < cb ∧ ∀ x, SoftLab e x → x < cb) ∧
  (sm = smB ∨ ∃ c, sm = HoonMap.put smB cb c ∧ c.plain = cb ∧
    (c.kin = 0 → ∃ b, HoonMap.get g.blocks cb = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 c.out)) ∧
    (c.kin = 2 → ∃ b t, HoonMap.get g.blocks cb = some b ∧ b.fin = Termin.hop t ∧ t.there = c.out) ∧
    ∀ a body, c.aux = some (a, body) → a < cb ∧ ∀ x, PL smB x → x ≠ a)

/-- **`+soft-bond` creates the entry** (track O18, S2 to S5): the entry of `+soft-new` at the call
block `cb`, re-keyed to the middle hop with `head` / `last` the new hops, meets `SoftEnt` (its `plain`
is the call block, its `last` hops to it) and is apart from the old entries (its new labels are fresh,
the old ones below `cb`); the bond's lazy entry is no `plain` / `last`. -/
theorem o_softBond {goal : CGoalL S} {g : Comp.Gen Map} {sB s1 : GenSf Map} {cb : Nat} {sm0 smB : Map SoftCall}
    {L : Lazy S} {nA : NextL S} {region : List Nat} (O : OSt goal g sB.g sm0 smB) (J : JFit sB.g (jmp0 cb))
    (hcb : g.bo ≤ cb) (hB : NewAt sB.g smB cb sB.soft)
    (e : softBond (⟨L, jmp0 cb⟩ : NextL S) region sB = some (nA, s1)) :
    OSt goal g s1.g sm0 s1.soft ∧ OJ goal g s1.g nA.th ∧ OLz goal g s1.g nA.laz s1.soft ∧
      (∀ x, PL s1.soft x → PL smB x ∨ cb ≤ x) ∧ sB.g.bo < s1.g.bo := by
  obtain ⟨O1, -, J1, a1, b1, L1⟩ := O.trip (π := fun s : GenSf Map => s.g)
    (hr_softBond (T := OT g goal) (A := GEnt goal) g.bo (⟨L, jmp0 cb⟩ : NextL S) region) ⟨⟨J, Or.inr hcb⟩, O.fr.bo⟩ e
  obtain ⟨c, hc, hs1, hbo, ⟨bl, hbl, hfl⟩, hold, rfl⟩ := softBond_spec e O.rg.drop
  replace hs1 : s1.soft = HoonMap.put (HoonMap.del sB.soft cb) (sB.g.bo + 1)
      { c with head := sB.g.bo + 2, last := sB.g.bo } := hs1
  have hcbB : cb < sB.g.bo := J.2.1
  obtain ⟨hf, hn⟩ := hB
  rcases hn with e0 | ⟨c0, e0, hp0, k0, k2, ka⟩
  · rw [e0] at hc; exact absurd (hf cb c hc).1 (Nat.lt_irrefl _)
  have hc' : HoonMap.get sB.soft cb = some c := hc
  rw [e0, HoonMap.get_put, if_pos rfl] at hc'
  cases hc'
  have hget : ∀ k, HoonMap.get (HoonMap.del (HoonMap.put smB cb c) cb) k = HoonMap.get smB k := fun k => by
    rw [HoonMap.get_del]
    split
    · rename_i hk; subst hk
      cases hs : HoonMap.get smB k with
      | none => rfl
      | some e' => exact absurd (hf _ _ hs).1 (Nat.lt_irrefl _)
    · rw [HoonMap.get_put, if_neg ‹_›]
  have S1 : SoftI s1.g (HoonMap.del (HoonMap.put smB cb c) cb) := (O1.soft.as fun k => by rw [hget]).1
  have E : SoftEnt s1.g { c with head := sB.g.bo + 2, last := sB.g.bo } :=
    { plain0 := fun k => by
        obtain ⟨b, hb, p, f⟩ := k0 k
        obtain ⟨b', hb', p', f'⟩ := (hold cb hcbB).1 b hb
        exact ⟨b', by show HoonMap.get s1.g.blocks c.plain = _; rw [hp0]; exact hb', p'.trans p, f'.trans f⟩
      plain2 := fun k => by
        obtain ⟨b, t, hb, f, ht⟩ := k2 k
        obtain ⟨b', hb', -, f'⟩ := (hold cb hcbB).1 b hb
        exact ⟨b', t, by show HoonMap.get s1.g.blocks c.plain = _; rw [hp0]; exact hb', f'.trans f, ht⟩
      last := fun _ => ⟨bl, jmp0 cb, hbl, hfl, hp0.symm⟩
      epil := fun _ a body ha => by have := (ka a body ha).1; omega }
  have hl : sB.g.bo + 1 < s1.g.bo ∧ ∀ x, SoftLab { c with head := sB.g.bo + 2, last := sB.g.bo } x → x < s1.g.bo := by
    refine ⟨by omega, fun x hx => ?_⟩
    rcases hx with hx | hx | hx | ⟨body, ha⟩
    · rw [hx]; show sB.g.bo + 2 < _; omega
    · rw [hx]; show sB.g.bo < _; omega
    · rw [hx]; show c.plain < _; rw [hp0]; omega
    · have := (ka x body ha).1; omega
  have ha : ∀ k e', HoonMap.get (HoonMap.del (HoonMap.put smB cb c) cb) k = some e' → k ≠ sB.g.bo + 1 →
      SoftApart (sB.g.bo + 1, { c with head := sB.g.bo + 2, last := sB.g.bo }) (k, e') ∧
        SoftApart (k, e') (sB.g.bo + 1, { c with head := sB.g.bo + 2, last := sB.g.bo }) := by
    intro k e' he' _
    rw [hget] at he'
    obtain ⟨-, hlab⟩ := hf k e' he'
    have pl : e'.plain < cb := hlab _ (Or.inr (Or.inr (Or.inl rfl)))
    have ll : e'.last < cb := hlab _ (Or.inr (Or.inl rfl))
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · show x ≠ e'.plain ∧ x ≠ e'.last
      rcases hx with hx | hx | hx | ⟨body, hab⟩
      · rw [hx]; show sB.g.bo + 2 ≠ _ ∧ sB.g.bo + 2 ≠ _; omega
      · rw [hx]; show sB.g.bo ≠ _ ∧ sB.g.bo ≠ _; omega
      · rw [hx]; show c.plain ≠ _ ∧ c.plain ≠ _; rw [hp0]; omega
      · exact ⟨fun h' => (ka x body hab).2 e'.plain ⟨k, e', he', Or.inl rfl⟩ h'.symm,
          fun h' => (ka x body hab).2 e'.last ⟨k, e', he', Or.inr rfl⟩ h'.symm⟩
    · have := hlab x hx
      show x ≠ c.plain ∧ x ≠ sB.g.bo
      rw [hp0]; omega
  have S2 := S1.put E hl ha
  rw [e0] at hs1
  have Sx : SoftI s1.g s1.soft := by rw [hs1]; exact S2
  have hpl : ∀ x, PL s1.soft x → PL smB x ∨ cb ≤ x := by
    intro x hx
    rw [hs1] at hx
    rcases pl_put hx with hx | hx | hx
    · obtain ⟨k, e', he', hpe⟩ := hx; rw [hget] at he'; exact Or.inl ⟨k, e', he', hpe⟩
    · right; rw [hx]; show cb ≤ c.plain; rw [hp0]; exact Nat.le_refl _
    · right; rw [hx]; show cb ≤ sB.g.bo; omega
  refine ⟨O1.bare Sx fun x hx => (hpl x hx).imp_right (Nat.le_trans hcb), ⟨J1, a1, Or.inr b1⟩, fun y hy => ?_, hpl,
    by omega⟩
  obtain ⟨y1, y2, y3⟩ := L1 y hy
  refine ⟨y1, y2, Or.inl y3, fun hp => ?_⟩
  simp only [Labs, entries, bondEntries, forkEntries, ofSure, List.map_cons, List.map_nil, List.map_append,
    List.append_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  rw [hs1] at hp
  rcases pl_put hp with hp | hp | hp
  · obtain ⟨k, e', he', hpe⟩ := hp
    rw [hget] at he'
    obtain ⟨-, hlab⟩ := hf k e' he'
    rcases hpe with hpe | hpe
    · have := hlab _ (Or.inr (Or.inr (Or.inl rfl))); omega
    · have := hlab _ (Or.inr (Or.inl rfl)); omega
  · have : sB.g.bo + 1 = c.plain := hp
    rw [hp0] at this; omega
  · have : sB.g.bo + 1 = sB.g.bo := hp
    omega

/-- **The argument of a call and the tail**: from a new call block `cb` and the soft map after it
(`NewAt`), `+soft-bond` when it is soft (`withSoft`: the entry of `+soft-new`), the formula's run (or
`pure` when `+safe-fol-fol`), `+past`, the subject's run, `+copy`. -/
theorem o_callTail {goal : CGoalL S} {cod : Bell → Option Bool} {p q : Nomm} {region : List Nat}
    {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} (hp : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rp)
    (hq : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rq) {g : Comp.Gen Map} {sB s1 s2 s3 s4 s' : GenSf Map} {cb : Nat}
    {subNed : Need} {nA nF nF' nS nex : NextL S} {sm0 smB : Map SoftCall}
    (h : RG g) (O : OSt goal g sB.g sm0 smB) (J : JFit sB.g (jmp0 cb)) (hcb : g.bo ≤ cb) (hB : NewAt sB.g smB cb sB.soft)
    (eA : (withSoft fun sf => if sf cb = true then softBond ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ region
      else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : CMS Map (NextL S)) sB = some (nA, s1))
    (eF : (if safeFolFol q = true then pure ⟨ofSure Sure.bunt, nA.th⟩
      else rq (CGoalL.next (ofSure Sure.bunt) nA.th) region : CMS Map (NextL S)) s1 = some (nF, s2))
    (e3 : liftS (pastL cod nF p region : CM Map (NextL S)) s2 = some (nF', s3))
    (e4 : rp (CGoalL.next nA.laz nF'.th) region s3 = some (nS, s4))
    (e : liftS (copyL nS nF'.laz : CM Map (NextL S)) s4 = some (nex, s')) : OPost goal g s'.g nex sm0 s'.soft := by
  have A : OSt goal g s1.g sm0 s1.soft ∧ OJ goal g s1.g nA.th ∧ OLz goal g s1.g nA.laz s1.soft := by
    unfold withSoft at eA
    dsimp only at eA
    split at eA
    · obtain ⟨a, b, c, -⟩ := o_softBond O J hcb hB eA
      exact ⟨a, b, c⟩
    · rename_i hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eA)
      rcases hB.2 with e0 | ⟨c, e0, -⟩
      · exact ⟨O.eqm e0, oJ_new J hcb, oLz_ofSure _⟩
      · exact absurd (by simp [GenSf.isSoft, e0, HoonMap.get_put]) hn
  obtain ⟨O1, J1, L1⟩ := A
  rw [(liftS_run e).2]
  refine o_twoRunCopy (g1 := s1.g) (g2 := s2.g) h O1 J1 (oLz_ofSure Sure.bunt) L1 ?_ (liftS_run e3).1
    (hp.at e4 (liftS_run e3).2) (liftS_run e).1
  split at eF
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eF)
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (hq.at eF rfl)

theorem finJumps_jumpOpR (b : Bell) (rin : Option Noun) (pes : Option Nat) (subV : List Nat) :
    finJumps (jumpOpR b rin pes subV) = [] := by
  unfold jumpOpR; split <;> rfl

/-- A quiet `CM` step lifted keeps `OSt`. -/
theorem OSt.liftQ {α : Type} {goal : CGoalL S} {g0 : Comp.Gen Map} {m : CM Map α} {s s' : GenSf Map} {x : α}
    {sm0 sm : Map SoftCall} (hm : QM m) (O : OSt goal g0 s.g sm0 sm) (e : liftS m s = some (x, s')) :
    OSt goal g0 s'.g sm0 sm ∧ Fr (OT g0 goal) s.g s'.g :=
  O.quiet (hm.q _ _ _ (liftS_run e).1)

-- The direct call of `post_callLS`, the same text under every goal.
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
      have O1' := O1.eqm (liftS_run e1).2
      first
        | (obtain ⟨o, t1, f1, e2⟩ := sbind_some e2
           obtain ⟨Ot1, -, -, Jt1, ht1, ho, -⟩ := O1'.emitBlock
             (fun j hj => by rw [finJumps_jumpOpR] at hj; cases hj)
             (fun _ j hj => by rw [finJumps_jumpOpR] at hj; cases hj) (liftS_run f1).1
           have hf : ∀ k e, HoonMap.get t1.soft k = some e → k < o ∧ ∀ x, SoftLab e x → x < o := by
             rw [(liftS_run f1).2, ho]; exact O1'.soft.lab
           have q2 : s2.g = t1.g ∧ NewAt s2.g t1.soft o s2.soft ∧ cb = o := by
             split at e2
             · obtain ⟨u, t4, f4, e2⟩ := sbind_some e2
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               obtain ⟨g4, m4⟩ := softNew_eq f4
               exact ⟨g4, ⟨hf, Or.inr ⟨_, m4, rfl, (fun k => by cases k), (fun k => by cases k),
                 (fun a body h => by cases h)⟩⟩, rfl⟩
             · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               exact ⟨rfl, ⟨hf, Or.inl rfl⟩, rfl⟩
           obtain ⟨g2e, hB, hcb⟩ := q2
           rw [hcb] at eA
           exact o_callTail hp hq h (by rw [g2e]; exact Ot1.eqm (liftS_run f1).2) (by rw [g2e]; exact Jt1 rfl) ht1 hB
             eA eF e5 e6 e)
        | (obtain ⟨nx, t1, f1, e2⟩ := sbind_some e2
           obtain ⟨⟨out, pro⟩, t2, f2, e2⟩ := sbind_some e2
           obtain ⟨o, t3, f3, e2⟩ := sbind_some e2
           obtain ⟨Ot2, Jt2⟩ := o_kerfHead h pre O1' f1 f2
           obtain ⟨Ot3, -, hbk, Jt3, ht3, ho, -⟩ := Ot2.emitBlock
             (fun j hj => by rw [finJumps_hop _ hj]; exact ⟨Jt2.1, Jt2.2.2⟩)
             (fun _ j hj => by rw [finJumps_hop _ hj]; exact Jt2.2.1) (liftS_run f3).1
           have hf : ∀ k e, HoonMap.get t3.soft k = some e → k < o ∧ ∀ x, SoftLab e x → x < o := by
             rw [(liftS_run f3).2, ho]; exact Ot2.soft.lab
           have q4 : s2.g = t3.g ∧ NewAt s2.g t3.soft o s2.soft ∧ cb = o := by
             split at e2
             · obtain ⟨u, t4, f4, e2⟩ := sbind_some e2
               obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               obtain ⟨g4, m4⟩ := softNew_eq f4
               exact ⟨g4, ⟨hf, Or.inr ⟨_, m4, rfl, (fun _ => ⟨_, by rw [g4]; exact hbk, rfl, rfl⟩), (fun k => by cases k),
                 (fun a body h => by cases h)⟩⟩, rfl⟩
             · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
               exact ⟨rfl, ⟨hf, Or.inl rfl⟩, rfl⟩
           obtain ⟨g2e, hB, hcb⟩ := q4
           rw [hcb] at eA
           exact o_callTail hp hq h (by rw [g2e]; exact Ot3.eqm (liftS_run f3).2) (by rw [g2e]; exact Jt3 rfl) ht3 hB
             eA eF e5 e6 e)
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
      have O1' := O1.eqm (liftS_run e1).2
      unfold keyBlockS at e2
      obtain ⟨nx, t1, f1, e2⟩ := sbind_some e2
      obtain ⟨⟨out, pro⟩, t2, f2, e2⟩ := sbind_some e2
      obtain ⟨Ot2, Jt2⟩ := o_kerfHead h pre O1' f1 f2
      obtain ⟨Ot3, -, Jt3, ht3⟩ := Ot2.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact Jt2)
        (liftS_run e2).1
      exact o_callTail hp hq h (Ot3.eqm (liftS_run e2).2) Jt3 ht3
        ⟨by rw [(liftS_run e2).2, (emit_lab (liftS_run e2).1).1]; exact Ot2.soft.lab, Or.inl rfl⟩ eA eF e5 e6 e))

/-- **The case `%2` with soft calls** (`callLS`) meets `OPost`, from the run hypotheses of its two
runs; the soft map from the start's to the end's (`+soft-new` and `+soft-bond` make an entry:
`o_softBond`; track O18). -/
theorem post_callLS {env : CallEnv} {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} {p q : Nomm}
    {info : Option (Bell × Option Noun)} {sup : Option Nomm} {goal : CGoalL S} {region : List Nat}
    (hp : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rp) (hq : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rq)
    {s s' : GenSf Map} {nex : NextL S} (h : RG s.g) (pre : RunPre goal s.g s.soft)
    (e : callLS env rp rq p q info sup goal region s = some (nex, s')) : OPost goal s.g s'.g nex s.soft s'.soft := by
  have O0 : OSt goal s.g s.g s.soft s.soft := OSt.start h pre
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
    obtain ⟨O2, J2⟩ := o_kerfHead h pre O0 e1 e2
    obtain ⟨O3, F3⟩ := O2.liftQ QM.re' e3
    obtain ⟨O4, F4⟩ := O3.liftQ QM.re' e4
    obtain ⟨O5, -, J5, h5⟩ := O4.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact (J2.fr F3).fr F4)
      (liftS_run e5).1
    rw [(liftS_run e).2]
    exact o_twoRunCopy (g1 := s5.g) (g2 := s6.g) h O5 (oJ_new J5 h5) (oLz_ofSure _) (oLz_ofSure _)
      (Or.inr (hq.at e6 (by rw [(liftS_run e5).2, (liftS_run e4).2, (liftS_run e3).2]))) (liftS_run e7).1
      (hp.at e8 (liftS_run e7).2) (liftS_run e).1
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
        rw [(liftS_run e).2]
        refine o_twoRunCopy (g1 := s.g) (g2 := s2.g) (L1 := ofSure Sure.bunt) h O0 (oJ_goal pre) (oLz_ofSure _)
          (oLz_ofSure _) ?_
          (liftS_run e3).1 (hp.at e4 (liftS_run e3).2) (liftS_run e).1
        split at eF
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eF); exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (hq.at eF rfl)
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
#check @softNew_eq
#check @softBond_spec
#check @NewAt
#check @o_softBond

end Raw
end SkaModel
end Formalization
