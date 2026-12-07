import lemmas.Ska.RawStEnt

/-!
# `%6` for a goal `%next`, whole (track O11)

The suffix of the `%6`-next composites after `+sect` and the whole arms, in the outer frame of
`RawStSix.lean` (`OSt`, `OJ`, `OLz`, `OPost`):

* `SixPost.o`: what `rg_sixBranches` leaves, in the outer frame.
* `OSt.emitBlock` (track O13): `+emit` of any block whose jumps fit (`JFit`, into the frame); `OSt.emit`:
  its instance for a block whose jumps are `OJ`; `o_hopShutCopy`: a hop, a quiet step that
  keeps the lazy or drops its entries (`+lazy-shut`), `+copy` (the tail of `%6` with a test for
  `%pick`); `o_sixForkTail` (the branch block, `+lazy-shut`, the test's run, `+copy`).
* `post_copyAll` (the `by`s of `+leap`), `OLz` along `+past`, `+past-fork`, `+leap`.
* The arms over `CM` (`π = id`) and `CMS` (`π = (·.g)`), each from the run hypotheses of its
  three runs (`RunOK`): `post_sixForkC`, `post_sixSimpleC`, `post_sixNextLC` (the fuel loop:
  `+leap`'s `copyAll`, `+kerf`), and `post_sixForkCS`, `post_sixSimpleCS`, `post_sixNextLCS`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- A lifted step runs its `CM` step on the `Gen` part and keeps `soft.gen`. -/
theorem liftS_run {α : Type} {m : CM Map α} {s s' : GenSf Map} {a : α} (h : liftS m s = some (a, s')) :
    m s.g = some (a, s'.g) ∧ s'.soft = s.soft := by
  unfold liftS at h
  obtain ⟨⟨a', g'⟩, e, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨e, rfl⟩

theorem emit_lab {b : Blob} {g g' : Comp.Gen Map} {o : Nat} (e : (emit b : CM Map Nat) g = some (o, g')) :
    o = g.bo ∧ g' = g.emitted b := by
  rw [emit_apply] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact ⟨rfl, rfl⟩

theorem emit_get {g g' : Comp.Gen Map} {b : Blob} {o k : Nat} (e : (Comp.emit b : CM Map Nat) g = some (o, g'))
    (hk : k < g.bo) : HoonMap.get g'.blocks k = HoonMap.get g.blocks k := by
  obtain ⟨-, rfl⟩ := emit_lab e
  simp only [Gen.emitted]
  split
  · rfl
  · rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]

theorem sameAt_quiet {g g' : Comp.Gen Map} (q : Quiet g g') {x : Nat} (hx : x < g.bo) :
    SameAt x g.blocks g'.blocks :=
  ⟨fun b hb => q.1.keep x b hx hb, fun hn => by
    cases e : HoonMap.get g'.blocks x with
    | none => rfl
    | some b' =>
      rcases q.1.new x b' e with ⟨b, hb, -⟩ | ⟨l, -, -⟩
      · rw [hn] at hb; cases hb
      · omega⟩

theorem getCond_eq {g g' : Comp.Gen Map} {c : Map (Nat × List Nat)} (e : (getCond : CM Map _) g = some (c, g')) :
    g' = g := by
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at e
  exact e.2.symm

theorem liftO_eq {α : Type} {x : Option α} {a : α} {g g' : Comp.Gen Map} (e : (liftO x : CM Map α) g = some (a, g')) :
    x = some a ∧ g' = g := by
  unfold liftO at e
  obtain ⟨a', h, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  exact ⟨h, rfl⟩

/-- The labels of a lazy whose entries come from another's (any `Q`). -/
theorem labs_sub {l l' : Lazy S} (h : ∀ {Q : Nat → Prop}, (∀ e ∈ entries l, Q e.1) → ∀ e ∈ entries l', Q e.1) :
    ∀ y ∈ Labs (entries l'), y ∈ Labs (entries l) :=
  labs_iff.mpr (h fun e he => List.mem_map_of_mem he)

theorem oLz_nil {goal : CGoalL S} {g0 g : Comp.Gen Map} {l : Lazy S} {sm : Map SoftCall} (h : entries l = []) :
    OLz goal g0 g l sm :=
  fun y hy => by rw [h] at hy; simp at hy

/-- `OLz` of a lazy that is another or has no entry. -/
theorem OLz.shut {goal : CGoalL S} {g0 g : Comp.Gen Map} {l l' : Lazy S} {sm : Map SoftCall} (L : OLz goal g0 g l sm)
    (h : l' = l ∨ entries l' = []) : OLz goal g0 g l' sm := h.elim (fun e => e ▸ L) oLz_nil

/-- `OLz` along a step that adds the label `g.bo` (`+past`, `+lazy-bound`). -/
theorem OLz.hop {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {l l' : Lazy S} {sm : Map SoftCall} (L : OLz goal g0 g l sm)
    (h1 : 1 ≤ g.bo) (h0 : g0.bo ≤ g.bo) (hb : g.bo ≤ g'.bo) (hs : ∀ x, PL sm x → x < g.bo)
    (h : ∀ {Q : Nat → Prop}, (∀ e ∈ entries l, Q e.1) → (g.bo < g'.bo → Q g.bo) → ∀ e ∈ entries l', Q e.1) :
    OLz goal g0 g' l' sm :=
  labs_iff.mpr (h (labs_iff.mp (L.le hb)) fun hlt => ⟨h1, hlt, Or.inl h0, fun hp => Nat.lt_irrefl _ (hs _ hp)⟩)

/-- **`+emit` in the outer frame of any block** whose jumps fit and go into the frame (a two-way
end passes nothing): the block is at the new label `g.bo`. -/
theorem OSt.emitBlock {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {b : Blob} {o : Nat} {sm0 sm : Map SoftCall}
    (O : OSt goal g0 g sm0 sm)
    (hj : ∀ j ∈ finJumps b.fin, JFit g j ∧ OT g0 goal j.there)
    (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = [])
    (e : (Comp.emit b : CM Map Nat) g = some (o, g')) :
    OSt goal g0 g' sm0 sm ∧ Fr (OT g0 goal) g g' ∧ HoonMap.get g'.blocks o = some b ∧ (b.par = [] → JFit g' (jmp0 o)) ∧
      g0.bo ≤ o ∧ o = g.bo ∧ g'.bo = g.bo + 1 := by
  obtain ⟨O', F, -, hb, J, -⟩ := O.trip (π := id) (GTrip.emit' (T := OT g0 goal) (A := GEnt goal)
    (P := fun g => ∀ j ∈ finJumps b.fin, JFit g j ∧ OT g0 goal j.there)
    (fun g _ h j hj => h j hj) (fun g _ _ tw j hj => h2 tw j hj)
    (fun g g' F h j hj => ⟨(h j hj).1.fr F, (h j hj).2⟩)) hj e
  obtain ⟨ho, hg⟩ := emit_lab e
  exact ⟨O', F, hb, J, by rw [ho]; exact O.fr.bo, ho, by rw [hg, emitted_bo]⟩

/-- **`+emit` in the outer frame** of a block with no parameter whose jumps are `OJ`. -/
theorem OSt.emit {goal : CGoalL S} {g0 g g' : Comp.Gen Map} {b : Blob} {o : Nat} {sm0 sm : Map SoftCall}
    (O : OSt goal g0 g sm0 sm) (hp : b.par = [])
    (hj : ∀ j ∈ finJumps b.fin, OJ goal g0 g j) (e : (emit b : CM Map Nat) g = some (o, g')) :
    OSt goal g0 g' sm0 sm ∧ Fr (OT g0 goal) g g' ∧ JFit g' (jmp0 o) ∧ g0.bo ≤ o := by
  obtain ⟨O', F, -, J, ho, -⟩ := O.emitBlock (fun j hj' => ⟨(hj j hj').1, (hj j hj').2.2⟩) (fun _ j hj' => (hj j hj').2.1) e
  exact ⟨O', F, J hp, ho⟩

theorem finJumps_hop (th : Jmp) {j : Jmp} (h : j ∈ finJumps (Termin.hop th)) : j = th := by
  simpa [finJumps] using h

/-- **A hop, `+lazy-shut`, `+copy`** (the tail of `%6` whose test ran for `%pick`). -/
theorem o_hopShutCopy {goal : CGoalL S} {g g8 g9 g10 g' : Comp.Gen Map} {o : Nat} {lz1 lz2 : Lazy S} {nexC nex : NextL S}
    {sm0 sm sm1 : Map SoftCall} (O : OSt goal g g8 sm0 sm) (J : OJ goal g g8 nexC.th) (L : OLz goal g g8 nexC.laz sm)
    (L1 : OLz goal g g8 lz1 sm)
    (e9 : (emit ⟨[], [], Termin.hop nexC.th⟩ : CM Map Nat) g8 = some (o, g9)) (q10 : Quiet g9 g10)
    (hA : ∀ k, (HoonMap.get sm1 k).map softBare = (HoonMap.get sm k).map softBare)
    (l10 : lz2 = lz1 ∨ entries lz2 = [])
    (e : (copyL ⟨nexC.laz, jmp0 o⟩ lz2 : CM Map (NextL S)) g10 = some (nex, g')) : OPost goal g g' nex sm0 sm1 := by
  obtain ⟨O9, F9, J9, ho⟩ := O.emit rfl (fun j hj => by rw [finJumps_hop _ hj]; exact J) e9
  obtain ⟨O10, F10⟩ := O9.quiet q10
  obtain ⟨O10', hp⟩ := O10.as hA
  have b := Nat.le_trans F9.bo F10.bo
  exact post_copyL (first := ⟨nexC.laz, jmp0 o⟩) O10' (oJ_new (J9.fr F10) ho) (L.grow (fun x h => Or.inl (hp x h)) b)
    ((L1.grow (fun x h => Or.inl (hp x h)) b).shut l10) e

/-- **The tail of `%6` that forks the goal** after `+past-fork`: the branch block, `+lazy-shut`,
the test's run for `%next`, `+copy`. -/
theorem o_sixForkTail {goal : CGoalL S} {g g7 g9 g10 g11 g' : Comp.Gen Map} {yes nuh o rc : Nat} {lz1 lz2 : Lazy S}
    {nexC nex : NextL S} {sm0 sm sm1 sm' : Map SoftCall} (h : RG g) (O : OSt goal g g7 sm0 sm) (Jy : OJ goal g g7 (jmp0 yes))
    (Jn : OJ goal g g7 (jmp0 nuh)) (L1 : OLz goal g g7 lz1 sm)
    (e9 : (emit ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩ : CM Map Nat) g7 = some (o, g9))
    (q10 : Quiet g9 g10) (hA : ∀ k, (HoonMap.get sm1 k).map softBare = (HoonMap.get sm k).map softBare)
    (l10 : lz2 = lz1 ∨ entries lz2 = [])
    (Hc : RG g10 → RunPre (CGoalL.next (ofSure (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (jmp0 o)) g10 sm1 →
      RunPost (CGoalL.next (ofSure (⟨Need.this rc, HoonSet.empty⟩ : Sure S)) (jmp0 o)) g10 g11 nexC sm1 sm')
    (e : (copyL nexC lz2 : CM Map (NextL S)) g11 = some (nex, g')) : OPost goal g g' nex sm0 sm' := by
  obtain ⟨O9, F9, J9, ho⟩ := O.emit rfl (fun j hj => by
    simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact Jy
    · exact Jn) e9
  obtain ⟨O10, F10⟩ := O9.quiet q10
  obtain ⟨O10', hp⟩ := O10.as hA
  obtain ⟨P, F11, G11⟩ := O10'.sub h Hc ⟨oJ_new (J9.fr F10) ho, oLz_ofSure _⟩
  exact post_copyL P.st P.j P.lz (((L1.grow (fun x h => Or.inl (hp x h)) (Nat.le_trans F9.bo F10.bo)).grow G11 F11.bo).shut l10) e

/-- What `rg_sixBranches` leaves, in the outer frame. -/
theorem SixPost.o {goal : CGoalL S} {g g7 : Comp.Gen Map} {x : Lazy S × Nat × Nat} {sm sm' : Map SoftCall}
    (P : SixPost goal g g7 x sm sm') (pre : RunPre goal g sm) :
    OSt goal g g7 sm sm' ∧ OJ goal g g7 (jmp0 x.2.1) ∧ OJ goal g g7 (jmp0 x.2.2) ∧ OLz goal g g7 x.1 sm' :=
  ⟨⟨P.rg, P.fr.mono fun t h => Or.inl h, P.keep, P.soft, fun y hy => ⟨(pre.ent y hy).2, fun hp =>
      (P.grow y hp).elim (fun c => pre.sep y c hy) fun c => absurd (pre.ent y hy).2 (Nat.not_lt.mpr c)⟩, P.grow⟩,
    ⟨P.yes, rfl, Or.inr P.yl⟩, ⟨P.nuh, rfl, Or.inr P.nl⟩,
    fun y hy => ⟨(P.ent y hy).1, (P.ent y hy).2.1, Or.inl (P.ent y hy).2.2, P.sep y hy⟩⟩

/-- **`+copy` of each `by`** (`copyAll`). -/
theorem post_copyAll {goal : CGoalL S} {g : Comp.Gen Map} {sm0 sm : Map SoftCall} :
    ∀ (bys : List (Lazy S)) {gm g' : Comp.Gen Map} {nex nex' : NextL S},
    OPost goal g gm nex sm0 sm → (∀ b ∈ bys, OLz goal g gm b sm) →
    (copyAll nex bys : CM Map (NextL S)) gm = some (nex', g') → OPost goal g g' nex' sm0 sm
  | [], gm, g', nex, nex', P, _, e => by
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; exact P
  | b :: rest, gm, g', nex, nex', P, hb, e => by
    simp only [copyAll] at e
    obtain ⟨n1, g1, e1, e⟩ := bind_some e
    have P1 := post_copyL P.st P.j P.lz (hb b List.mem_cons_self) e1
    have bo1 : gm.bo ≤ g1.bo := by
      unfold copyL at e1
      obtain ⟨o, g2, e2, e1⟩ := bind_some e1
      obtain ⟨_, g3, e3, e1⟩ := bind_some e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
      rw [(emit_lab e2).2] at e3
      exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq ((qm_copyLazyL _ _ _).q _ _ _ e3).2.symm)
    exact post_copyAll rest P1 (fun b' hb' => (hb b' (List.mem_cons_of_mem _ hb')).le bo1) e

/-- A goal's own lazy, or one whose entries are among its entries, fits its frame at the start. -/
theorem oLz_goal {laz l : Lazy S} {th : Jmp} {g : Comp.Gen Map} {sm : Map SoftCall} (pre : RunPre (CGoalL.next laz th) g sm)
    (hs : ∀ y ∈ Labs (entries l), y ∈ Labs (entries laz)) : OLz (CGoalL.next laz th) g g l sm :=
  fun y hy => ⟨(pre.ent y (hs y hy)).1, (pre.ent y (hs y hy)).2, Or.inr (hs y hy), fun hp => pre.sep y hp (hs y hy)⟩

theorem oJ_goal {laz : Lazy S} {th : Jmp} {g : Comp.Gen Map} {sm : Map SoftCall} (pre : RunPre (CGoalL.next laz th) g sm) :
    OJ (CGoalL.next laz th) g g th := ⟨pre.fit.1, pre.args laz th rfl, Or.inl (Or.inl rfl)⟩

/-- **`%6` for `%next`, the forking arm over `CM`** (`sixNextForkC`). -/
theorem post_sixForkC {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)} {p : Nomm}
    {laz : Lazy S} {th : Jmp} {region : List Nat} (hp : RunOK id (fun _ => softNil) rp) (hq : RunOK id (fun _ => softNil) rq)
    (hr : RunOK id (fun _ => softNil) rr)
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre (CGoalL.next laz th) g softNil)
    (e : sixNextForkC cod rp rq rr p laz th region g = some (nex, g')) :
    OPost (CGoalL.next laz th) g g' nex softNil softNil := by
  unfold sixNextForkC at e
  obtain ⟨rc, ga, e0, e⟩ := bind_some e
  obtain ⟨⟨p0, p1⟩, g3, e1, e⟩ := bind_some e
  obtain ⟨rid, g4, e4, e⟩ := bind_some e
  obtain ⟨c1, g4', ec1, e⟩ := bind_some e
  rw [getCond_eq ec1] at e
  obtain ⟨nex1, g5, e5, e⟩ := bind_some e
  obtain ⟨c2, g5', ec2, e⟩ := bind_some e
  rw [getCond_eq ec2] at e
  obtain ⟨nex0, g6, e6, e⟩ := bind_some e
  obtain ⟨⟨lz0, yes, nuh⟩, g7, e7, e⟩ := bind_some e
  obtain ⟨lz1, g8, e8, e⟩ := bind_some e
  obtain ⟨hpf, hg8⟩ := liftO_eq e8
  rw [hg8] at e
  obtain ⟨o, g9, e9, e⟩ := bind_some e
  obtain ⟨lz2, g10, e10, e⟩ := bind_some e
  obtain ⟨nexC, g11, e11, e⟩ := bind_some e
  have P := (rg_sixFork h pre e0 e1 e4 (fun R P => hr _ _ _ _ _ e5 R P) (fun R P => hq _ _ _ _ _ e6 R P) e7).1
  obtain ⟨O7, Jy, Jn, Lx⟩ := P.o pre
  exact o_sixForkTail h O7 Jy Jn (Lx.sub (labs_sub fun hq' => pastFork_lab hpf hq')) e9
    ((qm_lazyShut _ _).q _ _ _ e10) (fun _ => rfl) (lazyShut_lab e10) (fun R P => hp _ _ _ _ _ e11 R P) e

/-- **`%6` for `%next`, the simple arm over `CM`** (`sixNextSimpleC`). -/
theorem post_sixSimpleC {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)} {p : Nomm}
    {laz : Lazy S} {th : Jmp} {region : List Nat} (hp : RunOK id (fun _ => softNil) rp) (hq : RunOK id (fun _ => softNil) rq)
    (hr : RunOK id (fun _ => softNil) rr)
    {g g' : Comp.Gen Map} {nex : NextL S} (h : RG g) (pre : RunPre (CGoalL.next laz th) g softNil)
    (e : sixNextSimpleC cod rp rq rr p laz th region g = some (nex, g')) :
    OPost (CGoalL.next laz th) g g' nex softNil softNil := by
  unfold sixNextSimpleC at e
  obtain ⟨o0, g1, e1, e⟩ := bind_some e
  obtain ⟨o1, g2, e2, e⟩ := bind_some e
  obtain ⟨⟨s0, s1⟩, g3, e3, e⟩ := bind_some e
  obtain ⟨rid, g4, e4, e⟩ := bind_some e
  obtain ⟨c1, g4', ec1, e⟩ := bind_some e
  rw [getCond_eq ec1] at e
  obtain ⟨nex1, g5, e5, e⟩ := bind_some e
  obtain ⟨c2, g5', ec2, e⟩ := bind_some e
  rw [getCond_eq ec2] at e
  obtain ⟨nex0, g6, e6, e⟩ := bind_some e
  obtain ⟨⟨lz0, yes, nuh⟩, g7, e7, e⟩ := bind_some e
  obtain ⟨lz1, g8, e8, e⟩ := bind_some e
  obtain ⟨hpf, hg8⟩ := liftO_eq e8
  rw [hg8] at e
  obtain ⟨nexC, g8, e11, e⟩ := bind_some e
  have P := (rg_sixSimple h pre e1 e2 e3 e4 (fun R P => hr _ _ _ _ _ e5 R P) (fun R P => hq _ _ _ _ _ e6 R P) e7).1
  obtain ⟨O7, Jy, Jn, Lx⟩ := P.o pre
  have L1 := Lx.sub (labs_sub fun hq' => pastFork_lab hpf hq')
  obtain ⟨PC, F8, G8⟩ := O7.sub h (fun R P => hp _ _ _ _ _ e11 R P) ⟨Jy, Jn⟩
  split at e
  · exact post_copyL PC.st PC.j PC.lz (L1.grow G8 F8.bo) e
  · obtain ⟨o, g9, e9, e⟩ := bind_some e
    obtain ⟨lz2, g10, e10, e⟩ := bind_some e
    exact o_hopShutCopy PC.st PC.j PC.lz (L1.grow G8 F8.bo) e9 ((qm_lazyShut _ _).q _ _ _ e10) (fun _ => rfl) (lazyShut_lab e10) e

/-- `+kerf`'s hop is the start's `bo`. -/
theorem kerf_out {nex : NextL S} {g g' : Comp.Gen Map} {x : Nat × Nat} (e : (kerf nex : CM Map (Nat × Nat)) g = some (x, g')) :
    x.1 = g.bo := by
  unfold kerf at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨r, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact (emit_lab e1).1

/-- **`%6` for `%next` over `CM`, the fuel loop** (`sixNextLC`): `+leap`'s rest and `copyAll`,
`+kerf`, the two arms. -/
theorem post_sixNextLC {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)} {p q r : Nomm}
    (hp : RunOK id (fun _ => softNil) rp) (hq : RunOK id (fun _ => softNil) rq)
    (hr : RunOK id (fun _ => softNil) rr) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) {g g' : Comp.Gen Map} {nex : NextL S}, RG g →
      RunPre (CGoalL.next laz th) g softNil → sixNextLC cod rp rq rr p q r fuel laz th region g = some (nex, g') →
      OPost (CGoalL.next laz th) g g' nex softNil softNil
  | 0, laz, th, region, g, g', nex, h, pre, e => by simp [sixNextLC] at e
  | fuel + 1, laz, th, region, g, g', nex, h, pre, e => by
    rw [sixNextLC] at e
    rcases hl : leap laz q r with _ | _ | ⟨rest, bys⟩
    · rw [hl] at e; cases e
    · rw [hl] at e
      dsimp only at e
      split at e
      · split at e
        · obtain ⟨⟨out, pro⟩, g1, e1, e⟩ := bind_some e
          have ho := kerf_out e1
          obtain ⟨O1, ⟨F1, -⟩, J1⟩ := (OSt.start (goal := CGoalL.next laz th) h pre).trip (π := id)
            (hr_kerf (T := OT g (CGoalL.next laz th)) (A := GEnt (CGoalL.next laz th)) ⟨laz, th⟩) ⟨pre.fit.1, Or.inl (Or.inl rfl)⟩ e1
          exact (O1.sub h (fun R P => (post_sixNextLC hp hq hr fuel _ _ region R P e).post)
            ⟨oJ_new J1 (Nat.le_of_eq ho.symm), oLz_ofSure _⟩).1
        · exact post_sixForkC hp hq hr h pre e
      · exact post_sixSimpleC hp hq hr h pre e
    · rw [hl] at e
      obtain ⟨n1, g1, e1, e⟩ := bind_some e
      have hs : ∀ {Q : Nat → Prop}, (∀ e ∈ entries laz, Q e.1) → (∀ e ∈ entries rest, Q e.1) ∧ ∀ b ∈ bys, ∀ e ∈ entries b, Q e.1 :=
        fun hq' => leap_lab hl hq'
      obtain ⟨P1, F1, G1⟩ := (OSt.start h pre).sub h (fun R P => (post_sixNextLC hp hq hr fuel rest th region R P e1).post)
        ⟨oJ_goal pre, oLz_goal pre (labs_sub fun hq' => (hs hq').1)⟩
      exact post_copyAll bys P1 (fun b hb => (oLz_goal pre (labs_sub fun hq' => (hs hq').2 b hb)).grow G1 F1.bo) e

/-- A run hypothesis at a state with the same `Gen` (a `getCond` between). -/
theorem runPost_congr {goal : CGoalL S} {a b c : Comp.Gen Map} {nex : NextL S} {sm sm' : Map SoftCall} (hab : a = b)
    (H : RG a → RunPre goal a sm → RunPost goal a c nex sm sm') : RG b → RunPre goal b sm → RunPost goal b c nex sm sm' := by
  subst hab; exact H

/-- **`%6` for `%next`, the forking arm over `CMS`** (`sixNextForkCS`). -/
theorem post_sixForkCS {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)} {p : Nomm}
    {laz : Lazy S} {th : Jmp} {region : List Nat} (hp : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rp)
    (hq : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rq) (hr : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rr)
    {s s' : GenSf Map} {nex : NextL S} (h : RG s.g) (pre : RunPre (CGoalL.next laz th) s.g s.soft)
    (e : sixNextForkCS cod rp rq rr p laz th region s = some (nex, s')) :
    OPost (CGoalL.next laz th) s.g s'.g nex s.soft s'.soft := by
  unfold sixNextForkCS at e
  obtain ⟨rc, sa, e0, e⟩ := sbind_some e
  obtain ⟨⟨p0, p1⟩, s3, e1, e⟩ := sbind_some e
  obtain ⟨rid, s4, e4, e⟩ := sbind_some e
  obtain ⟨c1, s4', ec1, e⟩ := sbind_some e
  obtain ⟨nex1, s5, e5, e⟩ := sbind_some e
  obtain ⟨c2, s5', ec2, e⟩ := sbind_some e
  obtain ⟨nex0, s6, e6, e⟩ := sbind_some e
  obtain ⟨⟨lz0, yes, nuh⟩, s7, e7, e⟩ := sbind_some e
  obtain ⟨lz1, s8, e8, e⟩ := sbind_some e
  obtain ⟨o, s9, e9, e⟩ := sbind_some e
  obtain ⟨lz2, s10, e10, e⟩ := sbind_some e
  obtain ⟨nexC, s11, e11, e⟩ := sbind_some e
  obtain ⟨hpf, hg8⟩ := liftO_eq (liftS_run e8).1
  have l9 := (liftS_run e9).1
  rw [hg8] at l9
  have P := rg_sixFork h pre (liftS_run e0).1 (liftS_run e1).1 (liftS_run e4).1
    (runPost_congr (getCond_eq (liftS_run ec1).1) (hr.at e5 (by
      rw [(liftS_run ec1).2, (liftS_run e4).2, (liftS_run e1).2, (liftS_run e0).2])))
    (runPost_congr (getCond_eq (liftS_run ec2).1) (hq.at e6 (liftS_run ec2).2)) (liftS_run e7).1
  obtain ⟨O7, Jy, Jn, Lx⟩ := P.1.o pre
  rw [(liftS_run e).2]
  exact o_sixForkTail h O7 Jy Jn (Lx.sub (labs_sub fun hq' => pastFork_lab hpf hq')) l9
    ((qs_lazyShutS _ _).q _ _ _ e10) (fun k => by
      rw [softAs_step (fun M0 => Compiler.kcs_lazyShutS (keptAsk_softAs M0) _ _) e10 k, (liftS_run e9).2,
        (liftS_run e8).2, (liftS_run e7).2])
    (lazyShutS_lab e10) (hp.at e11 rfl) (liftS_run e).1

/-- **`%6` for `%next`, the simple arm over `CMS`** (`sixNextSimpleCS`). -/
theorem post_sixSimpleCS {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)} {p : Nomm}
    {laz : Lazy S} {th : Jmp} {region : List Nat} (hp : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rp)
    (hq : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rq) (hr : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rr)
    {s s' : GenSf Map} {nex : NextL S} (h : RG s.g) (pre : RunPre (CGoalL.next laz th) s.g s.soft)
    (e : sixNextSimpleCS cod rp rq rr p laz th region s = some (nex, s')) :
    OPost (CGoalL.next laz th) s.g s'.g nex s.soft s'.soft := by
  unfold sixNextSimpleCS at e
  obtain ⟨o0, s1, e1, e⟩ := sbind_some e
  obtain ⟨o1, s2, e2, e⟩ := sbind_some e
  obtain ⟨⟨s0', s1'⟩, s3, e3, e⟩ := sbind_some e
  obtain ⟨rid, s4, e4, e⟩ := sbind_some e
  obtain ⟨c1, s4', ec1, e⟩ := sbind_some e
  obtain ⟨nex1, s5, e5, e⟩ := sbind_some e
  obtain ⟨c2, s5', ec2, e⟩ := sbind_some e
  obtain ⟨nex0, s6, e6, e⟩ := sbind_some e
  obtain ⟨⟨lz0, yes, nuh⟩, s7, e7, e⟩ := sbind_some e
  obtain ⟨lz1, s8, e8, e⟩ := sbind_some e
  obtain ⟨nexC, s9, e11, e⟩ := sbind_some e
  obtain ⟨hpf, hg8⟩ := liftO_eq (liftS_run e8).1
  have P := rg_sixSimple h pre (liftS_run e1).1 (liftS_run e2).1 (liftS_run e3).1 (liftS_run e4).1
    (runPost_congr (getCond_eq (liftS_run ec1).1) (hr.at e5 (by
      rw [(liftS_run ec1).2, (liftS_run e4).2, (liftS_run e3).2, (liftS_run e2).2, (liftS_run e1).2])))
    (runPost_congr (getCond_eq (liftS_run ec2).1) (hq.at e6 (liftS_run ec2).2)) (liftS_run e7).1
  obtain ⟨O7, Jy, Jn, Lx⟩ := P.1.o pre
  have L1 := Lx.sub (labs_sub fun hq' => pastFork_lab hpf hq')
  obtain ⟨PC, F8, G8⟩ := O7.sub h (runPost_congr hg8 (hp.at e11 (by rw [(liftS_run e8).2, (liftS_run e7).2])))
    ⟨Jy, Jn⟩
  unfold withSoft at e
  dsimp only at e
  split at e
  · rw [(liftS_run e).2]; exact post_copyL PC.st PC.j PC.lz (L1.grow G8 F8.bo) (liftS_run e).1
  · obtain ⟨o, s10, e9, e⟩ := sbind_some e
    obtain ⟨lz2, s11, e10, e⟩ := sbind_some e
    rw [(liftS_run e).2]
    exact o_hopShutCopy PC.st PC.j PC.lz (L1.grow G8 F8.bo) (liftS_run e9).1 ((qs_lazyShutS _ _).q _ _ _ e10)
      (fun k => by rw [softAs_step (fun M0 => Compiler.kcs_lazyShutS (keptAsk_softAs M0) _ _) e10 k, (liftS_run e9).2])
      (lazyShutS_lab e10) (liftS_run e).1

theorem kerfS_out {nex : NextL S} {s s' : GenSf Map} {x : Nat × Nat} (e : (kerfS nex : CMS Map (Nat × Nat)) s = some (x, s')) :
    x.1 = s.g.bo := by
  unfold kerfS at e
  obtain ⟨o, s1, e1, e⟩ := sbind_some e
  obtain ⟨r, s2, e2, e⟩ := sbind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact (emit_lab (liftS_run e1).1).1

/-- **`%6` for `%next` over `CMS`, the fuel loop** (`sixNextLCS`). -/
theorem post_sixNextLCS {cod : Bell → Option Bool} {snd : Nomm → NeedOrd → Bool}
    {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)} {p q r : Nomm}
    (hp : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rp) (hq : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rq)
    (hr : RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) rr) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) {s s' : GenSf Map} {nex : NextL S}, RG s.g →
      RunPre (CGoalL.next laz th) s.g s.soft → sixNextLCS cod snd rp rq rr p q r fuel laz th region s = some (nex, s') →
      OPost (CGoalL.next laz th) s.g s'.g nex s.soft s'.soft
  | 0, laz, th, region, s, s', nex, h, pre, e => by simp [sixNextLCS] at e
  | fuel + 1, laz, th, region, s, s', nex, h, pre, e => by
    rw [sixNextLCS] at e
    rcases hl : leap laz q r with _ | _ | ⟨rest, bys⟩
    · rw [hl] at e; cases e
    · rw [hl] at e
      dsimp only at e
      split at e
      · unfold withSoft at e
        dsimp only at e
        split at e
        · obtain ⟨⟨out, pro⟩, s1, e1, e⟩ := sbind_some e
          have ho := kerfS_out e1
          obtain ⟨O1, ⟨F1, -⟩, J1⟩ := (OSt.start (goal := CGoalL.next laz th) h pre).trip (π := fun s : GenSf Map => s.g)
            (hr_kerfS (T := OT s.g (CGoalL.next laz th)) (A := GEnt (CGoalL.next laz th)) ⟨laz, th⟩)
            ⟨pre.fit.1, Or.inl (Or.inl rfl)⟩ e1
          obtain ⟨O1', -⟩ := OSt.ask (fun M0 => Compiler.kcs_kerfS (keptAsk_softAs M0) _) e1 O1
          exact (O1'.sub h (fun R P => (post_sixNextLCS hp hq hr fuel _ _ region R P e).post)
            ⟨oJ_new J1 (Nat.le_of_eq ho.symm), oLz_ofSure _⟩).1
        · exact post_sixForkCS hp hq hr h pre e
      · exact post_sixSimpleCS hp hq hr h pre e
    · rw [hl] at e
      obtain ⟨n1, s1, e1, e⟩ := sbind_some e
      have hs : ∀ {Q : Nat → Prop}, (∀ e ∈ entries laz, Q e.1) → (∀ e ∈ entries rest, Q e.1) ∧ ∀ b ∈ bys, ∀ e ∈ entries b, Q e.1 :=
        fun hq' => leap_lab hl hq'
      obtain ⟨P1, F1, G1⟩ := (OSt.start h pre).sub h (fun R P => (post_sixNextLCS hp hq hr fuel rest th region R P e1).post)
        ⟨oJ_goal pre, oLz_goal pre (labs_sub fun hq' => (hs hq').1)⟩
      rw [(liftS_run e).2]
      exact post_copyAll bys P1 (fun b hb => (oLz_goal pre (labs_sub fun hq' => (hs hq').2 b hb)).grow G1 F1.bo) (liftS_run e).1

#check @liftS_run
#check @OSt.emit
#check @o_hopShutCopy
#check @o_sixForkTail
#check @SixPost.o
#check @post_copyAll
#check @post_sixForkC
#check @post_sixSimpleC
#check @post_sixNextLC
#check @post_sixForkCS
#check @post_sixSimpleCS
#check @post_sixNextLCS

end Raw
end SkaModel
end Formalization
