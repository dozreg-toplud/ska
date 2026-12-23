import lemmas.RunS.RunSoftAsk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The invariant `AllOK` behind a `%mov` put in front of the body of the block of a bond

(Track RN1, twenty-ninth run, Fable 5.2, 2026-12-17.)

`+coerce-lazy` at a soft label puts its moves in front of the body of the block of the bond of the call that the
label names (`sureLoopS` of `CoerceLazy.lean`: `addOps blk [Pole.mov r d]` at a `%both r` of `ned-final` against
a `%this d` or `%both d` of the need of the entry).  `softRecord` never does that.

`allOK_bondFront`: the op `Pole.mov r d` in front of the body of the block of the bond of the open call `e` at
`o` keeps `AllOK`.  The side conditions are hypotheses:

* `r` and `d` are below `re-gen`; `d` is no proxy;
* `d` is in the need of no recorded request of any open call; `r` is in the need of no recorded request of `e`;
  `d` is not the source (seen through `cond.gen`) of a recorded request of `e`;
* `d` is named nowhere behind the call: by no block reached from `e.out`, and of an open call whose bond is
  reached from `e.out` it is no source of a recorded request, no register of the callee's need and not `pro`;
  it is no register of the terminator of the epilogue of `e` (kind 2);
* for every other open call `e2` (no tail call, a recorded request) from whose `out` the block `o` is reached:
  `r` (seen through `cond.gen`) and `d` are in `FailD` of `e2`.

Executed by the finish track at its states (rows `kBondFrontMov`, `kBondFrontDstFree`, read only by this
track). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The state with the ops `ops` in front of the body of the block `bO` at `o`. -/
def fronted (s : GenSf TM) (o : Nat) (bO : Blob) (ops : List Pole) : GenSf TM :=
  ⟨{ s.g with blocks := HoonMap.put s.g.blocks o ⟨bO.par, ops ++ bO.body, bO.fin⟩ }, s.soft, s.sofp⟩

/-- What `+add-ops` gives on a state that emits code. -/
theorem addOps_fronted {s s' : GenSf TM} {o : Nat} {ops : List Pole} (hd : s.g.drop = false)
    (h : liftS (addOps o ops) s = some ((), s')) :
    ∃ bO, HoonMap.get s.g.blocks o = some bO ∧ s' = fronted s o bO ops := by
  obtain ⟨g1, h1, rfl⟩ := liftS_some h
  unfold addOps at h1
  rw [if_neg (by rw [hd]; exact Bool.false_ne_true)] at h1
  cases hb : HoonMap.get s.g.blocks o with
  | none => rw [hb] at h1; cases h1
  | some bO =>
    rw [hb] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h1
    exact ⟨bO, rfl, by rw [← h1]; rfl⟩

section front

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {e : SoftCall} {bO : Blob} {r d : Nat}

theorem fronted_blk (s : GenSf TM) (o : Nat) (bO : Blob) (ops : List Pole) (x : Nat) :
    HoonMap.get (fronted s o bO ops).g.blocks x =
      if x = o then some ⟨bO.par, ops ++ bO.body, bO.fin⟩ else HoonMap.get s.g.blocks x :=
  HoonMap.get_put _ _ _ _

theorem fronted_prep (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) :
    Prep (fun x => if x = o then ops else []) s.g (fronted s o bO ops).g := by
  refine ⟨fun x => ?_, rfl, Nat.le_refl _⟩
  rw [fronted_blk]
  by_cases hx : x = o
  · subst hx; rw [if_pos rfl, hbO, if_pos rfl]; rfl
  · rw [if_neg hx, if_neg hx]
    cases HoonMap.get s.g.blocks x <;> rfl

/-- A block of the open code behind is the block of the bond with the ops in front, or an old block. -/
theorem fronted_unp (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) {x : Nat} {b : Blob}
    (h : HoonMap.get (unpM (fronted s o bO ops).g) x = some b) :
    (x = o ∧ b = ⟨(renBlob (unproxy s.g.cond) bO).par,
        ops.map (renPole (unproxy s.g.cond)) ++ (renBlob (unproxy s.g.cond) bO).body,
        (renBlob (unproxy s.g.cond) bO).fin⟩ ∧ HoonMap.get (unpM s.g) o = some (renBlob (unproxy s.g.cond) bO)) ∨
      (x ≠ o ∧ HoonMap.get (unpM s.g) x = some b) := by
  rw [get_unpM, fronted_blk] at h
  by_cases hx : x = o
  · rw [if_pos hx] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine Or.inl ⟨hx, ?_, by rw [get_unpM, hbO]; rfl⟩
    rw [← h]
    show renBlob (unproxy s.g.cond) _ = _
    simp only [renBlob, List.map_append]
  · rw [if_neg hx] at h
    exact Or.inr ⟨hx, by rw [get_unpM]; exact h⟩

theorem fronted_fin (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) {x : Nat} {b' : Blob}
    (h : HoonMap.get (unpM (fronted s o bO ops).g) x = some b') :
    ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin := by
  rcases fronted_unp hbO ops h with ⟨rfl, rfl, h0⟩ | ⟨_, h0⟩
  · exact ⟨_, h0, rfl⟩
  · exact ⟨b', h0, rfl⟩

theorem fronted_reach (hbO : HoonMap.get s.g.blocks o = some bO) (ops : List Pole) {a x : Nat}
    (h : Reach (fronted s o bO ops) a x) : Reach s a x :=
  Reach.frame (s := s) (s' := fronted s o bO ops) (fun _ _ hb => fronted_fin hbO ops hb)
    (fun _ c hc => ⟨c, hc, rfl, rfl⟩) h

theorem ownL_plain_ne {o : Nat} {e : SoftCall} (h : (ownL o e).Nodup) : e.plain ≠ o := by
  intro hp
  have h1 : (e.head :: o :: e.last :: e.plain :: epiOf e).Nodup := h
  obtain ⟨_, h2⟩ := List.nodup_cons.1 h1
  obtain ⟨h3, _⟩ := List.nodup_cons.1 h2
  exact h3 (by rw [← hp]; simp)

/-- `FailD` against the body with the move in front, of a register that is not its destination. -/
theorem failD_front {e2 : SoftCall} {B : List Pole} {x : Nat} (h : FailD s e2 B x)
    (hx : x ≠ unproxy s.g.cond d) :
    FailD (fronted s o bO [Pole.mov r d]) e2 (renPole (unproxy s.g.cond) (Pole.mov r d) :: B) x := by
  refine ⟨h.1, h.2.1, fun hm => ?_⟩
  rw [show (renPole (unproxy s.g.cond) (Pole.mov r d) :: B).filterMap Opt.aliasDst =
    unproxy s.g.cond d :: B.filterMap Opt.aliasDst from rfl] at hm
  rcases List.mem_cons.1 hm with h1 | h1
  · exact hx h1
  · exact h.2.2 h1

/-- The registers of the needs of the tries are registers of the needs of the recorded requests. -/
theorem tries_regs {e : SoftCall} {axs : List (Nat × Nat)} {g0 g1 : Gen TM} {opsC : List Pole}
    {topsC : List (Nat × Nat × Need)}
    (hcut : softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 = some ((opsC, topsC), g1)) :
    ∀ t ∈ softTriesP topsC, ∀ x ∈ flattenNeed t.2.2, ∃ q ∈ e.req, x ∈ flattenNeed q.2.1 := by
  intro t ht x hx
  obtain ⟨t0, ht0, _, hsub⟩ := softTriesP_cls topsC t ht
  obtain ⟨_, _, _, htop⟩ := softCutsM_cls (fun _ => True) g0.re (fun y => ∃ q ∈ e.req, y ∈ flattenNeed q.2.1)
    axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 g1 opsC topsC hcut (Nat.le_refl _)
    (fun q hq => ⟨trivial, fun y hy => ⟨q, List.mem_reverse.1 hq, hy⟩⟩) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h)
  exact (htop t0 ht0).2 x (hsub x hx)

set_option maxHeartbeats 800000 in
/-- **A `%mov` in front of the body of the block of a bond keeps the invariant.** -/
theorem allOK_bondFront (hA : AllOK need s) (he : HoonMap.get s.soft o = some e)
    (hbO : HoonMap.get s.g.blocks o = some bO) (hr : r < s.g.re) (hd : d < s.g.re)
    (hdc : HoonMap.get s.g.cond d = none)
    (hdn : ∀ x e', HoonMap.get s.soft x = some e' → ∀ q ∈ e'.req, d ∉ flattenNeed q.2.1)
    (hrn : ∀ q ∈ e.req, r ∉ flattenNeed q.2.1)
    (hds : ∀ q ∈ e.req, unproxy s.g.cond q.1 ≠ d)
    (hbeh : ∀ x b, Reach s e.out x → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, d ∉ Opt.poleRegs p) ∧ d ∉ Opt.finRegs b.fin)
    (hhk : ∀ x e', Reach s e.out x → HoonMap.get s.soft x = some e' →
      (∀ q ∈ e'.req, unproxy s.g.cond q.1 ≠ d) ∧ d ∉ flattenNeed e'.ned ∧ (e'.kin = 0 → e'.pro ≠ d))
    (hepi : ∀ ep body epi, e.aux = some (ep, body) → HoonMap.get s.g.blocks ep = some epi →
      d ∉ epiNames (renBlob (unproxy s.g.cond) epi))
    (hX : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o → e2.kin ≠ 1 → e2.req ≠ [] →
      ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 → Reach s e2.out o →
        FailD s e2 (bO2.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond r) ∧
        FailD s e2 (bO2.body.map (renPole (unproxy s.g.cond))) d) :
    AllOK need (fronted s o bO [Pole.mov r d]) := by
  have hud : unproxy s.g.cond d = d := by unfold unproxy; rw [hdc]
  have hok' : StOK (fronted s o bO [Pole.mov r d]) :=
    StOK_prep hA.ok (fronted_prep hbO _) (fun x p hp y hy => by
      by_cases hx : x = o
      · rw [if_pos hx] at hp
        rw [List.mem_singleton] at hp
        subst hp
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hr
        · exact hd
      · rw [if_neg hx] at hp; cases hp)
      (NoPl.of_bond hA.ok (fun x hx => by
        by_cases hxo : x = o
        · rw [hxo, he]; rfl
        · exact absurd (if_neg hxo) hx) (fun x _ _ q hq => by
        by_cases hxo : x = o
        · rw [if_pos hxo] at hq; cases List.mem_singleton.1 hq; rfl
        · rw [if_neg hxo] at hq; cases hq))
  have hreach := fun (a x : Nat) (h : Reach (fronted s o bO [Pole.mov r d]) a x) => fronted_reach hbO _ h
  -- a block of the code behind that is not at `o` is an old block
  have hold : ∀ x b, x ≠ o → HoonMap.get (fronted s o bO [Pole.mov r d]).g.blocks x = some b →
      HoonMap.get s.g.blocks x = some b := by
    intro x b hx hb
    rw [fronted_blk, if_neg hx] at hb; exact hb
  have hnew : ∀ b, HoonMap.get (fronted s o bO [Pole.mov r d]).g.blocks o = some b →
      b = ⟨bO.par, Pole.mov r d :: bO.body, bO.fin⟩ := by
    intro b hb
    rw [fronted_blk, if_pos rfl] at hb; exact (Option.some.inj hb).symm
  -- the labels of another call are not `o`
  have hapart : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o → ∀ x ∈ ownL o2 e2, x ≠ o := by
    intro o2 e2 h2 hne x hx hxo
    exact hA.ex.disj o2 e2 o e h2 he hne x hx (by rw [hxo]; simp [ownL])
  have hplain : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → e2.plain ≠ o := by
    intro o2 e2 h2
    by_cases h2o : o2 = o
    · rw [← h2o]; exact ownL_plain_ne (hA.ex.nodup o2 e2 h2)
    · exact hapart o2 e2 h2 h2o _ (by simp [ownL])
  have hjmp : ∀ x b, HoonMap.get (unpM (fronted s o bO [Pole.mov r d]).g) x = some b →
      ∃ b0, HoonMap.get (unpM s.g) x = some b0 ∧ b.fin = b0.fin := fun x b hb => fronted_fin hbO _ hb
  -- the registers of a block of the code behind, against the registers of the old block there
  have hregs : ∀ x b, HoonMap.get (unpM (fronted s o bO [Pole.mov r d]).g) x = some b →
      ∃ b0, HoonMap.get (unpM s.g) x = some b0 ∧ b.fin = b0.fin ∧
        ∀ p ∈ b.body, p ∈ b0.body ∨ (x = o ∧ p = Pole.mov (unproxy s.g.cond r) (unproxy s.g.cond d)) := by
    intro x b hb
    rcases fronted_unp hbO _ hb with ⟨rfl, rfl, h0⟩ | ⟨_, h0⟩
    · refine ⟨_, h0, rfl, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · rw [List.map_singleton, List.mem_singleton] at hp
        exact Or.inr ⟨rfl, hp⟩
      · exact Or.inl hp
    · exact ⟨b, h0, rfl, fun p hp => Or.inl hp⟩
  -- (LIVE) of a call behind the move
  have live : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → e2.kin ≠ 1 → e2.req ≠ [] →
      (∀ x, Reach s e2.out x → x ≠ o2) →
      ∀ bO2, HoonMap.get (fronted s o bO [Pole.mov r d]).g.blocks o2 = some bO2 →
      ∀ bO0, HoonMap.get s.g.blocks o2 = some bO0 →
      ∀ x b, Reach s e2.out x → HoonMap.get (unpM (fronted s o bO [Pole.mov r d]).g) x = some b →
      (∀ b0, HoonMap.get (unpM s.g) x = some b0 →
        (∀ p ∈ b0.body, ∀ y ∈ Opt.poleRegs p, FailD s e2 (bO0.body.map (renPole (unproxy s.g.cond))) y) ∧
        ∀ y ∈ Opt.finRegs b0.fin, FailD s e2 (bO0.body.map (renPole (unproxy s.g.cond))) y) →
      (∀ p ∈ b.body, ∀ y ∈ Opt.poleRegs p,
        FailD (fronted s o bO [Pole.mov r d]) e2 (bO2.body.map (renPole (unproxy s.g.cond))) y) ∧
      ∀ y ∈ Opt.finRegs b.fin,
        FailD (fronted s o bO [Pole.mov r d]) e2 (bO2.body.map (renPole (unproxy s.g.cond))) y := by
    intro o2 e2 h2 hk hrq hno bO2 hb2 bO0 hb0 x b hR hb H
    obtain ⟨b0, hb0', ef, hbody⟩ := hregs x b hb
    obtain ⟨H1, H2⟩ := H b0 hb0'
    by_cases h2o : o2 = o
    · subst h2o
      rw [he] at h2; cases h2
      rw [hbO] at hb0; cases hb0
      rw [hnew bO2 hb2]
      obtain ⟨d1, d2⟩ := hbeh x b0 hR hb0'
      have hxo : x ≠ o2 := hno x hR
      refine ⟨fun p hp y hy => ?_, fun y hy => ?_⟩
      · rcases hbody p hp with hp0 | ⟨hxo', _⟩
        · exact failD_front (H1 p hp0 y hy) (by rw [hud]; rintro rfl; exact d1 p hp0 hy)
        · exact absurd hxo' hxo
      · rw [ef] at hy
        exact failD_front (H2 y hy) (by rw [hud]; rintro rfl; exact d2 hy)
    · rw [hold o2 bO2 h2o hb2] at hb0; cases hb0
      refine ⟨fun p hp y hy => ?_, fun y hy => ?_⟩
      · rcases hbody p hp with hp0 | ⟨rfl, rfl⟩
        · exact H1 p hp0 y hy
        · obtain ⟨f1, f2⟩ := hX o2 e2 h2 h2o hk hrq bO2 (hold o2 bO2 h2o hb2) hR
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact f1
          · rw [hud]; exact f2
      · rw [ef] at hy; exact H2 y hy
  -- the hooks of a call behind the move
  have hooks : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
      ∀ bO2, HoonMap.get (fronted s o bO [Pole.mov r d]).g.blocks o2 = some bO2 →
      ∀ bO0, HoonMap.get s.g.blocks o2 = some bO0 →
      ∀ x e', Reach s e2.out x → HoonMap.get s.soft x = some e' →
      ((∀ q ∈ e'.req, FailD s e2 (bO0.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q.1)) ∧
        (∀ y ∈ flattenNeed e'.ned, FailD s e2 (bO0.body.map (renPole (unproxy s.g.cond))) y) ∧
        (e'.kin = 0 → FailD s e2 (bO0.body.map (renPole (unproxy s.g.cond))) e'.pro)) →
      (∀ q ∈ e'.req, FailD (fronted s o bO [Pole.mov r d]) e2 (bO2.body.map (renPole (unproxy s.g.cond)))
          (unproxy s.g.cond q.1)) ∧
        (∀ y ∈ flattenNeed e'.ned,
          FailD (fronted s o bO [Pole.mov r d]) e2 (bO2.body.map (renPole (unproxy s.g.cond))) y) ∧
        (e'.kin = 0 → FailD (fronted s o bO [Pole.mov r d]) e2 (bO2.body.map (renPole (unproxy s.g.cond))) e'.pro) := by
    intro o2 e2 h2 bO2 hb2 bO0 hb0 x e' hR he' H
    by_cases h2o : o2 = o
    · subst h2o
      rw [he] at h2; cases h2
      rw [hbO] at hb0; cases hb0
      rw [hnew bO2 hb2]
      obtain ⟨k1, k2, k3⟩ := hhk x e' hR he'
      exact ⟨fun q hq => failD_front (H.1 q hq) (by rw [hud]; exact k1 q hq),
        fun y hy => failD_front (H.2.1 y hy) (by rw [hud]; rintro rfl; exact k2 hy),
        fun hk => failD_front (H.2.2 hk) (by rw [hud]; exact k3 hk)⟩
    · rw [hold o2 bO2 h2o hb2] at hb0; cases hb0
      exact H
  refine ⟨hok', fun o2 e2 h2 => ?_, ?_⟩
  · have h2' : HoonMap.get s.soft o2 = some e2 := h2
    have C := hA.call o2 e2 h2'
    refine ⟨⟨C.req.nprox, C.req.src, C.req.nodup⟩, C.kin, C.env, fun x b hb j hj hjl => ?_, C.nedNP, C.outL,
      fun hrq bO2 hb2 => ?_, fun axs opsC topsC g1 hax hcut hne => ?_, fun hk hrq => ?_, fun hk hrq => ?_⟩
    · obtain ⟨b0, hb0, ef⟩ := hjmp x b hb
      exact C.lastPred x b0 hb0 j (by rw [← ef]; exact hj) hjl
    · by_cases h2o : o2 = o
      · subst h2o
        rw [he] at h2'; cases h2'
        rw [hnew bO2 hb2]
        obtain ⟨c1, c2, c3⟩ := C.bond hrq bO hbO
        refine ⟨fun p hp => ?_, fun q hq y hy hm => ?_, fun q hq hm => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact c1 p hp
        · have hm' : y ∈ unproxy s.g.cond d ::
              (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := hm
          rcases List.mem_cons.1 hm' with h1 | h1
          · rw [hud] at h1; subst h1; exact hdn _ _ he q hq hy
          · exact c2 q hq y hy h1
        · have hm' : unproxy s.g.cond q.1 ∈ unproxy s.g.cond d ::
              (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := hm
          rcases List.mem_cons.1 hm' with h1 | h1
          · rw [hud] at h1; exact hds q hq h1
          · exact c3 q hq h1
      · exact C.bond hrq bO2 (hold o2 bO2 h2o hb2)
    · obtain ⟨t1, t2, t3⟩ := hA.ex.tries o2 e2 h2' (fronted s o bO [Pole.mov r d]).g (fun _ _ => rfl)
        (Nat.le_refl _) axs opsC topsC g1 hax hcut hne
      refine ⟨fun bO2 hb2 p hp x hx t ht hxt => ?_, t2, t3⟩
      by_cases h2o : o2 = o
      · subst h2o
        rw [he] at h2'; cases h2'
        rw [hnew bO2 hb2] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · obtain ⟨q, hq, hxq⟩ := tries_regs hcut t ht x hxt
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hrn q hq hxq
          · exact hdn _ _ he q hq hxq
        · exact t1 bO hbO p hp x hx t ht hxt
      · exact t1 bO2 (hold o2 bO2 h2o hb2) p hp x hx t ht hxt
    · have K := C.k0 hk hrq
      have hpl : e2.plain ≠ o := hplain o2 e2 h2'
      obtain ⟨bO0, hb0⟩ := Option.isSome_iff_exists.1 (hA.ok.soft.key o2 e2 h2')
      refine ⟨?_, K.proNP, K.plainNB, fun x hx => K.aftN x (hreach _ _ hx), fun bO2 hb2 x b hx hb => ?_,
        fun bO2 hb2 x e' hx he' => ?_⟩
      · show HoonMap.get (fronted s o bO [Pole.mov r d]).g.blocks e2.plain = _
        rw [fronted_blk, if_neg hpl]; exact K.plain
      · exact live o2 e2 h2' (by rw [hk]; decide) hrq (fun x hx => (K.aftN x hx).2.2.2) bO2 hb2 bO0 hb0 x b
          (hreach _ _ hx) hb (fun b0 hb0' => K.live bO0 hb0 x b0 (hreach _ _ hx) hb0')
      · exact hooks o2 e2 h2' bO2 hb2 bO0 hb0 x e' (hreach _ _ hx) he' (K.hooks bO0 hb0 x e' (hreach _ _ hx) he')
    · obtain ⟨ep, body, K⟩ := C.k2 hk hrq
      have hpl : e2.plain ≠ o := hplain o2 e2 h2'
      have hep : ep ≠ o := by
        by_cases h2o : o2 = o
        · rw [← h2o]; exact K.epiN.2.2.2
        · exact hapart o2 e2 h2' h2o ep (List.mem_append.2 (Or.inr (mem_epiOf.2 ⟨hk, body, K.aux⟩)))
      obtain ⟨bO0, hb0⟩ := Option.isSome_iff_exists.1 (hA.ok.soft.key o2 e2 h2')
      obtain ⟨pla, hpla, fpla⟩ := K.plain
      refine ⟨ep, body, K.aux, ⟨pla, by rw [fronted_blk, if_neg hpl]; exact hpla, fpla⟩,
        fun epi hepi' bO2 hb2 y hy => ?_, K.epiN, K.epiNB,
        K.plainNB, fun x b hb j hj hjl => ?_, K.outP, fun x hx => K.aftN x (hreach _ _ hx),
        fun bO2 hb2 x b hx hne hb => ?_, fun bO2 hb2 x e' hx he' => ?_⟩
      · have hepi0 : HoonMap.get s.g.blocks ep = some epi := by
          have h := hepi'
          rw [fronted_blk, if_neg hep] at h
          exact h
        have hfin := K.epi epi hepi0
        by_cases h2o : o2 = o
        · subst h2o
          rw [he] at h2'; cases h2'
          rw [hbO] at hb0; cases hb0
          rw [hnew bO2 hb2]
          exact failD_front (hfin bO hbO y hy) (by rw [hud]; rintro rfl; exact hepi ep body epi K.aux hepi0 hy)
        · exact hfin bO2 (hold o2 bO2 h2o hb2) y hy
      · obtain ⟨b0, hb0', ef⟩ := hjmp x b hb
        exact K.plainPred x b0 hb0' j (by rw [← ef]; exact hj) hjl
      · exact live o2 e2 h2' (by rw [hk]; decide) hrq (fun x hx => (K.aftN x hx).2.2.2) bO2 hb2 bO0 hb0 x b
          (hreach _ _ hx) hb (fun b0 hb0' => K.live bO0 hb0 x b0 (hreach _ _ hx) hne hb0')
      · exact hooks o2 e2 h2' bO2 hb2 bO0 hb0 x e' (hreach _ _ hx) he' (K.hooks bO0 hb0 x e' (hreach _ _ hx) he')
  · have E := hA.ex
    refine ⟨E.nodup, E.disj, E.lt, fun o2 e2 h2 hk hrq bO2 hb2 x e' hx he' q hq y hy => ?_,
      fun o2 e2 h2 g0 hg0 hre0 axs opsC topsC g1 hax hcut hne => ?_,
      fun o2 e2 h2 y hy z bz hbz => ?_, E.nedOth⟩
    · have h2' : HoonMap.get s.soft o2 = some e2 := h2
      by_cases h2o : o2 = o
      · subst h2o
        rw [he] at h2'; cases h2'
        rw [hnew bO2 hb2]
        exact failD_front (E.reqLive _ _ he hk hrq bO hbO x e' (hreach _ _ hx) he' q hq y hy)
          (by rw [hud]; rintro rfl; exact hdn x e' he' q hq hy)
      · exact E.reqLive o2 e2 h2' hk hrq bO2 (hold o2 bO2 h2o hb2) x e' (hreach _ _ hx) he' q hq y hy
    · have h2' : HoonMap.get s.soft o2 = some e2 := h2
      obtain ⟨t1, t2, t3⟩ := E.tries o2 e2 h2' g0 hg0 hre0 axs opsC topsC g1 hax hcut hne
      refine ⟨fun bO2 hb2 p hp x hx t ht hxt => ?_, t2, t3⟩
      by_cases h2o : o2 = o
      · subst h2o
        rw [he] at h2'; cases h2'
        rw [hnew bO2 hb2] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · obtain ⟨q, hq, hxq⟩ := tries_regs hcut t ht x hxt
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hrn q hq hxq
          · exact hdn _ _ he q hq hxq
        · exact t1 bO hbO p hp x hx t ht hxt
      · exact t1 bO2 (hold o2 bO2 h2o hb2) p hp x hx t ht hxt
    · rw [fronted_blk] at hbz
      by_cases hz : z = o
      · rw [if_pos hz] at hbz
        cases hbz
        exact E.par o2 e2 h2 y hy o bO hbO
      · rw [if_neg hz] at hbz
        exact E.par o2 e2 h2 y hy z bz hbz

end front

end Formalization.SkaModel.RunSpec
