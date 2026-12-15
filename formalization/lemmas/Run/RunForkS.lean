import lemmas.Run.RunSixSL
import lemmas.Run.RunSixFork

/-! # The shape of the code of `[%6 p q r]` on the path of `+fork` (track RN1, 2026-12-11)

The produce side of the shape of the code (`Struct`, `RunStruct.lean`) for the path of the case `[%6 *]` of `$`
under `[%next laz then]` that calls `+fork` (Hoon lines 4214 to 4240; the model `sixNextForkCS`).

1. The blocks after `+fork` (`FBlk`, `ForkedL.cls`): an old block, one of the three blocks of `+fork-sure`, or
   one of the six blocks of a link.  From it, per block: where it jumps (`ForkedL.tgts`), what it names
   (`ForkedL.names`), that it defines and passes no proxy (`ForkedL.noprox`), what it defines (`ForkedL.defs`).
2. `ForkedL.struct`: the three blocks of `+fork-sure` are one segment, the blocks of the links lie beside it.  The
   registers that `+sect` will make parameters of the join are carried from here as requests at the join (`T`).
   `ForkedL.statOK`, `ForkedL.undef`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The blocks after `+fork` -/

/-- A register that a block defines or passes is below `re-gen`. -/
theorem passed_lt {s : GenSf TM} (hok : StOK s) {x : Nat} {b : Blob} (hb : HoonMap.get s.g.blocks x = some b) :
    ∀ r ∈ Opt.blockDefs b ++ (Opt.getJmps b.fin).flatMap Opt.jmpRegs, r < s.g.re := by
  intro r hr
  rcases List.mem_append.1 hr with h | h
  · exact hok.defs x b hb r (List.mem_append_right _ h)
  · obtain ⟨j, hj, hrj⟩ := List.mem_flatMap.1 h
    exact hok.uses x b hb r (List.mem_append_right _ (jmpRegs_finRegs hj r hrj))

/-- **What a block after `+fork` is**, at the label `x`: an old block of `s`; the copy `n0` or `n1` of the sure
part, which passes it to the join; the join; or, for a link, the hop at the block of the entry, the branch, a
kid, the join of the link, or the block that got the body and the end of the block of the entry (an old block,
or the hop of an earlier link at the same block). -/
def FBlk (s : GenSf TM) (laz : Lazy LS) (th : Jmp) (n0 n1 : Need) (L : List LinkD) (x : Nat) (b : Blob) : Prop :=
  (x < s.g.bo ∧ HoonMap.get s.g.blocks x = some b) ∨
  (x = s.g.bo ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, s.g.bo + 2⟩⟩) ∨
  (x = s.g.bo + 1 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, s.g.bo + 2⟩⟩) ∨
  (x = s.g.bo + 2 ∧ b = ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩) ∨
  ∃ d ∈ L,
    (x = d.ob ∧ b = ⟨[], [], Termin.hop ⟨[], d.oi1⟩⟩) ∨
    (x = d.oi1 ∧ b = ⟨[], [], Termin.brz d.p ⟨[], d.k0⟩ ⟨[], d.k1⟩⟩) ∨
    (x = d.k1 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩) ∨
    (x = d.k0 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩) ∨
    (x = d.barg ∧ b = ⟨flattenNeed d.ned, [], Termin.hop ⟨[], d.oi2⟩⟩) ∨
    (x = d.oi2 ∧ ∃ body fin, b = ⟨[], body, fin⟩ ∧
      (HoonMap.get s.g.blocks d.ob = some ⟨[], body, fin⟩ ∨
        (body = [] ∧ ∃ d' ∈ L, fin = Termin.hop ⟨[], d'.oi1⟩)))

section forkshape

variable {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM}
  {L : List LinkD}

/-- The labels and the registers of a link: the block of an entry of the goal's need, with its request; five
labels after the three blocks of `+fork-sure`; registers after the register forked on. -/
theorem ForkedL.link (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) {d : LinkD} (hd : d ∈ L) :
    d.ob < s.g.bo ∧ EntOf [laz] d.ob ∧ (⟨d.ob, ⟨d.ned, d.lok⟩, A 0⟩ : Req) ∈ entries (A 0) laz ∧
    (s.g.bo + 3 ≤ d.barg ∧ s.g.bo + 3 ≤ d.k0 ∧ s.g.bo + 3 ≤ d.k1 ∧ s.g.bo + 3 ≤ d.oi1 ∧ s.g.bo + 3 ≤ d.oi2) ∧
    ∀ r ∈ d.fresh, s.g.re + 1 ≤ r := by
  have hm : (⟨d.ob, ⟨d.ned, d.lok⟩, A 0⟩ : Req) ∈ entries (A 0) laz :=
    ((F.ents (A 0)).old.mem_iff).2 (List.mem_map.2 ⟨d, hd, rfl⟩)
  have hge := fun x hx => ((F.lab hd).2 x hx).1
  simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hge
  refine ⟨(F.lab hd).1.ob, ⟨laz, List.mem_singleton.2 rfl, _, hm, rfl⟩, hm, hge, fun r hr => ?_⟩
  have := (F.spun.regs d hd r hr).1
  have := F.re_lt
  omega

/-- **Every block after `+fork` is one of the eleven kinds.** -/
theorem ForkedL.cls (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) {x : Nat} {b : Blob}
    (hb : HoonMap.get gF.blocks x = some b) : FBlk s laz th n0 n1 L x b := by
  rw [F.spun.blocks] at hb
  refine all_applyLinksX (B := s.g.bo) (FBlk s laz th n0 n1 L) L gm.blocks F.spun.valid ?_ ?_ x b hb
  · intro d hd
    have hl := (F.lab hd).1
    refine ⟨hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)))
    · intro body fin h
      have hob := hl.ob
      have key : HoonMap.get s.g.blocks d.ob = some ⟨[], body, fin⟩ ∨
          (body = [] ∧ ∃ d' ∈ L, fin = Termin.hop ⟨[], d'.oi1⟩) := by
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨d', hd', h⟩
        · exact Or.inl h
        · omega
        · omega
        · omega
        · obtain ⟨_, _, _, ⟨g1, g2, g3, g4, g5⟩, _⟩ := F.link hd'
          rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · cases h; exact Or.inr ⟨rfl, d', hd', rfl⟩
          · omega
          · omega
          · omega
          · omega
          · omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, body, fin, rfl, key⟩))))⟩)))
  · intro o b hb
    rcases F.forked.cases hok hb with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨hlt, h0⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
    · exact Or.inl ⟨hlt, h0⟩

/-- **Where a block after `+fork` jumps**: an old block as before; a copy to the join; the join to the goal's
target; a block of a link to a block of a link or where the block of an entry jumped before. -/
theorem ForkedL.tgts (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) {x : Nat} {b : Blob}
    (hb : HoonMap.get gF.blocks x = some b) {t : Nat} (ht : t ∈ finTargets b.fin) :
    (x < s.g.bo ∧ HoonMap.get s.g.blocks x = some b) ∨ ((x = s.g.bo ∨ x = s.g.bo + 1) ∧ t = s.g.bo + 2) ∨
    (x = s.g.bo + 2 ∧ t = th.there) ∨
    ((x < s.g.bo ∨ s.g.bo + 3 ≤ x) ∧ (s.g.bo + 3 ≤ t ∨ (OldT s.g (EntOf [laz]) t ∧ t < s.g.bo))) := by
  rcases F.cls hok hb with ⟨hlt, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, hd, hk⟩
  · exact Or.inl ⟨hlt, h0⟩
  · exact Or.inr (Or.inl ⟨Or.inl rfl, by simpa [finTargets] using ht⟩)
  · exact Or.inr (Or.inl ⟨Or.inr rfl, by simpa [finTargets] using ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simpa [finTargets] using ht⟩))
  · obtain ⟨hob, hE, _, ⟨g1, g2, g3, g4, g5⟩, _⟩ := F.link hd
    refine Or.inr (Or.inr (Or.inr ?_))
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, body, fin, rfl, h0 | ⟨rfl, d', hd', rfl⟩⟩
    · have : t = d.oi1 := by simpa [finTargets] using ht
      exact ⟨Or.inl hob, Or.inl (by omega)⟩
    · have : t = d.k0 ∨ t = d.k1 := by simpa [finTargets] using ht
      exact ⟨Or.inr g4, Or.inl (by omega)⟩
    · have : t = d.barg := by simpa [finTargets] using ht
      exact ⟨Or.inr g3, Or.inl (by omega)⟩
    · have : t = d.barg := by simpa [finTargets] using ht
      exact ⟨Or.inr g2, Or.inl (by omega)⟩
    · have : t = d.oi2 := by simpa [finTargets] using ht
      exact ⟨Or.inr g1, Or.inl (by omega)⟩
    · exact ⟨Or.inr g5, Or.inr ⟨⟨d.ob, _, hE, h0, ht⟩, (hok.lab d.ob _ h0).2 t ht⟩⟩
    · obtain ⟨_, _, _, ⟨_, _, _, g4', _⟩, _⟩ := F.link hd'
      have : t = d'.oi1 := by simpa [finTargets] using ht
      exact ⟨Or.inr g5, Or.inl (by omega)⟩

/-- **What a block after `+fork` names**: an old block as before; else registers that `+fork` made, registers of
the goal's need, or what the block of an entry named before. -/
theorem ForkedL.names (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) {x : Nat} {b : Blob}
    (hb : HoonMap.get gF.blocks x = some b) {r : Nat} (hr : r ∈ blobRegs b) :
    (x < s.g.bo ∧ HoonMap.get s.g.blocks x = some b) ∨ s.g.re + 1 ≤ r ∨ r ∈ lazyRegs laz ∨
      OldG s.g (EntOf [laz]) r := by
  rcases F.cls hok hb with ⟨hlt, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, hd, hk⟩
  · exact Or.inl ⟨hlt, h0⟩
  · exact Or.inr (Or.inl (F.above r (Or.inl (copyBlock_regs hr))))
  · exact Or.inr (Or.inl (F.above r (Or.inr (copyBlock_regs hr))))
  · exact Or.inr (Or.inr (Or.inl (mem_lazyRegs.2 (Or.inl (joinBlock_regs hr)))))
  · obtain ⟨hob, hE, _, _, hf⟩ := F.link hd
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, body, fin, rfl, h0 | ⟨rfl, d', hd', rfl⟩⟩
    · rw [blobRegs_hop rfl] at hr; cases hr
    · have : r = d.p := by simpa [blobRegs, Opt.finRegs, Opt.jmpRegs] using hr
      exact Or.inr (Or.inl (hf r (by rw [this]; exact List.mem_cons_self ..)))
    · exact Or.inr (Or.inl (hf r (List.mem_cons_of_mem _ (List.mem_append_right _ (copyBlock_regs hr)))))
    · exact Or.inr (Or.inl (hf r (List.mem_cons_of_mem _ (List.mem_append_left _ (copyBlock_regs hr)))))
    · exact Or.inr (Or.inr (Or.inl (F.ned_regs hd r (joinBlock_regs hr))))
    · exact Or.inr (Or.inr (Or.inr ⟨d.ob, _, hE, h0, hr⟩))
    · rw [blobRegs_hop rfl] at hr; cases hr

/-- **No register that a block after `+fork` defines or passes is a proxy.** -/
theorem ForkedL.noprox (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hst : StatOK s.g)
    (hG : GoalN s laz th) {x : Nat} {b : Blob} (hb : HoonMap.get gF.blocks x = some b) {r : Nat}
    (hr : r ∈ Opt.blockDefs b ++ (Opt.getJmps b.fin).flatMap Opt.jmpRegs) : HoonMap.get gF.cond r = none := by
  have hcm : gm.cond = s.g.cond := F.forked.cond
  have hrm := F.re_lt
  have hcold : ∀ k, k < s.g.re → HoonMap.get gF.cond k = HoonMap.get s.g.cond k := fun k hk => by
    rw [F.spun.cond_old k (by omega), hcm]
  have hlaz : ∀ k, k ∈ lazyRegs laz → HoonMap.get gF.cond k = none := fun k hk => by
    rw [hcold k (hG.regs k hk)]; exact hG.ncond k hk
  have G0 := F.goal0 hok hG
  have G1 := F.goal1 hok hG
  rcases F.cls hok hb with ⟨hlt, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, hd, hk⟩
  · rw [hcold r (passed_lt hok h0 r hr)]; exact hst.prox x b h0 r hr
  · have h1 : r ∈ flattenNeed n0 := by
      simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, filterMap_id_map_some] using hr
    exact G0.ncond r (mem_lazyRegs.2 (Or.inl (by rw [F.sure0]; exact h1)))
  · have h1 : r ∈ flattenNeed n1 := by
      simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, filterMap_id_map_some] using hr
    exact G1.ncond r (mem_lazyRegs.2 (Or.inl (by rw [F.sure1]; exact h1)))
  · have h1 : r ∈ flattenNeed laz.sure.ned := by simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs] using hr
    exact hlaz r (mem_lazyRegs.2 (Or.inl h1))
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, body, fin, rfl, h0 | ⟨rfl, d', hd', rfl⟩⟩
    · simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs] at hr
    · simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs] at hr
    · have h1 : r ∈ flattenNeed d.n1 := by
        simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, filterMap_id_map_some] using hr
      exact G1.ncond r ((F.link_regs hd).2 h1)
    · have h1 : r ∈ flattenNeed d.n0 := by
        simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, filterMap_id_map_some] using hr
      exact G0.ncond r ((F.link_regs hd).1 h1)
    · have h1 : r ∈ flattenNeed d.ned := by simpa [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs] using hr
      exact hlaz r (F.ned_regs hd r h1)
    · rw [hcold r (passed_lt hok h0 r hr)]; exact hst.prox d.ob _ h0 r hr
    · simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs] at hr

/-- **What a block after `+fork` defines**: the join the goal's sure registers; the join of a link the registers
of the request of its entry; every other block what the block at its label, or the block of an entry, defined
before. -/
theorem ForkedL.defs (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) {x : Nat} {b : Blob}
    (hb : HoonMap.get gF.blocks x = some b) {r : Nat} (hr : r ∈ Opt.blockDefs b) :
    (x = s.g.bo + 2 ∧ r ∈ flattenNeed laz.sure.ned) ∨ (∃ q ∈ entries (A 0) laz, r ∈ flattenNeed q.sur.ned) ∨
    ∃ x0 b0, (x0 = x ∨ EntOf [laz] x0) ∧ HoonMap.get s.g.blocks x0 = some b0 ∧ r ∈ Opt.blockDefs b0 := by
  rcases F.cls hok hb with ⟨hlt, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, hd, hk⟩
  · exact Or.inr (Or.inr ⟨x, b, Or.inl rfl, h0, hr⟩)
  · simp [Opt.blockDefs] at hr
  · simp [Opt.blockDefs] at hr
  · exact Or.inl ⟨rfl, by simpa [Opt.blockDefs] using hr⟩
  · obtain ⟨hob, hE, hm, _, _⟩ := F.link hd
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, body, fin, rfl, h0 | ⟨rfl, d', hd', rfl⟩⟩
    · simp [Opt.blockDefs] at hr
    · simp [Opt.blockDefs] at hr
    · simp [Opt.blockDefs] at hr
    · simp [Opt.blockDefs] at hr
    · exact Or.inr (Or.inl ⟨_, hm, by simpa [Opt.blockDefs] using hr⟩)
    · exact Or.inr (Or.inr ⟨d.ob, _, Or.inr hE, h0, hr⟩)
    · simp [Opt.blockDefs] at hr

/-- No block after `+fork` defines a register that is new for the state before. -/
theorem ForkedL.undef (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hG : GoalN s laz th) {d : Nat}
    (hd : s.g.re ≤ d) : Undef gF d := by
  intro x b hb hdb
  rcases F.defs hok hb hdb with ⟨_, h⟩ | ⟨q, hq, h⟩ | ⟨x0, b0, _, hb0, h⟩
  · have := hG.regs d (mem_lazyRegs.2 (Or.inl h)); omega
  · have := hG.regs d (mem_lazyRegs.2 (Or.inr ⟨q, hq, h⟩)); omega
  · have := hok.defs x0 b0 hb0 d (List.mem_append_right _ h); omega

/-- **`+fork` and the new id keep the static part of a well formed state.** -/
theorem ForkedL.statOK (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hst : StatOK s.g)
    (hG : GoalN s laz th) : StatOK { gF with id := gF.id + 1 } := by
  have hcm : gm.cond = s.g.cond := F.forked.cond
  have htm : gm.tags = s.g.tags := F.forked.tags
  have hrm := F.re_lt
  have hid := F.id_eq
  refine ⟨fun x b hb r hr => F.noprox hok hst hG hb hr, fun k e hk => ?_, fun o t ht => ?_,
    fun o t ht i hi => ?_, fun k e hk i hi => ?_⟩
  · have hk' : HoonMap.get gF.cond k = some e := hk
    show HoonMap.get gF.cond e.1 = none
    rcases F.spun.cond_new k e hk' with h | ⟨d, hd, _, he, _⟩
    · rw [hcm] at h
      rw [F.spun.cond_old e.1 (by have := (hok.cond k e h).2; omega), hcm]
      exact hst.prox2 k e h
    · rw [he]; exact F.rc_none hok
  · have ht' : HoonMap.get gF.tags o = some t := ht
    show o < gF.bo
    rcases F.spun.tags_new o t ht' with h | ⟨_, h, _⟩
    · rw [htm] at h
      have := hst.taglab o t h
      have := F.bounds
      omega
    · exact h
  · have ht' : HoonMap.get gF.tags o = some t := ht
    show i < gF.id + 1
    have key : ∃ o', HoonMap.get s.g.tags o' = some t := by
      rcases F.spun.tags_new o t ht' with h | ⟨_, _, o', h⟩
      · exact ⟨o, by rw [← htm]; exact h⟩
      · exact ⟨o', by rw [← htm]; exact h⟩
    obtain ⟨o', h⟩ := key
    have := hst.tagb o' t h i hi
    omega
  · have hk' : HoonMap.get gF.cond k = some e := hk
    show i < gF.id + 1
    rcases F.spun.cond_new k e hk' with h | ⟨d, hd, _, _, ht⟩
    · rw [hcm] at h
      have := hst.tagc k e h i hi
      omega
    · rw [htm] at ht
      have := hst.tagb d.ob e.2 ht i hi
      omega

/-! ## 2. The segment of `+fork` -/

set_option maxHeartbeats 1600000 in
/-- **The three blocks of `+fork-sure` are one segment after `+fork`**, with the two copies as heads and the
goal's target as the target; the blocks of the links lie beside it and jump to blocks of links or where the block
of an entry jumped before.  The goal's sure registers are accounted for: the join defines them.  `T` are
registers not made yet (the parameters that `+sect` will give the join): each is carried as a request at the
join. -/
theorem ForkedL.struct (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hok : StOK s) (hst : StatOK s.g)
    (hG : GoalN s laz th) (hund : ∀ d ∈ flattenNeed laz.sure.ned, Undef s.g d) (region : List Nat)
    (T : Nat → Prop) (hT : ∀ d, T d → gF.re ≤ d) :
    StructP s.g { gF with id := gF.id + 1 } (EntOf [laz]) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
      (fun h => h = s.g.bo ∨ h = s.g.bo + 1) (fun x d => x = s.g.bo + 2 ∧ T d) (fun d => SurOf [laz] d ∨ T d) ∧
    Seg s.g { gF with id := gF.id + 1 } (EntOf [laz]) (· = th.there) region
      (fun h => h = s.g.bo ∨ h = s.g.bo + 1) (fun x d => x = s.g.bo + 2 ∧ T d) (fun d => SurOf [laz] d ∨ T d)
      (fun x => x = s.g.bo ∨ x = s.g.bo + 1 ∨ x = s.g.bo + 2) := by
  have hbF := F.bounds
  have hcm : gm.cond = s.g.cond := F.forked.cond
  have htm : gm.tags = s.g.tags := F.forked.tags
  have hbm : gm.bo = s.g.bo + 3 := F.forked.bo
  have hrm := F.re_lt
  have hid := F.id_eq
  obtain ⟨r0, r1, rj⟩ := F.raw_three
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have G0 := F.goal0 hok hG
  have G1 := F.goal1 hok hG
  have hcold : ∀ k, k < s.g.re → HoonMap.get gF.cond k = HoonMap.get s.g.cond k := fun k hk => by
    rw [F.spun.cond_old k (by omega), hcm]
  have hSeg : Seg s.g { gF with id := gF.id + 1 } (EntOf [laz]) (· = th.there) region
      (fun h => h = s.g.bo ∨ h = s.g.bo + 1) (fun x d => x = s.g.bo + 2 ∧ T d) (fun d => SurOf [laz] d ∨ T d)
      (fun x => x = s.g.bo ∨ x = s.g.bo + 1 ∨ x = s.g.bo + 2) :=
    { new := fun x hx => by
        show s.g.bo ≤ x ∧ x < gF.bo
        omega
      ex := fun x hx => by
        show (HoonMap.get gF.blocks x).isSome = true
        rcases hx with rfl | rfl | rfl
        · rw [r0]; rfl
        · rw [r1]; rfl
        · rw [rj]; rfl
      hd := fun h hh => Or.inl (hh.elim Or.inl (fun h' => Or.inr (Or.inl h')))
      into := fun x b hx hb t ht => by
        have hb' : HoonMap.get gF.blocks x = some b := hb
        rcases F.tgts hok hb' ht with ⟨hlt, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr h
        · omega
      closed := fun x b hx hb t ht hMt => by
        have hb' : HoonMap.get gF.blocks x = some b := hb
        rcases F.tgts hok hb' ht with ⟨hlt, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | ⟨_, h⟩⟩
        · have := (hok.lab x b h0).2 t ht; omega
        · exact hx (h.elim Or.inl (fun h => Or.inr (Or.inl h)))
        · exact hx (Or.inr (Or.inr h))
        · omega
        · omega
      side := fun x b hx hxx hb t ht => by
        have hb' : HoonMap.get gF.blocks x = some b := hb
        rcases F.tgts hok hb' ht with ⟨hlt, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | ⟨h, _⟩⟩
        · rcases hxx with h | h
          · omega
          · exact Or.inr ⟨x, b, h, h0, ht⟩
        · exact (hx (h.elim Or.inl (fun h => Or.inr (Or.inl h)))).elim
        · exact (hx (Or.inr (Or.inr h))).elim
        · exact Or.inl (by omega)
        · exact Or.inr h
      prox := fun x b hx hb k hk e he => by
        exfalso
        have hb' : HoonMap.get gF.blocks x = some b := hb
        have he' : HoonMap.get gF.cond k = some e := he
        rcases hx with rfl | rfl | rfl
        · rw [r0] at hb'
          obtain rfl := Option.some.inj hb'
          rw [G0.ncond k (mem_lazyRegs.2 (Or.inl (by rw [F.sure0]; exact copyBlock_regs hk)))] at he'
          cases he'
        · rw [r1] at hb'
          obtain rfl := Option.some.inj hb'
          rw [G1.ncond k (mem_lazyRegs.2 (Or.inl (by rw [F.sure1]; exact copyBlock_regs hk)))] at he'
          cases he'
        · rw [rj] at hb'
          obtain rfl := Option.some.inj hb'
          have hkj : k ∈ lazyRegs laz := mem_lazyRegs.2 (Or.inl (joinBlock_regs hk))
          rw [hcold k (hG.regs k hkj), hG.ncond k hkj] at he'
          cases he'
      tags := fun x t hx ht => by
        exfalso
        have ht' : HoonMap.get gF.tags x = some t := ht
        rcases F.spun.tags_new x t ht' with h | ⟨h, _⟩
        · rw [htm] at h
          have := hst.taglab x t h
          omega
        · omega
      dfm := fun d hd h hh => by
        have hJ : DefTo gF.blocks (fun x d => x = s.g.bo + 2 ∧ T d) (· = th.there) d (s.g.bo + 2) :=
          DefTo.here rj (hd.elim (fun h => Or.inl (by simpa [Opt.blockDefs] using surOf_one.1 h))
            (fun h => Or.inr ⟨rfl, h⟩))
        rcases hh with rfl | rfl
        · refine DefTo.step r0 (by omega) (fun t ht => ?_)
          have : t = s.g.bo + 2 := by simpa [finTargets] using ht
          rw [this]; exact hJ
        · refine DefTo.step r1 (by omega) (fun t ht => ?_)
          have : t = s.g.bo + 2 := by simpa [finTargets] using ht
          rw [this]; exact hJ
      n2 := fun d hd x b hb hdb => by
        have hb' : HoonMap.get gF.blocks x = some b := hb
        rcases hd with hd | hd
        · rcases F.defs hok hb' hdb with ⟨h, _⟩ | ⟨q, hq, h⟩ | ⟨x0, b0, _, hb0, h⟩
          · exact Or.inr (Or.inr h)
          · exact (sure_not_entry hG.nodup (surOf_one.1 hd) hq h).elim
          · exact (hund d (surOf_one.1 hd) x0 b0 hb0 h).elim
        · have h1 : d < gF.re := (F.ok hG).defs x b hb' d (List.mem_append_right _ hdb)
          have := hT d hd
          omega
      oreq := fun d _ x hr => Or.inl (Or.inr (Or.inr hr.1)) }
  refine ⟨⟨⟨by show s.g.bo ≤ gF.bo; omega, by show s.g.re ≤ gF.re; omega,
      by show s.g.id ≤ gF.id + 1; omega, fun x hx => ?tags, fun x hx hn => ?raw, fun x b hb hx t ht => ?edge,
      fun x b hb hx r hr => ?names, fun k hk _ => hcold k hk⟩, fun k e hk hn => ?cdef, fun k e hk hn => ?ctag,
      fun x b hb d hd hlt hr => ?dfr, _, hSeg⟩, hSeg⟩
  case tags =>
    show HoonMap.get gF.tags x = _
    rw [F.spun.tags_old x (by omega), htm]
  case raw =>
    show HoonMap.get gF.blocks x = _
    rw [F.raw_other (fun d hd => ⟨fun e => hn (by rw [e]; exact (F.link hd).2.1), fun hx' => by
      have := ((F.lab hd).2 x hx').1; omega⟩)]
    have := F.forked.raw x
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    exact this
  case edge =>
    have hb' : HoonMap.get gF.blocks x = some b := hb
    rcases F.tgts hok hb' ht with ⟨hlt, h0⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h | ⟨h, _⟩⟩
    · rcases hx with h | h
      · omega
      · exact Or.inr (Or.inr ⟨x, b, h, h0, ht⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr h)
  case names =>
    have hb' : HoonMap.get gF.blocks x = some b := hb
    rcases F.names hok hb' hr with ⟨hlt, h0⟩ | h | h | h
    · rcases hx with h | h
      · omega
      · exact Or.inr (Or.inr ⟨x, b, h, h0, hr⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨laz, List.mem_singleton.2 rfl, h⟩)
    · exact Or.inr (Or.inr h)
  case cdef =>
    have hk' : HoonMap.get gF.cond k = some e := hk
    rcases F.spun.cond_new k e hk' with h | ⟨d, hd, _, he, _⟩
    · rw [hcm, hn] at h; cases h
    · exact Or.inl (by rw [he]; exact Nat.le_refl _)
  case ctag =>
    have hk' : HoonMap.get gF.cond k = some e := hk
    rcases F.spun.cond_new k e hk' with h | ⟨d, hd, _, _, ht⟩
    · rw [hcm, hn] at h; cases h
    · exact Or.inr ⟨d.ob, (F.link hd).2.1, by rw [← htm]; exact ht⟩
  case dfr =>
    have hb' : HoonMap.get gF.blocks x = some b := hb
    rcases F.defs hok hb' hd with ⟨_, h⟩ | ⟨q, hq, h⟩ | h
    · exact (hr ⟨laz, List.mem_singleton.2 rfl, mem_lazyRegs.2 (Or.inl h)⟩).elim
    · exact (hr ⟨laz, List.mem_singleton.2 rfl, mem_lazyRegs.2 (Or.inr ⟨q, hq, h⟩)⟩).elim
    · exact h

end forkshape

/-! ## 3. The threading of `+sect` -/

/-- `DefTo` in another code whose blocks have the same targets, where what a block defined or was asked for it
defines or is asked for. -/
theorem DefTo.remap {bl bl' : TM Blob} {R R' : Nat → Nat → Prop} {Stop : Nat → Prop} {d x : Nat}
    (hbl : ∀ y b, HoonMap.get bl y = some b → ∃ b', HoonMap.get bl' y = some b' ∧
      finTargets b'.fin = finTargets b.fin ∧ ((d ∈ Opt.blockDefs b ∨ R y d) → (d ∈ Opt.blockDefs b' ∨ R' y d)))
    (h : DefTo bl R Stop d x) : DefTo bl' R' Stop d x := by
  induction h with
  | @here x b hb hd =>
    obtain ⟨b', hb', _, h⟩ := hbl x b hb
    exact DefTo.here hb' (h hd)
  | @step x b hb hs _ ih =>
    obtain ⟨b', hb', hf, _⟩ := hbl x b hb
    exact DefTo.step hb' hs (fun t ht => ih t (by rw [← hf]; exact ht))

/-- **What the threading makes of the block `b` at `x`**: the same targets; the definitions of before and, at the
join, the new parameters; the registers of before, the new parameters at the join, and the `def`s that the ends
pass. -/
def ThrB (J : Nat) (W : List (Nat × Bool × Nat)) (x : Nat) (b b' : Blob) : Prop :=
  finTargets b'.fin = finTargets b.fin ∧
  (∀ d, d ∈ Opt.blockDefs b' ↔ d ∈ Opt.blockDefs b ∨ (x = J ∧ d ∈ W.map (·.2.2))) ∧
  (∀ r ∈ blobRegs b', r ∈ blobRegs b ∨ (x = J ∧ r ∈ W.map (·.2.2)) ∨ ∃ e ∈ W, r = e.1) ∧
  (∀ r ∈ (Opt.getJmps b'.fin).flatMap Opt.jmpRegs,
    r ∈ (Opt.getJmps b.fin).flatMap Opt.jmpRegs ∨ ∃ e ∈ W, r = e.1)

theorem ThrB.same {J : Nat} {W : List (Nat × Bool × Nat)} {x : Nat} (hx : x ≠ J) (b : Blob) : ThrB J W x b b :=
  ⟨rfl, fun _ => ⟨Or.inl, fun h => h.elim id (fun h => (hx h.1).elim)⟩, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

/-- The registers that an end passes after the threading: a `def`, or what it passed. -/
theorem wargs_regs {W : List (Nat × Bool × Nat)} {y : Bool} {a : List (Option Nat)} {r : Nat}
    (h : r ∈ (W.map (wArg y) ++ a).filterMap id) : (∃ e ∈ W, r = e.1) ∨ r ∈ a.filterMap id := by
  rw [List.filterMap_append] at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨o, ho, hor⟩ := List.mem_filterMap.1 h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    unfold wArg at hor
    split at hor
    · cases hor; exact Or.inl ⟨e, he, rfl⟩
    · cases hor
  · exact Or.inr h

theorem ThrB.ends {J : Nat} {W : List (Nat × Bool × Nat)} {x : Nat} (hx : x ≠ J) {b : Blob} {t : Jmp}
    (hf : b.fin = Termin.hop t) (ht : t.there = J) (y : Bool) :
    ThrB J W x b { b with fin := Termin.hop ⟨W.map (wArg y) ++ t.args, J⟩ } := by
  refine ⟨?_, fun _ => ⟨Or.inl, fun h => h.elim id (fun h => (hx h.1).elim)⟩, fun r hr => ?_, fun r hr => ?_⟩
  · show [J] = finTargets b.fin
    rw [hf, ← ht]; rfl
  · rcases List.mem_append.1 hr with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl (List.mem_append_right _ (List.mem_append_left _ h))
      · have h' : r ∈ (W.map (wArg y) ++ t.args).filterMap id := h
        rcases wargs_regs h' with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ (by rw [hf]; exact h')))
  · have h' : r ∈ (W.map (wArg y) ++ t.args).filterMap id := by
      simpa [Opt.getJmps, Opt.jmpRegs] using hr
    rcases wargs_regs h' with h' | h'
    · exact Or.inr h'
    · exact Or.inl (by rw [hf]; simpa [Opt.getJmps, Opt.jmpRegs] using h')

theorem ThrB.join {J : Nat} (W : List (Nat × Bool × Nat)) (bt : Blob) :
    ThrB J W J bt { bt with par := W.map (·.2.2) ++ bt.par } := by
  refine ⟨rfl, fun d => ?_, fun r hr => ?_, fun _ h => Or.inl h⟩
  · show d ∈ (W.map (·.2.2) ++ bt.par) ++ bt.body.filterMap Opt.aliasDst ↔
      d ∈ bt.par ++ bt.body.filterMap Opt.aliasDst ∨ (J = J ∧ d ∈ W.map (·.2.2))
    simp only [List.mem_append]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr ⟨trivial, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | ⟨_, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
  · have hr' : r ∈ (W.map (·.2.2) ++ bt.par) ++ (bt.body.flatMap Opt.poleRegs ++ Opt.finRegs bt.fin) := hr
    rcases List.mem_append.1 hr' with h | h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inl (List.mem_append_right _ h)

section threadS

variable {rid : Nat} {Made : Bool → TM (Nat × List Nat)} {g g' : Gen TM} {E0 E1 J : Nat} {b0 b1 bt : Blob}
  {t0 t1 : Jmp} {W : List (Nat × Bool × Nat)}

/-- **Every block before the threading has its block after**, and no other block is there. -/
theorem SectOut.thrB (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W)
    (hb0 : HoonMap.get g.blocks E0 = some b0) (hf0 : b0.fin = Termin.hop t0)
    (hb1 : HoonMap.get g.blocks E1 = some b1) (hf1 : b1.fin = Termin.hop t1)
    (hbt : HoonMap.get g.blocks J = some bt) (ht0 : t0.there = J) (ht1 : t1.there = J)
    (hJ0 : E0 ≠ J) (hJ1 : E1 ≠ J) (x : Nat) :
    (HoonMap.get g'.blocks x = none ∧ HoonMap.get g.blocks x = none) ∨
    ∃ b b', HoonMap.get g.blocks x = some b ∧ HoonMap.get g'.blocks x = some b' ∧ ThrB J W x b b' := by
  rw [SO.blocks, HoonMap.get_put, HoonMap.get_put, HoonMap.get_put]
  by_cases h1 : x = E1
  · rw [if_pos h1]
    exact Or.inr ⟨b1, _, by rw [h1]; exact hb1, rfl, ThrB.ends (by rw [h1]; exact hJ1) hf1 ht1 false⟩
  rw [if_neg h1]
  by_cases h0 : x = E0
  · rw [if_pos h0]
    exact Or.inr ⟨b0, _, by rw [h0]; exact hb0, rfl, ThrB.ends (by rw [h0]; exact hJ0) hf0 ht0 true⟩
  rw [if_neg h0]
  by_cases hJ : x = J
  · rw [if_pos hJ]
    exact Or.inr ⟨bt, _, by rw [hJ]; exact hbt, rfl, by rw [hJ]; exact ThrB.join W bt⟩
  rw [if_neg hJ]
  cases e : HoonMap.get g.blocks x with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some b => exact Or.inr ⟨b, b, rfl, rfl, ThrB.same hJ b⟩

/-- **The threading keeps the static part of a well formed state**: a new parameter is a new register, and what
an end passes now is the `def` of a proxy, which is no proxy. -/
theorem SectOut.statOK {sf : TM SoftCall} (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W)
    (hokg : StOK (⟨g, sf⟩ : GenSf TM)) (hstg : StatOK g)
    (hb0 : HoonMap.get g.blocks E0 = some b0) (hf0 : b0.fin = Termin.hop t0)
    (hb1 : HoonMap.get g.blocks E1 = some b1) (hf1 : b1.fin = Termin.hop t1)
    (hbt : HoonMap.get g.blocks J = some bt) (ht0 : t0.there = J) (ht1 : t1.there = J)
    (hJ0 : E0 ≠ J) (hJ1 : E1 ≠ J)
    (hM : ∀ y k e, HoonMap.get (Made y) k = some e → HoonMap.get g.cond k = some e) : StatOK g' := by
  have B := SO.thrB hb0 hf0 hb1 hf1 hbt ht0 ht1 hJ0 hJ1
  have hnone : ∀ k, HoonMap.get g.cond k = none → HoonMap.get g'.cond k = none := fun k h => SO.cond_none hM h
  have hge : ∀ k, g.re ≤ k → HoonMap.get g'.cond k = none := fun k h =>
    hnone k (cond_none_of_ge (s := ⟨g, sf⟩) hokg h)
  have hWn : ∀ e ∈ W, HoonMap.get g'.cond e.1 = none := fun e he => by
    obtain ⟨_, _, k, tag, hm, _⟩ := SO.w e he
    exact hnone _ (hstg.prox2 k _ (hM _ k _ hm))
  refine ⟨fun x b' hb' r hr => ?_, fun k e' hk => ?_, fun o t ht => ?_, fun o t ht i hi => ?_,
    fun k e' hk i hi => ?_⟩
  · rcases B x with ⟨h', _⟩ | ⟨b, b'', hb, hb'', hT⟩
    · rw [h'] at hb'; cases hb'
    · rw [hb''] at hb'
      obtain rfl := Option.some.inj hb'
      rcases List.mem_append.1 hr with h | h
      · rcases (hT.2.1 r).1 h with h | ⟨_, h⟩
        · exact hnone r (hstg.prox x b hb r (List.mem_append_left _ h))
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
          exact hge _ (SO.w e he).1
      · rcases hT.2.2.2 r h with h | ⟨e, he, rfl⟩
        · exact hnone r (hstg.prox x b hb r (List.mem_append_right _ h))
        · exact hWn e he
  · rcases SO.cond_key hM k with ⟨e, he, e0, h0, _, h | h⟩ | ⟨hn, _⟩
    · rw [he] at hk
      obtain rfl := Option.some.inj hk
      rw [h]; exact hnone _ (hstg.prox2 k e0 h0)
    · rw [he] at hk
      obtain rfl := Option.some.inj hk
      exact hge _ h.1
    · rw [hn] at hk; cases hk
  · rw [SO.tags] at ht; rw [SO.bo]; exact hstg.taglab o t ht
  · rw [SO.tags] at ht; rw [SO.id_eq]; exact hstg.tagb o t ht i hi
  · rcases SO.cond_key hM k with ⟨e, he, e0, h0, htag, _⟩ | ⟨hn, _⟩
    · rw [he] at hk
      obtain rfl := Option.some.inj hk
      rw [SO.id_eq]
      exact hstg.tagc k e0 h0 i (by rw [← htag]; exact hi)
    · rw [hn] at hk; cases hk

set_option maxHeartbeats 1600000 in
/-- **The threading of `+sect` after a segment that has the new parameters as requests at the join.**  The
requests are gone: the join defines the registers.  The segment is the same set of blocks.  `hnew`: the two ends
and the join are new blocks; `hM`: a proxy that a branch made is a proxy of the state, made by the step; `hWd`:
the `def`s that the ends pass are allowed for the step; `hJh`: the join is no head. -/
theorem StructP.thread {sa : GenSf TM} {sf : TM SoftCall} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat}
    {Hd O : Nat → Prop} (hokg : StOK (⟨g, sf⟩ : GenSf TM)) (hstg : StatOK g)
    (S : StructP sa.g g Ent Reg Sur tgt region Hd (fun x d => x = J ∧ d ∈ W.map (·.2.2)) O)
    (SO : SectOut rid Made g g' E0 E1 J b0 b1 bt t0 t1 W)
    (hb0 : HoonMap.get g.blocks E0 = some b0) (hf0 : b0.fin = Termin.hop t0)
    (hb1 : HoonMap.get g.blocks E1 = some b1) (hf1 : b1.fin = Termin.hop t1)
    (hbt : HoonMap.get g.blocks J = some bt) (ht0 : t0.there = J) (ht1 : t1.there = J)
    (hJ0 : E0 ≠ J) (hJ1 : E1 ≠ J) (hnew : sa.g.bo ≤ E0 ∧ sa.g.bo ≤ E1 ∧ sa.g.bo ≤ J)
    (hM : ∀ y k e, HoonMap.get (Made y) k = some e → HoonMap.get g.cond k = some e ∧ sa.g.re ≤ k)
    (hWd : ∀ e ∈ W, sa.g.re ≤ e.1 ∨ Reg e.1) (hJh : ¬ Hd J) :
    StructP sa.g g' Ent Reg Sur tgt region Hd (fun _ _ => False) O := by
  obtain ⟨M, G⟩ := S.spine
  have hM' : ∀ y k e, HoonMap.get (Made y) k = some e → HoonMap.get g.cond k = some e :=
    fun y k e h => (hM y k e h).1
  have hsare := S.loc.re_le
  have hre : g.re ≤ g'.re := by rw [SO.re]; omega
  have hTge : ∀ d, d ∈ W.map (·.2.2) → g.re ≤ d := fun d hd => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    exact (SO.w e he).1
  have B := SO.thrB hb0 hf0 hb1 hf1 hbt ht0 ht1 hJ0 hJ1
  have fwd : ∀ x b', HoonMap.get g'.blocks x = some b' →
      ∃ b, HoonMap.get g.blocks x = some b ∧ ThrB J W x b b' := fun x b' h => by
    rcases B x with ⟨h', _⟩ | ⟨b, b'', hb, hb'', hT⟩
    · rw [h'] at h; cases h
    · rw [hb''] at h
      obtain rfl := Option.some.inj h
      exact ⟨b, hb, hT⟩
  have bwd : ∀ x b, HoonMap.get g.blocks x = some b →
      ∃ b', HoonMap.get g'.blocks x = some b' ∧ ThrB J W x b b' := fun x b h => by
    rcases B x with ⟨_, h'⟩ | ⟨b2, b', hb, hb', hT⟩
    · rw [h'] at h; cases h
    · rw [hb] at h
      obtain rfl := Option.some.inj h
      exact ⟨b', hb', hT⟩
  have hrawlt : ∀ x, x < sa.g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := fun x hx =>
    SO.raw_other (by omega) (by omega) (by omega)
  have hck := SO.cond_key hM'
  refine ⟨⟨by rw [SO.bo]; exact S.loc.bo_le, Nat.le_trans hsare hre, by rw [SO.id_eq]; exact S.loc.id_le,
      fun x hx => by rw [SO.tags]; exact S.loc.tags x hx, fun x hx hn => by rw [hrawlt x hx]; exact S.loc.raw x hx hn,
      fun x b' hb' hx t ht => ?edge, fun x b' hb' hx r hr => ?names, fun k hk hK => ?cond⟩,
    fun k e' hk hn => ?cdef, fun k e' hk hn => ?ctag, fun x b' hb' d hd hlt hr => ?dfr, M, ?seg⟩
  case edge =>
    obtain ⟨b, hb, hT⟩ := fwd x b' hb'
    exact S.loc.edge x b hb hx t (by rw [← hT.1]; exact ht)
  case names =>
    obtain ⟨b, hb, hT⟩ := fwd x b' hb'
    rcases hT.2.2.1 r hr with h | ⟨_, h⟩ | ⟨e, he, rfl⟩
    · exact S.loc.names x b hb hx r h
    · exact Or.inl (by have := hTge r h; omega)
    · exact (hWd e he).imp_right Or.inl
  case cond =>
    rw [SO.cond_out k (fun y d tag hm => absurd (hM y k _ hm).2 (by omega))]
    exact S.loc.cond k hk hK
  case cdef =>
    rcases hck k with ⟨e, he, e0, h0, _, h | h⟩ | ⟨hn', _⟩
    · rw [he] at hk
      obtain rfl := Option.some.inj hk
      rw [h]; exact S.cdef k e0 h0 hn
    · rw [he] at hk
      obtain rfl := Option.some.inj hk
      exact Or.inl (by omega)
    · rw [hn'] at hk; cases hk
  case ctag =>
    rcases hck k with ⟨e, he, e0, h0, htag, _⟩ | ⟨hn', _⟩
    · rw [he] at hk
      obtain rfl := Option.some.inj hk
      rw [htag]; exact S.ctag k e0 h0 hn
    · rw [hn'] at hk; cases hk
  case dfr =>
    obtain ⟨b, hb, hT⟩ := fwd x b' hb'
    rcases (hT.2.1 d).1 hd with h | ⟨_, h⟩
    · exact S.dfr x b hb d h hlt hr
    · have := hTge d h; omega
  case seg =>
    exact
      { new := fun x hx => by rw [SO.bo]; exact G.new x hx
        ex := fun x hx => by
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (G.ex x hx)
          obtain ⟨b', hb', _⟩ := bwd x b hb
          rw [hb']; rfl
        hd := G.hd
        into := fun x b' hx hb' t ht => by
          obtain ⟨b, hb, hT⟩ := fwd x b' hb'
          exact G.into x b hx hb t (by rw [← hT.1]; exact ht)
        closed := fun x b' hx hb' t ht => by
          obtain ⟨b, hb, hT⟩ := fwd x b' hb'
          exact G.closed x b hx hb t (by rw [← hT.1]; exact ht)
        side := fun x b' hx hxx hb' t ht => by
          obtain ⟨b, hb, hT⟩ := fwd x b' hb'
          exact G.side x b hx hxx hb t (by rw [← hT.1]; exact ht)
        prox := fun x b' hx hb' k hk e' he' => by
          obtain ⟨b, hb, hT⟩ := fwd x b' hb'
          rcases hck k with ⟨e, he, e0, h0, htag, _⟩ | ⟨hn', _⟩
          · rw [he] at he'
            obtain rfl := Option.some.inj he'
            rw [htag]
            rcases hT.2.2.1 k hk with h | ⟨_, h⟩ | ⟨e1, he1, rfl⟩
            · exact G.prox x b hx hb k h e0 h0
            · rw [cond_none_of_ge (s := ⟨g, sf⟩) hokg (hTge k h)] at h0; cases h0
            · obtain ⟨_, _, k', tag, hm, _⟩ := SO.w e1 he1
              rw [hstg.prox2 k' _ (hM' _ k' _ hm)] at h0; cases h0
          · rw [hn'] at he'; cases he'
        tags := fun x t hx ht => by rw [SO.tags] at ht; exact G.tags x t hx ht
        dfm := fun d hd h hh => DefTo.remap (fun y b hb => by
          obtain ⟨b', hb', hT⟩ := bwd y b hb
          exact ⟨b', hb', hT.1, fun h => Or.inl ((hT.2.1 d).2 h)⟩) (G.dfm d hd h hh)
        n2 := fun d hd x b' hb' hdb => by
          obtain ⟨b, hb, hT⟩ := fwd x b' hb'
          rcases (hT.2.1 d).1 hdb with h | h
          · exact G.n2 d hd x b hb h
          · rcases G.oreq d hd x h with h' | h'
            · exact h'
            · rw [h.1] at h'; exact (hJh h').elim
        oreq := fun d _ x hr => hr.elim }

end threadS

/-! ## 4. The two branches -/

section branches

variable {env : CallEnv} {code : Bell → Option Nomm} {q r : Nomm} {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS}
  {th : Jmp} {region : List Nat} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM} {L : List LinkD}
  {nex1 : NextL LS} {sR : GenSf TM} {nex0 : NextL LS} {sQ : GenSf TM}

/-- The entries of the two copies of `+fork` are normal when those of the need are. -/
theorem ForkedL.normE (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hn : NormE laz) : NormE l0 ∧ NormE l1 := by
  have hned : ∀ d ∈ L, NoPNN d.ned := fun d hd =>
    hn ⟨d.ob, ⟨d.ned, d.lok⟩, A 0⟩ ((F.ents (A 0)).old.mem_iff.2 (by
      unfold oldReqs; exact List.mem_map.2 ⟨d, hd, rfl⟩))
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((F.ents (A 0)).new0.mem_iff.1 hq)
    exact (F.spun.shape d hd).1.noPNN (hned d hd)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((F.ents (A 0)).new1.mem_iff.1 hq)
    exact (F.spun.shape d hd).2.noPNN (hned d hd)

/-- The blocks of the entries of the two copies of `+fork` are below `bo-gen` and have tags. -/
theorem ForkedL.etag (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) :
    (∀ q ∈ entries (A 0) l0, (HoonMap.get gF.tags q.o).isSome = true ∧ q.o < gF.bo) ∧
    (∀ q ∈ entries (A 0) l1, (HoonMap.get gF.tags q.o).isSome = true ∧ q.o < gF.bo) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((F.ents (A 0)).new0.mem_iff.1 hq)
    obtain ⟨t, _, h0, _⟩ := F.spun.tags_kid d hd
    exact ⟨by show (HoonMap.get gF.tags d.k0).isSome = true; rw [h0]; rfl,
      ((F.spun.lab d hd).2 d.k0 (by simp [LinkD.news])).2⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((F.ents (A 0)).new1.mem_iff.1 hq)
    obtain ⟨t, _, _, h1⟩ := F.spun.tags_kid d hd
    exact ⟨by show (HoonMap.get gF.tags d.k1).isSome = true; rw [h1]; rfl,
      ((F.spun.lab d hd).2 d.k1 (by simp [LinkD.news])).2⟩

/-- **The shape of the code of the no branch, and what the two branches assume of the state**, from the static
law of the run of r: the state after `+fork` with the new id has the static part of a well formed state (`StatPre`
toward the no copy), the no branch leaves `Struct` and `StatOK`, and after it no block defines a register of the
yes copy (`StatPre` toward the yes copy). -/
theorem ForkedL.stat1 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L)
    {rr : CGoalL LS → List Nat → CMS TM (NextL LS)} (Sr : StatLaw rr)
    (h1 : rr (CGoalL.next l1 (jmp0 (s.g.bo + 1))) (gF.id :: region) ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ =
      some (nex1, sR))
    (hsfR : softFree sR = true) (hok : StOK s) (hG : GoalN s laz th)
    (hpre : StatPre s (CGoalL.next laz th) region) :
    StatPre ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ (CGoalL.next l1 (jmp0 (s.g.bo + 1))) (gF.id :: region) ∧
    Struct { gF with id := gF.id + 1 } sR.g [l1] (· = s.g.bo + 1) (gF.id :: region) nex1 ∧ StatOK sR.g ∧
    StatPre sR (CGoalL.next l0 (jmp0 s.g.bo)) (gF.id :: region) := by
  have hstI := F.statOK hok hpre.st hG
  have hNA := hpre.norm laz (List.mem_singleton.2 rfl)
  have hNE := F.normE hNA.2
  have hidF : ∀ i ∈ gF.id :: region, i < gF.id + 1 := fun i hi => by
    rcases List.mem_cons.1 hi with h | h
    · omega
    · have := hpre.rid i h
      have := F.id_eq
      omega
  have hokI : StOK (⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ : GenSf TM) := by
    have h := F.ok hG
    exact ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses⟩
  have G1F := F.goal1 hok hG
  have hpre1 : StatPre ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩ (CGoalL.next l1 (jmp0 (s.g.bo + 1)))
      (gF.id :: region) :=
    ⟨hstI, hidF, fun d ⟨l, hl, hd⟩ => by
      rw [List.mem_singleton.1 hl] at hd
      exact F.undef hok hG (by have := (F.regs_range (Or.inr hd)).1; omega),
      fun l hl => (by rw [List.mem_singleton.1 hl]; exact ⟨by rw [F.sure1]; exact F.forked.sh1.noPNN hNA.1, hNE.2⟩),
      fun l hl => (by rw [List.mem_singleton.1 hl]; exact F.keys.2),
      fun l hl q hq => (by rw [List.mem_singleton.1 hl] at hq; exact (F.etag.2 q hq).1)⟩
  obtain ⟨S1, hstR⟩ := Sr _ (gF.id :: region) _ sR nex1 h1 hsfR hokI
    ⟨G1F.th_args, G1F.th_blk, G1F.ent, G1F.regs, G1F.nodup, G1F.ncond⟩ hpre1
  exact ⟨hpre1, S1, hstR, hstR, fun i hi => Nat.lt_of_lt_of_le (hidF i hi) S1.loc.id_le, fun d ⟨l, hl, hd⟩ => by
    rw [List.mem_singleton.1 hl] at hd
    intro x b hb hdb
    obtain ⟨x0, b0, _, hb0, hd0⟩ := S1.dfr x b hb d hdb (F.regs_range (Or.inl hd)).2 (fun ⟨l', hl', hd'⟩ => by
      rw [List.mem_singleton.1 hl'] at hd'
      exact F.apart01 hd hd')
    exact F.undef hok hG (by have := (F.regs_range (Or.inl hd)).1; omega) x0 b0 hb0 hd0,
    fun l hl => (by rw [List.mem_singleton.1 hl]; exact ⟨by rw [F.sure0]; exact F.forked.sh0.noPNN hNA.1, hNE.1⟩),
    fun l hl => (by rw [List.mem_singleton.1 hl]; exact F.keys.1),
    fun l hl q hq => by
      rw [List.mem_singleton.1 hl] at hq
      obtain ⟨h1, h2⟩ := F.etag.1 q hq
      rw [S1.loc.tags q.o h2]; exact h1⟩

set_option maxHeartbeats 3200000 in
/-- **The shape of the code after the two branches**: one segment from the `then`s of the two branches to the
goal's target.  The segment of `+fork` (`ForkedL.struct`), then the no branch and the yes branch, each a later
step whose entry blocks are kids of the links, blocks that `+fork` made beside its segment (`StructP.seq1`).
The registers `T`, not made yet, stay requests at the join. -/
theorem ForkBr.struct (FB : ForkBr env code q r s gF laz th region l0 l1 n0 n1 gm L nex1 sR nex0 sQ)
    (hok : StOK s) (hst : StatOK s.g) (hG : GoalN s laz th)
    (hund : ∀ d ∈ flattenNeed laz.sure.ned, Undef s.g d)
    (S1 : Struct { gF with id := gF.id + 1 } sR.g [l1] (· = s.g.bo + 1) (gF.id :: region) nex1)
    (S0 : Struct sR.g sQ.g [l0] (· = s.g.bo) (gF.id :: region) nex0)
    (T : Nat → Prop) (hT : ∀ d, T d → sQ.g.re ≤ d) :
    StructP s.g sQ.g (EntOf [laz]) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
      (fun h => h = nex0.th.there ∨ h = nex1.th.there) (fun x d => x = s.g.bo + 2 ∧ T d)
      (fun d => SurOf [laz] d ∨ T d) := by
  have F := FB.F
  have P1 := FB.P1
  have P0 := FB.P0
  have hbF := F.bounds
  have hb1 : gF.bo ≤ sR.g.bo := P1.bo_le
  have hr1 : gF.re ≤ sR.g.re := P1.re_le
  have hb0 := P0.bo_le
  have hr0 := P0.re_le
  have hsuf : region <:+ gF.id :: region := List.suffix_cons _ _
  have hlt : ∀ d, SurOf [laz] d → d < s.g.re := fun d hd =>
    hG.regs d (mem_lazyRegs.2 (Or.inl (surOf_one.1 hd)))
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have htgt : ∀ t, t = th.there → t < s.g.bo := fun t ht => by rw [ht]; exact htt
  have htm : gm.tags = s.g.tags := F.forked.tags
  have hkid : ∀ d ∈ L, ∃ t, HoonMap.get s.g.tags d.ob = some t ∧ HoonMap.get gF.tags d.k0 = some t ∧
      HoonMap.get gF.tags d.k1 = some t := fun d hd => by
    obtain ⟨t, a, b, c⟩ := F.spun.tags_kid d hd
    exact ⟨t, by rw [← htm]; exact a, b, c⟩
  have reg0 : ∀ d, RegOf [l0] d → s.g.re < d ∧ d < gF.re := fun d ⟨l, hl, hd⟩ => by
    rw [List.mem_singleton.1 hl] at hd
    exact F.regs_range (Or.inl hd)
  have reg1 : ∀ d, RegOf [l1] d → s.g.re < d ∧ d < gF.re := fun d ⟨l, hl, hd⟩ => by
    rw [List.mem_singleton.1 hl] at hd
    exact F.regs_range (Or.inr hd)
  have sur0 : ∀ d, SurOf [l0] d → s.g.re < d ∧ d < gF.re := fun d ⟨l, hl, hd⟩ =>
    reg0 d ⟨l, hl, mem_lazyRegs.2 (Or.inl hd)⟩
  have sur1 : ∀ d, SurOf [l1] d → s.g.re < d ∧ d < gF.re := fun d ⟨l, hl, hd⟩ =>
    reg1 d ⟨l, hl, mem_lazyRegs.2 (Or.inl hd)⟩
  have hO1 : ∀ d, (OutDf ({ gF with id := gF.id + 1 } : Gen TM) sR.g (gF.id :: region) d ∨ SurOf [l1] d) →
      s.g.re < d ∧ d < sR.g.re := fun d hd => by
    rcases hd with ⟨k, tag, hk, hn, _⟩ | hd
    · have h2 : d < sR.g.re := (P1.ok.cond k _ hk).2
      rcases S1.cdef k (d, tag) hk hn with h | h
      · have h' : gF.re ≤ d := h
        exact ⟨by omega, h2⟩
      · exact ⟨(sur1 d h).1, h2⟩
    · have := sur1 d hd
      omega
  have hO0 : ∀ d, (OutDf sR.g sQ.g (gF.id :: region) d ∨ SurOf [l0] d) → s.g.re < d ∧ d < sQ.g.re :=
    fun d hd => by
      rcases hd with ⟨k, tag, hk, hn, _⟩ | hd
      · have h2 : d < sQ.g.re := (P0.ok.cond k _ hk).2
        rcases S0.cdef k (d, tag) hk hn with h | h
        · have h' : sR.g.re ≤ d := h
          exact ⟨by omega, h2⟩
        · exact ⟨(sur0 d h).1, h2⟩
      · have := sur0 d hd
        omega
  obtain ⟨SF, GF⟩ := F.struct hok hst hG hund region T (fun d hd => by have := hT d hd; omega)
  have S1' := S1.region_mono hsuf
  have S0' := S0.region_mono hsuf
  -- the no branch
  obtain ⟨A1, M2, hM2, GA1⟩ := StructP.seq1 (sa := s) (sb := ⟨{ gF with id := gF.id + 1 }, s.soft, s.sofp⟩) (sc := sR)
    (Hd := fun h => h = nex1.th.there ∨ h = s.g.bo) (R := fun x d => x = s.g.bo + 2 ∧ T d)
    (O := fun d => SurOf [laz] d ∨ T d) (L := T) hok FB.okI P1.ok SF GF S1'
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := (F.ent1 x).1 hx
      have := (F.kid_range hd).2.1
      exact ⟨by omega, fun h => by
        have h' : d.k1 = s.g.bo ∨ d.k1 = s.g.bo + 1 ∨ d.k1 = s.g.bo + 2 := h
        omega⟩)
    (fun x t hx ht => by
      obtain ⟨d, hd, rfl⟩ := (F.ent1 x).1 hx
      obtain ⟨t', a, _, c⟩ := hkid d hd
      have ht' : HoonMap.get gF.tags d.k1 = some t := ht
      rw [c] at ht'
      obtain rfl := Option.some.inj ht'
      exact Or.inr ⟨d.ob, (F.link hd).2.1, a⟩)
    htgt (fun t ht => Or.inr ht) (fun h hh => Or.inl hh) (fun h hh => hh.imp id Or.inl)
    (fun r hr => Or.inl (by have := (reg1 r hr).1; omega))
    (fun d hd hr => by
      exfalso
      have := reg1 d hr
      rcases hd with h | h
      · have := hlt d h; omega
      · have := hT d h; omega)
    (fun d hd => Or.inl (by have := (sur1 d hd).1; omega))
    (fun d hd => Or.inr ⟨hd, hd.elim (fun h => Or.inl (by have := hlt d h; show d < gF.re; omega)) Or.inr⟩)
    (fun d hd => by have := hT d hd; omega)
    (fun x d hd hr => by
      obtain ⟨q', hq', _, hdq⟩ := hr
      have := (P1.regs d (about_regs hq' d hdq)).2
      have := hT d hd
      omega)
    (fun x d _ hr => Or.inr ⟨hr, fun h2 => by have := hO1 d h2; have := hT d hr.2; omega⟩)
    (fun x d hd h2 _ => by
      exfalso
      have := hO1 d h2
      rcases hd with h | h
      · have := hlt d h; omega
      · have := hT d h; omega)
    (fun x d _ hr => Or.inl hr) (fun h hh hn d hd => ⟨hd, fun x hr => hr⟩)
    (fun d _ h hr hh _ => by
      have h1 : h = s.g.bo + 2 := hr.1
      have h2 : h = s.g.bo ∨ h = s.g.bo + 1 := hh
      omega)
  -- the yes branch
  have A2 := (StructP.seq1 (sa := s) (sb := sR) (sc := sQ)
    (Hd := fun h => h = nex0.th.there ∨ h = nex1.th.there) (R := fun x d => x = s.g.bo + 2 ∧ T d)
    (O := fun d => SurOf [laz] d ∨ T d) (L := T) hok P1.ok P0.ok A1 GA1 S0'
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := (F.ent0 x).1 hx
      have := (F.kid_range hd).1
      refine ⟨by omega, fun h => ?_⟩
      rcases h with h | h
      · have h' : d.k0 = s.g.bo ∨ d.k0 = s.g.bo + 1 ∨ d.k0 = s.g.bo + 2 := h
        omega
      · have h' : gF.bo ≤ d.k0 := hM2 _ h
        omega)
    (fun x t hx ht => by
      obtain ⟨d, hd, rfl⟩ := (F.ent0 x).1 hx
      obtain ⟨t', a, b, _⟩ := hkid d hd
      have ht' : HoonMap.get gF.tags d.k0 = some t := by
        rw [← ht]; exact (S1.loc.tags d.k0 (F.kid_range hd).1.2).symm
      rw [b] at ht'
      obtain rfl := Option.some.inj ht'
      exact Or.inr ⟨d.ob, (F.link hd).2.1, a⟩)
    htgt (fun t ht => Or.inr ht) (fun h hh => Or.inl hh) (fun h hh => hh.imp id Or.inl)
    (fun r hr => Or.inl (by have := (reg0 r hr).1; omega))
    (fun d hd hr => by
      exfalso
      have := reg0 d hr
      rcases hd with h | h
      · have := hlt d h; omega
      · have := hT d h; omega)
    (fun d hd => Or.inl (by have := (sur0 d hd).1; omega))
    (fun d hd => Or.inr ⟨hd, hd.elim (fun h => Or.inl (by have := hlt d h; omega)) Or.inr⟩)
    hT
    (fun x d hd hr => by
      obtain ⟨q', hq', _, hdq⟩ := hr
      have := (P0.regs d (about_regs hq' d hdq)).2
      have := hT d hd
      omega)
    (fun x d _ hr => Or.inr ⟨hr, fun h2 => by have := hO0 d h2; have := hT d hr.2; omega⟩)
    (fun x d hd h2 _ => by
      exfalso
      have := hO0 d h2
      rcases hd with h | h
      · have := hlt d h; omega
      · have := hT d h; omega)
    (fun x d _ hr => Or.inl hr) (fun h hh hn d hd => ⟨hd, fun x hr => hr⟩)
    (fun d _ h hr _ ht => by
      have h1 : h = s.g.bo + 2 := hr.1
      have := htgt h ht
      omega)).1
  exact A2

end branches

/-! ## 5. The rest of the case after `+sect` -/

/-- A new block that does not define a register leaves it undefined. -/
theorem Undef.emit {s : GenSf TM} {d : Nat} (h : Undef s.g d) (b : Blob) (hb : d ∉ Opt.blockDefs b) :
    Undef (emitS s b).g d := by
  intro x b' hb'
  have hb'' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) x = some b' := hb'
  rw [HoonMap.get_put] at hb''
  split at hb''
  · cases hb''; exact hb
  · exact h x b' hb''

/-- A step defines no old register outside the registers it may name. -/
theorem StructP.undef {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O) {d : Nat}
    (hu : Undef ga d) (hd : d < ga.re) (hn : ¬ Reg d) : Undef gb d := by
  intro x b hb hdb
  obtain ⟨x0, b0, _, hb0, hd0⟩ := S.dfr x b hb d hdb hd hn
  exact hu x0 b0 hb0 hd0

/-- **What the rest of the case after `+sect` assumes**, for the shape of the code: the state `s0` of the start
and the state `sS` after `+sect` are well formed, as is the state with the block that branches on `rc`, where the
need `lazy` of the two branches is a goal; `S` is the shape of the code up to `sS`, with the blocks `yes` and
`nuh` as heads and no request left.  `hO`: a register accounted for before is old and is not `rc`; `rcu`: no
block defines `rc`; `LO`, `Lent`, `Ltag`: the registers of `lazy` are not accounted for and are allowed for the
step, its entries are in blocks the step may change, with tags that end in the region or are tags of such blocks
before. -/
structure TailPre (s0 sS : GenSf TM) (rc yes nuh : Nat) (lazy : Lazy LS) (region : List Nat)
    (Ent Reg Sur tgt O : Nat → Prop) : Prop where
  ok0 : StOK s0
  okS : StOK sS
  stS : StatOK sS.g
  ok5 : StOK (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩)
  G5 : GoalN (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) lazy (jmp0 sS.g.bo)
  S : StructP s0.g sS.g Ent Reg Sur tgt region (fun h => h = yes ∨ h = nuh) (fun _ _ => False) O
  tgt : ∀ t, tgt t → t < s0.g.bo
  hO : ∀ d, O d → d < sS.g.re ∧ d ≠ rc
  rid : ∀ i ∈ region, i < s0.g.id
  rc0 : s0.g.re ≤ rc
  rcS : rc < sS.g.re
  rcn : HoonMap.get sS.g.cond rc = none
  rcu : Undef sS.g rc
  LO : ∀ x ∈ lazyRegs lazy, ¬ O x ∧ x ≠ rc ∧ (s0.g.re ≤ x ∨ Reg x)
  Lent : ∀ q ∈ entries (A 0) lazy, s0.g.bo ≤ q.o ∨ Ent q.o
  Ltag : ∀ q ∈ entries (A 0) lazy, ∀ t, HoonMap.get sS.g.tags q.o = some t →
    region <:+ t ∨ ∃ x, Ent x ∧ HoonMap.get s0.g.tags x = some t

set_option maxHeartbeats 1600000 in
/-- **The block that branches and `+lazy-shut`, statically** (Hoon lines 4275 to 4277).  The block is a new head
(`StructP.head`); `+lazy-shut` does nothing or is `+kern` at the block (`StructP.kern`), whose register `K` is
then the one request there.  No block defines `rc` after. -/
theorem six_fork_shut_stat {s0 sS : GenSf TM} {rc yes nuh : Nat} {lazy : Lazy LS} {region : List Nat}
    {Ent Reg Sur tgt O : Nat → Prop} (TP : TailPre s0 sS rc yes nuh lazy region Ent Reg Sur tgt O)
    {lazy' : Lazy LS} {s5' : GenSf TM}
    (hshut : liftS (lazyShut sS.g.bo lazy) (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) =
      some (lazy', s5')) :
    ∃ K : Nat → Prop,
    StructP s0.g s5'.g Ent Reg Sur tgt region (· = sS.g.bo) (fun x d => x = sS.g.bo ∧ K d)
      (fun d => O d ∨ K d) ∧ StatOK s5'.g ∧
    (∀ d, K d → sS.g.re ≤ d ∧ d < s5'.g.re ∧ d ∈ flattenNeed lazy'.sure.ned) ∧
    (∀ t, ∀ q ∈ about (A 0) t lazy', ∀ d ∈ flattenNeed q.sur.ned, (K d ∧ q.o = t) ∨ d ∈ lazyRegs lazy) ∧
    (∀ k e, HoonMap.get s5'.g.cond k = some e → HoonMap.get sS.g.cond k = some e ∨ K e.1) ∧
    Undef s5'.g rc := by
  obtain ⟨hok0, hokS, hstS, hok5, hG5, S, htgt, hO, hrid, hrc0, hrcS, hrcn, hrcu, hLO, hLent, hLtag⟩ := TP
  have hle := S.loc.bo_le
  -- the block that branches
  have hbrR : ∀ r ∈ blobRegs (⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩ : Blob), r = rc := fun r hr => by
    simpa [blobRegs, Opt.finRegs, Opt.jmpRegs, jmp0] using hr
  have H5 := StructP.head (Hd := (· = sS.g.bo)) (R := fun _ _ => False) hokS hstS S
    ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩ htgt
    (fun t ht => by simpa [finTargets, jmp0] using ht) (fun h hh => Or.inl hh)
    (fun r hr => Or.inl (by rw [hbrR r hr]; exact hrc0)) (fun r hr => by rw [hbrR r hr]; exact hrcn)
    (fun _ _ _ h => h.elim) (fun _ _ _ _ _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
  have hst5 : StatOK (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g :=
    hstS.emit _ (fun r hr => by simp [Opt.blockDefs, Opt.getJmps, Opt.jmpRegs, jmp0] at hr)
  have hund5 : Undef (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g rc :=
    hrcu.emit _ (by simp [Opt.blockDefs])
  -- `+lazy-shut`: nothing, or `+kern` at the block; `K` is the register of `+kern`
  rcases shut_open hshut with ⟨rfl, rfl⟩ | ⟨r, gb, hk, rfl, rfl⟩
  · exact ⟨fun _ => False,
      H5.congrR (fun d hd => hd.elim id False.elim) (fun _ _ _ => ⟨False.elim, fun h => h.2⟩),
      hst5, fun _ h => h.elim, fun t q hq d hd => Or.inr (about_regs hq d hd), fun k e h => Or.inl h, hund5⟩
  · obtain ⟨rfl, Kk, w⟩ := kern_stat hk hok5.nodrop (fun k e h => (hok5.cond k e h).1)
    have H5' : StructP s0.g (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩).g Ent Reg Sur tgt region
        (· = sS.g.bo)
        (fun x d => (∃ q ∈ about (A 0) sS.g.bo lazy, q.o = x ∧ d ∈ flattenNeed q.sur.ned) ∨ False) O :=
      H5.congrR (fun _ h => h) (fun x d hd => ⟨False.elim, fun h => by
        rcases h with ⟨q, hq, _, hdq⟩ | h
        · exact (hLO d (about_regs hq d hdq)).1 hd
        · exact h⟩)
    obtain ⟨-, K1⟩ := StructP.kern (Rr := fun _ _ => False) hok0 hok5 H5' hk hle htgt hLent
      (fun x hx => ⟨hG5.regs x hx, (hLO x hx).2.2⟩) hG5.ncond hLtag
      (fun d hd => (hO d hd).1) (fun _ _ h => h.elim)
    have hre2 : sS.g.re + 1 ≤ gb.re := w.re_le
    refine ⟨(· = sS.g.re),
      K1.congrR (fun _ h => h) (fun x d _ => ⟨fun h => h.elim id False.elim, Or.inl⟩),
      StatOK.kern hok5 hst5 hk hG5.ncond hG5.regs, fun d hd => ?_, fun t q hq d hdq => ?_,
      fun k e h => ?_, ?_⟩
    · have hd' : d = sS.g.re := hd
      refine ⟨by omega, by show d < gb.re; omega, ?_⟩
      show d ∈ flattenNeed (Need.this sS.g.re)
      rw [hd']; simp [flattenNeed]
    · rw [about_eq, entries_ofSure] at hq
      have hq' := List.mem_singleton.1 hq
      subst hq'
      have hdq' : d ∈ flattenNeed (Need.this sS.g.re) := hdq
      exact Or.inl ⟨by simpa [flattenNeed] using hdq', rfl⟩
    · rcases w.pnew k e h with h3 | ⟨_, _, h3, _⟩
      · exact Or.inl h3
      · exact Or.inr h3
    · exact kern_undef hok5 hk (Nat.le_of_lt hrcS) (fun _ => hund5) (fun h => (hLO rc h).2.1 rfl)

/-- What the test assumes of the state after `+lazy-shut` (`StatPre` toward the register `rc`). -/
theorem TailPre.pre5 {s0 sS : GenSf TM} {rc yes nuh : Nat} {lazy : Lazy LS} {region : List Nat}
    {Ent Reg Sur tgt O : Nat → Prop} (TP : TailPre s0 sS rc yes nuh lazy region Ent Reg Sur tgt O)
    {lazy' : Lazy LS} {s5' : GenSf TM}
    (hshut : liftS (lazyShut sS.g.bo lazy) (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) =
      some (lazy', s5')) :
    StatPre s5' (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)) region := by
  obtain ⟨K, A5, hst5', -, -, -, hund5'⟩ := six_fork_shut_stat TP hshut
  exact StatPre.of_sure hst5' (fun i hi => Nat.lt_of_lt_of_le (TP.rid i hi) A5.loc.id_le) (fun d ⟨l, hl, hd⟩ => by
    rw [List.mem_singleton.1 hl] at hd
    rw [mem_regs_this hd]; exact hund5') (by simp [NoPNN])

set_option maxHeartbeats 3200000 in
/-- **The rest of the case after `+sect`, statically** (Hoon lines 4275 to 4285): the block that branches on the
register `rc`, `+lazy-shut` of the need `lazy` of the branches at it, the test toward `[%next this+rc o]`,
`+copy`.  `S` is the shape of the code up to the state after `+sect`, with the blocks `yes` and `nuh` as heads
and no request left.  The block is a new head (`StructP.head`); `+lazy-shut` does nothing or is `+kern` at the
block (`StructP.kern`), whose register `K` is then the one request there; the test is a later step toward the
block (`StructP.seq0`); the two needs are pending at the `then` of the test (`StructP.rehead`); `+copy`
(`StructP.copy`).  Accounted for after: the registers of before, `rc` (the test defines it), and the `def`s of
the proxies made since for blocks outside the region.

`hO`: a register accounted for before is old and is not `rc`; `hrcu`: no block defines `rc`; `hLO`, `hLent`,
`hLtag`: the registers of `lazy` are not accounted for and are allowed for the step, its entries are in blocks
the step may change, with tags that end in the region or are tags of such blocks before. -/
theorem six_fork_tail_stat (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (Sp : StatLaw rp) (region : List Nat)
    {s0 sS : GenSf TM} {rc yes nuh : Nat} {lazy lazy' : Lazy LS} {s5' s6 : GenSf TM} {nexCond : NextL LS}
    {Ent Reg Sur tgt O : Nat → Prop} (TP : TailPre s0 sS rc yes nuh lazy region Ent Reg Sur tgt O)
    (TMd : TailMid sS s5' s6 rc yes nuh lazy lazy' region nexCond)
    (hshut : liftS (lazyShut sS.g.bo lazy) (emitS sS ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩) =
      some (lazy', s5'))
    (hc : rp (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)) region s5' =
      some (nexCond, s6))
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (copyL nexCond lazy') s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) :
    StructP s0.g s7.g Ent Reg Sur tgt region (· = nex.th.there) (ReqAt nex)
      (fun d => O d ∨ d = rc ∨ OutDf sS.g s7.g region d) ∧ StatOK s7.g := by
  obtain ⟨K, A5, hst5', hK, hKq, hKc, hund5'⟩ := six_fork_shut_stat TP hshut
  have hpre5 := TP.pre5 hshut
  obtain ⟨hok0, hokS, hstS, hok5, hG5, S, htgt, hO, hrid, hrc0, hrcS, hrcn, hrcu, hLO, hLent, hLtag⟩ := TP
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf7
  have hle := S.loc.bo_le
  have hre := S.loc.re_le
  have PC := TMd.PC
  have CP := TMd.CP
  have hLlt : ∀ x ∈ lazyRegs lazy, x < sS.g.re := fun x hx => hG5.regs x hx
  have hthis : ∀ d, d ∈ flattenNeed (Need.this rc) → d = rc := fun d hd => by simpa [flattenNeed] using hd
  have hre5 : sS.g.re ≤ s5'.g.re := TMd.SP.re_le
  have hb5 : s5'.g.bo = sS.g.bo + 1 := TMd.SP.bo
  -- the test
  obtain ⟨S2, hst6⟩ := Sp (CGoalL.next (ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 sS.g.bo)) region s5' s6
    nexCond hc hsf6 TMd.SP.ok TMd.GC hpre5
  have S2' := Struct.sure S2
  have hOut : ∀ d, OutDf s5'.g s6.g region d → s5'.g.re ≤ d ∨ d = rc := fun d ⟨k, tag, h1, h2, _⟩ => by
    rcases S2'.cdef k (d, tag) h1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (hthis d h)
  -- a register of the need of the branches is not accounted for
  have hLno : ∀ x ∈ lazyRegs lazy, ¬ ((O x ∨ K x) ∨ (OutDf s5'.g s6.g region x ∨ x = rc)) := fun x hx h => by
    have h1 := hLlt x hx
    have h2 := hLO x hx
    rcases h with (h | h) | h | h
    · exact h2.1 h
    · have := (hK x h).1; omega
    · rcases hOut x h with h | h
      · omega
      · exact h2.2.1 h
    · exact h2.2.1 h
  have H6 := StructP.seq0 (Hd := (· = nexCond.th.there))
    (R := fun x d => ReqAt nexCond x d ∨ (x = sS.g.bo ∧ K d))
    (O := fun d => (O d ∨ K d) ∨ (OutDf s5'.g s6.g region d ∨ d = rc))
    hok0 TMd.SP.ok PC.ok A5 S2' htgt (fun t ht => ht) (fun h hh => hh) (fun h hh => Or.inl hh)
    (fun r hr => Or.inl (by rw [hthis r hr]; exact hrc0)) (fun d _ hr => Or.inr hr)
    (fun d hd => Or.inl (by rw [hthis d hd]; exact hrc0))
    (fun d hd => by
      rcases hd with (hd | hd) | hd | hd
      · exact Or.inr ⟨Or.inl hd, by have := (hO d hd).1; omega⟩
      · exact Or.inr ⟨Or.inr hd, (hK d hd).2.1⟩
      · exact Or.inl (Or.inl hd)
      · exact Or.inl (Or.inr (by rw [hd]; simp [flattenNeed])))
    (fun x d _ hr => by
      rcases hr with ⟨q, hq, hqo, hdq⟩ | ⟨hx, hd⟩
      · refine Or.inl ⟨⟨q, hq, hqo, hdq⟩, ?_⟩
        rcases (PC.regs d (about_regs hq d hdq)).1 with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [mem_regs_this h]; simp [flattenNeed])
      · refine Or.inr ⟨⟨hx, hd⟩, fun h2 => ?_⟩
        have := hK d hd
        rcases h2 with h2 | h2
        · rcases hOut d h2 with h | h <;> omega
        · have := hthis d h2; omega)
    (fun x d _ _ hr => Or.inl hr) (fun x d _ hr => Or.inl (Or.inr hr)) (fun h hh hn => (hn hh).elim)
    (fun d _ h _ hh ht => by
      have := htgt h ht
      have : h = sS.g.bo := hh
      omega)
  -- both needs are pending at the `then` of the test
  have hex6 : ∀ h, h = nexCond.th.there → (HoonMap.get s6.g.blocks h).isSome = true := fun h hh => by
    obtain ⟨b, hb, _⟩ := PC.th_blk
    rw [get_unpM] at hb
    rw [hh]
    cases e : HoonMap.get s6.g.blocks nexCond.th.there with
    | none => rw [e] at hb; cases hb
    | some _ => rfl
  have H6' : StructP s0.g s6.g Ent Reg Sur tgt region (· = nexCond.th.there)
      (fun x d => ReqAt nexCond x d ∨
        ∃ q ∈ about (A 0) nexCond.th.there lazy', q.o = x ∧ d ∈ flattenNeed q.sur.ned)
      (fun d => (O d ∨ K d) ∨ (OutDf s5'.g s6.g region d ∨ d = rc)) :=
    H6.rehead hex6
      (fun d hd => by
        by_cases hKd : K d
        · exact Or.inr (fun h hh => Or.inr ⟨_, about_o, hh.symm, (hK d hKd).2.2⟩)
        · exact Or.inl (fun x hr => hr.elim Or.inl (fun h => (hKd h.2).elim)))
      (fun x d hd hr => by
        rcases hr with hr | ⟨q, hq, hqo, hdq⟩
        · exact Or.inl (Or.inl hr)
        · rcases hKq _ q hq d hdq with ⟨_, h⟩ | h
          · exact Or.inr (hqo.symm.trans h)
          · exact (hLno d h hd).elim)
  -- `+copy`
  obtain ⟨g7, hcp, rfl⟩ := liftS_some hlast
  have hnt : ¬ tgt nexCond.th.there := fun ht => by
    have := htgt _ ht
    rcases PC.th_new with h | h
    · omega
    · have h' : nexCond.th.there = sS.g.bo := h
      omega
  have S7 := StructP.copy PC.ok hst6 H6' hcp CP htgt
    (fun x hx => by
      rcases hx with hx | hx
      · rcases (PC.regs x hx).1 with h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by rw [mem_regs_this h]; exact hrc0)
      · have hx' : x ∈ regsOf (about (A 0) 0 lazy') := hx
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx'
        rcases hKq 0 q hq x hxq with ⟨h, _⟩ | h
        · exact Or.inl (by have := (hK x h).1; omega)
        · exact (hLO x h).2.2)
    (fun _ _ => hnt)
    (fun q hq => by
      rcases TMd.SP.shape with h | ⟨r, h, _⟩
      · rw [h] at hq; exact hLent q hq
      · rw [h] at hq; cases hq)
    (fun d hd => by
      have := PC.re_le
      rcases hd with (hd | hd) | hd | hd
      · have := (hO d hd).1; omega
      · have := (hK d hd).2.1; omega
      · obtain ⟨k, tag, h1, _⟩ := hd
        exact (PC.ok.cond k _ h1).2
      · omega)
  have hco := copy_cond hcp PC.ok CP
  refine ⟨S7.congrR ?_ (fun _ _ _ => Iff.rfl), StatOK.copy PC.ok hst6 hcp CP⟩
  rintro d (hd | hd | ⟨k, tag, h7, hn, hnr⟩)
  · exact Or.inl (Or.inl hd)
  · exact Or.inr (Or.inr hd)
  · have h7' : HoonMap.get g7.cond k = some (d, tag) := h7
    rw [hco] at h7'
    cases e : HoonMap.get s5'.g.cond k with
    | none => exact Or.inr (Or.inl ⟨k, tag, h7', e, hnr⟩)
    | some e1 =>
      have h6 : HoonMap.get s6.g.cond k = HoonMap.get s5'.g.cond k :=
        S2.loc.cond k (TMd.SP.ok.cond k e1 e).1 (fun h => h)
      rw [h6, e] at h7'
      obtain rfl := Option.some.inj h7'
      rcases hKc k _ e with h | h
      · rw [hn] at h; cases h
      · exact Or.inl (Or.inr h)

/-! ## 6. The case on the path of `+fork` -/

theorem foldl_del_get {ν : Type} (k : Nat) : ∀ (l : List Nat) (a : TM ν), k ∉ l →
    HoonMap.get (l.foldl HoonMap.del a) k = HoonMap.get a k
  | [], _, _ => rfl
  | x :: l, a, h => by
    rw [List.foldl_cons, foldl_del_get k l _ (fun h' => h (List.mem_cons_of_mem _ h')), HoonMap.get_del,
      if_neg (fun e => h (by rw [e]; exact List.mem_cons_self ..))]

/-- `~(dif by a) b` has every entry of `a` whose key is not in `b`. -/
theorem difM_get {ν : Type} (a b : TM ν) (k : Nat) (e : ν) (ha : HoonMap.get a k = some e)
    (hb : HoonMap.get b k = none) : HoonMap.get (difM a b) k = some e := by
  show HoonMap.get ((HoonMapKeys.keys b).foldl HoonMap.del a) k = some e
  rw [foldl_del_get k _ a (fun h => by
    have := (HoonMapKeys.mem_keys b k).1 h
    rw [hb] at this; cases this)]
  exact ha

set_option maxHeartbeats 3200000 in
/-- **The path of `+fork` after its steps: (RUN) and the shape of the code**, with no soft call open in the final
state, from (RUN) and the static law of the three runs.  `PostN` and `RunEqN` are `six_fork_main`, whose
hypotheses on the shape of the two branches come from the static law of the runs of q and r (`ForkedL.stat1`):
the static law of an earlier call gives what (RUN) of the next call assumes of the state (`StatPre`).

The shape: the segment of `+fork` and the two branches (`ForkBr.struct`), the blocks `yes` and `nuh`
(`StructP.mid`), the threading of `+sect` (`StructP.thread`), the rest (`six_fork_tail_stat`).  A proxy made for
a block outside the region has as its `def` the register forked on (a proxy of `+fork`, read at a kid of a
link), a parameter of the join (a proxy of a branch, threaded by `+sect`), or it was made after `+sect`: a proxy
of a branch that `+sect` leaves has a tag that holds the id of the region of the branches, and the tag of an
entry block of the goal's need does not. -/
theorem stat_six_fork_main (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawNG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (Sp : StatLaw rp) (Sq : StatLaw rq)
    (Sr : StatLaw rr) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    {s : GenSf TM} {g0 g1 : NextL LS} {gF : Gen TM} {nex1 : NextL LS} {sR : GenSf TM} {nex0 : NextL LS}
    {sQ : GenSf TM} {res : Lazy LS × Nat × Nat} {sS : GenSf TM} {lazy : Lazy LS} {o : Nat} {s5 : GenSf TM}
    (st : SixFSteps env.cod rq rr p laz th region s g0 g1 gF nex1 sR nex0 sQ res sS lazy o s5)
    {lazy' : Lazy LS} {s5' : GenSf TM} (hshut : liftS (lazyShut o lazy) s5 = some (lazy', s5'))
    {nexCond : NextL LS} {s6 : GenSf TM}
    (hc : rp (CGoalL.next (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) (jmp0 o)) region s5' = some (nexCond, s6))
    (nex : NextL LS) (s7 : GenSf TM) (hlast : liftS (copyL nexCond lazy') s6 = some (nex, s7))
    (hsf7 : softFree s7 = true) (hok : StOK s) (hG : GoalN s laz th)
    (hpre : StatPre s (CGoalL.next laz th) region) :
    (PostN s s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s s7 nex) ∧
      Struct s.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s.g.bo ≤ nex.th.there := by
  obtain ⟨hsf6, hsf5', hsf5, hsfS, hsfQ, hsfR, hsfI, hsf⟩ := sixF_soft hp hq hr st hshut hc hlast hsf7
  -- `+fork` and the two branches: the static law of an earlier call gives what (RUN) of the next assumes
  obtain ⟨l0, l1, n0, n1, gm, L, rfl, rfl, F⟩ := forkL_forked hok hG st.hf
  obtain ⟨hpre1, S1, hstR, hpre0⟩ := F.stat1 Sr st.h1 hsfR hok hG hpre
  have FB := fork_branches env code rq rr q r hq hr laz th region F st.h1 st.h0 hsfQ hok hG hpre1 hpre0
  obtain ⟨S0, hstQ⟩ := Sq _ (gF.id :: region) sR sQ nex0 st.h0 hsfQ FB.P1.ok FB.G0 hpre0
  have P1 := FB.P1
  have P0 := FB.P0
  have hbF := F.bounds
  have hb1 : gF.bo ≤ sR.g.bo := P1.bo_le
  have hr1 : gF.re ≤ sR.g.re := P1.re_le
  have hb0 := P0.bo_le
  have hr0 := P0.re_le
  have ht0 : nex0.th.there < sQ.g.bo := by
    obtain ⟨b, hb, _⟩ := P0.th_blk; exact unpM_lt P0.ok (by rw [hb]; rfl)
  have ht1 : nex1.th.there < sQ.g.bo := by
    obtain ⟨b, hb, _⟩ := P1.th_blk
    have := unpM_lt P1.ok (by rw [hb]; rfl)
    omega
  obtain ⟨bt, hbt, _⟩ := hG.th_blk
  have htt : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have htgt : ∀ t, t = th.there → t < s.g.bo := fun t ht => by rw [ht]; exact htt
  have hsur : ∀ d, SurOf [laz] d → d < s.g.re := fun d hd =>
    hG.regs d (mem_lazyRegs.2 (Or.inl (surOf_one.1 hd)))
  -- the blocks `yes` and `nuh`
  have hidQ : ∀ i ∈ gF.id :: region, i < sQ.g.id := fun i hi => by
    have h1 : gF.id + 1 ≤ sR.g.id := S1.loc.id_le
    have h0 := S0.loc.id_le
    rcases List.mem_cons.1 hi with h | h
    · omega
    · have := hpre.rid i h
      have := F.id_eq
      omega
  -- the shape of the code up to the state after `+sect`, from what the path hands back
  have mid : ∀ W sM, sM = sixMid sQ nex0.th nex1.th (gF.id :: region) →
      ForkMidPre s gF laz th region n0 n1 sR sQ res sS lazy sM W →
      TailPre s sS s.g.re sQ.g.bo (sQ.g.bo + 1) lazy region (EntOf [laz]) (RegOf [laz]) (SurOf [laz])
        (· = th.there) (fun d => SurOf [laz] d ∨ d ∈ W.map (·.2.2)) ∧
      (∀ d, d ∈ W.map (·.2.2) → sQ.g.re ≤ d ∧ d < sS.g.re) ∧
      StructP s.g sQ.g (EntOf [laz]) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
        (fun h => h = nex0.th.there ∨ h = nex1.th.there) (fun x d => x = s.g.bo + 2 ∧ d ∈ W.map (·.2.2))
        (fun d => SurOf [laz] d ∨ d ∈ W.map (·.2.2)) := by
    intro W sM hsM FM
    have SO := FM.SO
    have hreM : sM.g.re = sQ.g.re := by rw [hsM]; rfl
    have hcM : sM.g.cond = sQ.g.cond := by rw [hsM]; rfl
    have hreS : sS.g.re = sQ.g.re + W.length := by rw [SO.re, hreM]
    -- the registers that `+sect` makes parameters of the join
    have hTr : ∀ d, d ∈ W.map (·.2.2) → sQ.g.re ≤ d ∧ d < sS.g.re := fun d hd => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      obtain ⟨a, b, _⟩ := SO.w e he
      exact ⟨by rw [← hreM]; exact a, b⟩
    -- the segment of `+fork` and the two branches
    have A := FB.struct hok hpre.st hG
      (fun d hd => hpre.undef d ⟨laz, List.mem_singleton.2 rfl, mem_lazyRegs.2 (Or.inl hd)⟩) S1 S0
      (fun d => d ∈ W.map (·.2.2)) (fun d hd => (hTr d hd).1)
    obtain ⟨A5, hstM'⟩ := StructP.mid (rb := gF.id :: region) P0.ok hstQ A P0.th_args P1.th_args ht0 ht1 htgt hidQ
      (List.suffix_cons _ _) (fun x d _ hr ht => by
        have := htgt x ht
        have : x = s.g.bo + 2 := hr.1
        omega)
    have A5' : StructP s.g sM.g (EntOf [laz]) (RegOf [laz]) (SurOf [laz]) (· = th.there) region
        (fun h => h = sQ.g.bo ∨ h = sQ.g.bo + 1) (fun x d => x = s.g.bo + 2 ∧ d ∈ W.map (·.2.2))
        (fun d => SurOf [laz] d ∨ d ∈ W.map (·.2.2)) := by rw [hsM]; exact A5
    have hstM : StatOK sM.g := by rw [hsM]; exact hstM'
    -- the threading of `+sect`
    have hWd : ∀ e ∈ W, s.g.re ≤ e.1 := fun e he => by
      obtain ⟨_, _, k, tag, hm, _⟩ := SO.w e he
      cases hy : e.2.1 with
      | true =>
        rw [hy] at hm
        have hm' : HoonMap.get (difM sM.g.cond sR.g.cond) k = some (e.1, tag) := hm
        obtain ⟨a, b⟩ := get_difM _ _ k _ hm'
        rw [hcM] at a
        rcases S0.cdef k _ a b with h | h
        · have h' : sR.g.re ≤ e.1 := h
          omega
        · have := (F.regs_range (Or.inl (mem_lazyRegs.2 (Or.inl (surOf_one.1 h))))).1
          omega
      | false =>
        rw [hy] at hm
        have hm' : HoonMap.get (difM sR.g.cond gF.cond) k = some (e.1, tag) := hm
        obtain ⟨a, b⟩ := get_difM _ _ k _ hm'
        rcases S1.cdef k _ a b with h | h
        · have h' : gF.re ≤ e.1 := h
          omega
        · have := (F.regs_range (Or.inr (mem_lazyRegs.2 (Or.inl (surOf_one.1 h))))).1
          omega
    have hE0 : s.g.bo ≠ s.g.bo + 2 := by omega
    have hE1 : s.g.bo + 1 ≠ s.g.bo + 2 := by omega
    have B := StructP.thread (sa := s) (sf := sM.soft) FM.okM hstM A5' SO FM.rb0 rfl FM.rb1 rfl FM.rbj rfl rfl
      hE0 hE1 ⟨Nat.le_refl _, by omega, by omega⟩
      (fun y k e h => by
        obtain ⟨a, b⟩ := FM.made y k e h
        exact ⟨a, by omega⟩)
      (fun e he => Or.inl (hWd e he)) (fun h => by rcases h with h | h <;> omega)
    have hstS : StatOK sS.g := SO.statOK (sf := sM.soft) FM.okM hstM FM.rb0 rfl FM.rb1 rfl FM.rbj rfl rfl hE0 hE1
      (fun y k e h => (FM.made y k e h).1)
    -- no block defines the register forked on
    have hrcu : Undef sS.g s.g.re := by
      have hF : Undef ({ gF with id := gF.id + 1 } : Gen TM) s.g.re := F.undef hok hG (Nat.le_refl _)
      have hR : Undef sR.g s.g.re := S1.undef hF (by show s.g.re < gF.re; omega) (fun ⟨l, hl, hd⟩ => by
        rw [List.mem_singleton.1 hl] at hd
        have := (F.regs_range (Or.inr hd)).1
        omega)
      have hQ : Undef sQ.g s.g.re := S0.undef hR (by omega) (fun ⟨l, hl, hd⟩ => by
        rw [List.mem_singleton.1 hl] at hd
        have := (F.regs_range (Or.inl hd)).1
        omega)
      intro x b' hb' hdb
      rcases SO.thrB FM.rb0 rfl FM.rb1 rfl FM.rbj rfl rfl hE0 hE1 x with ⟨h', _⟩ | ⟨b, b'', hb, hb'', hT⟩
      · rw [h'] at hb'; cases hb'
      · rw [hb''] at hb'
        obtain rfl := Option.some.inj hb'
        rcases (hT.2.1 _).1 hdb with h | ⟨_, h⟩
        · rw [hsM, sixMid_raw] at hb
          split at hb
          · cases hb; simp [Opt.blockDefs] at h
          · split at hb
            · cases hb; simp [Opt.blockDefs] at h
            · exact hQ x b hb h
        · have := (hTr _ h).1
          omega
    refine ⟨⟨hok, FM.okS, hstS, FM.ok5, FM.G5, B, htgt, ?hO, hpre.rid, Nat.le_refl _, by omega, FM.rcn, hrcu, ?LO,
      ?Lent, ?Ltag⟩, hTr, A⟩
    case hO =>
      exact
      (fun d hd => by
        rcases hd with hd | hd
        · have := hsur d hd
          exact ⟨by omega, by omega⟩
        · have := hTr d hd
          exact ⟨by omega, by omega⟩)
    case LO =>
      exact
      (fun x hx => by
        have := FM.lreg x hx
        refine ⟨fun h => ?_, by omega, Or.inl (by omega)⟩
        rcases h with h | h
        · have := hsur x h
          omega
        · have := (hTr x h).1
          omega)
    case Lent =>
      exact
      (fun q hq => Or.inl (by have := FM.lbo q hq; omega))
    case Ltag =>
      exact
      (fun q hq t ht => by
        obtain ⟨t', ht', h⟩ := FM.ltag q hq
        rw [ht'] at ht
        obtain rfl := Option.some.inj ht
        rcases h with h | ⟨q', hq', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨q'.o, ⟨laz, List.mem_singleton.2 rfl, q', hq', rfl⟩, h⟩)
  -- the steps of the rest, in the words of the state after `+sect`
  have hrest : ∀ W sM, ForkMidPre s gF laz th region n0 n1 sR sQ res sS lazy sM W →
      o = sS.g.bo ∧ liftS (lazyShut sS.g.bo lazy)
        (emitS sS ⟨[], [], Termin.brn s.g.re (jmp0 sQ.g.bo) (jmp0 (sQ.g.bo + 1))⟩) = some (lazy', s5') := by
    intro W sM FM
    have he := st.he
    rw [FM.yes_eq, FM.nuh_eq, emit_eq sS _ FM.okS.nodrop] at he
    cases he
    exact ⟨rfl, hshut⟩
  -- (RUN) of the path; the state before the test is well formed
  have hEM := six_fork_main env code rp rq rr p q r hp hq hr laz th region st hshut hc nex s7 hlast hsf7
    hok hG FB S1 S0 hstR.prox hstQ.prox hstQ.prox2 (fun W sM hsM FM => by
      obtain ⟨ho, hshut'⟩ := hrest W sM FM
      rw [ho]
      exact (mid W sM hsM FM).1.pre5 hshut')
  obtain ⟨W, sM, hsM, FM0⟩ := hEM.2.2.1
  have FM := FM0.pre
  obtain ⟨TP, hTr, A⟩ := mid W sM hsM FM
  obtain ⟨ho, hshut'⟩ := hrest W sM FM
  subst ho
  have SO := FM.SO
  have hcM : sM.g.cond = sQ.g.cond := by rw [hsM]; rfl
  -- the rest of the case
  obtain ⟨S7, hst7⟩ := six_fork_tail_stat rp Sp region TP FM0.tail hshut' hc nex s7 hlast hsf7
  refine ⟨⟨hEM.1, hEM.2.1⟩, ?_⟩
  refine ⟨S7.congrR ?_ (fun _ _ _ => Iff.rfl), hst7, hEM.2.2.2⟩
  rintro d (⟨k, tag, h7, hn, hnr⟩ | hd)
  · cases e : HoonMap.get sS.g.cond k with
    | none => exact Or.inr (Or.inr ⟨k, tag, h7, e, hnr⟩)
    | some e1 =>
      -- the proxy is a proxy after `+sect`
      have h : HoonMap.get sS.g.cond k = some (d, tag) := by
        rcases FM0.tcond k _ h7 with h | h
        · exact h
        · have := (FM.okS.cond k e1 e).1
          omega
      rw [e] at h
      obtain rfl := Option.some.inj h
      by_cases hmk : ∃ y d' tag', HoonMap.get (sectMade sM.g gF.cond sR.g.cond y) k = some (d', tag') ∧
          tag'.any (· == gF.id) = false
      · -- threaded: its `def` is a parameter of the join
        obtain ⟨y, d', tag', hm, hany⟩ := hmk
        obtain ⟨t, y', hw, hc'⟩ := SO.cond_in y k d' tag' hm hany
        rw [e] at hc'
        have hd : d = t := congrArg Prod.fst (Option.some.inj hc')
        exact Or.inl (Or.inr (List.mem_map.2 ⟨_, hw, hd.symm⟩))
      · -- as after the branches
        have hout : HoonMap.get sS.g.cond k = HoonMap.get sM.g.cond k := SO.cond_out k (fun y d' tag' hm => by
          cases h : tag'.any (· == gF.id) with
          | true => rfl
          | false => exact (hmk ⟨y, d', tag', hm, h⟩).elim)
        have eQ : HoonMap.get sQ.g.cond k = some (d, tag) := by rw [← hcM, ← hout]; exact e
        rcases A.ctag k (d, tag) eQ hn with h | ⟨x, _, hx⟩
        · exact (hnr h).elim
        -- its tag is the tag of an entry block of the goal's need: it does not hold the id of the region
        have hany : tag.any (· == gF.id) = false := by
          cases h : tag.any (· == gF.id) with
          | false => rfl
          | true =>
            obtain ⟨i, hi, hie⟩ := List.any_eq_true.1 h
            have hie' : i = gF.id := by simpa using hie
            have := hpre.st.tagb x tag hx i hi
            have := F.id_eq
            omega
        cases eF : HoonMap.get gF.cond k with
        | some e' =>
          -- a proxy of `+fork`: its `def` is the register forked on
          rcases F.cond k e' eF with h | ⟨_, h⟩
          · rw [hn] at h; cases h
          · have hkF : k < gF.re := ((F.ok hG).cond k e' eF).1
            have e1 : HoonMap.get sR.g.cond k = HoonMap.get gF.cond k := S1.loc.cond k hkF (fun h => h)
            have e0 : HoonMap.get sQ.g.cond k = HoonMap.get sR.g.cond k := S0.loc.cond k (by omega) (fun h => h)
            rw [e0, e1, eF] at eQ
            obtain rfl := Option.some.inj eQ
            exact Or.inr (Or.inl h)
        | none =>
          exfalso
          cases eR : HoonMap.get sR.g.cond k with
          | some e' =>
            have e0 : HoonMap.get sQ.g.cond k = HoonMap.get sR.g.cond k :=
              S0.loc.cond k (P1.ok.cond k e' eR).1 (fun h => h)
            rw [e0] at eQ
            exact hmk ⟨false, d, tag, difM_get _ _ k _ eQ eF, hany⟩
          | none => exact hmk ⟨true, d, tag, difM_get _ _ k _ (by rw [hcM]; exact eQ) eR, hany⟩
  · exact Or.inl (Or.inl hd)

/-- **(RUN) and the static law of `[%6 p q r]` on the path of `+fork`**, `mono` `|` (the model
`sixNextForkCS`): from (RUN) and the static law of the runs of p, q and r, with no soft call open at the end. -/
theorem six_next_fork (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) (hp : RunLawNG rp env code p)
    (hq : RunLawNG rq env code q) (hr : RunLawNG rr env code r) (Sp : StatLaw rp) (Sq : StatLaw rq)
    (Sr : StatLaw rr) (laz : Lazy LS) (th : Jmp) (region : List Nat) (s s7 : GenSf TM) (nex : NextL LS)
    (h : sixNextForkCS env.cod rp rq rr p laz th region s = some (nex, s7)) (hsf : softFree s7 = true)
    (hok : StOK s) (hG : GoalN s laz th) (hpre : StatPre s (CGoalL.next laz th) region) :
    (PostN s s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s s7 nex) ∧
      Struct s.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s.g.bo ≤ nex.th.there := by
  obtain ⟨g0, g1, gF, nex1, sR, nex0, sQ, res, sS, lazy, o, s5, lazy', s5', nexCond, s6, st, hshut, hc, hlast⟩ :=
    sixF_steps env.cod rp rq rr p laz th region s s7 nex h
  have hsf6 : softFree s6 = true := by rw [← softFree_congr (liftS_soft hlast).1]; exact hsf
  have hsf5' : softFree s5' = true := (hp _ _ _ s5' s6 nexCond hc).1 hsf6
  exact stat_six_fork_main env code rp rq rr p q r hp hq hr Sp Sq Sr laz th region st
    ((twin_lazyShut o lazy).toLift hshut hsf5').2 hc nex s7 hlast hsf hok hG hpre

/-- The same at `mono` `&`, for the model `sixNextForkC` over runs on the code alone. -/
theorem six_next_fork_H (env : CallEnv) (code : Bell → Option Nomm)
    (rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)) (p q r : Nomm)
    (hp : RunLawNG (fun g rg => liftS (rp g rg)) env code p)
    (hq : RunLawNG (fun g rg => liftS (rq g rg)) env code q)
    (hr : RunLawNG (fun g rg => liftS (rr g rg)) env code r) (Sp : StatLaw (fun g rg => liftS (rp g rg)))
    (Sq : StatLaw (fun g rg => liftS (rq g rg))) (Sr : StatLaw (fun g rg => liftS (rr g rg))) (laz : Lazy LS)
    (th : Jmp) (region : List Nat) (s s7 : GenSf TM) (nex : NextL LS)
    (h : liftS (sixNextForkC env.cod rp rq rr p laz th region) s = some (nex, s7)) (hsf : softFree s7 = true)
    (hok : StOK s) (hG : GoalN s laz th) (hpre : StatPre s (CGoalL.next laz th) region) :
    (PostN s s7 laz th region nex ∧ RunEqN env code (Nomm.n6 p q r) laz th s s7 nex) ∧
      Struct s.g s7.g [laz] (· = th.there) region nex ∧ StatOK s7.g ∧ s.g.bo ≤ nex.th.there := by
  obtain ⟨g0, g1, gF, nex1, sR, nex0, sQ, res, sS, lazy, o, s5, lazy', s5', nexCond, s6, st, hshut, hc, hlast⟩ :=
    sixF_steps_H env.cod rp rq rr p laz th region s s7 nex h
  exact stat_six_fork_main env code _ _ _ p q r hp hq hr Sp Sq Sr laz th region st hshut hc nex s7 hlast hsf hok
    hG hpre

end Formalization.SkaModel.RunSpec
