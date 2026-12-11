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

end Formalization.SkaModel.RunSpec
