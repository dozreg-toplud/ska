import lemmas.Run.RunBranch

/-! # The shape of the code, produced: segments compose (track RN1, 2026-12-11)

`RunStruct.lean` states what a step hands back about the shape of its code (`StructP`, and `Struct` for a call
of `$`).  `RunBranch.lean` and the files after it USE these clauses of the two branches of a `%6`.  This file
PRODUCES them: the laws by which the clauses of a step follow from those of its parts.

1. `DefTo` along a segment: `DefTo.through` (from the targets of a segment back to every block of it),
   `DefTo.restop` (a way that ends at the targets of a segment, read with other stop blocks), `DefTo.mono`.
2. `StructP.block`: one new block is a segment.  `StructP.retag`: tags of new blocks.
3. `StructP.seq0`: a segment, then a step that changes no old block and whose targets are heads of the segment.
   This is every later step of the case `%6` but the two branches under `+fork`: the test `p` (whose goal has no
   entry), the block that branches, the hop blocks.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `DefTo` along a segment -/

/-- **From the targets of a segment back through it.**  `M` is a set of blocks that jump into `M` or to blocks of
`T`, none a stop block; when the register is defined on every way from each block of `T`, it is on every way from
each block of `M`. -/
theorem DefTo.through {bl : TM Blob} {R : Nat → Nat → Prop} {Stop : Nat → Prop} {d : Nat} {rank : Nat → Nat}
    (hrank : ∀ o b, HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o) (M T : Nat → Prop)
    (hex : ∀ x, M x → (HoonMap.get bl x).isSome = true)
    (hinto : ∀ x b, M x → HoonMap.get bl x = some b → ∀ t ∈ finTargets b.fin, M t ∨ T t)
    (hns : ∀ x, M x → ¬ Stop x) (hT : ∀ t, T t → DefTo bl R Stop d t) :
    ∀ x, M x ∨ T x → DefTo bl R Stop d x := by
  refine rank_ind hrank (fun x => M x ∨ T x → DefTo bl R Stop d x) (fun x ih hx => ?_)
  rcases hx with hx | hx
  · cases hb : HoonMap.get bl x with
    | none => have := hex x hx; rw [hb] at this; cases this
    | some b => exact DefTo.step hb (hns x hx) (fun t ht => ih b hb t ht (hinto x b hx hb t ht))
  · exact hT x hx

/-- **Other stop blocks.**  A way from a block of `M` that ends at the blocks `Stop`, where `M` jumps into `M` or
to `Stop`, is a way with any stop blocks that are not in `M`. -/
theorem DefTo.restop {bl : TM Blob} {R : Nat → Nat → Prop} {Stop Stop' : Nat → Prop} {d x : Nat} (M : Nat → Prop)
    (hinto : ∀ y b, M y → HoonMap.get bl y = some b → ∀ t ∈ finTargets b.fin, M t ∨ Stop t)
    (hns : ∀ y, M y → ¬ Stop' y) (h : DefTo bl R Stop d x) : M x ∨ Stop x → DefTo bl R Stop' d x := by
  induction h with
  | @here x b hb hd => intro _; exact DefTo.here hb hd
  | @step x b hb hs _ ih =>
    intro hx
    have hM : M x := hx.resolve_right hs
    exact DefTo.step hb (hns x hM) (fun t ht => ih t ht (hinto x b hM hb t ht))

/-- More requests. -/
theorem DefTo.mono {bl : TM Blob} {R R' : Nat → Nat → Prop} {Stop : Nat → Prop} {d x : Nat}
    (hR : ∀ y, R y d → R' y d) (h : DefTo bl R Stop d x) : DefTo bl R' Stop d x :=
  DefTo.congr_on (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ hb => hb) (fun y _ hr => hR y hr) h
    trivial

/-! ## 2. One new block -/

/-- **One new block is a segment**: the block `b` emitted in the state `s`, with the block as the head and the
blocks it jumps to as the targets.  It names registers of `Reg`, none a proxy.  A register to account for is
defined by the block or by a request at it, was defined by no block before, and is requested at this block
only. -/
theorem StructP.block {s : GenSf TM} (hok : StOK s) (hst : StatOK s.g) (b : Blob) (Reg Sur : Nat → Prop)
    (region : List Nat) (R : Nat → Nat → Prop) (O : Nat → Prop)
    (hnames : ∀ r ∈ blobRegs b, Reg r) (hprox : ∀ k ∈ blobRegs b, HoonMap.get s.g.cond k = none)
    (hdef : ∀ d, O d → d ∈ Opt.blockDefs b ∨ R s.g.bo d) (hund : ∀ d, O d → Undef s.g d)
    (hR : ∀ d, O d → ∀ x, R x d → x = s.g.bo) :
    StructP s.g (emitS s b).g (fun _ => False) Reg Sur (fun t => t ∈ finTargets b.fin) region (· = s.g.bo) R O := by
  have hlab : ∀ x b', HoonMap.get s.g.blocks x = some b' → x < s.g.bo := fun x b' h => (hok.lab x b' h).1
  have hget : ∀ x, HoonMap.get (emitS s b).g.blocks x = if x = s.g.bo then some b else HoonMap.get s.g.blocks x := by
    intro x
    show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) x = _
    rw [HoonMap.get_put]
  have hother : ∀ x b', x ≠ s.g.bo → HoonMap.get (emitS s b).g.blocks x = some b' →
      HoonMap.get s.g.blocks x = some b' := fun x b' hx h => by rw [hget, if_neg hx] at h; exact h
  have hself : ∀ b', HoonMap.get (emitS s b).g.blocks s.g.bo = some b' → b' = b := fun b' h => by
    rw [hget, if_pos rfl] at h; exact (Option.some.inj h).symm
  refine ⟨Loc.emit hlab b _ (fun t ht => Or.inr (Or.inl ht)) (fun r hr => Or.inr (Or.inl (hnames r hr))), ?_, ?_, ?_,
    (· = s.g.bo), ?_⟩
  · intro k e hk hn
    have hk' : HoonMap.get s.g.cond k = some e := hk
    rw [hn] at hk'; cases hk'
  · intro k e hk hn
    have hk' : HoonMap.get s.g.cond k = some e := hk
    rw [hn] at hk'; cases hk'
  · intro x b' hb d hdb _ hr
    by_cases hx : x = s.g.bo
    · subst hx
      rw [hself b' hb] at hdb
      exact (hr (hnames d (blockDefs_sub hdb))).elim
    · exact ⟨b', hother x b' hx hb, hdb⟩
  · exact
      { new := fun x hx => by
          show s.g.bo ≤ x ∧ x < s.g.bo + 1
          omega
        ex := fun x hx => by rw [hget, if_pos hx]; rfl
        hd := fun h hh => Or.inl hh
        into := fun x b' hx hb t ht => by
          subst hx
          rw [hself b' hb] at ht
          exact Or.inr ht
        closed := fun x b' hx hb t ht hMt => by
          have := (hok.lab x b' (hother x b' hx hb)).2 t ht
          omega
        side := fun x b' hx hxx hb t ht => by
          have := hlab x b' (hother x b' hx hb)
          rcases hxx with h | h
          · omega
          · exact h.elim
        prox := fun x b' hx hb k hk e he => by
          subst hx
          rw [hself b' hb] at hk
          have he' : HoonMap.get s.g.cond k = some e := he
          rw [hprox k hk] at he'; cases he'
        tags := fun x t hx ht => by
          subst hx
          have ht' : HoonMap.get s.g.tags s.g.bo = some t := ht
          have := hst.taglab _ _ ht'
          omega
        dfm := fun d hd h hh => by
          subst hh
          exact DefTo.here (b := b) (by rw [hget, if_pos rfl]) (hdef d hd)
        n2 := fun d hd x b' hb hdb => by
          by_cases hx : x = s.g.bo
          · exact hx
          · exact (hund d hd x b' (hother x b' hx hb) hdb).elim
        oreq := fun d hd x hr => Or.inl (hR d hd x hr) }

/-- **Tags of new blocks.**  The clauses read the tags only at old labels and at the blocks of the segment. -/
theorem StructP.retag {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O)
    (T : TM (List Nat)) (hold : ∀ x, x < ga.bo → HoonMap.get T x = HoonMap.get gb.tags x)
    (hnew : ∀ x t, ga.bo ≤ x → HoonMap.get T x = some t → HoonMap.get gb.tags x = some t ∨ region <:+ t) :
    StructP ga { gb with tags := T } Ent Reg Sur tgt region Hd R O := by
  obtain ⟨M, G⟩ := S.spine
  refine ⟨⟨S.loc.bo_le, S.loc.re_le, S.loc.id_le, fun x hx => by
      show HoonMap.get T x = _
      rw [hold x hx]; exact S.loc.tags x hx, S.loc.raw, S.loc.edge, S.loc.names, S.loc.cond⟩, S.cdef, S.ctag,
    S.dfr, M, ?_⟩
  exact
    { new := G.new
      ex := G.ex
      hd := G.hd
      into := G.into
      closed := G.closed
      side := G.side
      prox := G.prox
      tags := fun x t hx ht => by
        rcases hnew x t (G.new x hx).1 ht with h | h
        · exact G.tags x t hx h
        · exact h
      dfm := G.dfm
      n2 := G.n2
      oreq := G.oreq }

/-- **Only the requests that name a register to account for matter.** -/
theorem StructP.congrR {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R R' : Nat → Nat → Prop} {O O' : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O)
    (hO : ∀ d, O' d → O d) (hR : ∀ x d, O' d → (R x d ↔ R' x d)) :
    StructP ga gb Ent Reg Sur tgt region Hd R' O' := by
  obtain ⟨M, G⟩ := S.spine
  refine ⟨S.loc, S.cdef, S.ctag, S.dfr, M, ?_⟩
  exact
    { new := G.new
      ex := G.ex
      hd := G.hd
      into := G.into
      closed := G.closed
      side := G.side
      prox := G.prox
      tags := G.tags
      dfm := fun d hd h hh => DefTo.mono (fun y hr => (hR y d hd).1 hr) (G.dfm d (hO d hd) h hh)
      n2 := fun d hd => G.n2 d (hO d hd)
      oreq := fun d hd x hr => G.oreq d (hO d hd) x ((hR x d hd).2 hr) }

/-- A greater counter of registers. -/
theorem StructP.rebump {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O) (n : Nat)
    (hn : gb.re ≤ n) : StructP ga { gb with re := n } Ent Reg Sur tgt region Hd R O := by
  obtain ⟨M, G⟩ := S.spine
  exact ⟨⟨S.loc.bo_le, Nat.le_trans S.loc.re_le hn, S.loc.id_le, S.loc.tags, S.loc.raw, S.loc.edge, S.loc.names,
    S.loc.cond⟩, S.cdef, S.ctag, S.dfr, M,
    ⟨G.new, G.ex, G.hd, G.into, G.closed, G.side, G.prox, G.tags, G.dfm, G.n2, G.oreq⟩⟩

/-- **A new block in front of a segment.**  The block `b` emitted after the step jumps only to the head `h1` of
the segment and is the new head.  It names new registers and registers of `Reg`, none a proxy.  A request of
before that names a register to account for stays, or the register is now defined by the block or requested at
it (`hR1`); a request of after is one of before or is at the new block (`hR`). -/
theorem StructP.head {sa sb : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {h1 : Nat}
    {R1 R : Nat → Nat → Prop} {O : Nat → Prop} (hokb : StOK sb) (hstb : StatOK sb.g)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region (· = h1) R1 O) (b : Blob)
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hh1 : sa.g.bo ≤ h1) (hfin : ∀ t ∈ finTargets b.fin, t = h1)
    (hnames : ∀ r ∈ blobRegs b, sa.g.re ≤ r ∨ Reg r)
    (hprox : ∀ k ∈ blobRegs b, HoonMap.get sb.g.cond k = none)
    (hR1 : ∀ x d, O d → R1 x d → R x d ∨ d ∈ Opt.blockDefs b ∨ R sb.g.bo d)
    (hR : ∀ x d, O d → R x d → R1 x d ∨ x = sb.g.bo) :
    StructP sa.g (emitS sb b).g Ent Reg Sur tgt region (· = sb.g.bo) R O := by
  obtain ⟨M1, G1⟩ := S1.spine
  have hlab : ∀ x b', HoonMap.get sb.g.blocks x = some b' → x < sb.g.bo := fun x b' h => (hokb.lab x b' h).1
  have hget : ∀ x, HoonMap.get (emitS sb b).g.blocks x =
      if x = sb.g.bo then some b else HoonMap.get sb.g.blocks x := by
    intro x
    show HoonMap.get (HoonMap.put sb.g.blocks sb.g.bo b) x = _
    rw [HoonMap.get_put]
  have hother : ∀ x b', x ≠ sb.g.bo → HoonMap.get (emitS sb b).g.blocks x = some b' →
      HoonMap.get sb.g.blocks x = some b' := fun x b' hx h => by rw [hget, if_neg hx] at h; exact h
  have hself : ∀ b', HoonMap.get (emitS sb b).g.blocks sb.g.bo = some b' → b' = b := fun b' h => by
    rw [hget, if_pos rfl] at h; exact (Option.some.inj h).symm
  have hM1 : M1 h1 := (G1.hd h1 rfl).resolve_right (fun ht => by have := htgt h1 ht; omega)
  have hM1lt : ∀ x, M1 x → x ≠ sb.g.bo := fun x hx e => by have := (G1.new x hx).2; omega
  have hbo := S1.loc.bo_le
  refine ⟨?_, ?_, ?_, ?_, fun x => M1 x ∨ x = sb.g.bo, ?_⟩
  · exact S1.loc.trans (Loc.emit hlab b (fun _ => False) (T := (· = h1)) (G := fun r => sa.g.re ≤ r ∨ Reg r)
      (fun t ht => Or.inr (hfin t ht)) (fun r hr => Or.inr (hnames r hr))) (fun x h => h.elim) (fun k h => h.elim)
      (fun t ht => Or.inl (by rw [ht]; exact hh1)) (fun r hr => hr.imp_right Or.inl)
  · intro k e hk hn
    exact S1.cdef k e hk hn
  · intro k e hk hn
    exact S1.ctag k e hk hn
  · intro x b' hb d hdb hd hr
    by_cases hx : x = sb.g.bo
    · subst hx
      rw [hself b' hb] at hdb
      rcases hnames d (blockDefs_sub hdb) with h | h
      · omega
      · exact (hr h).elim
    · exact S1.dfr x b' (hother x b' hx hb) d hdb hd hr
  · exact
      { new := fun x hx => by
          show sa.g.bo ≤ x ∧ x < sb.g.bo + 1
          rcases hx with hx | hx
          · have := G1.new x hx; omega
          · omega
        ex := fun x hx => by
          rcases hx with hx | hx
          · rw [hget, if_neg (hM1lt x hx)]; exact G1.ex x hx
          · rw [hget, if_pos hx]; rfl
        hd := fun h hh => Or.inl (Or.inr hh)
        into := fun x b' hx hb t ht => by
          rcases hx with hx | hx
          · exact (G1.into x b' hx (hother x b' (hM1lt x hx) hb) t ht).imp_left Or.inl
          · subst hx
            rw [hself b' hb] at ht
            rw [hfin t ht]
            exact Or.inl (Or.inl hM1)
        closed := fun x b' hx hb t ht hMt => by
          have hxo : x ≠ sb.g.bo := fun e => hx (Or.inr e)
          have hb0 := hother x b' hxo hb
          rcases hMt with hMt | hMt
          · exact G1.closed x b' (fun h => hx (Or.inl h)) hb0 t ht hMt
          · have := (hokb.lab x b' hb0).2 t ht
            omega
        side := fun x b' hx hxx hb t ht =>
          G1.side x b' (fun h => hx (Or.inl h)) hxx (hother x b' (fun e => hx (Or.inr e)) hb) t ht
        prox := fun x b' hx hb k hk e he => by
          rcases hx with hx | hx
          · exact G1.prox x b' hx (hother x b' (hM1lt x hx) hb) k hk e he
          · subst hx
            rw [hself b' hb] at hk
            have he' : HoonMap.get sb.g.cond k = some e := he
            rw [hprox k hk] at he'; cases he'
        tags := fun x t hx ht => by
          rcases hx with hx | hx
          · exact G1.tags x t hx ht
          · subst hx
            have ht' : HoonMap.get sb.g.tags sb.g.bo = some t := ht
            have := hstb.taglab _ _ ht'
            omega
        dfm := fun d hd h hh => by
          have hho : h = sb.g.bo := hh
          rw [hho]
          by_cases hc : d ∈ Opt.blockDefs b ∨ R sb.g.bo d
          · exact DefTo.here (b := b) (by rw [hget, if_pos rfl]) hc
          · refine DefTo.step (b := b) (by rw [hget, if_pos rfl]) (fun ht => by have := htgt _ ht; omega)
              (fun t ht => ?_)
            rw [hfin t ht]
            refine DefTo.congr_on (fun y => y < sb.g.bo) ?_ ?_ ?_ (G1.dfm d hd h1 rfl) (G1.new h1 hM1).2
            · intro y b' _ hb _ t' ht'
              exact (hokb.lab y b' hb).2 t' ht'
            · intro y b' hy hb
              rw [hget, if_neg (by omega)]; exact hb
            · intro y _ hr
              exact (hR1 y d hd hr).resolve_right hc
        n2 := fun d hd x b' hb hdb => by
          by_cases hx : x = sb.g.bo
          · exact Or.inr hx
          · exact Or.inl (G1.n2 d hd x b' (hother x b' hx hb) hdb)
        oreq := fun d hd x hr => by
          rcases hR x d hd hr with h | h
          · rcases G1.oreq d hd x h with h' | h'
            · exact Or.inl (Or.inl h')
            · have hx1 : x = h1 := h'
              rw [hx1]; exact Or.inl (Or.inl hM1)
          · exact Or.inr h }

/-! ## 3. A segment, then a step that changes no old block -/

/-- **A segment, then a later step that changes no old block and whose targets are heads of the segment**: one
segment, from the heads of the later step to the targets of the first.

`S1` is the first step (from `sa` to `sb`), `S2` the later one (from `sb` to `sc`, with no entry block).  The old
registers that the later step may name are registers to account for of it (`hRegO`: the sure part of its goal's
need) and new or allowed for the whole (`hReg2`).  The requests `R` of the whole are requests of the later step
(new registers or registers of its goal) and requests of the first that the later step does not account for
(`hR`); a request of the first is one of the whole or accounted for by the later step (`hR1`); a request of the
later step that names a register it accounts for is one of the whole (`hR2`).  A register to
account for of the whole is one of the later step, or one of the first that is below `re-gen` of `sb` (`hO`). -/
theorem StructP.seq0 {sa sb sc : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd1 : Nat → Prop}
    {R1 : Nat → Nat → Prop} {O1 Reg2 Sur2 tgt2 Hd2 : Nat → Prop} {R2 : Nat → Nat → Prop} {O2 : Nat → Prop}
    {R : Nat → Nat → Prop} {O : Nat → Prop} (hoka : StOK sa) (hokb : StOK sb) (hokc : StOK sc)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region Hd1 R1 O1)
    (S2 : StructP sb.g sc.g (fun _ => False) Reg2 Sur2 tgt2 region Hd2 R2 O2)
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hHd1 : ∀ h, Hd1 h → sa.g.bo ≤ h) (hT2 : ∀ t, tgt2 t → Hd1 t)
    (hReg2 : ∀ r, Reg2 r → sa.g.re ≤ r ∨ Reg r) (hRegO : ∀ r, Reg2 r → O2 r)
    (hSur2 : ∀ d, Sur2 d → sa.g.re ≤ d ∨ Sur d) (hO : ∀ d, O d → O2 d ∨ (O1 d ∧ d < sb.g.re))
    (hR : ∀ x d, R x d → (R2 x d ∧ (sb.g.re ≤ d ∨ Reg2 d)) ∨ (R1 x d ∧ ¬ O2 d))
    (hR2 : ∀ x d, O2 d → R2 x d → R x d) (hR1 : ∀ x d, R1 x d → R x d ∨ O2 d) :
    StructP sa.g sc.g Ent Reg Sur tgt region Hd2 R O := by
  obtain ⟨M1, G1⟩ := S1.spine
  obtain ⟨M2, G2⟩ := S2.spine
  have hraw2 : ∀ x, x < sb.g.bo → HoonMap.get sc.g.blocks x = HoonMap.get sb.g.blocks x :=
    fun x hx => S2.loc.raw x hx (fun h => h)
  have hM1raw : ∀ x, M1 x → HoonMap.get sc.g.blocks x = HoonMap.get sb.g.blocks x :=
    fun x hx => hraw2 x (G1.new x hx).2
  have hHdM : ∀ h, Hd1 h → M1 h := fun h hh => (G1.hd h hh).resolve_right (fun ht => by
    have := htgt h ht
    have := hHd1 h hh
    omega)
  -- a block of the state after is an old block, the same, or a new one
  have hsplit : ∀ x b, HoonMap.get sc.g.blocks x = some b →
      (x < sb.g.bo ∧ HoonMap.get sb.g.blocks x = some b) ∨ sb.g.bo ≤ x := by
    intro x b hb
    by_cases hx : x < sb.g.bo
    · exact Or.inl ⟨hx, by rw [← hraw2 x hx]; exact hb⟩
    · exact Or.inr (Nat.le_of_not_lt hx)
  have hM2tgt : ∀ x, M2 x → ¬ tgt x := fun x hx ht => by
    have := (G2.new x hx).1
    have := htgt x ht
    have := S1.loc.bo_le
    omega
  refine ⟨?loc, ?cdef, ?ctag, ?dfr, fun x => M1 x ∨ M2 x, ?seg⟩
  case ctag =>
    intro k e hk hn
    cases hb : HoonMap.get sb.g.cond k with
    | some e' =>
      have hkb : k < sb.g.re := (hokb.cond k e' hb).1
      rw [S2.loc.cond k hkb (fun h => h), hb] at hk
      cases hk
      exact S1.ctag k _ hb hn
    | none =>
      rcases S2.ctag k e hk hb with h | ⟨_, h, _⟩
      · exact Or.inl h
      · exact h.elim
  case dfr =>
    intro x b hb d hdb hd hr
    obtain ⟨b0, hb0, hd0⟩ := S2.dfr x b hb d hdb (Nat.lt_of_lt_of_le hd S1.loc.re_le) (fun h2 => by
      rcases hReg2 d h2 with h | h
      · omega
      · exact hr h)
    exact S1.dfr x b0 hb0 d hd0 hd hr
  case loc =>
    refine S1.loc.trans S2.loc (fun x h => h.elim) (fun k h => h.elim) (fun t ht => ?_) (fun r hr => ?_)
    · rcases ht with ht | ⟨e, b, he, _⟩
      · exact Or.inl (G1.new t (hHdM t (hT2 t ht))).1
      · exact he.elim
    · rcases hr with hr | ⟨e, b, he, _⟩
      · exact (hReg2 r hr).imp_right Or.inl
      · exact he.elim
  case cdef =>
    intro k e hk hn
    cases hb : HoonMap.get sb.g.cond k with
    | some e' =>
      have hkb : k < sb.g.re := (hokb.cond k e' hb).1
      rw [S2.loc.cond k hkb (fun h => h), hb] at hk
      cases hk
      exact S1.cdef k _ hb hn
    | none =>
      rcases S2.cdef k e hk hb with h | h
      · exact Or.inl (Nat.le_trans S1.loc.re_le h)
      · exact hSur2 _ h
  case seg =>
    obtain ⟨rank, hrank⟩ := hokc.acyc
    have dfm2 : ∀ d, O2 d → ∀ h, Hd2 h → DefTo sc.g.blocks R tgt d h := fun d h2 h hh =>
      DefTo.mono (fun y => hR2 y d h2) (DefTo.restop M2 G2.into hM2tgt (G2.dfm d h2 h hh) (G2.hd h hh))
    exact
      { new := fun x hx => by
          rcases hx with hx | hx
          · have := G1.new x hx
            have := S2.loc.bo_le
            omega
          · have := G2.new x hx
            have := S1.loc.bo_le
            omega
        ex := fun x hx => by
          rcases hx with hx | hx
          · rw [hM1raw x hx]; exact G1.ex x hx
          · exact G2.ex x hx
        hd := fun h hh => by
          rcases G2.hd h hh with h' | h'
          · exact Or.inl (Or.inr h')
          · exact Or.inl (Or.inl (hHdM h (hT2 h h')))
        into := fun x b hx hb t ht => by
          rcases hx with hx | hx
          · rw [hM1raw x hx] at hb
            exact (G1.into x b hx hb t ht).imp_left Or.inl
          · rcases G2.into x b hx hb t ht with h' | h'
            · exact Or.inl (Or.inr h')
            · exact Or.inl (Or.inl (hHdM t (hT2 t h')))
        closed := fun x b hx hb t ht hMt => by
          have hx1 : ¬ M1 x := fun h => hx (Or.inl h)
          have hx2 : ¬ M2 x := fun h => hx (Or.inr h)
          rcases hMt with hMt | hMt
          · rcases hsplit x b hb with ⟨_, hb'⟩ | hge
            · exact G1.closed x b hx1 hb' t ht hMt
            · rcases G2.side x b hx2 (Or.inl hge) hb t ht with h' | ⟨e, _, he, _⟩
              · have := (G1.new t hMt).2
                omega
              · exact he
          · exact G2.closed x b hx2 hb t ht hMt
        side := fun x b hx hxx hb t ht => by
          rcases hsplit x b hb with ⟨_, hb'⟩ | hge
          · exact G1.side x b (fun h => hx (Or.inl h)) hxx hb' t ht
          · rcases G2.side x b (fun h => hx (Or.inr h)) (Or.inl hge) hb t ht with h' | ⟨e, _, he, _⟩
            · have := S1.loc.bo_le
              exact Or.inl (by omega)
            · exact he.elim
        prox := fun x b hx hb k hk e he => by
          rcases hx with hx | hx
          · rw [hM1raw x hx] at hb
            have hkb : k < sb.g.re := blobRegs_lt hokb hb k hk
            rw [S2.loc.cond k hkb (fun h => h)] at he
            exact G1.prox x b hx hb k hk e he
          · obtain ⟨h1, h2⟩ := G2.prox x b hx hb k hk e he
            refine ⟨?_, h2⟩
            by_cases hka : k < sa.g.re
            · rw [← S1.loc.cond k hka (fun h => h)]; exact h1
            · exact cond_none_of_ge hoka (Nat.le_of_not_lt hka)
        tags := fun x t hx ht => by
          rcases hx with hx | hx
          · rw [S2.loc.tags x (G1.new x hx).2] at ht
            exact G1.tags x t hx ht
          · exact G2.tags x t hx ht
        dfm := fun d hd h hh => by
          by_cases h2 : O2 d
          · exact dfm2 d h2 h hh
          · have h1 : O1 d := (hO d hd).elim (fun h => (h2 h).elim) (·.1)
            have hat : ∀ t, tgt2 t → DefTo sc.g.blocks R tgt d t := by
              intro t ht
              refine DefTo.congr_on (fun y => y < sb.g.bo) ?_ ?_ ?_ (G1.dfm d h1 t (hT2 t ht))
                (G1.new t (hHdM t (hT2 t ht))).2
              · intro y b _ hb _ t' ht'
                exact (hokb.lab y b hb).2 t' ht'
              · intro y b hy hb
                rw [hraw2 y hy]; exact hb
              · intro y _ hr
                exact (hR1 y d hr).resolve_right h2
            exact DefTo.through hrank M2 tgt2 G2.ex G2.into hM2tgt hat h (G2.hd h hh)
        n2 := fun d hd x b hb hdb => by
          by_cases h2 : O2 d
          · exact Or.inr (G2.n2 d h2 x b hb hdb)
          · obtain ⟨h1, hdlt⟩ : O1 d ∧ d < sb.g.re := (hO d hd).elim (fun h => (h2 h).elim) id
            rcases hsplit x b hb with ⟨_, hb'⟩ | hge
            · exact Or.inl (G1.n2 d h1 x b hb' hdb)
            · rcases S2.loc.names x b hb (Or.inl hge) d (blockDefs_sub hdb) with h' | h' | ⟨e, _, he, _⟩
              · omega
              · exact (h2 (hRegO d h')).elim
              · exact he.elim
        oreq := fun d hd x hr => by
          rcases hR x d hr with ⟨hr2, hreg⟩ | ⟨hr1, hn2⟩
          · by_cases h2 : O2 d
            · exact (G2.oreq d h2 x hr2).imp_left Or.inr
            · obtain ⟨_, hdlt⟩ : O1 d ∧ d < sb.g.re := (hO d hd).elim (fun h => (h2 h).elim) id
              rcases hreg with h' | h'
              · omega
              · exact (h2 (hRegO d h')).elim
          · have h1 : O1 d := (hO d hd).elim (fun h => (hn2 h).elim) (·.1)
            rcases G1.oreq d h1 x hr1 with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inl (Or.inl (hHdM x h')) }

end Formalization.SkaModel.RunSpec
