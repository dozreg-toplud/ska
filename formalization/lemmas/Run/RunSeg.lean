import lemmas.Run.RunBranch

/-! # The shape of the code, produced: segments compose (track RN1, 2026-12-11)

`RunStruct.lean` states what a step hands back about the shape of its code (`StructP`, and `Struct` for a call
of `$`).  `RunBranch.lean` and the files after it USE these clauses of the two branches of a `%6`.  This file
PRODUCES them: the laws by which the clauses of a step follow from those of its parts.

1. `DefTo` along a segment: `DefTo.through` (from the targets of a segment back to every block of it),
   `DefTo.restop` (a way that ends at the targets of a segment, read with other stop blocks), `DefTo.mono`.
2. `StructP.block`: one new block is a segment.  `StructP.retag`: tags of new blocks.
   `StructP.head`: a new block in front of a segment.  `StructP.nil`: no step.
3. `StructP.seq0`: a segment, then a step that changes no old block and whose targets are heads of the segment.
   This is every later call of the case `%6` but the two branches under `+fork`.
4. `StructP.congr`, `StructP.of_eq`: other names, a state with the same content.
5. `StatOK` kept: `of_eq`, `rebump`, `emit`, `tag`, `idbump`.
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

/-- Fewer stop blocks. -/
theorem DefTo.stop_mono {bl : TM Blob} {R : Nat → Nat → Prop} {Stop Stop' : Nat → Prop} {d x : Nat}
    (hS : ∀ y, Stop' y → Stop y) (h : DefTo bl R Stop d x) : DefTo bl R Stop' d x := by
  induction h with
  | @here x b hb hd => exact DefTo.here hb hd
  | @step x b hb hs _ ih => exact DefTo.step hb (fun h' => hs (hS x h')) ih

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
    · exact ⟨x, b', Or.inl rfl, hother x b' hx hb, hdb⟩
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

/-- **A request moved to the heads.**  A request that names a register to account for stays, or the register is
asked for at every head instead (`h1`); a request of after is one of before or is at a head (`h2`). -/
theorem StructP.rehead {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R R' : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O)
    (hex : ∀ h, Hd h → (HoonMap.get gb.blocks h).isSome = true)
    (h1 : ∀ d, O d → (∀ x, R x d → R' x d) ∨ (∀ h, Hd h → R' h d))
    (h2 : ∀ x d, O d → R' x d → R x d ∨ Hd x) : StructP ga gb Ent Reg Sur tgt region Hd R' O := by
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
      dfm := fun d hd h hh => by
        rcases h1 d hd with h' | h'
        · exact DefTo.mono (fun y hr => h' y hr) (G.dfm d hd h hh)
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hex h hh)
          exact DefTo.here hb (Or.inr (h' h hh))
      n2 := G.n2
      oreq := fun d hd x hr => by
        rcases h2 x d hd hr with h | h
        · exact G.oreq d hd x h
        · exact Or.inr h }

/-- A greater counter of registers. -/
theorem StructP.rebump {ga gb : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O) (n : Nat)
    (hn : gb.re ≤ n) : StructP ga { gb with re := n } Ent Reg Sur tgt region Hd R O := by
  obtain ⟨M, G⟩ := S.spine
  exact ⟨⟨S.loc.bo_le, Nat.le_trans S.loc.re_le hn, S.loc.id_le, S.loc.tags, S.loc.raw, S.loc.edge, S.loc.names,
    S.loc.cond⟩, S.cdef, S.ctag, S.dfr, M,
    ⟨G.new, G.ex, G.hd, G.into, G.closed, G.side, G.prox, G.tags, G.dfm, G.n2, G.oreq⟩⟩

/-- **A new block in front of a segment.**  The block `b` emitted after the step jumps only to heads of the
segment and is a new head; `Hd` are the heads after, the new block and heads kept (`hHd`).  The block names new
registers and registers of `Reg`, none a proxy.  A request of before that names a register to account for stays,
or the register is now defined by the block or requested at it (`hR1`), and it stays when a head is kept
(`hkeep`); a request of after is one of before or is at the new block (`hR`).  When a register is accounted for,
a head that is a target and has a request for it is kept (`hdrop`). -/
theorem StructP.head {sa sb : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd1 Hd : Nat → Prop}
    {R1 R : Nat → Nat → Prop} {O : Nat → Prop} (hokb : StOK sb) (hstb : StatOK sb.g)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region Hd1 R1 O) (b : Blob)
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hfin : ∀ t ∈ finTargets b.fin, Hd1 t)
    (hHd : ∀ h, Hd h → h = sb.g.bo ∨ Hd1 h)
    (hnames : ∀ r ∈ blobRegs b, sa.g.re ≤ r ∨ Reg r)
    (hprox : ∀ k ∈ blobRegs b, HoonMap.get sb.g.cond k = none)
    (hR1 : ∀ x d, O d → R1 x d → R x d ∨ d ∈ Opt.blockDefs b ∨ R sb.g.bo d)
    (hkeep : ∀ h, Hd h → h ≠ sb.g.bo → ∀ x d, O d → R1 x d → R x d)
    (hR : ∀ x d, O d → R x d → R1 x d ∨ x = sb.g.bo)
    (hdrop : ∀ d, O d → ∀ h, R1 h d → Hd1 h → tgt h → Hd h) :
    StructP sa.g (emitS sb b).g Ent Reg Sur tgt region Hd R O := by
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
  have hM1lt : ∀ x, M1 x → x ≠ sb.g.bo := fun x hx e => by have := (G1.new x hx).2; omega
  have hbo := S1.loc.bo_le
  have hHlt : ∀ h, Hd1 h → h < sb.g.bo := fun h hh => by
    rcases G1.hd h hh with h' | h'
    · exact (G1.new h h').2
    · have := htgt h h'; omega
  -- a way from a head of before, in the code after
  have hway : ∀ d, O d → (∀ x, R1 x d → R x d) → ∀ h, Hd1 h → DefTo (emitS sb b).g.blocks R tgt d h := by
    intro d hd hr h hh
    refine DefTo.congr_on (fun y => y < sb.g.bo) ?_ ?_ ?_ (G1.dfm d hd h hh) (hHlt h hh)
    · intro y b' _ hb _ t' ht'
      exact (hokb.lab y b' hb).2 t' ht'
    · intro y b' hy hb
      rw [hget, if_neg (by omega)]; exact hb
    · intro y _ hry
      exact hr y hry
  refine ⟨?_, ?_, ?_, ?_, fun x => M1 x ∨ x = sb.g.bo, ?_⟩
  · refine S1.loc.trans (Loc.emit hlab b (fun _ => False) (T := Hd1) (G := fun r => sa.g.re ≤ r ∨ Reg r)
      (fun t ht => Or.inr (hfin t ht)) (fun r hr => Or.inr (hnames r hr))) (fun x h => h.elim) (fun k h => h.elim)
      (fun t ht => ?_) (fun r hr => hr.imp_right Or.inl)
    rcases G1.hd t ht with h' | h'
    · exact Or.inl (G1.new t h').1
    · exact Or.inr (Or.inl h')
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
        hd := fun h hh => by
          rcases hHd h hh with h' | h'
          · exact Or.inl (Or.inr h')
          · exact (G1.hd h h').imp_left Or.inl
        into := fun x b' hx hb t ht => by
          rcases hx with hx | hx
          · exact (G1.into x b' hx (hother x b' (hM1lt x hx) hb) t ht).imp_left Or.inl
          · subst hx
            rw [hself b' hb] at ht
            exact (G1.hd t (hfin t ht)).imp_left Or.inl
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
          by_cases hho : h = sb.g.bo
          · rw [hho]
            by_cases hc : d ∈ Opt.blockDefs b ∨ R sb.g.bo d
            · exact DefTo.here (b := b) (by rw [hget, if_pos rfl]) hc
            · exact DefTo.step (b := b) (by rw [hget, if_pos rfl]) (fun ht => by have := htgt _ ht; omega)
                (fun t ht => hway d hd (fun y hr => (hR1 y d hd hr).resolve_right hc) t (hfin t ht))
          · exact hway d hd (fun y hr => hkeep h hh hho y d hd hr) h ((hHd h hh).resolve_left hho)
        n2 := fun d hd x b' hb hdb => by
          by_cases hx : x = sb.g.bo
          · exact Or.inr hx
          · exact Or.inl (G1.n2 d hd x b' (hother x b' hx hb) hdb)
        oreq := fun d hd x hr => by
          rcases hR x d hd hr with h | h
          · rcases G1.oreq d hd x h with h' | h'
            · exact Or.inl (Or.inl h')
            · rcases G1.hd x h' with h'' | h''
              · exact Or.inl (Or.inl h'')
              · exact Or.inr (hdrop d hd x h h' h'')
          · exact Or.inl (Or.inr h) }

/-- **No step**: no block, the targets as the heads, nothing to account for. -/
theorem StructP.nil {s : GenSf TM} (hok : StOK s) (Ent Reg Sur tgt : Nat → Prop) (region : List Nat)
    (R : Nat → Nat → Prop) : StructP s.g s.g Ent Reg Sur tgt region tgt R (fun _ => False) := by
  have hlab : ∀ x b, HoonMap.get s.g.blocks x = some b → x < s.g.bo := fun x b h => (hok.lab x b h).1
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, fun _ _ _ => rfl⟩,
    ?_, ?_, fun x b hb d hd _ _ => ⟨x, b, Or.inl rfl, hb, hd⟩, fun _ => False, ?_⟩
  · intro x b hb hx t ht
    rcases hx with hx | hx
    · have := hlab x b hb; omega
    · exact Or.inr (Or.inr ⟨x, b, hx, hb, ht⟩)
  · intro x b hb hx r hr
    rcases hx with hx | hx
    · have := hlab x b hb; omega
    · exact Or.inr (Or.inr ⟨x, b, hx, hb, hr⟩)
  · intro k e hk hn; rw [hn] at hk; cases hk
  · intro k e hk hn; rw [hn] at hk; cases hk
  · exact
      { new := fun x hx => hx.elim
        ex := fun x hx => hx.elim
        hd := fun h hh => Or.inr hh
        into := fun x b hx => hx.elim
        closed := fun x b _ _ t _ hMt => hMt
        side := fun x b _ hxx hb t ht => by
          rcases hxx with hx | hx
          · have := hlab x b hb; omega
          · exact Or.inr ⟨x, b, hx, hb, ht⟩
        prox := fun x b hx => hx.elim
        tags := fun x t hx => hx.elim
        dfm := fun d hd => hd.elim
        n2 := fun d hd => hd.elim
        oreq := fun d hd => hd.elim }

/-! ## 3. A segment, then a step that changes no old block -/

/-- **A segment, then a later step whose targets are heads of the segment**: one segment, from the heads of the
later step, and the heads of the first that are kept, to the targets of the first.

`S1` is the first step (from `sa` to `sb`) and `M1` its segment, `S2` the later one (from `sb` to `sc`).  The old
blocks that the later step may change (`Ent2`) are blocks that the first step made outside its segment (`hE2`),
and the tag of such a block ends in the region or is the tag of a block the whole may change (`hT2tag`).  `Hd`
are the heads after: those of the later step (`hHd2`) and heads of the first (`hHd`).  The old registers that the
later step may name are new or allowed for the whole (`hReg2`); one of them that the whole accounts for, the later
step accounts for (`hRegO`).  A request `R` of the whole that names a register to account for is a request of the
later step (a new register or a register of its goal) or a request of the first that the later step does not
account for (`hR`); a request of the first is one of the whole or accounted for by the later step (`hR1`); a
request of the later step that names a register it accounts for is one of the whole (`hR2`).  A register to
account for of the whole is one of the later step, or one of the first that is below `re-gen` of `sb` or is a
register of `L`: one not made yet, that no request of the later step names (`hO`, `hL`, `hLR`).  Where a head of
the first is kept, a register to account for is one of the first and the requests of the first stay (`hkeep`).
When a register is accounted for, a head of the first that is a target and has a request for it is kept
(`hdrop`).  The segment after is `M1` and new blocks of the later step. -/
theorem StructP.seq1 {sa sb sc : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd1 : Nat → Prop}
    {R1 : Nat → Nat → Prop} {O1 M1 Ent2 Reg2 Sur2 tgt2 Hd2 : Nat → Prop} {R2 : Nat → Nat → Prop}
    {O2 : Nat → Prop} {Hd : Nat → Prop} {R : Nat → Nat → Prop} {O L : Nat → Prop} (hoka : StOK sa)
    (hokb : StOK sb) (hokc : StOK sc)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region Hd1 R1 O1) (G1 : Seg sa.g sb.g Ent tgt region Hd1 R1 O1 M1)
    (S2 : StructP sb.g sc.g Ent2 Reg2 Sur2 tgt2 region Hd2 R2 O2)
    (hE2 : ∀ x, Ent2 x → sa.g.bo ≤ x ∧ ¬ M1 x)
    (hT2tag : ∀ x t, Ent2 x → HoonMap.get sb.g.tags x = some t →
      region <:+ t ∨ ∃ y, Ent y ∧ HoonMap.get sa.g.tags y = some t)
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hT2 : ∀ t, tgt2 t → Hd1 t)
    (hHd2 : ∀ h, Hd2 h → Hd h) (hHd : ∀ h, Hd h → Hd2 h ∨ Hd1 h)
    (hReg2 : ∀ r, Reg2 r → sa.g.re ≤ r ∨ Reg r) (hRegO : ∀ d, O d → Reg2 d → O2 d)
    (hSur2 : ∀ d, Sur2 d → sa.g.re ≤ d ∨ Sur d)
    (hO : ∀ d, O d → O2 d ∨ (O1 d ∧ (d < sb.g.re ∨ L d)))
    (hL : ∀ d, L d → sc.g.re ≤ d) (hLR : ∀ x d, L d → ¬ R2 x d)
    (hR : ∀ x d, O d → R x d → (R2 x d ∧ (sb.g.re ≤ d ∨ Reg2 d)) ∨ (R1 x d ∧ ¬ O2 d))
    (hR2 : ∀ x d, O d → O2 d → R2 x d → R x d) (hR1 : ∀ x d, O d → R1 x d → R x d ∨ O2 d)
    (hkeep : ∀ h, Hd h → ¬ Hd2 h → ∀ d, O d → O1 d ∧ ∀ x, R1 x d → R x d)
    (hdrop : ∀ d, O d → ∀ h, R1 h d → Hd1 h → tgt h → Hd h) :
    StructP sa.g sc.g Ent Reg Sur tgt region Hd R O ∧
      ∃ M2 : Nat → Prop, (∀ x, M2 x → sb.g.bo ≤ x) ∧
        Seg sa.g sc.g Ent tgt region Hd R O (fun x => M1 x ∨ M2 x) := by
  obtain ⟨M2, G2⟩ := S2.spine
  have hab := S1.loc.bo_le
  have hraw2 : ∀ x, x < sb.g.bo → ¬ Ent2 x → HoonMap.get sc.g.blocks x = HoonMap.get sb.g.blocks x :=
    fun x hx hn => S2.loc.raw x hx hn
  have hM1raw : ∀ x, M1 x → HoonMap.get sc.g.blocks x = HoonMap.get sb.g.blocks x :=
    fun x hx => hraw2 x (G1.new x hx).2 (fun h => (hE2 x h).2 hx)
  -- a block of the state after is an old block, the same, or a new one or one that the later step may change
  have hsplit : ∀ x b, HoonMap.get sc.g.blocks x = some b →
      (x < sb.g.bo ∧ HoonMap.get sb.g.blocks x = some b) ∨ (sb.g.bo ≤ x ∨ Ent2 x) := by
    intro x b hb
    by_cases hx : x < sb.g.bo
    · by_cases he : Ent2 x
      · exact Or.inr (Or.inr he)
      · exact Or.inl ⟨hx, by rw [← hraw2 x hx he]; exact hb⟩
    · exact Or.inr (Or.inl (Nat.le_of_not_lt hx))
  have hM2tgt : ∀ x, M2 x → ¬ tgt x := fun x hx ht => by
    have := (G2.new x hx).1
    have := htgt x ht
    omega
  -- a way from a head of the first step, in the code after
  have hway : ∀ d, O1 d → (∀ y, R1 y d → R y d) → ∀ t, Hd1 t → DefTo sc.g.blocks R tgt d t := by
    intro d h1 hr t ht
    refine DefTo.congr_on (fun y => M1 y ∨ tgt y) ?_ ?_ ?_ (G1.dfm d h1 t ht) (G1.hd t ht)
    · intro y b hy hb hns t' ht'
      rcases hy with hy | hy
      · exact G1.into y b hy hb t' ht'
      · exact (hns hy).elim
    · intro y b hy hb
      rcases hy with hy | hy
      · rw [hM1raw y hy]; exact hb
      · have := htgt y hy
        rw [hraw2 y (by omega) (fun h => by have := (hE2 y h).1; omega)]; exact hb
    · intro y _ hry
      exact hr y hry
  -- what a block that the later step may change jumped to and named before
  have hOT2 : ∀ t, OldT sb.g Ent2 t → sa.g.bo ≤ t ∨ tgt t ∨ OldT sa.g Ent t := fun t ⟨e, b, he, hb, ht⟩ =>
    S1.loc.edge e b hb (Or.inl (hE2 e he).1) t ht
  have seg : Seg sa.g sc.g Ent tgt region Hd R O (fun x => M1 x ∨ M2 x) := by
    obtain ⟨rank, hrank⟩ := hokc.acyc
    have dfm2 : ∀ d, O d → O2 d → ∀ h, Hd2 h → DefTo sc.g.blocks R tgt d h := fun d hd h2 h hh =>
      DefTo.mono (fun y => hR2 y d hd h2) (DefTo.restop M2 G2.into hM2tgt (G2.dfm d h2 h hh) (G2.hd h hh))
    exact
      { new := fun x hx => by
          rcases hx with hx | hx
          · have := G1.new x hx
            have := S2.loc.bo_le
            omega
          · have := G2.new x hx
            omega
        ex := fun x hx => by
          rcases hx with hx | hx
          · rw [hM1raw x hx]; exact G1.ex x hx
          · exact G2.ex x hx
        hd := fun h hh => by
          rcases hHd h hh with h2 | h1
          · rcases G2.hd h h2 with h' | h'
            · exact Or.inl (Or.inr h')
            · exact (G1.hd h (hT2 h h')).imp_left Or.inl
          · exact (G1.hd h h1).imp_left Or.inl
        into := fun x b hx hb t ht => by
          rcases hx with hx | hx
          · rw [hM1raw x hx] at hb
            exact (G1.into x b hx hb t ht).imp_left Or.inl
          · rcases G2.into x b hx hb t ht with h' | h'
            · exact Or.inl (Or.inr h')
            · exact (G1.hd t (hT2 t h')).imp_left Or.inl
        closed := fun x b hx hb t ht hMt => by
          have hx1 : ¬ M1 x := fun h => hx (Or.inl h)
          have hx2 : ¬ M2 x := fun h => hx (Or.inr h)
          rcases hMt with hMt | hMt
          · rcases hsplit x b hb with ⟨_, hb'⟩ | hge
            · exact G1.closed x b hx1 hb' t ht hMt
            · rcases G2.side x b hx2 hge hb t ht with h' | ⟨e, b', he, hb', ht'⟩
              · have := (G1.new t hMt).2
                omega
              · exact G1.closed e b' (hE2 e he).2 hb' t ht' hMt
          · exact G2.closed x b hx2 hb t ht hMt
        side := fun x b hx hxx hb t ht => by
          rcases hsplit x b hb with ⟨_, hb'⟩ | hge
          · exact G1.side x b (fun h => hx (Or.inl h)) hxx hb' t ht
          · rcases G2.side x b (fun h => hx (Or.inr h)) hge hb t ht with h' | ⟨e, b', he, hb', ht'⟩
            · exact Or.inl (by omega)
            · exact G1.side e b' (hE2 e he).2 (Or.inl (hE2 e he).1) hb' t ht'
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
          by_cases hh2 : Hd2 h
          · by_cases h2 : O2 d
            · exact dfm2 d hd h2 h hh2
            · have h1 : O1 d := (hO d hd).elim (fun h => (h2 h).elim) (·.1)
              exact DefTo.through hrank M2 tgt2 G2.ex G2.into hM2tgt
                (fun t ht => hway d h1 (fun y hr => (hR1 y d hd hr).resolve_right h2) t (hT2 t ht)) h (G2.hd h hh2)
          · obtain ⟨h1, hr⟩ := hkeep h hh hh2 d hd
            exact hway d h1 hr h ((hHd h hh).resolve_left hh2)
        n2 := fun d hd x b hb hdb => by
          by_cases h2 : O2 d
          · exact Or.inr (G2.n2 d h2 x b hb hdb)
          · obtain ⟨h1, hdlt⟩ : O1 d ∧ (d < sb.g.re ∨ L d) := (hO d hd).elim (fun h => (h2 h).elim) id
            rcases hdlt with hdlt | hdl
            · -- the later step defines an old register only where a block defined it before
              obtain ⟨x0, b0, hx0, hb0, hd0⟩ := S2.dfr x b hb d hdb hdlt (fun h' => h2 (hRegO d hd h'))
              have hm := G1.n2 d h1 x0 b0 hb0 hd0
              rcases hx0 with hx0 | hx0
              · rw [← hx0]; exact Or.inl hm
              · exact ((hE2 x0 hx0).2 hm).elim
            · have := hokc.defs x b hb d (List.mem_append_right _ hdb)
              have := hL d hdl
              omega
        oreq := fun d hd x hr => by
          rcases hR x d hd hr with ⟨hr2, hreg⟩ | ⟨hr1, hn2⟩
          · by_cases h2 : O2 d
            · rcases G2.oreq d h2 x hr2 with h' | h'
              · exact Or.inl (Or.inr h')
              · exact Or.inr (hHd2 x h')
            · obtain ⟨_, hdlt⟩ : O1 d ∧ (d < sb.g.re ∨ L d) := (hO d hd).elim (fun h => (h2 h).elim) id
              rcases hdlt with hdlt | hdl
              · rcases hreg with h' | h'
                · omega
                · exact (h2 (hRegO d hd h')).elim
              · exact (hLR x d hdl hr2).elim
          · have h1 : O1 d := (hO d hd).elim (fun h => (hn2 h).elim) (·.1)
            rcases G1.oreq d h1 x hr1 with h' | h'
            · exact Or.inl (Or.inl h')
            · rcases G1.hd x h' with h'' | h''
              · exact Or.inl (Or.inl h'')
              · exact Or.inr (hdrop d hd x hr1 h' h'') }
  refine ⟨⟨?loc, ?cdef, ?ctag, ?dfr, _, seg⟩, M2, fun x hx => (G2.new x hx).1, seg⟩
  case ctag =>
    intro k e hk hn
    cases hb : HoonMap.get sb.g.cond k with
    | some e' =>
      have hkb : k < sb.g.re := (hokb.cond k e' hb).1
      rw [S2.loc.cond k hkb (fun h => h), hb] at hk
      cases hk
      exact S1.ctag k _ hb hn
    | none =>
      rcases S2.ctag k e hk hb with h | ⟨x, hx, ht⟩
      · exact Or.inl h
      · rcases hT2tag x e.2 hx ht with h | h
        · exact Or.inl h
        · exact Or.inr h
  case dfr =>
    intro x b hb d hdb hd hr
    obtain ⟨x0, b0, hx0, hb0, hd0⟩ := S2.dfr x b hb d hdb (Nat.lt_of_lt_of_le hd S1.loc.re_le) (fun h2 => by
      rcases hReg2 d h2 with h | h
      · omega
      · exact hr h)
    obtain ⟨x1, b1, hx1, hb1, hd1⟩ := S1.dfr x0 b0 hb0 d hd0 hd hr
    rcases hx1 with hx1 | hx1
    · rcases hx0 with hx0 | hx0
      · exact ⟨x1, b1, Or.inl (hx1.trans hx0), hb1, hd1⟩
      · have := (hoka.lab x1 b1 hb1).1
        have := (hE2 x0 hx0).1
        omega
    · exact ⟨x1, b1, Or.inr hx1, hb1, hd1⟩
  case loc =>
    refine S1.loc.trans S2.loc (fun x h => Or.inl (hE2 x h).1) (fun k h => h.elim) (fun t ht => ?_)
      (fun r hr => ?_)
    · rcases ht with ht | ht
      · rcases G1.hd t (hT2 t ht) with h' | h'
        · exact Or.inl (G1.new t h').1
        · exact Or.inr (Or.inl h')
      · exact hOT2 t ht
    · rcases hr with hr | ⟨e, b, he, hb, hr⟩
      · exact (hReg2 r hr).imp_right Or.inl
      · exact S1.loc.names e b hb (Or.inl (hE2 e he).1) r hr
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

/-- **A segment, then a later step that changes no old block and whose targets are heads of the segment**
(`StructP.seq1` with no block for the later step to change and no register made later). -/
theorem StructP.seq0 {sa sb sc : GenSf TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd1 : Nat → Prop}
    {R1 : Nat → Nat → Prop} {O1 Reg2 Sur2 tgt2 Hd2 : Nat → Prop} {R2 : Nat → Nat → Prop} {O2 : Nat → Prop}
    {Hd : Nat → Prop} {R : Nat → Nat → Prop} {O : Nat → Prop} (hoka : StOK sa) (hokb : StOK sb) (hokc : StOK sc)
    (S1 : StructP sa.g sb.g Ent Reg Sur tgt region Hd1 R1 O1)
    (S2 : StructP sb.g sc.g (fun _ => False) Reg2 Sur2 tgt2 region Hd2 R2 O2)
    (htgt : ∀ t, tgt t → t < sa.g.bo) (hT2 : ∀ t, tgt2 t → Hd1 t)
    (hHd2 : ∀ h, Hd2 h → Hd h) (hHd : ∀ h, Hd h → Hd2 h ∨ Hd1 h)
    (hReg2 : ∀ r, Reg2 r → sa.g.re ≤ r ∨ Reg r) (hRegO : ∀ d, O d → Reg2 d → O2 d)
    (hSur2 : ∀ d, Sur2 d → sa.g.re ≤ d ∨ Sur d) (hO : ∀ d, O d → O2 d ∨ (O1 d ∧ d < sb.g.re))
    (hR : ∀ x d, O d → R x d → (R2 x d ∧ (sb.g.re ≤ d ∨ Reg2 d)) ∨ (R1 x d ∧ ¬ O2 d))
    (hR2 : ∀ x d, O d → O2 d → R2 x d → R x d) (hR1 : ∀ x d, O d → R1 x d → R x d ∨ O2 d)
    (hkeep : ∀ h, Hd h → ¬ Hd2 h → ∀ d, O d → O1 d ∧ ∀ x, R1 x d → R x d)
    (hdrop : ∀ d, O d → ∀ h, R1 h d → Hd1 h → tgt h → Hd h) :
    StructP sa.g sc.g Ent Reg Sur tgt region Hd R O := by
  obtain ⟨M1, G1⟩ := S1.spine
  exact (StructP.seq1 (L := fun _ => False) hoka hokb hokc S1 G1 S2 (fun _ h => h.elim) (fun _ _ h => h.elim)
    htgt hT2 hHd2 hHd hReg2 hRegO hSur2 (fun d hd => (hO d hd).imp_right (fun h => ⟨h.1, Or.inl h.2⟩))
    (fun _ h => h.elim) (fun _ _ h => h.elim) hR hR2 hR1 hkeep hdrop).1

/-! ## 4. The same shape read with other names, and in a state with the same content -/

/-- The sets of the statement up to equivalence; more registers allowed. -/
theorem StructP.congr {ga gb : Gen TM} {Ent Reg Sur tgt Ent' Reg' Sur' tgt' : Nat → Prop} {region : List Nat}
    {Hd Hd' : Nat → Prop} {R : Nat → Nat → Prop} {O : Nat → Prop}
    (S : StructP ga gb Ent Reg Sur tgt region Hd R O) (hE : ∀ x, Ent x ↔ Ent' x) (hT : ∀ t, tgt t ↔ tgt' t)
    (hH : ∀ h, Hd h ↔ Hd' h) (hG : ∀ r, Reg r → Reg' r) (hS : ∀ r, Sur r → Sur' r) :
    StructP ga gb Ent' Reg' Sur' tgt' region Hd' R O := by
  obtain ⟨M, G⟩ := S.spine
  have hOT : ∀ t, OldT ga Ent t → OldT ga Ent' t := fun t ⟨e, b, he, h⟩ => ⟨e, b, (hE e).1 he, h⟩
  have hOG : ∀ r, OldG ga Ent r → OldG ga Ent' r := fun r ⟨e, b, he, h⟩ => ⟨e, b, (hE e).1 he, h⟩
  refine ⟨⟨S.loc.bo_le, S.loc.re_le, S.loc.id_le, S.loc.tags, fun x hx hn => S.loc.raw x hx (fun h => hn ((hE x).1 h)),
      fun x b hb hx t ht => ?_, fun x b hb hx r hr => ?_, S.loc.cond⟩, fun k e hk hn => (S.cdef k e hk hn).imp_right (hS _),
    fun k e hk hn => (S.ctag k e hk hn).imp_right (fun ⟨x, hx, h⟩ => ⟨x, (hE x).1 hx, h⟩),
    fun x b hb d hd hlt hr => by
      obtain ⟨x0, b0, hx0, h0⟩ := S.dfr x b hb d hd hlt (fun h => hr (hG d h))
      exact ⟨x0, b0, hx0.imp_right (hE x0).1, h0⟩, M, ?_⟩
  · rcases S.loc.edge x b hb (hx.imp_right (hE x).2) t ht with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hT t).1 h))
    · exact Or.inr (Or.inr (hOT t h))
  · rcases S.loc.names x b hb (hx.imp_right (hE x).2) r hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hG r h))
    · exact Or.inr (Or.inr (hOG r h))
  · exact
      { new := G.new
        ex := G.ex
        hd := fun h hh => (G.hd h ((hH h).2 hh)).imp_right (hT h).1
        into := fun x b hx hb t ht => (G.into x b hx hb t ht).imp_right (hT t).1
        closed := G.closed
        side := fun x b hx hxx hb t ht => (G.side x b hx (hxx.imp_right (hE x).2) hb t ht).imp_right (hOT t)
        prox := G.prox
        tags := G.tags
        dfm := fun d hd h hh => (G.dfm d hd h ((hH h).2 hh)).stop_mono (fun y hy => (hT y).2 hy)
        n2 := G.n2
        oreq := fun d hd x hr => (G.oreq d hd x hr).imp_right (hH x).1 }

/-- The same shape in a state with the same content. -/
theorem StructP.of_eq {ga gb gb' : Gen TM} {Ent Reg Sur tgt : Nat → Prop} {region : List Nat} {Hd : Nat → Prop}
    {R : Nat → Nat → Prop} {O : Nat → Prop} (S : StructP ga gb Ent Reg Sur tgt region Hd R O)
    (hbo : gb'.bo = gb.bo) (hre : gb'.re = gb.re) (hid : gb'.id = gb.id)
    (hbl : ∀ x, HoonMap.get gb'.blocks x = HoonMap.get gb.blocks x)
    (hco : ∀ k, HoonMap.get gb'.cond k = HoonMap.get gb.cond k)
    (htg : ∀ x, HoonMap.get gb'.tags x = HoonMap.get gb.tags x) :
    StructP ga gb' Ent Reg Sur tgt region Hd R O := by
  obtain ⟨M, G⟩ := S.spine
  refine ⟨⟨by rw [hbo]; exact S.loc.bo_le, by rw [hre]; exact S.loc.re_le, by rw [hid]; exact S.loc.id_le,
      fun x hx => by rw [htg]; exact S.loc.tags x hx, fun x hx hn => by rw [hbl]; exact S.loc.raw x hx hn,
      fun x b hb => S.loc.edge x b (by rw [← hbl]; exact hb), fun x b hb => S.loc.names x b (by rw [← hbl]; exact hb),
      fun k hk hn => by rw [hco]; exact S.loc.cond k hk hn⟩,
    fun k e hk => S.cdef k e (by rw [← hco]; exact hk), fun k e hk => S.ctag k e (by rw [← hco]; exact hk),
    fun x b hb => S.dfr x b (by rw [← hbl]; exact hb), M, ?_⟩
  exact
    { new := fun x hx => by rw [hbo]; exact G.new x hx
      ex := fun x hx => by rw [hbl]; exact G.ex x hx
      hd := G.hd
      into := fun x b hx hb => G.into x b hx (by rw [← hbl]; exact hb)
      closed := fun x b hx hb => G.closed x b hx (by rw [← hbl]; exact hb)
      side := fun x b hx hxx hb => G.side x b hx hxx (by rw [← hbl]; exact hb)
      prox := fun x b hx hb k hk e he => G.prox x b hx (by rw [← hbl]; exact hb) k hk e (by rw [← hco]; exact he)
      tags := fun x t hx ht => G.tags x t hx (by rw [← htg]; exact ht)
      dfm := fun d hd h hh => DefTo.congr_on (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
        (fun y b _ hb => by rw [hbl]; exact hb) (fun _ _ hr => hr) (G.dfm d hd h hh) trivial
      n2 := fun d hd x b hb => G.n2 d hd x b (by rw [← hbl]; exact hb)
      oreq := G.oreq }

/-! ## 5. The static part of a well formed state, kept -/

theorem StatOK.of_eq {g g' : Gen TM} (h : StatOK g) (hbo : g'.bo = g.bo) (hid : g'.id = g.id)
    (hbl : ∀ x, HoonMap.get g'.blocks x = HoonMap.get g.blocks x)
    (hco : ∀ k, HoonMap.get g'.cond k = HoonMap.get g.cond k)
    (htg : ∀ x, HoonMap.get g'.tags x = HoonMap.get g.tags x) : StatOK g' :=
  ⟨fun x b hb r hr => by rw [hco]; exact h.prox x b (by rw [← hbl]; exact hb) r hr,
    fun k e hk => by rw [hco]; exact h.prox2 k e (by rw [← hco]; exact hk),
    fun o t ht => by rw [hbo]; exact h.taglab o t (by rw [← htg]; exact ht),
    fun o t ht i hi => by rw [hid]; exact h.tagb o t (by rw [← htg]; exact ht) i hi,
    fun k e hk i hi => by rw [hid]; exact h.tagc k e (by rw [← hco]; exact hk) i hi⟩

/-- A greater counter of registers. -/
theorem StatOK.rebump {g : Gen TM} (h : StatOK g) (n : Nat) : StatOK { g with re := n } :=
  ⟨h.prox, h.prox2, h.taglab, h.tagb, h.tagc⟩

/-- A new block that defines and passes no proxy. -/
theorem StatOK.emit {s : GenSf TM} (h : StatOK s.g) (b : Blob)
    (hb : ∀ r ∈ Opt.blockDefs b ++ (Opt.getJmps b.fin).flatMap Opt.jmpRegs, HoonMap.get s.g.cond r = none) :
    StatOK (emitS s b).g := by
  refine ⟨fun x b' hb' r hr => ?_, h.prox2, fun o t ht => Nat.lt_succ_of_lt (h.taglab o t ht), h.tagb, h.tagc⟩
  have hb'' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) x = some b' := hb'
  rw [HoonMap.get_put] at hb''
  split at hb''
  · cases hb''; exact hb r hr
  · exact h.prox x b' hb'' r hr

/-- A tag for a block below `bo-gen`, of ids below `id-gen`. -/
theorem StatOK.tag {g : Gen TM} (h : StatOK g) (o : Nat) (t : List Nat) (ho : o < g.bo) (ht : ∀ i ∈ t, i < g.id) :
    StatOK { g with tags := HoonMap.put g.tags o t } := by
  refine ⟨h.prox, h.prox2, fun x t' hx => ?_, fun x t' hx i hi => ?_, h.tagc⟩
  · have hx' : HoonMap.get (HoonMap.put g.tags o t) x = some t' := hx
    rw [HoonMap.get_put] at hx'
    split at hx'
    · rename_i e; rw [e]; exact ho
    · exact h.taglab x t' hx'
  · have hx' : HoonMap.get (HoonMap.put g.tags o t) x = some t' := hx
    rw [HoonMap.get_put] at hx'
    split at hx'
    · cases hx'; exact ht i hi
    · exact h.tagb x t' hx' i hi

/-- A new region id. -/
theorem StatOK.idbump {g : Gen TM} (h : StatOK g) : StatOK { g with id := g.id + 1 } :=
  ⟨h.prox, h.prox2, h.taglab, fun o t ht i hi => Nat.lt_succ_of_lt (h.tagb o t ht i hi),
    fun k e hk i hi => Nat.lt_succ_of_lt (h.tagc k e hk i hi)⟩

end Formalization.SkaModel.RunSpec
