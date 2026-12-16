import lemmas.RunS.RunMonoCall

/-! # (BORN): the soft call is born, `+soft-new` and `+soft-bond` (track RN1, Opus 5.5, 2026-12-16)

SPEC-CASES section 5.8; Hoon lines 4041 to 4045 and 4051 (`+soft-new` at the block of the call), 4091 to 4096
(`+soft-bond` when the block is soft), `+soft-new` at line 5240, `+soft-bond` at line 5257.

```
=?  gen  sof  (soft-new o %call b-callee rin sub-ned b-sur pro out ~ key)
...
?.  (~(has by soft.gen) call-block)  [nex-arg gen]
(soft-bond nex-arg region)
```

`+soft-bond` puts three blocks in front of the block of the call, each a hop to the next (`last` at `bo-gen`,
the block of the bond after it, the head after that), tags the block of the bond with the region, moves the
record of the call to the key of the block of the bond, and hands back the need of the callee as ONE entry at a
fresh soft label `n` whose record is `[o 1 1]` (the main label: the whole subject of the callee).

Contents.  Section 1: the state after `+soft-bond` (`bondS`) as the model computes it (`softBond_eq`), and that
it is well formed (`StOK_bornS`) and changes nothing old (`born_ext`).  Section 2: the law of the blocks (BORN)
at the run of the open code. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The state after `+soft-new` and `+soft-bond` -/

/-- A block that hops to `t`. -/
def hopB (t : Nat) : Blob := ⟨[], [], Termin.hop (jmp0 t)⟩

/-- The state after `+soft-new` of the record `c` at the block `o`. -/
def newS (s : GenSf TM) (o : Nat) (c : SoftCall) : GenSf TM := ⟨s.g, HoonMap.put s.soft o c, s.sofp⟩

/-- The three hop blocks of `+soft-bond` in front of the block `call`: `last` at `bo-gen`, the block of the bond,
the head. -/
def bond3 (s : GenSf TM) (call : Nat) : GenSf TM :=
  emitS (emitS (emitS s (hopB call)) (hopB s.g.bo)) (hopB (s.g.bo + 1))

/-- **The state after `+soft-bond`** of the call at the block `call` whose record is `c`, from the state `s`:
the three hop blocks, the tag of the block of the bond, the record moved to the block of the bond with its head
and its last block, and the main label at `bo-gen` of `bond3`. -/
def bondS (s : GenSf TM) (call : Nat) (c : SoftCall) (region : List Nat) : GenSf TM :=
  let s3 := bond3 s call
  let c' : SoftCall := { c with head := s.g.bo + 2, last := s.g.bo }
  ⟨{ s3.g with tags := HoonMap.put s3.g.tags (s.g.bo + 1) region, bo := s3.g.bo + 1 },
    HoonMap.put (HoonMap.del s3.soft call) (s.g.bo + 1) c',
    HoonMap.put s3.sofp (s.g.bo + 3) ⟨s.g.bo + 1, 1, 1⟩⟩

theorem bond3_g_bo (s : GenSf TM) (call : Nat) : (bond3 s call).g.bo = s.g.bo + 3 := rfl
theorem bond3_g_re (s : GenSf TM) (call : Nat) : (bond3 s call).g.re = s.g.re := rfl
theorem bond3_soft (s : GenSf TM) (call : Nat) : (bond3 s call).soft = s.soft := rfl
theorem bond3_sofp (s : GenSf TM) (call : Nat) : (bond3 s call).sofp = s.sofp := rfl
theorem bond3_cond (s : GenSf TM) (call : Nat) : (bond3 s call).g.cond = s.g.cond := rfl
theorem bondS_bo (s : GenSf TM) (call : Nat) (c : SoftCall) (region : List Nat) :
    (bondS s call c region).g.bo = s.g.bo + 4 := rfl
theorem bondS_re (s : GenSf TM) (call : Nat) (c : SoftCall) (region : List Nat) :
    (bondS s call c region).g.re = s.g.re := rfl
theorem bondS_cond (s : GenSf TM) (call : Nat) (c : SoftCall) (region : List Nat) :
    (bondS s call c region).g.cond = s.g.cond := rfl
theorem bondS_drop (s : GenSf TM) (call : Nat) (c : SoftCall) (region : List Nat) :
    (bondS s call c region).g.drop = s.g.drop := rfl

/-- **`+soft-bond` as the model computes it**, on a state that emits code, when the block `call` holds the record
`c` and the need of the callee asks for something. -/
theorem softBond_eq (s : GenSf TM) (hd : s.g.drop = false) (call : Nat) (c : SoftCall)
    (hc : HoonMap.get s.soft call = some c) (sur : Sure LS) (hne : sureEmpty sur = false) (region : List Nat) :
    softBond (⟨ofSure sur, jmp0 call⟩ : NextL LS) region s =
      some (⟨⟨Sure.bunt, [⟨s.g.bo + 3, [], sur⟩]⟩, jmp0 (s.g.bo + 2)⟩, bondS s call c region) := by
  unfold softBond
  have hc' : HoonMap.get s.soft (jmp0 call).there = some c := hc
  have hne' : sureEmpty (ofSure sur).sure = false := hne
  simp [bind, StateT.bind, liftS, emit, oo, emir, setTag, softName, liftO, entNe, hne', hd, pure, StateT.pure,
    emitS, bondS, bond3, hopB, hc']
  exact ⟨rfl, rfl⟩

/-! ### Well formed -/

/-- A record of a soft call that may be put at the block `k` of the state `s`: `k` is a block, a call or a
deferred `%mean` goes on below `bo-gen` and below `k` in every rank of the blocks, the registers of the need and
`pro` are below `re-gen`, and nothing is recorded yet. -/
def NewSoft (s : GenSf TM) (k : Nat) (e : SoftCall) : Prop :=
  (HoonMap.get s.g.blocks k).isSome = true ∧
  (e.kin ≠ 1 → e.out < s.g.bo ∧ ∀ rank : Nat → Nat,
    (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o) → rank e.out < rank k) ∧
  (∀ r ∈ flattenNeed e.ned, r < s.g.re) ∧ (e.kin = 0 → e.pro < s.g.re) ∧ e.req = []

/-- **`StOK` after the soft calls change**: every record is an old one or a new one that may be put there, and
every soft label still names an open call. -/
theorem StOK_softMod {s : GenSf TM} (h : StOK s) (soft' : TM SoftCall)
    (hold : ∀ k e, HoonMap.get soft' k = some e → HoonMap.get s.soft k = some e ∨ NewSoft s k e)
    (hp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get soft' p.o).isSome = true) :
    StOK ⟨s.g, soft', s.sofp⟩ := by
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  refine ⟨h.nodrop, h.lab, ⟨rank, hrank, fun o e he hk => ?_⟩, h.defs, h.cond, h.uses, hp, h.tagl, ?_⟩
  · rcases hold o e he with he | ⟨_, ho, _⟩
    · exact hrankS o e he hk
    · exact (ho hk).2 rank hrank
  · refine ⟨fun o e he => ?_, fun o e he hk => ?_, fun o e he => ?_, fun o e he x hx => ?_, h.soft.lab⟩
    · rcases hold o e he with he | ⟨hb, _⟩
      · exact h.soft.key o e he
      · exact hb
    · rcases hold o e he with he | ⟨_, ho, _⟩
      · exact h.soft.out o e he hk
      · exact (ho hk).1
    · rcases hold o e he with he | ⟨_, _, hr, hpr, _⟩
      · exact h.soft.regs o e he
      · exact ⟨hr, hpr⟩
    · rcases hold o e he with he | ⟨_, _, _, _, hq⟩
      · exact h.soft.req o e he x hx
      · rw [hq] at hx; cases hx

/-- `+set-tag` of a label below `bo-gen`. -/
theorem StOK_tag {s : GenSf TM} (h : StOK s) (o : Nat) (ho : o < s.g.bo) (region : List Nat) :
    StOK ⟨{ s.g with tags := HoonMap.put s.g.tags o region }, s.soft, s.sofp⟩ := by
  refine ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses, h.sofp, fun k t ht => ?_,
    ⟨h.soft.key, h.soft.out, h.soft.regs, h.soft.req, h.soft.lab⟩⟩
  have ht' : HoonMap.get (HoonMap.put s.g.tags o region) k = some t := ht
  rw [HoonMap.get_put] at ht'
  split at ht'
  · rename_i e; rw [e]; exact ho
  · exact h.tagl k t ht'

/-- `+soft-name`: a fresh label at `bo-gen` that names an open call. -/
theorem StOK_name {s : GenSf TM} (h : StOK s) (p : SoftPart) (hp : (HoonMap.get s.soft p.o).isSome = true) :
    StOK ⟨{ s.g with bo := s.g.bo + 1 }, s.soft, HoonMap.put s.sofp s.g.bo p⟩ := by
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  refine ⟨h.nodrop, fun o b hb => ?_, ⟨rank, hrank, hrankS⟩, h.defs, h.cond, h.uses, fun l q hq => ?_,
    fun k t ht => Nat.lt_succ_of_lt (h.tagl k t ht), ?_⟩
  · have := h.lab o b hb
    exact ⟨Nat.lt_succ_of_lt this.1, fun t ht => Nat.lt_succ_of_lt (this.2 t ht)⟩
  · have hq' : HoonMap.get (HoonMap.put s.sofp s.g.bo p) l = some q := hq
    rw [HoonMap.get_put] at hq'
    split at hq'
    · cases hq'; exact hp
    · exact h.sofp l q hq'
  · refine ⟨h.soft.key, fun o e he hk => Nat.lt_succ_of_lt (h.soft.out o e he hk), h.soft.regs, h.soft.req,
      fun l q hq => ?_⟩
    have hq' : HoonMap.get (HoonMap.put s.sofp s.g.bo p) l = some q := hq
    rw [HoonMap.get_put] at hq'
    split at hq'
    · rename_i e
      subst e
      refine ⟨Nat.lt_succ_self _, ?_⟩
      cases hb : HoonMap.get s.g.blocks s.g.bo with
      | none => rfl
      | some b => exact absurd (h.lab _ b hb).1 (Nat.lt_irrefl _)
    · exact ⟨Nat.lt_succ_of_lt (h.soft.lab l q hq').1, (h.soft.lab l q hq').2⟩

/-- **The state after the block of the call, `+soft-new` and `+soft-bond`**, from the state `s1` in which the
block `B` of the call is emitted (at `bo-gen` of `s1`), with the record `c` of `+soft-new`. -/
def bornS (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat) : GenSf TM :=
  bondS (newS (emitS s1 B) s1.g.bo c) s1.g.bo c region

/-- The record of `+soft-new` (Hoon line 5240): `[kin b rin ned sur o o o pro out aux key ~]`. -/
def newRec (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun)) (key : Option Noun) : SoftCall :=
  ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩

theorem softNew_eq (s : GenSf TM) (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd)
    (pro out : Nat) (aux : Option (Nat × Noun)) (key : Option Noun) :
    softNew o kin b rin ned sur pro out aux key s = some ((), newS s o (newRec o kin b rin ned sur pro out aux key)) :=
  rfl

/-- The record after `+soft-bond`. -/
def bornRec (c : SoftCall) (cb : Nat) : SoftCall := { c with head := cb + 3, last := cb + 1 }

section born
variable (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat)

theorem bornS_bo : (bornS s1 B c region).g.bo = s1.g.bo + 5 := rfl
theorem bornS_re : (bornS s1 B c region).g.re = s1.g.re := rfl
theorem bornS_cond : (bornS s1 B c region).g.cond = s1.g.cond := rfl
theorem bornS_drop : (bornS s1 B c region).g.drop = s1.g.drop := rfl

theorem bornS_blocks (k : Nat) : HoonMap.get (bornS s1 B c region).g.blocks k =
    if k = s1.g.bo + 3 then some (hopB (s1.g.bo + 2)) else if k = s1.g.bo + 2 then some (hopB (s1.g.bo + 1))
    else if k = s1.g.bo + 1 then some (hopB s1.g.bo) else if k = s1.g.bo then some B
    else HoonMap.get s1.g.blocks k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put]

theorem bornS_soft (k : Nat) : HoonMap.get (bornS s1 B c region).soft k =
    if k = s1.g.bo + 2 then some (bornRec c s1.g.bo) else if k = s1.g.bo then none else HoonMap.get s1.soft k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put, HoonMap.get_del, bornRec]
  by_cases h2 : k = s1.g.bo + 2
  · rw [if_pos (by omega : k = s1.g.bo + 1 + 1), if_pos h2]
  · rw [if_neg (by omega : ¬k = s1.g.bo + 1 + 1), if_neg h2]
    by_cases h0 : k = s1.g.bo
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]

theorem bornS_sofp (k : Nat) : HoonMap.get (bornS s1 B c region).sofp k =
    if k = s1.g.bo + 4 then some ⟨s1.g.bo + 2, 1, 1⟩ else HoonMap.get s1.sofp k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put]

theorem bornS_tags (k : Nat) : HoonMap.get (bornS s1 B c region).g.tags k =
    if k = s1.g.bo + 2 then some region else HoonMap.get s1.g.tags k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put]

end born

/-- The open code of the born state: the four new blocks and the old ones. -/
theorem bornS_unpM (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat) (k : Nat) :
    HoonMap.get (unpM (bornS s1 B c region).g) k =
      if k = s1.g.bo + 3 then some (hopB (s1.g.bo + 2)) else if k = s1.g.bo + 2 then some (hopB (s1.g.bo + 1))
      else if k = s1.g.bo + 1 then some (hopB s1.g.bo) else if k = s1.g.bo then some (renBlob (unproxy s1.g.cond) B)
      else HoonMap.get (unpM s1.g) k := by
  rw [get_unpM, get_unpM, bornS_blocks, bornS_cond]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rfl

/-- **The born state is well formed** when the block of the call jumps below `bo-gen` of `s1`, its registers are
below `re-gen`, a call goes on at a block that the block of the call jumps to, and the record is that of
`+soft-new` with registers below `re-gen`. -/
theorem StOK_bornS {s1 : GenSf TM} (h : StOK s1) (B : Blob) (hb : ∀ t ∈ finTargets B.fin, t < s1.g.bo)
    (hd : ∀ x ∈ B.par ++ Opt.blockDefs B, x < s1.g.re)
    (hu : ∀ x ∈ B.body.flatMap Opt.poleRegs ++ Opt.finRegs B.fin, x < s1.g.re)
    (c : SoftCall) (hout : c.kin ≠ 1 → c.out ∈ finTargets B.fin)
    (hr : ∀ r ∈ flattenNeed c.ned, r < s1.g.re) (hpro : c.kin = 0 → c.pro < s1.g.re) (hq : c.req = [])
    (region : List Nat) : StOK (bornS s1 B c region) := by
  have h1 : StOK (emitS s1 B) := StOK_emit h B hb hd hu
  have hB : HoonMap.get (emitS s1 B).g.blocks s1.g.bo = some B := by
    show HoonMap.get (HoonMap.put s1.g.blocks s1.g.bo B) s1.g.bo = some B
    rw [HoonMap.get_put, if_pos rfl]
  have h2 : StOK (newS (emitS s1 B) s1.g.bo c) := by
    refine StOK_softMod h1 _ (fun k e he => ?_) (fun l p hp => ?_)
    · have he' : HoonMap.get (HoonMap.put s1.soft s1.g.bo c) k = some e := he
      rw [HoonMap.get_put] at he'
      split at he'
      · rename_i ek
        subst ek; cases he'
        refine Or.inr ⟨by rw [hB]; rfl, fun hk => ⟨?_, fun rank hrank => hrank _ B hB _ (hout hk)⟩,
          hr, hpro, hq⟩
        have := hb _ (hout hk); show _ < s1.g.bo + 1; omega
      · exact Or.inl he'
    · show (HoonMap.get (HoonMap.put s1.soft s1.g.bo c) p.o).isSome = true
      rw [HoonMap.get_put]
      split
      · rfl
      · exact h1.sofp l p hp
  have hn2 : (newS (emitS s1 B) s1.g.bo c).g.bo = s1.g.bo + 1 := rfl
  have h3 : StOK (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo) := by
    unfold bond3
    refine StOK_emit (StOK_emit (StOK_emit h2 _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_ <;>
      simp [hopB, finTargets, jmp0, Opt.blockDefs, Opt.finRegs, Opt.jmpRegs, emitS, newS] <;> omega
  have h4 := StOK_tag h3 (s1.g.bo + 2) (by rw [bond3_g_bo, hn2]; omega) region
  -- the record moves to the block of the bond
  have hk2 : ∀ k, HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks k =
      if k = s1.g.bo + 3 then some (hopB (s1.g.bo + 2)) else if k = s1.g.bo + 2 then some (hopB (s1.g.bo + 1))
      else if k = s1.g.bo + 1 then some (hopB s1.g.bo) else HoonMap.get (emitS s1 B).g.blocks k := by
    intro k
    simp only [bond3, newS, emitS, HoonMap.get_put]
  have h5 : StOK ⟨{ (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g with
      tags := HoonMap.put (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.tags (s1.g.bo + 2) region },
      HoonMap.put (HoonMap.del (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).soft s1.g.bo) (s1.g.bo + 2)
        (bornRec c s1.g.bo),
      (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).sofp⟩ := by
    refine StOK_softMod h4 _ (fun k e he => ?_) (fun l p hp => ?_)
    · rw [HoonMap.get_put] at he
      split at he
      · rename_i ek
        subst ek; cases he
        refine Or.inr ⟨?_, fun hk => ⟨?_, fun rank hrank => ?_⟩, hr, hpro, hq⟩
        · show (HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks (s1.g.bo + 2)).isSome = true
          rw [hk2, if_neg (by omega), if_pos rfl]; rfl
        · have := hb _ (hout hk)
          show c.out < (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.bo
          rw [bond3_g_bo, hn2]; omega
        · show rank c.out < rank (s1.g.bo + 2)
          have r1 := hrank (s1.g.bo + 2) (hopB (s1.g.bo + 1))
            (by show HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks (s1.g.bo + 2) = _
                rw [hk2, if_neg (by omega), if_pos rfl]) (s1.g.bo + 1) (by simp [hopB, finTargets, jmp0])
          have r2 := hrank (s1.g.bo + 1) (hopB s1.g.bo)
            (by show HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks (s1.g.bo + 1) = _
                rw [hk2, if_neg (by omega), if_neg (by omega), if_pos rfl]) s1.g.bo (by simp [hopB, finTargets, jmp0])
          have r3 := hrank s1.g.bo B
            (by show HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks s1.g.bo = _
                rw [hk2, if_neg (by omega), if_neg (by omega), if_neg (by omega), hB]) _ (hout hk)
          omega
      · rw [HoonMap.get_del] at he
        split at he
        · cases he
        · exact Or.inl he
    · rw [HoonMap.get_put]
      split
      · rfl
      · rw [HoonMap.get_del]
        have hp' : HoonMap.get s1.sofp l = some p := hp
        have hlt : p.o < s1.g.bo := h.lab_lt hp'
        rw [if_neg (by omega)]
        show (HoonMap.get (HoonMap.put s1.soft s1.g.bo c) p.o).isSome = true
        rw [HoonMap.get_put, if_neg (by omega)]
        exact h.sofp l p hp'
  have h6 := StOK_name h5 ⟨s1.g.bo + 2, 1, 1⟩ (by
    show (HoonMap.get (HoonMap.put _ (s1.g.bo + 2) (bornRec c s1.g.bo)) (s1.g.bo + 2)).isSome = true
    rw [HoonMap.get_put, if_pos rfl]; rfl)
  exact h6

/-- **Nothing old is changed** by the block of the call, `+soft-new` and `+soft-bond`. -/
theorem born_ext {s1 : GenSf TM} (h : StOK s1) (B : Blob) (hb : ∀ t ∈ finTargets B.fin, t < s1.g.bo)
    (hd : ∀ x ∈ B.par ++ Opt.blockDefs B, x < s1.g.re)
    (hu : ∀ x ∈ B.body.flatMap Opt.poleRegs ++ Opt.finRegs B.fin, x < s1.g.re)
    (c : SoftCall) (hout : c.kin ≠ 1 → c.out ∈ finTargets B.fin)
    (hr : ∀ r ∈ flattenNeed c.ned, r < s1.g.re) (hpro : c.kin = 0 → c.pro < s1.g.re) (hq : c.req = [])
    (region : List Nat) : CallExt s1 (bornS s1 B c region) region where
  ok := StOK_bornS h B hb hd hu c hout hr hpro hq region
  bo_le := by rw [bornS_bo]; omega
  re_le := Nat.le_refl _
  frame := fun o ho => by
    rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  soft_old := fun o ho => by rw [bornS_soft, if_neg (by omega), if_neg (by omega)]
  sofp_old := fun l hl => by rw [bornS_sofp, if_neg (by omega)]
  cond_old := fun k _ => by rw [bornS_cond]
  cond := fun k e he => Or.inl (by rw [bornS_cond] at he; exact he)
  tags := fun o ho => by rw [bornS_tags, if_neg (by omega)]

end Formalization.SkaModel.RunSpec
