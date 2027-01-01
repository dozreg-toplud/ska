import proofs.Sound.Run.RunMonoCall
import proofs.Sound.Run.RunBornCut
import proofs.Sound.Run.RunRecW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (BORN): the soft call is born, `+soft-new` and `+soft-bond`

Hoon lines 4730 to 4734 and 4749 (`+soft-new` at the block of the call), 4779 to 4784 (`+soft-bond` when the block is
soft), `+soft-new`, `+soft-bond`.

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
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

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
  (∀ r ∈ flattenNeed e.ned, r < s.g.re) ∧ (e.kin = 0 → ∀ r ∈ e.pros, r < s.g.re) ∧
  (e.kin = 0 → (∀ r ∈ e.pros, r < s.g.re) ∧ e.pros.length = e.ret.size) ∧ e.req = [] ∧
  (e.kin = 2 → ∀ ep body, e.epil = some (ep, body) → ep < s.g.bo)

/-- **`StOK` after the soft calls change**: every record is an old one or a new one that may be put there, and
every soft label still names an open call. -/
theorem StOK_softMod {s : GenSf TM} (h : StOKw s) (soft' : TM SoftCall)
    (hold : ∀ k e, HoonMap.get soft' k = some e → HoonMap.get s.soft k = some e ∨ NewSoft s k e)
    (hp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get soft' p.o).isSome = true) :
    StOKw ⟨s.g, soft', s.sofp⟩ := by
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  refine ⟨h.nodrop, h.lab, ⟨rank, hrank, fun o e he hk => ?_⟩, h.defs, h.cond, h.uses, hp, h.tagl, ?_, h.zero⟩
  · rcases hold o e he with he | ⟨_, ho, _⟩
    · exact hrankS o e he hk
    · exact (ho hk).2 rank hrank
  · refine ⟨fun o e he => ?_, fun o e he hk => ?_, fun o e he => ?_, fun o e he hk => ?_, fun o e he x hx => ?_, h.soft.lab,
      fun o e he hk2 ep body ha => ?_⟩
    rotate_right
    · rcases hold o e he with he | ⟨_, _, _, _, _, _, hE⟩
      · exact h.soft.epi o e he hk2 ep body ha
      · exact hE hk2 ep body ha
    · rcases hold o e he with he | ⟨hb, _⟩
      · exact h.soft.key o e he
      · exact hb
    · rcases hold o e he with he | ⟨_, ho, _⟩
      · exact h.soft.out o e he hk
      · exact (ho hk).1
    · rcases hold o e he with he | ⟨_, _, hr, hpr, _⟩
      · exact h.soft.regs o e he
      · exact ⟨hr, hpr⟩
    · rcases hold o e he with he | ⟨_, _, _, _, hps, _⟩
      · exact h.soft.pros o e he hk
      · exact hps hk
    · rcases hold o e he with he | ⟨_, _, _, _, _, hq, _⟩
      · exact h.soft.req o e he x hx
      · rw [hq] at hx; cases hx

/-- `+set-tag` of a label below `bo-gen`. -/
theorem StOK_tag {s : GenSf TM} (h : StOKw s) (o : Nat) (ho : o < s.g.bo) (region : List Nat) :
    StOKw ⟨{ s.g with tags := HoonMap.put s.g.tags o region }, s.soft, s.sofp⟩ := by
  refine ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses, h.sofp, fun k t ht => ?_,
    ⟨h.soft.key, h.soft.out, h.soft.regs, h.soft.pros, h.soft.req, h.soft.lab, h.soft.epi⟩, h.zero⟩
  have ht' : HoonMap.get (HoonMap.put s.g.tags o region) k = some t := ht
  rw [HoonMap.get_put] at ht'
  split at ht'
  · rename_i e; rw [e]; exact ho
  · exact h.tagl k t ht'

/-- `+soft-name`: a fresh label at `bo-gen` that names an open call. -/
theorem StOK_name {s : GenSf TM} (h : StOKw s) (p : SoftPart) (hp : (HoonMap.get s.soft p.o).isSome = true) :
    StOKw ⟨{ s.g with bo := s.g.bo + 1 }, s.soft, HoonMap.put s.sofp s.g.bo p⟩ := by
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  refine ⟨h.nodrop, fun o b hb => ?_, ⟨rank, hrank, hrankS⟩, h.defs, h.cond, h.uses, fun l q hq => ?_,
    fun k t ht => Nat.lt_succ_of_lt (h.tagl k t ht), ?_, ⟨Nat.succ_pos _, h.zero.2⟩⟩
  · have := h.lab o b hb
    exact ⟨Nat.lt_succ_of_lt this.1, fun t ht => Nat.lt_succ_of_lt (this.2 t ht)⟩
  · have hq' : HoonMap.get (HoonMap.put s.sofp s.g.bo p) l = some q := hq
    rw [HoonMap.get_put] at hq'
    split at hq'
    · cases hq'; exact hp
    · exact h.sofp l q hq'
  · refine ⟨h.soft.key, fun o e he hk => Nat.lt_succ_of_lt (h.soft.out o e he hk), h.soft.regs,
      h.soft.pros, h.soft.req, fun l q hq => ?_, fun o e he hk2 ep body ha => Nat.lt_succ_of_lt (h.soft.epi o e he hk2 ep body ha)⟩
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

/-- The record of `+soft-new`: `[kin b rin ned sur o o o pro out aux key ~]`. -/
def newRec (o kin : Nat) (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option Noun) (key : Option Noun) : SoftCall :=
  ⟨kin, b, rin, ned, sur, o, o, o, [pro], Rets.one, out, aux, key, []⟩

theorem softNew_eq (s : GenSf TM) (o kin : Nat) (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd)
    (pro out : Nat) (aux : Option Noun) (key : Option Noun) :
    softNew o kin b rin ned sur [pro] Rets.one out aux key s = some ((), newS s o (newRec o kin b rin ned sur pro out aux key)) :=
  rfl

/-- The record that `+soft-new` puts in `soft.gen` at the block of the call `o`, for a product received by the shape
`ret` in the registers `pros`. -/
def callRec (o kin : Nat) (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd) (pros : List Nat) (ret : Rets)
    (out : Nat) (aux : Option Noun) (key : Option Noun) : SoftCall :=
  ⟨kin, b, rin, ned, sur, o, o, o, pros, ret, out, aux, key, []⟩

theorem softNew_rec (s : GenSf TM) (o kin : Nat) (b : Bell) (rin : Option Ring) (ned : Need) (sur : NeedOrd)
    (pros : List Nat) (ret : Rets) (out : Nat) (aux : Option Noun) (key : Option Noun) :
    softNew o kin b rin ned sur pros ret out aux key s =
      some ((), newS s o (callRec o kin b rin ned sur pros ret out aux key)) := rfl

/-- The record after `+soft-bond`. -/
def bornRec (c : SoftCall) (cb : Nat) : SoftCall := { c with head := cb + 3, last := cb + 1 }

section born
variable (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat)

theorem bornS_bo : (bornS s1 B c region).g.bo = s1.g.bo + 5 := rfl
theorem bornS_cond : (bornS s1 B c region).g.cond = s1.g.cond := rfl

theorem bornS_blocks (k : Nat) : HoonMap.get (bornS s1 B c region).g.blocks k =
    if k = s1.g.bo + 3 then some (hopB (s1.g.bo + 2)) else if k = s1.g.bo + 2 then some (hopB (s1.g.bo + 1))
    else if k = s1.g.bo + 1 then some (hopB s1.g.bo) else if k = s1.g.bo then some B
    else HoonMap.get s1.g.blocks k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put]

theorem bornS_soft (k : Nat) : HoonMap.get (bornS s1 B c region).soft k =
    if k = s1.g.bo + 2 then some (bornRec c s1.g.bo) else if k = s1.g.bo then none else HoonMap.get s1.soft k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put, HoonMap.get_del, bornRec]
  by_cases h2 : k = s1.g.bo + 2
  · rw [ite_eq_left (by omega : k = s1.g.bo + 1 + 1), ite_eq_left h2]
  · rw [ite_eq_right (by omega : ¬k = s1.g.bo + 1 + 1), ite_eq_right h2]
    by_cases h0 : k = s1.g.bo
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]

theorem bornS_sofp (k : Nat) : HoonMap.get (bornS s1 B c region).sofp k =
    if k = s1.g.bo + 4 then some ⟨s1.g.bo + 2, 1, 1⟩ else HoonMap.get s1.sofp k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put]

theorem bornS_tags (k : Nat) : HoonMap.get (bornS s1 B c region).g.tags k =
    if k = s1.g.bo + 2 then some region else HoonMap.get s1.g.tags k := by
  simp only [bornS, bondS, bond3, newS, emitS, HoonMap.get_put]

end born

/-- (JUMPS) of the born state: the hop blocks go to new blocks; the block of the call and the soft call go
where `B` and `c` do. -/
theorem bornS_jmps (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat) {T : Nat → Prop}
    (hb : ∀ t ∈ finTargets B.fin, s1.g.bo ≤ t ∨ T t) (hc : c.kin ≠ 1 → s1.g.bo ≤ c.out ∨ T c.out) :
    Jmps s1 (bornS s1 B c region) T := by
  intro t ht hn hj
  refine hj.mono (fun o b' hb' => ?_) (fun o c' hc' hk => ?_)
  · rw [bornS_blocks] at hb'
    split at hb'
    · cases hb'; exact Or.inr (by simp [hopB, finTargets, jmp0]; omega)
    split at hb'
    · cases hb'; exact Or.inr (by simp [hopB, finTargets, jmp0]; omega)
    split at hb'
    · cases hb'; exact Or.inr (by simp [hopB, finTargets, jmp0]; omega)
    split at hb'
    · cases hb'
      refine Or.inr (fun hm => ?_)
      rcases hb t hm with h | h
      · omega
      · exact hn h
    · exact Or.inl ⟨o, b', hb', rfl⟩
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      refine Or.inr (fun e => ?_)
      have hk' : c.kin ≠ 1 := hk
      have e' : c.out = t := e
      rcases hc hk' with h | h
      · omega
      · exact hn (e' ▸ h)
    split at hc'
    · cases hc'
    · exact Or.inl ⟨o, c', hc', rfl, rfl⟩

/-- (TH-NOJMP) of the born state: the hop blocks go to the three blocks below the head, so an old label and a label
from the head up is a jump target only if `B` or `c` goes there. -/
theorem bornS_noJmp (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat) {t : Nat}
    (hj : NoJmp s1 t) (ht : t < s1.g.bo ∨ s1.g.bo + 3 ≤ t)
    (hb : t ∉ finTargets B.fin) (hc : c.kin ≠ 1 → c.out ≠ t) : NoJmp (bornS s1 B c region) t := by
  refine hj.mono (fun o b' hb' => ?_) (fun o c' hc' hk => ?_)
  · rw [bornS_blocks] at hb'
    split at hb'
    · cases hb'; exact Or.inr (by simp [hopB, finTargets, jmp0]; omega)
    split at hb'
    · cases hb'; exact Or.inr (by simp [hopB, finTargets, jmp0]; omega)
    split at hb'
    · cases hb'; exact Or.inr (by simp [hopB, finTargets, jmp0]; omega)
    split at hb'
    · cases hb'; exact Or.inr hb
    · exact Or.inl ⟨o, b', hb', rfl⟩
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'; exact Or.inr (hc hk)
    split at hc'
    · cases hc'
    · exact Or.inl ⟨o, c', hc', rfl, rfl⟩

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
    (hr : ∀ r ∈ flattenNeed c.ned, r < s1.g.re) (hpro : c.kin = 0 → ∀ r ∈ c.pros, r < s1.g.re)
    (hps : c.kin = 0 → (∀ r ∈ c.pros, r < s1.g.re) ∧ c.pros.length = c.ret.size) (hq : c.req = [])
    (region : List Nat) (hnb : ∀ t ∈ finTargets B.fin, HoonMap.get s1.soft t = none)
    (hpl : c.plain = s1.g.bo) (hnd : (flattenNeed c.ned).Nodup)
    (hnp : ∀ r ∈ flattenNeed c.ned, HoonMap.get s1.g.cond r = none)
    (hsl : sureNoLax c.sur = true) (hbv : c.b.less ≠ Sock.void)
    (hB0 : c.kin = 0 → B = ⟨[], softCallOps c (flattenNeed c.ned), Termin.hop (jmp0 c.out)⟩)
    (hep : c.kin = 2 → ∀ ep body, c.epil = some (ep, body) → ep < s1.g.bo)
    (hkin : c.kin ≤ 2) (hax : c.kin = 2 → ∃ body, c.aux = some body)
    (hpn : c.kin = 0 → ∀ r ∈ c.pros, HoonMap.get s1.g.cond r = none)
    (hepO : c.kin = 2 → ∀ ep body, c.epil = some (ep, body) → ∀ o' c', HoonMap.get s1.soft o' = some c' →
      ¬ OwnLab o' c' ep)
    (hB2 : c.kin = 2 → B.fin = Termin.hop (jmp0 c.out))
    (hB1 : c.kin = 1 → B = ⟨[], [], jumpOpR c.b c.rin Option.none (flattenNeed c.ned)⟩)
    (hB2x : c.kin = 2 → ∀ body, c.aux = some body →
      B = ⟨[], [Pole.hmp c.b (flattenNeed c.ned) body], Termin.hop (jmp0 c.out)⟩)
    (hnl2 : c.kin = 2 → noLax c.ned = true)
    (hepS : c.kin = 2 → ∀ ep body, c.epil = some (ep, body) →
      (∃ b : Blob, HoonMap.get s1.g.blocks ep = some b ∧ b.par = [] ∧ hopJmp b.fin ≠ Option.none ∧
        b.body.getLast?.map Pole.isHme = some true) ∧ HoonMap.get s1.g.tags ep = none) :
    StOK (bornS s1 B c region) := by
  have h1 : StOKw (emitS s1 B) := StOKw_emit h.w B hb hd hu
  have hB : HoonMap.get (emitS s1 B).g.blocks s1.g.bo = some B := by
    show HoonMap.get (HoonMap.put s1.g.blocks s1.g.bo B) s1.g.bo = some B
    rw [HoonMap.get_put, ite_eq_left rfl]
  have h2 : StOKw (newS (emitS s1 B) s1.g.bo c) := by
    refine StOK_softMod h1 _ (fun k e he => ?_) (fun l p hp => ?_)
    · have he' : HoonMap.get (HoonMap.put s1.soft s1.g.bo c) k = some e := he
      rw [HoonMap.get_put] at he'
      split at he'
      · rename_i ek
        subst ek; cases he'
        refine Or.inr ⟨by rw [hB]; rfl, fun hk => ⟨?_, fun rank hrank => hrank _ B hB _ (hout hk)⟩,
          hr, hpro, hps, hq, fun hk2 ep body ha => Nat.lt_succ_of_lt (hep hk2 ep body ha)⟩
        have := hb _ (hout hk); show _ < s1.g.bo + 1; omega
      · exact Or.inl he'
    · show (HoonMap.get (HoonMap.put s1.soft s1.g.bo c) p.o).isSome = true
      rw [HoonMap.get_put]
      split
      · rfl
      · exact h1.sofp l p hp
  have hn2 : (newS (emitS s1 B) s1.g.bo c).g.bo = s1.g.bo + 1 := rfl
  have h3 : StOKw (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo) := by
    unfold bond3
    refine StOKw_emit (StOKw_emit (StOKw_emit h2 _ ?_ ?_ ?_) _ ?_ ?_ ?_) _ ?_ ?_ ?_ <;>
      simp [hopB, finTargets, jmp0, Opt.blockDefs, Opt.finRegs, Opt.jmpRegs, emitS, newS] <;> omega
  have h4 := StOK_tag h3 (s1.g.bo + 2) (by rw [bond3_g_bo, hn2]; omega) region
  -- the record moves to the block of the bond
  have hk2 : ∀ k, HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks k =
      if k = s1.g.bo + 3 then some (hopB (s1.g.bo + 2)) else if k = s1.g.bo + 2 then some (hopB (s1.g.bo + 1))
      else if k = s1.g.bo + 1 then some (hopB s1.g.bo) else HoonMap.get (emitS s1 B).g.blocks k := by
    intro k
    simp only [bond3, newS, emitS, HoonMap.get_put]
  have h5 : StOKw ⟨{ (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g with
      tags := HoonMap.put (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.tags (s1.g.bo + 2) region },
      HoonMap.put (HoonMap.del (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).soft s1.g.bo) (s1.g.bo + 2)
        (bornRec c s1.g.bo),
      (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).sofp⟩ := by
    refine StOK_softMod h4 _ (fun k e he => ?_) (fun l p hp => ?_)
    · rw [HoonMap.get_put] at he
      split at he
      · rename_i ek
        subst ek; cases he
        refine Or.inr ⟨?_, fun hk => ⟨?_, fun rank hrank => ?_⟩, hr, hpro, hps, hq, fun hk2 ep body ha => by
          have := hep hk2 ep body ha
          show ep < (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.bo
          rw [bond3_g_bo, hn2]; omega⟩
        · show (HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks (s1.g.bo + 2)).isSome = true
          rw [hk2, ite_eq_right (by omega), ite_eq_left rfl]; rfl
        · have := hb _ (hout hk)
          show c.out < (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.bo
          rw [bond3_g_bo, hn2]; omega
        · show rank c.out < rank (s1.g.bo + 2)
          have r1 := hrank (s1.g.bo + 2) (hopB (s1.g.bo + 1))
            (by show HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks (s1.g.bo + 2) = _
                rw [hk2, ite_eq_right (by omega), ite_eq_left rfl]) (s1.g.bo + 1) (by simp [hopB, finTargets, jmp0])
          have r2 := hrank (s1.g.bo + 1) (hopB s1.g.bo)
            (by show HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks (s1.g.bo + 1) = _
                rw [hk2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]) s1.g.bo (by simp [hopB, finTargets, jmp0])
          have r3 := hrank s1.g.bo B
            (by show HoonMap.get (bond3 (newS (emitS s1 B) s1.g.bo c) s1.g.bo).g.blocks s1.g.bo = _
                rw [hk2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hB]) _ (hout hk)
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
        rw [ite_eq_right (by omega)]
        show (HoonMap.get (HoonMap.put s1.soft s1.g.bo c) p.o).isSome = true
        rw [HoonMap.get_put, ite_eq_right (by omega)]
        exact h.sofp l p hp'
  have h6 := StOK_name h5 ⟨s1.g.bo + 2, 1, 1⟩ (by
    show (HoonMap.get (HoonMap.put _ (s1.g.bo + 2) (bornRec c s1.g.bo)) (s1.g.bo + 2)).isSome = true
    rw [HoonMap.get_put, ite_eq_left rfl]; rfl)
  have h6' : StOKw (bornS s1 B c region) := h6
  -- (DOM) of the born state: the head (`bo-gen` + 3) is the one block that jumps to the block of the bond
  -- (`bo-gen` + 2), which is tagged and hops to `last` (`bo-gen` + 1), which hops to the block of the call
  have hsN : ∀ k, s1.g.bo ≤ k → HoonMap.get s1.soft k = none := fun k hk => h.soft_none hk
  have tagN : ∀ k, s1.g.bo ≤ k → HoonMap.get s1.g.tags k = none := by
    intro k hk
    cases ht : HoonMap.get s1.g.tags k with
    | none => rfl
    | some t => have := h.tagl k t ht; omega
  refine h6'.ok ⟨fun x b hx t ht c' hc' => ?_, fun o c' hc' hk => ?_, fun l sp c' hl hc' => ?_,
    fun x b hx htg t ht => ?_, fun l sp c' hl hc' => ?_, ?_, ?_, fun o c' hc' => (by
      -- (PLAIN-NB): the new `plain` is `bo-gen`, where the record no longer is; an old `plain` is below
      rw [bornS_soft] at hc'
      by_cases h2 : o = s1.g.bo + 2
      · rw [ite_eq_left h2] at hc'; cases hc'
        show HoonMap.get (bornS s1 B c region).soft c.plain = none
        rw [hpl, bornS_soft, ite_eq_right (by omega), ite_eq_left rfl]
      · rw [ite_eq_right h2] at hc'
        by_cases h0 : o = s1.g.bo
        · rw [ite_eq_left h0] at hc'; cases hc'
        · rw [ite_eq_right h0] at hc'
          have := h.plain_lt hc'
          rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]
          exact h.dom.plainNB o c' hc'), fun o c1 o' c2 h1 h2 hne x hx hx' => (by
      -- (OWN-APART): the four blocks of the new call are new; its epilogue is a label of no open call
      have hnew : ∀ y, OwnLab (s1.g.bo + 2) (bornRec c s1.g.bo) y →
          s1.g.bo ≤ y ∨ (c.kin = 2 ∧ ∃ body, c.epil = some (y, body)) := by
        intro y hy
        rcases hy with e | e | e | e | e
        · left; rw [e]; show s1.g.bo ≤ s1.g.bo + 3; omega
        · left; omega
        · left; rw [e]; show s1.g.bo ≤ s1.g.bo + 1; omega
        · left; rw [e]; show s1.g.bo ≤ c.plain; omega
        · right; exact e
      have hcross : ∀ y k ck, HoonMap.get s1.soft k = some ck →
          OwnLab (s1.g.bo + 2) (bornRec c s1.g.bo) y → ¬ OwnLab k ck y := by
        intro y k ck hk hy hy'
        rcases hnew y hy with hge | ⟨hk2, body, ha⟩
        · have := h.ownLab_lt hk hy'; omega
        · exact hepO hk2 y body ha k ck hk hy'
      rw [bornS_soft] at h1 h2
      by_cases a2 : o = s1.g.bo + 2
      · rw [ite_eq_left a2] at h1; cases h1
        have b2 : o' ≠ s1.g.bo + 2 := fun e => hne (a2.trans e.symm)
        rw [ite_eq_right b2] at h2
        by_cases b0 : o' = s1.g.bo
        · rw [ite_eq_left b0] at h2; cases h2
        · rw [ite_eq_right b0] at h2
          subst a2
          exact hcross x o' c2 h2 hx hx'
      · rw [ite_eq_right a2] at h1
        by_cases a0 : o = s1.g.bo
        · rw [ite_eq_left a0] at h1; cases h1
        · rw [ite_eq_right a0] at h1
          by_cases b2 : o' = s1.g.bo + 2
          · rw [ite_eq_left b2] at h2; cases h2
            subst b2
            exact hcross x o c1 h1 hx' hx
          · rw [ite_eq_right b2] at h2
            by_cases b0 : o' = s1.g.bo
            · rw [ite_eq_left b0] at h2; cases h2
            · rw [ite_eq_right b0] at h2
              exact h.dom.apart o c1 o' c2 h1 h2 hne x hx hx')⟩
  rotate_right
  · -- (SHAPE): the three hop blocks of the new call; an old call keeps its blocks
    have hold : ∀ x b, HoonMap.get s1.g.blocks x = some b → HoonMap.get (bornS s1 B c region).g.blocks x = some b := by
      intro x b hx
      have := (h.lab x b hx).1
      rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact hx
    have told : ∀ x, x < s1.g.bo → HoonMap.get s1.g.tags x = none →
        HoonMap.get (bornS s1 B c region).g.tags x = none := by
      intro x hx hn
      rw [bornS_tags, ite_eq_right (by omega)]; exact hn
    intro k c' hc'
    rw [bornS_soft] at hc'
    by_cases h2 : k = s1.g.bo + 2
    · rw [ite_eq_left h2] at hc'; cases hc'
      subst h2
      refine ⟨⟨hopB (s1.g.bo + 2), by rw [bornS_blocks]; exact ite_eq_left rfl, rfl, rfl⟩,
        ⟨hopB (s1.g.bo + 1), by rw [bornS_blocks, ite_eq_right (by omega), ite_eq_left rfl], rfl, rfl⟩,
        ⟨hopB s1.g.bo, by
          show HoonMap.get (bornS s1 B c region).g.blocks (s1.g.bo + 1) = _
          rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl], rfl, by
          show (hopB s1.g.bo).fin = Termin.hop (jmp0 c.plain)
          rw [hpl]; rfl⟩,
        by show HoonMap.get (bornS s1 B c region).g.tags (s1.g.bo + 3) = none
           rw [bornS_tags, ite_eq_right (by omega)]; exact tagN _ (by omega),
        by show HoonMap.get (bornS s1 B c region).g.tags (s1.g.bo + 1) = none
           rw [bornS_tags, ite_eq_right (by omega)]; exact tagN _ (by omega),
        hnd, hnp, hsl, hbv, fun hk => by
          -- (PLAIN0): the block of the call is the block that `+soft-new` was handed
          show HoonMap.get (bornS s1 B c region).g.blocks c.plain = some _
          rw [hpl, bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hB0 hk]
          rfl, hkin, ⟨by show c.plain + 2 = s1.g.bo + 2; rw [hpl], rfl, rfl⟩, fun hk => by
          exact hax hk, fun hk r hr => by
          show HoonMap.get (bornS s1 B c region).g.cond r = none
          rw [bornS_cond]; exact hpn hk r hr, fun hk => ⟨B, by
            show HoonMap.get (bornS s1 B c region).g.blocks c.plain = some B
            rw [hpl, bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl],
            hB2 hk⟩, fun _ => by
          show HoonMap.get (bornS s1 B c region).g.tags c.plain = none
          rw [hpl, bornS_tags, ite_eq_right (by omega)]; exact tagN _ (Nat.le_refl _), fun b hb p hp => by
          have hb' : HoonMap.get (bornS s1 B c region).g.blocks (s1.g.bo + 2) = some b := hb
          rw [bornS_blocks, ite_eq_right (by omega), ite_eq_left rfl] at hb'
          cases hb'
          simp [hopB] at hp, fun hk => by
          -- (PLAIN1): the block of a tail call is the block that `+soft-new` was handed
          show HoonMap.get (bornS s1 B c region).g.blocks c.plain = some _
          rw [hpl, bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          exact congrArg some (hB1 hk), fun hk body ha => by
          -- (PLAIN2X): the prologue block of a deferred `%mean` is the block that `+soft-new` was handed
          show HoonMap.get (bornS s1 B c region).g.blocks c.plain = some _
          rw [hpl, bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          exact congrArg some (hB2x hk body ha), by
          -- (LAST-EMPTY): `last` is the hop block that `+soft-bond` emits
          show HoonMap.get (bornS s1 B c region).g.blocks (s1.g.bo + 1) = some ⟨[], [], Termin.hop (jmp0 c.plain)⟩
          rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hpl]; rfl, hnl2,
          fun hk ep body ha => by
            -- (EPI-SHAPE): the epilogue of a new deferred `%mean` is an old block, kept
            obtain ⟨⟨b, g, r⟩, _⟩ := hepS hk ep body ha
            exact ⟨b, hold _ b g, r⟩,
          fun hk ep body ha => told _ (hep hk ep body ha) (hepS hk ep body ha).2⟩
    · rw [ite_eq_right h2] at hc'
      by_cases h0 : k = s1.g.bo
      · rw [ite_eq_left h0] at hc'; cases hc'
      · rw [ite_eq_right h0] at hc'
        have H := h.dom.shape k c' hc'
        obtain ⟨b1, g1, p1, f1⟩ := H.head
        obtain ⟨b2, g2, p2, f2⟩ := H.bond
        obtain ⟨b3, g3, p3, f3⟩ := H.last
        exact ⟨⟨b1, hold _ b1 g1, p1, f1⟩, ⟨b2, hold _ b2 g2, p2, f2⟩, ⟨b3, hold _ b3 g3, p3, f3⟩,
          told _ (h.head_lt hc') H.htag, told _ (h.last_lt hc') H.ltag, H.nodup, H.nprox, H.nolax, H.bell,
          fun hk => hold _ _ (H.plain0 hk), H.kin, H.pos, H.aux2, fun hk r hr => by
            show HoonMap.get (bornS s1 B c region).g.cond r = none
            rw [bornS_cond]; exact H.pronp hk r hr, fun hk => by
            obtain ⟨b, g, f⟩ := H.plain2 hk
            exact ⟨b, hold _ b g, f⟩, fun hk => told _ (h.plain_lt hc') (H.ptag hk), fun b hb p hp => by
            have hk := h.key_lt hc'
            rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hb
            exact H.bpure b hb p hp, fun hk => hold _ _ (H.plain1 hk),
            fun hk body ha => hold _ _ (H.plain2x hk body ha), hold _ _ H.lastE, H.nolax2,
            fun hk ep body ha => by
              obtain ⟨b, g, r⟩ := H.epi hk ep body ha
              exact ⟨b, hold _ b g, r⟩,
            fun hk ep body ha => told _ (h.soft.epi k c' hc' hk ep body ha) (H.etag hk ep body ha)⟩
  · rw [bornS_blocks] at hx
    rw [bornS_soft] at hc'
    by_cases h3 : x = s1.g.bo + 3
    · rw [ite_eq_left h3] at hx; cases hx
      simp [hopB, finTargets, jmp0] at ht
      subst ht
      rw [ite_eq_left rfl] at hc'; cases hc'
      refine ⟨h3.symm, ?_⟩
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hsN _ (by omega)
    · rw [ite_eq_right h3] at hx
      by_cases h2 : x = s1.g.bo + 2
      · rw [ite_eq_left h2] at hx; cases hx
        simp [hopB, finTargets, jmp0] at ht
        subst ht
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hsN _ (by omega)] at hc'; cases hc'
      · rw [ite_eq_right h2] at hx
        by_cases h1 : x = s1.g.bo + 1
        · rw [ite_eq_left h1] at hx; cases hx
          simp [hopB, finTargets, jmp0] at ht
          subst ht
          rw [ite_eq_right (by omega), ite_eq_left rfl] at hc'; cases hc'
        · rw [ite_eq_right h1] at hx
          by_cases h0 : x = s1.g.bo
          · rw [ite_eq_left h0] at hx; cases hx
            have := hb t ht
            rw [ite_eq_right (by omega), ite_eq_right (by omega), hnb t ht] at hc'; cases hc'
          · rw [ite_eq_right h0] at hx
            have hxl := h.lab x b hx
            have htl := hxl.2 t ht
            rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hc'
            obtain ⟨d1, d2⟩ := h.dom.pred x b hx t ht c' hc'
            refine ⟨d1, ?_⟩
            rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact d2
  · rw [bornS_soft] at hc'
    by_cases h2 : o = s1.g.bo + 2
    · rw [ite_eq_left h2] at hc'; cases hc'
      have hk' : c.kin ≠ 1 := hk
      have hm := hout hk'
      have := hb _ hm
      show HoonMap.get (bornS s1 B c region).soft c.out = none
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hnb _ hm
    · rw [ite_eq_right h2] at hc'
      by_cases h0 : o = s1.g.bo
      · rw [ite_eq_left h0] at hc'; cases hc'
      · rw [ite_eq_right h0] at hc'
        have := h.soft.out o c' hc' hk
        rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.dom.out o c' hc' hk
  · rw [bornS_sofp] at hl
    by_cases h4 : l = s1.g.bo + 4
    · rw [ite_eq_left h4] at hl; cases hl
      have hc2 : HoonMap.get (bornS s1 B c region).soft (s1.g.bo + 2) = some c' := hc'
      rw [bornS_soft, ite_eq_left rfl] at hc2; cases hc2
      refine ⟨by show s1.g.bo + 3 ≠ s1.g.bo + 2; omega, ?_⟩
      show HoonMap.get (bornS s1 B c region).soft (s1.g.bo + 3) = none
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hsN _ (by omega)
    · rw [ite_eq_right h4] at hl
      have hlt : sp.o < s1.g.bo := h.lab_lt hl
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)] at hc'
      obtain ⟨d1, d2⟩ := h.dom.lab l sp c' hl hc'
      have d3 := h.dom.hlt l sp c' hl hc'
      refine ⟨d1, ?_⟩
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact d2
  · rw [bornS_blocks] at hx
    rw [bornS_tags] at htg
    by_cases h2 : x = s1.g.bo + 2
    · rw [ite_eq_right (by omega), ite_eq_left h2] at hx; cases hx
      simp [hopB, finTargets, jmp0] at ht
      subst ht
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hsN _ (by omega)
    · rw [ite_eq_right h2] at htg
      by_cases hxl : x < s1.g.bo
      · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)] at hx
        have htl := (h.lab x b hx).2 t ht
        rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.dom.tag x b hx htg t ht
      · rw [tagN x (by omega)] at htg; cases htg
  · rw [bornS_sofp] at hl
    rw [bornS_bo]
    by_cases h4 : l = s1.g.bo + 4
    · rw [ite_eq_left h4] at hl; cases hl
      have hc2 : HoonMap.get (bornS s1 B c region).soft (s1.g.bo + 2) = some c' := hc'
      rw [bornS_soft, ite_eq_left rfl] at hc2; cases hc2
      show s1.g.bo + 3 < s1.g.bo + 5; omega
    · rw [ite_eq_right h4] at hl
      have hlt : sp.o < s1.g.bo := h.lab_lt hl
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)] at hc'
      have := h.dom.hlt l sp c' hl hc'; omega
  · -- (NODES): the main label is the one label of the new call
    intro l1 l2 p1 p2 h1 h2 hne ho
    rw [bornS_sofp] at h1 h2
    by_cases e1 : l1 = s1.g.bo + 4
    · rw [ite_eq_left e1] at h1; cases h1
      by_cases e2 : l2 = s1.g.bo + 4
      · exact absurd (e1.trans e2.symm) hne
      · rw [ite_eq_right e2] at h2
        have := h.lab_lt h2
        have ho' : s1.g.bo + 2 = p2.o := ho
        omega
    · rw [ite_eq_right e1] at h1
      by_cases e2 : l2 = s1.g.bo + 4
      · rw [ite_eq_left e2] at h2; cases h2
        have := h.lab_lt h1
        have ho' : p1.o = s1.g.bo + 2 := ho
        omega
      · rw [ite_eq_right e2] at h2
        exact h.dom.nodes l1 l2 p1 p2 h1 h2 hne ho

/-- (DEFS) of the born state: the hop blocks write nothing; the block of the call and the soft call write
what `B` and `c` do. -/
theorem NoDef.born {s1 : GenSf TM} {x : Nat} (h : NoDef s1 x) (B : Blob) (c : SoftCall) (region : List Nat)
    (hB : ∀ d ∈ B.par ++ Opt.blockDefs B, unproxy s1.g.cond d ≠ x) (hp : c.kin = 0 → x ∉ c.pros)
    (hq : c.req = []) : NoDef (bornS s1 B c region) x := by
  refine ⟨fun o b hb => ?_, fun o c' hc' hk => ?_, fun o c' hc' q hq' => ?_⟩
  · rw [bornS_unpM] at hb
    split at hb
    · cases hb; simp [hopB, Opt.blockDefs]
    split at hb
    · cases hb; simp [hopB, Opt.blockDefs]
    split at hb
    · cases hb; simp [hopB, Opt.blockDefs]
    split at hb
    · cases hb
      rw [defs_renBlob]
      intro hm
      obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
      exact hB d hd e
    · exact h.blk o b hb
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      exact hp hk
    split at hc'
    · cases hc'
    · exact h.pro o c' hc' hk
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      have e : (bornRec c s1.g.bo).req = [] := hq
      rw [e] at hq'
      cases hq'
    split at hc'
    · cases hc'
    · exact h.req o c' hc' q hq'

/-- **(BOND-POS) across the birth of a call** (`bornS` of `RunBorn.lean`): the block of the new bond is a hop
with no op, and the blocks of the bonds of the calls that were open, their records and their labels are the
same (the new label names the new call). -/
theorem bornS_bondPos {s1 : GenSf TM} (B : Blob) (c : SoftCall) (region : List Nat) (hok : StOK s1)
    (hB : BondPos s1) : BondPos (bornS s1 B c region) := by
  intro o c' hc' b' hb' op hop y hy
  rw [bornS_soft] at hc'
  by_cases h2 : o = s1.g.bo + 2
  · rw [bornS_unpM, ite_eq_right (by omega), ite_eq_left h2] at hb'
    cases hb'
    cases hop
  · rw [ite_eq_right h2] at hc'
    by_cases h0 : o = s1.g.bo
    · rw [ite_eq_left h0] at hc'; cases hc'
    · rw [ite_eq_right h0] at hc'
      have hlt : o < s1.g.bo := by
        have hk := hok.soft.key o c' hc'
        cases hb0 : HoonMap.get s1.g.blocks o with
        | none => rw [hb0] at hk; cases hk
        | some b0 => exact (hok.lab o b0 hb0).1
      rw [bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hb'
      obtain ⟨hr, hl⟩ := hB o c' hc' b' hb' op hop y hy
      refine ⟨hr, fun l p hp hpo => ?_⟩
      rw [bornS_sofp] at hp
      by_cases h4 : l = s1.g.bo + 4
      · rw [ite_eq_left h4] at hp; cases hp
        have : s1.g.bo + 2 = o := hpo
        omega
      · rw [ite_eq_right h4] at hp; exact hl l p hp hpo

/-- **(REC-W) across the birth of a call** (`RunRecW.lean`): the new call has no record, and the calls that were open
keep their records and the open code of the blocks of their bonds. -/
theorem bornS_recW {s1 : GenSf TM} (B : Blob) (c : SoftCall) (region : List Nat) (hok : StOK s1)
    (hq : c.req = []) (h : RecW s1) : RecW (bornS s1 B c region) := by
  intro o c' hc'
  rw [bornS_soft] at hc'
  by_cases h2 : o = s1.g.bo + 2
  · rw [ite_eq_left h2] at hc'
    cases hc'
    have e : recRegs (bornRec c s1.g.bo) = [] := by
      unfold recRegs
      show (c.req.reverse.flatMap fun q => flattenNeed q.2.1) = []
      rw [hq]; rfl
    rw [e]
    exact ⟨List.nodup_nil, fun _ _ r hr => by cases hr⟩
  · rw [ite_eq_right h2] at hc'
    by_cases h0 : o = s1.g.bo
    · rw [ite_eq_left h0] at hc'; cases hc'
    · rw [ite_eq_right h0] at hc'
      have hlt : o < s1.g.bo := by
        have hk := hok.soft.key o c' hc'
        cases hb0 : HoonMap.get s1.g.blocks o with
        | none => rw [hb0] at hk; cases hk
        | some b0 => exact (hok.lab o b0 hb0).1
      obtain ⟨h1, hd⟩ := h o c' hc'
      refine ⟨h1, fun b hb => ?_⟩
      rw [bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hb
      exact hd b hb

/-- **The frame of (OWN) across the birth of a call**: the new call has its `plain` block at `bo-gen` of the
state before and its `last` block right after, both new; the calls that were open keep theirs. -/
theorem owns_bornS {s1 : GenSf TM} (B : Blob) (c : SoftCall) (region : List Nat) (hpl : c.plain = s1.g.bo)
    (hq : c.req = []) (hok : StOK s1) :
    OwnsX (fun o => c.kin = 2 ∧ ∃ body, c.epil = some (o, body)) s1 (bornS s1 B c region) := by
  refine ⟨fun o ho hex h x c' hc' => ?_, ⟨fun hR x c' hc' q hq' => ?_, fun hR x c' hc' q hq' => ?_⟩, fun hR => ⟨fun x c' hc' => ?_,
    fun l p hl c' hc' x hx => ?_⟩, BK.mk (fun _ _ hB => bornS_bondPos B c region hok hB) (bornS_recW B c region hok hq)⟩
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      exact ⟨(by show o ≠ s1.g.bo + 1; omega), (by show o ≠ c.plain; omega),
        fun ep body hk ha e => hex ⟨hk, body, by rw [e]; exact ha⟩⟩
    · split at hc'
      · cases hc'
      · exact h x c' hc'
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      have hq'' : q ∈ c.req := hq'
      rw [hq] at hq''; cases hq''
    · split at hc'
      · cases hc'
      · exact hR x c' hc' q hq'
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      have hq'' : q ∈ c.req := hq'
      rw [hq] at hq''; cases hq''
    · split at hc'
      · cases hc'
      · exact hR x c' hc' q hq'
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      show (c.req).Pairwise _
      rw [hq]; exact List.Pairwise.nil
    · split at hc'
      · cases hc'
      · exact hR.1 x c' hc'
  · rw [bornS_soft] at hc'
    split at hc'
    · cases hc'
      have hx' : x ∈ c.req := hx
      rw [hq] at hx'; cases hx'
    · split at hc'
      · cases hc'
      · rw [bornS_sofp] at hl
        split at hl
        · rename_i hne _ _
          cases hl
          exact absurd rfl hne
        · exact hR.2 l p hl c' hc' x hx

/-- A block at or after the block of the bond of a call just born belongs to no call. -/
theorem own_bornS {s1 : GenSf TM} (hok : StOK s1) (B : Blob) (c : SoftCall) (region : List Nat)
    (hpl : c.plain = s1.g.bo) (hep : c.kin = 2 → ∀ ep body, c.epil = some (ep, body) → ep < s1.g.bo)
    {o : Nat} (ho : s1.g.bo + 2 ≤ o) : Own (bornS s1 B c region) o := by
  intro x c' hc'
  rw [bornS_soft] at hc'
  split at hc'
  · cases hc'
    exact ⟨(by show o ≠ s1.g.bo + 1; omega), (by show o ≠ c.plain; omega),
      fun ep body hk ha => by have := hep hk ep body ha; omega⟩
  · split at hc'
    · cases hc'
    · exact Own.of_ge hok (by omega) x c' hc'

/-- The op of the block of a soft call of kind 0 is no `%hed` / `%tal` and defines its product register (for the
field `cel` of `BlkShape`). -/
theorem softCallP_cel (c : SoftCall) (v : List Nat) (d : Nat) :
    splitOf (softCallP c v d) = none ∧ opDsts [softCallP c v d] = [d] := by
  unfold softCallP
  cases c.key with
  | some k => exact ⟨rfl, rfl⟩
  | none =>
    cases c.rin with
    | none => exact ⟨rfl, rfl⟩
    | some u => exact ⟨rfl, rfl⟩

/-- `softCallP_cel` for all the ops of the block of a soft call of kind 0. -/
theorem softCallOps_cel (c : SoftCall) (v : List Nat) (h : c.pros ≠ []) :
    (∀ p ∈ softCallOps c v, splitOf p = none) ∧ opDsts (softCallOps c v) = c.pros := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact (softCallP_cel _ _ _).1
    · obtain ⟨j, r, _, rfl⟩ := mem_rtlsFrom _ 1 hp
      rfl
  · have e : [softCallP c v (c.pros.headD 0)].filterMap Opt.aliasDst = [c.pros.headD 0] := (softCallP_cel _ _ _).2
    show ([softCallP c v (c.pros.headD 0)] ++ rtls c.pros.tail).filterMap Opt.aliasDst = c.pros
    rw [List.filterMap_append, e, show (rtls c.pros.tail).filterMap Opt.aliasDst = c.pros.tail from rtlsFrom_dsts _ 1]
    cases hp : c.pros with
    | nil => exact absurd hp h
    | cons a l => rfl

/-- **(BLK-SHAPE) at the born state of a soft call** (`bornS`): the block of the call `B` under the fresh label
and three hops above it.  Owed by the caller: `B` has no parameter (a hop without arguments enters it), jumps
below `bo-gen`, and is right in the old state. -/
theorem bornS_shape {s1 : GenSf TM} (h : BlkShape s1) (hok : Lab s1) (B : Blob) (c : SoftCall)
    (region : List Nat) (hBp : B.par = []) (hbt : ∀ t ∈ finTargets B.fin, t < s1.g.bo) (hB : NewOK s1 B)
    (hBc : BodyCel s1 B.body) (hBx : NoPx s1.g.cond (Opt.blockDefs B))
    (hBo : BlkOnceB B) (hBf : DefFresh s1 (Opt.blockDefs B)) :
    BlkShape (bornS s1 B c region) := by
  have hO : RawOnceB (bornS s1 B c region) := by
    have key : ∀ k b, HoonMap.get (bornS s1 B c region).g.blocks k = some b →
        HoonMap.get s1.g.blocks k ≠ some b → ∀ r ∈ Opt.blockDefs b, k = s1.g.bo := by
      intro k b hg hn r hr
      rw [bornS_blocks] at hg
      split at hg
      · cases hg; simp [hopB, Opt.blockDefs] at hr
      · split at hg
        · cases hg; simp [hopB, Opt.blockDefs] at hr
        · split at hg
          · cases hg; simp [hopB, Opt.blockDefs] at hr
          · split at hg
            · assumption
            · exact absurd hg hn
    refine h.once.fresh (fun k b hg => ?_) (fun k k' b b' hg hg' hn hn' r hr hr' => ?_)
    · rw [bornS_blocks] at hg
      split at hg
      · cases hg; exact Or.inr ⟨blkOnceB_nil _ _, defFresh_nil _⟩
      · split at hg
        · cases hg; exact Or.inr ⟨blkOnceB_nil _ _, defFresh_nil _⟩
        · split at hg
          · cases hg; exact Or.inr ⟨blkOnceB_nil _ _, defFresh_nil _⟩
          · split at hg
            · cases hg; exact Or.inr ⟨hBo, hBf⟩
            · exact Or.inl hg
    · rw [key k b hg hn r hr, key k' b' hg' hn' r hr']
  have gold : ∀ k, k < s1.g.bo →
      HoonMap.get (bornS s1 B c region).g.blocks k = HoonMap.get s1.g.blocks k := by
    intro k hk
    rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hop3 : ∀ t b2, HoonMap.get (bornS s1 B c region).g.blocks t = some b2 → b2.par = [] →
      NewOK (bornS s1 B c region) (hopB t) := fun t b2 h2 hp =>
    newOK_hop (t := jmp0 t) (by simp [hopB]) rfl (by simp [jmp0])
      (jmpOK_nil rfl fun b2' h2' => by
        have h2'' : HoonMap.get (bornS s1 B c region).g.blocks t = some b2' := h2'
        rw [h2] at h2''
        cases h2''
        exact hp)
  have hC : BlkCel (bornS s1 B c region) := h.cel.fresh rfl
    (fun k b0 hk0 => by rw [gold k (hok k b0 hk0).1]; exact hk0)
    (fun k b hg => by
      rw [bornS_blocks] at hg
      split at hg
      · cases hg; exact Or.inr ⟨noPx_nil _, BodyCel.nil _⟩
      · split at hg
        · cases hg; exact Or.inr ⟨noPx_nil _, BodyCel.nil _⟩
        · split at hg
          · cases hg; exact Or.inr ⟨noPx_nil _, BodyCel.nil _⟩
          · split at hg
            · cases hg; exact Or.inr ⟨hBx, hBc⟩
            · exact Or.inl hg)
  refine h.fresh hok ?_ ?_ hC
    (fun hs => absurd (hs (s1.g.bo + 2)) (by rw [bornS_soft, ite_eq_left rfl]; simp)) hO
  · intro k hk
    cases hk0 : HoonMap.get s1.g.blocks k with
    | none => rw [hk0] at hk; cases hk
    | some b0 => rw [gold k (hok k b0 hk0).1, hk0]; rfl
  · intro k b hg
    have hg0 := hg
    rw [bornS_blocks] at hg
    split at hg
    · rename_i e
      cases hg
      exact Or.inr ⟨by omega, hop3 _ (hopB (s1.g.bo + 1))
        (by rw [bornS_blocks, ite_eq_right (by omega), ite_eq_left rfl]) rfl⟩
    · split at hg
      · rename_i e
        cases hg
        exact Or.inr ⟨by omega, hop3 _ (hopB s1.g.bo)
          (by rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]) rfl⟩
      · split at hg
        · rename_i e
          cases hg
          exact Or.inr ⟨by omega, hop3 _ B
            (by rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]) hBp⟩
        · split at hg
          · rename_i e
            cases hg
            refine Or.inr ⟨by omega, hB.1, hB.2.1, hB.2.2.1, fun j hj => ?_⟩
            have hjt := hbt _ (getJmps_tgt hj)
            have := hB.2.2.2 j hj
            exact ⟨fun b2 h2 => this.1 b2 (by rw [← gold _ hjt]; exact h2),
              fun h2 => this.2 (by rw [← gold _ hjt]; exact h2)⟩
          · exact Or.inl hg

/-- **Nothing old is changed** by the block of the call, `+soft-new` and `+soft-bond`, but for the label of the
epilogue of a deferred `%mean` in the frame of (OWN). -/
theorem born_extX {s1 : GenSf TM} (h : StOK s1) (B : Blob) (hb : ∀ t ∈ finTargets B.fin, t < s1.g.bo)
    (hd : ∀ x ∈ B.par ++ Opt.blockDefs B, x < s1.g.re)
    (hu : ∀ x ∈ B.body.flatMap Opt.poleRegs ++ Opt.finRegs B.fin, x < s1.g.re)
    (c : SoftCall) (hout : c.kin ≠ 1 → c.out ∈ finTargets B.fin)
    (hr : ∀ r ∈ flattenNeed c.ned, r < s1.g.re) (hpro : c.kin = 0 → ∀ r ∈ c.pros, r < s1.g.re)
    (hps : c.kin = 0 → (∀ r ∈ c.pros, r < s1.g.re) ∧ c.pros.length = c.ret.size) (hq : c.req = [])
    (region : List Nat) (hnb : ∀ t ∈ finTargets B.fin, HoonMap.get s1.soft t = none)
    (hpl : c.plain = s1.g.bo) (hnd : (flattenNeed c.ned).Nodup)
    (hnp : ∀ r ∈ flattenNeed c.ned, HoonMap.get s1.g.cond r = none)
    (hsl : sureNoLax c.sur = true) (hbv : c.b.less ≠ Sock.void)
    (hB0 : c.kin = 0 → B = ⟨[], softCallOps c (flattenNeed c.ned), Termin.hop (jmp0 c.out)⟩)
    (hep : c.kin = 2 → ∀ ep body, c.epil = some (ep, body) → ep < s1.g.bo)
    (hkin : c.kin ≤ 2) (hax : c.kin = 2 → ∃ body, c.aux = some body)
    (hpn : c.kin = 0 → ∀ r ∈ c.pros, HoonMap.get s1.g.cond r = none)
    (hepO : c.kin = 2 → ∀ ep body, c.epil = some (ep, body) → ∀ o' c', HoonMap.get s1.soft o' = some c' →
      ¬ OwnLab o' c' ep)
    (hB2 : c.kin = 2 → B.fin = Termin.hop (jmp0 c.out))
    (hB1 : c.kin = 1 → B = ⟨[], [], jumpOpR c.b c.rin Option.none (flattenNeed c.ned)⟩)
    (hB2x : c.kin = 2 → ∀ body, c.aux = some body →
      B = ⟨[], [Pole.hmp c.b (flattenNeed c.ned) body], Termin.hop (jmp0 c.out)⟩)
    (hNo : c.kin ≠ 1 → NoPar s1 c.out) (hnl2 : c.kin = 2 → noLax c.ned = true)
    (hepS : c.kin = 2 → ∀ ep body, c.epil = some (ep, body) →
      (∃ b : Blob, HoonMap.get s1.g.blocks ep = some b ∧ b.par = [] ∧ hopJmp b.fin ≠ Option.none ∧
        b.body.getLast?.map Pole.isHme = some true) ∧ HoonMap.get s1.g.tags ep = none)
    (hpF : c.kin = 0 → c.pros ≠ [] ∧ c.pros.Nodup ∧ DefFresh s1 c.pros) :
    CallExtX (fun o => c.kin = 2 ∧ ∃ body, c.epil = some (o, body)) s1 (bornS s1 B c region) region where
  ok := StOK_bornS h B hb hd hu c hout hr hpro hps hq region hnb hpl hnd hnp hsl hbv hB0 hep hkin hax hpn hepO hB2 hB1
    hB2x hnl2 hepS
  shape := fun hS => by
    have hBc : B.par = [] ∧ NewOK s1 B ∧ BodyCel s1 B.body ∧ NoPx s1.g.cond (Opt.blockDefs B) := by
      have hk : c.kin = 0 ∨ c.kin = 1 ∨ c.kin = 2 := by omega
      rcases hk with hk | hk | hk
      · rw [hB0 hk]
        exact ⟨rfl, newOK_hop (t := jmp0 c.out) List.nodup_nil rfl (by simp [jmp0])
          (jmpOK_nil rfl (hNo (by omega))),
          BodyCel.ofOps _ (OpsCel.of_noSplit (softCallOps_cel _ _ (hpF hk).1).1),
          fun d hd => by
            have hd' : d ∈ opDsts (softCallOps c (flattenNeed c.ned)) := by simpa [Opt.blockDefs] using hd
            rw [(softCallOps_cel _ _ (hpF hk).1).2] at hd'
            exact hpn hk d hd'⟩
      · rw [hB1 hk]
        refine ⟨rfl, newOK_nojmp List.nodup_nil ?_, BodyCel.nil _, noPx_nil _⟩
        show Opt.getJmps (jumpOpR c.b c.rin Option.none (flattenNeed c.ned)) = []
        cases hrin : c.rin <;> rfl
      · obtain ⟨body, ha⟩ := hax hk
        rw [hB2x hk body ha]
        exact ⟨rfl, newOK_hop (t := jmp0 c.out) List.nodup_nil rfl (by simp [jmp0])
          (jmpOK_nil rfl (hNo (by omega))),
          BodyCel.ofOps _ (OpsCel.of_noSplit (by simp [splitOf])),
          fun d hd => by simp [Opt.blockDefs, Opt.aliasDst] at hd⟩
    have hBd : BlkOnceB B ∧ DefFresh s1 (Opt.blockDefs B) := by
      have hk : c.kin = 0 ∨ c.kin = 1 ∨ c.kin = 2 := by omega
      rcases hk with hk | hk | hk
      · rw [hB0 hk]
        refine ⟨blkOnceB_ops _ ?_, (hpF hk).2.2.sub (fun d hd => ?_)⟩
        · show (opDsts (softCallOps c (flattenNeed c.ned))).Nodup
          rw [(softCallOps_cel _ _ (hpF hk).1).2]; exact (hpF hk).2.1
        · have hd' : d ∈ opDsts (softCallOps c (flattenNeed c.ned)) := by simpa [Opt.blockDefs] using hd
          rw [(softCallOps_cel _ _ (hpF hk).1).2] at hd'
          exact hd'
      · rw [hB1 hk]
        exact ⟨blkOnceB_nil _ _, defFresh_nil _⟩
      · obtain ⟨body, ha⟩ := hax hk
        rw [hB2x hk body ha]
        exact ⟨blkOnceB_ops _ (by first | exact List.nodup_nil | simp [List.filterMap, Opt.aliasDst]),
          fun d hd => by simp [Opt.blockDefs, Opt.aliasDst] at hd⟩
    exact bornS_shape hS h.toLab B c region hBc.1 hb hBc.2.1 hBc.2.2.1 hBc.2.2.2 hBd.1 hBd.2
  celKeep := fun o ho hc b hb => hc b (by
    rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hb
    exact hb)
  parKeep := fun o ho hc b hb => hc b (by
    rw [bornS_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hb
    exact hb)
  bo_le := by rw [bornS_bo]; omega
  re_le := Nat.le_refl _
  frame := fun o ho => by
    rw [bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  soft_old := fun o ho => by rw [bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]
  sofp_old := fun l hl => by rw [bornS_sofp, ite_eq_right (by omega)]
  cond_old := fun k _ => by rw [bornS_cond]
  cond := fun k e he => Or.inl (by rw [bornS_cond] at he; exact he)
  tags := fun o ho => by rw [bornS_tags, ite_eq_right (by omega)]
  owns := owns_bornS B c region hpl hq h

/-- **Nothing old is changed** by the block of the call, `+soft-new` and `+soft-bond`: a call that is no
deferred `%mean`. -/
theorem born_ext {s1 : GenSf TM} (h : StOK s1) (B : Blob) (hb : ∀ t ∈ finTargets B.fin, t < s1.g.bo)
    (hd : ∀ x ∈ B.par ++ Opt.blockDefs B, x < s1.g.re)
    (hu : ∀ x ∈ B.body.flatMap Opt.poleRegs ++ Opt.finRegs B.fin, x < s1.g.re)
    (c : SoftCall) (hout : c.kin ≠ 1 → c.out ∈ finTargets B.fin)
    (hr : ∀ r ∈ flattenNeed c.ned, r < s1.g.re) (hpro : c.kin = 0 → ∀ r ∈ c.pros, r < s1.g.re)
    (hps : c.kin = 0 → (∀ r ∈ c.pros, r < s1.g.re) ∧ c.pros.length = c.ret.size) (hq : c.req = [])
    (region : List Nat) (hnb : ∀ t ∈ finTargets B.fin, HoonMap.get s1.soft t = none)
    (hpl : c.plain = s1.g.bo) (hnd : (flattenNeed c.ned).Nodup)
    (hnp : ∀ r ∈ flattenNeed c.ned, HoonMap.get s1.g.cond r = none)
    (hsl : sureNoLax c.sur = true) (hbv : c.b.less ≠ Sock.void)
    (hB0 : c.kin = 0 → B = ⟨[], softCallOps c (flattenNeed c.ned), Termin.hop (jmp0 c.out)⟩)
    (hk2 : c.kin ≠ 2) (hkin : c.kin ≤ 2) (hpn : c.kin = 0 → ∀ r ∈ c.pros, HoonMap.get s1.g.cond r = none)
    (hB1 : c.kin = 1 → B = ⟨[], [], jumpOpR c.b c.rin Option.none (flattenNeed c.ned)⟩)
    (hNo : c.kin ≠ 1 → NoPar s1 c.out) (hpF : c.kin = 0 → c.pros ≠ [] ∧ c.pros.Nodup ∧ DefFresh s1 c.pros) :
    CallExt s1 (bornS s1 B c region) region :=
  (born_extX h B hb hd hu c hout hr hpro hps hq region hnb hpl hnd hnp hsl hbv hB0
    (fun hk => absurd hk hk2) hkin (fun hk => absurd hk hk2) hpn (fun hk => absurd hk hk2)
    (fun hk => absurd hk hk2) hB1 (fun hk => absurd hk hk2) hNo (fun hk => absurd hk hk2)
    (fun hk => absurd hk hk2) hpF).ext
    (fun _ _ hex => hk2 hex.1)

/-! ## 2. The run of the head, the block of the bond and the block of the call -/

/-- **The need that `+soft-bond` hands back**: no sure part, one entry at the label `l` with the need of the
callee. -/
def softLaz (l : Nat) (subNed : Need) : Lazy LS := ⟨Sure.bunt, [⟨l, [], ⟨subNed, HoonSet.empty⟩⟩]⟩

/-- A block `[~ ~ %hop j]` with its hooks: the requests at it, the hook on entry, the hook after the empty body,
the hop. -/
theorem runSoft_hookHop {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} (o : Nat)
    (j : Jmp) (ho : HoonMap.get bl o = some ⟨[], [], Termin.hop j⟩) (st : σ) (m : Regs) (tr : Trace) :
    runSoft O bl X rq scry st m tr ⟨[], o⟩ =
      match fills m (rq.filter (·.o == o)) with
      | none => some (Tone.two tr, st)
      | some m0 => (X.fill o m0).bind fun en => match en with
        | none => some (Tone.two tr, st)
        | some m1 => (X.jump o st m1 tr).bind fun y => match y with
          | some (Sum.inl r) => some r
          | some (Sum.inr (st', m', tr', j')) => runSoft O bl X rq scry st' m' tr' j'
          | none => runSoft O bl X rq scry st m1 tr j := by
  rw [runSoft_eq]
  show (HoonMap.get bl o).bind _ = _
  rw [ho]
  simp only [Option.bind_some]
  have e0 : evalPass [] [] m = some m := by simp [evalPass, evalPassLoop]
  unfold stepX restX fills
  simp only [e0, Option.bind_some]
  cases List.foldlM fillReq m (rq.filter (·.o == o)) with
  | none => rfl
  | some m0 =>
    simp only [Option.bind_some]
    cases X.fill o m0 with
    | none => rfl
    | some en =>
      cases en with
      | none => rfl
      | some m1 =>
        simp only [Option.bind_some, runOps]
        cases X.jump o st m1 tr with
        | none => rfl
        | some y =>
          cases y with
          | none => rfl
          | some z => cases z <;> rfl

section bornRun
variable {s1 : GenSf TM} (B : Blob) (c : SoftCall) (region : List Nat)

/-- Away from the main label, the born state has the soft labels of `s1`. -/
theorem bornS_sofp_ne {k : Nat} (hk : k ≠ s1.g.bo + 4) :
    HoonMap.get (bornS s1 B c region).sofp k = HoonMap.get s1.sofp k := by
  rw [bornS_sofp, ite_eq_right hk]

/-- A request away from the main label is at no label of the call at the block of the bond. -/
theorem atBond_born_ne (hok : StOK s1) (q : Req) (hq : q.o ≠ s1.g.bo + 4) :
    atBond (bornS s1 B c region) (s1.g.bo + 2) q = false := by
  unfold atBond
  rw [bornS_sofp_ne B c region hq]
  cases hp : HoonMap.get s1.sofp q.o with
  | none => rfl
  | some p =>
    have := hok.lab_lt hp
    simp only [beq_eq_false_iff_ne]
    omega

/-- **The bond reads the request at the main label**, and nothing else, when no other request is at the main
label. -/
theorem pend_born (hok : StOK s1) (P L : List Req) (q : Req) (hq : q.o = s1.g.bo + 4)
    (hP : ∀ q' ∈ P, q'.o ≠ s1.g.bo + 4) (hL : ∀ q' ∈ L, q'.o ≠ s1.g.bo + 4) (hnl : noLax q.sur.ned = true) :
    pend (bornS s1 B c region) (P ++ q :: L) (s1.g.bo + 2) =
      some [⟨q.v, q.sur.ned, HoonSet.toList q.sur.lok, 1, 1⟩] := by
  unfold pend
  have h1 : atBond (bornS s1 B c region) (s1.g.bo + 2) q = true := by
    unfold atBond; rw [hq, bornS_sofp, ite_eq_left rfl]; simp
  have h2 : L.filter (atBond (bornS s1 B c region) (s1.g.bo + 2)) = [] :=
    List.filter_eq_nil_iff.2 (fun q' hq' => by rw [atBond_born_ne B c region hok q' (hL q' hq')]; simp)
  have h0 : P.filter (atBond (bornS s1 B c region) (s1.g.bo + 2)) = [] :=
    List.filter_eq_nil_iff.2 (fun q' hq' => by rw [atBond_born_ne B c region hok q' (hP q' hq')]; simp)
  rw [List.filter_append, h0, List.nil_append, List.filter_cons, ite_eq_left h1, h2]
  show (takePend (bornS s1 B c region) q).bind (fun a => some [a]) = _
  unfold takePend
  rw [hq, bornS_sofp, ite_eq_left rfl]
  simp [hnl]

/-- Away from the block of the bond, the born state's bonds read the requests as those of `s1`. -/
theorem pend_born_ne (hok : StOK s1) (L : List Req) {o : Nat} (ho : o ≠ s1.g.bo + 2) :
    pend (bornS s1 B c region) L o = pend s1 L o := by
  unfold pend
  have hA : ∀ q, atBond (bornS s1 B c region) o q = atBond s1 o q := by
    intro q
    by_cases hq : q.o = s1.g.bo + 4
    · unfold atBond
      rw [hq, bornS_sofp, ite_eq_left rfl, hok.sofp_none (by omega)]
      simp only [beq_eq_false_iff_ne]
      omega
    · unfold atBond; rw [bornS_sofp_ne B c region hq]
  have hF : L.filter (atBond (bornS s1 B c region) o) = L.filter (atBond s1 o) :=
    List.filter_congr (fun q _ => hA q)
  rw [hF]
  refine mapM_congr_mem (fun q hq => ?_)
  have hb := (List.mem_filter.1 hq).2
  have hq4 : q.o ≠ s1.g.bo + 4 := fun e => by
    unfold atBond at hb; rw [e, hok.sofp_none (by omega)] at hb; cases hb
  unfold takePend
  rw [bornS_sofp_ne B c region hq4]

end bornRun

section bornRunEq
variable {s1 : GenSf TM}

set_option maxHeartbeats 1600000 in
/-- **The run from the head of a born call, through the block of the bond, to the block of the call**: the
requests at the head (the sure parts of the riders), then the cut of the noun of the entry at the main label.
A rider that lacks a part, or a cut that fetches a missing cell, is a crash with the trace of the entry.  With no
try the run goes on at the block of the call with the store that the cut gives; with tries the callee is called
in its subject version on `subjectOf`, the parts of its product put in `pros`, and the run goes on from `out`. -/
theorem born_run_eq (hok : StOK s1) (K : List Pole) (out : Nat) (pros : List Nat) (ret : Rets) (bl : Bell) (rin : Option Ring) (subNed : Need)
    (sur : NeedOrd) (aux : Option Noun) (key : Option Noun) (region : List Nat)
    (hnl : noLax subNed = true) (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo) (hF : ∀ q ∈ w.frames, q.o < s1.g.bo)
    {s3 : GenSf TM} (hs3 : s3 = bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩
      (callRec s1.g.bo 0 bl rin subNed sur pros ret out aux key) region)
    {LL : List Req} (hLL : LL = riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames) :
    RunS (gul := gul) w s3 (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs)) =
      match fills w.store (ridersS (s1.g.bo + 3) rs) with
      | none => some (Tone.two w.trace)
      | some m1 => match softCut sur bl.less subNed x 1 1 with
        | none => some (Tone.two w.trace)
        | some ct =>
          if ct.tries = [] then
            (runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul w.st
              (fillTries ct.tries (fillOwn ct.own m1)) w.trace ⟨[], s1.g.bo⟩).map (·.1)
          else
            (((subjectOf (ct.tries.map fun t => (t.1, t.2.1))
                (fillTries ct.tries (fillOwn ct.own m1)) subNed 1 bl.less).bind fun S =>
              (w.O.call w.st bl true [S] w.trace gul).bind fun r =>
                match r.1 with
                | Tone.zero v => match ret.parts v with
                  | some vs => runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul r.2
                      (storeParts pros vs (fillTries ct.tries (fillOwn ct.own m1))) w.trace (jmp0 out)
                  | Option.none => some (Tone.two w.trace, r.2)
                | t => some (t, r.2)).map (·.1)) := by
  -- the blocks and the hooks of the born state
  have hb3 : HoonMap.get (unpM s3.g) (s1.g.bo + 3) = some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 2))⟩ := by
    rw [hs3, bornS_unpM, ite_eq_left rfl]; rfl
  have hb2 : HoonMap.get (unpM s3.g) (s1.g.bo + 2) = some ⟨[], [], Termin.hop (jmp0 (s1.g.bo + 1))⟩ := by
    rw [hs3, bornS_unpM, ite_eq_right (by omega), ite_eq_left rfl]; rfl
  have hb1 : HoonMap.get (unpM s3.g) (s1.g.bo + 1) = some ⟨[], [], Termin.hop (jmp0 s1.g.bo)⟩ := by
    rw [hs3, bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; rfl
  have hso3 : HoonMap.get s3.soft (s1.g.bo + 3) = none := by
    rw [hs3, bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hok.soft_none (by omega)
  have hso1 : HoonMap.get s3.soft (s1.g.bo + 1) = none := by
    rw [hs3, bornS_soft, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hok.soft_none (by omega)
  have hso2 : HoonMap.get s3.soft (s1.g.bo + 2) =
      some (bornRec (callRec s1.g.bo 0 bl rin subNed sur pros ret out aux key) s1.g.bo) := by
    rw [hs3, bornS_soft, ite_eq_left rfl]
  -- where the requests are
  have hR : ∀ q ∈ riders (s1.g.bo + 3) rs, q.o = s1.g.bo + 3 ∨ q.o < s1.g.bo := fun q hq => by
    rcases mem_riders hq with h | h
    · exact Or.inl h
    · exact Or.inr (hE q h)
  have hLL' : LL = (⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ : Req) :: (⟨s1.g.bo + 4, ⟨subNed, HoonSet.empty⟩, x, fP⟩ : Req) ::
      (riders (s1.g.bo + 3) rs ++ w.frames) := by
    rw [hLL, riders_cons]; rfl
  have hrest : ∀ q ∈ riders (s1.g.bo + 3) rs ++ w.frames, q.o = s1.g.bo + 3 ∨ q.o < s1.g.bo := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact hR q hq
    · exact Or.inr (hF q hq)
  have f3 : LL.filter (·.o == s1.g.bo + 3) = ⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ :: ridersS (s1.g.bo + 3) rs := by
    rw [hLL', List.filter_cons, List.filter_cons, List.filter_append, riders_at_self _ rs
      (fun q hq => by have := hE q hq; omega), filter_o_nil (fun q hq => by have := hF q hq; omega)]
    simp
  have fN : ∀ k, k ≠ s1.g.bo + 3 → k ≠ s1.g.bo + 4 → s1.g.bo ≤ k → LL.filter (·.o == k) = [] := by
    intro k h3 h4 hk
    rw [hLL', List.filter_cons, List.filter_cons, filter_o_nil (fun q hq => by
      rcases hrest q hq with h | h <;> omega)]
    simp only [beq_iff_eq]
    rw [ite_eq_right (by intro e; exact h3 e.symm), ite_eq_right (by intro e; exact h4 e.symm)]
  have fill_bunt : ∀ m, fillReq m (⟨s1.g.bo + 3, Sure.bunt, x, fP⟩ : Req) = some m := fun m => by
    show fillReq m ⟨s1.g.bo + 3, ⟨Need.none, HoonSet.empty⟩, x, fP⟩ = some m
    rw [fillReq_nolook]; rfl
  -- the head
  rw [RunS_eq, ← hLL]
  show (runSoft w.O (unpM s3.g) (softX w.O gul s3 LL) LL gul w.st w.store w.trace ⟨[], s1.g.bo + 3⟩).map _ = _
  rw [runSoft_hookHop (s1.g.bo + 3) _ hb3, f3, fills_cons, fill_bunt, Option.bind_some]
  cases hm1 : fills w.store (ridersS (s1.g.bo + 3) rs) with
  | none => rfl
  | some m1 =>
  simp only [(softX_inert hso3).1, (softX_inert hso3).2, Option.bind_some]
  -- the block of the bond
  rw [show jmp0 (s1.g.bo + 2) = ⟨[], s1.g.bo + 2⟩ from rfl]
  rw [runSoft_hookHop (s1.g.bo + 2) _ hb2, fN _ (by omega) (by omega) (by omega)]
  have hpend : pend s3 LL (s1.g.bo + 2) = some [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] := by
    rw [hLL', hs3]
    exact pend_born _ _ region hok [_] _ _ rfl (fun q hq => by rw [List.mem_singleton.1 hq]; simp)
      (fun q hq => by rcases hrest q hq with h | h <;> omega) hnl
  have htk : ∀ m, takenAt s3 LL (s1.g.bo + 2) (bornRec (callRec s1.g.bo 0 bl rin subNed sur pros ret out aux key) s1.g.bo) m =
      some [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] := fun m => by
    rw [takenAt_eq, hpend]; rfl
  have hcut : cutAll sur bl.less [⟨x, subNed, HoonSet.toList (HoonSet.empty : LS), 1, 1⟩] =
      (softCut sur bl.less subNed x 1 1).map fun c => ⟨c.own ++ [], c.tries ++ []⟩ := by
    rw [cutAll_one]
    unfold cutOne
    rw [ite_eq_left (by rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a))]
  have hfill : (softX w.O gul s3 LL).fill (s1.g.bo + 2) m1 =
      some ((softCut sur bl.less subNed x 1 1).map fun c =>
        fillTries (c.tries ++ []) (fillOwn (c.own ++ []) m1)) := by
    simp only [softX, hso2, softFill, htk, Option.map_some]
    show some ((cutAll sur bl.less _).map _) = _
    rw [hcut, Option.map_map]
    rfl
  rw [show fills m1 ([] : List Req) = some m1 from rfl]
  dsimp only
  rw [hfill, Option.bind_some]
  cases hct : softCut sur bl.less subNed x 1 1 with
  | none => rfl
  | some ct =>
  simp only [Option.map_some, List.append_nil]
  have hjump : ∀ st m tr, (softX w.O gul s3 LL).jump (s1.g.bo + 2) st m tr =
      softJump w.O gul s3 LL (s1.g.bo + 2)
        (bornRec (callRec s1.g.bo 0 bl rin subNed sur pros ret out aux key) s1.g.bo) st m tr := fun st m tr => by
    simp only [softX, hso2]
  rw [hjump]
  unfold softJump
  rw [htk, Option.bind_some]
  show ((Option.bind (cutAll sur bl.less _) _).bind _).map _ = _
  rw [hcut, hct, Option.map_some, Option.bind_some]
  simp only [List.append_nil, filter_tryFails hct]
  by_cases hnil : ct.tries = []
  · rw [ite_eq_left hnil]
    rw [ite_eq_left (by rw [hnil]; rfl), Option.bind_some]
    rw [show jmp0 (s1.g.bo + 1) = ⟨[], s1.g.bo + 1⟩ from rfl]
    rw [runSoft_hop_block (s1.g.bo + 1) _ hb1 (softX_inert hso1), fN _ (by omega) (by omega) (by omega)]
    rfl
  · rw [ite_eq_right hnil]
    rw [ite_eq_right (by intro e; exact hnil (List.map_eq_nil_iff.1 e))]
    simp only [callRec, bornRec, softKno_mk0]
    cases hS : subjectOf (ct.tries.map fun t => (t.1, t.2.1))
        (fillTries ct.tries (fillOwn ct.own m1)) subNed 1 bl.less with
    | none => rfl
    | some S =>
      simp only [Option.bind_some, Nat.zero_ne_one, ite_false, ite_true]
      cases hc : w.O.call w.st bl true [S] w.trace gul with
      | none => rfl
      | some r =>
        obtain ⟨t, st'⟩ := r
        cases t with
        | zero v =>
          simp only [Option.bind_some, afterParts]
          cases ret.parts v <;> rfl
        | one _ => rfl
        | two _ => rfl

end bornRunEq

/-! ## 3. From `out` on: the old code -/

theorem riders_filter_ne {t x : Nat} (hx : x ≠ t) : ∀ (rs : List Rider),
    (riders t rs).filter (·.o == x) = (ridersE rs).filter (·.o == x)
  | [] => rfl
  | (l, v, f) :: rs => by
    rw [riders_cons, about_eq, List.cons_append, List.filter_cons, List.filter_append]
    have : (ridersE ((l, v, f) :: rs)) = entries v l f ++ ridersE rs := by simp [ridersE]
    rw [this, List.filter_append, riders_filter_ne hx rs]
    simp only [beq_iff_eq]
    rw [ite_eq_right (fun e => hx e.symm)]

/-- Requests honoured on two stores that agree at a register leave them agreeing there. -/
theorem fills_loc : ∀ (l : List Req) (m m' a a' : Regs), fills m l = some a → fills m' l = some a' →
    ∀ x, HoonMap.get m x = HoonMap.get m' x → HoonMap.get a x = HoonMap.get a' x
  | [], m, m', a, a', h, h', x, hx => by cases h; cases h'; exact hx
  | q :: l, m, m', a, a', h, h', x, hx => by
    rw [fills_cons] at h h'
    cases e1 : fillReq m q with
    | none => rw [e1] at h; cases h
    | some y =>
      cases e2 : fillReq m' q with
      | none => rw [e2] at h'; cases h'
      | some y' =>
        rw [e1] at h; rw [e2] at h'
        refine fills_loc l y y' a a' h h' x ?_
        unfold fillReq at e1 e2
        split at e1
        · rw [ite_eq_left (by assumption)] at e2
          exact fillNeed_rel q.f q.sur.ned q.v m m' y y' e1 e2 x (Or.inr hx)
        · cases e1

/-- **From `out` on, the born state runs the old code**: the requests at the head and at the main label are at
no block and no label of `s1`, and the sure parts of the riders at the head are not at `out`. -/
theorem born_out {s1 : GenSf TM} (hok : StOK s1) (B : Blob) (c : SoftCall) (region : List Nat)
    {ex : Nat → Prop} (X : CallExtX ex s1 (bornS s1 B c region) region) (out : Nat) (hout : out < s1.g.bo)
    (w : World σ) (x : Noun) (fP : Form) (subNed : Need) (rs : List Rider)
    (hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo) (st : σ) (m : Regs) (tr : Trace) :
    (runSoft w.O (unpM (bornS s1 B c region).g)
      (softX w.O gul (bornS s1 B c region)
        (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames))
      (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames) gul st m tr
      (jmp0 out)).map (·.1) =
      RunS (gul := gul) { w with st := st, store := m, trace := tr } s1 (jmp0 out) (ridersE rs) := by
  have e := RunS_frame (gul := gul) (s := s1) (s' := bornS s1 B c region) hok (fun o ho => X.frame o ho)
    { w with st := st, store := m, trace := tr } { w with st := st, store := m, trace := tr } rfl rfl rfl rfl
    (ridersE rs) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs))
    (fun o ho => HSame.of_old hok (X.soft_old o ho) X.cond_old (fun _ _ => by
      rw [pend_born_ne B c region hok _ (by omega)]
      refine pend_of_labs ?_ o
      have l1 : labs s1 (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs)) =
          labs s1 (ridersE rs) := by
        rw [riders_cons]
        show labs s1 ([⟨s1.g.bo + 3, Sure.bunt, x, fP⟩, ⟨s1.g.bo + 4, ⟨subNed, HoonSet.empty⟩, x, fP⟩] ++
          riders (s1.g.bo + 3) rs) = _
        rw [labs_append, labs_riders (hok.sofp_none (by omega)),
          labs_nil_of (fun q hq => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
            rcases hq with rfl | rfl <;> exact hok.sofp_none (by simp)), List.nil_append]
      show labs s1 (_ ++ w.frames) = labs s1 (_ ++ w.frames)
      rw [labs_append, labs_append, l1]))
    (fun o ho m' => by
      congr 1
      show (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames).filter _ =
        (ridersE rs ++ w.frames).filter _
      rw [List.filter_append, List.filter_append, riders_filter_ne (by omega)]
      have : ridersE ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) =
          ⟨s1.g.bo + 4, ⟨subNed, HoonSet.empty⟩, x, fP⟩ :: ridersE rs := by simp [ridersE, entries, softLaz]
      rw [this, List.filter_cons, ite_eq_right (by simp; omega)])
    (jmp0 out) hout
  rw [← e, RunS_eq]

set_option maxHeartbeats 800000 in
/-- The parts of a product write the registers of the product. -/
theorem storeParts_loc : ∀ (pros : List Nat) (vs : List Noun), Loc (fun y => y ∈ pros) (storeParts pros vs)
  | [], _ => ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | _ :: _, [] => ⟨fun _ _ _ => rfl, fun _ _ _ h => h⟩
  | p :: ps, v :: vs => by
    have ih := storeParts_loc ps vs
    have h1 : Loc (fun y => y ∈ p :: ps) (fun m => store p v m) :=
      ⟨fun m x hx => by
        show HoonMap.get (HoonMap.put m p (some v)) x = _
        rw [HoonMap.get_put, ite_eq_right (fun e => hx (by rw [e]; exact List.mem_cons_self))],
       fun m m' x h => by
        show HoonMap.get (HoonMap.put m p (some v)) x = HoonMap.get (HoonMap.put m' p (some v)) x
        rw [HoonMap.get_put, HoonMap.get_put, h]⟩
    exact h1.comp (ih.mono fun x hx => List.mem_cons_of_mem _ hx)

/-- **The store after the call is the store that the requests at `out` give** to the store that the cut fills
on the world's store: the cut (`F`, which writes the registers of the callee's need) and the sure parts of the
riders write registers apart, and the registers of the product are written by neither.  So the run from `out` is the run of (RUN) at
`out`, on the world whose store the cut has filled. -/
theorem born_kont {s1 : GenSf TM} (hok : StOK s1) (out : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hso : HoonMap.get s1.soft out = none)
    {pn : Need} {ret : Rets} (hpn : NedOf ret pn) (w : World σ) (rs : List Rider) (hRA' : RidersApart rs)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (subNed : Need) (F : Regs → Regs) (hF : Loc (fun y => y ∈ flattenNeed subNed) F)
    (hdis : ∀ r ∈ rs, ∀ y ∈ lazyRegs r.1, y ∉ flattenNeed subNed ∧ y ∉ flattenNeed pn) (hpS : ∀ r ∈ flattenNeed pn, r ∉ flattenNeed subNed)
    (t : Nat) (m1 : Regs) (hm1 : fills w.store (ridersS t rs) = some m1) (v : Noun)
    {vs : List Noun} (hvs : ret.parts v = some vs) (f : Form) :
    RunS (gul := gul) { w with store := storeParts (flattenNeed pn) vs (F m1) } s1 (jmp0 out) (ridersE rs) =
      RunS (gul := gul) { w with store := F w.store } s1 (jmp0 out)
        (riders out ((ofSure ⟨pn, HoonSet.empty⟩, v, f) :: rs)) := by
  obtain ⟨bt, hbt, hpt⟩ := hout
  have hP := storeParts_loc (flattenNeed pn) vs
  have n2 : HoonMap.get s1.sofp out = none := hok.not_label (by rw [hbt]; rfl)
  -- the requests at `out` on the cut store
  have hsome := fills_ridersS_isSome out rs (storeParts (flattenNeed pn) vs (F w.store)) hH
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 hsome
  have hG : ∀ q ∈ ridersS t rs ++ ridersS out rs, ∀ y ∈ flattenNeed q.sur.ned,
      y ∉ flattenNeed subNed ∧ y ∉ flattenNeed pn := by
    intro q hq y hy
    rcases List.mem_append.1 hq with hq | hq <;>
    · simp only [ridersS, List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      exact hdis r hr y (mem_lazyRegs.2 (Or.inl hy))
  have gOut : ∀ y, (y ∈ flattenNeed subNed ∨ y ∈ flattenNeed pn) → HoonMap.get m1 y = HoonMap.get w.store y := fun y hy =>
    fills_get _ _ _ hm1 y (fun q hq hin => by
      rcases hy with hy | hy
      · exact (hG q (List.mem_append_left _ hq) y hin).1 hy
      · exact (hG q (List.mem_append_left _ hq) y hin).2 hy)
  have gOut' : ∀ y, (y ∈ flattenNeed subNed ∨ y ∈ flattenNeed pn) →
      HoonMap.get R y = HoonMap.get (storeParts (flattenNeed pn) vs (F w.store)) y := fun y hy =>
    fills_get _ _ _ hR y (fun q hq hin => by
      rcases hy with hy | hy
      · exact (hG q (List.mem_append_right _ hq) y hin).1 hy
      · exact (hG q (List.mem_append_right _ hq) y hin).2 hy)
  have hAg : Agree s1.g.re R (storeParts (flattenNeed pn) vs (F m1)) := by
    intro y _
    by_cases hyp : y ∈ flattenNeed pn
    · rw [gOut' _ (Or.inr hyp)]
      exact hP.loc _ _ y (hF.loc _ _ y (gOut y (Or.inr hyp)))
    · rw [hP.out _ y hyp]
      by_cases hyS : y ∈ flattenNeed subNed
      · rw [gOut' _ (Or.inl hyS), hP.out _ y hyp]
        exact hF.loc _ _ y (gOut y (Or.inl hyS))
      · rw [hF.out _ y hyS]
        have h1 := fills_loc (ridersS out rs) w.store (storeParts (flattenNeed pn) vs (F w.store)) m1 R
          (by rw [← ridersS_atO out t rs, fills_atO]; exact hm1) hR y
          (by rw [hP.out _ y hyp, hF.out _ y hyS])
        exact h1
  -- the run
  have stepA := RunS_agreeW (gul := gul) hok out ⟨bt, hbt, hpt⟩ hso { w with store := F w.store } (storeParts (flattenNeed pn) vs (F m1))
    ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++ ridersS out rs) [] (ridersE rs)
    (fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · rw [List.mem_singleton.1 hq]
      · simp only [ridersS, List.mem_map] at hq
        obtain ⟨r, _, rfl⟩ := hq; rfl)
    (fun q hq => by cases hq)
    (by
      show FRel s1.g.re (fills (F w.store) ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++ ridersS out rs))
        (some (storeParts (flattenNeed pn) vs (F m1)))
      rw [fills_append, show fills (F w.store) [⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] =
        some (storeParts (flattenNeed pn) vs (F w.store)) from by
          rw [fills_cons, fillReq_nolook, fillNeed_ret f _ hpn hvs]; rfl, Option.bind_some, hR]
      exact hAg)
    (fun e he y hy => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨r, hr, hreg⟩ := ridersE_regs he
        exact (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 y (hreg y hy)
      · exact ((hW.frames e he).2 y hy).1)
  rw [show ridersE rs = [] ++ ridersE rs from rfl]
  refine stepA.trans ?_
  refine RunS_reqEq _ _ ?_ ?_
  · rw [riders_cons]
    show ReqEq ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++ ridersS out rs ++ ridersE rs)
      ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++ riders out rs)
    rw [List.append_assoc]
    exact (ReqEq.refl _).append (riders_split _ rs hRA').symm
  · rw [riders_cons]
    show labs s1 ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++ ridersS out rs ++ ridersE rs) =
      labs s1 ([⟨out, ⟨pn, HoonSet.empty⟩, v, f⟩] ++ riders out rs)
    rw [labs_append, labs_append, labs_append, labs_ridersS n2, labs_riders n2, List.append_nil]

/-! ## 4. The law (BORN) of a call (kind 0) -/

/-- The cut writes the registers of the callee's need. -/
theorem cut_loc {sur : NeedOrd} {k : Sock} {subNed : Need} {x : Noun} {ct : Cut}
    (hct : softCut sur k subNed x 1 1 = some ct) :
    Loc (fun y => y ∈ flattenNeed subNed) (fun m => fillTries ct.tries (fillOwn ct.own m)) :=
  Loc.comp ((fillOwn_loc ct.own).mono (fun y ⟨z, hz, e⟩ => by
      rw [← e]; exact (softCut_regs sur k subNed x 1 1 ct hct).1 z hz))
    ((fillTries_loc ct.tries).mono (fun y ⟨t, ht, hy⟩ => (softCut_regs sur k subNed x 1 1 ct hct).2 t ht y hy))

/-- **A rider that lacks a part of its need crashes the head** of a born call. -/
theorem born_riders_crash {s1 : GenSf TM} (hok : StOK s1) (K : List Pole) (out : Nat) (pros : List Nat) (ret : Rets) (bl : Bell)
    (rin : Option Ring) (subNed : Need) (sur : NeedOrd) (aux : Option Noun) (key : Option Noun)
    (region : List Nat) (hnl : noLax subNed = true) (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo) (hF : ∀ q ∈ w.frames, q.o < s1.g.bo)
    (hex : ∃ r ∈ rs, hasParts r.1.sure r.2.1 = false) :
    RunS (gul := gul) w (bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩ (callRec s1.g.bo 0 bl rin subNed sur pros ret out aux key) region)
      (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs)) =
      some (Tone.two w.trace) := by
  rw [born_run_eq hok K out pros ret bl rin subNed sur aux key region hnl w x fP rs hE hF rfl rfl]
  obtain ⟨y, hy, hyf⟩ := hex
  have hn : fills w.store (ridersS (s1.g.bo + 3) rs) = none :=
    fills_none_of_mem _ w.store ⟨s1.g.bo + 3, y.1.sure, y.2.1, y.2.2⟩
      (List.mem_map.2 ⟨y, hy, rfl⟩) (fun m' => by
        have := fillReq_isSome m' HoonMap.empty (s1.g.bo + 3) 0 y.1.sure y.2.1 y.2.2 whole
        unfold hasParts at hyf
        rw [hyf] at this
        cases e : fillReq m' ⟨s1.g.bo + 3, y.1.sure, y.2.1, y.2.2⟩ with
        | none => rfl
        | some _ => rw [e] at this; cases this)
  rw [hn]

set_option maxHeartbeats 3200000 in
/-- **(BORN), a call (kind 0)**: the run from the head of a born call, every rider having its parts, is what the
callee does on the product `x` of the subject part, and with a product `v` what the code from `out` does with
`v` in `pro`, on the world's store as the cut fills it (`Kont`).

* The cut crashes: it fetches a missing cell at a node that `+sure-at` gives, and the callee crashes there too
  (`hsure`, the meaning of `+sure-of`: a premise).
* No try: the noun fits the callee's need, its registers hold its parts, and the call op asks the oracle on them
  (the field `args` of the oracle's clause).
* Tries: the callee is called in its subject version on `subjectOf`, which is `sameOn` the need with `x`
  (`subjectOf_reb`), so the oracle answers as on `x` ((BLIND)), and as the code table does ((ORACLE-S)). -/
theorem born_law0 {s1 : GenSf TM} (hok : StOK s1) (out : Nat) {pn : Need} {ret : Rets} (hpn : NedOf ret pn)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hso : HoonMap.get s1.soft out = none)
    (hpc : ∀ r ∈ flattenNeed pn, HoonMap.get s1.g.cond r = none)
    (bl : Bell) (K : List Pole) (subNed : Need) (hpl : CallOps K bl (flattenNeed subNed) (flattenNeed pn) false ret)
    (hnlo : ordNoLax (needToOrd subNed) = true) (hnl : noLax subNed = true) (hnd : (flattenNeed subNed).Nodup)
    (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    (rin : Option Ring) (sur : NeedOrd) (aux : Option Noun) (key : Option Noun) (region : List Nat)
    (X : CallExt s1 (bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩
      (callRec s1.g.bo 0 bl rin subNed sur (flattenNeed pn) ret out aux key) region) region)
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA' : RidersApart rs)
    (hdis : ∀ r ∈ rs, ∀ y ∈ lazyRegs r.1, y ∉ flattenNeed subNed ∧ y ∉ flattenNeed pn) (hpS : ∀ r ∈ flattenNeed pn, r ∉ flattenNeed subNed)
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    {code : Bell → Option Nomm} {env : CallEnv} {n : Nat} (hO : OracleAtA w.O ans gul code env (n + 1) 0)
    (hneed : env.need bl = some (needToOrd subNed))
    (hret : (∀ pl ∈ K, pl.partsOf = none) ∨ env.rets bl = some ret)
    {nb : Nomm} (hnb : code bl = some nb) (hfit : SkaModel.Fits bl.less x) {r : Tone}
    (hr : ans.ask n w.trace x bl = some r) (hparts : ∀ v, r = Tone.zero v → (ret.parts v).isSome = true)
    (hsure : ∀ z a, sureAt z sur bl.less = some true → slot? z x = some (Noun.atom a) → r = Tone.two w.trace)
    (Kont : Noun → Option Tone)
    (eK : ∀ v (mK : Regs), (ret.parts v).isSome = true → (∀ k, k ∉ flattenNeed subNed → HoonMap.get mK k = HoonMap.get w.store k) →
      RunSpec.blur (RunS (gul := gul) { w with store := mK } s1 (jmp0 out)
        (riders out ((ofSure ⟨pn, HoonSet.empty⟩, v, whole) :: rs))) = RunSpec.blur (Kont v)) :
    RunSpec.blur (RunS (gul := gul) w (bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩
        (callRec s1.g.bo 0 bl rin subNed sur (flattenNeed pn) ret out aux key) region)
      (jmp0 (s1.g.bo + 3)) (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs))) =
      RunSpec.blur (match r with
        | Tone.zero v => Kont v
        | t => some t) := by
  have hE : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hF : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hob : out < s1.g.bo := by obtain ⟨b, hb, _⟩ := hout; exact unpM_lt hok (by rw [hb]; rfl)
  rw [born_run_eq hok K out (flattenNeed pn) ret bl rin subNed sur aux key region hnl w x fP rs hE hF rfl rfl]
  obtain ⟨m1, hm1⟩ := Option.isSome_iff_exists.1 (fills_ridersS_isSome (s1.g.bo + 3) rs w.store hH)
  rw [hm1]
  dsimp only
  -- what the run from `out` is, after a product `v` in the registers of the product with the oracle's state unchanged
  have hcont : ∀ (F : Regs → Regs), Loc (fun y => y ∈ flattenNeed subNed) F → ∀ v vs, ret.parts v = some vs →
      RunSpec.blur ((runSoft w.O (unpM (bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩
          (callRec s1.g.bo 0 bl rin subNed sur (flattenNeed pn) ret out aux key) region).g)
        (softX w.O gul (bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩
          (callRec s1.g.bo 0 bl rin subNed sur (flattenNeed pn) ret out aux key) region)
          (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames))
        (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames) gul w.st
        (storeParts (flattenNeed pn) vs (F m1)) w.trace (jmp0 out)).map (·.1)) = RunSpec.blur (Kont v) := by
    intro F hFl v vs hvs
    rw [born_out hok _ _ region (X.toX (fun _ => False)) out hob w x fP subNed rs hE w.st (storeParts (flattenNeed pn) vs (F m1)) w.trace]
    have e := born_kont (gul := gul) hok out hout hso hpn w rs hRA' hW hN hH subNed F hFl hdis hpS (s1.g.bo + 3) m1 hm1 v hvs
      whole
    rw [show ({ w with st := w.st, store := storeParts (flattenNeed pn) vs (F m1), trace := w.trace } : World σ) =
      { w with store := storeParts (flattenNeed pn) vs (F m1) } from rfl, e]
    exact eK v (F w.store) (by rw [hvs]; rfl) (fun k hk => hFl.out _ k hk)
  have hx1 : slot? 1 x = some x := slot?_one x
  cases hct : softCut sur bl.less subNed x 1 1 with
  | none =>
    obtain ⟨z, a, hz, hza⟩ := softCut_none_sure sur bl.less x subNed x 1 (by omega) hx1 hct
    obtain rfl := hsure z a hz hza
    rfl
  | some ct =>
  dsimp only
  have hFl := cut_loc hct
  by_cases hnil : ct.tries = []
  · rw [ite_eq_left hnil]
    -- no try: the noun fits, and the call op asks the oracle on the parts
    have hfx : fits subNed x = true := softCut_nil_fits sur bl.less subNed x 1 1 ct hct hnil
    obtain ⟨m0, hm0⟩ : ∃ m0, fillNeed whole subNed x HoonMap.empty = some m0 := by
      have := fillNeed_isSome whole subNed x HoonMap.empty
      rw [hfx] at this
      exact Option.isSome_iff_exists.1 this
    obtain ⟨vals, hvals, hrd0⟩ := fill_split whole subNed x HoonMap.empty m0 hnlo hnd hm0
    obtain ⟨ct', hct', _, hget⟩ := softCut_holds (flattenNeed subNed) sur bl.less subNed x 1 1 m0 hnl
      (holds_fill whole subNed x HoonMap.empty m0 hm0 hnd) hnd
    rw [hct] at hct'
    cases hct'
    have hrd : (flattenNeed subNed).mapM (fun y => read y (fillTries ct.tries (fillOwn ct.own m1)))
        = some vals := by
      rw [← hrd0]
      exact mapM_congr_mem (fun y hy => by
        unfold read
        rw [← fillOwnC_all (flattenNeed subNed) ct.own m1 (softCut_regs sur bl.less subNed x 1 1 ct hct).1,
          hget m1 y hy hy])
    obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
      (hO.args w.st bl nb x vals w.trace r n (Nat.lt_succ_self n) hnb hfit (by rw [hneed]; exact hvals) hr (by wold_good))
    -- the block of the call
    have hblk0 := calls_blk (s1 := s1) out hpl hpc hsc
    rw [get_unpM_emitS, ite_eq_left rfl] at hblk0
    have hbc : HoonMap.get (unpM (bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩
        (callRec s1.g.bo 0 bl rin subNed sur (flattenNeed pn) ret out aux key) region).g) s1.g.bo =
        some ⟨[], K, Termin.hop ⟨[], out⟩⟩ := by
      rw [bornS_unpM, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      exact hblk0
    have hsoc : HoonMap.get (bornS s1 ⟨[], K, Termin.hop (jmp0 out)⟩
        (callRec s1.g.bo 0 bl rin subNed sur (flattenNeed pn) ret out aux key) region).soft s1.g.bo = none := by
      rw [bornS_soft, ite_eq_right (by omega), ite_eq_left rfl]
    have hfc : (riders (s1.g.bo + 3) ((softLaz (s1.g.bo + 4) subNed, x, fP) :: rs) ++ w.frames).filter
        (·.o == s1.g.bo) = [] := by
      refine filter_o_nil (fun q hq => ?_)
      rcases List.mem_append.1 hq with hq | hq
      · rw [riders_cons] at hq
        rcases List.mem_append.1 hq with hq | hq
        · simp only [about_eq, List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp
          · simp only [entries, softLaz, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
              or_false] at hq
            rw [hq]; simp
        · rcases mem_riders hq with h | h
          · omega
          · have := hE q h; omega
      · have := hF q hq; omega
    have hone : (∀ pl ∈ K, pl.partsOf = none) → ret = Rets.one := fun h => by
      obtain ⟨pl, r0, rest, rfl, _, _, _, hno⟩ := hpl
      exact hno (h pl List.mem_cons_self)
    have hst := blockStep_calls w.O gul hpl s1.g.bo out [] w.st w.st
      (fillTries ct.tries (fillOwn ct.own m1))
      (fillTries ct.tries (fillOwn ct.own m1)) w.trace vals ton rfl hrd hcall
      (fun _ v hv => hret.elim (fun h => Or.inr ⟨hone h, h⟩) (fun h => Or.inl (by
        subst hv; rw [hO.rets _ _ _ _ _ _ _ hcall h]; rfl)))
      (fun v hv => by
        subst hv
        rcases blur_cases hbl with ⟨v', e1', rfl⟩ | ⟨v', e1', rfl⟩ | ⟨t, t', e1', rfl⟩
        · cases e1'; exact hparts _ rfl
        · cases e1'
        · cases e1')
    rw [runSoft_eq]
    show RunSpec.blur (Option.map _ ((HoonMap.get _ s1.g.bo).bind _)) = _
    rw [hbc, Option.bind_some, stepX_inert (softX_inert hsoc), hfc, hst]
    rcases blur_cases hbl with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
    · obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 (hparts v rfl)
      dsimp only
      rw [hvs, Option.getD_some]
      exact hcont _ hFl v vs hvs
    · rfl
    · exact hbl
  · rw [ite_eq_right hnil]
    -- tries: the subject version on `subjectOf`
    obtain ⟨S, hS, hreb⟩ := subjectOf_reb sur bl.less x (ct.tries.map fun t => (t.1, t.2.1))
      (fillTries ct.tries (fillOwn ct.own m1))
      (fun p hp => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
        exact softCut_slot sur bl.less x subNed x 1 ct (by omega) hx1 hct t ht)
      subNed x 1 bl.less ct (by omega) hx1 hct hnl hfit
      (fun t ht => List.mem_map.2 ⟨t, ht, rfl⟩)
      (fun o ho => by
        rw [(fillTries_loc ct.tries).out _ o.1 (fun ⟨t, ht, hin⟩ =>
          softCut_own_tries sur bl.less subNed x 1 1 ct hct hnd o ho t ht hin)]
        exact fillOwn_get_mem ct.own m1 o ho (softCut_own_nodup sur bl.less subNed x 1 1 ct hct hnd))
    rw [hS, Option.bind_some]
    obtain ⟨ton, hcall, hbl⟩ := sameAnswer_some
      (hO.soft w.st bl nb (needToOrd subNed) x S w.trace r n (by omega) hnb hneed hfit hreb hr (by wold_good))
    rw [hcall, Option.bind_some]
    rcases blur_cases hbl with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
    · obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 (hparts v rfl)
      dsimp only
      rw [hvs]
      exact hcont _ hFl v vs hvs
    · rfl
    · exact hbl

/-- **(ENV) at a birth**: the state after `+soft-new` and `+soft-bond` keeps (ENV) when the born record holds the
need of its callee (or is a deferred `%mean`) and, of a tail call, the shape of this function; the other records are
those of the state before. -/
theorem EnvIf.born {Ev : Prop} {need : Bell → Option NeedOrd} {mine : Rets} {s1 : GenSf TM} (B : Blob) (c : SoftCall)
    (region : List Nat) (h : EnvIf Ev need mine s1) (hc : c.kin ≠ 2 → need c.b = some (needToOrd c.ned))
    (hr : c.kin = 1 → c.ret = mine) :
    EnvIf Ev need mine (bornS s1 B c region) := by
  intro hE o c' hc'
  rw [bornS_soft] at hc'
  by_cases h2 : o = s1.g.bo + 2
  · rw [ite_eq_left h2] at hc'
    cases hc'
    exact ⟨hc, hr⟩
  · rw [ite_eq_right h2] at hc'
    by_cases h0 : o = s1.g.bo
    · rw [ite_eq_left h0] at hc'; cases hc'
    · rw [ite_eq_right h0] at hc'
      exact h hE o c' hc'

end Formalization.SkaModel.RunSpec
