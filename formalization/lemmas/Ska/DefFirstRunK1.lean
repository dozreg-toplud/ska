import lemmas.Ska.DefFirstRunFlag
import lemmas.Ska.DefFirstRunPes

/-!
# The entries of `+soft-done` of kinds 1 and 0 with tries (track O49j; track O49k: both branches; track O49l: kind 0)

At an entry `SoftK1` (kind 1: `pes` a `%jsp` / `%jsf`; kind 0, `%call`: `pes` a call joined with the
re-emitted `plain` at a fresh `merge`, `softPes_step`; tries), `+soft-emit` emits `pes` and the fail
block (`+soft-cons`'s ops, then `pes`), puts the cut ops and the moves after the head's body, and then:
when `+soft-free` holds, the chain of tries from `first` to `last`'s old successor, with `last` hopping
to `first`; when it fails, the tries with their flags between the head and the key (`softFlag`), the
head setting the flag `f0`, `last` testing the last flag.  **`softInv_k1`**: it keeps `SoftInv`, from
the facts `SoftK1Facts` (OPEN, EXECUTED).  The route: a register live at a label of the new virtual
form, by a path shorter than `D` (`LiveD`, `liveInv_depth`), is live there in the old virtual form when
the label is outside the region and not `last`; in the region or at `last` it is that, or a tops source
modulo `unproxy` (read at the head by the virtual `%cel`), or (flag branch) the last flag
(`softClaim_of`); with `+soft-free` it is no try register (`softRegion_free` at every label of the
region; at `last` the chain, `tryFold_live`, and the fail block, `softConsM_ops`); with the flag, the
chain `softFlagLoop_live` defines the try registers and the flags before the key.  The walk after
`pes` and `fail` is the walk before the entry (`softFreeF_agree`; at kind 0 it does not reach `plain`,
which only `last` jumps to).  At kind 0 `plain` is a special label of the claim (its new block reads the
old one's need registers and passes on, through `merge`, what is live at `out` but `pro`, which the old
`plain` passes on too), and what the fail block passes on through `merge` is live at `last` in the old
form (through the old `plain`) and, with `+soft-free`, no try register (`SoftK1Facts.gaps`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- **`+soft-free` on more blocks and with more fuel**: an answer of the walk stays the answer when
the blocks it may read are kept and the fuel grows. -/
theorem softFreeF_ext {bs bs' : Map Blob} (hx : ∀ k b, HoonMap.get bs k = some b → HoonMap.get bs' k = some b)
    (las : Nat) (dfn : List Nat) : ∀ (F F' : Nat) (todo seen : List Nat) (x : Bool), F ≤ F' →
    softFreeF bs las dfn F todo seen = some x → softFreeF bs' las dfn F' todo seen = some x
  | 0, _, _, _, _, _, h => by simp [softFreeF] at h
  | n + 1, F', [], _, _, hF, h => by
    obtain ⟨m, rfl⟩ : ∃ m, F' = m + 1 := ⟨F' - 1, by omega⟩
    simpa [softFreeF] using h
  | n + 1, F', i :: todo, seen, x, hF, h => by
    obtain ⟨m, rfl⟩ : ∃ m, F' = m + 1 := ⟨F' - 1, by omega⟩
    simp only [softFreeF] at h ⊢
    by_cases c : i = las ∨ i ∈ seen
    · rw [if_pos c] at h ⊢; exact softFreeF_ext hx las dfn n m todo seen x (by omega) h
    · rw [if_neg c] at h ⊢
      cases hb : HoonMap.get bs i with
      | none => rw [hb] at h; cases h
      | some b =>
        rw [hb] at h; rw [hx i b hb]
        dsimp only at h ⊢
        by_cases h1 : b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) = true
        · rw [if_pos h1] at h ⊢; exact h
        · rw [if_neg h1] at h ⊢
          by_cases h2 : finNext b.fin = []
          · rw [if_pos h2] at h ⊢; exact h
          · rw [if_neg h2] at h ⊢; exact softFreeF_ext hx las dfn n m _ _ x (by omega) h

/-- `hopOf` with no body allowed: the block's body is empty. -/
theorem hopOf_body {o : Nat} {g g' : Comp.Gen Map} {b : Blob} {t : Jmp}
    (e : (hopOf o false : CM Map (Blob × Jmp)) g = some ((b, t), g')) : b.body = [] := by
  unfold hopOf at e
  obtain ⟨b', hb', e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i hc
    split at e
    · split at e
      · cases e; exact hc.2.resolve_left Bool.false_ne_true
      · cases e
    · cases e
  · cases e

/-- An entry of `softTriesP`: a `tops` entry's source, its need or the pair of its `%both`'s parts. -/
theorem softTriesP_mem {tops : List (Nat × Nat × Need)} {a : Nat × Nat × Need} (h : a ∈ softTriesP tops) :
    ∃ t ∈ tops, t.2.1 = a.2.1 ∧ ∀ y, NMem a.2.2 y → NMem t.2.2 y := by
  obtain ⟨⟨q, r, n⟩, ht, e⟩ := List.mem_filterMap.mp h
  refine ⟨_, ht, ?_⟩
  cases n <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> subst e <;>
    refine ⟨rfl, fun y hy => ?_⟩ <;> simp only [NMem] at hy ⊢ <;> first | exact hy | exact Or.inr hy

theorem mem_softDfn {tops : List (Nat × Nat × Need)} {y : Nat} :
    y ∈ softDfn tops ↔ ∃ a ∈ softTriesP tops, NMem a.2.2 y := by
  unfold softDfn
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l, ⟨a, ha, rfl⟩, hy⟩; exact ⟨a, ha, (mem_flatten _ _).mp hy⟩
  · rintro ⟨a, ha, hy⟩; exact ⟨_, ⟨a, ha, rfl⟩, (mem_flatten _ _).mpr hy⟩

/-- A label of the region is not `last`. -/
theorem SoftReg.ne_las {bl : Map Blob} {o las k : Nat} (h : SoftReg bl o las k) : k ≠ las := by
  cases h with
  | key hn => exact hn
  | step _ _ _ hn => exact hn

/-- **A label jumped to from `las` only** (`plain`, `SoftSese.plain`), and not the key, is not in the
region. -/
theorem SoftReg.ne_only {bl : Map Blob} {o las p k : Nat} (h : SoftReg bl o las k)
    (hp : ∀ k' b (j : Jmp), HoonMap.get bl k' = some b → j ∈ getJmps b.fin → j.there = p → k' = las)
    (ho : o ≠ p) : k ≠ p := by
  cases h with
  | key _ => exact ho
  | step hr hb hj _ => exact fun e => hr.ne_las (hp _ _ _ hb hj e)

/-- The reads of a call without a key and without `pes`, renamed: its subject registers renamed. -/
theorem aliasReads_ren_callOpR (u : Nat → Nat) (b : Bell) (rin : Option Noun) (v : List Nat) (pro : Nat) :
    aliasReads (renPole u (callOpR b rin Option.none Option.none v pro)) = v.map u := by
  cases rin <;> simp [callOpR, renPole, aliasReads, aliasDst, Opt.poleRegs]

/-- The reads of a call without a key at `pes` `r` (`%csl` / `%csf`): `r` only. -/
theorem mem_aliasReads_callOpR_pes {b : Bell} {rin : Option Noun} {r pro z : Nat}
    (h : z ∈ aliasReads (callOpR b rin Option.none (some r) [] pro)) : z = r := by
  cases rin <;> simp only [callOpR, aliasReads, aliasDst, Opt.poleRegs] at h <;> exact mem_erase_pair h

section K1

variable [HoonMapKeys Map] [MapKeys Map]

/-- **The `pes` part of `+soft-emit` at kinds 1 and 0** (track O49l): at kind 1 one block at `pes`, the
jump of the soft bell on `rub`; at kind 0 three fresh registers, `merge` at the first new label (its
parameter `merged` moved into `pro`, then `out`), `plain` re-emitted (the call into `proOpt`, then
`merge`), and `pes` (the call on `rub` into `proPes`, then `merge`).  The state facts, the labels kept
(below the start but `plain` at kind 0, and from the end on), the new definitions (`pro` at kind 0, or
fresh), and, in any map `bl2` with the new blocks renamed by a `u` that keeps the fresh registers: a
register live at `pes` is `u rub` or (kind 0) live at `out` by a shorter path and not `u pro`; one live
at `plain` (kind 0) is a need register renamed, or that. -/
theorem softPes_step {s : SoftCall} {rub pes : Nat} {g4 g5 : Comp.Gen Map} (hk : s.kin ≤ 1)
    (hd : g4.drop = false) (hpl : s.kin = 0 → s.plain < g4.bo)
    (e5 : ((if s.kin = 1 then emit ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩
      else if s.kin = 0 then do
        let proOpt ← re
        let proPes ← re
        let merged ← re
        let merge ← emit ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩
        emir s.plain ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) proOpt],
          Termin.hop ⟨[some proOpt], merge⟩⟩
        emit ⟨[], [callOpR s.b s.rin Option.none (some rub) [] proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      else crashM : CM Map Nat)) g4 = some (pes, g5)) :
    g5.cond = g4.cond ∧ g5.drop = false ∧ g4.re ≤ g5.re ∧ g4.bo ≤ pes ∧ g5.bo = pes + 1 ∧
    (∀ k, (k < g4.bo ∧ (s.kin = 0 → k ≠ s.plain)) ∨ g5.bo ≤ k →
      HoonMap.get g5.blocks k = HoonMap.get g4.blocks k) ∧
    (∀ k b z, (g4.bo ≤ k ∧ k < g5.bo) ∨ (s.kin = 0 ∧ k = s.plain) → HoonMap.get g5.blocks k = some b →
      z ∈ blockDefs b → (s.kin = 0 ∧ z = s.pro) ∨ g4.re ≤ z) ∧
    ∀ (u : Nat → Nat) (bl2 : Map Blob), (∀ y, g4.re ≤ y → u y = y) →
      (∀ k, (g4.bo ≤ k ∧ k < g5.bo) ∨ (s.kin = 0 ∧ k = s.plain) →
        HoonMap.get bl2 k = (HoonMap.get g5.blocks k).map (renBlob u)) →
      (∀ d y, LiveD bl2 d pes y → y = u rub ∨ (s.kin = 0 ∧ ∃ d' < d, LiveD bl2 d' s.out y ∧ y ≠ u s.pro)) ∧
      (s.kin = 0 → ∀ d y, LiveD bl2 d s.plain y →
        (∃ z ∈ flattenNeed s.ned, y = u z) ∨ ∃ d' < d, LiveD bl2 d' s.out y ∧ y ≠ u s.pro) := by
  by_cases h1 : s.kin = 1
  · rw [if_pos h1] at e5
    obtain ⟨rfl, o5, d5, b5, c5⟩ := emit_put hd e5
    have r5 := emit_re hd e5
    refine ⟨c5, by rw [d5]; exact hd, by omega, Nat.le_refl _, o5, fun k hk => ?_, fun k b z hk hb hz => ?_,
      fun u bl2 hu PB => ⟨fun d y hl => Or.inl ?_, fun h0 => absurd h0 (by omega)⟩⟩
    · rw [b5, HoonMap.get_put, if_neg (by omega)]
    · rcases hk with hk | ⟨h0, -⟩
      · rw [b5, HoonMap.get_put, if_pos (by omega)] at hb; cases hb; simp [blockDefs] at hz
      · omega
    · have P := PB g4.bo (Or.inl ⟨Nat.le_refl _, by omega⟩)
      rw [b5, HoonMap.get_put, if_pos rfl] at P
      cases hl with
      | here hb hr =>
        rw [P] at hb; cases hb
        obtain ⟨-, hr | ⟨-, hr⟩⟩ := hr
        · simp [renBlob, OpsRF] at hr
        · simp only [renBlob] at hr
          rw [finRegs_renFin] at hr
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
          rw [finRegs_jumpOpR s.b s.rin hz]
      | next hb hj =>
        rw [P] at hb; cases hb
        revert hj; cases s.rin <;> simp [renBlob, renFin, jumpOpR, getJmps]
  have h0 : s.kin = 0 := by omega
  rw [if_neg h1, if_pos h0] at e5
  obtain ⟨proOpt, ga, ea, e5⟩ := bind_some e5
  obtain ⟨proPes, gb, eb, e5⟩ := bind_some e5
  obtain ⟨merged, gc, ec, e5⟩ := bind_some e5
  rw [re_apply] at ea eb ec
  simp only [Option.some.injEq, Prod.mk.injEq] at ea eb ec
  obtain ⟨rfl, rfl⟩ := ea
  obtain ⟨rfl, rfl⟩ := eb
  obtain ⟨rfl, rfl⟩ := ec
  obtain ⟨merge, gd, ed, e5⟩ := bind_some e5
  obtain ⟨rfl, rfl⟩ := emit_eq ed hd
  obtain ⟨u1, ge, ee, e5⟩ := bind_some e5
  simp only [emir, hd, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at ee
  obtain ⟨-, rfl⟩ := ee
  obtain ⟨rfl, rfl⟩ := emit_eq e5 rfl
  have pl := hpl h0
  dsimp only
  refine ⟨rfl, rfl, by omega, by omega, rfl, fun k hk => ?_, fun k b z hk hb hz => ?_, fun u bl2 hu PB => ?_⟩
  · rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by rcases hk with hk | hk; exact hk.2 h0; omega),
      HoonMap.get_put, if_neg (by omega)]
  · simp only [HoonMap.get_put] at hb
    split at hb
    · cases hb; right; simp [blockDefs, aliasDst_callOpR] at hz; omega
    split at hb
    · cases hb; right; simp [blockDefs, aliasDst_callOpR] at hz; omega
    split at hb
    · cases hb; simp [blockDefs, aliasDst] at hz
      rcases hz with hz | hz
      · right; omega
      · exact Or.inl ⟨h0, hz⟩
    · rcases hk with hk | ⟨-, rfl⟩ <;> omega
  -- the blocks in `bl2`
  have Pm := PB g4.bo (Or.inl ⟨Nat.le_refl _, by omega⟩)
  have Pp := PB (g4.bo + 1) (Or.inl ⟨by omega, by omega⟩)
  have Pl := PB s.plain (Or.inr ⟨h0, rfl⟩)
  have n1 : ¬ g4.bo = g4.bo + 1 := by omega
  have n2 : ¬ g4.bo = s.plain := by omega
  have n3 : ¬ s.plain = g4.bo + 1 := by omega
  have n4 : ¬ s.plain = g4.bo := by omega
  simp only [HoonMap.get_put, n1, n2, n3, n4, if_true, if_false, Option.map_some] at Pm Pp Pl
  have mergeC : ∀ d y, LiveD bl2 d g4.bo y → ∃ d' < d, LiveD bl2 d' s.out y ∧ y ≠ u s.pro := by
    intro d y hl
    cases hl with
    | here hb hr =>
      rw [Pm] at hb; cases hb
      obtain ⟨hp, hr | ⟨-, hr⟩⟩ := hr
      · obtain ⟨x, rfl, hx⟩ := opsRF_ren_back _ hr
        rcases hx with hx | ⟨-, hx⟩
        · have := mem_erase_pair (by simpa only [aliasReads, aliasDst, Opt.poleRegs] using hx)
          subst this; simp [renBlob] at hp
        · exact hx.elim
      · simp [renBlob, renFin, finRegs, renJmp, jmp0, jmpRegs] at hr
    | @next d0 _ b j _ hb hj hl hd =>
      rw [Pm] at hb; cases hb
      simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
      refine ⟨d0, by omega, hl, fun e => hd ?_⟩
      rw [e, blockDefs_renBlob]; exact List.mem_map_of_mem (by simp [blockDefs, aliasDst])
  refine ⟨fun d y hl => ?_, fun _ d y hl => ?_⟩
  · cases hl with
    | here hb hr =>
      rw [Pp] at hb; cases hb
      obtain ⟨-, hr | ⟨hn, hr⟩⟩ := hr
      · obtain ⟨x, rfl, hx⟩ := opsRF_ren_back _ hr
        rcases hx with hx | ⟨-, hx⟩
        · exact Or.inl (by rw [mem_aliasReads_callOpR_pes hx])
        · exact hx.elim
      · exfalso; apply hn
        simp [renBlob, renFin, finRegs, renJmp, jmpRegs] at hr
        simp only [renBlob]; rw [hr, defsOf_ren]
        exact List.mem_map_of_mem (by simp [defsOf, aliasDst_callOpR])
    | @next d0 _ b j _ hb hj hl hd =>
      rw [Pp] at hb; cases hb
      simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
      obtain ⟨d', hd', h1, h2⟩ := mergeC _ y hl
      exact Or.inr ⟨h0, d', by omega, h1, h2⟩
  · cases hl with
    | here hb hr =>
      rw [Pl] at hb; cases hb
      obtain ⟨-, hr | ⟨hn, hr⟩⟩ := hr
      · obtain ⟨x, rfl, hx⟩ := opsRF_ren_back _ hr
        rcases hx with hx | ⟨-, hx⟩
        · refine Or.inl ⟨x, ?_, rfl⟩
          cases hrin : s.rin <;> simp [hrin, callOpR, aliasReads, aliasDst, Opt.poleRegs] at hx <;> exact hx
        · exact hx.elim
      · exfalso; apply hn
        simp [renBlob, renFin, finRegs, renJmp, jmpRegs] at hr
        simp only [renBlob]; rw [hr, defsOf_ren]
        exact List.mem_map_of_mem (by simp [defsOf, aliasDst_callOpR])
    | @next d0 _ b j _ hb hj hl hd =>
      rw [Pl] at hb; cases hb
      simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
      obtain ⟨d', hd', h1, h2⟩ := mergeC _ y hl
      exact Or.inr ⟨d', by omega, h1, h2⟩

/-- **The step of `+soft-done` at an entry `SoftK1`** (track O49j; track O49k: both branches of
`+soft-free`; track O49l: kind 0 too, one proof over the kind): kind 1 or 0 with tries, from the facts
`SoftK1Facts` and (track DF1) the state facts `LabLt`, `JmpLt`, the run's entry below `bo` and no later entry's head at
`last` or `plain` (theorems at every state of the loop, `softPre_facts`).  When `+soft-free` holds the tries go
after `last` (the chain `tryFold_live`, the region fact `softRegion_free`); when it fails they go before
the key with a flag (`softFlagLoop_live`) and `last` tests the flag.  Both branches share the head, the
fail block, the definitions, and the induction on the path (`softClaim_of`, `softInv_of_step`). -/
theorem softInv_k1 {e o : Nat} {s : SoftCall} {rest : List (Nat × SoftCall)} {g g' : Comp.Gen Map} {x : Unit}
    (I : SoftInv e ((o, s) :: rest) g) (h : (softEmit o s : CM Map Unit) g = some (x, g'))
    (hK : SoftK1 s g) (F : SoftK1Facts e o s rest g g') (Flab : LabLt g) (Fjmp : JmpLt g) (Fent : e < g.bo)
    (Fheads : ∀ c ∈ rest, c.2.head ≠ s.last ∧ c.2.head ≠ s.plain)
    (Flast : ∃ lb, HoonMap.get g.blocks s.last = some lb ∧ lb.fin = Termin.hop (jmp0 s.plain))
    (Fhp : s.head ≠ s.plain)
    (Fk0 : s.kin = 0 → HoonMap.get g.blocks s.plain =
      some ⟨[], [callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) s.pro], Termin.hop (jmp0 s.out)⟩)
    (Fk1 : s.kin = 1 → HoonMap.get g.blocks s.plain =
      some ⟨[], [], jumpOpR s.b s.rin Option.none (flattenNeed s.ned)⟩)
    (Fsese : ∀ c ∈ rest, SoftSese g'.blocks e c.1 c.2) : SoftInv e rest g' := by
  obtain ⟨hk1, opsC, topsC, g1, e1, hT⟩ := hK
  have H := softCutsM_scut e1
  obtain ⟨N1, N2, N3⟩ := softMoves_cut H
  unfold softEmit at h
  split at h
  · rename_i hr; exfalso; rw [hr] at e1
    simp only [softCutsM, pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨⟨-, rfl⟩, -⟩ := e1; exact hT rfl
  obtain ⟨⟨opsC', topsC'⟩, g1', e1', h⟩ := bind_some h
  rw [e1] at e1'
  simp only [Option.some.injEq, Prod.mk.injEq] at e1'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e1'
  obtain ⟨⟨hed, ht⟩, g2, e2, h⟩ := bind_some h
  obtain ⟨e21, hh, hp, hf, ha⟩ := hopOf_eq e2
  subst g2
  dsimp only at h
  split at h
  · rename_i hn; exact absurd hn hT
  obtain ⟨⟨lb, lt⟩, g3, e3, h⟩ := bind_some h
  have lbody := hopOf_body e3
  obtain ⟨e31, lh, lp, lf, la⟩ := hopOf_eq e3
  subst g3
  obtain ⟨⟨kon, rub⟩, g4, e4, h⟩ := bind_some h
  split at h
  · rename_i h2; omega
  obtain ⟨pes, g5, e5, h⟩ := bind_some h
  obtain ⟨fail, g6, e6, h⟩ := bind_some h
  obtain ⟨g7, g7', e7, h⟩ := bind_some h
  obtain ⟨rfl, rfl⟩ : g6 = g7 ∧ g6 = g7' := by cases e7; exact ⟨rfl, rfl⟩
  -- the states
  obtain ⟨K4, K4re, K4rf, K4df, K4rub⟩ := softConsM_ops _ _ _ _ _ _ _ _ e4
  have b1 : g1.blocks = g.blocks := by rw [H.st]
  have c1 : g1.cond = g.cond := by rw [H.st]
  have o1 : g1.bo = g.bo := by rw [H.st]
  have d1 : g1.drop = false := by rw [H.st]; exact I.drop
  have b4 : g4.blocks = g.blocks := by rw [K4, b1]
  have c4 : g4.cond = g.cond := by rw [K4, c1]
  have o4 : g4.bo = g.bo := by rw [K4, o1]
  have d4 : g4.drop = false := by rw [K4, d1]
  have r4 : g.re ≤ g4.re := Nat.le_trans H.le K4re
  have hg1 : HoonMap.get g.blocks s.head = some hed := by rw [← b1]; exact hh
  have lg1 : HoonMap.get g.blocks s.last = some lb := by rw [← b1]; exact lh
  -- the facts of kind 0: `last` hops to `plain`, the old `plain`, no head there (track O49l)
  have K0 : s.kin = 0 → lt = jmp0 s.plain ∧ HoonMap.get g.blocks s.plain = some ⟨[], [callOpR s.b s.rin Option.none
      Option.none (flattenNeed s.ned) s.pro], Termin.hop (jmp0 s.out)⟩ ∧ s.head ≠ s.plain ∧
      ∀ c ∈ rest, c.2.head ≠ s.plain := fun h0 => by
    obtain ⟨lb', hlb', lfin⟩ := Flast
    have hds : ∀ c ∈ rest, c.2.head ≠ s.plain := fun c hc => (Fheads c hc).2
    rw [lg1] at hlb'; cases hlb'
    rw [lf] at lfin
    exact ⟨Termin.hop.inj lfin, Fk0 h0, Fhp, hds⟩
  have ltE : lt = jmp0 s.plain := by
    obtain ⟨lb', hlb', lfin⟩ := Flast
    rw [lg1] at hlb'; cases hlb'
    rw [lf] at lfin
    exact Termin.hop.inj lfin
  have plt : s.kin = 0 → s.plain < g.bo := fun h0 => Flab _ _ (K0 h0).2.1
  -- the `pes` part (`softPes_step`) and the fail block
  obtain ⟨c5, d5, r5, op5, o5, keep5, defs5, live5⟩ := softPes_step hk1 d4 (fun h0 => by rw [o4]; exact plt h0) e5
  obtain ⟨rfl, o6, d6, b6, c6⟩ := emit_put d5 e6
  have r6 := emit_re d5 e6
  have hd6 : g6.drop = false := by rw [d6]; exact d5
  have hreg6 : g.re ≤ g6.re := by omega
  have hcg6 : g6.cond = g.cond := by rw [c6, c5, c4]
  have old6 : ∀ k, k < g.bo → (s.kin = 0 → k ≠ s.plain) → HoonMap.get g6.blocks k = HoonMap.get g.blocks k :=
    fun k hk hp => by rw [b6, HoonMap.get_put, if_neg (by omega), keep5 k (Or.inl ⟨by omega, hp⟩), b4]
  have new6 : ∀ k b, g6.bo ≤ k → HoonMap.get g6.blocks k = some b → False := fun k b hk hb => by
    rw [b6, HoonMap.get_put, if_neg (by omega), keep5 k (Or.inr (by omega)), b4] at hb
    have := Flab _ _ hb; omega
  have hlt := Flab _ _ hg1
  have llt := Flab _ _ lg1
  have Ss := I.sese (o, s) List.mem_cons_self
  have hto : ht.there = o := by
    obtain ⟨bh, jh, hbh, efh, ejh⟩ := Ss.head
    rw [hg1] at hbh; cases hbh; rw [hf] at efh; cases efh; exact ejh
  have ho : o < g.bo := by rw [← hto]; exact Fjmp _ _ _ hg1 (by rw [hf]; simp [getJmps])
  obtain ⟨hne, hnr⟩ := Ss.hd
  -- kind 0: `plain` is not the key, not `last`, not in the region; `out` is an old label outside
  -- the region and not `last`
  have K0R : s.kin = 0 → o ≠ s.plain ∧ s.plain ≠ s.last ∧ ¬ SoftReg g.blocks o s.last s.plain ∧ s.out < g.bo ∧
      ¬ (SoftReg g.blocks o s.last s.out ∨ s.out = s.last) := fun h0 => by
    obtain ⟨-, pla, hpl, -⟩ := K0 h0
    have oP : o ≠ s.plain := fun e => by
      obtain ⟨bh, jh, hbh, efh, ejh⟩ := Ss.head
      exact hne (Ss.plain _ _ jh hbh (by rw [efh]; simp [getJmps]) (by rw [ejh, e]))
    have pL : s.plain ≠ s.last := fun e => by
      rw [e, lg1] at pla; cases pla; simp at lbody
    have pR : ¬ SoftReg g.blocks o s.last s.plain := fun r => r.ne_only (fun k b j hb hj e => Ss.plain k b j hb hj e) oP rfl
    refine ⟨oP, pL, pR, Fjmp _ _ (jmp0 s.out) pla (by simp [getJmps]), fun hin => ?_⟩
    rcases Ss.into _ _ (jmp0 s.out) pla (by simp [getJmps]) hin with r | ⟨e, -⟩
    · exact pR r
    · exact hpl e.symm
  -- `+soft-free` after `pes` and `fail` is the walk before the entry (at kind 0 it does not reach the
  -- re-emitted `plain`: only `last` jumps there)
  have hWg : ∀ w, softFreeF g6.blocks s.last (softDfn topsC) (softFuel g6.blocks) [o] [] = some w →
      softFreeF g.blocks s.last (softDfn topsC) (softFuel g.blocks) [o] [] = some w := fun w hw6 => by
    rw [softFreeF_agree (P := fun k => k < g.bo ∧ (s.kin = 0 → k ≠ s.plain)) (fun k hk => old6 k hk.1 hk.2) s.last
      (fun k b j _ kl hb hj => ⟨Fjmp k b j hb hj, fun _ e => kl (Ss.plain k b j hb hj e)⟩) _ _ _ _
      (fun i hi => by rw [List.mem_singleton] at hi; subst hi; exact ⟨ho, fun h0 => (K0R h0).1⟩)] at hw6
    have A := softFreeF_ext (fun _ _ h => h) _ _ _ (max (softFuel g.blocks) (softFuel g6.blocks)) _ _ _
      (Nat.le_max_right _ _) hw6
    have P := softPot_start g.blocks o
    rw [softFreeF_fuel g.blocks _ _ _ (max (softFuel g.blocks) (softFuel g6.blocks)) _ _ P
      (Nat.lt_of_lt_of_le P (Nat.le_max_left _ _))]
    exact A
  -- names
  generalize hA : opsC ++ softMoves topsC = A at N1 N2 N3 h
  generalize hu : unproxy g.cond = u at I
  have unpI : ∀ y, (g.re ≤ y ∨ ∃ c ∈ s :: rest.map Prod.snd, ∃ p ∈ c.req, y ∈ flattenNeed p.2) → u y = y :=
    fun y hy => by rw [← hu]; exact I.unp y hy
  have reqU : ∀ y, (∃ p ∈ s.req, y ∈ flattenNeed p.2) → u y = y := fun y hy => unpI y (Or.inr ⟨s, List.mem_cons_self, hy⟩)
  have triedReq : ∀ y, (∃ a ∈ softTriesP topsC, NMem a.2.2 y) → ∃ p ∈ s.req, y ∈ flattenNeed p.2 := by
    rintro y ⟨a, ha, hy⟩
    obtain ⟨t, ht, -, hn⟩ := softTriesP_mem ha
    exact H.sub t ht y ((mem_flatten _ _).mpr (hn y hy))
  -- the old virtual form `bl1` (with the entry)
  obtain ⟨bl1, hbl1⟩ := post_exists (vOpsL u (s :: rest.map Prod.snd)) (unpM g)
  have G1 : ∀ k, HoonMap.get bl1 k =
      (HoonMap.get g.blocks k).map (fun b => post (vOpsL u (s :: rest.map Prod.snd) k) (renBlob u b)) := fun k => by
    rw [hbl1 k, get_unpM, hu]; cases HoonMap.get g.blocks k <;> rfl
  have V1 : ∀ k, s.head ≠ k → vOpsL u (s :: rest.map Prod.snd) k = vOpsL u (rest.map Prod.snd) k := fun k hk => by
    unfold vOpsL; simp [hk]
  have V0 : ∀ k, (g.bo ≤ k ∨ k = s.last ∨ (s.kin = 0 ∧ k = s.plain)) → vOpsL u (rest.map Prod.snd) k = [] :=
      fun k hk => by
    have : (rest.map Prod.snd).filter (fun c => decide (c.head = k)) = [] := List.filter_eq_nil_iff.mpr fun c hc => by
      obtain ⟨⟨oc, c'⟩, hc', rfl⟩ := List.mem_map.mp hc
      rcases hk with hk | rfl | ⟨h0, rfl⟩
      · obtain ⟨b, j, hb, -, -⟩ := (I.sese (oc, c') (List.mem_cons_of_mem _ hc')).head
        have := Flab _ _ hb; simp only [decide_eq_true_eq] at this ⊢; omega
      · simpa using (Fheads _ hc').1
      · simpa using (K0 h0).2.2.2 _ hc'
    simp [vOpsL, this, vCels, vImms]
  have L1 : HoonMap.get bl1 s.last = some ⟨[], [], Termin.hop (renJmp u lt)⟩ := by
    rw [G1, lg1, V1 _ hne, V0 _ (Or.inr (Or.inl rfl))]; simp [post, renBlob, lp, lbody, lf, renFin]
  have H1 : HoonMap.get bl1 s.head = some (post (vOpsL u (s :: rest.map Prod.snd) s.head) (renBlob u hed)) := by
    rw [G1, hg1]; rfl
  have tomT : ∀ z, (∃ p ∈ (topsC.map fun x => (x.1, x.2.1)).reverse, z = p.2) → ∃ t ∈ topsC, z = t.2.1 := by
    rintro z ⟨p, hp', rfl⟩
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp')
    exact ⟨t, ht', rfl⟩
  -- kind 0: the old `plain` in the old virtual form; what is live at `out` but `u pro` is live at `last`
  have PL1 : s.kin = 0 → HoonMap.get bl1 s.plain = some (renBlob u ⟨[], [callOpR s.b s.rin Option.none Option.none
      (flattenNeed s.ned) s.pro], Termin.hop (jmp0 s.out)⟩) := fun h0 => by
    rw [G1, (K0 h0).2.1, V1 _ (K0 h0).2.2.1, V0 _ (Or.inr (Or.inr ⟨h0, rfl⟩))]; simp [post, renBlob]
  -- the call need's registers are live at `last`: at kind 1 asked (`SoftK1Facts.ned`), at kind 0 read
  -- by the old `plain` (track O49l)
  have nedL : ∀ z, NMem s.ned z → Live bl1 s.last (u z) := fun z hz => by
    rcases Nat.lt_or_ge s.kin 1 with h0 | h1
    · have h0 : s.kin = 0 := by omega
      refine Live.next L1 (j := renJmp u lt) (by simp [getJmps]) ?_ (by simp [blockDefs])
      rw [show (renJmp u lt).there = s.plain by rw [(K0 h0).1]; rfl]
      refine Live.here (PL1 h0) ⟨by simp [renBlob], Or.inl ?_⟩
      simp only [renBlob, List.map_cons, List.map_nil, OpsRF]
      left; rw [aliasReads_ren_callOpR]; exact List.mem_map_of_mem ((mem_flatten _ _).mpr hz)
    · -- kind 1 (track DF1): the old `plain` is the tail jump on the need's registers (`SoftEntP.jmpX`)
      have h1' : s.kin = 1 := by omega
      have V0p : vOpsL u (rest.map Prod.snd) s.plain = [] := by
        have : (rest.map Prod.snd).filter (fun c => decide (c.head = s.plain)) = [] :=
            List.filter_eq_nil_iff.mpr fun c hc => by
          obtain ⟨⟨oc, c'⟩, hc', rfl⟩ := List.mem_map.mp hc
          simpa using (Fheads _ hc').2
        simp [vOpsL, this, vCels, vImms]
      have PJ1 : HoonMap.get bl1 s.plain =
          some (renBlob u ⟨[], [], jumpOpR s.b s.rin Option.none (flattenNeed s.ned)⟩) := by
        rw [G1, Fk1 h1', V1 _ Fhp, V0p]; simp [post, renBlob]
      refine Live.next L1 (j := renJmp u lt) (by simp [getJmps]) ?_ (by simp [blockDefs])
      rw [show (renJmp u lt).there = s.plain by rw [ltE]; rfl]
      refine Live.here PJ1 ⟨by simp [renBlob], Or.inr ⟨by simp [renBlob, defsOf], ?_⟩⟩
      have hm : u z ∈ (flattenNeed s.ned).map u := List.mem_map_of_mem ((mem_flatten _ _).mpr hz)
      cases hr : s.rin <;> simpa [renBlob, renFin, jumpOpR, finRegs, hr] using hm
  have proN : ∀ y, y ≠ u s.pro → y ∉ blockDefs (renBlob u ⟨[], [callOpR s.b s.rin Option.none Option.none
      (flattenNeed s.ned) s.pro], Termin.hop (jmp0 s.out)⟩) := fun y hn hy => hn (by
    rw [blockDefs_renBlob] at hy; simpa [blockDefs, aliasDst_callOpR] using hy)
  have outPl : s.kin = 0 → ∀ y, Live bl1 s.out y → y ≠ u s.pro → Live bl1 s.plain y := fun h0 y hl hn =>
    Live.next (PL1 h0) (j := renJmp u (jmp0 s.out)) (by simp [renBlob, renFin, getJmps]) hl (proN y hn)
  have outLast : s.kin = 0 → ∀ y, Live bl1 s.out y → y ≠ u s.pro → Live bl1 s.last y := fun h0 y hl hn => by
    refine Live.next L1 (j := renJmp u lt) (by simp [getJmps]) ?_ (by simp [blockDefs])
    rw [show (renJmp u lt).there = s.plain by rw [(K0 h0).1]; rfl]
    exact outPl h0 y hl hn
  -- the new virtual forms of both branches: the blocks `bs8` after the tries, the head's new ops
  -- `Z` after the cut and its end `HF`, `last`'s end `LF`
  have BL2 : ∀ (bs8 : Map Blob) (Z : List Pole) (HF LF : Termin) (bl2 : Map Blob),
      (∀ k, k < g6.bo → HoonMap.get bs8 k = HoonMap.get g6.blocks k) →
      (∀ k, HoonMap.get bl2 k = (HoonMap.get (HoonMap.put (HoonMap.put bs8 s.head ⟨[], (hed.body ++ A) ++ Z, HF⟩)
        s.last ⟨[], [], LF⟩) k).map (fun b => post (vOpsL u (rest.map Prod.snd) k) (renBlob u b))) →
      (∀ k, k < g.bo → ¬ (k = s.head ∨ (s.kin = 0 ∧ k = s.plain)) → k ≠ s.last →
        HoonMap.get bl2 k = HoonMap.get bl1 k) ∧
      (∀ k b (j : Jmp), k < g.bo → ¬ (k = s.head ∨ (s.kin = 0 ∧ k = s.plain)) → k ≠ s.last →
        HoonMap.get bl2 k = some b → j ∈ getJmps b.fin →
        ∃ (b0 : Blob) (j0 : Jmp), HoonMap.get g.blocks k = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = j.there) ∧
      (∀ k, g6.bo ≤ k → HoonMap.get bl2 k = (HoonMap.get bs8 k).map (renBlob u)) ∧
      HoonMap.get bl2 g5.bo = some (renBlob u ⟨[], kon, Termin.hop (jmp0 pes)⟩) ∧
      (∀ k, (g4.bo ≤ k ∧ k < g5.bo) ∨ (s.kin = 0 ∧ k = s.plain) →
        HoonMap.get bl2 k = (HoonMap.get g5.blocks k).map (renBlob u)) ∧
      HoonMap.get bl2 s.head =
        some (post (vOpsL u (rest.map Prod.snd) s.head) (renBlob u ⟨[], (hed.body ++ A) ++ Z, HF⟩)) ∧
      HoonMap.get bl2 s.last = some (renBlob u ⟨[], [], LF⟩) := by
    intro bs8 Z HF LF bl2 B1 G2
    have NS : ∀ k, ¬ (k = s.head ∨ (s.kin = 0 ∧ k = s.plain)) → k ≠ s.head ∧ (s.kin = 0 → k ≠ s.plain) :=
      fun k h => ⟨fun e => h (Or.inl e), fun h0 e => h (Or.inr ⟨h0, e⟩)⟩
    refine ⟨fun k hk kS kl => ?_, fun k b j hk kS kl hb hj => ?_, fun k hk => ?_, ?_, fun k hk => ?_, ?_, ?_⟩
    · obtain ⟨kh, kp⟩ := NS k kS
      rw [G2, G1, HoonMap.get_put, if_neg kl, HoonMap.get_put, if_neg kh, B1 k (by omega), old6 k hk kp,
        V1 k (Ne.symm kh)]
    · obtain ⟨kh, kp⟩ := NS k kS
      rw [G2, HoonMap.get_put, if_neg kl, HoonMap.get_put, if_neg kh, B1 k (by omega), old6 k hk kp] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [post, renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      exact ⟨b0, j0, hb0, hj0, rfl⟩
    · rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), V0 k (Or.inl (by omega))]
      cases HoonMap.get bs8 k <;> simp [post, renBlob]
    · rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), B1 _ (by omega), b6,
        HoonMap.get_put, if_pos rfl, V0 _ (Or.inl (by omega))]
      simp [post, renBlob]
    · have kl : k ≠ s.last := by
        rcases hk with hk | ⟨h0, rfl⟩
        · omega
        · exact (K0R h0).2.1
      have kh : k ≠ s.head := by
        rcases hk with hk | ⟨h0, rfl⟩
        · omega
        · exact (K0 h0).2.2.1.symm
      have k6 : k < g5.bo := by
        rcases hk with hk | ⟨h0, rfl⟩
        · omega
        · have := plt h0; omega
      rw [G2, HoonMap.get_put, if_neg kl, HoonMap.get_put, if_neg kh, B1 k (by omega), b6, HoonMap.get_put,
        if_neg (by omega), V0 k (by rcases hk with hk | hk; exact Or.inl (by omega); exact Or.inr (Or.inr hk))]
      cases HoonMap.get g5.blocks k <;> simp [post, renBlob]
    · rw [G2, HoonMap.get_put, if_neg hne, HoonMap.get_put, if_pos rfl]; rfl
    · rw [G2, HoonMap.get_put, if_pos rfl, V0 _ (Or.inr (Or.inl rfl))]; simp [post, renBlob]
  -- the fail block: the call need's registers (live at `last` before) or tops sources
  have failC : ∀ bl2 : Map Blob, HoonMap.get bl2 g5.bo = some (renBlob u ⟨[], kon, Termin.hop (jmp0 pes)⟩) →
      (∀ k, (g4.bo ≤ k ∧ k < g5.bo) ∨ (s.kin = 0 ∧ k = s.plain) →
        HoonMap.get bl2 k = (HoonMap.get g5.blocks k).map (renBlob u)) →
      ∀ d1 y, LiveD bl2 d1 g5.bo y → ((Live bl1 s.last y ∨ ∃ t ∈ topsC, y = u t.2.1) ∧
        ∃ z, (OpsRF kon z ∨ z = rub) ∧ y = u z) ∨ (s.kin = 0 ∧ ∃ d' < d1, LiveD bl2 d' s.out y ∧ y ≠ u s.pro) := by
    intro bl2 FA2 PB d1 y hl1
    cases hl1 with
    | here hb hr =>
      left
      rw [FA2] at hb; cases hb
      obtain ⟨-, hr | ⟨-, hr⟩⟩ := hr
      · obtain ⟨z, rfl, hz⟩ := opsRF_ren_back kon hr
        refine ⟨?_, z, Or.inl hz, rfl⟩
        rcases K4rf z hz with hn | hp'
        · exact Or.inl (nedL z hn)
        · obtain ⟨t, ht', rfl⟩ := tomT z hp'; exact Or.inr ⟨t, ht', rfl⟩
      · simp [renBlob, renFin, renJmp, jmp0, finRegs, jmpRegs] at hr
    | @next d2 _ b j _ hb hj hl2 hd =>
      rw [FA2] at hb; cases hb
      simp only [renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
      rcases (live5 u bl2 (fun y hy => unpI y (Or.inl (by omega))) PB).1 d2 y hl2 with rfl | ⟨h0, d', hd', h1, h2⟩
      · left
        refine ⟨?_, rub, Or.inr rfl, rfl⟩
        rcases K4rub with hl' | hn | hdf
        · obtain ⟨t, ht', e⟩ := tomT _ ⟨_, mem_of_lookup hl', rfl⟩; simp only at e; exact Or.inr ⟨t, ht', by rw [e]⟩
        · exact Or.inl (nedL _ (nmem_of_nroot hn))
        · exact absurd (by rw [blockDefs_renBlob]; exact List.mem_map_of_mem (mem_blockDefs.mpr (Or.inr hdf))) hd
      · exact Or.inr ⟨h0, d', by omega, h1, h2⟩
  -- the head: its new block reads what the old virtual one reads; what it passes on is read there
  have rdS : ∀ p ∈ s.req, u p.1 ∉ defsOf (hed.body.map (renPole u)) → Live bl1 s.head (u p.1) := fun p hp' hn =>
    Live.here H1 ⟨by simp [post, renBlob, hp], Or.inl (by
      simp only [post, renBlob]
      exact opsRF_append.mpr (Or.inr ⟨hn, opsRF_vOpsL.mpr ⟨s, List.mem_cons_self, rfl, p, hp', rfl⟩⟩))⟩
  have headC : ∀ (Z : List Pole) (HF : Termin) y, (∀ y, ¬ OpsRF (Z.map (renPole u)) y) → finRegs HF = [] →
      BlockRF (post (vOpsL u (rest.map Prod.snd) s.head) (renBlob u ⟨[], (hed.body ++ A) ++ Z, HF⟩)) y →
      Live bl1 s.head y := by
    intro Z HF y hZ hF hr
    refine Live.here H1 ⟨by simp [post, renBlob, hp], ?_⟩
    obtain ⟨-, hr | ⟨-, hr⟩⟩ := hr
    · left
      simp only [post, renBlob, List.map_append, List.append_assoc] at hr ⊢
      rcases opsRF_append.mp hr with hr | ⟨n1, hr⟩
      · exact opsRF_append.mpr (Or.inl hr)
      · refine opsRF_append.mpr (Or.inr ⟨n1, ?_⟩)
        rcases opsRF_append.mp hr with hr | ⟨-, hr⟩
        · obtain ⟨z, rfl, hz⟩ := opsRF_ren_back A hr
          obtain ⟨p, hp', rfl⟩ := N1 z hz
          exact opsRF_vOpsL.mpr ⟨s, List.mem_cons_self, rfl, p, hp', rfl⟩
        · rcases opsRF_append.mp hr with hr | ⟨-, hr⟩
          · exact absurd hr (hZ y)
          · obtain ⟨c, hc, ch, p, hp', rfl⟩ := opsRF_vOpsL.mp hr
            exact opsRF_vOpsL.mpr ⟨c, List.mem_cons_of_mem _ hc, ch, p, hp', rfl⟩
    · simp [post, renBlob, finRegs_renFin, hF] at hr
  have headO : ∀ (Z : List Pole) (HF : Termin) y,
      y ∉ blockDefs (post (vOpsL u (rest.map Prod.snd) s.head) (renBlob u ⟨[], (hed.body ++ A) ++ Z, HF⟩)) →
      ((Live bl1 o y ∧ ∀ a ∈ softTriesP topsC, ¬ NMem a.2.2 y) ∨ ∃ t ∈ topsC, y = u t.2.1) →
      Live bl1 s.head y := by
    intro Z HF y hd hy
    have nd2 : ∀ z, (z ∈ defsOf ((hed.body ++ A).map (renPole u)) ∨
        z ∈ defsOf (vOpsL u (rest.map Prod.snd) s.head)) → z ≠ y := by
      intro z hz e; apply hd; rw [← e, mem_blockDefs]; right
      simp only [post, renBlob, List.map_append, defsOf_append, List.mem_append] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl (Or.inl hz)
      · exact Or.inr hz
    have hedD : ∀ z, z ∈ defsOf (hed.body.map (renPole u)) → z ≠ y := fun z hz =>
      nd2 z (Or.inl (by rw [List.map_append, defsOf_append]; exact List.mem_append_left _ hz))
    rcases hy with ⟨A1, hN⟩ | ⟨t, ht', rfl⟩
    · by_cases hy1 : y ∈ blockDefs (post (vOpsL u (s :: rest.map Prod.snd) s.head) (renBlob u hed))
      · rw [mem_blockDefs] at hy1
        rcases hy1 with hy1 | hy1
        · simp [post, renBlob, hp] at hy1
        simp only [post, renBlob, defsOf_append, List.mem_append] at hy1
        rcases hy1 with hy1 | hy1
        · exact absurd rfl (hedD y hy1)
        obtain ⟨c, hc, ch, p, hp', z, hz, rfl⟩ := mem_defsOf_vOpsL.mp hy1
        rcases List.mem_cons.mp hc with rfl | hc
        · have uz := reqU z ⟨p, hp', hz⟩
          rcases N2 z ⟨p, hp', hz⟩ with hz2 | ⟨p', hp2, rfl⟩ | ⟨t, ht', hz2⟩
          · exact absurd rfl (nd2 _ (Or.inl (by
              rw [defsOf_ren]; exact List.mem_map_of_mem (by rw [defsOf_append]; exact List.mem_append_right _ hz2))))
          · exact rdS p' hp2 (fun h => hedD _ h rfl)
          · exact absurd ((mem_flatten _ _).mp hz2) (by rw [← uz]; exact hN t ht')
        · exact absurd rfl (nd2 _ (Or.inr (mem_defsOf_vOpsL.mpr ⟨c, hc, ch, p, hp', z, hz, rfl⟩)))
      · exact Live.next H1 (j := renJmp u ht) (by simp [post, renBlob, hf, renFin, getJmps])
          (by show Live bl1 ht.there y; rw [hto]; exact A1) hy1
    · rcases H.src t ht' with ⟨p, hp', e⟩ | hd2
      · rw [e]; exact rdS p hp' (fun h => hedD _ h (by rw [e]))
      · exact absurd rfl (nd2 _ (Or.inl (by
          rw [defsOf_ren]; exact List.mem_map_of_mem (by
            rw [defsOf_append, ← hA, defsOf_append]; exact List.mem_append_right _ (List.mem_append_left _ hd2)))))
  -- the definitions of the new blocks: old ones, req registers, fresh
  have DFc : ∀ (bs8 : Map Blob) (Z : List Pole) (HF LF : Termin),
      (∀ k, k < g6.bo → HoonMap.get bs8 k = HoonMap.get g6.blocks k) →
      (∀ k b z, g6.bo ≤ k → HoonMap.get bs8 k = some b → z ∈ blockDefs b →
        (∃ p ∈ s.req, z ∈ flattenNeed p.2) ∨ g.re ≤ z) → (∀ z ∈ defsOf Z, g.re ≤ z) →
      ∀ k b z, HoonMap.get (HoonMap.put (HoonMap.put bs8 s.head ⟨[], (hed.body ++ A) ++ Z, HF⟩)
        s.last ⟨[], [], LF⟩) k = some b → z ∈ blockDefs b →
        (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ z ∈ blockDefs b0) ∨ (∃ p ∈ s.req, z ∈ flattenNeed p.2) ∨
          g.re ≤ z := by
    intro bs8 Z HF LF B1 B2 hZ k b z hb hz
    have pesD : ∀ k b, ((g4.bo ≤ k ∧ k < g5.bo) ∨ (s.kin = 0 ∧ k = s.plain)) → HoonMap.get g5.blocks k = some b →
        z ∈ blockDefs b → (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ z ∈ blockDefs b0) ∨
          (∃ p ∈ s.req, z ∈ flattenNeed p.2) ∨ g.re ≤ z := fun k b hk hb hz => by
      rcases defs5 k b z hk hb hz with ⟨h0, rfl⟩ | hf
      · exact Or.inl ⟨s.plain, _, (K0 h0).2.1, by simp [blockDefs, aliasDst_callOpR]⟩
      · exact Or.inr (Or.inr (by omega))
    rw [HoonMap.get_put] at hb
    by_cases kl : k = s.last
    · rw [if_pos kl] at hb; cases hb; simp [blockDefs] at hz
    rw [if_neg kl, HoonMap.get_put] at hb
    by_cases kh : k = s.head
    · rw [if_pos kh] at hb; cases hb
      rw [mem_blockDefs] at hz
      rcases hz with hz | hz
      · simp at hz
      simp only [defsOf_append, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · exact Or.inl ⟨k, hed, by rw [kh]; exact hg1, mem_blockDefs.mpr (Or.inr hz)⟩
      · rcases N3 z hz with hn | ⟨h1, -⟩
        · exact Or.inr (Or.inl hn)
        · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inr (hZ z hz))
    rw [if_neg kh] at hb
    by_cases kp : s.kin = 0 ∧ k = s.plain
    · obtain ⟨h0, rfl⟩ := kp
      have := plt h0
      rw [B1 _ (by omega), b6, HoonMap.get_put, if_neg (by omega)] at hb
      exact pesD _ b (Or.inr ⟨h0, rfl⟩) hb hz
    by_cases ko : k < g.bo
    · rw [B1 k (by omega), old6 k ko (fun h0 e => kp ⟨h0, e⟩)] at hb; exact Or.inl ⟨k, b, hb, hz⟩
    by_cases kc : k < g6.bo
    · rw [B1 k kc, b6, HoonMap.get_put] at hb
      by_cases kf : k = g5.bo
      · rw [if_pos kf] at hb; cases hb
        rw [mem_blockDefs] at hz
        rcases hz with hz | hz
        · simp at hz
        · exact Or.inr (Or.inr (Nat.le_trans H.le (K4df z hz).1))
      · rw [if_neg kf] at hb
        exact pesD k b (Or.inl ⟨by omega, by omega⟩) hb hz
    · exact Or.inr (B2 k b z (by omega) hb hz)
  have hin_o : SoftReg g.blocks o s.last o ∨ o = s.last := by
    by_cases e : o = s.last
    · exact Or.inr e
    · exact Or.inl (SoftReg.key e)
  -- kind 0: the re-emitted `plain` (a special label of the claim) reads what the old one reads
  have plainC : ∀ (X Q : Nat → Prop) (bl2 : Map Blob), (∀ k, (g4.bo ≤ k ∧ k < g5.bo) ∨ (s.kin = 0 ∧ k = s.plain) →
      HoonMap.get bl2 k = (HoonMap.get g5.blocks k).map (renBlob u)) →
      ∀ D y, (∀ d < D, ∀ k y, LiveD bl2 d k y → k < g.bo → SoftClaim g.blocks bl1 o s.last X Q k y) →
      s.kin = 0 → LiveD bl2 D s.plain y → Live bl1 s.plain y := by
    intro X Q bl2 PB D y ih h0 hl
    obtain ⟨-, -, -, oL, oN⟩ := K0R h0
    rcases (live5 u bl2 (fun y hy => unpI y (Or.inl (by omega))) PB).2 h0 D y hl with ⟨z, hz, rfl⟩ | ⟨d', hd', h1, h2⟩
    · refine Live.here (PL1 h0) ⟨by simp [renBlob], Or.inl ?_⟩
      simp only [renBlob, List.map_cons, List.map_nil, OpsRF]
      left; rw [aliasReads_ren_callOpR]; exact List.mem_map_of_mem hz
    · exact outPl h0 y ((ih d' hd' s.out y h1 oL).1 oN) h2
  have spR : ∀ k, (k = s.head ∨ (s.kin = 0 ∧ k = s.plain)) → ¬ (SoftReg g.blocks o s.last k ∨ k = s.last) := by
    rintro k (rfl | ⟨h0, rfl⟩)
    · exact fun h => h.elim hnr hne
    · exact fun h => h.elim (K0R h0).2.2.1 (K0R h0).2.1
  -- the branch of `+soft-free`
  generalize hw : softFreeF g6.blocks s.last _ (softFuel g6.blocks) [o] [] = w at h
  rcases w with _ | _ | _
  · cases h
  · ---- `+soft-free` fails: the tries before the key, with a flag (track O49k)
    dsimp only at h
    obtain ⟨fF, g8, e8, h⟩ := bind_some h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    unfold softFlag at e8
    obtain ⟨f0, g7a, e7a, e8⟩ := bind_some e8
    obtain ⟨fla, g7b, e7b, e8⟩ := bind_some e8
    obtain ⟨⟨first, f⟩, g7c, e7c, e8⟩ := bind_some e8
    obtain ⟨u1, g7d, e7d, e8⟩ := bind_some e8
    obtain ⟨u2, g7e, e7e, e8⟩ := bind_some e8
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e8
    obtain ⟨-, rfl⟩ := e8
    rw [re_apply] at e7a; simp only [Option.some.injEq, Prod.mk.injEq] at e7a; obtain ⟨rfl, rfl⟩ := e7a
    rw [reN_eq] at e7b; simp only [Option.some.injEq, Prod.mk.injEq] at e7b; obtain ⟨rfl, rfl⟩ := e7b
    have hlen : (List.range' (g6.re + 1) (softTriesP topsC).length).reverse.length =
        (softTriesP topsC).reverse.length := by simp
    obtain ⟨Lc, L1', L2', L3', L4', Lx, LD, LL⟩ := softFlagLoop_live g6.re (softTriesP topsC).reverse _ ht.there _ g7c
      (first, f) hlen (by exact hd6) e7c
    have d7 : g7c.drop = false := by rw [L3']; exact hd6
    simp only [emir, d7, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e7d
    obtain ⟨-, rfl⟩ := e7d
    simp only [emir, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e7e
    obtain ⟨-, rfl⟩ := e7e
    have hcg : g7c.cond = g.cond := by rw [Lc]; exact hcg6
    have uG : unproxy g7c.cond = u := by rw [hcg, hu]
    have flaF : ∀ y ∈ (List.range' (g6.re + 1) (softTriesP topsC).length).reverse, g6.re + 1 ≤ y := by
      intro y hy; simp only [List.mem_reverse, List.mem_range'] at hy; omega
    have uR : ∀ y, g.re ≤ y → u y = y := fun y hy => unpI y (Or.inl hy)
    have fF : g.re ≤ f := by
      rcases Lx with e | e
      · simp only at e; omega
      · have := flaF _ e; omega
    have huL : ∀ y, ((∃ a ∈ (softTriesP topsC).reverse, NMem a.2.2 y) ∨
        y ∈ (List.range' (g6.re + 1) (softTriesP topsC).length).reverse ∨ y = g6.re ∨ g6.re + 1 + (softTriesP topsC).length ≤ y) →
        u y = y := by
      rintro y (⟨a, ha, hn⟩ | hy | rfl | hy)
      · exact unpI y (Or.inr ⟨s, List.mem_cons_self, triedReq y ⟨a, List.mem_reverse.mp ha, hn⟩⟩)
      · exact uR y (by have := flaF y hy; omega)
      · exact uR _ hreg6
      · exact uR y (by omega)
    refine softInv_of_step I rfl hcg (by show g.re ≤ g7c.re; simp only at L4'; omega)
      (DFc g7c.blocks [Pole.imm (Nock.A 0) g6.re] (Termin.hop (jmp0 first)) (Termin.brz f lt (jmp0 g5.bo))
        (fun k hk => L1' k (Or.inl hk))
        (fun k b z hk hb hz => by
          by_cases kc : k < g7c.bo
          · rcases LD k b hk kc hb z hz with ⟨a, ha, hn⟩ | hy | hy
            · exact Or.inl (triedReq z ⟨a, List.mem_reverse.mp ha, hn⟩)
            · exact Or.inr (by have := flaF z hy; omega)
            · exact Or.inr (by simp only at hy; omega)
          · rw [L1' k (Or.inr (by omega))] at hb; exact (new6 k b hk hb).elim)
        (by simp [defsOf, aliasDst]; omega))
      (fun bl2 hbl2 r hl => ?_) Fsese
    rw [hu] at hbl2
    obtain ⟨EQ, JB, MC, FA2, PB, H2, L2⟩ := BL2 g7c.blocks [Pole.imm (Nock.A 0) g6.re] (Termin.hop (jmp0 first))
      (Termin.brz f lt (jmp0 g5.bo)) bl2 (fun k hk => L1' k (Or.inl hk)) (fun k => by
        rw [hbl2 k, get_unpM]; show Option.map _ (Option.map (renBlob (unproxy g7c.cond)) _) = _
        rw [uG, Option.map_map]; rfl)
    have f0D : ∀ HF, g6.re ∈ blockDefs (post (vOpsL u (rest.map Prod.snd) s.head)
        (renBlob u ⟨[], (hed.body ++ A) ++ [Pole.imm (Nock.A 0) g6.re], HF⟩)) := fun HF => by
      rw [mem_blockDefs]; right
      simp [post, renBlob, renPole, defsOf, aliasDst, uR _ hreg6]
    have claim := softClaim_of (bs := g.blocks) (bl1 := bl1) (bl2 := bl2) (o := o) (las := s.last)
      (hd := s.head) (bo := g.bo) (Sp := fun k => k = s.head ∨ (s.kin = 0 ∧ k = s.plain)) (X := fun y => (∃ t ∈ topsC, y = u t.2.1) ∨ y = f) (Q := fun _ => True)
      EQ JB Fjmp Ss.into (Or.inl rfl) spR (fun _ _ _ _ _ _ _ => trivial)
      (fun k hk D y ih hL => by
        rcases hk.symm with ⟨h0, rfl⟩ | rfl
        · exact plainC _ _ bl2 PB D y ih h0 hL
        cases hL with
        | here hb hr =>
          rw [H2] at hb; cases hb
          exact headC _ _ y (fun y => not_opsRF_of_reads _ (by simp [renPole, aliasReads, aliasDst, Opt.poleRegs]) y)
            (by simp [finRegs, jmpRegs, jmp0]) hr
        | @next d0 _ b j _ hb hj hl hd =>
          rw [H2] at hb; cases hb
          simp only [post, renBlob, renFin, getJmps, List.mem_singleton] at hj; subst hj
          rcases LL u bl2 (fun k y => ∃ d', d' < d0 + 1 ∧ LiveD bl2 d' k y) (liveInv_depth bl2 (d0 + 1)) huL
              (fun k k1 _ => MC k k1) y ⟨d0, by omega, hl⟩ with ⟨a, ha, e⟩ | e | ⟨⟨d1, hd1, hl1⟩, hN, hF⟩
          · obtain ⟨t, ht', et, -⟩ := softTriesP_mem (List.mem_reverse.mp ha)
            subst e; rw [← et]; rw [← et] at hd
            exact headO _ _ _ hd (Or.inr ⟨t, ht', rfl⟩)
          · subst e; exact absurd (f0D _) hd
          · obtain ⟨-, A2⟩ := ih d1 (by omega) o y (by rw [← hto]; exact hl1) ho
            rcases (A2 hin_o).1 with A3 | ⟨t, ht', rfl⟩ | ef
            · exact headO _ _ y hd (Or.inl ⟨A3, fun a ha => hN a (List.mem_reverse.mpr ha)⟩)
            · exact headO _ _ _ hd (Or.inr ⟨t, ht', rfl⟩)
            · subst ef
              rcases Lx with e0 | e0
              · simp only at e0; subst e0; exact absurd (f0D _) hd
              · exact absurd e0 hF)
      (fun D y ih hL => by
        refine ⟨?_, trivial⟩
        cases hL with
        | here hb hr =>
          rw [L2] at hb; cases hb
          obtain ⟨-, hr | ⟨-, hr⟩⟩ := hr
          · simp [renBlob, OpsRF] at hr
          · simp only [renBlob, renFin, finRegs, List.mem_cons, List.mem_append] at hr
            rcases hr with hr | hr | hr
            · exact Or.inr (Or.inr (by rw [hr, uR f fF]))
            · simp [renJmp, jmpRegs, la] at hr
            · simp [renJmp, jmpRegs, jmp0] at hr
        | @next d0 _ b j _ hb hj hl hd =>
          rw [L2] at hb; cases hb
          simp only [renBlob, renFin, getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          · obtain ⟨A1, A2⟩ := ih d0 (by omega) lt.there y hl (Fjmp _ _ _ lg1 (by rw [lf]; simp [getJmps]))
            have hlv : Live bl1 lt.there y ∨ ((∃ t ∈ topsC, y = u t.2.1) ∨ y = f) := by
              by_cases hin : SoftReg g.blocks o s.last lt.there ∨ lt.there = s.last
              · exact (A2 hin).1
              · exact Or.inl (A1 hin)
            exact hlv.imp_left fun hl' => Live.next L1 (j := renJmp u lt) (by simp [getJmps]) hl'
              (by simp [blockDefs])
          · rcases failC bl2 FA2 PB d0 y hl with ⟨C1, -⟩ | ⟨h0, d', hd', h1, h2⟩
            · exact C1.imp_right Or.inl
            · obtain ⟨-, -, -, oL, oN⟩ := K0R h0
              exact Or.inl (outLast h0 y ((ih d' (by omega) s.out y h1 oL).1 oN) h2))
    obtain ⟨d, hD⟩ := live_depth hl
    obtain ⟨n1, n2, -⟩ := Ss.ent
    exact ⟨bl1, by rw [hu]; exact hbl1, (claim d e r hD Fent).1 (fun h => h.elim n1 n2)⟩
  · ---- `+soft-free` holds: the tries after `last` (track O49j)
    have hW := hWg true hw
    obtain ⟨Fgaps, Fsrc, Fkon, Fout⟩ := F.gaps opsC topsC g1 e1 hW
    rw [hu] at Fgaps Fsrc Fkon Fout
    dsimp only at h
    obtain ⟨first, g8, e8, h⟩ := bind_some h
    obtain ⟨u9, g9, e9, h⟩ := bind_some h
    have e8' : ((softTriesP topsC).foldlM (fun nxt (a : Nat × Nat × Need) => monoTryCall a.2.2 nxt a.2.1 g5.bo)
        lt.there : CM Map Nat) g6 = some (first, g8) := e8
    obtain ⟨Fc, F1, F2, F3, ⟨Fre, FN⟩, FL⟩ :=
      tryFold_live (fun a : Nat × Nat × Need => a.2.1) (fun a => a.2.2) g5.bo _ _ g6 g8 first hd6 e8'
    have d8 : g8.drop = false := by rw [F3]; exact hd6
    simp only [emir, d8, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e9
    obtain ⟨-, rfl⟩ := e9
    simp only [emir, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hcg : g8.cond = g.cond := by rw [Fc]; exact hcg6
    have uG : unproxy g8.cond = u := by rw [hcg, hu]
    obtain ⟨bl0, hbl0⟩ := post_exists (vOpsL u (rest.map Prod.snd)) (unpM g)
    have G0 : ∀ k, HoonMap.get bl0 k =
        (HoonMap.get g.blocks k).map (fun b => post (vOpsL u (rest.map Prod.snd) k) (renBlob u b)) := fun k => by
      rw [hbl0 k, get_unpM, hu]; cases HoonMap.get g.blocks k <;> rfl
    have R0 := softRegion_free hW Fgaps G0
    refine softInv_of_step I rfl hcg (by show g.re ≤ g8.re; omega)
      (fun k b z hb hz => DFc g8.blocks [] hed.fin (Termin.hop (jmp0 first)) (fun k hk => F1 k (Or.inl hk))
        (fun k b z hk hb hz => by
          by_cases k8 : k < g8.bo
          · obtain ⟨-, Bd⟩ := FN k b hk k8 hb
            rcases Bd z hz with ⟨a, ha, hn⟩ | h6
            · exact Or.inl (triedReq z ⟨a, ha, hn⟩)
            · exact Or.inr (by omega)
          · rw [F1 k (Or.inr (by omega))] at hb; exact (new6 k b hk hb).elim)
        (by simp [defsOf]) k b z (by rw [List.append_nil]; exact hb) hz)
      (fun bl2 hbl2 r hl => ?_) Fsese
    rw [hu] at hbl2
    obtain ⟨EQ, JB, MC, FA2, PB, H2, L2⟩ := BL2 g8.blocks [] hed.fin (Termin.hop (jmp0 first)) bl2
      (fun k hk => F1 k (Or.inl hk)) (fun k => by
        rw [List.append_nil, hbl2 k, get_unpM]; show Option.map _ (Option.map (renBlob (unproxy g8.cond)) _) = _
        rw [uG, Option.map_map]; rfl)
    have claim := softClaim_of (bs := g.blocks) (bl1 := bl1) (bl2 := bl2) (o := o) (las := s.last)
      (hd := s.head) (bo := g.bo) (Sp := fun k => k = s.head ∨ (s.kin = 0 ∧ k = s.plain)) (X := fun y => ∃ t ∈ topsC, y = u t.2.1) (Q := fun y => y ∉ softDfn topsC)
      EQ JB Fjmp Ss.into (Or.inl rfl) spR
      (fun k b y hreg hk hb hr hy => by
        have kh : k ≠ s.head := fun e => hnr (e ▸ hreg)
        have kl : k ≠ s.last := hreg.ne_las
        have E0 : HoonMap.get bl0 k = some b := by
          rw [← hb, EQ k hk (fun h => h.elim kh fun ⟨h0, e⟩ => (K0R h0).2.2.1 (e ▸ hreg)) kl, G1, G0, V1 k (Ne.symm kh)]
        exact R0 k (Or.inr hreg) y hy (LiveK.here E0 hr (fun h => kl h.1)))
      (fun k hk D y ih hL => by
        rcases hk.symm with ⟨h0, rfl⟩ | rfl
        · exact plainC _ _ bl2 PB D y ih h0 hL
        cases hL with
        | here hb hr =>
          rw [H2] at hb; cases hb
          exact headC _ _ y (fun y => by simp [OpsRF]) (by rw [hf]; simp [finRegs, jmpRegs, ha]) hr
        | @next d0 _ b j _ hb hj hl hd =>
          rw [H2] at hb; cases hb
          simp only [post, renBlob, hf, renFin, getJmps, List.mem_singleton] at hj; subst hj
          obtain ⟨-, A2⟩ := ih d0 (by omega) o y (by rw [← hto]; exact hl) ho
          obtain ⟨A3, A4⟩ := A2 hin_o
          exact headO _ _ y hd (A3.imp_left fun h => ⟨h, fun a ha hm => A4 (mem_softDfn.mpr ⟨a, ha, hm⟩)⟩))
      (fun D y ih hL => by
        cases hL with
        | here hb hr =>
          rw [L2] at hb; cases hb
          simp [BlockRF, renBlob, renFin, renJmp, finRegs, jmpRegs, jmp0, OpsRF] at hr
        | @next d0 _ b j _ hb hj hl hd =>
          rw [L2] at hb; cases hb
          simp only [renBlob, renFin, renJmp, jmp0, getJmps, List.mem_singleton] at hj; subst hj
          have FLv := FL u bl2 (fun k y => ∃ d', d' < d0 + 1 ∧ LiveD bl2 d' k y) (liveInv_depth bl2 (d0 + 1))
            (fun y hy => unpI y (hy.elim (fun ⟨a, ha, hn⟩ => Or.inr ⟨s, List.mem_cons_self, triedReq y ⟨a, ha, hn⟩⟩)
              (fun h => Or.inl (by omega)))) (fun k k1 _ => MC k k1) y ⟨d0, by omega, hl⟩
          rcases FLv with ⟨a, ha, e⟩ | ⟨d1, hd1, hl1⟩ | ⟨⟨d1, hd1, hl1⟩, hn⟩
          · obtain ⟨t, ht', et, -⟩ := softTriesP_mem ha
            refine ⟨Or.inr ⟨t, ht', by rw [e, et]⟩, ?_⟩
            have := Fsrc t ht'; rw [e, ← et]; exact this
          · rcases failC bl2 FA2 PB d1 y hl1 with ⟨C1, z, hz, rfl⟩ | ⟨h0, d', hd', h1, h2⟩
            · exact ⟨C1, Fkon kon rub g4 e4 z hz⟩
            · obtain ⟨-, -, -, oL, oN⟩ := K0R h0
              have hlo := (ih d' (by omega) s.out y h1 oL).1 oN
              exact ⟨Or.inl (outLast h0 y hlo h2), Fout h0 bl1 hbl1 y hlo h2⟩
          · obtain ⟨A1, A2⟩ := ih d1 (by omega) lt.there y hl1 (Fjmp _ _ _ lg1 (by rw [lf]; simp [getJmps]))
            have hlv : Live bl1 lt.there y ∨ ∃ t ∈ topsC, y = u t.2.1 := by
              by_cases hin : SoftReg g.blocks o s.last lt.there ∨ lt.there = s.last
              · exact (A2 hin).1
              · exact Or.inl (A1 hin)
            refine ⟨hlv.imp_left fun hl' => Live.next L1 (j := renJmp u lt) (by simp [getJmps]) hl'
              (by simp [blockDefs]), fun hy => ?_⟩
            obtain ⟨a, ha, hm⟩ := mem_softDfn.mp hy
            exact hn a ha hm)
    obtain ⟨d, hD⟩ := live_depth hl
    obtain ⟨n1, n2, -⟩ := Ss.ent
    exact ⟨bl1, by rw [hu]; exact hbl1, (claim d e r hD Fent).1 (fun h => h.elim n1 n2)⟩
/-- **An entry with tries that `+soft-emit` answers has kind at most 2** (track O49l): `pes` crashes at
any other kind.  So the entries with tries that are not `SoftK1` are those of kind 2 (`%mean`), the
first part of `DFStages.softTry`. -/
theorem softEmit_kin {o : Nat} {s : SoftCall} {g g' : Comp.Gen Map} {x : Unit}
    (h : (softEmit o s : CM Map Unit) g = some (x, g')) (hT : SoftTries s g) : s.kin ≤ 2 := by
  obtain ⟨opsC, topsC, g1, e1, hT⟩ := hT
  refine Nat.le_of_not_lt fun hk => ?_
  unfold softEmit at h
  split at h
  · rename_i hr; rw [hr] at e1
    simp only [softCutsM, pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨⟨-, rfl⟩, -⟩ := e1; exact hT rfl
  obtain ⟨⟨opsC', topsC'⟩, g1', e1', h⟩ := bind_some h
  rw [e1] at e1'
  simp only [Option.some.injEq, Prod.mk.injEq] at e1'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e1'
  obtain ⟨⟨hed, ht⟩, g2, e2, h⟩ := bind_some h
  dsimp only at h
  split at h
  · rename_i hn; exact hT hn
  obtain ⟨⟨lb, lt⟩, g3, e3, h⟩ := bind_some h
  obtain ⟨⟨kon, rub⟩, g4, e4, h⟩ := bind_some h
  split at h
  · rename_i h2; omega
  obtain ⟨pes, g5, e5, h⟩ := bind_some h
  rw [if_neg (by omega), if_neg (by omega)] at e5
  cases e5

#check @softEmit_kin
#check @softFreeF_ext
#check @hopOf_body
#check @softTriesP_mem
#check @mem_softDfn
#check @softInv_k1
#check @softPes_step
#check @SoftReg.ne_las
#check @SoftReg.ne_only
#check @aliasReads_ren_callOpR
#check @mem_aliasReads_callOpR_pes

end K1

end Raw
end SkaModel
end Formalization
