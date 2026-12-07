import lemmas.Ska.DefFirstRunFlag
import lemmas.Ska.DefFirstRunPes

/-!
# The entries of `+soft-done` of kind 1 with tries (track O49j; track O49k: both branches)

At an entry `SoftK1` (kind 1: `pes` a `%jsp` / `%jsf`; tries), `+soft-emit` emits `pes` and the fail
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
`pes` and `fail` is the walk before the entry (`softFreeF_agree`).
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

section K1

variable [HoonMapKeys Map] [MapKeys Map]

/-- **The step of `+soft-done` at an entry `SoftK1`** (track O49j; track O49k: both branches of
`+soft-free`): kind 1 with tries, from the facts `SoftK1Facts`.  When `+soft-free` holds the tries go
after `last` (the chain `tryFold_live`, the region fact `softRegion_free`); when it fails they go before
the key with a flag (`softFlagLoop_live`) and `last` tests the flag.  Both branches share the head, the
fail block, the definitions, and the induction on the path (`softClaim_of`, `softInv_of_step`). -/
theorem softInv_k1 {e o : Nat} {s : SoftCall} {rest : List (Nat × SoftCall)} {g g' : Comp.Gen Map} {x : Unit}
    (I : SoftInv e ((o, s) :: rest) g) (h : (softEmit o s : CM Map Unit) g = some (x, g'))
    (hK : SoftK1 s g) (F : SoftK1Facts e o s rest g g') : SoftInv e rest g' := by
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
  · rename_i h2; rw [hk1] at h2; cases h2
  obtain ⟨pes, g5, e5, h⟩ := bind_some h
  try rw [if_pos hk1] at e5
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
  obtain ⟨rfl, o5, d5, b5, c5⟩ := emit_put d4 e5
  have r5 := emit_re d4 e5
  obtain ⟨rfl, o6, d6, b6, c6⟩ := emit_put (by rw [d5]; exact d4) e6
  have r6 := emit_re (by rw [d5]; exact d4) e6
  have hd6 : g6.drop = false := by rw [d6, d5]; exact d4
  have hreg6 : g.re ≤ g6.re := by omega
  have hcg6 : g6.cond = g.cond := by rw [c6, c5, c4]
  have old6 : ∀ k, k < g.bo → HoonMap.get g6.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rw [b6, HoonMap.get_put, if_neg (by omega), b5, HoonMap.get_put, if_neg (by omega), b4]
  have new6 : ∀ k b, g6.bo ≤ k → HoonMap.get g6.blocks k = some b → False := fun k b hk hb => by
    rw [b6, HoonMap.get_put, if_neg (by omega), b5, HoonMap.get_put, if_neg (by omega), b4] at hb
    have := F.lab _ _ hb; omega
  have hg1 : HoonMap.get g.blocks s.head = some hed := by rw [← b1]; exact hh
  have lg1 : HoonMap.get g.blocks s.last = some lb := by rw [← b1]; exact lh
  have hlt := F.lab _ _ hg1
  have llt := F.lab _ _ lg1
  have Ss := I.sese (o, s) List.mem_cons_self
  have hto : ht.there = o := by
    obtain ⟨bh, jh, hbh, efh, ejh⟩ := Ss.head
    rw [hg1] at hbh; cases hbh; rw [hf] at efh; cases efh; exact ejh
  have ho : o < g.bo := by rw [← hto]; exact F.jmp _ _ _ hg1 (by rw [hf]; simp [getJmps])
  -- `+soft-free` after `pes` and `fail` is the walk before the entry
  have hWg : ∀ w, softFreeF g6.blocks s.last (softDfn topsC) (softFuel g6.blocks) [o] [] = some w →
      softFreeF g.blocks s.last (softDfn topsC) (softFuel g.blocks) [o] [] = some w := fun w hw6 => by
    rw [softFreeF_agree old6 F.jmp _ _ _ _ _ (by simpa using ho)] at hw6
    have A := softFreeF_ext (fun _ _ h => h) _ _ _ (max (softFuel g.blocks) (softFuel g6.blocks)) _ _ _
      (Nat.le_max_right _ _) hw6
    have P := softPot_start g.blocks o
    rw [softFreeF_fuel g.blocks _ _ _ (max (softFuel g.blocks) (softFuel g6.blocks)) _ _ P
      (Nat.lt_of_lt_of_le P (Nat.le_max_left _ _))]
    exact A
  -- names
  generalize hA : opsC ++ softMoves topsC = A at N1 N2 N3 h
  generalize hu : unproxy g.cond = u at I
  have Fned := F.ned; rw [hu] at Fned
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
  obtain ⟨hne, hnr⟩ := Ss.hd
  have V1 : ∀ k, s.head ≠ k → vOpsL u (s :: rest.map Prod.snd) k = vOpsL u (rest.map Prod.snd) k := fun k hk => by
    unfold vOpsL; simp [hk]
  have V0 : ∀ k, (g.bo ≤ k ∨ k = s.last) → vOpsL u (rest.map Prod.snd) k = [] := fun k hk => by
    have : (rest.map Prod.snd).filter (fun c => decide (c.head = k)) = [] := List.filter_eq_nil_iff.mpr fun c hc => by
      obtain ⟨⟨oc, c'⟩, hc', rfl⟩ := List.mem_map.mp hc
      rcases hk with hk | rfl
      · obtain ⟨b, j, hb, -, -⟩ := (I.sese (oc, c') (List.mem_cons_of_mem _ hc')).head
        have := F.lab _ _ hb; simp only [decide_eq_true_eq] at this ⊢; omega
      · simpa using F.heads _ hc'
    simp [vOpsL, this, vCels, vImms]
  have L1 : HoonMap.get bl1 s.last = some ⟨[], [], Termin.hop (renJmp u lt)⟩ := by
    rw [G1, lg1, V1 _ hne, V0 _ (Or.inr rfl)]; simp [post, renBlob, lp, lbody, lf, renFin]
  have H1 : HoonMap.get bl1 s.head = some (post (vOpsL u (s :: rest.map Prod.snd) s.head) (renBlob u hed)) := by
    rw [G1, hg1]; rfl
  have tomT : ∀ z, (∃ p ∈ (topsC.map fun x => (x.1, x.2.1)).reverse, z = p.2) → ∃ t ∈ topsC, z = t.2.1 := by
    rintro z ⟨p, hp', rfl⟩
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp')
    exact ⟨t, ht', rfl⟩
  have nedL : ∀ z, NMem s.ned z → Live bl1 s.last (u z) := Fned bl1 hbl1
  -- the new virtual forms of both branches: the blocks `bs8` after the tries, the head's new ops
  -- `Z` after the cut and its end `HF`, `last`'s end `LF`
  have BL2 : ∀ (bs8 : Map Blob) (Z : List Pole) (HF LF : Termin) (bl2 : Map Blob),
      (∀ k, k < g6.bo → HoonMap.get bs8 k = HoonMap.get g6.blocks k) →
      (∀ k, HoonMap.get bl2 k = (HoonMap.get (HoonMap.put (HoonMap.put bs8 s.head ⟨[], (hed.body ++ A) ++ Z, HF⟩)
        s.last ⟨[], [], LF⟩) k).map (fun b => post (vOpsL u (rest.map Prod.snd) k) (renBlob u b))) →
      (∀ k, k < g.bo → k ≠ s.head → k ≠ s.last → HoonMap.get bl2 k = HoonMap.get bl1 k) ∧
      (∀ k b (j : Jmp), k < g.bo → k ≠ s.head → k ≠ s.last → HoonMap.get bl2 k = some b → j ∈ getJmps b.fin →
        ∃ (b0 : Blob) (j0 : Jmp), HoonMap.get g.blocks k = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = j.there) ∧
      (∀ k, g6.bo ≤ k → HoonMap.get bl2 k = (HoonMap.get bs8 k).map (renBlob u)) ∧
      HoonMap.get bl2 g5.bo = some (renBlob u ⟨[], kon, Termin.hop (jmp0 g4.bo)⟩) ∧
      HoonMap.get bl2 g4.bo = some (renBlob u ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩) ∧
      HoonMap.get bl2 s.head =
        some (post (vOpsL u (rest.map Prod.snd) s.head) (renBlob u ⟨[], (hed.body ++ A) ++ Z, HF⟩)) ∧
      HoonMap.get bl2 s.last = some (renBlob u ⟨[], [], LF⟩) := by
    intro bs8 Z HF LF bl2 B1 G2
    refine ⟨fun k hk kh kl => ?_, fun k b j hk kh kl hb hj => ?_, fun k hk => ?_, ?_, ?_, ?_, ?_⟩
    · rw [G2, G1, HoonMap.get_put, if_neg kl, HoonMap.get_put, if_neg kh, B1 k (by omega), old6 k hk,
        V1 k (Ne.symm kh)]
    · rw [G2, HoonMap.get_put, if_neg kl, HoonMap.get_put, if_neg kh, B1 k (by omega), old6 k hk] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      simp only [post, renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      exact ⟨b0, j0, hb0, hj0, rfl⟩
    · rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), V0 k (Or.inl (by omega))]
      cases HoonMap.get bs8 k <;> simp [post, renBlob]
    · rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), B1 _ (by omega), b6,
        HoonMap.get_put, if_pos rfl, V0 _ (Or.inl (by omega))]
      simp [post, renBlob]
    · rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), B1 _ (by omega), b6,
        HoonMap.get_put, if_neg (by omega), b5, HoonMap.get_put, if_pos rfl, V0 _ (Or.inl (by omega))]
      simp [post, renBlob]
    · rw [G2, HoonMap.get_put, if_neg hne, HoonMap.get_put, if_pos rfl]; rfl
    · rw [G2, HoonMap.get_put, if_pos rfl, V0 _ (Or.inr rfl)]; simp [post, renBlob]
  -- the fail block: the call need's registers (live at `last` before) or tops sources
  have failC : ∀ bl2 : Map Blob, HoonMap.get bl2 g5.bo = some (renBlob u ⟨[], kon, Termin.hop (jmp0 g4.bo)⟩) →
      HoonMap.get bl2 g4.bo = some (renBlob u ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩) →
      ∀ d1 y, LiveD bl2 d1 g5.bo y → (Live bl1 s.last y ∨ ∃ t ∈ topsC, y = u t.2.1) ∧
        ∃ z, (OpsRF kon z ∨ z = rub) ∧ y = u z := by
    intro bl2 FA2 P2 d1 y hl1
    cases hl1 with
    | here hb hr =>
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
      cases hl2 with
      | here hb hr =>
        rw [show (renJmp u (jmp0 g4.bo)).there = g4.bo from rfl, P2] at hb; cases hb
        obtain ⟨-, hr | ⟨-, hr⟩⟩ := hr
        · simp [renBlob, OpsRF] at hr
        · simp only [renBlob] at hr
          rw [finRegs_renFin] at hr
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
          have ez := finRegs_jumpOpR s.b s.rin hz; subst ez
          refine ⟨?_, z, Or.inr rfl, rfl⟩
          rcases K4rub with hl' | hn | hdf
          · obtain ⟨t, ht', e⟩ := tomT _ ⟨_, mem_of_lookup hl', rfl⟩; simp only at e; exact Or.inr ⟨t, ht', by rw [e]⟩
          · exact Or.inl (nedL _ (nmem_of_nroot hn))
          · exact absurd (by rw [blockDefs_renBlob]; exact List.mem_map_of_mem (mem_blockDefs.mpr (Or.inr hdf))) hd
      | next hb hj =>
        rw [show (renJmp u (jmp0 g4.bo)).there = g4.bo from rfl, P2] at hb; cases hb
        revert hj; cases s.rin <;> simp [renBlob, renFin, jumpOpR, getJmps]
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
        (∃ b0, HoonMap.get g.blocks k = some b0 ∧ z ∈ blockDefs b0) ∨ (∃ p ∈ s.req, z ∈ flattenNeed p.2) ∨ g.re ≤ z := by
    intro bs8 Z HF LF B1 B2 hZ k b z hb hz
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
      · exact Or.inl ⟨hed, by rw [kh]; exact hg1, mem_blockDefs.mpr (Or.inr hz)⟩
      · rcases N3 z hz with hn | ⟨h1, -⟩
        · exact Or.inr (Or.inl hn)
        · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inr (hZ z hz))
    rw [if_neg kh] at hb
    by_cases ko : k < g.bo
    · rw [B1 k (by omega), old6 k ko] at hb; exact Or.inl ⟨b, hb, hz⟩
    by_cases kc : k < g6.bo
    · rw [B1 k kc, b6, HoonMap.get_put] at hb
      by_cases kf : k = g5.bo
      · rw [if_pos kf] at hb; cases hb
        rw [mem_blockDefs] at hz
        rcases hz with hz | hz
        · simp at hz
        · exact Or.inr (Or.inr (Nat.le_trans H.le (K4df z hz).1))
      · rw [if_neg kf, b5, HoonMap.get_put, if_pos (by omega)] at hb; cases hb
        simp [blockDefs] at hz
    · exact Or.inr (B2 k b z (by omega) hb hz)
  have hin_o : SoftReg g.blocks o s.last o ∨ o = s.last := by
    by_cases e : o = s.last
    · exact Or.inr e
    · exact Or.inl (SoftReg.key e)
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
      (fun bl2 hbl2 r hl => ?_) F.sese
    rw [hu] at hbl2
    obtain ⟨EQ, JB, MC, FA2, P2, H2, L2⟩ := BL2 g7c.blocks [Pole.imm (Nock.A 0) g6.re] (Termin.hop (jmp0 first))
      (Termin.brz f lt (jmp0 g5.bo)) bl2 (fun k hk => L1' k (Or.inl hk)) (fun k => by
        rw [hbl2 k, get_unpM]; show Option.map _ (Option.map (renBlob (unproxy g7c.cond)) _) = _
        rw [uG, Option.map_map]; rfl)
    have f0D : ∀ HF, g6.re ∈ blockDefs (post (vOpsL u (rest.map Prod.snd) s.head)
        (renBlob u ⟨[], (hed.body ++ A) ++ [Pole.imm (Nock.A 0) g6.re], HF⟩)) := fun HF => by
      rw [mem_blockDefs]; right
      simp [post, renBlob, renPole, defsOf, aliasDst, uR _ hreg6]
    have claim := softClaim_of (bs := g.blocks) (bl1 := bl1) (bl2 := bl2) (o := o) (las := s.last)
      (hd := s.head) (bo := g.bo) (X := fun y => (∃ t ∈ topsC, y = u t.2.1) ∨ y = f) (Q := fun _ => True)
      EQ JB F.jmp Ss.into (fun h => h.elim hnr hne) (fun _ _ _ _ _ _ _ => trivial)
      (fun D y ih hL => by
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
          · obtain ⟨A1, A2⟩ := ih d0 (by omega) lt.there y hl (F.jmp _ _ _ lg1 (by rw [lf]; simp [getJmps]))
            have hlv : Live bl1 lt.there y ∨ ((∃ t ∈ topsC, y = u t.2.1) ∨ y = f) := by
              by_cases hin : SoftReg g.blocks o s.last lt.there ∨ lt.there = s.last
              · exact (A2 hin).1
              · exact Or.inl (A1 hin)
            exact hlv.imp_left fun hl' => Live.next L1 (j := renJmp u lt) (by simp [getJmps]) hl'
              (by simp [blockDefs])
          · exact (failC bl2 FA2 P2 d0 y hl).1.imp_right Or.inl)
    obtain ⟨d, hD⟩ := live_depth hl
    obtain ⟨n1, n2, -⟩ := Ss.ent
    exact ⟨bl1, by rw [hu]; exact hbl1, (claim d e r hD F.ent).1 (fun h => h.elim n1 n2)⟩
  · ---- `+soft-free` holds: the tries after `last` (track O49j)
    have hW := hWg true hw
    obtain ⟨Fgaps, Fsrc, Fkon⟩ := F.gaps opsC topsC g1 e1 hW
    rw [hu] at Fgaps Fsrc Fkon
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
      (fun bl2 hbl2 r hl => ?_) F.sese
    rw [hu] at hbl2
    obtain ⟨EQ, JB, MC, FA2, P2, H2, L2⟩ := BL2 g8.blocks [] hed.fin (Termin.hop (jmp0 first)) bl2
      (fun k hk => F1 k (Or.inl hk)) (fun k => by
        rw [List.append_nil, hbl2 k, get_unpM]; show Option.map _ (Option.map (renBlob (unproxy g8.cond)) _) = _
        rw [uG, Option.map_map]; rfl)
    have claim := softClaim_of (bs := g.blocks) (bl1 := bl1) (bl2 := bl2) (o := o) (las := s.last)
      (hd := s.head) (bo := g.bo) (X := fun y => ∃ t ∈ topsC, y = u t.2.1) (Q := fun y => y ∉ softDfn topsC)
      EQ JB F.jmp Ss.into (fun h => h.elim hnr hne)
      (fun k b y hreg hk hb hr hy => by
        have kh : k ≠ s.head := fun e => hnr (e ▸ hreg)
        have kl : k ≠ s.last := by
          cases hreg with
          | key hn => exact hn
          | step _ _ _ hn => exact hn
        have E0 : HoonMap.get bl0 k = some b := by
          rw [← hb, EQ k hk kh kl, G1, G0, V1 k (Ne.symm kh)]
        exact R0 k (Or.inr hreg) y hy (LiveK.here E0 hr (fun h => kl h.1)))
      (fun D y ih hL => by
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
          · obtain ⟨C1, z, hz, rfl⟩ := failC bl2 FA2 P2 d1 y hl1
            exact ⟨C1, Fkon kon rub g4 e4 z hz⟩
          · obtain ⟨A1, A2⟩ := ih d1 (by omega) lt.there y hl1 (F.jmp _ _ _ lg1 (by rw [lf]; simp [getJmps]))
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
    exact ⟨bl1, by rw [hu]; exact hbl1, (claim d e r hD F.ent).1 (fun h => h.elim n1 n2)⟩
#check @softFreeF_ext
#check @hopOf_body
#check @softTriesP_mem
#check @mem_softDfn
#check @softInv_k1

end K1

end Raw
end SkaModel
end Formalization
