import lemmas.Ska.DefFirstRunRegion
import lemmas.Ska.DefFirstRunPes

/-!
# The entries of `+soft-done` of kind 1 whose tries go after `last` (track O49j)

At an entry `SoftK1` (kind 1: `pes` a `%jsp` / `%jsf`; tries; `+soft-free` holds before the entry),
`+soft-emit` emits `pes`, the fail block (`+soft-cons`'s ops, then `pes`), the chain of tries from
`first` to `last`'s old successor, puts the cut ops and the moves after the head's body and makes
`last` hop to `first`.  **`softInv_k1`**: it keeps `SoftInv`, from the facts `SoftK1Facts` (OPEN,
EXECUTED).  The route: a register live at a label of the new virtual form, by a path shorter than
`D` (`LiveD`, `liveInv_depth`), is live there in the old virtual form when the label is outside the
region and not `last`; in the region or at `last` it is that, or a tops source modulo `unproxy`
(read at the head by the virtual `%cel`), and it is no try register (`softRegion_free` at every
label of the region; at `last` the chain, `tryFold_live`, and the fail block, `softConsM_ops`).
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

/-- **The step of `+soft-done` at an entry `SoftK1`** (track O49j): kind 1, tries, `+soft-free` holds
before the entry; from the facts `SoftK1Facts`. -/
theorem softInv_k1 {e o : Nat} {s : SoftCall} {rest : List (Nat × SoftCall)} {g g' : Comp.Gen Map} {x : Unit}
    (I : SoftInv e ((o, s) :: rest) g) (h : (softEmit o s : CM Map Unit) g = some (x, g'))
    (hK : SoftK1 o s g) (F : SoftK1Facts e o s rest g g') : SoftInv e rest g' := by
  obtain ⟨hk1, opsC, topsC, g1, e1, hT, hW⟩ := hK
  obtain ⟨Fgaps, Fsrc, Fkon⟩ := F.gaps opsC topsC g1 e1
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
  have hx6 : ∀ k b, HoonMap.get g.blocks k = some b → HoonMap.get g6.blocks k = some b := by
    intro k b hb
    have := F.lab k b hb
    rw [b6, HoonMap.get_put, if_neg (by omega), b5, HoonMap.get_put, if_neg (by omega), b4]; exact hb
  -- the branch of `+soft-free`
  generalize hw : softFreeF g6.blocks s.last _ (softFuel g6.blocks) [o] [] = w at h
  rcases w with _ | _ | _
  · cases h
  · exfalso
    have hw' : softFreeF g6.blocks s.last (softDfn topsC) (softFuel g6.blocks) [o] [] = some false := hw
    have A := softFreeF_ext hx6 _ _ _ (max (softFuel g.blocks) (softFuel g6.blocks)) _ _ _ (Nat.le_max_left _ _) hW
    have B := softFreeF_ext (fun _ _ h => h) _ _ _ (max (softFuel g.blocks) (softFuel g6.blocks)) _ _ _
      (Nat.le_max_right _ _) hw'
    rw [A] at B; cases B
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
  -- names
  generalize hA : opsC ++ softMoves topsC = A at N1 N2 N3
  generalize hu : unproxy g.cond = u at I Fgaps Fsrc Fkon
  have Fned := F.ned; rw [hu] at Fned
  have unpI : ∀ y, (g.re ≤ y ∨ ∃ c ∈ s :: rest.map Prod.snd, ∃ p ∈ c.req, y ∈ flattenNeed p.2) → u y = y :=
    fun y hy => by rw [← hu]; exact I.unp y hy
  have reqU : ∀ y, (∃ p ∈ s.req, y ∈ flattenNeed p.2) → u y = y := fun y hy => unpI y (Or.inr ⟨s, List.mem_cons_self, hy⟩)
  have Ss := I.sese (o, s) List.mem_cons_self
  have hcg : g8.cond = g.cond := by rw [Fc, c6, c5, c4]
  have hreg : g.re ≤ g8.re := by omega
  have hbo6 : g6.bo = g.bo + 2 := by omega
  have hg1 : HoonMap.get g.blocks s.head = some hed := by rw [← b1]; exact hh
  have lg1 : HoonMap.get g.blocks s.last = some lb := by rw [← b1]; exact lh
  have hlt := F.lab _ _ hg1
  have llt := F.lab _ _ lg1
  have old6 : ∀ k, k < g.bo → HoonMap.get g6.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rw [b6, HoonMap.get_put, if_neg (by omega), b5, HoonMap.get_put, if_neg (by omega), b4]
  have old8 : ∀ k, k < g.bo → HoonMap.get g8.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rw [F1 k (Or.inl (by omega)), old6 k hk]
  -- the req registers, the tried ones
  have triedReq : ∀ y, (∃ a ∈ softTriesP topsC, NMem a.2.2 y) → ∃ p ∈ s.req, y ∈ flattenNeed p.2 := by
    rintro y ⟨a, ha, hy⟩
    obtain ⟨t, ht, -, hn⟩ := softTriesP_mem ha
    exact H.sub t ht y ((mem_flatten _ _).mpr (hn y hy))
  refine ⟨rfl, fun y hy => ?_, fun bl2 hbl2 r hl => ?_, fun c hc => ?_⟩
  rotate_left 2
  · have := F.sese c hc; rw [← hA]; exact this
  · show unproxy g8.cond y = y
    rw [hcg, hu]
    exact unpI y (hy.elim (fun h => Or.inl (Nat.le_trans hreg h)) fun ⟨c, hc, h⟩ => Or.inr ⟨c, List.mem_cons_of_mem _ hc, h⟩)
  -- the virtual forms: new `bl2`, old `bl1` (with the entry), old `bl0` (without)
  have uG : unproxy g8.cond = u := by rw [hcg, hu]
  obtain ⟨bl1, hbl1⟩ := post_exists (vOpsL u (s :: rest.map Prod.snd)) (unpM g)
  obtain ⟨bl0, hbl0⟩ := post_exists (vOpsL u (rest.map Prod.snd)) (unpM g)
  have G2 : ∀ k, HoonMap.get bl2 k = (HoonMap.get (HoonMap.put (HoonMap.put g8.blocks s.head
      ⟨[], hed.body ++ A, hed.fin⟩) s.last ⟨[], [], Termin.hop (jmp0 first)⟩) k).map
      (fun b => post (vOpsL u (rest.map Prod.snd) k) (renBlob u b)) := fun k => by
    rw [hbl2 k, get_unpM]; show Option.map _ (Option.map (renBlob (unproxy g8.cond)) _) = _
    rw [uG, Option.map_map]; rfl
  have G1 : ∀ k, HoonMap.get bl1 k =
      (HoonMap.get g.blocks k).map (fun b => post (vOpsL u (s :: rest.map Prod.snd) k) (renBlob u b)) := fun k => by
    rw [hbl1 k, get_unpM, hu]; cases HoonMap.get g.blocks k <;> rfl
  have G0 : ∀ k, HoonMap.get bl0 k =
      (HoonMap.get g.blocks k).map (fun b => post (vOpsL u (rest.map Prod.snd) k) (renBlob u b)) := fun k => by
    rw [hbl0 k, get_unpM, hu]; cases HoonMap.get g.blocks k <;> rfl
  have R0 := softRegion_free hW Fgaps G0
  obtain ⟨hne, hnr⟩ := Ss.hd
  have V1 : ∀ k, s.head ≠ k → vOpsL u (s :: rest.map Prod.snd) k = vOpsL u (rest.map Prod.snd) k := fun k hk => by
    unfold vOpsL; simp [List.filter_cons, hk]
  have V0 : ∀ k, (g.bo ≤ k ∨ k = s.last) → vOpsL u (rest.map Prod.snd) k = [] := fun k hk => by
    have : (rest.map Prod.snd).filter (fun c => decide (c.head = k)) = [] := List.filter_eq_nil_iff.mpr fun c hc => by
      obtain ⟨⟨oc, c'⟩, hc', rfl⟩ := List.mem_map.mp hc
      rcases hk with hk | rfl
      · obtain ⟨b, j, hb, -, -⟩ := (I.sese (oc, c') (List.mem_cons_of_mem _ hc')).head
        have := F.lab _ _ hb; simp only [decide_eq_true_eq] at this ⊢; omega
      · simpa using F.heads _ hc'
    simp [vOpsL, this, vCels, vImms]
  have EQ : ∀ k, k < g.bo → k ≠ s.head → k ≠ s.last →
      HoonMap.get bl2 k = HoonMap.get bl1 k ∧ HoonMap.get bl2 k = HoonMap.get bl0 k := fun k hk kh kl => by
    rw [G2, G1, G0, HoonMap.get_put, if_neg kl, HoonMap.get_put, if_neg kh, old8 k hk, V1 k (Ne.symm kh)]
    exact ⟨rfl, rfl⟩
  have L2 : HoonMap.get bl2 s.last = some ⟨[], [], Termin.hop (jmp0 first)⟩ := by
    rw [G2, HoonMap.get_put, if_pos rfl, V0 _ (Or.inr rfl)]; simp [post, renBlob, renFin, renJmp, jmp0]
  have L1 : HoonMap.get bl1 s.last = some ⟨[], [], Termin.hop (renJmp u lt)⟩ := by
    rw [G1, lg1, V1 _ hne, V0 _ (Or.inr rfl)]; simp [post, renBlob, lp, lbody, lf, renFin]
  have H2 : HoonMap.get bl2 s.head =
      some (post (vOpsL u (rest.map Prod.snd) s.head) (renBlob u ⟨[], hed.body ++ A, hed.fin⟩)) := by
    rw [G2, HoonMap.get_put, if_neg hne, HoonMap.get_put, if_pos rfl]; rfl
  have H1 : HoonMap.get bl1 s.head = some (post (vOpsL u (s :: rest.map Prod.snd) s.head) (renBlob u hed)) := by
    rw [G1, hg1]; rfl
  have MC : ∀ k, g6.bo ≤ k → k < g8.bo → HoonMap.get bl2 k = (HoonMap.get g8.blocks k).map (renBlob u) := fun k k1 k2 => by
    rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), V0 k (Or.inl (by omega))]
    cases HoonMap.get g8.blocks k <;> simp [post, renBlob]
  have P2 : HoonMap.get bl2 g4.bo = some (renBlob u ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩) := by
    rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), F1 _ (Or.inl (by omega)), b6,
      HoonMap.get_put, if_neg (by omega), b5, HoonMap.get_put, if_pos rfl, V0 _ (Or.inl (by omega))]
    simp [post, renBlob]
  have FA2 : HoonMap.get bl2 g5.bo = some (renBlob u ⟨[], kon, Termin.hop (jmp0 g4.bo)⟩) := by
    rw [G2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), F1 _ (Or.inl (by omega)), b6,
      HoonMap.get_put, if_pos rfl, V0 _ (Or.inl (by omega))]
    simp [post, renBlob]
  have tomT : ∀ z, (∃ p ∈ (topsC.map fun x => (x.1, x.2.1)).reverse, z = p.2) → ∃ t ∈ topsC, z = t.2.1 := by
    rintro z ⟨p, hp', rfl⟩
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp')
    exact ⟨t, ht', rfl⟩
  have nedL : ∀ z, NMem s.ned z → Live bl1 s.last (u z) := Fned bl1 hbl1
  have failCase : ∀ d1 y, LiveD bl2 d1 g5.bo y →
      (Live bl1 s.last y ∨ ∃ t ∈ topsC, y = u t.2.1) ∧ y ∉ softDfn topsC := by
    intro d1 y hl1
    cases hl1 with
    | here hb hr =>
      rw [FA2] at hb; cases hb
      obtain ⟨-, hr | ⟨-, hr⟩⟩ := hr
      · obtain ⟨z, rfl, hz⟩ := opsRF_ren_back kon hr
        refine ⟨?_, Fkon kon rub g4 e4 z (Or.inl hz)⟩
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
          refine ⟨?_, Fkon kon z g4 e4 z (Or.inr rfl)⟩
          rcases K4rub with hl' | hn | hdf
          · obtain ⟨t, ht', e⟩ := tomT _ ⟨_, mem_of_lookup hl', rfl⟩; simp only at e; exact Or.inr ⟨t, ht', by rw [e]⟩
          · exact Or.inl (nedL _ (nmem_of_nroot hn))
          · exact absurd (by rw [blockDefs_renBlob]; exact List.mem_map_of_mem (mem_blockDefs.mpr (Or.inr hdf))) hd
      | next hb hj =>
        rw [show (renJmp u (jmp0 g4.bo)).there = g4.bo from rfl, P2] at hb; cases hb
        revert hj; cases s.rin <;> simp [renBlob, renFin, jumpOpR, getJmps]
  have claim : ∀ d k y, LiveD bl2 d k y → k < g.bo →
      (¬ (SoftReg g.blocks o s.last k ∨ k = s.last) → Live bl1 k y) ∧
      ((SoftReg g.blocks o s.last k ∨ k = s.last) →
        (Live bl1 k y ∨ ∃ t ∈ topsC, y = u t.2.1) ∧ y ∉ softDfn topsC) := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
    intro k y hL hk
    by_cases kl : k = s.last
    · rw [kl] at hL ⊢
      refine ⟨fun hn => absurd (Or.inr rfl) hn, fun _ => ?_⟩
      cases hL with
      | here hb hr => rw [L2] at hb; cases hb; simp [BlockRF, finRegs, jmpRegs, jmp0, OpsRF] at hr
      | @next d0 _ b j _ hb hj hl hd =>
        rw [L2] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        have FLv := FL u bl2 (fun k y => ∃ d', d' < d0 + 1 ∧ LiveD bl2 d' k y) (liveInv_depth bl2 (d0 + 1))
          (fun y hy => unpI y (hy.elim (fun ⟨a, ha, hn⟩ => Or.inr ⟨s, List.mem_cons_self, triedReq y ⟨a, ha, hn⟩⟩)
            (fun h => Or.inl (by omega)))) MC y ⟨d0, by omega, hl⟩
        rcases FLv with ⟨a, ha, e⟩ | ⟨d1, hd1, hl1⟩ | ⟨⟨d1, hd1, hl1⟩, hn⟩
        · obtain ⟨t, ht', et, -⟩ := softTriesP_mem ha
          refine ⟨Or.inr ⟨t, ht', by rw [e, et]⟩, ?_⟩
          have := Fsrc t ht'; rw [e, ← et]; exact this
        · exact failCase d1 y hl1
        · obtain ⟨A1, A2⟩ := ih d1 (by omega) lt.there y hl1 (F.jmp _ _ _ lg1 (by rw [lf]; simp [getJmps]))
          have hlv : Live bl1 lt.there y ∨ ∃ t ∈ topsC, y = u t.2.1 := by
            by_cases hin : SoftReg g.blocks o s.last lt.there ∨ lt.there = s.last
            · exact (A2 hin).1
            · exact Or.inl (A1 hin)
          refine ⟨hlv.imp_left fun hl' => Live.next L1 (j := renJmp u lt) (by simp [getJmps]) hl'
            (by simp [blockDefs, defsOf]), fun hy => ?_⟩
          obtain ⟨a, ha, hm⟩ := mem_softDfn.mp hy
          exact hn a ha hm
    by_cases kh : k = s.head
    · rw [kh] at hL ⊢
      refine ⟨fun _ => ?_, fun h => absurd h fun h => h.elim hnr hne⟩
      have rdS : ∀ p ∈ s.req, u p.1 ∉ defsOf (hed.body.map (renPole u)) → Live bl1 s.head (u p.1) := fun p hp' hn =>
        Live.here H1 ⟨by simp [post, renBlob, hp], Or.inl (by
          simp only [post, renBlob]
          exact opsRF_append.mpr (Or.inr ⟨hn, opsRF_vOpsL.mpr ⟨s, List.mem_cons_self, rfl, p, hp', rfl⟩⟩))⟩
      cases hL with
      | here hb hr =>
        rw [H2] at hb; cases hb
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
            · obtain ⟨c, hc, ch, p, hp', rfl⟩ := opsRF_vOpsL.mp hr
              exact opsRF_vOpsL.mpr ⟨c, List.mem_cons_of_mem _ hc, ch, p, hp', rfl⟩
        · simp [post, renBlob, hf, renFin, renJmp, finRegs, jmpRegs, ha] at hr
      | @next d0 _ b j _ hb hj hl hd =>
        rw [H2] at hb; cases hb
        obtain ⟨bh, jh, hbh, efh, ejh⟩ := Ss.head
        rw [hg1] at hbh; cases hbh
        rw [hf] at efh; cases efh
        simp only [post, renBlob, hf, renFin, getJmps, List.mem_singleton] at hj; subst hj
        have nd2 : ∀ z, (z ∈ defsOf ((hed.body ++ A).map (renPole u)) ∨
            z ∈ defsOf (vOpsL u (rest.map Prod.snd) s.head)) → z ≠ y := fun z hz e => hd (mem_blockDefs.mpr
          (Or.inr (by rw [← e]; simp only [post, renBlob, defsOf_append, List.mem_append]; exact hz)))
        have hedD : ∀ z, z ∈ defsOf (hed.body.map (renPole u)) → z ≠ y := fun z hz =>
          nd2 z (Or.inl (by rw [List.map_append, defsOf_append]; exact List.mem_append_left _ hz))
        have ho : ht.there < g.bo := F.jmp _ _ _ hg1 (by rw [hf]; simp [getJmps])
        have hin : SoftReg g.blocks o s.last ht.there ∨ ht.there = s.last := by
          rw [ejh]; by_cases e : o = s.last
          · exact Or.inr e
          · exact Or.inl (SoftReg.key e)
        obtain ⟨A1, A2⟩ := (ih d0 (by omega) ht.there y hl ho).2 hin
        rcases A1 with A1 | ⟨t, ht', rfl⟩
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
              · exact absurd (mem_softDfn.mpr ⟨t, ht', (mem_flatten _ _).mp hz2⟩) (by rw [← uz]; exact A2)
            · exact absurd rfl (nd2 _ (Or.inr (mem_defsOf_vOpsL.mpr ⟨c, hc, ch, p, hp', z, hz, rfl⟩)))
          · exact Live.next H1 (j := renJmp u ht) (by simp [post, renBlob, hf, renFin, getJmps]) A1 hy1
        · rcases H.src t ht' with ⟨p, hp', e⟩ | hd2
          · rw [e]; exact rdS p hp' (fun h => hedD _ h (by rw [e]))
          · exact absurd rfl (nd2 _ (Or.inl (by
              rw [defsOf_ren]; exact List.mem_map_of_mem (by
                rw [defsOf_append, ← hA, defsOf_append]; exact List.mem_append_right _ (List.mem_append_left _ hd2)))))
    obtain ⟨E1, E0⟩ := EQ k hk kh kl
    cases hL with
    | here hb hr =>
      have l1 : Live bl1 k y := Live.here (by rw [← E1]; exact hb) hr
      refine ⟨fun _ => l1, fun hin => ⟨Or.inl l1, fun hy => ?_⟩⟩
      exact R0 k (Or.inr (hin.resolve_right kl)) y hy (LiveK.here (by rw [← E0]; exact hb) hr (fun h => kl h.1))
    | @next d0 _ b j _ hb hj hl hd =>
      have hb' := hb
      rw [G2, HoonMap.get_put, if_neg kl, HoonMap.get_put, if_neg kh, old8 k hk] at hb'
      obtain ⟨braw, hbr, rfl⟩ := Option.map_eq_some_iff.mp hb'
      simp only [post, renBlob, getJmps_renFin, List.mem_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := hj
      have hjm : renJmp u j0 ∈ getJmps (post (vOpsL u (rest.map Prod.snd) k) (renBlob u braw)).fin := by
        simp only [post, renBlob, getJmps_renFin]; exact List.mem_map_of_mem hj0
      obtain ⟨B1, B2⟩ := ih d0 (by omega) j0.there y hl (F.jmp _ _ _ hbr hj0)
      refine ⟨fun hn => ?_, fun hin => ?_⟩
      · have : ¬ (SoftReg g.blocks o s.last j0.there ∨ j0.there = s.last) := fun hin' =>
          (Ss.into k braw j0 hbr hj0 hin').elim (fun h => hn (Or.inl h)) (fun h => kh h.1)
        exact Live.next (by rw [← E1]; exact hb) hjm (B1 this) hd
      · have hreg : SoftReg g.blocks o s.last k := hin.resolve_right kl
        have hin' : SoftReg g.blocks o s.last j0.there ∨ j0.there = s.last := by
          by_cases e : j0.there = s.last
          · exact Or.inr e
          · exact Or.inl (SoftReg.step hreg hbr hj0 e)
        obtain ⟨C1, C2⟩ := B2 hin'
        exact ⟨C1.imp_left fun h => Live.next (by rw [← E1]; exact hb) hjm h hd, C2⟩
  -- the entry: outside the region and not `last`
  obtain ⟨d, hD⟩ := live_depth hl
  obtain ⟨n1, n2, -⟩ := Ss.ent
  have L := (claim d e r hD F.ent).1 (fun h => h.elim n1 n2)
  obtain ⟨lt0, nd0, nr0⟩ := I.live bl1 (by rw [hu]; exact hbl1) r L
  refine ⟨Nat.lt_of_lt_of_le lt0 hreg, fun hD' => ?_, fun c hc => nr0 c (List.mem_cons_of_mem _ hc)⟩
  obtain ⟨k, b, hk, hb⟩ := defd_iff.mp hD'
  rw [get_unpM] at hk
  change Option.map (renBlob (unproxy g8.cond)) _ = _ at hk
  rw [uG] at hk
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hk
  rw [blockDefs_renBlob] at hb
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
  have fresh : g.re ≤ z → False := fun h => by rw [unpI z (Or.inl h)] at lt0; omega
  have reqS : (∃ p ∈ s.req, z ∈ flattenNeed p.2) → False := fun ⟨p, hp', hz'⟩ => by
    rw [reqU z ⟨p, hp', hz'⟩] at nr0; exact nr0 s List.mem_cons_self p hp' hz'
  have oldD : ∀ k b0, HoonMap.get g.blocks k = some b0 → z ∈ blockDefs b0 → False := fun k b0 h hz =>
    nd0 (defd_iff.mpr ⟨k, renBlob u b0, by rw [get_unpM, h, hu]; rfl, by
      rw [blockDefs_renBlob]; exact List.mem_map_of_mem hz⟩)
  rw [HoonMap.get_put] at hb0
  by_cases kl : k = s.last
  · rw [if_pos kl] at hb0; cases hb0; simp [blockDefs] at hz
  rw [if_neg kl, HoonMap.get_put] at hb0
  by_cases kh : k = s.head
  · rw [if_pos kh] at hb0; cases hb0
    rw [mem_blockDefs] at hz
    rcases hz with hz | hz
    · simp at hz
    simp only [defsOf_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact oldD _ _ hg1 (mem_blockDefs.mpr (Or.inr hz))
    · rcases N3 z hz with hn | ⟨h1, -⟩
      · exact reqS hn
      · exact fresh h1
  rw [if_neg kh] at hb0
  by_cases ko : k < g.bo
  · rw [old8 k ko] at hb0; exact oldD k b0 hb0 hz
  by_cases kc : k < g6.bo
  · rw [F1 k (Or.inl kc), b6, HoonMap.get_put] at hb0
    by_cases kf : k = g5.bo
    · rw [if_pos kf] at hb0; cases hb0
      rw [mem_blockDefs] at hz
      rcases hz with hz | hz
      · simp at hz
      · exact fresh (Nat.le_trans H.le (K4df z hz).1)
    · rw [if_neg kf, b5, HoonMap.get_put, if_pos (by omega)] at hb0; cases hb0
      simp [blockDefs] at hz
  by_cases k8 : k < g8.bo
  · obtain ⟨-, Bd⟩ := FN k b0 (by omega) k8 hb0
    rcases Bd z hz with ⟨a, ha, hn⟩ | h6
    · exact reqS (triedReq z ⟨a, ha, hn⟩)
    · exact fresh (by omega)
  · rw [F1 k (Or.inr (by omega)), b6, HoonMap.get_put, if_neg (by omega), b5, HoonMap.get_put, if_neg (by omega), b4] at hb0
    exact ko (F.lab _ _ hb0)
#check @softFreeF_ext
#check @hopOf_body
#check @softTriesP_mem
#check @mem_softDfn
#check @softInv_k1

end K1

end Raw
end SkaModel
end Formalization
