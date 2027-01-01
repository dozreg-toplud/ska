import proofs.Sound.Run.RunMeet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+meet-lax`, and the law of `+meet`

`+meet-lax` meets a need `t` from a `%lax` part `[%lax g r h tt]`.  It puts BLOCKS in front of
the lazy block `o`: `o` becomes a hop to a test of a proxy of the flag `g`, the test goes to one of two new
blocks, each of which meets a copy of `t` (from the register `r`, or from the parts `h` and `tt`), both hop with
the registers of their copy to a join whose parameters are the registers of `t`, and the join hops to a block
that holds what `o` held.

* `copyTag_inv`, `forkNeed_inv`, `insertHop_inv`, `meetLax_open`: the state after the blocks are made (`cutG`)
  and the two arms that run in it.
* `StOK_cut`: a well formed state stays well formed when one block gets new blocks in front of what it held.
* `cut_step`, `cut_unp`: the step, and the open code of the six blocks.
* `meetLaxLaw`: **the law of `+meet-lax`** from the laws of its two arms.
* `meet_all`, **`meet_law`**, `whole_law`: the law of `+meet` and of `+whole-into`, for every pair of needs, by
  induction on the measure of the definition.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Shapes and passes -/

theorem Shape.lax_in : ∀ {a b : Need}, Shape a b → ∀ i, laxIn i a = laxIn i b
  | _, _, Shape.none, _ => rfl
  | _, _, Shape.this _ _, _ => rfl
  | _, _, Shape.pair sp sq, i => by simp only [laxIn, sp.lax_in, sq.lax_in]
  | _, _, Shape.both _ _ sh st, i => by simp only [laxIn, sh.lax_in, st.lax_in]
  | _, _, Shape.lax _ _ _ _ sh st, i => by simp only [laxIn, sh.lax_in, st.lax_in]

/-- The values of the registers `ys`, which received those of `xs` one by one. -/
def parVal (tv : Nat → Option (Option Noun)) : List Nat → List Nat → Nat → Option (Option Noun)
  | x :: xs, y :: ys, z => if z = y then tv x else parVal tv xs ys z
  | _, _, _ => none

theorem par_vals {m m2 : Regs} {tv : Nat → Option (Option Noun)} : ∀ {xs ys : List Nat}, Par m m2 xs ys → ys.Nodup →
    (∀ x ∈ xs, HoonMap.get m x = tv x) → ∀ z ∈ ys, HoonMap.get m2 z = parVal tv xs ys z
  | _, _, Par.nil, _, _ => fun z hz => by cases hz
  | _, _, Par.cons (x := x) (y := y) (xs := xs) (ys := ys) e h, hnd, hv => fun z hz => by
    rw [List.nodup_cons] at hnd
    show _ = if z = y then tv x else parVal tv xs ys z
    by_cases hzy : z = y
    · rw [ite_eq_left hzy, hzy, e]; exact hv x (by simp)
    · rw [ite_eq_right hzy]
      exact par_vals h hnd.2 (fun w hw => hv w (by simp [hw])) z ((List.mem_cons.1 hz).resolve_left hzy)

/-- The pass at a join, with the registers one by one. -/
theorem pass_par {n0 ned : Need} (hs : Shape n0 ned) (v : Noun) (m : Regs) (hh : Holds n0 v m)
    (hd : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed ned) (hnd : (flattenNeed ned).Nodup) :
    ∃ m2, evalPass ((flattenNeed n0).map some) (flattenNeed ned) m = some m2 ∧
      Par m m2 (flattenNeed n0) (flattenNeed ned) ∧
      ∀ z, z ∉ flattenNeed ned → HoonMap.get m2 z = HoonMap.get m z := by
  obtain ⟨m2, e2, p2, f2⟩ := pass_list (flattenNeed n0) (flattenNeed ned) [] [] m hs.length
    (Holds.defd n0 v m hh) hd hnd
  simp only [List.append_nil] at e2
  refine ⟨m2, ?_, p2, f2⟩
  unfold evalPass
  split
  · rw [e2]; rfl
  · rename_i hneg
    exfalso
    apply hneg
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    simpa using hd x hx

/-! ## 2. The steps of `+meet-lax` -/

theorem emitC_eq (g : Gen TM) (b : Blob) (hd : g.drop = false) :
    emit b g = some (g.bo, { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) := by
  simp [emit, oo, emir, hd, bind, StateT.bind, pure, StateT.pure]

theorem emirC_eq (g : Gen TM) (o : Nat) (b : Blob) (hd : g.drop = false) :
    emir o b g = some ((), { g with blocks := HoonMap.put g.blocks o b }) := by
  simp [emir, hd]

theorem emitC_inv {b : Blob} {g g' : Gen TM} {o : Nat} (h : emit b g = some (o, g')) (hd : g.drop = false) :
    o = g.bo ∧ g' = { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } := by
  rw [emitC_eq g b hd] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem emirC_inv {o : Nat} {b : Blob} {g g' : Gen TM} (h : emir o b g = some ((), g')) (hd : g.drop = false) :
    g' = { g with blocks := HoonMap.put g.blocks o b } := by
  rw [emirC_eq g o b hd] at h
  cases h
  rfl

/-- `+copy-tag` that returns, in a state that emits code. -/
theorem copyTag_inv {frm : Nat} {tos : List Nat} {g g' : Gen TM} (h : copyTag frm tos g = some ((), g'))
    (hd : g.drop = false) :
    ∃ tag, HoonMap.get g.tags frm = some tag ∧
      g' = { g with tags := tos.foldl (fun m o => HoonMap.put m o tag) g.tags } := by
  have h' : (if g.drop = true then some ((), g) else
      (HoonMap.get g.tags frm).map fun region =>
        ((), ({ g with tags := tos.foldl (fun m o => HoonMap.put m o region) g.tags } : Gen TM))) =
      some ((), g') := h
  rw [ite_eq_right (by rw [hd]; simp)] at h'
  cases ht : HoonMap.get g.tags frm with
  | none => rw [ht] at h'; cases h'
  | some tag =>
    rw [ht] at h'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h'
    exact ⟨tag, rfl, h'.symm⟩

/-- `+fork-need` that returns, in a state that emits code: two copies of the need on new registers, the join,
and the two blocks that hop to it. -/
theorem forkNeed_inv {t : Need} {oin o0 o1 : Nat} {g g' : Gen TM} {t0 t1 : Need}
    (h : forkNeed t oin o0 o1 g = some ((t0, t1), g')) (hd : g.drop = false) :
    ∃ R, g.re ≤ R ∧ Shape t0 t ∧ Shape t1 t ∧ (flattenNeed t0).Nodup ∧ (flattenNeed t1).Nodup ∧
      (∀ x ∈ flattenNeed t0, x ∉ flattenNeed t1) ∧
      (∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → g.re ≤ x ∧ x < R) ∧
      g' = { g with
        re := R, bo := g.bo + 1,
        blocks := HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo
          ⟨flattenNeed t, [], Termin.hop (jmp0 oin)⟩) o0 ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, g.bo⟩⟩)
          o1 ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, g.bo⟩⟩ } := by
  unfold forkNeed at h
  obtain ⟨⟨n0, n1⟩, g51, ef, h⟩ := bindC_some h
  obtain ⟨hrest, hre, sh0, sh1, nd0, nd1, dj, hfresh⟩ := forkNeedGo_sem t g g51 n0 n1 ef
  have hd1 : g51.drop = false := by rw [hrest]; exact hd
  dsimp only at h
  obtain ⟨barg, g52, eb, h⟩ := bindC_some h
  obtain ⟨rfl, rfl⟩ := emitC_inv eb hd1
  obtain ⟨_, g53, ee0, h⟩ := bindC_some h
  have e53 := emirC_inv ee0 hd1
  subst e53
  obtain ⟨_, g54, ee1, h⟩ := bindC_some h
  have e54 := emirC_inv ee1 hd1
  subst e54
  obtain ⟨hp, hgg⟩ := pureC_some h
  cases hp
  refine ⟨g51.re, hre, sh0, sh1, nd0, nd1, dj, hfresh, ?_⟩
  rw [← hgg]
  have hb : g51.blocks = g.blocks := by rw [hrest]
  have hbo : g51.bo = g.bo := by rw [hrest]
  rw [hb, hbo, hrest]

/-- `+insert-hop` that returns, in a state that emits code: the block is a hop without parameters. -/
theorem insertHop_inv {a o1 o2 : Nat} {g g' : Gen TM} (h : insertHop a o1 o2 g = some ((), g'))
    (hd : g.drop = false) :
    ∃ b j, HoonMap.get g.blocks a = some b ∧ b.fin = Termin.hop j ∧ b.par = [] ∧
      g' = { g with
        blocks := HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
          { b with body := [], fin := Termin.hop ⟨[], o1⟩ } } := by
  have h' : (if g.drop = true then some ((), g) else
      (HoonMap.get g.blocks a).bind fun b =>
        match b.fin with
        | Termin.hop _ =>
          if b.par ≠ [] then Option.none else
          some ((), ({ g with
            blocks := HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
              { b with body := [], fin := Termin.hop ⟨[], o1⟩ } } : Gen TM))
        | _ => Option.none) = some ((), g') := h
  rw [ite_eq_right (by rw [hd]; simp)] at h'
  cases hb : HoonMap.get g.blocks a with
  | none => rw [hb] at h'; cases h'
  | some b =>
    rw [hb] at h'
    obtain ⟨par, body, fin⟩ := b
    simp only [Option.bind_some] at h'
    cases fin with
    | hop j =>
      simp only at h'
      by_cases hp : par = []
      · rw [ite_eq_right (fun hn => hn hp)] at h'
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h'
        exact ⟨_, j, rfl, rfl, hp, h'.symm⟩
      · rw [ite_eq_left hp] at h'; cases h'
    | _ => simp at h'

/-- The state after `+meet-lax` made its blocks at the block `o` (which held `b`, with the tag `tag`), for the
flag `g` and the need `t` with its copies `t0` and `t1`; `R` is `re-gen` after the copies. -/
def cutG (G : Gen TM) (o : Nat) (b : Blob) (tag : List Nat) (g : Nat) (t t0 t1 : Need) (R : Nat) : Gen TM :=
  { re := R + 1, bo := G.bo + 5, id := G.id, drop := G.drop,
    blocks := HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put G.blocks (G.bo + 3)
      ⟨flattenNeed t, [], Termin.hop (jmp0 (G.bo + 2))⟩)
      G.bo ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, G.bo + 3⟩⟩)
      (G.bo + 1) ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, G.bo + 3⟩⟩)
      (G.bo + 4) ⟨[], [], Termin.brz R (jmp0 G.bo) (jmp0 (G.bo + 1))⟩)
      (G.bo + 2) ⟨[], b.body, b.fin⟩) o { b with body := [], fin := Termin.hop ⟨[], G.bo + 4⟩ },
    tags := HoonMap.put (HoonMap.put G.tags G.bo tag) (G.bo + 1) tag,
    cond := HoonMap.put G.cond R (g, tag) }

/-- **`+meet-lax` is its blocks and its two arms**: the state `cutG`, then `+meet` from the register in the block
of flag 0 and `+meet` from the parts in the block of flag 1. -/
theorem meetLax_open {o g r : Nat} {h tt t : Need} {G G' : Gen TM}
    (hm : meetLax o g r h tt t G = some ((), G')) (hd : G.drop = false) (ho : o < G.bo) :
    ∃ (tag : List Nat) (b : Blob) (j0 : Jmp) (t0 t1 : Need) (R : Nat) (G4 : Gen TM),
      HoonMap.get G.tags o = some tag ∧ HoonMap.get G.blocks o = some b ∧ b.par = [] ∧ b.fin = Termin.hop j0 ∧
      G.re ≤ R ∧ Shape t0 t ∧ Shape t1 t ∧ (flattenNeed t0).Nodup ∧ (flattenNeed t1).Nodup ∧
      (∀ x ∈ flattenNeed t0, x ∉ flattenNeed t1) ∧
      (∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → G.re ≤ x ∧ x < R) ∧
      meet G.bo (Need.this r) t0 (cutG G o b tag g t t0 t1 R) = some ((), G4) ∧
      meet (G.bo + 1) (Need.pair h tt) t1 G4 = some ((), G') := by
  rw [meetLax] at hm
  obtain ⟨o0, g1, e1, hm⟩ := bindC_some hm
  have e1' : some (G.bo, ({ G with bo := G.bo + 1 } : Gen TM)) = some (o0, g1) := e1
  cases e1'
  obtain ⟨o1, g2, e2, hm⟩ := bindC_some hm
  have e2' : some (G.bo + 1, ({ G with bo := G.bo + 1 + 1 } : Gen TM)) = some (o1, g2) := e2
  cases e2'
  obtain ⟨oin, g3, e3, hm⟩ := bindC_some hm
  have e3' : some (G.bo + 1 + 1, ({ G with bo := G.bo + 1 + 1 + 1 } : Gen TM)) = some (oin, g3) := e3
  cases e3'
  obtain ⟨_, g4, e4, hm⟩ := bindC_some hm
  obtain ⟨tag, htag, rfl⟩ := copyTag_inv e4 hd
  have htag0 : HoonMap.get G.tags o = some tag := htag
  obtain ⟨⟨t0, t1⟩, g5, e5, hm⟩ := bindC_some hm
  obtain ⟨R, hR, sh0, sh1, nd0, nd1, hap01, hfresh, rfl⟩ := forkNeed_inv e5 hd
  dsimp only at hm
  obtain ⟨p, g6, ep, hm⟩ := bindC_some hm
  obtain ⟨tag', htag', hpe, rfl⟩ := proxy_inv ep hd
  have hpe' : R = p := hpe.symm
  subst hpe'
  have htag'' : HoonMap.get (HoonMap.put (HoonMap.put G.tags G.bo tag) (G.bo + 1) tag) o = some tag' := htag'
  rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), htag0] at htag''
  cases htag''
  obtain ⟨oif, g7, ei, hm⟩ := bindC_some hm
  obtain ⟨rfl, rfl⟩ := emitC_inv ei hd
  obtain ⟨_, g8, eh, hm⟩ := bindC_some hm
  obtain ⟨b, j0, hb, hfin, hpar, rfl⟩ := insertHop_inv eh hd
  have hb' : HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put G.blocks (G.bo + 1 + 1 + 1)
      ⟨flattenNeed t, [], Termin.hop (jmp0 (G.bo + 1 + 1))⟩)
      G.bo ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, G.bo + 1 + 1 + 1⟩⟩)
      (G.bo + 1) ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, G.bo + 1 + 1 + 1⟩⟩)
      (G.bo + 1 + 1 + 1 + 1) ⟨[], [], Termin.brz R (jmp0 G.bo) (jmp0 (G.bo + 1))⟩) o = some b := hb
  rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
    HoonMap.get_put, ite_eq_right (by omega)] at hb'
  obtain ⟨_, G4, hm0, hm1⟩ := bindC_some hm
  exact ⟨tag, b, j0, t0, t1, R, G4, htag0, hb', hpar, hfin, hR, sh0, sh1, nd0, nd1, hap01, hfresh, hm0, hm1⟩

theorem cutG_blocks (G : Gen TM) (o : Nat) (b : Blob) (tag : List Nat) (g : Nat) (t t0 t1 : Need) (R : Nat)
    (x : Nat) : HoonMap.get (cutG G o b tag g t t0 t1 R).blocks x =
      if x = o then some { b with body := [], fin := Termin.hop ⟨[], G.bo + 4⟩ } else
      if x = G.bo + 2 then some ⟨[], b.body, b.fin⟩ else
      if x = G.bo + 4 then some ⟨[], [], Termin.brz R (jmp0 G.bo) (jmp0 (G.bo + 1))⟩ else
      if x = G.bo + 1 then some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, G.bo + 3⟩⟩ else
      if x = G.bo then some ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, G.bo + 3⟩⟩ else
      if x = G.bo + 3 then some ⟨flattenNeed t, [], Termin.hop (jmp0 (G.bo + 2))⟩ else HoonMap.get G.blocks x := by
  simp only [cutG, HoonMap.get_put]

/-- (DEFS) of the cut: the join has the registers of `t` as its parameters, the block `in` holds what `o` held,
and no other new block defines a register. -/
theorem cut_dfs {G : Gen TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    (hok : GOK G) (hb : HoonMap.get G.blocks o = some b) (hpar : b.par = []) (hR : G.re ≤ R)
    (ht : ∀ x ∈ flattenNeed t, x < G.re ∧ HoonMap.get G.cond x = none) :
    DefsG G (cutG G o b tag g t t0 t1 R) (fun x => x ∈ flattenNeed t) := by
  intro x hx hn hN o' b' hb' d hd
  obtain ⟨s, rfl, hs⟩ := hok
  have hu : ∀ y, y < s.g.re → unproxy (cutG s.g o b tag g t t0 t1 R).cond y = unproxy s.g.cond y := fun y hy =>
    unproxy_put_ne _ _ _ _ _ (by omega)
  rw [cutG_blocks] at hb'
  split at hb'
  · cases hb'; simp [Opt.blockDefs, hpar] at hd
  · split at hb'
    · cases hb'
      have hd' : d ∈ b.par ++ Opt.blockDefs b := by
        have hd : d ∈ Opt.blockDefs b := by simpa [Opt.blockDefs, hpar] using hd
        exact List.mem_append_right _ hd
      rw [hu d (hs.defs o b hb d hd')]; exact hN o b hb d hd'
    · split at hb'
      · cases hb'; simp [Opt.blockDefs] at hd
      · split at hb'
        · cases hb'; simp [Opt.blockDefs] at hd
        · split at hb'
          · cases hb'; simp [Opt.blockDefs] at hd
          · split at hb'
            · cases hb'
              have hd' : d ∈ flattenNeed t := by simpa [Opt.blockDefs] using hd
              rw [hu d (ht d hd').1, unproxy_fix (ht d hd').2]
              exact fun e => hn (e ▸ hd')
            · rw [hu d (hs.defs o' b' hb' d hd)]; exact hN o' b' hb' d hd

/-- No block of the cut defines a register that stands for a new register (for `MPre.tnd` of the two arms of
`+meet-lax`: the copies of the need are new registers). -/
theorem cut_noDB_new {G : Gen TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    (hok : GOK G) (hb : HoonMap.get G.blocks o = some b) (hpar : b.par = []) (hR : G.re ≤ R)
    (ht : ∀ x ∈ flattenNeed t, x < G.re ∧ HoonMap.get G.cond x = none) {x : Nat} (hx : G.re ≤ x) :
    NoDB (cutG G o b tag g t t0 t1 R) x := by
  intro o' b' hb' d hd
  obtain ⟨s, rfl, hs⟩ := hok
  have hu : ∀ y, y < s.g.re → unproxy (cutG s.g o b tag g t t0 t1 R).cond y = unproxy s.g.cond y := fun y hy =>
    unproxy_put_ne _ _ _ _ _ (by omega)
  have old : ∀ o1 b1, HoonMap.get s.g.blocks o1 = some b1 → ∀ d ∈ b1.par ++ Opt.blockDefs b1,
      unproxy (cutG s.g o b tag g t t0 t1 R).cond d ≠ x := fun o1 b1 h1 d hd => by
    have h2 := hs.defs o1 b1 h1 d hd
    rw [hu d h2]
    have := unproxy_lt' hs h2
    omega
  rw [cutG_blocks] at hb'
  split at hb'
  · cases hb'; simp [Opt.blockDefs, hpar] at hd
  · split at hb'
    · cases hb'
      have hd' : d ∈ b.par ++ Opt.blockDefs b := by
        have hd : d ∈ Opt.blockDefs b := by simpa [Opt.blockDefs, hpar] using hd
        exact List.mem_append_right _ hd
      exact old o b hb d hd'
    · split at hb'
      · cases hb'; simp [Opt.blockDefs] at hd
      · split at hb'
        · cases hb'; simp [Opt.blockDefs] at hd
        · split at hb'
          · cases hb'; simp [Opt.blockDefs] at hd
          · split at hb'
            · cases hb'
              have hd' : d ∈ flattenNeed t := by simpa [Opt.blockDefs] using hd
              rw [hu d (ht d hd').1, unproxy_fix (ht d hd').2]
              have := (ht d hd').1
              omega
            · exact old o' b' hb' d hd

/-! ## 3. A well formed state with blocks in front of what one block held -/

/-- **A well formed state stays well formed** when a block `o` that is no block of a bond gets new blocks in
front of what it held: `o` jumps to new blocks only, a new block jumps to new blocks of a lower rank `rk` or where
`o` jumped, and every other old block is as it was.  The soft calls and the soft labels are the same. -/
theorem StOK_cut {s s' : GenSf TM} (h : StOK s) (o : Nat) (bo : Blob) (hbo : HoonMap.get s.g.blocks o = some bo)
    (hd : s'.g.drop = false) (hbol : s.g.bo ≤ s'.g.bo) (hre : s.g.re ≤ s'.g.re)
    (hcond : ∀ k e, HoonMap.get s'.g.cond k = some e → k < s'.g.re ∧ e.1 < s'.g.re)
    (hcn : ∀ r, r < s.g.re → HoonMap.get s.g.cond r = none → HoonMap.get s'.g.cond r = none)
    (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) (hno : HoonMap.get s.soft o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o)
    (hkeep : ∀ x, (HoonMap.get s.g.blocks x).isSome = true → (HoonMap.get s'.g.blocks x).isSome = true)
    (rk : Nat → Nat) (hrk : ∀ x, rk x < 5)
    (hb : ∀ x b, HoonMap.get s'.g.blocks x = some b →
      (x ≠ o ∧ HoonMap.get s.g.blocks x = some b) ∨
      ((x = o ∨ (s.g.bo ≤ x ∧ x < s'.g.bo)) ∧
        (∀ t ∈ finTargets b.fin, (s.g.bo ≤ t ∧ t < s'.g.bo ∧ (x = o ∨ rk t < rk x)) ∨
          (x ≠ o ∧ t ∈ finTargets bo.fin)) ∧
        (∀ y ∈ b.par ++ Opt.blockDefs b, y < s'.g.re) ∧
        ∀ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, y < s'.g.re))
    (htagl : ∀ x t, HoonMap.get s'.g.tags x = some t → x < s'.g.bo)
    (htg : (HoonMap.get s.g.tags o).isSome = true)
    (htags : ∀ x, x ≠ o → x < s.g.bo → (HoonMap.get s'.g.tags x).isSome = true →
      (HoonMap.get s.g.tags x).isSome = true) : StOK s' := by
  obtain ⟨rank, hrank, hrankS⟩ := h.acyc
  have ho : o < s.g.bo := (h.lab o bo hbo).1
  obtain ⟨rank', hr'⟩ : ∃ rank' : Nat → Nat, ∀ x, rank' x =
      if x = o then 6 * rank o + 5 else if s.g.bo ≤ x then 6 * rank o + rk x else 6 * rank x := ⟨_, fun _ => rfl⟩
  have r_o : rank' o = 6 * rank o + 5 := by rw [hr', ite_eq_left rfl]
  have r_new : ∀ x, s.g.bo ≤ x → rank' x = 6 * rank o + rk x := fun x hx => by
    rw [hr', ite_eq_right (by omega), ite_eq_left hx]
  have r_old : ∀ x, x ≠ o → x < s.g.bo → rank' x = 6 * rank x := fun x h1 h2 => by
    rw [hr', ite_eq_right h1, ite_eq_right (by omega)]
  refine ⟨hd, ?_, ⟨rank', ?_, ?acycS⟩, ?_, hcond, ?_,
    fun l p hp => by rw [hso]; rw [hsp] at hp; exact h.sofp l p hp, htagl,
    h.dom.blocks hbol hso hsp (fun x b' hb' => by
      rcases hb x b' hb' with ⟨hxo, h1⟩ | ⟨_, h2, _⟩
      · exact Or.inl ⟨b', h1, rfl, htags x hxo (h.lab x b' h1).1⟩
      · refine Or.inr (fun t ht => ?_)
        rcases h2 t ht with ⟨h3, _⟩ | ⟨_, h3⟩
        · exact h.soft_none h3
        · exact h.dom.tag o bo hbo htg t h3)
      (h.dom.shape.mono (fun k c' hc' => ⟨c', by rw [← hso]; exact hc', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun k c hc x hx b hxb => by
          have hxo : x ≠ o := by
            intro e
            rcases hx with rfl | rfl | rfl | ⟨hk2, rfl⟩
            · have := (h.dom.shape k c hc).htag
              rw [e] at this; rw [this] at htg; cases htg
            · rw [e] at hc; rw [hno] at hc; cases hc
            · have := (h.dom.shape k c hc).ltag
              rw [e] at this; rw [this] at htg; cases htg
            · have := (h.dom.shape k c hc).ptag hk2
              rw [e] at this; rw [this] at htg; cases htg
          have hk := hkeep x (by rw [hxb]; rfl)
          cases hx' : HoonMap.get s'.g.blocks x with
          | none => rw [hx'] at hk; cases hk
          | some b' =>
            rcases hb x b' hx' with ⟨_, h1⟩ | ⟨h2, _⟩
            · rw [hxb] at h1; cases h1; exact ⟨b, rfl, rfl, rfl⟩
            · rcases h2 with h2 | ⟨h2, _⟩
              · exact absurd h2 hxo
              · exact absurd (h.lab x b hxb).1 (Nat.not_lt.2 h2))
        (fun k c hc x hx hn => by
          have hxo : x ≠ o := fun e => by rw [e] at hn; rw [hn] at htg; cases htg
          have hlt : x < s.g.bo := by
            rcases hx with rfl | rfl | ⟨_, rfl⟩
            · exact h.head_lt hc
            · exact h.last_lt hc
            · exact h.plain_lt hc
          cases ht : HoonMap.get s'.g.tags x with
          | none => rfl
          | some t =>
            have := htags x hxo hlt (by rw [ht]; rfl)
            rw [hn] at this; cases this)
        (fun k c hc r hr hn => hcn r (by
          rcases hr with hr | ⟨hk0, hr⟩
          · exact h.ned_lt k c hc r hr
          · exact (h.soft.regs k c hc).2 hk0 r hr) hn)
        (fun k c hc b hxb => by
          have hk' := hkeep c.plain (by rw [hxb]; rfl)
          cases hx' : HoonMap.get s'.g.blocks c.plain with
          | none => rw [hx'] at hk'; cases hk'
          | some b' =>
            rcases hb c.plain b' hx' with ⟨_, h1⟩ | ⟨h2, _⟩
            · rw [hxb] at h1; cases h1; rfl
            · rcases h2 with h2 | ⟨h2, _⟩
              · exact absurd h2 (hpo k c hc)
              · exact absurd (h.lab c.plain b hxb).1 (Nat.not_lt.2 h2))
        (fun k c hc b' hb' p hp' => by
          rcases hb k b' hb' with ⟨_, h1⟩ | ⟨h2, _⟩
          · exact Or.inr ⟨b', h1, hp'⟩
          · rcases h2 with h2 | ⟨h2, _⟩
            · rw [h2, hno] at hc; cases hc
            · rw [h.soft_none h2] at hc; cases hc)
        (fun k c hc b hxb => by
          -- `last` has no tag ((SHAPE)), the block that is cut has one
          have hlo : c.last ≠ o := fun e => by
            have := (h.dom.shape k c hc).ltag
            rw [e] at this; rw [this] at htg; cases htg
          have hk' := hkeep c.last (by rw [hxb]; rfl)
          cases hx' : HoonMap.get s'.g.blocks c.last with
          | none => rw [hx'] at hk'; cases hk'
          | some b' =>
            rcases hb c.last b' hx' with ⟨_, h1⟩ | ⟨h2, _⟩
            · rw [hxb] at h1; cases h1; rfl
            · rcases h2 with h2 | ⟨h2, _⟩
              · exact absurd h2 hlo
              · exact absurd (h.lab c.last b hxb).1 (Nat.not_lt.2 h2))
        (fun k c hc hk2 ep body ha b hxb hn => by
          -- the epilogue has no tag ((EPI-TAG)), the block that is cut has one
          have heo : ep ≠ o := fun e => by rw [e] at hn; rw [hn] at htg; cases htg
          refine ⟨?_, ?_⟩
          · have hk' := hkeep ep (by rw [hxb]; rfl)
            cases hx' : HoonMap.get s'.g.blocks ep with
            | none => rw [hx'] at hk'; cases hk'
            | some b' =>
              rcases hb ep b' hx' with ⟨_, h1⟩ | ⟨h2, _⟩
              · rw [hxb] at h1; cases h1; exact ⟨[], rfl⟩
              · rcases h2 with h2 | ⟨h2, _⟩
                · exact absurd h2 heo
                · exact absurd (h.lab ep b hxb).1 (Nat.not_lt.2 h2)
          · cases ht : HoonMap.get s'.g.tags ep with
            | none => rfl
            | some t =>
              have := htags ep heo (h.soft.epi k c hc hk2 ep body ha) (by rw [ht]; rfl)
              rw [hn] at this; cases this)),
    h.soft.mono hso hsp hbol hre hkeep ?softl,
    zero_keep h.zero hbol (fun x b hb' => by
      rcases hb x b hb' with ⟨_, h1⟩ | ⟨h2 | h2, _⟩
      · exact Or.inl (by rw [h1]; rfl)
      · exact Or.inl (by rw [h2, hbo]; rfl)
      · exact Or.inr h2.1)⟩
  case acycS =>
    intro x e he hk
    rw [hso] at he
    have hx : x < s.g.bo := h.key_lt he
    have hxo : x ≠ o := fun e' => by rw [e', hno] at he; cases he
    have ht := h.soft.out x e he hk
    have rt := hrankS x e he hk
    rw [r_old x hxo hx]
    by_cases hto : e.out = o
    · rw [hto, r_o]; rw [hto] at rt; omega
    · rw [r_old _ hto ht]; omega
  case softl =>
    intro l hl hn
    cases hg : HoonMap.get s'.g.blocks l with
    | none => rfl
    | some b =>
      rcases hb l b hg with ⟨_, h1⟩ | ⟨h1, _⟩
      · rw [hn] at h1; cases h1
      · rcases h1 with rfl | h1
        · rw [hbo] at hn; cases hn
        · omega
  · intro x b hx
    rcases hb x b hx with ⟨_, hold⟩ | ⟨hx', ht, _, _⟩
    · have := h.lab x b hold
      exact ⟨by omega, fun t ht => by have := this.2 t ht; omega⟩
    · refine ⟨by rcases hx' with rfl | h' <;> omega, fun t htt => ?_⟩
      rcases ht t htt with ⟨_, b', _⟩ | ⟨_, hin⟩
      · exact b'
      · have := (h.lab o bo hbo).2 t hin; omega
  · intro x b hx t ht
    rcases hb x b hx with ⟨hxo, hold⟩ | ⟨hx', htg, _, _⟩
    · have lt := h.lab x b hold
      have rt := hrank x b hold t ht
      rw [r_old x hxo lt.1]
      by_cases hto : t = o
      · subst hto; rw [r_o]; omega
      · rw [r_old t hto (lt.2 t ht)]; omega
    · rcases htg t ht with ⟨a, _, c⟩ | ⟨hxo, hin⟩
      · rw [r_new t a]
        have := hrk t
        rcases hx' with rfl | hx'
        · rw [r_o]; omega
        · rw [r_new x hx'.1]
          rcases c with rfl | c
          · omega
          · omega
      · have lt := (h.lab o bo hbo).2 t hin
        have rt := hrank o bo hbo t hin
        have hto : t ≠ o := fun e => by rw [e] at rt; omega
        rw [r_old t hto lt]
        rcases hx' with rfl | hx'
        · exact (hxo rfl).elim
        · rw [r_new x hx'.1]; omega
  · intro x b hx y hy
    rcases hb x b hx with ⟨_, hold⟩ | ⟨_, _, h3, _⟩
    · have := h.defs x b hold y hy; omega
    · exact h3 y hy
  · intro x b hx y hy
    rcases hb x b hx with ⟨_, hold⟩ | ⟨_, _, _, h4⟩
    · have := h.uses x b hold y hy; omega
    · exact h4 y hy

/-- The ranks of the new blocks of `+meet-lax`: the test, the two blocks, the join, the block of the old body. -/
def cutRk (B x : Nat) : Nat :=
  if x = B + 4 then 4 else if x = B ∨ x = B + 1 then 3 else if x = B + 3 then 2 else 1

theorem cutRk_lt (B x : Nat) : cutRk B x < 5 := by
  unfold cutRk; split
  · omega
  · split
    · omega
    · split <;> omega

theorem cutRk_4 (B : Nat) : cutRk B (B + 4) = 4 := by simp [cutRk]
theorem cutRk_0 (B : Nat) : cutRk B B = 3 := by simp [cutRk]
theorem cutRk_1 (B : Nat) : cutRk B (B + 1) = 3 := by simp [cutRk]
theorem cutRk_3 (B : Nat) : cutRk B (B + 3) = 2 := by simp [cutRk]
theorem cutRk_2 (B : Nat) : cutRk B (B + 2) = 1 := by simp [cutRk]

/-- (BLK-CEL) of the cut: the old body moves to the block `in` as it is, the join has the
registers of `t` as its parameters (no proxies), the other new blocks are empty, and the new proxy reads the
flag `g`, a register of the state that is no proxy. -/
theorem cutG_blkCel {s s' : GenSf TM} (h : BlkCel s) (hok : Lab s) {o : Nat} {b : Blob}
    {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks)
    (ec : s'.g.cond = HoonMap.put s.g.cond R (g, tag))
    (hb : HoonMap.get s.g.blocks o = some b)
    (hdefs : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hcond : ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re)
    (hg : g < s.g.re) (hR : s.g.re ≤ R) (hgc : HoonMap.get s.g.cond g = none)
    (htc : ∀ x ∈ flattenNeed t, x < s.g.re ∧ HoonMap.get s.g.cond x = none) : BlkCel s' := by
  have gb := fun x => (congrArg (fun m => HoonMap.get m x) e).trans (cutG_blocks s.g o b tag g t t0 t1 R x)
  have key : ∀ x, x < s.g.re → HoonMap.get s'.g.cond x = HoonMap.get s.g.cond x := fun x hx => by
    rw [ec, HoonMap.get_put, ite_eq_right (by omega)]
  have cls : ∀ x bx, HoonMap.get s'.g.blocks x = some bx →
      (bx.par = b.par ∧ bx.body = []) ∨ (bx.par = [] ∧ bx.body = b.body) ∨ (bx.par = [] ∧ bx.body = []) ∨
      (bx.par = flattenNeed t ∧ bx.body = []) ∨ HoonMap.get s.g.blocks x = some bx := by
    intro x bx hg
    rw [gb] at hg
    split at hg
    · cases hg; exact Or.inl ⟨rfl, rfl⟩
    · split at hg
      · cases hg; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · split at hg
        · cases hg; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · split at hg
          · cases hg; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · split at hg
            · cases hg; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · split at hg
              · cases hg; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr hg)))
  have old : ∀ d, d ∈ Opt.blockDefs b → HoonMap.get s'.g.cond d = none := fun d hd => by
    rw [key d (hdefs o b hb d (List.mem_append_right _ hd))]; exact h.pdef o b hb d hd
  have hsub : BySub s → BySub s' := fun hs => hs.mono fun x bx hx => by
    by_cases hxo : x = o
    · subst hxo
      rw [hb] at hx; cases hx
      exact ⟨s.g.bo + 2, ⟨[], b.body, b.fin⟩, [], by
        rw [gb, ite_eq_right (by have := (hok _ b hb).1; omega), ite_eq_left rfl], fun _ => rfl, rfl⟩
    · have := (hok x bx hx).1
      exact ⟨x, bx, [], by
        rw [gb, ite_eq_right hxo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hx, fun _ => rfl, rfl⟩
  refine ⟨fun x bx hg d hd => ?_, fun k e hk => ?_, fun x bx hg => ?_⟩
  · have hd' : d ∈ bx.par ∨ d ∈ bx.body.filterMap Opt.aliasDst := List.mem_append.1 hd
    rcases cls x bx hg with ⟨hp, hbd⟩ | ⟨hp, hbd⟩ | ⟨hp, hbd⟩ | ⟨hp, hbd⟩ | hold
    · rw [hp, hbd] at hd'
      rcases hd' with hd' | hd'
      · exact old d (List.mem_append_left _ hd')
      · cases hd'
    · rw [hp, hbd] at hd'
      rcases hd' with hd' | hd'
      · cases hd'
      · exact old d (List.mem_append_right _ hd')
    · rw [hp, hbd] at hd'
      rcases hd' with hd' | hd' <;> cases hd'
    · rw [hp, hbd] at hd'
      rcases hd' with hd' | hd'
      · rw [key d (htc d hd').1]; exact (htc d hd').2
      · cases hd'
    · rw [key d (hdefs x bx hold d (List.mem_append_right _ hd))]; exact h.pdef x bx hold d hd
  · rw [ec, HoonMap.get_put] at hk
    split at hk
    · cases hk
      show HoonMap.get s'.g.cond g = none
      rw [key g hg]; exact hgc
    · rw [key _ (hcond k e hk).2]; exact h.pbase k e hk
  · rcases cls x bx hg with ⟨_, hbd⟩ | ⟨_, hbd⟩ | ⟨_, hbd⟩ | ⟨_, hbd⟩ | hold
    · rw [hbd]; exact BodyCel.nil _
    · rw [hbd]; exact (h.cel o b hb).state hsub
    · rw [hbd]; exact BodyCel.nil _
    · rw [hbd]; exact BodyCel.nil _
    · exact (h.cel x bx hold).state hsub

/-! ### The cut and the texts (K), (M) of the mono `&` `cel`

`cutG_celKeep`: (K) across the cut, with no hypothesis (`o` has no op behind it).  `cutG_celLab`: every new block
is guarded when the body that `o` held is.  `cutG_monoC`: (M) across the cut when the body that `o` held is
guarded ((G): `o` is the block of an entry of a goal).  A cut of a mono block would not keep (M): its body would
move under a fresh label that the join reaches by a `%hop`. -/

/-- The blocks of the cut, read through a state whose blocks are those of `cutG`. -/
private theorem cut_get {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need}
    {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) (x : Nat) :
    HoonMap.get s'.g.blocks x =
      if x = o then some { b with body := [], fin := Termin.hop ⟨[], s.g.bo + 4⟩ } else
      if x = s.g.bo + 2 then some ⟨[], b.body, b.fin⟩ else
      if x = s.g.bo + 4 then some ⟨[], [], Termin.brz R (jmp0 s.g.bo) (jmp0 (s.g.bo + 1))⟩ else
      if x = s.g.bo + 1 then some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, s.g.bo + 3⟩⟩ else
      if x = s.g.bo then some ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, s.g.bo + 3⟩⟩ else
      if x = s.g.bo + 3 then some ⟨flattenNeed t, [], Termin.hop (jmp0 (s.g.bo + 2))⟩ else
        HoonMap.get s.g.blocks x :=
  (congrArg (fun m => HoonMap.get m x) e).trans (cutG_blocks s.g o b tag g t t0 t1 R x)

/-- What a block of the cut is: an old block as it was, the block that holds what `o` held, or a block with no
op whose targets are new labels. -/
private theorem cut_cases {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need}
    {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) {x : Nat} {bx : Blob}
    (hg : HoonMap.get s'.g.blocks x = some bx) :
    (x ≠ o ∧ HoonMap.get s.g.blocks x = some bx) ∨
    (x = s.g.bo + 2 ∧ bx.body = b.body ∧ bx.fin = b.fin) ∨
    (bx.body = [] ∧ ∀ y ∈ finTargets bx.fin, s.g.bo ≤ y) := by
  rw [cut_get e] at hg
  split at hg
  · cases hg
    exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets] at hy; omega⟩)
  · rename_i hxo
    split at hg
    · rename_i hx
      cases hg
      exact Or.inr (Or.inl ⟨hx, rfl, rfl⟩)
    · split at hg
      · cases hg
        exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets, jmp0] at hy; omega⟩)
      · split at hg
        · cases hg
          exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets] at hy; omega⟩)
        · split at hg
          · cases hg
            exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets] at hy; omega⟩)
          · split at hg
            · cases hg
              exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets, jmp0] at hy; omega⟩)
            · exact Or.inl ⟨hxo, hg⟩

/-- **(K) across the cut of `+meet-lax`**: the block `o` has no op behind the cut and every other old block is as
it was.  No hypothesis on what `o` held. -/
theorem cutG_celKeep {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) : CelKeep s s' := by
  refine CelKeep.step fun x bx hx hg => ?_
  rcases cut_cases e hg with ⟨-, hold⟩ | ⟨hx2, -, -⟩ | ⟨hnil, -⟩
  · exact Or.inr ⟨[], bx, hold, rfl, opsCel_nil⟩
  · omega
  · exact Or.inl (by rw [hnil]; exact opsCel_nil)

/-- **(PAR-KEEP) across the cut of `+meet-lax`**: the block `o` keeps its parameters (none) and every other old
block is as it was. -/
theorem cutG_parKeep {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) (hpar : b.par = []) :
    ParKeep s s' := by
  refine ParKeep.step fun x bx hx hg => ?_
  rw [cut_get e] at hg
  split at hg
  · cases hg
    exact Or.inl hpar
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hg
    exact Or.inr ⟨bx, hg, rfl⟩

/-- **Every label at or above the old `bo-gen` is guarded behind the cut**, when the body that `o` held is. -/
theorem cutG_celLab {s s' : GenSf TM} (hl : Lab s) {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks)
    (hcl : OpsCel b.body) {x : Nat} (hx : s.g.bo ≤ x) : CelLab s' x := by
  intro bx hg
  rcases cut_cases e hg with ⟨-, hold⟩ | ⟨-, hb, -⟩ | ⟨hnil, -⟩
  · exact absurd (hl x bx hold).1 (by omega)
  · rw [hb]; exact hcl
  · rw [hnil]; exact opsCel_nil

/-- **(M) across the cut of `+meet-lax`**, when the body that `o` held is guarded.  `hu` is `StOK.uses` (the
registers that a block reads are below `re-gen`): the proxy of the flag is the fresh register `R`. -/
theorem cutG_monoC {s s' : GenSf TM} (h : MonoC s) (hl : Lab s) {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks)
    (ec : s'.g.cond = HoonMap.put s.g.cond R (g, tag))
    (hb : HoonMap.get s.g.blocks o = some b) (hcl : OpsCel b.body) (hR : s.g.re ≤ R)
    (hu : ∀ x bx, HoonMap.get s.g.blocks x = some bx → ∀ r ∈ bx.body.flatMap Opt.poleRegs, r < s.g.re) :
    MonoC s' := by
  refine h.step (fun x bx r hbx hr hn => ?_) fun x bx hg => ?_
  · rw [ec, HoonMap.get_put, ite_eq_right (by have := hu x bx hbx r hr; omega)]
    exact hn
  · rcases cut_cases e hg with ⟨-, hold⟩ | ⟨-, hbd, hfin⟩ | ⟨hnil, htg⟩
    · exact Or.inl hold
    · exact Or.inr ⟨by rw [hbd]; exact hcl, Or.inl ⟨o, b, hb, hfin⟩⟩
    · exact Or.inr ⟨by rw [hnil]; exact opsCel_nil, Or.inr fun y hy => cutG_celLab hl e hcl (htg y hy)⟩

/-- **(RAW-ONCE) across the cut of `+meet-lax`**: what `o` held moves to the block `in`; the join has the registers of
`t` as its parameters, and no block of the state defines one of them (`hfr`); the other new blocks, and `o`, define
nothing. -/
theorem cutG_rawOnce {s s' : GenSf TM} (h : RawOnceB s) (hok : Lab s) {o : Nat} {b : Blob}
    {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks)
    (hb : HoonMap.get s.g.blocks o = some b) (hbp : b.par = [])
    (hfr : DefFresh s (flattenNeed t)) : RawOnceB s' := by
  have gb := fun x => (congrArg (fun m => HoonMap.get m x) e).trans (cutG_blocks s.g o b tag g t t0 t1 R x)
  have cs : ∀ x b', HoonMap.get s'.g.blocks x = some b' →
      (x = o ∧ b' = { b with body := [], fin := Termin.hop ⟨[], s.g.bo + 4⟩ }) ∨
      (x = s.g.bo + 2 ∧ b' = ⟨[], b.body, b.fin⟩) ∨
      (x = s.g.bo + 3 ∧ b' = ⟨flattenNeed t, [], Termin.hop (jmp0 (s.g.bo + 2))⟩) ∨
      (b'.par = [] ∧ b'.body = []) ∨
      (x ≠ o ∧ x < s.g.bo ∧ HoonMap.get s.g.blocks x = some b') := by
    intro x b' hg
    rw [gb] at hg
    by_cases h0 : x = o
    · rw [ite_eq_left h0] at hg; exact Or.inl ⟨h0, (Option.some.inj hg).symm⟩
    rw [ite_eq_right h0] at hg
    by_cases h2 : x = s.g.bo + 2
    · rw [ite_eq_left h2] at hg; exact Or.inr (Or.inl ⟨h2, (Option.some.inj hg).symm⟩)
    rw [ite_eq_right h2] at hg
    by_cases h4 : x = s.g.bo + 4
    · rw [ite_eq_left h4] at hg; cases hg; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [ite_eq_right h4] at hg
    by_cases h1 : x = s.g.bo + 1
    · rw [ite_eq_left h1] at hg; cases hg; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [ite_eq_right h1] at hg
    by_cases hbo : x = s.g.bo
    · rw [ite_eq_left hbo] at hg; cases hg; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [ite_eq_right hbo] at hg
    by_cases h3 : x = s.g.bo + 3
    · rw [ite_eq_left h3] at hg; exact Or.inr (Or.inr (Or.inl ⟨h3, (Option.some.inj hg).symm⟩))
    rw [ite_eq_right h3] at hg
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, (hok x b' hg).1, hg⟩)))
  have fv : ∀ x y, (if x = s.g.bo + 2 then some o else if x ≠ o ∧ x < s.g.bo then some x else none) = some y →
      (x = s.g.bo + 2 ∧ y = o) ∨ (x ≠ o ∧ x < s.g.bo ∧ y = x) := by
    intro x y h'
    by_cases c : x = s.g.bo + 2
    · rw [ite_eq_left c] at h'; exact Or.inl ⟨c, (Option.some.inj h').symm⟩
    · rw [ite_eq_right c] at h'
      by_cases c2 : x ≠ o ∧ x < s.g.bo
      · rw [ite_eq_left c2] at h'; exact Or.inr ⟨c2.1, c2.2, (Option.some.inj h').symm⟩
      · rw [ite_eq_right c2] at h'; cases h'
  have ho : o < s.g.bo := (hok o b hb).1
  refine h.ofMap (fun x => if x = s.g.bo + 2 then some o else if x ≠ o ∧ x < s.g.bo then some x else none)
    (fun x => if x = s.g.bo + 3 then flattenNeed t else [])
    (fun x b' hg => ?_) (fun x b' hg r hr => ?_) (fun x x' x0 _ _ e1 e2 => ?_) (fun x _ => ?_)
    (fun x x' r _ _ hr hr' => ?_)
  · rcases cs x b' hg with ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨hp, hbd⟩ | ⟨_, _, hg0⟩
    · rw [e2]; exact blkOnceB_nil _ _
    · rw [e2]; exact blkOnceB_ops _ (h.blk o b hb).1
    · rw [e2]; exact blkOnceB_nil _ _
    · unfold BlkOnceB
      rw [hp, hbd]
      exact ⟨List.nodup_nil, fun _ h' => by cases h'⟩
    · exact h.blk x b' hg0
  · rcases cs x b' hg with ⟨_, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨hp, hbd⟩ | ⟨h0, hlt, hg0⟩
    · rw [e2] at hr; simp [Opt.blockDefs, hbp] at hr
    · refine Or.inr ⟨o, b, ?_, hb, ?_⟩
      · show (if x = s.g.bo + 2 then some o else if x ≠ o ∧ x < s.g.bo then some x else none) = some o
        rw [ite_eq_left e1]
      · rw [e2] at hr
        unfold Opt.blockDefs at hr ⊢
        rw [hbp]; exact hr
    · refine Or.inl ?_
      show r ∈ (if x = s.g.bo + 3 then flattenNeed t else [])
      rw [ite_eq_left e1]
      rw [e2] at hr
      simpa [Opt.blockDefs] using hr
    · simp [Opt.blockDefs, hp, hbd] at hr
    · refine Or.inr ⟨x, b', ?_, hg0, hr⟩
      show (if x = s.g.bo + 2 then some o else if x ≠ o ∧ x < s.g.bo then some x else none) = some x
      rw [ite_eq_right (by omega), ite_eq_left ⟨h0, hlt⟩]
  · rcases fv x x0 e1 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases fv x' x0 e2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ <;> omega
  · show DefFresh s (if x = s.g.bo + 3 then flattenNeed t else [])
    by_cases c : x = s.g.bo + 3
    · rw [ite_eq_left c]; exact hfr
    · rw [ite_eq_right c]; exact defFresh_nil s
  · have hr1 : r ∈ (if x = s.g.bo + 3 then flattenNeed t else []) := hr
    have hr2 : r ∈ (if x' = s.g.bo + 3 then flattenNeed t else []) := hr'
    by_cases c : x = s.g.bo + 3
    · by_cases c' : x' = s.g.bo + 3
      · omega
      · rw [ite_eq_right c'] at hr2; cases hr2
    · rw [ite_eq_right c] at hr1; cases hr1

/-- (BLK-SHAPE) the cut of `+meet-lax` (`cutG`): the block `o` (without parameters, `meetLax_open`) is cut: `o`
hops to the test of the flag, the test goes to two blocks that hop with the registers of their copy of the need
to the join, the join hops to the block that holds what `o` held.  Owed by the caller: the registers of the need
are distinct; `arity` is `Shape.length`. -/
theorem cutG_shape {s s' : GenSf TM} (h : BlkShape s) (hok : Lab s) {o : Nat} {b : Blob}
    {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks)
    (hb : HoonMap.get s.g.blocks o = some b) (hbp : b.par = []) (hnd : (flattenNeed t).Nodup)
    (sh0 : Shape t0 t) (sh1 : Shape t1 t) (hC : BlkCel s')
    (hM : (∀ t, HoonMap.get s'.soft t = none) → MonoC s') (hO : RawOnceB s') :
    BlkShape s' := by
  have ho : o < s.g.bo := (hok o b hb).1
  have gb := fun x => (congrArg (fun m => HoonMap.get m x) e).trans (cutG_blocks s.g o b tag g t t0 t1 R x)
  have nsm : ∀ l : List Nat, Option.none ∉ l.map some := by
    intro l hm
    obtain ⟨x, _, hx⟩ := List.mem_map.1 hm
    cases hx
  have g2 : HoonMap.get s'.g.blocks (s.g.bo + 2) = some ⟨[], b.body, b.fin⟩ := by
    rw [gb, ite_eq_right (by omega), ite_eq_left rfl]
  have g4 : HoonMap.get s'.g.blocks (s.g.bo + 4) = some ⟨[], [], Termin.brz R (jmp0 s.g.bo) (jmp0 (s.g.bo + 1))⟩ := by
    rw [gb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have g1 : HoonMap.get s'.g.blocks (s.g.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, s.g.bo + 3⟩⟩ := by
    rw [gb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have g0 : HoonMap.get s'.g.blocks s.g.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, s.g.bo + 3⟩⟩ := by
    rw [gb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have g3 : HoonMap.get s'.g.blocks (s.g.bo + 3) = some ⟨flattenNeed t, [], Termin.hop (jmp0 (s.g.bo + 2))⟩ := by
    rw [gb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
  have nil : ∀ {k : Nat} {bk : Blob}, HoonMap.get s'.g.blocks k = some bk → bk.par = [] →
      ∀ b2, HoonMap.get s'.g.blocks k = some b2 → b2.par = [] := by
    intro k bk hk hp b2 h2
    rw [hk] at h2
    cases h2
    exact hp
  refine h.cut hok o b hb ?_ ?_ hC hM hO
  · intro x hx
    rw [gb]
    repeat' split
    all_goals first
      | rfl
      | exact hx
  · intro x bx hg
    rw [gb] at hg
    split at hg
    · rename_i ex
      cases hg
      exact Or.inr ⟨Or.inl ⟨ex, rfl⟩, Or.inr (newOK_hop (t := ⟨[], s.g.bo + 4⟩) (by rw [hbp]; exact List.nodup_nil)
        rfl (by simp) (jmpOK_nil rfl (nil g4 rfl)))⟩
    · split at hg
      · cases hg
        exact Or.inr ⟨Or.inr (by omega), Or.inl ⟨List.nodup_nil, rfl⟩⟩
      · split at hg
        · cases hg
          exact Or.inr ⟨Or.inr (by omega), Or.inr (newOK_two (z := jmp0 s.g.bo) (o := jmp0 (s.g.bo + 1))
            List.nodup_nil rfl rfl rfl (nil g0 rfl) (nil g1 rfl))⟩
        · split at hg
          · cases hg
            exact Or.inr ⟨Or.inr (by omega), Or.inr (newOK_hop (t := ⟨(flattenNeed t1).map some, s.g.bo + 3⟩)
              List.nodup_nil rfl (nsm _) (jmpOK_blk g3 (by simp [sh1.length])))⟩
          · split at hg
            · cases hg
              exact Or.inr ⟨Or.inr (by omega), Or.inr (newOK_hop (t := ⟨(flattenNeed t0).map some, s.g.bo + 3⟩)
                List.nodup_nil rfl (nsm _) (jmpOK_blk g3 (by simp [sh0.length])))⟩
            · split at hg
              · cases hg
                exact Or.inr ⟨Or.inr (by omega), Or.inr (newOK_hop (t := jmp0 (s.g.bo + 2)) hnd rfl
                  (by simp [jmp0]) (jmpOK_nil rfl (nil g2 rfl)))⟩
              · rename_i ex _ _ _ _ _
                exact Or.inl ⟨ex, hg⟩

/-- **The step of the blocks of `+meet-lax`.** -/
theorem cut_step {G : Gen TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    {j0 : Jmp} (hok : GOK G) (ho : o < G.bo) (htag : HoonMap.get G.tags o = some tag)
    (hb : HoonMap.get G.blocks o = some b) (hpar : b.par = []) (hfin : b.fin = Termin.hop j0) (hg : g < G.re)
    (hR : G.re ≤ R) (ht : ∀ x ∈ flattenNeed t, x < G.re)
    (hfresh : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → G.re ≤ x ∧ x < R)
    (hnd : (flattenNeed t).Nodup) (sh0 : Shape t0 t) (sh1 : Shape t1 t)
    (hgc : HoonMap.get G.cond g = none) (htc : ∀ x ∈ flattenNeed t, HoonMap.get G.cond x = none)
    (hfr : ∀ x ∈ flattenNeed t, ∀ o' b', HoonMap.get G.blocks o' = some b' → x ∉ Opt.blockDefs b') :
    Step G (cutG G o b tag g t t0 t1 R) (· = o) (fun tg => HoonMap.get G.tags o = some tg) := by
  have hd := hok.nodrop
  refine ⟨hd, by show G.re ≤ R + 1; omega, by show G.bo ≤ G.bo + 5; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?jmp, ?edg,
    fun _ s s' e e' es hc hS => by
      subst e
      have hdefs := hok.bare.defs
      have hcond := hok.bare.cond
      have huses := hok.bare.uses
      obtain ⟨s0, e0, h0⟩ := hok
      have hlab : Lab s := fun x bx hx => by
        have := h0.lab x bx (by rw [e0]; exact hx); rw [e0] at this; exact this
      exact cutG_shape hS hlab (by rw [e']) hb hpar hnd sh0 sh1
        (cutG_blkCel hS.cel hlab (by rw [e']) (by rw [e']; rfl) hb hdefs hcond hg hR hgc
          (fun x hx => ⟨ht x hx, htc x hx⟩))
        (fun hs => cutG_monoC (hS.monoC (es hs)) hlab (by rw [e']) (by rw [e']; rfl) hb
          (hc (es hs) o ho rfl b hb) hR
          (fun x bx hx r hr => huses x bx hx r (List.mem_append_left _ hr)))
        (cutG_rawOnce hS.once hlab (by rw [e']) hb hpar hfr),
    fun _ s s' e e' => by subst e; exact cutG_celKeep (by rw [e']),
    fun _ s s' e e' => by subst e; exact cutG_parKeep (by rw [e']) hpar,
    fun hg s s' e e' hc x hx => by
      subst e
      obtain ⟨s0, e0, h0⟩ := hg
      have hlab : Lab s := fun x bx hx => by
        have := h0.lab x bx (by rw [e0]; exact hx); rw [e0] at this; exact this
      exact cutG_celLab hlab (by rw [e']) (hc o ho rfl b hb) hx⟩
  case edg =>
    -- (EPI-DOM): the home of the five new blocks is `o`; the block `G.bo + 2` holds the old terminator
    intro s hsg hg hsl
    subst hsg
    have L : ∀ x bx, HoonMap.get s.g.blocks x = some bx → x < s.g.bo := fun x bx hbx => by
      obtain ⟨s0, e0, h0⟩ := hg
      have := (h0.lab x bx (by rw [e0]; exact hbx)).1
      rw [e0] at this
      exact this
    have B := cutG_blocks s.g o b tag g t t0 t1 R
    have bo' : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks o =
        some { b with body := [], fin := Termin.hop ⟨[], s.g.bo + 4⟩ } := by rw [B, ite_eq_left rfl]
    have b2 : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 2) = some ⟨[], b.body, b.fin⟩ := by
      rw [B, ite_eq_right (by omega), ite_eq_left rfl]
    have b4 : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 4) =
        some ⟨[], [], Termin.brz R (jmp0 s.g.bo) (jmp0 (s.g.bo + 1))⟩ := by
      rw [B, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have b1 : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 1) =
        some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, s.g.bo + 3⟩⟩ := by
      rw [B, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have b0 : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks s.g.bo =
        some ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, s.g.bo + 3⟩⟩ := by
      rw [B, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have b3 : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks (s.g.bo + 3) =
        some ⟨flattenNeed t, [], Termin.hop (jmp0 (s.g.bo + 2))⟩ := by
      rw [B, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
    have bx : ∀ x, x ≠ o → x ≠ s.g.bo + 2 → x ≠ s.g.bo + 4 → x ≠ s.g.bo + 1 → x ≠ s.g.bo → x ≠ s.g.bo + 3 →
        HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks x = HoonMap.get s.g.blocks x := fun x h1 h2 h3 h4 h5 h6 => by
      rw [B, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
    refine EJ.cut (s' := ⟨cutG s.g o b tag g t t0 t1 R, s.soft, s.sofp⟩) (hg.elt hsl) o b hb ho rfl ?_ ?_ ?_
      ⟨s.g.bo + 2, _, b2, rfl⟩ _
    · intro x bx' hbx
      have hbx' : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks x = some bx' := hbx
      by_cases h1 : x = o
      · rw [h1, bo'] at hbx'; cases hbx'
        exact Or.inr ⟨Or.inl h1, fun t' ht' => by simp [finTargets] at ht'; left; omega⟩
      by_cases h2 : x = s.g.bo + 2
      · rw [h2, b2] at hbx'; cases hbx'
        exact Or.inr ⟨Or.inr (by omega), fun t' ht' => Or.inr ⟨by omega, ht'⟩⟩
      by_cases h3 : x = s.g.bo + 4
      · rw [h3, b4] at hbx'; cases hbx'
        exact Or.inr ⟨Or.inr (by omega), fun t' ht' => by simp [finTargets, jmp0] at ht'; left; omega⟩
      by_cases h4 : x = s.g.bo + 1
      · rw [h4, b1] at hbx'; cases hbx'
        exact Or.inr ⟨Or.inr (by omega), fun t' ht' => by simp [finTargets] at ht'; left; omega⟩
      by_cases h5 : x = s.g.bo
      · rw [h5, b0] at hbx'; cases hbx'
        exact Or.inr ⟨Or.inr (by omega), fun t' ht' => by simp [finTargets] at ht'; left; omega⟩
      by_cases h6 : x = s.g.bo + 3
      · rw [h6, b3] at hbx'; cases hbx'
        exact Or.inr ⟨Or.inr (by omega), fun t' ht' => by simp [finTargets, jmp0] at ht'; left; omega⟩
      rw [bx x h1 h2 h3 h4 h5 h6] at hbx'
      exact Or.inl ⟨h1, hbx'⟩
    · intro x b0' hx hb0
      have := L x b0' hb0
      show HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks x = some b0'
      rw [bx x hx (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hb0
    · intro x bx' hx hbx
      have hbx' : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks x = some bx' := hbx
      by_cases h2 : x = s.g.bo + 2
      · exact ⟨s.g.bo + 3, Edge.of_blk b3 (by rw [h2]; simp [finTargets, jmp0])⟩
      by_cases h3 : x = s.g.bo + 4
      · exact ⟨o, Edge.of_blk bo' (by rw [h3]; simp [finTargets])⟩
      by_cases h4 : x = s.g.bo + 1
      · exact ⟨s.g.bo + 4, Edge.of_blk b4 (by rw [h4]; simp [finTargets, jmp0])⟩
      by_cases h5 : x = s.g.bo
      · exact ⟨s.g.bo + 4, Edge.of_blk b4 (by rw [h5]; simp [finTargets, jmp0])⟩
      by_cases h6 : x = s.g.bo + 3
      · exact ⟨s.g.bo, Edge.of_blk b0 (by rw [h6]; simp [finTargets])⟩
      rw [bx x (by omega) h2 h3 h4 h5 h6] at hbx'
      have := L x bx' hbx'; omega
  case jmp =>
    -- (JUMPS): the new blocks jump among themselves; the block that holds the old terminator has its targets
    intro t' ht' hj x bx hbx
    rw [cutG_blocks] at hbx
    by_cases h1 : x = o
    · rw [ite_eq_left h1] at hbx; cases hbx; simp [finTargets]; omega
    rw [ite_eq_right h1] at hbx
    by_cases h2 : x = G.bo + 2
    · rw [ite_eq_left h2] at hbx; cases hbx; exact hj o b hb
    rw [ite_eq_right h2] at hbx
    by_cases h3 : x = G.bo + 4
    · rw [ite_eq_left h3] at hbx; cases hbx; simp [finTargets, jmp0]; omega
    rw [ite_eq_right h3] at hbx
    by_cases h4 : x = G.bo + 1
    · rw [ite_eq_left h4] at hbx; cases hbx; simp [finTargets]; omega
    rw [ite_eq_right h4] at hbx
    by_cases h5 : x = G.bo
    · rw [ite_eq_left h5] at hbx; cases hbx; simp [finTargets]; omega
    rw [ite_eq_right h5] at hbx
    by_cases h6 : x = G.bo + 3
    · rw [ite_eq_left h6] at hbx; cases hbx; simp [finTargets, jmp0]; omega
    rw [ite_eq_right h6] at hbx
    exact hj x bx hbx
  · intro x hx
    show HoonMap.get (HoonMap.put (HoonMap.put G.tags G.bo tag) (G.bo + 1) tag) x = _
    rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)]
  · intro k hk
    show HoonMap.get (HoonMap.put G.cond R (g, tag)) k = _
    rw [HoonMap.get_put, ite_eq_right (by omega)]
  · intro k e hk
    have hk' : HoonMap.get (HoonMap.put G.cond R (g, tag)) k = some e := hk
    rw [HoonMap.get_put] at hk'
    by_cases hkk : k = R
    · rw [ite_eq_left hkk] at hk'
      cases hk'
      exact Or.inr ⟨by omega, by show k < R + 1; omega, by show g < R + 1; omega, htag⟩
    · rw [ite_eq_right hkk] at hk'
      exact Or.inl hk'
  · intro x hx hn
    rw [cutG_blocks, ite_eq_right hn, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · intro x b0 hb0
    by_cases hxo : x = o
    · subst hxo
      rw [hb] at hb0
      cases hb0
      exact ⟨{ b with body := [], fin := Termin.hop ⟨[], G.bo + 4⟩ }, by rw [cutG_blocks, ite_eq_left rfl], rfl⟩
    · obtain ⟨s, hsg, hs⟩ := hok
      have hx : x < G.bo := by rw [← hsg]; exact (hs.lab x b0 (by rw [hsg]; exact hb0)).1
      exact ⟨b0, by
        rw [cutG_blocks, ite_eq_right hxo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hb0, rfl⟩
  · intro s hsg hs hn
    subst hsg
    refine StOK_cut hs o b hb hd (by show s.g.bo ≤ s.g.bo + 5; omega) (by show s.g.re ≤ R + 1; omega) ?_
      (fun r hr hx => by
        show HoonMap.get (HoonMap.put s.g.cond R (g, tag)) r = none
        rw [HoonMap.get_put, ite_eq_right (by omega)]; exact hx) rfl rfl
      (hn o ho rfl).1 (fun o' c hc => ((hn o ho rfl).2 o' c hc).1) (fun x hx => by
        show (HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks x).isSome = true
        rw [cutG_blocks]
        by_cases hxo : x = o
        · rw [ite_eq_left hxo]; rfl
        · cases hbx : HoonMap.get s.g.blocks x with
          | none => rw [hbx] at hx; cases hx
          | some bx =>
            have := (hs.lab x bx hbx).1
            rw [ite_eq_right hxo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]; rfl)
      (cutRk s.g.bo) (cutRk_lt s.g.bo) ?_ (fun x t' htg => by
        have h' : HoonMap.get (HoonMap.put (HoonMap.put s.g.tags s.g.bo tag) (s.g.bo + 1) tag) x = some t' := htg
        rw [HoonMap.get_put, HoonMap.get_put] at h'
        show x < s.g.bo + 5
        by_cases h1 : x = s.g.bo + 1
        · omega
        · by_cases h2 : x = s.g.bo
          · omega
          · rw [ite_eq_right h1, ite_eq_right h2] at h'
            have := hs.tagl x t' h'; omega)
      (by rw [htag]; rfl)
      (fun x _ hx htg' => by
        have h' : (HoonMap.get (HoonMap.put (HoonMap.put s.g.tags s.g.bo tag) (s.g.bo + 1) tag) x).isSome =
          true := htg'
        rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)] at h'
        exact h')
    · intro k e hk
      have hk' : HoonMap.get (HoonMap.put s.g.cond R (g, tag)) k = some e := hk
      show k < R + 1 ∧ e.1 < R + 1
      rw [HoonMap.get_put] at hk'
      by_cases hkk : k = R
      · rw [ite_eq_left hkk] at hk'
        cases hk'
        exact ⟨by omega, by show g < R + 1; omega⟩
      · rw [ite_eq_right hkk] at hk'
        have := hs.cond k e hk'
        omega
    · intro x b' hx
      have hx' : HoonMap.get (cutG s.g o b tag g t t0 t1 R).blocks x = some b' := hx
      rw [cutG_blocks] at hx'
      have hbo3 : (cutG s.g o b tag g t t0 t1 R).bo = s.g.bo + 5 := rfl
      have hre3 : (cutG s.g o b tag g t t0 t1 R).re = R + 1 := rfl
      show _ ∨ ((x = o ∨ (s.g.bo ≤ x ∧ x < s.g.bo + 5)) ∧
        (∀ t' ∈ finTargets b'.fin, (s.g.bo ≤ t' ∧ t' < s.g.bo + 5 ∧ (x = o ∨ cutRk s.g.bo t' < cutRk s.g.bo x)) ∨
          (x ≠ o ∧ t' ∈ finTargets b.fin)) ∧
        (∀ y ∈ b'.par ++ Opt.blockDefs b', y < R + 1) ∧
        ∀ y ∈ b'.body.flatMap Opt.poleRegs ++ Opt.finRegs b'.fin, y < R + 1)
      by_cases h1 : x = o
      · rw [ite_eq_left h1] at hx'
        cases hx'
        refine Or.inr ⟨Or.inl h1, ?_, ?_, ?_⟩
        · intro t' ht'
          simp only [finTargets, List.mem_singleton] at ht'
          exact Or.inl ⟨by omega, by omega, Or.inl h1⟩
        · intro y hy
          simp [Opt.blockDefs, hpar] at hy
        · intro y hy
          simp [Opt.finRegs, Opt.jmpRegs] at hy
      rw [ite_eq_right h1] at hx'
      by_cases h2 : x = s.g.bo + 2
      · rw [ite_eq_left h2] at hx'
        cases hx'
        refine Or.inr ⟨Or.inr (by omega), ?_, ?_, ?_⟩
        · intro t' ht'
          exact Or.inr ⟨h1, ht'⟩
        · intro y hy
          have := hs.defs o b hb y (by
            simp only [Opt.blockDefs, List.nil_append, List.mem_append] at hy ⊢
            exact Or.inr (Or.inr hy))
          omega
        · intro y hy
          have := hs.uses o b hb y hy
          omega
      rw [ite_eq_right h2] at hx'
      by_cases h3 : x = s.g.bo + 4
      · rw [ite_eq_left h3] at hx'
        cases hx'
        refine Or.inr ⟨Or.inr (by omega), ?_, ?_, ?_⟩
        · intro t' ht'
          simp only [finTargets, jmp0, List.mem_cons, List.not_mem_nil, or_false] at ht'
          rcases ht' with rfl | rfl
          · exact Or.inl ⟨by omega, by omega, Or.inr (by rw [h3, cutRk_0, cutRk_4]; omega)⟩
          · exact Or.inl ⟨by omega, by omega, Or.inr (by rw [h3, cutRk_1, cutRk_4]; omega)⟩
        · intro y hy
          simp [Opt.blockDefs] at hy
        · intro y hy
          simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hy
          omega
      rw [ite_eq_right h3] at hx'
      by_cases h4 : x = s.g.bo + 1
      · rw [ite_eq_left h4] at hx'
        cases hx'
        refine Or.inr ⟨Or.inr (by omega), ?_, ?_, ?_⟩
        · intro t' ht'
          simp only [finTargets, List.mem_singleton] at ht'
          subst ht'
          exact Or.inl ⟨by omega, by omega, Or.inr (by rw [h4, cutRk_1, cutRk_3]; omega)⟩
        · intro y hy
          simp [Opt.blockDefs] at hy
        · intro y hy
          simp only [List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hy
          have := (hfresh y (Or.inr hy)).2
          omega
      rw [ite_eq_right h4] at hx'
      by_cases h5 : x = s.g.bo
      · rw [ite_eq_left h5] at hx'
        cases hx'
        refine Or.inr ⟨Or.inr (by omega), ?_, ?_, ?_⟩
        · intro t' ht'
          simp only [finTargets, List.mem_singleton] at ht'
          subst ht'
          exact Or.inl ⟨by omega, by omega, Or.inr (by rw [h5, cutRk_0, cutRk_3]; omega)⟩
        · intro y hy
          simp [Opt.blockDefs] at hy
        · intro y hy
          simp only [List.flatMap_nil, List.nil_append, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hy
          have := (hfresh y (Or.inl hy)).2
          omega
      rw [ite_eq_right h5] at hx'
      by_cases h6 : x = s.g.bo + 3
      · rw [ite_eq_left h6] at hx'
        cases hx'
        refine Or.inr ⟨Or.inr (by omega), ?_, ?_, ?_⟩
        · intro t' ht'
          simp only [finTargets, jmp0, List.mem_singleton] at ht'
          subst ht'
          exact Or.inl ⟨by omega, by omega, Or.inr (by rw [h6, cutRk_2, cutRk_3]; omega)⟩
        · intro y hy
          simp only [Opt.blockDefs, List.filterMap_nil, List.append_nil, List.mem_append, or_self] at hy
          have := ht y hy
          omega
        · intro y hy
          simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hy
      rw [ite_eq_right h6] at hx'
      exact Or.inl ⟨h1, hx'⟩

/-- **The open code of the blocks of `+meet-lax`.** -/
theorem cut_unp {G : Gen TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    (hok : GOK G) (ho : o < G.bo) (hb : HoonMap.get G.blocks o = some b) (hpar : b.par = []) (hR : G.re ≤ R)
    (ht : ∀ x ∈ flattenNeed t, x < G.re ∧ HoonMap.get G.cond x = none)
    (hfresh : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → G.re ≤ x ∧ x < R) :
    HoonMap.get (unpM (cutG G o b tag g t t0 t1 R)) o = some ⟨[], [], Termin.hop ⟨[], G.bo + 4⟩⟩ ∧
    HoonMap.get (unpM (cutG G o b tag g t t0 t1 R)) (G.bo + 4) =
      some ⟨[], [], Termin.brz g (jmp0 G.bo) (jmp0 (G.bo + 1))⟩ ∧
    HoonMap.get (unpM (cutG G o b tag g t t0 t1 R)) G.bo =
      some ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, G.bo + 3⟩⟩ ∧
    HoonMap.get (unpM (cutG G o b tag g t t0 t1 R)) (G.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, G.bo + 3⟩⟩ ∧
    HoonMap.get (unpM (cutG G o b tag g t t0 t1 R)) (G.bo + 3) =
      some ⟨flattenNeed t, [], Termin.hop (jmp0 (G.bo + 2))⟩ ∧
    ∀ bu, HoonMap.get (unpM G) o = some bu →
      HoonMap.get (unpM (cutG G o b tag g t t0 t1 R)) (G.bo + 2) = some bu ∧ bu.par = [] := by
  have hc : (cutG G o b tag g t t0 t1 R).cond = HoonMap.put G.cond R (g, tag) := rfl
  have ufresh : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → unproxy (HoonMap.put G.cond R (g, tag)) x = x := by
    intro x hx
    have := hfresh x hx
    rw [unproxy_put_ne _ _ _ _ _ (by omega)]
    exact unproxy_fix (hok.cond_none this.1)
  have ut : ∀ x ∈ flattenNeed t, unproxy (HoonMap.put G.cond R (g, tag)) x = x := by
    intro x hx
    have := (ht x hx).1
    rw [unproxy_put_ne _ _ _ _ _ (by omega)]
    exact unproxy_fix (ht x hx).2
  have mapfix : ∀ (l : List Nat), (∀ x ∈ l, unproxy (HoonMap.put G.cond R (g, tag)) x = x) →
      (l.map some).map (Option.map (unproxy (HoonMap.put G.cond R (g, tag)))) = l.map some := by
    intro l hl
    rw [List.map_map]
    exact List.map_congr_left fun x hx => by simp [hl x hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [get_unpM, cutG_blocks, ite_eq_left rfl]
    simp [renBlob, renFin, renJmp, hpar]
  · rw [get_unpM, cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hc]
    simp [renBlob, renFin, renJmp, jmp0, unproxy_put_self]
  · rw [get_unpM, cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, hc]
    simp only [Option.map_some, renBlob, renFin, renJmp, List.map_nil,
      mapfix _ (fun x hx => ufresh x (Or.inl hx))]
  · rw [get_unpM, cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hc]
    simp only [Option.map_some, renBlob, renFin, renJmp, List.map_nil,
      mapfix _ (fun x hx => ufresh x (Or.inr hx))]
  · rw [get_unpM, cutG_blocks, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, hc]
    simp only [Option.map_some, renBlob, renFin, renJmp, jmp0, List.map_nil, List.map_congr_left ut, List.map_id']
  · intro bu hbu
    rw [get_unpM, hb] at hbu
    simp only [Option.map_some, Option.some.injEq] at hbu
    obtain ⟨s, hsg, hs⟩ := hok
    subst hsg
    have hpar' : bu.par = [] := by rw [← hbu]; simp [renBlob, hpar]
    refine ⟨?_, hpar'⟩
    rw [get_unpM, cutG_blocks, ite_eq_right (by omega), ite_eq_left rfl, hc]
    simp only [Option.map_some, Option.some.injEq]
    have e := renBlob_cond (c := s.g.cond) (c' := HoonMap.put s.g.cond R (g, tag)) (N := s.g.re)
      (fun k hk => by rw [HoonMap.get_put, ite_eq_right (by omega)]) ⟨[], b.body, b.fin⟩ (fun x hx => by cases hx)
      (fun x hx => hs.uses o b hb x hx)
    rw [e, ← hbu]
    obtain ⟨par, body, fin⟩ := b
    simp only at hpar
    subst hpar
    rfl

/-- **(USES) of the cut**: the block `o` names nothing, the test names the flag `g`, the two branches name the
copies (new registers), the join names nothing, and the block `in` names what `o` named. -/
theorem cut_use {G : Gen TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need} {R : Nat}
    (hok : GOK G) (hok' : GOK (cutG G o b tag g t t0 t1 R)) (ho : o < G.bo)
    (hb : HoonMap.get G.blocks o = some b) (hpar : b.par = []) (hR : G.re ≤ R)
    (ht : ∀ x ∈ flattenNeed t, x < G.re ∧ HoonMap.get G.cond x = none)
    (hfresh : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → G.re ≤ x ∧ x < R) (P : Nat → Prop) (hg : P g)
    (hPt : ∀ x ∈ flattenNeed t, P x) :
    UseG G (cutG G o b tag g t t0 t1 R) o P := by
  obtain ⟨Uo, Uif, U0, U1, Uj, Uin⟩ := cut_unp (tag := tag) (g := g) (t := t) (t0 := t0) (t1 := t1) hok ho hb
    hpar hR ht hfresh
  obtain ⟨bu, hbu⟩ : ∃ bu, HoonMap.get (unpM G) o = some bu := ⟨_, by rw [get_unpM, hb]; rfl⟩
  refine ⟨fun y b' hy hb' x hx => ?_, fun k e hk => ?_, fun y b' hy hb' x hx => ?_⟩
  rotate_left 2
  · -- the parameters: the join takes the registers of `t`; the block `in` has those that `o` had
    have hlt : y < G.bo + 5 := hok'.unp_lt hb'
    by_cases h0 : y = o
    · rw [h0, Uo] at hb'; cases hb'
      first | cases hx | simp at hx
    by_cases h4 : y = G.bo + 4
    · rw [h4, Uif] at hb'; cases hb'
      first | cases hx | simp at hx
    by_cases h1 : y = G.bo
    · rw [h1, U0] at hb'; cases hb'
      first | cases hx | simp at hx
    by_cases h2 : y = G.bo + 1
    · rw [h2, U1] at hb'; cases hb'
      first | cases hx | simp at hx
    by_cases h3 : y = G.bo + 3
    · rw [h3, Uj] at hb'; cases hb'
      exact Or.inr (Or.inl (hPt x hx))
    by_cases h5 : y = G.bo + 2
    · rw [h5, (Uin bu hbu).1] at hb'; cases hb'
      exact Or.inr (Or.inr ⟨_, hbu, hx⟩)
    · exfalso
      rcases hy with hy | hy
      · exact h0 hy
      · omega
  · have hlt : y < G.bo + 5 := hok'.unp_lt hb'
    by_cases h0 : y = o
    · rw [h0, Uo] at hb'; cases hb'
      simp [bregs, Opt.finRegs, Opt.jmpRegs] at hx
    by_cases h4 : y = G.bo + 4
    · rw [h4, Uif] at hb'; cases hb'
      simp [bregs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      rw [hx]; exact Or.inr (Or.inl hg)
    by_cases h1 : y = G.bo
    · rw [h1, U0] at hb'; cases hb'
      simp [bregs, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hx
      exact Or.inl (hfresh x (Or.inl hx)).1
    by_cases h2 : y = G.bo + 1
    · rw [h2, U1] at hb'; cases hb'
      simp [bregs, Opt.finRegs, Opt.jmpRegs, filterMap_id_map_some] at hx
      exact Or.inl (hfresh x (Or.inr hx)).1
    by_cases h3 : y = G.bo + 3
    · rw [h3, Uj] at hb'; cases hb'
      simp [bregs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
    by_cases h5 : y = G.bo + 2
    · rw [h5, (Uin bu hbu).1] at hb'; cases hb'
      exact Or.inr (Or.inr ⟨_, hbu, hx⟩)
    · exfalso
      rcases hy with hy | hy
      · exact h0 hy
      · omega
  · have hk' : HoonMap.get (HoonMap.put G.cond R (g, tag)) k = some e := hk
    rw [HoonMap.get_put] at hk'
    by_cases hkR : k = R
    · rw [ite_eq_left hkR] at hk'; cases hk'; exact Or.inr ⟨by omega, Or.inr hg⟩
    · rw [ite_eq_right hkR] at hk'; exact Or.inl hk'

/-! ## 4. The law of `+meet-lax` -/

/-- **The law of `+meet-lax`** from the laws of its two arms: `+meet` from the register, `+meet` from the
parts. -/
theorem meetLaxLaw {o g r : Nat} {h tt t : Need}
    (ih0 : ∀ o0 t0, MeetLaw (meet o0 (Need.this r) t0) o0 (Need.this r) t0)
    (ih1 : ∀ o1 t1, MeetLaw (meet o1 (Need.pair h tt) t1) o1 (Need.pair h tt) t1) :
    MeetLaw (meetLax o g r h tt t) o (Need.lax g r h tt) t := by
  intro G G' hm pre
  have hd := pre.ok.nodrop
  obtain ⟨tag, b, j0, t0, t1, R, G4, htag, hb, hpar, hfin, hR, sh0, sh1, nd0, nd1, hap01, hfresh, hm0, hm1⟩ :=
    meetLax_open hm hd pre.ho
  have hg : g < G.re := pre.lreg g (by simp [flattenNeed])
  have hr : r < G.re := pre.lreg r (by simp [flattenNeed])
  have ho : o < G.bo := pre.ho
  have hinl : ∀ x ∈ flattenNeed h ++ flattenNeed tt, x ∈ flattenNeed (Need.lax g r h tt) := fun x hx => by
    simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx)
  have sC := cut_step (g := g) (t := t) (t0 := t0) (t1 := t1) (R := R) pre.ok pre.ho htag hb hpar hfin hg hR
    (fun x hx => (pre.treg x hx).1) hfresh pre.nodup sh0 sh1 (pre.lnc g (by simp [flattenNeed]))
    (fun x hx => (pre.treg x hx).2) (fun x hx => (pre.tnd x hx).fresh (pre.treg x hx).2)
  obtain ⟨Uo, Uif, U0, U1, Uj, Uin⟩ := cut_unp (tag := tag) (g := g) (t := t) (t0 := t0) (t1 := t1) pre.ok pre.ho hb
    hpar hR pre.treg hfresh
  obtain ⟨G3, hG3⟩ : ∃ G3, G3 = cutG G o b tag g t t0 t1 R := ⟨_, rfl⟩
  rw [← hG3] at hm0 sC Uo Uif U0 U1 Uj Uin
  have hre3 : G3.re = R + 1 := by rw [hG3]; rfl
  have hbo3 : G3.bo = G.bo + 5 := by rw [hG3]; rfl
  have hc3 : ∀ x, x ≠ R → HoonMap.get G3.cond x = HoonMap.get G.cond x := fun x hx => by
    rw [hG3]
    show HoonMap.get (HoonMap.put G.cond R (g, tag)) x = _
    rw [HoonMap.get_put, ite_eq_right hx]
  have tg0 : HoonMap.get G3.tags G.bo = some tag := by
    rw [hG3]
    show HoonMap.get (HoonMap.put (HoonMap.put G.tags G.bo tag) (G.bo + 1) tag) G.bo = _
    rw [HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_left rfl]
  have tg1 : HoonMap.get G3.tags (G.bo + 1) = some tag := by
    rw [hG3]
    show HoonMap.get (HoonMap.put (HoonMap.put G.tags G.bo tag) (G.bo + 1) tag) (G.bo + 1) = _
    rw [HoonMap.get_put, ite_eq_left rfl]
  have ok3 := sC.ok pre.ok
  have fresh3 : ∀ x, x ∈ flattenNeed t0 ∨ x ∈ flattenNeed t1 → x < G3.re ∧ HoonMap.get G3.cond x = none :=
    fun x hx => by
      have := hfresh x hx
      rw [hre3, hc3 x (by omega)]
      exact ⟨by omega, pre.ok.cond_none this.1⟩
  have DC : DefsG G G3 (fun x => x ∈ flattenNeed t) := by rw [hG3]; exact cut_dfs pre.ok hb hpar hR pre.treg
  obtain ⟨s0, S0, D0, Y0⟩ := ih0 G.bo t0 G3 G4 hm0 ⟨ok3, by rw [hbo3]; omega,
    fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx
      rw [hx, hre3]; omega,
    fun x hx => fresh3 x (Or.inl hx), nd0,
    fun x hx hx' => by
      simp only [flattenNeed, List.mem_singleton] at hx
      have := hfresh x (Or.inl hx'); omega,
    by rw [sh0.lax_in]; exact pre.lax,
    fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx
      rw [hx, hc3 r (by omega)]; exact pre.lnc r (by simp [flattenNeed]),
    fun x hx => by rw [hG3]; exact cut_noDB_new pre.ok hb hpar hR pre.treg (hfresh x (Or.inl hx)).1⟩
  have ok4 := s0.ok ok3
  have hbo4 : G.bo + 5 ≤ G4.bo := by rw [← hbo3]; exact s0.bo_le
  have hre4 : R + 1 ≤ G4.re := by rw [← hre3]; exact s0.re_le
  obtain ⟨s1, S1, D1, Y1⟩ := ih1 (G.bo + 1) t1 G4 G' hm1 ⟨ok4, by omega,
    fun x hx => by
      have := pre.lreg x (hinl x hx); omega,
    fun x hx => s0.treg (fresh3 x (Or.inr hx)), nd1,
    fun x hx hx' => by
      have := pre.lreg x (hinl x hx); have := hfresh x (Or.inr hx'); omega,
    by rw [sh1.lax_in]; exact pre.lax,
    fun x hx => (s0.treg ⟨by rw [hre3]; have := pre.lreg x (hinl x hx); omega, by
      rw [hc3 x (by have := pre.lreg x (hinl x hx); omega)]; exact pre.lnc x (hinl x hx)⟩).2,
    fun x hx => D0 x (by rw [hre3]; have := hfresh x (Or.inr hx); omega) (fun h' => hap01 x h' hx)
      (by rw [hG3]; exact cut_noDB_new pre.ok hb hpar hR pre.treg (hfresh x (Or.inr hx)).1)⟩
  have hbo' : G4.bo ≤ G'.bo := s1.bo_le
  have s0' : Step G3 G4 (· = G.bo) (fun tg => HoonMap.get G.tags o = some tg) :=
    s0.mono (fun _ _ h => h) (fun tg h => by rw [tg0] at h; cases h; exact htag)
  have s1' : Step G4 G' (· = G.bo + 1) (fun tg => HoonMap.get G.tags o = some tg) :=
    s1.mono (fun _ _ h => h) (fun tg h => by
      rw [s0.tags (G.bo + 1) (by rw [hbo3]; omega), tg1] at h; cases h; exact htag)
  have sAll : Step G G' (· = o) (fun tg => HoonMap.get G.tags o = some tg) :=
    (sC.trans s0' (fun x hx (e : x = G.bo) => by omega)).trans s1' (fun x hx (e : x = G.bo + 1) => by omega)
  have UC : UseG G G3 o (fun x => x ∈ flattenNeed (Need.lax g r h tt) ∨ x ∈ flattenNeed t) := by
    rw [hG3]
    exact cut_use pre.ok (by rw [← hG3]; exact ok3) pre.ho hb hpar hR pre.treg hfresh _
      (Or.inl (by simp [flattenNeed])) (fun x hx => Or.inr hx)
  have UAll : UseG G G' o (fun x => x ∈ flattenNeed (Need.lax g r h tt) ∨ x ∈ flattenNeed t) :=
    UseG.trans pre.ok
      (UseG.trans pre.ok UC sC.toU Y0 s0.toU (Or.inr (Nat.le_refl _)) (fun x hx => by
        rcases hx with hx | hx
        · simp only [flattenNeed, List.mem_singleton] at hx
          exact Or.inr (Or.inl (by rw [hx]; simp [flattenNeed]))
        · exact Or.inl (hfresh x (Or.inl hx)).1))
      (sC.trans s0' (fun x hx (e : x = G.bo) => by omega)).toU Y1 s1.toU (Or.inr (by omega)) (fun x hx => by
        rcases hx with hx | hx
        · exact Or.inr (Or.inl (hinl x hx))
        · exact Or.inl (hfresh x (Or.inr hx)).1)
  refine ⟨sAll, ?_, (DC.trans D0 (by rw [hre3]; omega) (fun x hx h => by
      have := hfresh x (Or.inl h); omega)).trans D1 (by omega) (fun x hx h => by
      have := hfresh x (Or.inr h); omega), UAll⟩
  -- the open code of the six blocks in the last state
  have fr : ∀ x, x < G3.bo → x ≠ G.bo → x ≠ G.bo + 1 → HoonMap.get (unpM G') x = HoonMap.get (unpM G3) x :=
    fun x hx a c => by
      rw [s1.frameU ok4 x (Nat.lt_of_lt_of_le hx s0.bo_le) c, s0.frameU ok3 x hx a]
  have fr0 : HoonMap.get (unpM G') G.bo = HoonMap.get (unpM G4) G.bo :=
    s1.frameU ok4 G.bo (by omega) (fun (e : G.bo = G.bo + 1) => by omega)
  have U1' : HoonMap.get (unpM G4) (G.bo + 1) =
      some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, G.bo + 3⟩⟩ := by
    rw [s0.frameU ok3 (G.bo + 1) (by rw [hbo3]; omega) (fun (e : G.bo + 1 = G.bo) => by omega)]; exact U1
  intro v ml hh
  obtain ⟨hdf, hcase⟩ := Holds.lax_iff.1 hh
  -- the way into the test, and from a copy to the old content
  have enter : ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (Xh : Hook σ) (rq : List Req), Ext G G' bl Xh rq →
      ∀ (st : σ) (tr : Trace) (m : Regs),
        Path O scry bl Xh rq st tr ⟨[], [], Termin.hop ⟨[], G.bo + 4⟩⟩ m
          ⟨[], [], Termin.brz g (jmp0 G.bo) (jmp0 (G.bo + 1))⟩ m := by
    intro σ O scry bl Xh rq hE st tr m
    have hx := hE (G.bo + 4) (by omega) (by omega)
    refine Path.jump (blockRest_hop O scry [] ⟨[], G.bo + 4⟩ st tr m) ?_ hx.2.1 hx.2.2 rfl
    show HoonMap.get bl (G.bo + 4) = _
    rw [hx.1, fr _ (by rw [hbo3]; omega) (by omega) (by omega)]; exact Uif
  have leave : ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob) (Xh : Hook σ) (rq : List Req), Ext G G' bl Xh rq →
      ∀ (st : σ) (tr : Trace) (bu : Blob), HoonMap.get (unpM G) o = some bu →
      ∀ (tx : Need) (m3 : Regs) (vx : Noun), Shape tx t → Holds tx vx m3 →
        (∀ x ∈ flattenNeed tx, x ∉ flattenNeed t) →
        ∃ m4, Path O scry bl Xh rq st tr ⟨[], [], Termin.hop ⟨(flattenNeed tx).map some, G.bo + 3⟩⟩ m3 bu m4 ∧
          Par m3 m4 (flattenNeed tx) (flattenNeed t) ∧
          ∀ z, z ∉ flattenNeed t → HoonMap.get m4 z = HoonMap.get m3 z := by
    intro σ O scry bl Xh rq hE st tr bu hbu tx m3 vx sx hx3 hdx
    obtain ⟨m4, e4, par4, fr4⟩ := pass_par sx vx m3 hx3 hdx pre.nodup
    have hj := hE (G.bo + 3) (by omega) (by omega)
    have hi := hE (G.bo + 2) (by omega) (by omega)
    obtain ⟨hin, hparu⟩ := Uin bu hbu
    have P4 : Path O scry bl Xh rq st tr ⟨[], [], Termin.hop ⟨(flattenNeed tx).map some, G.bo + 3⟩⟩ m3
        ⟨flattenNeed t, [], Termin.hop (jmp0 (G.bo + 2))⟩ m4 := by
      refine Path.jump (blockRest_hop O scry [] _ st tr m3) ?_ hj.2.1 hj.2.2 e4
      show HoonMap.get bl (G.bo + 3) = _
      rw [hj.1, fr _ (by rw [hbo3]; omega) (by omega) (by omega)]; exact Uj
    have P5 : Path O scry bl Xh rq st tr ⟨flattenNeed t, [], Termin.hop (jmp0 (G.bo + 2))⟩ m4 bu m4 := by
      refine Path.jump (blockRest_hop O scry _ (jmp0 (G.bo + 2)) st tr m4) ?_ hi.2.1 hi.2.2 (by rw [hparu]; rfl)
      show HoonMap.get bl (G.bo + 2) = _
      rw [hi.1, fr _ (by rw [hbo3]; omega) (by omega) (by omega)]; exact hin
    exact ⟨m4, P4.trans P5, par4, fr4⟩
  rcases hcase with ⟨hfl, hrv⟩ | ⟨hfl, va, vb, rfl, Hh, Ht⟩
  · -- the flag holds 0
    obtain ⟨tv0, sem0⟩ := S0 v ml (Holds.this_iff.2 hrv)
    refine ⟨parVal tv0 (flattenNeed t0) (flattenNeed t), ?_⟩
    intro bu hbu
    refine ⟨⟨[], [], Termin.hop ⟨[], G.bo + 4⟩⟩,
      by rw [fr o (by rw [hbo3]; omega) (by omega) (by omega)]; exact Uo, ?_⟩
    intro σ O scry bl Xh rq hE st tr m hp
    obtain ⟨b0', hb0', X0⟩ := sem0 _ U0
    have hpar0 : b0'.par = [] := by
      obtain ⟨b'', hb'', e⟩ := s0.keepU ok3 _ _ U0
      rw [hb0'] at hb''; cases hb''; exact e
    have h0 := hE G.bo (Nat.le_refl _) (by omega)
    have hflag : read g m = some (A 0) := read_of_get (by rw [hp g (by simp [flattenNeed])]; exact hfl)
    have P2 : Path O scry bl Xh rq st tr ⟨[], [], Termin.brz g (jmp0 G.bo) (jmp0 (G.bo + 1))⟩ m b0' m := by
      refine Path.jump (j := jmp0 G.bo) ?_ ?_ h0.2.1 h0.2.2 (by rw [hpar0]; rfl)
      · rw [blockRest_brz O scry [] g _ _ st tr m (A 0) hflag]; simp
      · show HoonMap.get bl G.bo = _
        rw [h0.1, fr0]; exact hb0'
    have E0 : Ext G3 G4 bl Xh rq := fun x a c =>
      ⟨(hE x (by rw [hbo3] at a; omega) (by omega)).1.trans
          (s1.frameU ok4 x c (fun (e : x = G.bo + 1) => by rw [hbo3] at a; omega)),
        (hE x (by rw [hbo3] at a; omega) (by omega)).2⟩
    have X := X0 O scry bl Xh rq E0 st tr m (fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx
      rw [hx]; exact hp r (by simp [flattenNeed]))
    have P12 := (enter O scry bl Xh rq hE st tr m).trans P2
    constructor
    · intro hf
      obtain ⟨m3, P3, hgood⟩ := X.1 (by rw [sh0.fits]; exact hf)
      obtain ⟨m4, P45, par4, fr4⟩ := leave O scry bl Xh rq hE st tr bu hbu t0 m3 v sh0 hgood.1
        (fun x hx hx' => by have := hfresh x (Or.inl hx); have := (pre.treg x hx').1; omega)
      refine ⟨m4, (P12.trans P3).trans P45, Holds.par sh0 v par4 hgood.1, par_vals par4 pre.nodup hgood.2.1, ?_⟩
      intro x hx hn
      rw [fr4 x hn]
      exact hgood.2.2 x (by rw [hre3]; omega) (fun h' => by have := hfresh x (Or.inl h'); omega)
    · intro hf
      exact P12.crash (X.2 (by rw [sh0.fits]; exact hf))
  · -- the flag holds 1
    obtain ⟨tv1, sem1⟩ := S1 (Noun.cell va vb) ml ⟨Hh, Ht⟩
    refine ⟨parVal tv1 (flattenNeed t1) (flattenNeed t), ?_⟩
    intro bu hbu
    refine ⟨⟨[], [], Termin.hop ⟨[], G.bo + 4⟩⟩,
      by rw [fr o (by rw [hbo3]; omega) (by omega) (by omega)]; exact Uo, ?_⟩
    intro σ O scry bl Xh rq hE st tr m hp
    obtain ⟨b1', hb1', X1⟩ := sem1 _ U1'
    have hpar1 : b1'.par = [] := by
      obtain ⟨b'', hb'', e⟩ := s1.keepU ok4 _ _ U1'
      rw [hb1'] at hb''; cases hb''; exact e
    have h1 := hE (G.bo + 1) (by omega) (by omega)
    have hflag : read g m = some (A 1) := read_of_get (by rw [hp g (by simp [flattenNeed])]; exact hfl)
    have P2 : Path O scry bl Xh rq st tr ⟨[], [], Termin.brz g (jmp0 G.bo) (jmp0 (G.bo + 1))⟩ m b1' m := by
      refine Path.jump (j := jmp0 (G.bo + 1)) ?_ ?_ h1.2.1 h1.2.2 (by rw [hpar1]; rfl)
      · rw [blockRest_brz O scry [] g _ _ st tr m (A 1) hflag]; simp
      · show HoonMap.get bl (G.bo + 1) = _
        rw [h1.1]; exact hb1'
    have E1 : Ext G4 G' bl Xh rq := fun x a c => hE x (by omega) c
    have X := X1 O scry bl Xh rq E1 st tr m (fun x hx => hp x (hinl x hx))
    have P12 := (enter O scry bl Xh rq hE st tr m).trans P2
    constructor
    · intro hf
      obtain ⟨m3, P3, hgood⟩ := X.1 (by rw [sh1.fits]; exact hf)
      obtain ⟨m4, P45, par4, fr4⟩ := leave O scry bl Xh rq hE st tr bu hbu t1 m3 _ sh1 hgood.1
        (fun x hx hx' => by have := hfresh x (Or.inr hx); have := (pre.treg x hx').1; omega)
      refine ⟨m4, (P12.trans P3).trans P45, Holds.par sh1 _ par4 hgood.1, par_vals par4 pre.nodup hgood.2.1, ?_⟩
      intro x hx hn
      rw [fr4 x hn]
      exact hgood.2.2 x (by omega) (fun h' => by have := hfresh x (Or.inr h'); omega)
    · intro hf
      exact P12.crash (X.2 (by rw [sh1.fits]; exact hf))

/-! ## 5. The law of `+meet` -/

/-- The three arms, by induction on the measure of their definition (`3 * lsize l` and 2, 1, 0). -/
theorem meet_all : ∀ n : Nat,
    (∀ o l t, 3 * Need.lsize l + 2 ≤ n → MeetLaw (meet o l t) o l t) ∧
    (∀ o l d, 3 * Need.lsize l + 1 ≤ n → MeetLaw (wholeInto o l d) o l (Need.this d)) ∧
    (∀ o g r h tt t, 3 * Need.lsize (Need.lax g r h tt) ≤ n →
      MeetLaw (meetLax o g r h tt t) o (Need.lax g r h tt) t)
  | 0 => ⟨fun _ _ _ h => by omega, fun _ _ _ h => by omega,
      fun _ _ _ _ _ _ h => by simp only [Need.lsize] at h; omega⟩
  | n + 1 => by
    obtain ⟨ihM, ihW, ihL⟩ := meet_all n
    refine ⟨?_, ?_, ?_⟩
    · intro o l t hn
      rw [meet.eq_def]
      by_cases ht : t = Need.none
      · rw [ite_eq_left ht, ht]; exact meetLaw_none o l
      rw [ite_eq_right ht]
      by_cases hmv : movable (needToOrd l) (needToOrd t) = true
      · rw [ite_eq_left hmv]; exact meetLaw_moves o l t
      rw [ite_eq_right hmv]
      cases l with
      | none => intro g g' h _; first | cases h | exact (noneC_some h).elim
      | both _ _ _ => intro g g' h _; first | cases h | exact (noneC_some h).elim
      | lax g r h tt => exact ihL o g r h tt t (by omega)
      | this r => exact meetLaw_kern o r t
      | pair p q =>
        have hp : 3 * Need.lsize p + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        have hq : 3 * Need.lsize q + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        cases t with
        | none => exact (ht rfl).elim
        | this rt => exact ihW o (Need.pair p q) rt (by omega)
        | pair tp tq => exact meetLaw_pair_pair (ihM o p tp hp) (ihM o q tq hq)
        | both rt th tt =>
          exact meetLaw_pair_both (ihW o (Need.pair p q) rt (by omega)) (ihM o p th hp) (ihM o q tt hq)
        | lax g r th tt => exact meetLaw_pair_lax (ihM o p th hp) (ihM o q tt hq)
    · intro o l d hn
      cases l with
      | none => rw [wholeInto]; intro g g' h _; first | cases h | exact (noneC_some h).elim
      | both _ _ _ => rw [wholeInto]; intro g g' h _; first | cases h | exact (noneC_some h).elim
      | lax g r h tt => rw [wholeInto]; exact ihL o g r h tt (Need.this d) (by omega)
      | this r => rw [wholeInto]; exact wholeLaw_this o r d
      | pair p q =>
        rw [wholeInto]
        exact wholeLaw_pair (fun x => ihW o p x (by simp only [Need.lsize] at hn; omega))
          (fun x => ihW o q x (by simp only [Need.lsize] at hn; omega))
    · intro o g r h tt t hn
      exact meetLaxLaw (fun o0 t0 => ihM o0 (Need.this r) t0 (by simp only [Need.lsize] at hn ⊢; omega))
        (fun o1 t1 => ihM o1 (Need.pair h tt) t1 (by simp only [Need.lsize] at hn ⊢; omega))

/-- **The law of `+meet`**: at the block `o`, for every need `l` whose registers are in the
state and every need `t` on other registers, none twice, none a proxy, with no pair inside a `%lax` part.  The
state takes a `Step` that changes the block `o` only.  For every noun `v` and every store `ml` in which `l`
holds `v` there are values `tv` of the registers of `t` such that, in every code that holds the new blocks and
on every store in which the registers of `l` are as in `ml`, the new content of `o` leads to the old content on
a store in which `t` holds `v` with the values `tv` and the other registers of the state before are untouched,
when `v` fits `t`, and crashes with the trace when it does not. -/
theorem meet_law (o : Nat) (l t : Need) : MeetLaw (meet o l t) o l t :=
  (meet_all _).1 o l t (Nat.le_refl _)

/-- The law of `+whole-into`. -/
theorem whole_law (o : Nat) (l : Need) (d : Nat) : MeetLaw (wholeInto o l d) o l (Need.this d) :=
  (meet_all _).2.1 o l d (Nat.le_refl _)

end Formalization.SkaModel.RunSpec
