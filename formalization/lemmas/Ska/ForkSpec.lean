import lemmas.Ska.ForkWalk
import lemmas.Ska.CompForkNeed
import lemmas.Compiler.CompRunGoalL

/-!
# One functional spec of `+fork`'s loop (track M18)

`+fork` (`forkL`, `Ska/CompLazyRun.lean`) forks the lazy need of a goal on a register `rc`; its loop
(`forkLoop`, `forkForks`, `forkBonds`) is specified here ONCE, by one mutual induction (`forkLoop_spec`,
`forkForks_spec`, `forkBonds_spec`; `fkSure` for `+fork-sure`), with no family in the statement.  What the run does:

* **The counters** (`FkOut.cnt`, `FkCnt`): `re` grows by two registers per register of the tree and one
  proxy per entry, `bo` by one (the root's join) and five labels per entry (two kids, the label the body
  moves to, the `%brz`, the entry's own join); `id` and `drop` stay.
* **The returned trees**: copies of the input (`LCopy`: the same tree, each sure need of the same
  shape, the same looks) with fresh registers (`FkOut.regs`, the two trees together apart, in
  `[g.re, g'.re)`) and fresh labels (apart, in `[g.bo, g'.bo)`).
* **The state** (`FkX`, at `drop = false`): against the state `g0` where `+fork` began (labels below
  `g0.bo` old), an owner map `ρ` takes each label the run made to the old label it belongs to (the entry
  it was made for, or the goal's target `top`).  An old block is the same, or at an entry of the tree the
  old block made an empty hop to a new `%brz` (`old`); each new block is one of the four puts (`NewB`):
  a join of `+fork-need`, a kid, a `%brz` on a proxy, a body moved off an entry by `+insert-hop`; every
  old body that moved is at a new label its entry owns (`site`); a new tag is the tag of the owner
  (`+copy-tag`); a new key of `cond` is a proxy of `rc` with the tag of an entry.  `JoinsAt`: per node
  of the tree, a join with the node's registers as parameters, owned by the node's label.
* **`forkL_spec`**: `+fork` itself, from a state whose blocks are below `bo`.
* **The exact layer** (track M22; the induction is `forkLoop_specX`, `forkLoop_spec` its projection): past a
  frontier `F` (the labels after the root's kids and join), `FkY`: each label has an owner among the entries, a
  re-pointed entry's old block ends in a hop, and each block is an exact put (`PutX`: a join to a label of its owner
  past `F`, a kid whose arguments are the parameters of a copy of its join's need, a `%brz` to two labels past `F`,
  an empty hop, the owner's old block); `NodeX`: each node's join at the counter `g.bo` and its kids' hops.
  Track M30: each owner is an entry (`FkY.ownE`, carried for the target by `FkFront`).  Track M34: what the run
  made, read against the trees (`Made`, `MadeB`: a new block's parameters are a sure need of the input tree at its
  owner, and each register a jump passes is a returned tree's at the jump's label, or the jump is the one of the
  owner's old block), in `NodeX.made` and the last conjunct of `forkForks_specX` and `forkBonds_specX`; the join's
  owner (`NodeX.own`).

The derived lemmas: `forkL_fkI` (`Ska/CondFamFork.lean`), `forkL_tie` (`Ska/TieKeepFork.lean`),
`forkLoop_fresh`, `forkL_fresh` (`Ska/CompGenJump.lean`), `fkl_spec`, `Compiler.forkL_spec`
(`Compiler/CompForkKeep.lean`); from the exact layer `sr_forkL` (`Ska/RunTotalReach.lean`), `kpa_forkL`
(`Glue/GuardCallsSix.lean`, track M30) and `fs_forkL` (`Ska/DownParVFork.lean`, track M34).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization

/-! ## Fresh ranges (moved here from `Compiler/CompForkKeep.lean`) -/

namespace Compiler

/-- No duplicate, every member in `[lo, hi)`. -/
def FR (lo hi : Nat) (L : List Nat) : Prop := L.Nodup ∧ ∀ y ∈ L, lo ≤ y ∧ y < hi

theorem FR.nil (lo hi : Nat) : FR lo hi [] := ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem FR.app {a b c : Nat} {L M : List Nat} (h1 : FR a b L) (h2 : FR b c M) (hab : a ≤ b) (hbc : b ≤ c) :
    FR a c (L ++ M) := by
  refine ⟨List.nodup_append.2 ⟨h1.1, h2.1, fun x hx y hy e => ?_⟩, fun y hy => ?_⟩
  · have := (h1.2 x hx).2; have := (h2.2 y hy).1; omega
  · rcases List.mem_append.1 hy with hy | hy
    · have := h1.2 y hy; constructor <;> omega
    · have := h2.2 y hy; constructor <;> omega

theorem FR.mono {lo hi lo' hi' : Nat} {L : List Nat} (h : FR lo hi L) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    FR lo' hi' L :=
  ⟨h.1, fun y hy => by have := h.2 y hy; constructor <;> omega⟩

theorem FR.perm {lo hi : Nat} {L M : List Nat} (h : FR lo hi L) (p : L.Perm M) : FR lo hi M :=
  ⟨p.nodup_iff.1 h.1, fun y hy => h.2 y (p.mem_iff.2 hy)⟩

theorem FR.left {lo hi : Nat} {L M : List Nat} (h : FR lo hi (L ++ M)) : FR lo hi L :=
  ⟨(List.nodup_append.1 h.1).1, fun y hy => h.2 y (List.mem_append_left _ hy)⟩

theorem FR.right {lo hi : Nat} {L M : List Nat} (h : FR lo hi (L ++ M)) : FR lo hi M :=
  ⟨(List.nodup_append.1 h.1).2.1, fun y hy => h.2 y (List.mem_append_right _ hy)⟩

theorem perm4 (a b c d : List Nat) : ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

theorem perm6 (a b c d e f : List Nat) :
    ((a ++ (b ++ c)) ++ (d ++ (e ++ f))).Perm ((a ++ d) ++ ((b ++ e) ++ (c ++ f))) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

theorem perm10 (a b c d e f g h i j : List Nat) :
    ((a ++ (b ++ (c ++ (d ++ e)))) ++ (f ++ (g ++ (h ++ (i ++ j))))).Perm
      ((a ++ (f ++ (b ++ g))) ++ ((c ++ h) ++ ((d ++ i) ++ (e ++ j)))) :=
  List.perm_iff_count.2 fun x => by simp only [List.count_append]; omega

end Compiler

namespace SkaModel
namespace Comp

open Nock Lazy Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## Copies -/

mutual
/-- **`l'` is a copy of `l`**: the same tree, each sure need of the same shape (`NCopy`) with the same
looks; the labels and registers are free. -/
def LCopy : Lazy S → Lazy S → Prop
  | mk s f b, mk s' f' b' => NCopy s.ned s'.ned ∧ s'.lok = s.lok ∧ FCopy f f' ∧ BCopy b b'

/-- The same over the forks. -/
def FCopy : List (ForkE S) → List (ForkE S) → Prop
  | [], [] => True
  | ((_, y), (_, n)) :: r, ((_, y'), (_, n')) :: r' => LCopy y y' ∧ LCopy n n' ∧ FCopy r r'
  | _, _ => False

/-- The same over the bonds. -/
def BCopy : List (Nat × Lazy S) → List (Nat × Lazy S) → Prop
  | [], [] => True
  | (_, l) :: r, (_, l') :: r' => LCopy l l' ∧ BCopy r r'
  | _, _ => False
end

mutual
/-- The labels of a tree are the labels of its entries, up to order. -/
theorem llabs_perm : ∀ l : Lazy S, (Compiler.llabs l).Perm ((entries l).map Prod.fst)
  | mk _ f b => List.perm_iff_count.2 fun x => by
    simp only [Compiler.llabs, entries, List.map_append, List.count_append, (flabs_perm f).count_eq, (blabs_perm b).count_eq]
    omega

theorem flabs_perm : ∀ f : List (ForkE S), (Compiler.flabs f).Perm ((forkEntries f).map Prod.fst)
  | [] => by simp [Compiler.flabs, forkEntries]
  | ((_, y), (_, n)) :: r => List.perm_iff_count.2 fun x => by
    simp only [Compiler.flabs, forkEntries, List.map_append, List.map_cons, List.count_cons, List.count_append,
      (llabs_perm y).count_eq, (llabs_perm n).count_eq, (flabs_perm r).count_eq]
    omega

theorem blabs_perm : ∀ b : List (Nat × Lazy S), (Compiler.blabs b).Perm ((bondEntries b).map Prod.fst)
  | [] => by simp [Compiler.blabs, bondEntries]
  | (_, l) :: r => List.perm_iff_count.2 fun x => by
    simp only [Compiler.blabs, bondEntries, List.map_append, List.map_cons, List.count_cons, List.count_append,
      (llabs_perm l).count_eq, (blabs_perm r).count_eq]
    omega
end

/-! ## The steps -/

/-- **The counters of a step**: `re` up by `dr`, `bo` up by `db`, `id` and `drop` kept. -/
structure FkCnt (dr db : Nat) (g g' : Gen Map) : Prop where
  re : g'.re = g.re + dr
  bo : g'.bo = g.bo + db
  id : g'.id = g.id
  drop : g'.drop = g.drop

/-- **No block, tag or key of `cond` changes.** -/
structure Same (g g' : Gen Map) : Prop where
  bl : g'.blocks = g.blocks
  tg : g'.tags = g.tags
  cd : g'.cond = g.cond

theorem Same.trans {g g1 g2 : Gen Map} (h1 : Same g g1) (h2 : Same g1 g2) : Same g g2 :=
  ⟨h2.bl.trans h1.bl, h2.tg.trans h1.tg, h2.cd.trans h1.cd⟩

/-- **At `drop = true` nothing changes** but the counters. -/
def SameIf (g g' : Gen Map) : Prop := g.drop = true → Same g g'

theorem Same.si {g g' : Gen Map} (h : Same g g') : SameIf g g' := fun _ => h

theorem SameIf.tr {g g1 g2 : Gen Map} (h1 : SameIf g g1) (d : g1.drop = g.drop) (h2 : SameIf g1 g2) :
    SameIf g g2 := fun hd => (h1 hd).trans (h2 (d.trans hd))

namespace FkSp

theorem oo_eq {g g' : Gen Map} {a : Nat} (h : (oo : CM Map Nat) g = some (a, g')) :
    a = g.bo ∧ FkCnt 0 1 g g' ∧ Same g g' := by
  cases h; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem re_eq {g g' : Gen Map} {a : Nat} (h : (re : CM Map Nat) g = some (a, g')) :
    a = g.re ∧ FkCnt 1 0 g g' ∧ Same g g' := by
  cases h; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem emit_eq {g g' : Gen Map} {b : Blob} {o : Nat} (h : (emit b : CM Map Nat) g = some (o, g')) :
    o = g.bo ∧ FkCnt 0 1 g g' ∧ g'.tags = g.tags ∧ g'.cond = g.cond ∧ SameIf g g' ∧
      (g.drop = false → g'.blocks = HoonMap.put g.blocks g.bo b) := by
  rw [emit_apply] at h
  cases h
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun hd => ⟨by simp [Gen.emitted, hd], rfl, rfl⟩,
    fun hd => by simp [Gen.emitted, hd]⟩

theorem emir_eq {g g' : Gen Map} {o : Nat} {b : Blob} {u : Unit} (h : (emir o b : CM Map Unit) g = some (u, g')) :
    FkCnt 0 0 g g' ∧ g'.tags = g.tags ∧ g'.cond = g.cond ∧ SameIf g g' ∧
      (g.drop = false → g'.blocks = HoonMap.put g.blocks o b) := by
  unfold emir at h
  cases h
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  cases drop
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, (fun hd => by simp at hd), fun _ => rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, (fun hd => by simp at hd)⟩

/-- `tos.foldl` of puts of one value. -/
theorem get_foldl_put {ν : Type} (t : ν) : ∀ (tos : List Nat) (m : Map ν) (u : Nat),
    HoonMap.get (tos.foldl (fun m o => HoonMap.put m o t) m) u = if u ∈ tos then some t else HoonMap.get m u
  | [], m, u => by simp
  | x :: xs, m, u => by
    rw [List.foldl_cons, get_foldl_put t xs, HoonMap.get_put]
    by_cases h1 : u ∈ xs
    · simp [h1]
    · by_cases h2 : u = x
      · simp [h2]
      · simp [h1, h2]

theorem copyTag_eq {frm : Nat} {tos : List Nat} {g g' : Gen Map} {u : Unit}
    (h : (copyTag frm tos : CM Map Unit) g = some (u, g')) :
    FkCnt 0 0 g g' ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ SameIf g g' ∧
      (g.drop = false → ∃ t, HoonMap.get g.tags frm = some t ∧
        g'.tags = tos.foldl (fun m o => HoonMap.put m o t) g.tags) := by
  unfold copyTag at h
  split at h
  · rename_i hdr
    cases h; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun hd => by rw [hdr] at hd; cases hd⟩
  · rename_i hdr
    obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
    cases h; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun hd => absurd hd hdr, fun _ => ⟨t, ht, rfl⟩⟩

theorem proxy_eq {r o p : Nat} {g g' : Gen Map} (h : (proxy r o : CM Map Nat) g = some (p, g')) :
    p = g.re ∧ FkCnt 1 0 g g' ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags ∧ SameIf g g' ∧
      (g.drop = false → ∃ t, HoonMap.get g.tags o = some t ∧ g'.cond = HoonMap.put g.cond g.re (r, t)) := by
  unfold proxy at h
  dsimp only at h
  split at h
  · rename_i hdr
    cases h
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun hd => by simp [hd] at hdr⟩
  · rename_i hdr
    obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, (fun hd => by simp [hd] at hdr), fun _ => ⟨t, ht, rfl⟩⟩

theorem insertHop_eq {a o1 o2 : Nat} {g g' : Gen Map} {u : Unit}
    (h : (insertHop a o1 o2 : CM Map Unit) g = some (u, g')) :
    FkCnt 0 0 g g' ∧ g'.tags = g.tags ∧ g'.cond = g.cond ∧ SameIf g g' ∧
      (g.drop = false → ∃ c, HoonMap.get g.blocks a = some c ∧ g'.blocks =
        HoonMap.put (HoonMap.put g.blocks o2 ⟨[], c.body, c.fin⟩) a { c with body := [], fin := Termin.hop ⟨[], o1⟩ }) := by
  unfold insertHop at h
  split at h
  · rename_i hdr
    cases h; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun hd => by rw [hdr] at hd; cases hd⟩
  · rename_i hdr
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun hd => absurd hd hdr, fun _ => ⟨c, hc, rfl⟩⟩
    · cases h

/-- `+insert-hop` moves a block that ends in a hop. -/
theorem insertHop_hop {a o1 o2 : Nat} {g g' : Gen Map} {u : Unit} {c : Blob}
    (h : (insertHop a o1 o2 : CM Map Unit) g = some (u, g')) (hd : g.drop = false)
    (hc : HoonMap.get g.blocks a = some c) : ∃ jt, c.fin = Termin.hop jt := by
  unfold insertHop at h
  rw [if_neg (by simp [hd])] at h
  obtain ⟨b, eb, h⟩ := Option.bind_eq_some_iff.mp h
  rw [hc] at eb
  cases eb
  dsimp only at h
  split at h
  · rename_i jt hf; exact ⟨jt, hf⟩
  · cases h

/-- **The loop of `+fork-need`**: two needs of the shape of `ned` from `2 |ned|` fresh registers. -/
theorem needGo : ∀ (ned : Need) (g g' : Gen Map) (n0 n1 : Need),
    (forkNeedGo ned : CM Map (Need × Need)) g = some ((n0, n1), g') →
    FkCnt (2 * (flattenNeed ned).length) 0 g g' ∧ Same g g' ∧ NCopy ned n0 ∧ NCopy ned n1 ∧
      FR g.re g'.re (flattenNeed n0 ++ flattenNeed n1)
  | Need.none, g, g', n0, n1, h => by
    simp only [forkNeedGo, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨⟨by simp [flattenNeed], rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, trivial, trivial, FR.nil _ _⟩
  | Need.this _, g, g', n0, n1, h => by
    rw [forkNeedGo] at h
    obtain ⟨r0, ga, ha, h⟩ := bind_some h
    obtain ⟨rfl, ⟨ra, ba, ia, da⟩, Sa⟩ := re_eq ha
    obtain ⟨r1, gb, hb, h⟩ := bind_some h
    obtain ⟨rfl, ⟨rb, bb, ib, db⟩, Sb⟩ := re_eq hb
    rw [pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨⟨by simp only [flattenNeed, List.length_singleton]; omega, by omega, by omega, by rw [db, da]⟩,
      Sa.trans Sb, trivial, trivial, ⟨by simp [flattenNeed]; omega, fun y hy => ?_⟩⟩
    simp only [flattenNeed, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> constructor <;> omega
  | Need.pair p q, g, g', n0, n1, h => by
    rw [forkNeedGo] at h
    obtain ⟨⟨h0, h1⟩, g1, hp, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨t0, t1⟩, g2, hq, h⟩ := bind_some h
    dsimp only at h
    rw [pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨⟨r1, b1, i1, d1⟩, S1, cp0, cp1, Fp⟩ := needGo p g g1 h0 h1 hp
    obtain ⟨⟨r2, b2, i2, d2⟩, S2, cq0, cq1, Fq⟩ := needGo q g1 g2 t0 t1 hq
    refine ⟨⟨by simp only [flattenNeed, List.length_append]; omega, by omega, by omega, by rw [d2, d1]⟩,
      S1.trans S2, ⟨cp0, cq0⟩, ⟨cp1, cq1⟩, ?_⟩
    simp only [flattenNeed]
    exact (Fp.app Fq (by omega) (by omega)).perm (perm4 _ _ _ _)
  | Need.both _ p q, g, g', n0, n1, h => by
    rw [forkNeedGo] at h
    obtain ⟨r0, ga, ha, h⟩ := bind_some h
    obtain ⟨rfl, ⟨ra, ba, ia, da⟩, Sa⟩ := re_eq ha
    obtain ⟨r1, gb, hb, h⟩ := bind_some h
    obtain ⟨rfl, ⟨rb, bb, ib, db⟩, Sb⟩ := re_eq hb
    obtain ⟨⟨h0, h1⟩, g1, hp, h⟩ := bind_some h
    dsimp only at h
    obtain ⟨⟨t0, t1⟩, g2, hq, h⟩ := bind_some h
    dsimp only at h
    rw [pure_apply] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨⟨r1', b1, i1, d1⟩, S1, cp0, cp1, Fp⟩ := needGo p gb g1 h0 h1 hp
    obtain ⟨⟨r2, b2, i2, d2⟩, S2, cq0, cq1, Fq⟩ := needGo q g1 g2 t0 t1 hq
    refine ⟨⟨by simp only [flattenNeed, List.length_cons, List.length_append]; omega, by omega, by omega,
      by rw [d2, d1, db, da]⟩, ((Sa.trans Sb).trans S1).trans S2, ⟨cp0, cq0⟩, ⟨cp1, cq1⟩, ?_⟩
    have F2 : FR g.re gb.re ([g.re] ++ [ga.re]) :=
      ⟨by simp; omega, fun y hy => by
        simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> constructor <;> omega⟩
    simp only [flattenNeed]
    exact (F2.app (Fp.app Fq (by omega) (by omega)) (by omega) (by omega)).perm (perm6 _ _ _ _ _ _).symm

end FkSp

open FkSp

/-! ## The state of the loop, at `drop = false` -/

/-- **A block `+fork` puts at a new label `u`**, against the start's blocks `bl0`, with owners `ρ`: a join of
`+fork-need` (the parameters of a need, a hop to a target with the owner of `u`), an empty hop (a kid of `+fork-need`,
or what an entry's second `+insert-hop` moves off it), a `%brz` on a proxy to two kids, or the body of the owner's
block in `bl0` (what `+insert-hop` moves off an entry); every target below `bo`. -/
def NewB (bl0 : Map Blob) (top bo : Nat) (ρ : Nat → Nat) (u : Nat) (b : Blob) : Prop :=
  (∃ ned t, b = ⟨flattenNeed ned, [], Termin.hop (jmp0 t)⟩ ∧ (t < bo ∧ ρ t = ρ u ∨ t = top ∧ ρ u = top)) ∨
  (∃ as j, b = ⟨[], [], Termin.hop ⟨as, j⟩⟩ ∧ j < bo ∧ ρ j = ρ u) ∨
  (∃ p k0 k1, b = ⟨[], [], Termin.brz p (jmp0 k0) (jmp0 k1)⟩ ∧ k0 < bo ∧ k1 < bo ∧ ρ k0 = ρ u ∧ ρ k1 = ρ u) ∨
  (∃ c, b = ⟨[], c.body, c.fin⟩ ∧ HoonMap.get bl0 (ρ u) = some c)

theorem NewB.mono {bl0 : Map Blob} {top bo bo' u : Nat} {ρ ρ' : Nat → Nat} {b : Blob} (h : NewB bl0 top bo ρ u b)
    (hbo : bo ≤ bo') (ha : ∀ x, x < bo → ρ' x = ρ x) (hu : u < bo) : NewB bl0 top bo' ρ' u b := by
  rcases h with ⟨ned, t, rfl, ⟨ht, hr⟩ | ⟨ht, hr⟩⟩ | ⟨as, j, rfl, hj, hr⟩ | ⟨p, k0, k1, rfl, h0, h1, r0, r1⟩ |
    ⟨c, rfl, hc⟩
  · exact Or.inl ⟨ned, t, rfl, Or.inl ⟨by omega, by rw [ha t ht, ha u hu, hr]⟩⟩
  · exact Or.inl ⟨ned, t, rfl, Or.inr ⟨ht, by rw [ha u hu, hr]⟩⟩
  · exact Or.inr (Or.inl ⟨as, j, rfl, by omega, by rw [ha j hj, ha u hu, hr]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, k0, k1, rfl, by omega, by omega, by rw [ha k0 h0, ha u hu, r0],
      by rw [ha k1 h1, ha u hu, r1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, rfl, by rw [ha u hu]; exact hc⟩))

/-- **The state of `+fork`'s loop against the state `g0` where `+fork` began** (labels below `g0.bo` old), with
owners `ρ` (the identity on old labels): every block below `bo`; an old block is the same, or at an entry (`E`) the
old block with an empty hop to a new label it owns (`+insert-hop`); a new block is one of the puts (`NewB`); an old
block that changed has its body at a new label it owns; a new tag is the tag of the owner (`+copy-tag`); a new key of
`cond` is a fresh proxy of `rc` with the tag of an entry. -/
structure FkX (rc : Nat) (E : Nat → Prop) (top : Nat) (g0 : Gen Map) (ρ : Nat → Nat) (g : Gen Map) : Prop where
  bo : g0.bo ≤ g.bo
  re : g0.re ≤ g.re
  id : ∀ u, u < g0.bo → ρ u = u
  lab : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo
  old : ∀ u, u < g0.bo → HoonMap.get g.blocks u = HoonMap.get g0.blocks u ∨
    (E u ∧ ∃ b0 v, HoonMap.get g0.blocks u = some b0 ∧
      HoonMap.get g.blocks u = some { b0 with body := [], fin := Termin.hop (jmp0 v) } ∧ g0.bo ≤ v ∧ v < g.bo ∧
      ρ v = u)
  new : ∀ u b, g0.bo ≤ u → HoonMap.get g.blocks u = some b → NewB g0.blocks top g.bo ρ u b
  site : ∀ u b0, u < g0.bo → HoonMap.get g0.blocks u = some b0 → HoonMap.get g.blocks u ≠ some b0 →
    ∃ w, g0.bo ≤ w ∧ w < g.bo ∧ ρ w = u ∧ HoonMap.get g.blocks w = some ⟨[], b0.body, b0.fin⟩
  tags : ∀ u, HoonMap.get g.tags u = HoonMap.get g0.tags u ∨
    (g0.bo ≤ u ∧ u < g.bo ∧ HoonMap.get g.tags u = HoonMap.get g0.tags (ρ u))
  cond : ∀ k, HoonMap.get g.cond k = HoonMap.get g0.cond k ∨
    (g0.re ≤ k ∧ k < g.re ∧ ∃ a t, E a ∧ HoonMap.get g0.tags a = some t ∧ HoonMap.get g.cond k = some (rc, t))

/-- **A run from `(g, ρ)` to `(g', ρ')`**: `bo` up, the owners kept below `g.bo`, every block at a new label kept,
and every new label below `g.bo` off `L` unchanged. -/
structure FkK (F : Nat) (L : List Nat) (g : Gen Map) (ρ : Nat → Nat) (g' : Gen Map) (ρ' : Nat → Nat) : Prop where
  bo : g.bo ≤ g'.bo
  agree : ∀ u, u < g.bo → ρ' u = ρ u
  keep : ∀ u b, F ≤ u → HoonMap.get g.blocks u = some b → HoonMap.get g'.blocks u = some b
  frame : ∀ u, F ≤ u → u < g.bo → u ∉ L → HoonMap.get g'.blocks u = HoonMap.get g.blocks u

theorem FkK.trans {F : Nat} {L1 L2 : List Nat} {g g1 g2 : Gen Map} {ρ ρ1 ρ2 : Nat → Nat}
    (a : FkK F L1 g ρ g1 ρ1) (b : FkK F L2 g1 ρ1 g2 ρ2) : FkK F (L1 ++ L2) g ρ g2 ρ2 where
  bo := Nat.le_trans a.bo b.bo
  agree u hu := (b.agree u (Nat.lt_of_lt_of_le hu a.bo)).trans (a.agree u hu)
  keep u x hu e := b.keep u x hu (a.keep u x hu e)
  frame u h1 h2 h3 := by
    rw [List.mem_append, not_or] at h3
    rw [b.frame u h1 (Nat.lt_of_lt_of_le h2 a.bo) h3.2, a.frame u h1 h2 h3.1]

theorem FkK.wk {F : Nat} {L L' : List Nat} {g g' : Gen Map} {ρ ρ' : Nat → Nat} (h : FkK F L g ρ g' ρ')
    (hL : ∀ u ∈ L, u < g.bo → u ∈ L') : FkK F L' g ρ g' ρ' :=
  ⟨h.bo, h.agree, h.keep, fun u h1 h2 h3 => h.frame u h1 h2 fun hu => h3 (hL u hu h2)⟩

/-- **A join of `+fork-need` for the need `ned` at a new label that `z` owns.** -/
def JoinAt (F : Nat) (ρ : Nat → Nat) (bl : Map Blob) (z : Nat) (ned : Need) : Prop :=
  ∃ o', F ≤ o' ∧ ρ o' = z ∧ ∃ t, HoonMap.get bl o' = some ⟨flattenNeed ned, [], Termin.hop (jmp0 t)⟩

/-- The same for every node `(z, l)` of a list. -/
def JoinsAt (F : Nat) (ρ : Nat → Nat) (bl : Map Blob) (es : List (Nat × Lazy S)) : Prop :=
  ∀ e ∈ es, JoinAt F ρ bl e.1 e.2.sure.ned

section State
variable {rc : Nat} {E : Nat → Prop} {top : Nat} {g0 g g' : Gen Map} {ρ ρ' : Nat → Nat}

theorem FkX.empty (h : FkX rc E top g0 ρ g) {u : Nat} (hu : g.bo ≤ u) : HoonMap.get g.blocks u = none := by
  cases e : HoonMap.get g.blocks u with
  | none => rfl
  | some b => exact absurd (h.lab u b e) (by omega)

theorem FkX.tag0 (h : FkX rc E top g0 ρ g) {a : Nat} (ha : a < g0.bo) : HoonMap.get g.tags a = HoonMap.get g0.tags a := by
  rcases h.tags a with e | ⟨h1, -⟩
  · exact e
  · omega

theorem JoinAt.up {L : List Nat} {z : Nat} {ned : Need} (j : JoinAt g0.bo ρ g.blocks z ned) (h : FkX rc E top g0 ρ g)
    (k : FkK g0.bo L g ρ g' ρ') : JoinAt g0.bo ρ' g'.blocks z ned := by
  obtain ⟨o', h1, h2, t, h3⟩ := j
  exact ⟨o', h1, by rw [k.agree o' (h.lab _ _ h3)]; exact h2, t, k.keep _ _ h1 h3⟩

theorem JoinsAt.up {L : List Nat} {es : List (Nat × Lazy S)} (j : JoinsAt g0.bo ρ g.blocks es)
    (h : FkX rc E top g0 ρ g) (k : FkK g0.bo L g ρ g' ρ') : JoinsAt g0.bo ρ' g'.blocks es :=
  fun e he => (j e he).up h k

/-- **The start**: no block at or past `bo`. -/
theorem FkX.init (rc : Nat) (E : Nat → Prop) (top : Nat) (hl : ∀ u b, HoonMap.get g0.blocks u = some b → u < g0.bo)
    (hρ : ∀ u, u < g0.bo → ρ u = u) : FkX rc E top g0 ρ g0 :=
  ⟨Nat.le_refl _, Nat.le_refl _, hρ, hl, fun _ _ => Or.inl rfl, fun u b hu e => absurd (hl u b e) (by omega),
    fun _ _ _ h0 hn => absurd h0 hn, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩

/-- **A step that puts no block**: new labels, new registers, new tags, new keys of `cond`. -/
theorem FkX.grow (h : FkX rc E top g0 ρ g) (hb : g'.blocks = g.blocks) (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re)
    (ha : ∀ u, u < g.bo → ρ' u = ρ u)
    (ht : ∀ u, HoonMap.get g'.tags u = HoonMap.get g.tags u ∨
      (g0.bo ≤ u ∧ u < g'.bo ∧ HoonMap.get g'.tags u = HoonMap.get g0.tags (ρ' u)))
    (hc : ∀ k, HoonMap.get g'.cond k = HoonMap.get g.cond k ∨ (g0.re ≤ k ∧ k < g'.re ∧
      ∃ a t, E a ∧ HoonMap.get g0.tags a = some t ∧ HoonMap.get g'.cond k = some (rc, t))) :
    FkX rc E top g0 ρ' g' ∧ FkK g0.bo [] g ρ g' ρ' := by
  have hb0 := h.bo
  have hr0 := h.re
  refine ⟨⟨by omega, by omega, fun u hu => (ha u (by omega)).trans (h.id u hu), fun u b e => ?_, fun u hu => ?_,
    fun u b hu e => ?_, fun u b0 hu h0 hn => ?_, fun u => ?_, fun k => ?_⟩,
    ⟨hbo, ha, fun u b _ e => by rw [hb]; exact e, fun u _ _ _ => by rw [hb]⟩⟩
  · rw [hb] at e; have := h.lab u b e; omega
  · rw [hb]
    rcases h.old u hu with e | ⟨hE, b1, v, h1, h2, h3, h4, h5⟩
    · exact Or.inl e
    · exact Or.inr ⟨hE, b1, v, h1, h2, h3, by omega, by rw [ha v h4]; exact h5⟩
  · rw [hb] at e; exact (h.new u b hu e).mono hbo ha (h.lab u b e)
  · rw [hb] at hn ⊢
    obtain ⟨w, w1, w2, w3, w4⟩ := h.site u b0 hu h0 hn
    exact ⟨w, w1, by omega, by rw [ha w w2]; exact w3, w4⟩
  · rcases ht u with e | e
    · rw [e]
      rcases h.tags u with e' | ⟨h1, h2, h3⟩
      · exact Or.inl e'
      · exact Or.inr ⟨h1, by omega, by rw [ha u h2]; exact h3⟩
    · exact Or.inr e
  · rcases hc k with e | e
    · rw [e]
      rcases h.cond k with e' | ⟨h1, h2, h3⟩
      · exact Or.inl e'
      · exact Or.inr ⟨h1, by omega, h3⟩
    · exact Or.inr e

/-- **A step that changes nothing but the counters.** -/
theorem FkX.same (h : FkX rc E top g0 ρ g) (hS : Same g g') (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re)
    (ha : ∀ u, u < g.bo → ρ' u = ρ u) : FkX rc E top g0 ρ' g' ∧ FkK g0.bo [] g ρ g' ρ' :=
  h.grow hS.bl hbo hre ha (fun u => Or.inl (by rw [hS.tg])) (fun k => Or.inl (by rw [hS.cd]))

/-- **`+copy-tag`** from an entry `a` to labels it owns. -/
theorem FkX.tag {a : Nat} {tos : List Nat} {t : List Nat} (h : FkX rc E top g0 ρ g)
    (hT : g'.tags = tos.foldl (fun m o => HoonMap.put m o t) g.tags) (ht : HoonMap.get g.tags a = some t)
    (hb : g'.blocks = g.blocks) (hc : g'.cond = g.cond) (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re) (ha : a < g0.bo)
    (hto : ∀ u ∈ tos, g0.bo ≤ u ∧ u < g.bo ∧ ρ u = a) : FkX rc E top g0 ρ g' ∧ FkK g0.bo [] g ρ g' ρ :=
  h.grow hb hbo hre (fun _ _ => rfl) (fun u => by
    rw [hT, get_foldl_put]
    by_cases hu : u ∈ tos
    · obtain ⟨h1, h2, h3⟩ := hto u hu
      exact Or.inr ⟨h1, by omega, by rw [if_pos hu, h3, ← h.tag0 ha, ht]⟩
    · exact Or.inl (if_neg hu)) (fun k => Or.inl (by rw [hc]))

/-- **`+proxy`** of `rc` at an entry `a`. -/
theorem FkX.cnd {a : Nat} {t : List Nat} (h : FkX rc E top g0 ρ g)
    (hC : g'.cond = HoonMap.put g.cond g.re (rc, t)) (ht : HoonMap.get g.tags a = some t) (hE : E a) (ha : a < g0.bo)
    (hb : g'.blocks = g.blocks) (hT : g'.tags = g.tags) (hbo : g.bo ≤ g'.bo) (hre : g.re < g'.re) :
    FkX rc E top g0 ρ g' ∧ FkK g0.bo [] g ρ g' ρ :=
  h.grow hb hbo (by omega) (fun _ _ => rfl) (fun u => Or.inl (by rw [hT])) (fun k => by
    by_cases hk : k = g.re
    · exact Or.inr ⟨by have := h.re; omega, by omega, a, t, hE, by rw [← h.tag0 ha, ht],
        by rw [hC, HoonMap.get_put, if_pos hk]⟩
    · exact Or.inl (by rw [hC, HoonMap.get_put, if_neg hk]))

/-- **A put at a new label without a block** (`+emit`, `+emir` at a kid). -/
theorem FkX.put {k : Nat} {b : Blob} (h : FkX rc E top g0 ρ g) (hb : g'.blocks = HoonMap.put g.blocks k b)
    (ht : g'.tags = g.tags) (hc : g'.cond = g.cond) (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re)
    (ha : ∀ u, u < g.bo → ρ' u = ρ u) (hk0 : g0.bo ≤ k) (hk : k < g'.bo) (hn : HoonMap.get g.blocks k = none)
    (hB : NewB g0.blocks top g'.bo ρ' k b) : FkX rc E top g0 ρ' g' ∧ FkK g0.bo [k] g ρ g' ρ' := by
  have hb0 := h.bo
  have hr0 := h.re
  have G : ∀ u, HoonMap.get g'.blocks u = if u = k then some b else HoonMap.get g.blocks u := fun u => by
    rw [hb, HoonMap.get_put]
  refine ⟨⟨by omega, by omega, fun u hu => (ha u (by omega)).trans (h.id u hu), fun u b' e => ?_, fun u hu => ?_,
    fun u b' hu e => ?_, fun u b0 hu h0 hn' => ?_, fun u => ?_, fun j => ?_⟩, ⟨hbo, ha, fun u b' _ e => ?_,
    fun u _ _ hu => by rw [G, if_neg (by simpa using hu)]⟩⟩
  · rw [G] at e
    by_cases p : u = k
    · omega
    · rw [if_neg p] at e; have := h.lab u b' e; omega
  · rw [G, if_neg (by omega)]
    rcases h.old u hu with e | ⟨hE, b1, v, h1, h2, h3, h4, h5⟩
    · exact Or.inl e
    · exact Or.inr ⟨hE, b1, v, h1, h2, h3, by omega, by rw [ha v h4]; exact h5⟩
  · rw [G] at e
    by_cases p : u = k
    · rw [if_pos p] at e; cases e; subst p; exact hB
    · rw [if_neg p] at e; exact (h.new u b' hu e).mono hbo ha (h.lab u b' e)
  · rw [G, if_neg (by omega)] at hn'
    obtain ⟨w, w1, w2, w3, w4⟩ := h.site u b0 hu h0 hn'
    refine ⟨w, w1, by omega, by rw [ha w w2]; exact w3, ?_⟩
    rw [G, if_neg (fun e => by rw [e, hn] at w4; cases w4)]; exact w4
  · rw [ht]
    rcases h.tags u with e' | ⟨h1, h2, h3⟩
    · exact Or.inl e'
    · exact Or.inr ⟨h1, by omega, by rw [ha u h2]; exact h3⟩
  · rw [hc]
    rcases h.cond j with e' | ⟨h1, h2, h3⟩
    · exact Or.inl e'
    · exact Or.inr ⟨h1, by omega, h3⟩
  · rw [G, if_neg (fun p => by rw [p, hn] at e; cases e)]; exact e

/-- **`+insert-hop` at an entry `a`**: its body to the new label `o2` without a block, an empty hop to the new label
`o1`; both owned by `a`. -/
theorem FkX.ins {a o1 o2 : Nat} {c : Blob} (h : FkX rc E top g0 ρ g) (hc0 : HoonMap.get g.blocks a = some c)
    (hb : g'.blocks = HoonMap.put (HoonMap.put g.blocks o2 ⟨[], c.body, c.fin⟩) a
      { c with body := [], fin := Termin.hop ⟨[], o1⟩ })
    (ht : g'.tags = g.tags) (hc : g'.cond = g.cond) (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re)
    (ha : a < g0.bo) (hE : E a) (h1 : g0.bo ≤ o1) (h1' : o1 < g.bo) (r1 : ρ o1 = a)
    (h2 : g0.bo ≤ o2) (h2' : o2 < g.bo) (r2 : ρ o2 = a) (hn : HoonMap.get g.blocks o2 = none) :
    FkX rc E top g0 ρ g' ∧ FkK g0.bo [o2] g ρ g' ρ := by
  have hb0 := h.bo
  have hr0 := h.re
  have G : ∀ u, HoonMap.get g'.blocks u = if u = a then some { c with body := [], fin := Termin.hop ⟨[], o1⟩ }
      else if u = o2 then some ⟨[], c.body, c.fin⟩ else HoonMap.get g.blocks u := fun u => by
    rw [hb, HoonMap.get_put, HoonMap.get_put]
  have OA : ∃ b0, HoonMap.get g0.blocks a = some b0 ∧ (c = b0 ∨ ∃ v, c = { b0 with body := [], fin := Termin.hop (jmp0 v) } ∧
      v < g.bo ∧ ρ v = a) := by
    rcases h.old a ha with e | ⟨-, b0, v, e0, e1, -, e3, e4⟩
    · exact ⟨c, by rw [← e, hc0], Or.inl rfl⟩
    · rw [hc0] at e1
      exact ⟨b0, e0, Or.inr ⟨v, Option.some.inj e1, e3, e4⟩⟩
  refine ⟨⟨by omega, by omega, h.id, fun u b e => ?_, fun u hu => ?_, fun u b hu e => ?_, fun u b0 hu h0 hn' => ?_,
    fun u => ?_, fun k => ?_⟩, ⟨hbo, fun _ _ => rfl, fun u b hu e => ?_, fun u hu _ hu' => ?_⟩⟩
  · rw [G] at e
    by_cases p : u = a
    · omega
    · by_cases q : u = o2
      · omega
      · rw [if_neg p, if_neg q] at e; have := h.lab u b e; omega
  · rw [G]
    by_cases p : u = a
    · subst p
      rw [if_pos rfl]
      obtain ⟨b0, e0, hc'⟩ := OA
      refine Or.inr ⟨hE, b0, o1, e0, ?_, h1, by omega, r1⟩
      rcases hc' with rfl | ⟨v, rfl, -⟩ <;> rfl
    · rw [if_neg p, if_neg (by omega)]
      rcases h.old u hu with e | ⟨hE', b1, v, e0, e1, e2, e3, e4⟩
      · exact Or.inl e
      · exact Or.inr ⟨hE', b1, v, e0, e1, e2, by omega, e4⟩
  · rw [G, if_neg (by omega)] at e
    by_cases q : u = o2
    · subst q
      rw [if_pos rfl] at e
      cases e
      obtain ⟨b0, e0, hc'⟩ := OA
      rcases hc' with rfl | ⟨v, rfl, hv, rv⟩
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, by rw [r2]; exact e0⟩))
      · exact Or.inr (Or.inl ⟨[], v, rfl, by omega, by rw [rv, r2]⟩)
    · rw [if_neg q] at e
      exact (h.new u b hu e).mono hbo (fun _ _ => rfl) (h.lab u b e)
  · by_cases hcb : HoonMap.get g.blocks u = some b0
    · by_cases p : u = a
      · subst p
        rw [hc0] at hcb
        cases hcb
        exact ⟨o2, h2, by omega, r2, by rw [G, if_neg (by omega), if_pos rfl]⟩
      · exact absurd (by rw [G, if_neg p, if_neg (by omega)]; exact hcb) hn'
    · obtain ⟨w, w1, w2, w3, w4⟩ := h.site u b0 hu h0 hcb
      refine ⟨w, w1, by omega, w3, ?_⟩
      rw [G, if_neg (by omega), if_neg (fun e => by rw [e, hn] at w4; cases w4)]; exact w4
  · rw [ht]
    rcases h.tags u with e' | ⟨x1, x2, x3⟩
    · exact Or.inl e'
    · exact Or.inr ⟨x1, by omega, x3⟩
  · rw [hc]
    rcases h.cond k with e' | ⟨x1, x2, x3⟩
    · exact Or.inl e'
    · exact Or.inr ⟨x1, by omega, x3⟩
  · rw [G, if_neg (by omega), if_neg (fun p => by rw [p, hn] at e; cases e)]; exact e
  · rw [G, if_neg (by omega), if_neg (by simpa using hu')]

end State

/-! ## The exact layer (track M22) -/

/-- **An exact put at a label `u` from the frontier `F` on** (past the root's kids and join), against the blocks `B`
at the frontier, with owners `ρ`: a join of `+fork-need` (to a label from `F` on with the owner of `u`), a kid (its
arguments the parameters of a copy `n` of its join's need, to that join), a `%brz` to two labels from `F` on with the
owner of `u`, an empty hop to one (what a second `+insert-hop` moves off the owner), or the owner's block in `B`, which
ends in a hop (what the first `+insert-hop` moves off it). -/
def PutX (B : Map Blob) (F bo : Nat) (ρ : Nat → Nat) (bl : Map Blob) (u : Nat) (b : Blob) : Prop :=
  (∃ ned t, b = ⟨flattenNeed ned, [], Termin.hop (jmp0 t)⟩ ∧ F ≤ t ∧ t < bo ∧ ρ t = ρ u) ∨
  (∃ ned n j t, NCopy ned n ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed n).map some, j⟩⟩ ∧ F ≤ j ∧ j < bo ∧ ρ j = ρ u ∧
    HoonMap.get bl j = some ⟨flattenNeed ned, [], Termin.hop (jmp0 t)⟩) ∨
  (∃ p k0 k1, b = ⟨[], [], Termin.brz p (jmp0 k0) (jmp0 k1)⟩ ∧ F ≤ k0 ∧ k0 < bo ∧ F ≤ k1 ∧ k1 < bo ∧
    ρ k0 = ρ u ∧ ρ k1 = ρ u) ∨
  (∃ v, b = ⟨[], [], Termin.hop (jmp0 v)⟩ ∧ F ≤ v ∧ v < bo ∧ ρ v = ρ u) ∨
  (∃ c jt, b = ⟨[], c.body, c.fin⟩ ∧ HoonMap.get B (ρ u) = some c ∧ c.fin = Termin.hop jt)

theorem PutX.mono {B bl bl' : Map Blob} {F bo bo' u : Nat} {ρ ρ' : Nat → Nat} {b : Blob} (h : PutX B F bo ρ bl u b)
    (hbo : bo ≤ bo') (ha : ∀ x, x < bo → ρ' x = ρ x) (hu : u < bo)
    (hk : ∀ x c, F ≤ x → HoonMap.get bl x = some c → HoonMap.get bl' x = some c) : PutX B F bo' ρ' bl' u b := by
  rcases h with ⟨ned, t, rfl, h1, h2, h3⟩ | ⟨ned, n, j, t, hn, rfl, h1, h2, h3, h4⟩ |
    ⟨p, k0, k1, rfl, h1, h2, h3, h4, h5, h6⟩ | ⟨v, rfl, h1, h2, h3⟩ | ⟨c, jt, rfl, h1, h2⟩
  · exact Or.inl ⟨ned, t, rfl, h1, by omega, by rw [ha t h2, ha u hu, h3]⟩
  · exact Or.inr (Or.inl ⟨ned, n, j, t, hn, rfl, h1, by omega, by rw [ha j h2, ha u hu, h3], hk j _ h1 h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, k0, k1, rfl, h1, by omega, h3, by omega, by rw [ha k0 h2, ha u hu, h5],
      by rw [ha k1 h4, ha u hu, h6]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, h1, by omega, by rw [ha v h2, ha u hu, h3]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, jt, rfl, by rw [ha u hu]; exact h1, h2⟩)))

/-- **Where an exact put jumps**: to a label from `F` on with the same owner, or along the hop of the owner's block in
`B`. -/
theorem PutX.jumps {B bl : Map Blob} {F bo u : Nat} {ρ : Nat → Nat} {b : Blob} (h : PutX B F bo ρ bl u b) {j : Jmp}
    (hj : j ∈ finJumps b.fin) :
    (F ≤ j.there ∧ j.there < bo ∧ ρ j.there = ρ u) ∨ ∃ c, HoonMap.get B (ρ u) = some c ∧ c.fin = Termin.hop j := by
  rcases h with ⟨ned, t, rfl, h1, h2, h3⟩ | ⟨ned, n, k, t, -, rfl, h1, h2, h3, -⟩ |
    ⟨p, k0, k1, rfl, h1, h2, h3, h4, h5, h6⟩ | ⟨v, rfl, h1, h2, h3⟩ | ⟨c, jt, rfl, h1, h2⟩
  · simp only [finJumps, List.mem_singleton] at hj; subst hj; exact Or.inl ⟨h1, h2, h3⟩
  · simp only [finJumps, List.mem_singleton] at hj; subst hj; exact Or.inl ⟨h1, h2, h3⟩
  · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact Or.inl ⟨h1, h2, h5⟩
    · exact Or.inl ⟨h3, h4, h6⟩
  · simp only [finJumps, List.mem_singleton] at hj; subst hj; exact Or.inl ⟨h1, h2, h3⟩
  · simp only [h2, finJumps, List.mem_singleton] at hj; subst hj; exact Or.inr ⟨c, h1, h2⟩

/-- **The exact layer of `+fork`'s state** (track M22), from a frontier `F` on, against the blocks `B` at the frontier
and the bound `O` of the entries: each label from `F` on has an owner below `O`, an entry (`E`, track M30); a block
below `O` is the one of `B`, or the one of `B` (which ends in a hop) with an empty hop to a label from `F` on that it
owns (`+insert-hop`); each block from `F` on is an exact put (`PutX`). -/
structure FkY (E : Nat → Prop) (F : Nat) (B : Map Blob) (O : Nat) (ρ : Nat → Nat) (g : Gen Map) : Prop where
  own : ∀ u, F ≤ u → u < g.bo → ρ u < O
  ownE : ∀ u, F ≤ u → u < g.bo → E (ρ u)
  old : ∀ u, u < O → HoonMap.get g.blocks u = HoonMap.get B u ∨
    ∃ b0 jt v, HoonMap.get B u = some b0 ∧ b0.fin = Termin.hop jt ∧
      HoonMap.get g.blocks u = some { b0 with body := [], fin := Termin.hop (jmp0 v) } ∧ F ≤ v ∧ v < g.bo ∧ ρ v = u
  new : ∀ u b, F ≤ u → HoonMap.get g.blocks u = some b → PutX B F g.bo ρ g.blocks u b

/-- **A block `+fork` made, read against the trees** (track M34), at a label `u` with owners `ρ`, against the blocks
`B` at the frontier: each parameter is a register of the sure need of a node of `es` (the input tree) at the owner of
`u`, and each register a jump passes is one of the sure need of a node of `ks` (the returned trees) at `u` itself (a
kid), or the jump is the hop of the owner's block in `B` (a moved body). -/
def MadeB (B : Map Blob) (ρ : Nat → Nat) (es ks : List (Nat × Lazy S)) (u : Nat) (b : Blob) : Prop :=
  (∀ q ∈ b.par, ∃ e ∈ es, e.1 = ρ u ∧ q ∈ flattenNeed e.2.sure.ned) ∧
  ∀ j ∈ finJumps b.fin, ∀ r, some r ∈ j.args →
    (∃ e ∈ ks, e.1 = u ∧ r ∈ flattenNeed e.2.sure.ned) ∨ ∃ c, HoonMap.get B (ρ u) = some c ∧ c.fin = Termin.hop j

/-- **What a run made** (track M34): every label of `[lo, hi)` has a block, and it is `MadeB`. -/
def Made (B : Map Blob) (ρ : Nat → Nat) (es ks : List (Nat × Lazy S)) (lo hi : Nat) (bl : Map Blob) : Prop :=
  ∀ u, lo ≤ u → u < hi → ∃ b, HoonMap.get bl u = some b ∧ MadeB B ρ es ks u b

/-- **The node's three blocks** (track M22): the join at `J` (the parameters of the node's sure need, a hop to `o`,
owned by `w`, the owner of `o` where the loop began) and the kids `o0`, `o1`, which hop to it with the parameters of the copies' sure needs; and what the
run made past the join, up to `hi` (track M34: the input's entries, the returned trees' entries). -/
structure NodeX (B : Map Blob) (ρ : Nat → Nat) (bl : Map Blob) (o o0 o1 J w hi : Nat) (l l0 l1 : Lazy S) : Prop where
  join : HoonMap.get bl J = some ⟨flattenNeed l.sure.ned, [], Termin.hop (jmp0 o)⟩
  kid0 : HoonMap.get bl o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed l0.sure.ned).map some, J⟩⟩
  kid1 : HoonMap.get bl o1 = some ⟨[], [], Termin.hop ⟨(flattenNeed l1.sure.ned).map some, J⟩⟩
  own : ρ J = w
  made : Made B ρ (entries l) (entries l0 ++ entries l1) (J + 1) hi bl

section Made
variable {B bl bl' : Map Blob} {ρ ρ' : Nat → Nat} {es es' ks ks' : List (Nat × Lazy S)} {u lo mid mid' hi : Nat}
  {b : Blob}

theorem MadeB.mono (h : MadeB B ρ es ks u b) (hr : ρ' u = ρ u) (he : ∀ e ∈ es, e ∈ es') (hk : ∀ e ∈ ks, e ∈ ks') :
    MadeB B ρ' es' ks' u b := by
  refine ⟨fun q hq => ?_, fun j hj r hr' => ?_⟩
  · obtain ⟨e, h1, h2, h3⟩ := h.1 q hq; exact ⟨e, he e h1, by rw [hr]; exact h2, h3⟩
  · rcases h.2 j hj r hr' with ⟨e, h1, h2, h3⟩ | ⟨c, h1, h2⟩
    · exact Or.inl ⟨e, hk e h1, h2, h3⟩
    · exact Or.inr ⟨c, by rw [hr]; exact h1, h2⟩

/-- A `%brz` on a proxy to two kids: no parameter, no argument. -/
theorem MadeB.brz {p k0 k1 : Nat} : MadeB B ρ es ks u ⟨[], [], Termin.brz p (jmp0 k0) (jmp0 k1)⟩ :=
  ⟨fun q hq => (by simp at hq), fun j hj r hr => by
    simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp [jmp0] at hr⟩

/-- The join of the node `(a, l)` of `es`, owned by `a`. -/
theorem MadeB.join {a t : Nat} {l : Lazy S} (he : (a, l) ∈ es) (ha : ρ u = a) :
    MadeB B ρ es ks u ⟨flattenNeed l.sure.ned, [], Termin.hop (jmp0 t)⟩ :=
  ⟨fun q hq => ⟨(a, l), he, ha.symm, hq⟩, fun j hj r hr => by
    simp only [finJumps, List.mem_singleton] at hj; subst hj; simp [jmp0] at hr⟩

/-- The kid of the node `(u, l)` of `ks`. -/
theorem MadeB.kid {l : Lazy S} {t : Nat} (hk : (u, l) ∈ ks) :
    MadeB B ρ es ks u ⟨[], [], Termin.hop ⟨(flattenNeed l.sure.ned).map some, t⟩⟩ :=
  ⟨fun q hq => (by simp at hq), fun j hj r hr => by
    simp only [finJumps, List.mem_singleton] at hj; subst hj
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp hr
    cases ex; exact Or.inl ⟨(u, l), hk, rfl, hx⟩⟩

/-- The body moved off the owner's block: its block in `B`, or a re-pointed one (a hop that passes nothing). -/
theorem MadeB.moved {c : Blob} (hc : HoonMap.get B (ρ u) = some c ∨ ∃ v, c.fin = Termin.hop (jmp0 v))
    (hf : ∃ jt, c.fin = Termin.hop jt) : MadeB B ρ es ks u ⟨[], c.body, c.fin⟩ := by
  refine ⟨fun q hq => (by simp at hq), fun j hj r hr => ?_⟩
  obtain ⟨jt, hjt⟩ := hf
  simp only [hjt, finJumps, List.mem_singleton] at hj; subst hj
  rcases hc with hc | ⟨v, hv⟩
  · exact Or.inr ⟨c, hc, hjt⟩
  · rw [hjt] at hv; cases hv; simp [jmp0] at hr

theorem Made.up (h : Made B ρ es ks lo hi bl)
    (hk : ∀ u b, lo ≤ u → HoonMap.get bl u = some b → HoonMap.get bl' u = some b) (ha : ∀ u, u < hi → ρ' u = ρ u)
    (he : ∀ e ∈ es, e ∈ es') (hks : ∀ e ∈ ks, e ∈ ks') : Made B ρ' es' ks' lo hi bl' := fun u h1 h2 => by
  obtain ⟨b, e, m⟩ := h u h1 h2
  exact ⟨b, hk u b h1 e, m.mono (ha u h2) he hks⟩

theorem Made.app (h1 : Made B ρ es ks lo mid bl) (h2 : Made B ρ es ks mid' hi bl) (hm : mid' ≤ mid) :
    Made B ρ es ks lo hi bl := fun u a c => if d : u < mid then h1 u a d else h2 u (by omega) c

theorem Made.one (hb : HoonMap.get bl u = some b) (h : MadeB B ρ es ks u b) : Made B ρ es ks u (u + 1) bl :=
  fun x h1 h2 => by
  obtain rfl : x = u := by omega
  exact ⟨b, hb, h⟩

theorem Made.nil : Made B ρ es ks lo lo bl := fun _ h1 h2 => absurd h2 (by omega)

end Made

/-! ## The rank (track M37)

An island of an entry: its `%brz` at `z` (rank `4 z + 3`), the two kids (`4 z + 2`), the kids' join (`4 z + 1`), the
label the entry's body moves to (`4 z`), whose block hops to an earlier `%brz` or is the owner's block. -/

/-- **A rank step at `u`** (track M37): each jump of the block `b` at `u` goes to a label from `F` on of a lower rank
`ψ`, whose block has as many parameters as the jump passes, or is the hop of the owner's block in `B`. -/
def RkB (F : Nat) (B : Map Blob) (ρ ψ : Nat → Nat) (bl : Map Blob) (u : Nat) (b : Blob) : Prop :=
  ∀ j ∈ finJumps b.fin, (F ≤ j.there ∧ ψ j.there < ψ u ∧ ∃ c, HoonMap.get bl j.there = some c ∧
    j.args.length = c.par.length) ∨ ∃ c, HoonMap.get B (ρ u) = some c ∧ c.fin = Termin.hop j

/-- **The rank over a run** (track M37): every label of `[lo, hi)` has a block, and it is `RkB`. -/
def RkR (F : Nat) (B : Map Blob) (ρ ψ : Nat → Nat) (bl : Map Blob) (lo hi : Nat) : Prop :=
  ∀ u, lo ≤ u → u < hi → ∃ b, HoonMap.get bl u = some b ∧ RkB F B ρ ψ bl u b

/-- **The rank at the entries** (track M37): a hop at a label below `O` to a label from `F` on that passes nothing
goes to a block without parameters, of a rank below `4 bo`.  Track M49: only where the block is not the one of `B`
(so it holds at the start with no hypothesis), and the block it goes to does not end in a `%hop` (a `%brz`). -/
def RkH (F O : Nat) (B : Map Blob) (ψ : Nat → Nat) (bl : Map Blob) (bo : Nat) : Prop :=
  ∀ a c v, a < O → HoonMap.get bl a = some c → HoonMap.get bl a ≠ HoonMap.get B a → c.fin = Termin.hop (jmp0 v) →
    F ≤ v → ψ v < 4 * bo ∧ ∃ c', HoonMap.get bl v = some c' ∧ c'.par = [] ∧ ∀ t, c'.fin ≠ Termin.hop t

section Rank
variable {F O bo bo' lo mid mid' hi u : Nat} {B bl bl' : Map Blob} {ρ ρ' ψ ψ' : Nat → Nat} {b : Blob}

theorem RkB.up (h : RkB F B ρ ψ bl u b) (hr : ρ' u = ρ u) (hu : ψ' u = ψ u)
    (hk : ∀ x c, F ≤ x → HoonMap.get bl x = some c → HoonMap.get bl' x = some c)
    (hl : ∀ x c, HoonMap.get bl x = some c → x < bo) (hψ : ∀ x, x < bo → ψ' x = ψ x) : RkB F B ρ' ψ' bl' u b :=
  fun j hj => (h j hj).imp (fun ⟨h1, h2, c, h3, h4⟩ => ⟨h1, by rw [hu, hψ _ (hl _ _ h3)]; exact h2, c, hk _ _ h1 h3, h4⟩)
    fun ⟨c, h1, h2⟩ => ⟨c, by rw [hr]; exact h1, h2⟩

/-- A hop to a label from `F` on of a lower rank, with as many parameters as it passes. -/
theorem RkB.hop {j : Jmp} {c : Blob} (hf : b.fin = Termin.hop j) (hF : F ≤ j.there) (hψ : ψ j.there < ψ u)
    (hc : HoonMap.get bl j.there = some c) (ha : j.args.length = c.par.length) : RkB F B ρ ψ bl u b := fun j' hj' => by
  rw [hf] at hj'; simp only [finJumps, List.mem_singleton] at hj'; subst hj'; exact Or.inl ⟨hF, hψ, c, hc, ha⟩

/-- A `%brz` to two labels from `F` on of a lower rank, without parameters. -/
theorem RkB.brz {p k0 k1 : Nat} {c0 c1 : Blob} (h0 : F ≤ k0) (h1 : F ≤ k1) (s0 : ψ k0 < ψ u) (s1 : ψ k1 < ψ u)
    (e0 : HoonMap.get bl k0 = some c0) (e1 : HoonMap.get bl k1 = some c1) (p0 : c0.par = []) (p1 : c1.par = []) :
    RkB F B ρ ψ bl u ⟨[], [], Termin.brz p (jmp0 k0) (jmp0 k1)⟩ := fun j hj => by
  simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · exact Or.inl ⟨h0, s0, c0, e0, by simp [jmp0, p0]⟩
  · exact Or.inl ⟨h1, s1, c1, e1, by simp [jmp0, p1]⟩

/-- The owner's block moved off it. -/
theorem RkB.own {c : Blob} {jt : Jmp} (hc : HoonMap.get B (ρ u) = some c) (hf : c.fin = Termin.hop jt) :
    RkB F B ρ ψ bl u ⟨[], c.body, c.fin⟩ := fun j hj => by
  simp only [hf, finJumps, List.mem_singleton] at hj; subst hj; exact Or.inr ⟨c, hc, hf⟩

theorem RkR.up (h : RkR F B ρ ψ bl lo hi) (hF : F ≤ lo) (hhi : hi ≤ bo)
    (hk : ∀ x c, F ≤ x → HoonMap.get bl x = some c → HoonMap.get bl' x = some c)
    (hl : ∀ x c, HoonMap.get bl x = some c → x < bo) (hψ : ∀ x, x < bo → ψ' x = ψ x)
    (hρ : ∀ x, x < bo → ρ' x = ρ x) : RkR F B ρ' ψ' bl' lo hi := fun u h1 h2 => by
  obtain ⟨b, hb, r⟩ := h u h1 h2
  exact ⟨b, hk u b (by omega) hb, r.up (hρ u (by omega)) (hψ u (by omega)) hk hl hψ⟩

theorem RkR.app (h1 : RkR F B ρ ψ bl lo mid) (h2 : RkR F B ρ ψ bl mid' hi) (hm : mid' ≤ mid) :
    RkR F B ρ ψ bl lo hi := fun u a c => if d : u < mid then h1 u a d else h2 u (by omega) c

theorem RkR.one (hb : HoonMap.get bl u = some b) (h : RkB F B ρ ψ bl u b) : RkR F B ρ ψ bl u (u + 1) :=
  fun x h1 h2 => by
  obtain rfl : x = u := by omega
  exact ⟨b, hb, h⟩

theorem RkR.nil : RkR F B ρ ψ bl lo lo := fun _ h1 h2 => absurd h2 (by omega)

theorem RkH.up (h : RkH F O B ψ bl bo) (ho : ∀ a, a < O → HoonMap.get bl' a = HoonMap.get bl a)
    (hk : ∀ x c, F ≤ x → HoonMap.get bl x = some c → HoonMap.get bl' x = some c)
    (hl : ∀ x c, HoonMap.get bl x = some c → x < bo) (hψ : ∀ x, x < bo → ψ' x = ψ x) (hbo : bo ≤ bo') :
    RkH F O B ψ' bl' bo' := fun a c v ha hc hne hf hv => by
  rw [ho a ha] at hc hne
  obtain ⟨h1, c', h2, h3⟩ := h a c v ha hc hne hf hv
  exact ⟨by rw [hψ v (hl v c' h2)]; omega, c', hk v c' hv h2, h3⟩

/-- `+insert-hop` at an entry `a`, to a block `o1` without parameters that does not end in a `%hop`, its body moved to
the new `o2`. -/
theorem RkH.ins {a o1 o2 : Nat} {c c1 : Blob} (h : RkH F O B ψ bl bo)
    (hb : bl' = HoonMap.put (HoonMap.put bl o2 ⟨[], c.body, c.fin⟩) a { c with body := [], fin := Termin.hop ⟨[], o1⟩ })
    (ha : a < O) (hO : O ≤ F) (h1 : F ≤ o1) (hψ : ψ o1 < 4 * bo') (hc1 : HoonMap.get bl o1 = some c1)
    (hp : c1.par = []) (hf1 : ∀ t, c1.fin ≠ Termin.hop t) (h2 : F ≤ o2) (hn : HoonMap.get bl o2 = none)
    (hbo : bo ≤ bo') : RkH F O B ψ bl' bo' := by
  have G : ∀ x, F ≤ x → x ≠ o2 → HoonMap.get bl' x = HoonMap.get bl x := fun x hx hx2 => by
    rw [hb, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg hx2]
  have n1 : o1 ≠ o2 := fun e => by rw [e, hn] at hc1; cases hc1
  intro a' c' v ha' hc hne hf hv
  by_cases e : a' = a
  · rw [e, hb, HoonMap.get_put, if_pos rfl] at hc
    cases hc
    simp only [jmp0, Termin.hop.injEq, Jmp.mk.injEq, true_and] at hf
    subst hf
    exact ⟨by omega, c1, by rw [G _ h1 n1]; exact hc1, hp, hf1⟩
  · have E : HoonMap.get bl' a' = HoonMap.get bl a' := by
      rw [hb, HoonMap.get_put, if_neg e, HoonMap.get_put, if_neg (by omega)]
    rw [E] at hc hne
    obtain ⟨e1, c2, e2, e3⟩ := h a' c' v ha' hc hne hf hv
    exact ⟨by omega, c2, by rw [G _ hv (fun e => by rw [e, hn] at e2; cases e2)]; exact e2, e3⟩

theorem LCopy.ned {l l' : Lazy S} (h : LCopy l l') : NCopy l.sure.ned l'.sure.ned := by
  cases l; cases l'; exact h.1

/-- A kid of a copy `l'` of `l`, to the join of `l`. -/
theorem RkB.kid {l l' : Lazy S} {J t : Nat} (hc : LCopy l l') (hF : F ≤ J) (hψ : ψ J < ψ u)
    (hj : HoonMap.get bl J = some ⟨flattenNeed l.sure.ned, [], Termin.hop (jmp0 t)⟩) :
    RkB F B ρ ψ bl u ⟨[], [], Termin.hop ⟨(flattenNeed l'.sure.ned).map some, J⟩⟩ :=
  RkB.hop rfl hF hψ hj (by rw [List.length_map]; exact (LCopy.ned hc).length)

/-- A join, to a label without parameters. -/
theorem RkB.join {p : List Nat} {t : Nat} {c : Blob} (hF : F ≤ t) (hψ : ψ t < ψ u) (hc : HoonMap.get bl t = some c)
    (hp : c.par = []) : RkB F B ρ ψ bl u ⟨p, [], Termin.hop (jmp0 t)⟩ :=
  RkB.hop rfl hF hψ hc (by simp [jmp0, hp])

/-- The body moved off an entry `a`: the owner's block, or a hop that passes nothing to a label from `F` on. -/
theorem RkB.moved {E : Nat → Prop} {ρY : Nat → Nat} {g : Gen Map} {a : Nat} {c : Blob} {jt : Jmp}
    (Y : FkY E F B O ρY g) (ha : a < O) (hc : HoonMap.get g.blocks a = some c) (hj : c.fin = Termin.hop jt)
    (hr : ρ u = a) (H : HoonMap.get g.blocks a ≠ HoonMap.get B a → ∀ v, c.fin = Termin.hop (jmp0 v) → F ≤ v →
      ψ v < ψ u ∧ ∃ c', HoonMap.get bl v = some c' ∧ c'.par = []) : RkB F B ρ ψ bl u ⟨[], c.body, c.fin⟩ := by
  by_cases hB : HoonMap.get g.blocks a = HoonMap.get B a
  · exact RkB.own (by rw [hr, ← hB, hc]) hj
  rcases Y.old a ha with e | ⟨b0, jt0, v, -, -, e2, e3, -⟩
  · exact absurd e hB
  · rw [hc] at e2; cases e2
    obtain ⟨h1, c', h2, h3⟩ := H hB v rfl e3
    exact RkB.join e3 h1 h2 h3

end Rank

section Exact
variable {E : Nat → Prop} {F O : Nat} {B : Map Blob} {ρ ρ' : Nat → Nat} {g g' : Gen Map}

/-- **The block at an entry before its `+insert-hop`** (track M34): the one of `B`, or a re-pointed one, whose hop
passes nothing. -/
theorem FkY.at {a : Nat} {c : Blob} (h : FkY E F B O ρ g) (ha : a < O) (hc : HoonMap.get g.blocks a = some c) :
    HoonMap.get B a = some c ∨ ∃ v, c.fin = Termin.hop (jmp0 v) := by
  rcases h.old a ha with e | ⟨b0, jt, v, -, -, e2, -⟩
  · exact Or.inl (by rw [← e, hc])
  · rw [hc] at e2; cases e2; exact Or.inr ⟨v, rfl⟩

/-- **The start**: no block from the frontier on. -/
theorem FkY.init (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo) (hF : g.bo ≤ F) : FkY E F g.blocks O ρ g :=
  ⟨fun u h1 h2 => absurd h2 (by omega), fun u h1 h2 => absurd h2 (by omega), fun _ _ => Or.inl rfl,
    fun u b hu e => absurd (hl u b e) (by omega)⟩

theorem FkY.grow (h : FkY E F B O ρ g) (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo)
    (hb : g'.blocks = g.blocks) (hbo : g.bo ≤ g'.bo) (ha : ∀ u, u < g.bo → ρ' u = ρ u)
    (hown : ∀ u, F ≤ u → g.bo ≤ u → u < g'.bo → ρ' u < O ∧ E (ρ' u)) : FkY E F B O ρ' g' := by
  refine ⟨fun u h1 h2 => ?_, fun u h1 h2 => ?_, fun u hu => ?_, fun u b hu e => ?_⟩
  · by_cases h3 : u < g.bo
    · rw [ha u h3]; exact h.own u h1 h3
    · exact (hown u h1 (by omega) h2).1
  · by_cases h3 : u < g.bo
    · rw [ha u h3]; exact h.ownE u h1 h3
    · exact (hown u h1 (by omega) h2).2
  · rw [hb]
    rcases h.old u hu with e | ⟨b0, jt, v, e0, e1, e2, e3, e4, e5⟩
    · exact Or.inl e
    · exact Or.inr ⟨b0, jt, v, e0, e1, e2, e3, by omega, by rw [ha v e4]; exact e5⟩
  · rw [hb] at e ⊢
    exact (h.new u b hu e).mono hbo ha (hl u b e) fun _ _ _ e => e

theorem FkY.same (h : FkY E F B O ρ g) (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo)
    (hb : g'.blocks = g.blocks) (hbo : g'.bo = g.bo) : FkY E F B O ρ g' :=
  h.grow hl hb (by omega) (fun _ _ => rfl) fun u _ h1 h2 => absurd h2 (by omega)

/-- **A put at a label without a block.** -/
theorem FkY.put {k : Nat} {b : Blob} (h : FkY E F B O ρ g) (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo)
    (hb : g'.blocks = HoonMap.put g.blocks k b) (hbo : g.bo ≤ g'.bo) (ha : ∀ u, u < g.bo → ρ' u = ρ u)
    (hown : ∀ u, F ≤ u → g.bo ≤ u → u < g'.bo → ρ' u < O ∧ E (ρ' u)) (hk0 : O ≤ k)
    (hn : HoonMap.get g.blocks k = none) (hB : F ≤ k → PutX B F g'.bo ρ' g'.blocks k b) : FkY E F B O ρ' g' := by
  have G : ∀ u, HoonMap.get g'.blocks u = if u = k then some b else HoonMap.get g.blocks u := fun u => by
    rw [hb, HoonMap.get_put]
  have K : ∀ x c, F ≤ x → HoonMap.get g.blocks x = some c → HoonMap.get g'.blocks x = some c := fun x c _ e => by
    rw [G, if_neg (fun p => by rw [p, hn] at e; cases e)]; exact e
  refine ⟨fun u h1 h2 => ?_, fun u h1 h2 => ?_, fun u hu => ?_, fun u b' hu e => ?_⟩
  · by_cases h3 : u < g.bo
    · rw [ha u h3]; exact h.own u h1 h3
    · exact (hown u h1 (by omega) h2).1
  · by_cases h3 : u < g.bo
    · rw [ha u h3]; exact h.ownE u h1 h3
    · exact (hown u h1 (by omega) h2).2
  · rw [G, if_neg (by omega)]
    rcases h.old u hu with e | ⟨b0, jt, v, e0, e1, e2, e3, e4, e5⟩
    · exact Or.inl e
    · exact Or.inr ⟨b0, jt, v, e0, e1, e2, e3, by omega, by rw [ha v e4]; exact e5⟩
  · rw [G] at e
    by_cases p : u = k
    · rw [if_pos p] at e; cases e; subst p; exact hB hu
    · rw [if_neg p] at e; exact (h.new u b' hu e).mono hbo ha (hl u b' e) K

/-- **`+insert-hop` at an entry `a`** (its block ends in a hop): its body to the new label `o2` without a block, an
empty hop to the new label `o1`; both from `F` on, owned by `a`. -/
theorem FkY.ins {a o1 o2 : Nat} {c : Blob} {jt : Jmp} (h : FkY E F B O ρ g)
    (hl : ∀ u b, HoonMap.get g.blocks u = some b → u < g.bo)
    (hc0 : HoonMap.get g.blocks a = some c) (hcf : c.fin = Termin.hop jt)
    (hb : g'.blocks = HoonMap.put (HoonMap.put g.blocks o2 ⟨[], c.body, c.fin⟩) a
      { c with body := [], fin := Termin.hop ⟨[], o1⟩ }) (hbo : g'.bo = g.bo)
    (ha : a < O) (hO : O ≤ F) (h1 : F ≤ o1) (h1' : o1 < g.bo) (r1 : ρ o1 = a)
    (h2 : F ≤ o2) (h2' : o2 < g.bo) (r2 : ρ o2 = a) (hn : HoonMap.get g.blocks o2 = none) : FkY E F B O ρ g' := by
  have G : ∀ u, HoonMap.get g'.blocks u = if u = a then some { c with body := [], fin := Termin.hop ⟨[], o1⟩ }
      else if u = o2 then some ⟨[], c.body, c.fin⟩ else HoonMap.get g.blocks u := fun u => by
    rw [hb, HoonMap.get_put, HoonMap.get_put]
  have K : ∀ x d, F ≤ x → HoonMap.get g.blocks x = some d → HoonMap.get g'.blocks x = some d := fun x d hx e => by
    rw [G, if_neg (by omega), if_neg (fun p => by rw [p, hn] at e; cases e)]; exact e
  have OA : HoonMap.get B a = some c ∨ ∃ b0 jt0 v, HoonMap.get B a = some b0 ∧ b0.fin = Termin.hop jt0 ∧
      c = { b0 with body := [], fin := Termin.hop (jmp0 v) } ∧ F ≤ v ∧ v < g.bo ∧ ρ v = a := by
    rcases h.old a ha with e | ⟨b0, jt0, v, e0, e1, e2, e3, e4, e5⟩
    · exact Or.inl (by rw [← e, hc0])
    · rw [hc0] at e2; exact Or.inr ⟨b0, jt0, v, e0, e1, Option.some.inj e2, e3, e4, e5⟩
  refine ⟨fun u hu1 hu2 => h.own u hu1 (by omega), fun u hu1 hu2 => h.ownE u hu1 (by omega), fun u hu => ?_,
    fun u b hu e => ?_⟩
  · rw [G]
    by_cases p : u = a
    · subst p
      rw [if_pos rfl]
      rcases OA with e0 | ⟨b0, jt0, v, e0, e1, rfl, -, -, -⟩
      · exact Or.inr ⟨c, jt, o1, e0, hcf, rfl, h1, by omega, r1⟩
      · exact Or.inr ⟨b0, jt0, o1, e0, e1, rfl, h1, by omega, r1⟩
    · rw [if_neg p, if_neg (by omega)]
      rcases h.old u hu with e | ⟨b0, jt0, v, e0, e1, e2, e3, e4, e5⟩
      · exact Or.inl e
      · exact Or.inr ⟨b0, jt0, v, e0, e1, e2, e3, by omega, e5⟩
  · rw [G, if_neg (by omega)] at e
    by_cases q : u = o2
    · subst q
      rw [if_pos rfl] at e
      cases e
      rcases OA with e0 | ⟨b0, jt0, v, e0, e1, rfl, hv, hv', rv⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, jt, rfl, by rw [r2]; exact e0, hcf⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, rfl, hv, by omega, by rw [rv, r2]⟩)))
    · rw [if_neg q] at e
      exact (h.new u b hu e).mono (by omega) (fun _ _ => rfl) (hl u b e) K

end Exact

/-! ## The loop -/

/-- **What a run does at any mode**: the counters, the copies `C`, fresh registers `rs` and labels `ls`, and at
`drop = true` nothing else. -/
structure FkOut (dr db : Nat) (C : Prop) (rs ls : List Nat) (g g' : Gen Map) : Prop where
  cnt : FkCnt dr db g g'
  cp : C
  regs : FR g.re g'.re rs
  labs : FR g.bo g'.bo ls
  drop : SameIf g g'

section Loop
variable (rc : Nat) (E : Nat → Prop) (top : Nat) (g0 : Gen Map)

/-- **The frontier at a node** (track M22): the kids, the target and the owner of the target (an entry, track M30)
from the frontier `F` on (a node below the root), or `F` just past the join (the root). -/
def FkFront (F O o o0 o1 bo : Nat) (ρ : Nat → Nat) : Prop :=
  (F ≤ o0 ∧ F ≤ o1 ∧ F ≤ o ∧ o < bo ∧ ρ o < O ∧ E (ρ o)) ∨ bo + 1 = F

/-- **`+fork-sure`**: two copies of the sure need on fresh registers; at `drop = false` the join at `g.bo`, owned by
the owner of `o`, and the two kids, exactly. -/
theorem fkSureX {sur : Sure S} {o o0 o1 : Nat} {g g' : Gen Map} {s0 s1 : Sure S}
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some ((s0, s1), g')) :
    FkCnt (2 * (flattenNeed sur.ned).length) 1 g g' ∧ NCopy sur.ned s0.ned ∧ NCopy sur.ned s1.ned ∧
      s0.lok = sur.lok ∧ s1.lok = sur.lok ∧ FR g.re g'.re (flattenNeed s0.ned ++ flattenNeed s1.ned) ∧ SameIf g g' ∧
      (g.drop = false → ∀ ρ F B, FkX rc E top g0 ρ g → FkY E F B g0.bo ρ g → (o < g.bo ∨ o = top ∧ ρ o = top) →
        g0.bo ≤ o0 → o0 < g.bo → g0.bo ≤ o1 → o1 < g.bo →
        o0 ≠ o1 → HoonMap.get g.blocks o0 = none → HoonMap.get g.blocks o1 = none → ρ o0 = ρ o → ρ o1 = ρ o →
        FkFront E F g0.bo o o0 o1 g.bo ρ → g0.bo ≤ F →
        ∃ ρ', FkX rc E top g0 ρ' g' ∧ FkY E F B g0.bo ρ' g' ∧ FkK g0.bo [o0, o1] g ρ g' ρ' ∧ ρ' g.bo = ρ o ∧
          HoonMap.get g'.blocks g.bo = some ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩ ∧
          HoonMap.get g'.blocks o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed s0.ned).map some, g.bo⟩⟩ ∧
          HoonMap.get g'.blocks o1 = some ⟨[], [], Termin.hop ⟨(flattenNeed s1.ned).map some, g.bo⟩⟩ ∧
          ∀ a, a < g0.bo → HoonMap.get g'.blocks a = HoonMap.get g.blocks a) := by
  unfold forkSure at e
  obtain ⟨⟨n0, n1⟩, g4, e4, e⟩ := bind_some e
  dsimp only at e
  rw [pure_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  unfold forkNeed at e4
  obtain ⟨⟨m0, m1⟩, g1, e1, e4⟩ := bind_some e4
  dsimp only at e4
  obtain ⟨⟨r1, b1, i1, d1⟩, S1, c0, c1, F1⟩ := needGo _ _ _ _ _ e1
  obtain ⟨barg, g2, e2, e4⟩ := bind_some e4
  obtain ⟨rfl, ⟨r2, b2, i2, d2⟩, T2, C2, I2, B2⟩ := emit_eq e2
  obtain ⟨u3, g3, e3, e4⟩ := bind_some e4
  obtain ⟨⟨r3, b3, i3, d3⟩, T3, C3, I3, B3⟩ := emir_eq e3
  obtain ⟨u5, g5, e5, e4⟩ := bind_some e4
  obtain ⟨⟨r5, b5, i5, d5⟩, T5, C5, I5, B5⟩ := emir_eq e5
  rw [pure_apply] at e4
  simp only [Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e4
  refine ⟨⟨by omega, by omega, by omega, by rw [d5, d3, d2, d1]⟩, c0, c1, rfl, rfl,
    F1.mono (Nat.le_refl _) (by omega), S1.si.tr d1 (I2.tr d2 (I3.tr d3 I5)), ?_⟩
  intro hd ρ F B X Y ho h00 h01 h10 h11 hne n0 n1 r0 r1 hR hF0
  have q1 : g1.drop = false := by rw [d1, hd]
  have q2 : g2.drop = false := by rw [d2, q1]
  have q3 : g3.drop = false := by rw [d3, q2]
  have hb0 := X.bo
  obtain ⟨Xa, Ka⟩ := X.same (ρ' := ρ) S1 (by omega) (by omega) (fun _ _ => rfl)
  have Ya := Y.same X.lab S1.bl (by omega)
  obtain ⟨ρ', ha', hb'⟩ : ∃ ρ' : Nat → Nat, (∀ u, u ≠ g1.bo → ρ' u = ρ u) ∧ ρ' g1.bo = ρ o :=
    ⟨fun u => if u = g1.bo then ρ o else ρ u, fun u hu => if_neg hu, if_pos rfl⟩
  have ρo : ρ' o = ρ o := by
    by_cases h : o = g1.bo
    · subst h; exact hb'
    · exact ha' o h
  have G2 : HoonMap.get g2.blocks g1.bo = some ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩ := by
    rw [B2 q1, HoonMap.get_put, if_pos rfl]
  obtain ⟨X2, K2⟩ := Xa.put (B2 q1) T2 C2 (by omega) (by omega) (fun u hu => ha' u (by omega)) (by omega)
    (by omega) (Xa.empty (Nat.le_refl _)) (Or.inl ⟨sur.ned, o, rfl, ho.elim (fun ho => Or.inl ⟨by omega,
      by rw [ρo, hb']⟩) fun ho => Or.inr ⟨ho.1, by rw [hb', ho.2]⟩⟩)
  have Y2 := Ya.put Xa.lab (B2 q1) (by omega) (fun u hu => ha' u (by omega)) (fun u h1 h2 h3 => by
      rw [show u = g1.bo by omega, hb']; rcases hR with ⟨-, -, -, -, h⟩ | h
      · exact h
      · omega) (by omega) (Xa.empty (Nat.le_refl _)) fun hk => by
    rcases hR with ⟨-, -, h1, h2, -⟩ | h
    · exact Or.inl ⟨sur.ned, o, rfl, h1, by omega, by rw [ρo, hb']⟩
    · omega
  have N3 : HoonMap.get g2.blocks o0 = none := by rw [B2 q1, HoonMap.get_put, if_neg (by omega), S1.bl]; exact n0
  obtain ⟨X3, K3⟩ := X2.put (B3 q2) T3 C3 (by omega) (by omega) (fun _ _ => rfl) h00 (by omega) N3
    (Or.inr (Or.inl ⟨_, g1.bo, rfl, by omega, by rw [hb', ha' o0 (by omega), r0]⟩))
  have G3 : HoonMap.get g3.blocks g1.bo = some ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩ := by
    rw [B3 q2, HoonMap.get_put, if_neg (by omega)]; exact G2
  have Y3 := Y2.put X2.lab (B3 q2) (by omega) (fun _ _ => rfl) (fun u _ h2 h3 => absurd h3 (by omega)) h00 N3
    fun hk => Or.inr (Or.inl ⟨sur.ned, m0, g1.bo, o, c0, rfl, by omega, by omega,
      by rw [hb', ha' o0 (by omega), r0], G3⟩)
  have N5 : HoonMap.get g3.blocks o1 = none := by
    rw [B3 q2, HoonMap.get_put, if_neg hne.symm, B2 q1, HoonMap.get_put, if_neg (by omega), S1.bl]; exact n1
  obtain ⟨X5, K5⟩ := X3.put (B5 q3) T5 C5 (by omega) (by omega) (fun _ _ => rfl) h10 (by omega) N5
    (Or.inr (Or.inl ⟨_, g1.bo, rfl, by omega, by rw [hb', ha' o1 (by omega), r1]⟩))
  have Y5 := Y3.put X3.lab (B5 q3) (by omega) (fun _ _ => rfl) (fun u _ h2 h3 => absurd h3 (by omega)) h10 N5
    fun hk => Or.inr (Or.inl ⟨sur.ned, m1, g1.bo, o, c1, rfl, by omega, by omega,
      by rw [hb', ha' o1 (by omega), r1], by rw [B5 q3, HoonMap.get_put, if_neg (by omega)]; exact G3⟩)
  have eb1 : g1.bo = g.bo := by omega
  refine ⟨ρ', X5, Y5, (((Ka.trans K2).trans K3).trans K5).wk fun u hu hlt => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hu ⊢ <;> omega,
    by rw [← eb1]; exact hb', ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [← eb1, B5 q3, HoonMap.get_put, if_neg (by omega)]; exact G3
  · rw [← eb1, B5 q3, HoonMap.get_put, if_neg hne, B3 q2, HoonMap.get_put, if_pos rfl]
  · rw [← eb1, B5 q3, HoonMap.get_put, if_pos rfl]
  · rw [B5 q3, HoonMap.get_put, if_neg (by omega), B3 q2, HoonMap.get_put, if_neg (by omega), B2 q1,
      HoonMap.get_put, if_neg (by omega), S1.bl]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
mutual
/-- **`+fork`'s loop on a node** (tracks M18, M22), at any mode (`FkOut`: the counters, the copies, fresh registers
and labels), and at `drop = false` from a state with the invariant (`FkX`, `FkY`), the kids `o0`, `o1` new, apart,
without a block and owned by the owner of `o`: the invariant at the end, the run (`FkK`, only the kids changed below
`g.bo`), a join for every node, owned by the owner of `o` at the root and by the entry's label below, and the node's
three blocks exactly (`NodeX`: the join at `g.bo`). -/
theorem forkLoop_specX : ∀ (l : Lazy S) (o o0 o1 : Nat) (g g' : Gen Map) (l0 l1 : Lazy S),
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some ((l0, l1), g') →
    FkOut (2 * (lregs l).length + (llabs l).length) (1 + 5 * (llabs l).length) (LCopy l l0 ∧ LCopy l l1)
      (lregs l0 ++ lregs l1) (llabs l0 ++ llabs l1) g g' ∧
    (g.drop = false → ∀ ρ F B, FkX rc E top g0 ρ g → FkY E F B g0.bo ρ g → (∀ e ∈ entries l, E e.1 ∧ e.1 < g0.bo) →
      (o < g.bo ∨ o = top ∧ ρ o = top) →
      g0.bo ≤ o0 → o0 < g.bo → g0.bo ≤ o1 → o1 < g.bo → o0 ≠ o1 →
      HoonMap.get g.blocks o0 = none → HoonMap.get g.blocks o1 = none → ρ o0 = ρ o → ρ o1 = ρ o →
      FkFront E F g0.bo o o0 o1 g.bo ρ → g0.bo ≤ F →
      ∃ ρ', FkX rc E top g0 ρ' g' ∧ FkY E F B g0.bo ρ' g' ∧ FkK g0.bo [o0, o1] g ρ g' ρ' ∧
        (JoinsAt g0.bo ρ' g'.blocks ((ρ o, l) :: entries l) ∧
          ∀ ψ, RkH F g0.bo B ψ g.blocks g.bo → ∃ ψ', (∀ u, u < g.bo → ψ' u = ψ u) ∧ ψ' g.bo = ψ o + 1 ∧
            RkH F g0.bo B ψ' g'.blocks g'.bo ∧ RkR F B ρ' ψ' g'.blocks (g.bo + 1) g'.bo) ∧
        NodeX B ρ' g'.blocks o o0 o1 g.bo (ρ o) g'.bo l l0 l1)
  | mk sur fk bd, o, o0, o1, g, g', l0, l1, e => by
    rw [forkLoop] at e
    obtain ⟨⟨s0, s1⟩, ga, ea, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨f0, f1⟩, gb, eb, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨c0, c1⟩, gc, ec, e⟩ := bind_some e
    dsimp only at e
    rw [pure_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    obtain ⟨⟨ra, ba, ia, da⟩, na0, na1, la0, la1, Ra, Da, Sa⟩ := fkSureX rc E top g0 ea
    obtain ⟨⟨⟨rb, bb, ib, db⟩, ⟨fc0, fc1⟩, Rb, Lb, Db⟩, Sb⟩ := forkForks_specX fk ga gb f0 f1 eb
    obtain ⟨⟨⟨rc', bc, ic, dc⟩, ⟨bc0, bc1⟩, Rc, Lc, Dc⟩, Sc⟩ := forkBonds_specX bd gb gc c0 c1 ec
    refine ⟨⟨⟨?_, ?_, by omega, by rw [dc, db, da]⟩, ⟨?_, ?_⟩, ?_, ?_, Da.tr da (Db.tr db Dc)⟩, ?_⟩
    · simp only [lregs, llabs, List.length_append]; omega
    · simp only [llabs, List.length_append]; omega
    · simp only [LCopy]; exact ⟨na0, la0, fc0, bc0⟩
    · simp only [LCopy]; exact ⟨na1, la1, fc1, bc1⟩
    · simp only [lregs]
      exact (Ra.app (Rb.app Rc (by omega) (by omega)) (by omega) (by omega)).perm (perm6 _ _ _ _ _ _).symm
    · simp only [llabs]
      exact ((Lb.app Lc (by omega) (by omega)).mono (by omega) (Nat.le_refl _)).perm (perm4 _ _ _ _).symm
    · intro hd ρ F B X Y he ho h00 h01 h10 h11 hne n0 n1 r0 r1 hR hF0
      obtain ⟨hf, hb⟩ := fb_entries_mk (E := fun a => E a ∧ a < g0.bo) he
      have hb0 := X.bo
      obtain ⟨ρa, Xa, Ya, Ka, ra, Ga, G0, G1, Oa⟩ := Sa hd ρ F B X Y ho h00 h01 h10 h11 hne n0 n1 r0 r1 hR hF0
      have hFa : F ≤ ga.bo := by rcases hR with ⟨h, -⟩ | h <;> omega
      obtain ⟨ρb, Xb, Yb, Kb, Jb, Mb, Qb⟩ := Sb (by rw [da, hd]) ρa F B Xa Ya hf hFa hF0
      obtain ⟨ρc, Xc, Yc, Kc, Jc, Mc, Qc⟩ := Sc (by rw [db, da, hd]) ρb F B Xb Yb hb (by omega) hF0
      have Ja : JoinAt g0.bo ρa ga.blocks (ρ o) sur.ned := ⟨g.bo, X.bo, ra, o, Ga⟩
      have KK := Kb.trans Kc
      rw [ba] at Mb
      refine ⟨ρc, Xc, Yc, ((Ka.trans Kb).trans Kc).wk fun u hu hlt => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢ <;> omega, ⟨?_, ?_⟩,
        KK.keep _ _ X.bo Ga, KK.keep _ _ h00 G0, KK.keep _ _ h10 G1,
        by rw [Kc.agree _ (by omega), Kb.agree _ (by omega), ra],
        (Mb.up (fun u b h1 e => Kc.keep u b (by omega) e) Kc.agree (fun e he => by simp [entries, he])
          (fun e he => by rcases List.mem_append.mp he with h | h <;> simp [entries, h])).app
          (Mc.up (fun _ _ _ e => e) (fun _ _ => rfl) (fun e he => by simp [entries, he])
          (fun e he => by rcases List.mem_append.mp he with h | h <;> simp [entries, h])) (Nat.le_refl _)⟩
      · intro z hz
        simp only [entries, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz | hz
        · exact (Ja.up Xa Kb).up Xb Kc
        · exact Jc z hz
        · exact (Jb z hz).up Xb Kc
      -- the rank (track M37): the join at `g.bo` one above `o`
      · intro ψ H
        obtain ⟨ψa, ha1, ha2⟩ : ∃ ψa : Nat → Nat, (∀ u, u ≠ g.bo → ψa u = ψ u) ∧ ψa g.bo = ψ o + 1 :=
          ⟨fun u => if u = g.bo then ψ o + 1 else ψ u, fun u hu => if_neg hu, if_pos rfl⟩
        obtain ⟨ψb, hb1, Hb, Pb⟩ := Qb ψa (H.up Oa (fun x c _ e => Ka.keep x c (by omega) e) X.lab
          (fun x hx => ha1 x (by omega)) (by omega))
        obtain ⟨ψc, hc1, Hc, Pc⟩ := Qc ψb Hb
        refine ⟨ψc, fun u hu => by rw [hc1 u (by omega), hb1 u (by omega), ha1 u (by omega)],
          by rw [hc1 _ (by omega), hb1 _ (by omega), ha2], Hc, ?_⟩
        rw [← ba]
        exact (Pb.up hFa (Nat.le_refl _) (fun x c _ e => Kc.keep x c (by omega) e) Xb.lab hc1 Kc.agree).app Pc (Nat.le_refl _)

/-- **Its `spin-split` over the forks** (tracks M18, M22). -/
theorem forkForks_specX : ∀ (fk : List (ForkE S)) (g g' : Gen Map) (f0 f1 : List (ForkE S)),
    (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g = some ((f0, f1), g') →
    FkOut (2 * (fregs fk).length + (flabs fk).length) (5 * (flabs fk).length) (FCopy fk f0 ∧ FCopy fk f1)
      (fregs f0 ++ fregs f1) (flabs f0 ++ flabs f1) g g' ∧
    (g.drop = false → ∀ ρ F B, FkX rc E top g0 ρ g → FkY E F B g0.bo ρ g → (∀ e ∈ forkEntries fk, E e.1 ∧ e.1 < g0.bo) →
      F ≤ g.bo → g0.bo ≤ F →
      ∃ ρ', FkX rc E top g0 ρ' g' ∧ FkY E F B g0.bo ρ' g' ∧ FkK g0.bo [] g ρ g' ρ' ∧
        JoinsAt g0.bo ρ' g'.blocks (forkEntries fk) ∧
        Made B ρ' (forkEntries fk) (forkEntries f0 ++ forkEntries f1) g.bo g'.bo g'.blocks ∧
        ∀ ψ, RkH F g0.bo B ψ g.blocks g.bo → ∃ ψ', (∀ u, u < g.bo → ψ' u = ψ u) ∧
          RkH F g0.bo B ψ' g'.blocks g'.bo ∧ RkR F B ρ' ψ' g'.blocks g.bo g'.bo)
  | [], g, g', f0, f1, e => by
    rw [forkForks, pure_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨⟨⟨by simp [fregs, flabs], by simp [flabs], rfl, rfl⟩, ⟨by simp [FCopy], by simp [FCopy]⟩,
      by simp only [fregs]; exact FR.nil _ _, by simp only [flabs]; exact FR.nil _ _, fun _ => ⟨rfl, rfl, rfl⟩⟩,
      fun _ ρ _ _ X Y _ _ _ => ⟨ρ, X, Y, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ e => e, fun _ _ _ _ => rfl⟩,
        fun e hm => by simp [forkEntries] at hm, Made.nil, fun ψ H => ⟨ψ, fun _ _ => rfl, H, RkR.nil⟩⟩⟩
  | ((oy, y), (on, n)) :: rest, g, g', f0, f1, e => by
    rw [forkForks] at e
    obtain ⟨o0ky, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r1, b1, i1, d1⟩, S1⟩ := oo_eq e1
    obtain ⟨o1ky, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r2, b2, i2, d2⟩, S2⟩ := oo_eq e2
    obtain ⟨o0kn, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r3, b3, i3, d3⟩, S3⟩ := oo_eq e3
    obtain ⟨o1kn, g4, e4, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r4, b4, i4, d4⟩, S4⟩ := oo_eq e4
    obtain ⟨oi2y, g5, e5, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r5, b5, i5, d5⟩, S5⟩ := oo_eq e5
    obtain ⟨oi2n, g6, e6, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r6, b6, i6, d6⟩, S6⟩ := oo_eq e6
    obtain ⟨u7, g7, e7, e⟩ := bind_some e
    obtain ⟨⟨r7, b7, i7, d7⟩, B7, C7, I7, X7⟩ := copyTag_eq e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨⟨r8, b8, i8, d8⟩, B8, C8, I8, X8⟩ := copyTag_eq e8
    obtain ⟨⟨ly0, ly1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨⟨r9, b9, i9, d9⟩, ⟨cy0, cy1⟩, R9, L9, D9⟩, St9⟩ := forkLoop_specX y _ _ _ g8 g9 ly0 ly1 e9
    obtain ⟨⟨ln0, ln1⟩, g10, e10, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨⟨r10, b10, i10, d10⟩, ⟨cn0, cn1⟩, R10, L10, D10⟩, St10⟩ := forkLoop_specX n _ _ _ g9 g10 ln0 ln1 e10
    obtain ⟨py, g11, e11, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r11, b11, i11, d11⟩, B11, T11, I11, X11⟩ := proxy_eq e11
    obtain ⟨pn, g12, e12, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r12, b12, i12, d12⟩, B12, T12, I12, X12⟩ := proxy_eq e12
    obtain ⟨oi1y, g13, e13, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r13, b13, i13, d13⟩, T13, C13, I13, B13⟩ := emit_eq e13
    obtain ⟨oi1n, g14, e14, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r14, b14, i14, d14⟩, T14, C14, I14, B14⟩ := emit_eq e14
    obtain ⟨u15, g15, e15, e⟩ := bind_some e
    obtain ⟨⟨r15, b15, i15, d15⟩, T15, C15, I15, X15⟩ := insertHop_eq e15
    obtain ⟨u16, g16, e16, e⟩ := bind_some e
    obtain ⟨⟨r16, b16, i16, d16⟩, T16, C16, I16, X16⟩ := insertHop_eq e16
    obtain ⟨⟨q0, q1⟩, g17, e17, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨⟨r17, b17, i17, d17⟩, ⟨cr0, cr1⟩, R17, L17, D17⟩, St17⟩ := forkForks_specX rest g16 g17 q0 q1 e17
    rw [pure_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    refine ⟨⟨⟨?_, ?_, by omega, by rw [d17, d16, d15, d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]⟩,
      ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · simp only [fregs, flabs, List.length_append, List.length_cons]; omega
    · simp only [flabs, List.length_append, List.length_cons]; omega
    · simp only [FCopy]; exact ⟨cy0, cn0, cr0⟩
    · simp only [FCopy]; exact ⟨cy1, cn1, cr1⟩
    · simp only [fregs]
      exact ((R9.app (R10.app (R17.mono (by omega) (Nat.le_refl _)) (by omega) (by omega)) (by omega) (by omega)).mono
        (by omega) (Nat.le_refl _)).perm (perm6 _ _ _ _ _ _).symm
    · simp only [flabs]
      have K4 : FR g.bo g8.bo [g.bo, g1.bo, g2.bo, g3.bo] := ⟨by simp; omega, fun x hx => by simp at hx; omega⟩
      exact (K4.app (L9.app (L10.app (L17.mono (by omega) (Nat.le_refl _)) (by omega) (by omega)) (by omega)
        (by omega)) (by omega) (by omega)).perm (perm10 [g.bo] [g2.bo] _ _ _ [g1.bo] [g3.bo] _ _ _).symm
    · exact S1.si.tr d1 (S2.si.tr d2 (S3.si.tr d3 (S4.si.tr d4 (S5.si.tr d5 (S6.si.tr d6 (I7.tr d7 (I8.tr d8
        (D9.tr d9 (D10.tr d10 (I11.tr d11 (I12.tr d12 (I13.tr d13 (I14.tr d14 (I15.tr d15 (I16.tr d16 D17)))))))))))))))
    · intro hd ρ F B X Y he hF hF0
      obtain ⟨⟨⟨Eoy, hoy⟩, hy⟩, ⟨⟨Eon, hon⟩, hn⟩, hr⟩ := fb_entries_fork (E := fun a => E a ∧ a < g0.bo) he
      have q6 : g6.drop = false := by rw [d6, d5, d4, d3, d2, d1, hd]
      have q7 : g7.drop = false := by rw [d7, q6]
      have q8 : g8.drop = false := by rw [d8, q7]
      have q9 : g9.drop = false := by rw [d9, q8]
      have q10 : g10.drop = false := by rw [d10, q9]
      have q11 : g11.drop = false := by rw [d11, q10]
      have q12 : g12.drop = false := by rw [d12, q11]
      have q13 : g13.drop = false := by rw [d13, q12]
      have q14 : g14.drop = false := by rw [d14, q13]
      have q15 : g15.drop = false := by rw [d15, q14]
      have hb0 := X.bo
      obtain ⟨ρ1, h1a, hy0, hy1, hy2, hn0, hn1, hn2, h1o⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = ρ u) ∧
          ρ1 g.bo = oy ∧ ρ1 g1.bo = oy ∧ ρ1 g4.bo = oy ∧ ρ1 g2.bo = on ∧ ρ1 g3.bo = on ∧ ρ1 g5.bo = on ∧
          ∀ u, g.bo ≤ u → ρ1 u < g0.bo ∧ E (ρ1 u) := by
        refine ⟨fun u => if u < g.bo then ρ u else if u = g.bo ∨ u = g.bo + 1 ∨ u = g.bo + 4 then oy else on,
          fun u hu => if_pos hu, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu => ?_⟩
        · exact (if_neg (by omega)).trans (if_pos (by omega))
        · exact (if_neg (by omega)).trans (if_pos (by omega))
        · exact (if_neg (by omega)).trans (if_pos (by omega))
        · exact (if_neg (by omega)).trans (if_neg (by omega))
        · exact (if_neg (by omega)).trans (if_neg (by omega))
        · exact (if_neg (by omega)).trans (if_neg (by omega))
        · dsimp only; rw [if_neg (by omega)]; split <;> exact ⟨by assumption, by assumption⟩
      have SS : Same g g6 := ((((S1.trans S2).trans S3).trans S4).trans S5).trans S6
      obtain ⟨X6, K6⟩ := X.same SS (by omega) (by omega) h1a
      have Y6 := Y.grow X.lab SS.bl (by omega) h1a fun u _ h1 _ => h1o u h1
      obtain ⟨ty, ty0, Ty⟩ := X7 q6
      obtain ⟨X7', K7⟩ := X6.tag Ty ty0 B7 C7 (by omega) (by omega) hoy (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨by omega, by omega, hy0⟩
        · exact ⟨by omega, by omega, hy1⟩)
      obtain ⟨tn, tn0, Tn⟩ := X8 q7
      obtain ⟨X8', K8⟩ := X7'.tag Tn tn0 B8 C8 (by omega) (by omega) hon (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨by omega, by omega, hn0⟩
        · exact ⟨by omega, by omega, hn1⟩)
      have Y8 := (Y6.same X6.lab B7 (by omega)).same X7'.lab B8 (by omega)
      have BL8 : g8.blocks = g.blocks := by rw [B8, B7, SS.bl]
      have N8 : ∀ u, g.bo ≤ u → HoonMap.get g8.blocks u = none := fun u hu => by rw [BL8]; exact X.empty hu
      -- the loop at the yes kid
      obtain ⟨ρ9, X9, Y9, K9, ⟨J9, Q9⟩, N9⟩ := St9 q8 ρ1 F B X8' Y8 hy (Or.inl (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega) (N8 _ (by omega)) (N8 _ (by omega)) (by rw [hy0, hy2]) (by rw [hy1, hy2])
        (Or.inl ⟨by omega, by omega, by omega, by omega, by rw [hy2]; exact hoy, by rw [hy2]; exact Eoy⟩) hF0
      rw [hy2] at J9
      -- the loop at the no kid
      obtain ⟨ρ10, X10, Y10, K10, ⟨J10, Q10⟩, N10⟩ := St10 q9 ρ9 F B X9 Y9 hn (Or.inl (by omega)) (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [K9.frame g2.bo (by omega) (by omega) (by simp; omega)]; exact N8 _ (by omega))
        (by rw [K9.frame g3.bo (by omega) (by omega) (by simp; omega)]; exact N8 _ (by omega))
        (by rw [K9.agree g2.bo (by omega), K9.agree g5.bo (by omega), hn0, hn2])
        (by rw [K9.agree g3.bo (by omega), K9.agree g5.bo (by omega), hn1, hn2])
        (Or.inl ⟨by omega, by omega, by omega, by omega, by rw [K9.agree g5.bo (by omega), hn2]; exact hon,
          by rw [K9.agree g5.bo (by omega), hn2]; exact Eon⟩) hF0
      rw [K9.agree g5.bo (by omega), hn2] at J10
      have R12 : ∀ u, u < g8.bo → ρ10 u = ρ1 u := fun u hu => by rw [K10.agree u (by omega), K9.agree u hu]
      -- the two proxies
      obtain ⟨tpy, tpy0, Cy⟩ := X11 q10
      obtain ⟨X11', K11⟩ := X10.cnd Cy tpy0 Eoy hoy B11 T11 (by omega) (by omega)
      obtain ⟨tpn, tpn0, Cn⟩ := X12 q11
      obtain ⟨X12', K12⟩ := X11'.cnd Cn tpn0 Eon hon B12 T12 (by omega) (by omega)
      have Y12 := (Y10.same X10.lab B11 (by omega)).same X11'.lab B12 (by omega)
      -- the two `%brz` blocks
      obtain ⟨ρ13, h13a, h13b⟩ : ∃ ρ13 : Nat → Nat, (∀ u, u < g12.bo → ρ13 u = ρ10 u) ∧ ρ13 g12.bo = oy :=
        ⟨fun u => if u = g12.bo then oy else ρ10 u, fun u hu => if_neg (by omega), if_pos rfl⟩
      obtain ⟨X13, K13⟩ := X12'.put (B13 q12) T13 C13 (by omega) (by omega) h13a (by omega) (by omega)
        (X12'.empty (Nat.le_refl _)) (Or.inr (Or.inr (Or.inl ⟨_, g.bo, g1.bo, rfl, by omega, by omega,
          by rw [h13a g.bo (by omega), R12 g.bo (by omega), hy0, h13b],
          by rw [h13a g1.bo (by omega), R12 g1.bo (by omega), hy1, h13b]⟩)))
      have Y13 := Y12.put X12'.lab (B13 q12) (by omega) h13a (fun u _ h1 h2 => by
          rw [show u = g12.bo by omega, h13b]; exact ⟨hoy, Eoy⟩) (by omega) (X12'.empty (Nat.le_refl _))
        fun _ => Or.inr (Or.inr (Or.inl ⟨_, g.bo, g1.bo, rfl, by omega, by omega, by omega, by omega,
          by rw [h13a g.bo (by omega), R12 g.bo (by omega), hy0, h13b],
          by rw [h13a g1.bo (by omega), R12 g1.bo (by omega), hy1, h13b]⟩))
      obtain ⟨ρ14, h14a, h14b⟩ : ∃ ρ14 : Nat → Nat, (∀ u, u < g13.bo → ρ14 u = ρ13 u) ∧ ρ14 g13.bo = on :=
        ⟨fun u => if u = g13.bo then on else ρ13 u, fun u hu => if_neg (by omega), if_pos rfl⟩
      obtain ⟨X14, K14⟩ := X13.put (B14 q13) T14 C14 (by omega) (by omega) h14a (by omega) (by omega)
        (X13.empty (Nat.le_refl _)) (Or.inr (Or.inr (Or.inl ⟨_, g2.bo, g3.bo, rfl, by omega, by omega,
          by rw [h14a g2.bo (by omega), h13a g2.bo (by omega), R12 g2.bo (by omega), hn0, h14b],
          by rw [h14a g3.bo (by omega), h13a g3.bo (by omega), R12 g3.bo (by omega), hn1, h14b]⟩)))
      have Y14 := Y13.put X13.lab (B14 q13) (by omega) h14a (fun u _ h1 h2 => by
          rw [show u = g13.bo by omega, h14b]; exact ⟨hon, Eon⟩) (by omega) (X13.empty (Nat.le_refl _))
        fun _ => Or.inr (Or.inr (Or.inl ⟨_, g2.bo, g3.bo, rfl, by omega, by omega, by omega, by omega,
          by rw [h14a g2.bo (by omega), h13a g2.bo (by omega), R12 g2.bo (by omega), hn0, h14b],
          by rw [h14a g3.bo (by omega), h13a g3.bo (by omega), R12 g3.bo (by omega), hn1, h14b]⟩))
      have R14 : ∀ u, u < g8.bo → ρ14 u = ρ1 u := fun u hu => by
        rw [h14a u (by omega), h13a u (by omega), R12 u hu]
      -- the two `+insert-hop`
      have E4 : HoonMap.get g14.blocks g4.bo = none := by
        rw [K14.frame g4.bo (by omega) (by omega) (by simp; omega), K13.frame g4.bo (by omega) (by omega) (by simp; omega),
          B12, B11, K10.frame g4.bo (by omega) (by omega) (by simp; omega),
          K9.frame g4.bo (by omega) (by omega) (by simp; omega)]
        exact N8 _ (by omega)
      have E5 : HoonMap.get g14.blocks g5.bo = none := by
        rw [K14.frame g5.bo (by omega) (by omega) (by simp; omega), K13.frame g5.bo (by omega) (by omega) (by simp; omega),
          B12, B11, K10.frame g5.bo (by omega) (by omega) (by simp; omega),
          K9.frame g5.bo (by omega) (by omega) (by simp; omega)]
        exact N8 _ (by omega)
      obtain ⟨c15, hc15, BB15⟩ := X15 q14
      obtain ⟨jt15, hj15⟩ := insertHop_hop e15 q14 hc15
      obtain ⟨X15', K15⟩ := X14.ins hc15 BB15 T15 C15 (by omega) (by omega) hoy Eoy (by omega) (by omega)
        (by rw [h14a g12.bo (by omega), h13b]) (by omega) (by omega) (by rw [R14 g4.bo (by omega), hy2]) E4
      have Y15 := Y14.ins X14.lab hc15 hj15 BB15 (by omega) hoy hF0 (by omega) (by omega)
        (by rw [h14a g12.bo (by omega), h13b]) (by omega) (by omega) (by rw [R14 g4.bo (by omega), hy2]) E4
      obtain ⟨c16, hc16, BB16⟩ := X16 q15
      obtain ⟨jt16, hj16⟩ := insertHop_hop e16 q15 hc16
      have E5' : HoonMap.get g15.blocks g5.bo = none := by
        rw [K15.frame g5.bo (by omega) (by omega) (by simp; omega)]; exact E5
      obtain ⟨X16', K16⟩ := X15'.ins hc16 BB16 T16 C16 (by omega) (by omega) hon Eon (by omega) (by omega)
        h14b (by omega) (by omega) (by rw [R14 g5.bo (by omega), hn2]) E5'
      have Y16 := Y15.ins X15'.lab hc16 hj16 BB16 (by omega) hon hF0 (by omega) (by omega)
        h14b (by omega) (by omega) (by rw [R14 g5.bo (by omega), hn2]) E5'
      -- the rest
      obtain ⟨ρ17, X17, Y17, K17, J17, M17, Q17⟩ := St17 (by rw [d16, q15]) ρ14 F B X16' Y16 hr (by omega) hF0
      have K1617 := K16.trans K17
      have K1517 := K15.trans K1617
      have K1417 := K14.trans K1517
      have KA' := K11.trans (K12.trans (K13.trans K1417))
      have KA := K10.trans KA'
      have ρ4 : ρ17 g4.bo = oy := (K1517.agree _ (by omega)).trans ((R14 _ (by omega)).trans hy2)
      have ρ5 : ρ17 g5.bo = on := (K1517.agree _ (by omega)).trans ((R14 _ (by omega)).trans hn2)
      have ρ8 : ρ17 g8.bo = oy := by rw [KA.agree _ (by omega), N9.own, hy2]
      have ρ9' : ρ17 g9.bo = on := by
        rw [KA'.agree _ (by omega), N10.own, K9.agree _ (by omega), hn2]
      have o15 : HoonMap.get g15.blocks g4.bo = some ⟨[], c15.body, c15.fin⟩ := by
        rw [BB15, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
      have o16 : HoonMap.get g16.blocks g5.bo = some ⟨[], c16.body, c16.fin⟩ := by
        rw [BB16, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
      have z13 : HoonMap.get g13.blocks g12.bo = some ⟨[], [], Termin.brz g10.re (jmp0 g.bo) (jmp0 g1.bo)⟩ := by
        rw [B13 q12, HoonMap.get_put, if_pos rfl]
      have z14 : HoonMap.get g14.blocks g13.bo = some ⟨[], [], Termin.brz g11.re (jmp0 g2.bo) (jmp0 g3.bo)⟩ := by
        rw [B14 q13, HoonMap.get_put, if_pos rfl]
      refine ⟨ρ17, X17, Y17, (((K6.trans K7).trans K8).trans (K9.trans KA)).wk fun u hu hlt => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hu ⊢ <;> omega, ?_, ?_, ?_⟩
      · intro z hz
        simp only [forkEntries, List.mem_append] at hz
        rcases hz with (hz | hz) | hz
        · exact J9.up X9 KA z hz
        · exact J10.up X10 KA' z hz
        · exact J17 z hz
      rotate_left
      -- the rank (track M37), per island at its `%brz` `z`: the kids `4 z + 2`, the join `4 z + 1`, the moved body `4 z`
      · intro ψ H
        obtain ⟨ψ1, s1a, s1b, s1c, s1d, s1e, s1f, s1g⟩ : ∃ ψ1 : Nat → Nat, (∀ u, u < g.bo → ψ1 u = ψ u) ∧
            ψ1 g.bo = 4 * g12.bo + 2 ∧ ψ1 g1.bo = 4 * g12.bo + 2 ∧ ψ1 g2.bo = 4 * g13.bo + 2 ∧
            ψ1 g3.bo = 4 * g13.bo + 2 ∧ ψ1 g4.bo = 4 * g12.bo ∧ ψ1 g5.bo = 4 * g13.bo := by
          refine ⟨fun u => if u < g.bo then ψ u else if u = g.bo ∨ u = g.bo + 1 then 4 * g12.bo + 2
            else if u = g.bo + 2 ∨ u = g.bo + 3 then 4 * g13.bo + 2 else if u = g.bo + 4 then 4 * g12.bo
            else 4 * g13.bo, fun u hu => if_pos hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact (if_neg (by omega)).trans (if_pos (by omega))
          · exact (if_neg (by omega)).trans (if_pos (by omega))
          · exact (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by omega)))
          · exact (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by omega)))
          · exact (if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by omega))))
          · exact (if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega))))
        obtain ⟨ψ2, s2a, s2b, H9, P9⟩ := Q9 ψ1 (H.up (fun a _ => by rw [BL8]) (fun x c _ e => by rw [BL8]; exact e)
          X.lab s1a (by omega))
        obtain ⟨ψ3, s3a, s3b, H10, P10⟩ := Q10 ψ2 H9
        obtain ⟨ψ4, s4a, s4b, s4c⟩ : ∃ ψ4 : Nat → Nat, (∀ u, u < g12.bo → ψ4 u = ψ3 u) ∧
            ψ4 g12.bo = 4 * g12.bo + 3 ∧ ψ4 g13.bo = 4 * g13.bo + 3 :=
          ⟨fun u => if u = g12.bo then 4 * g12.bo + 3 else if u = g13.bo then 4 * g13.bo + 3 else ψ3 u,
            fun u hu => by dsimp only; rw [if_neg (by omega), if_neg (by omega)], if_pos rfl,
            by dsimp only; rw [if_neg (by omega), if_pos rfl]⟩
        have O14 : ∀ a, a < g0.bo → HoonMap.get g14.blocks a = HoonMap.get g10.blocks a := fun a ha => by
          rw [B14 q13, HoonMap.get_put, if_neg (by omega), B13 q12, HoonMap.get_put, if_neg (by omega), B12, B11]
        have K1014 := K11.trans (K12.trans (K13.trans K14))
        have H14 : RkH F g0.bo B ψ4 g14.blocks g12.bo :=
          H10.up O14 (fun x c _ e => K1014.keep x c (by omega) e) X10.lab (fun x hx => s4a x (by omega)) (by omega)
        have H15 : RkH F g0.bo B ψ4 g15.blocks g13.bo := H14.ins BB15 hoy hF0 (by omega) (by omega)
          (K14.keep _ _ (by omega) z13) rfl (fun _ h => Termin.noConfusion h) (by omega) E4 (by omega)
        have H16 : RkH F g0.bo B ψ4 g16.blocks g16.bo := H15.ins BB16 hon hF0 (by omega) (by omega)
          (K15.keep _ _ (by omega) z14) rfl (fun _ h => Termin.noConfusion h) (by omega) E5' (by omega)
        obtain ⟨ψ5, s5a, H17, P17⟩ := Q17 ψ4 H16
        have P53 : ∀ u, u < g12.bo → ψ5 u = ψ3 u := fun u hu => by rw [s5a u (by omega), s4a u hu]
        have P52 : ∀ u, u < g9.bo → ψ5 u = ψ2 u := fun u hu => by rw [P53 u (by omega), s3a u hu]
        have P51 : ∀ u, u < g8.bo → ψ5 u = ψ1 u := fun u hu => by rw [P52 u (by omega), s2a u hu]
        have r0 : ψ5 g.bo = 4 * g12.bo + 2 := by rw [P51 g.bo (by omega), s1b]
        have r1 : ψ5 g1.bo = 4 * g12.bo + 2 := by rw [P51 g1.bo (by omega), s1c]
        have r2 : ψ5 g2.bo = 4 * g13.bo + 2 := by rw [P51 g2.bo (by omega), s1d]
        have r3 : ψ5 g3.bo = 4 * g13.bo + 2 := by rw [P51 g3.bo (by omega), s1e]
        have r4 : ψ5 g4.bo = 4 * g12.bo := by rw [P51 g4.bo (by omega), s1f]
        have r5 : ψ5 g5.bo = 4 * g13.bo := by rw [P51 g5.bo (by omega), s1g]
        have r8 : ψ5 g8.bo = 4 * g12.bo + 1 := by rw [P52 g8.bo (by omega), s2b, s1f]
        have r9 : ψ5 g9.bo = 4 * g13.bo + 1 := by rw [P53 g9.bo (by omega), s3b, s2a g5.bo (by omega), s1g]
        have r12 : ψ5 g12.bo = 4 * g12.bo + 3 := by rw [s5a g12.bo (by omega), s4b]
        have r13 : ψ5 g13.bo = 4 * g13.bo + 3 := by rw [s5a g13.bo (by omega), s4c]
        have M4 : RkB F B ρ17 ψ5 g17.blocks g4.bo ⟨[], c15.body, c15.fin⟩ := RkB.moved Y14 hoy hc15 hj15 ρ4
          fun hne v hf hv => by
            obtain ⟨h1, c', h2, h3, -⟩ :=
              H10 oy c15 v hoy (by rw [← O14 oy hoy]; exact hc15) (by rwa [← O14 oy hoy]) hf hv
            have := X10.lab v c' h2
            exact ⟨by rw [P53 v (by omega)]; omega, c', KA'.keep _ _ (by omega) h2, h3⟩
        have M5 : RkB F B ρ17 ψ5 g17.blocks g5.bo ⟨[], c16.body, c16.fin⟩ := RkB.moved Y15 hon hc16 hj16 ρ5
          fun hne v hf hv => by
            obtain ⟨h1, c', h2, h3, -⟩ := H15 on c16 v hon hc16 hne hf hv
            have := X15'.lab v c' h2
            exact ⟨by rw [s5a v (by omega)]; omega, c', K1617.keep _ _ (by omega) h2, h3⟩
        have k0 := KA.keep _ _ (by omega) N9.kid0
        have k1 := KA.keep _ _ (by omega) N9.kid1
        have k2 := KA'.keep _ _ (by omega) N10.kid0
        have k3 := KA'.keep _ _ (by omega) N10.kid1
        have jy := KA.keep _ _ (by omega) N9.join
        have jn := KA'.keep _ _ (by omega) N10.join
        have m4 := K1617.keep _ _ (by omega) o15
        have m5 := K17.keep _ _ (by omega) o16
        refine ⟨ψ5, fun u hu => by rw [P51 u (by omega), s1a u hu], H17, ?_⟩
        exact ((((((((((RkR.one k0 (RkB.kid cy0 (by omega) (by omega) jy)).app
          (RkR.one k1 (RkB.kid cy1 (by omega) (by omega) jy)) (by omega)).app
          (RkR.one k2 (RkB.kid cn0 (by omega) (by omega) jn)) (by omega)).app
          (RkR.one k3 (RkB.kid cn1 (by omega) (by omega) jn)) (by omega)).app
          (RkR.one m4 M4) (by omega)).app (RkR.one m5 M5) (by omega)).app
          ((RkR.one jy (RkB.join (by omega) (by omega) m4 rfl)).app
            (P9.up (by omega) (Nat.le_refl _) (fun x c _ e => KA.keep x c (by omega) e) X9.lab P52 KA.agree)
            (Nat.le_refl _)) (by omega)).app
          ((RkR.one jn (RkB.join (by omega) (by omega) m5 rfl)).app
            (P10.up (by omega) (Nat.le_refl _) (fun x c _ e => KA'.keep x c (by omega) e) X10.lab
              (fun x hx => P53 x (by omega)) KA'.agree) (Nat.le_refl _)) (by omega)).app
          (RkR.one (K1417.keep _ _ (by omega) z13) (RkB.brz (by omega) (by omega) (by omega) (by omega) k0 k1 rfl rfl))
            (by omega)).app
          (RkR.one (K1517.keep _ _ (by omega) z14) (RkB.brz (by omega) (by omega) (by omega) (by omega) k2 k3 rfl rfl))
            (by omega)).app P17 (by omega)
      -- what the entry made (track M34): four kids, two moved bodies, the two loops, two `%brz`, the rest
      generalize hES0 : forkEntries (((oy, y), (on, n)) :: rest) = ES
      generalize hKS0 : forkEntries (((g.bo, ly0), (g2.bo, ln0)) :: q0) ++
        forkEntries (((g1.bo, ly1), (g3.bo, ln1)) :: q1) = KS
      have hES : ∀ e, e = (oy, y) ∨ e ∈ entries y ∨ e = (on, n) ∨ e ∈ entries n ∨ e ∈ forkEntries rest → e ∈ ES :=
        fun e he => by rw [← hES0]; rcases he with h | h | h | h | h <;> simp [forkEntries, h]
      have hKS : ∀ e, ((e = (g.bo, ly0) ∨ e ∈ entries ly0) ∨ e = (g2.bo, ln0) ∨ e ∈ entries ln0) ∨
          ((e = (g1.bo, ly1) ∨ e ∈ entries ly1) ∨ e = (g3.bo, ln1) ∨ e ∈ entries ln1) ∨
          e ∈ forkEntries q0 ∨ e ∈ forkEntries q1 → e ∈ KS :=
        fun e he => by
          rw [← hKS0]; rcases he with ((h | h) | h | h) | ((h | h) | h | h) | h | h <;> simp [forkEntries, h]
      have PK : Made B ρ17 ES KS g.bo (g5.bo + 1) g17.blocks :=
        (((((Made.one (KA.keep _ _ (by omega) N9.kid0) (MadeB.kid (hKS _ (by simp)))).app
        (Made.one (KA.keep _ _ (by omega) N9.kid1) (MadeB.kid (hKS _ (by simp)))) (by omega)).app
        (Made.one (KA'.keep _ _ (by omega) N10.kid0) (MadeB.kid (hKS _ (by simp)))) (by omega)).app
        (Made.one (KA'.keep _ _ (by omega) N10.kid1) (MadeB.kid (hKS _ (by simp)))) (by omega)).app
        (Made.one (K1617.keep _ _ (by omega) o15) (MadeB.moved (by rw [ρ4]; exact Y14.at hoy hc15) ⟨jt15, hj15⟩))
        (by omega)).app
        (Made.one (K17.keep _ _ (by omega) o16) (MadeB.moved (by rw [ρ5]; exact Y15.at hon hc16) ⟨jt16, hj16⟩))
        (by omega)
      have PY : Made B ρ17 ES KS g8.bo g9.bo g17.blocks :=
        (Made.one (KA.keep _ _ (by omega) N9.join) (MadeB.join (hES _ (by simp)) ρ8)).app
        (N9.made.up (fun u b h1 e => KA.keep u b (by omega) e) KA.agree (fun e he => hES e (by simp [he]))
          (fun e he => hKS e (by rcases List.mem_append.mp he with h | h <;> simp [h]))) (Nat.le_refl _)
      have PN : Made B ρ17 ES KS g9.bo g10.bo g17.blocks :=
        (Made.one (KA'.keep _ _ (by omega) N10.join) (MadeB.join (hES _ (by simp)) ρ9')).app
        (N10.made.up (fun u b h1 e => KA'.keep u b (by omega) e) KA'.agree (fun e he => hES e (by simp [he]))
          (fun e he => hKS e (by rcases List.mem_append.mp he with h | h <;> simp [h]))) (Nat.le_refl _)
      have PB : Made B ρ17 ES KS g12.bo (g13.bo + 1) g17.blocks :=
        (Made.one (K1417.keep _ _ (by omega) z13) MadeB.brz).app
        (Made.one (K1517.keep _ _ (by omega) z14) MadeB.brz) (by omega)
      exact ((((PK.app PY (by omega)).app PN (by omega)).app PB (by omega)).app
        (M17.up (fun _ _ _ e => e) (fun _ _ => rfl) (fun e he => hES e (by simp [he]))
          (fun e he => hKS e (by rcases List.mem_append.mp he with h | h <;> simp [h]))) (by omega))

/-- **Its `spin-split` over the bonds** (tracks M18, M22). -/
theorem forkBonds_specX : ∀ (bd : List (Nat × Lazy S)) (g g' : Gen Map) (c0 c1 : List (Nat × Lazy S)),
    (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some ((c0, c1), g') →
    FkOut (2 * (bregs bd).length + (blabs bd).length) (5 * (blabs bd).length) (BCopy bd c0 ∧ BCopy bd c1)
      (bregs c0 ++ bregs c1) (blabs c0 ++ blabs c1) g g' ∧
    (g.drop = false → ∀ ρ F B, FkX rc E top g0 ρ g → FkY E F B g0.bo ρ g → (∀ e ∈ bondEntries bd, E e.1 ∧ e.1 < g0.bo) →
      F ≤ g.bo → g0.bo ≤ F →
      ∃ ρ', FkX rc E top g0 ρ' g' ∧ FkY E F B g0.bo ρ' g' ∧ FkK g0.bo [] g ρ g' ρ' ∧
        JoinsAt g0.bo ρ' g'.blocks (bondEntries bd) ∧
        Made B ρ' (bondEntries bd) (bondEntries c0 ++ bondEntries c1) g.bo g'.bo g'.blocks ∧
        ∀ ψ, RkH F g0.bo B ψ g.blocks g.bo → ∃ ψ', (∀ u, u < g.bo → ψ' u = ψ u) ∧
          RkH F g0.bo B ψ' g'.blocks g'.bo ∧ RkR F B ρ' ψ' g'.blocks g.bo g'.bo)
  | [], g, g', c0, c1, e => by
    rw [forkBonds, pure_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨⟨⟨by simp [bregs, blabs], by simp [blabs], rfl, rfl⟩, ⟨by simp [BCopy], by simp [BCopy]⟩,
      by simp only [bregs]; exact FR.nil _ _, by simp only [blabs]; exact FR.nil _ _, fun _ => ⟨rfl, rfl, rfl⟩⟩,
      fun _ ρ _ _ X Y _ _ _ => ⟨ρ, X, Y, ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ e => e, fun _ _ _ _ => rfl⟩,
        fun e hm => by simp [bondEntries] at hm, Made.nil, fun ψ H => ⟨ψ, fun _ _ => rfl, H, RkR.nil⟩⟩⟩
  | (ob, lb) :: rest, g, g', c0, c1, e => by
    rw [forkBonds] at e
    obtain ⟨o0k, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r1, b1, i1, d1⟩, S1⟩ := oo_eq e1
    obtain ⟨o1k, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r2, b2, i2, d2⟩, S2⟩ := oo_eq e2
    obtain ⟨oi2, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r3, b3, i3, d3⟩, S3⟩ := oo_eq e3
    obtain ⟨u4, g4, e4, e⟩ := bind_some e
    obtain ⟨⟨r4, b4, i4, d4⟩, B4, C4, I4, X4⟩ := copyTag_eq e4
    obtain ⟨⟨l0, l1⟩, g5, e5, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨⟨r5, b5, i5, d5⟩, ⟨cl0, cl1⟩, R5, L5, D5⟩, St5⟩ := forkLoop_specX lb _ _ _ g4 g5 l0 l1 e5
    obtain ⟨p, g6, e6, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r6, b6, i6, d6⟩, B6, T6, I6, X6⟩ := proxy_eq e6
    obtain ⟨oi1, g7, e7, e⟩ := bind_some e
    obtain ⟨rfl, ⟨r7, b7, i7, d7⟩, T7, C7, I7, B7⟩ := emit_eq e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨⟨r8, b8, i8, d8⟩, T8, C8, I8, X8⟩ := insertHop_eq e8
    obtain ⟨⟨q0, q1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨⟨r9, b9, i9, d9⟩, ⟨cr0, cr1⟩, R9, L9, D9⟩, St9⟩ := forkBonds_specX rest g8 g9 q0 q1 e9
    rw [pure_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    refine ⟨⟨⟨?_, ?_, by omega, by rw [d9, d8, d7, d6, d5, d4, d3, d2, d1]⟩, ⟨?_, ?_⟩, ?_, ?_,
      S1.si.tr d1 (S2.si.tr d2 (S3.si.tr d3 (I4.tr d4 (D5.tr d5 (I6.tr d6 (I7.tr d7 (I8.tr d8 D9)))))))⟩, ?_⟩
    · simp only [bregs, blabs, List.length_append, List.length_cons]; omega
    · simp only [blabs, List.length_append, List.length_cons]; omega
    · simp only [BCopy]; exact ⟨cl0, cr0⟩
    · simp only [BCopy]; exact ⟨cl1, cr1⟩
    · simp only [bregs]
      exact ((R5.app (R9.mono (by omega) (Nat.le_refl _)) (by omega) (by omega)).mono (by omega)
        (Nat.le_refl _)).perm (perm4 _ _ _ _).symm
    · simp only [blabs]
      have K2 : FR g.bo g4.bo [g.bo, g1.bo] := ⟨by simp; omega, fun x hx => by simp at hx; omega⟩
      exact (K2.app (L5.app (L9.mono (by omega) (Nat.le_refl _)) (by omega) (by omega)) (by omega) (by omega)).perm
        (perm6 [g.bo] _ _ [g1.bo] _ _).symm
    · intro hd ρ F B X Y he hF hF0
      obtain ⟨⟨⟨Eob, hob⟩, hl⟩, hr⟩ := fb_entries_bond (E := fun a => E a ∧ a < g0.bo) he
      have q3 : g3.drop = false := by rw [d3, d2, d1, hd]
      have q4 : g4.drop = false := by rw [d4, q3]
      have q5 : g5.drop = false := by rw [d5, q4]
      have q6 : g6.drop = false := by rw [d6, q5]
      have q7 : g7.drop = false := by rw [d7, q6]
      have hb0 := X.bo
      obtain ⟨ρ1, h1a, h1b⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = ρ u) ∧ ∀ u, g.bo ≤ u → ρ1 u = ob :=
        ⟨fun u => if u < g.bo then ρ u else ob, fun u hu => if_pos hu, fun u hu => if_neg (by omega)⟩
      have SS : Same g g3 := (S1.trans S2).trans S3
      obtain ⟨X3, K3⟩ := X.same SS (by omega) (by omega) h1a
      have Y3 := Y.grow X.lab SS.bl (by omega) h1a fun u _ h1 _ => by rw [h1b u h1]; exact ⟨hob, Eob⟩
      obtain ⟨t, t0, Tt⟩ := X4 q3
      obtain ⟨X4', K4⟩ := X3.tag Tt t0 B4 C4 (by omega) (by omega) hob (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        exact ⟨by omega, by omega, h1b u (by omega)⟩)
      have BL4 : g4.blocks = g.blocks := by rw [B4, SS.bl]
      have N4 : ∀ u, g.bo ≤ u → HoonMap.get g4.blocks u = none := fun u hu => by rw [BL4]; exact X.empty hu
      obtain ⟨ρ5, X5, Y5, K5, ⟨J5, Q5⟩, N5⟩ := St5 q4 ρ1 F B X4' (Y3.same X3.lab B4 (by omega)) hl (Or.inl (by omega))
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (N4 _ (by omega)) (N4 _ (by omega)) (by rw [h1b g.bo (by omega), h1b g2.bo (by omega)])
        (by rw [h1b g1.bo (by omega), h1b g2.bo (by omega)])
        (Or.inl ⟨by omega, by omega, by omega, by omega, by rw [h1b g2.bo (by omega)]; exact hob,
          by rw [h1b g2.bo (by omega)]; exact Eob⟩) hF0
      rw [h1b g2.bo (by omega)] at J5
      obtain ⟨tp, tp0, Cp⟩ := X6 q5
      obtain ⟨X6', K6⟩ := X5.cnd Cp tp0 Eob hob B6 T6 (by omega) (by omega)
      obtain ⟨ρ7, h7a, h7b⟩ : ∃ ρ7 : Nat → Nat, (∀ u, u < g6.bo → ρ7 u = ρ5 u) ∧ ρ7 g6.bo = ob :=
        ⟨fun u => if u = g6.bo then ob else ρ5 u, fun u hu => if_neg (by omega), if_pos rfl⟩
      have R7 : ∀ u, u < g4.bo → ρ7 u = ρ1 u := fun u hu => by
        rw [h7a u (by omega), K6.agree u (by omega), K5.agree u hu]
      obtain ⟨X7', K7⟩ := X6'.put (B7 q6) T7 C7 (by omega) (by omega) h7a (by omega) (by omega)
        (X6'.empty (Nat.le_refl _)) (Or.inr (Or.inr (Or.inl ⟨_, g.bo, g1.bo, rfl, by omega, by omega,
          by rw [R7 g.bo (by omega), h1b g.bo (by omega), h7b],
          by rw [R7 g1.bo (by omega), h1b g1.bo (by omega), h7b]⟩)))
      have Y7 := (Y5.same X5.lab B6 (by omega)).put X6'.lab (B7 q6) (by omega) h7a (fun u _ h1 h2 => by
          rw [show u = g6.bo by omega, h7b]; exact ⟨hob, Eob⟩) (by omega) (X6'.empty (Nat.le_refl _))
        fun _ => Or.inr (Or.inr (Or.inl ⟨_, g.bo, g1.bo, rfl, by omega, by omega, by omega, by omega,
          by rw [R7 g.bo (by omega), h1b g.bo (by omega), h7b], by rw [R7 g1.bo (by omega), h1b g1.bo (by omega), h7b]⟩))
      obtain ⟨c8, hc8, BB8⟩ := X8 q7
      obtain ⟨jt8, hj8⟩ := insertHop_hop e8 q7 hc8
      have E2 : HoonMap.get g7.blocks g2.bo = none := by
        rw [K7.frame g2.bo (by omega) (by omega) (by simp; omega), B6, K5.frame g2.bo (by omega) (by omega) (by simp; omega)]
        exact N4 _ (by omega)
      obtain ⟨X8', K8⟩ := X7'.ins hc8 BB8 T8 C8 (by omega) (by omega) hob Eob (by omega) (by omega) h7b (by omega)
        (by omega) (by rw [R7 g2.bo (by omega), h1b g2.bo (by omega)]) E2
      have Y8 := Y7.ins X7'.lab hc8 hj8 BB8 (by omega) hob hF0 (by omega) (by omega) h7b (by omega) (by omega)
        (by rw [R7 g2.bo (by omega), h1b g2.bo (by omega)]) E2
      obtain ⟨ρ9, X9, Y9, K9, J9, M9, Q9⟩ := St9 (by rw [d8, q7]) ρ7 F B X8' Y8 hr (by omega) hF0
      have K79 := K8.trans K9
      have KA' := K6.trans (K7.trans K79)
      have ρ2 : ρ9 g2.bo = ob := by rw [K79.agree _ (by omega), R7 _ (by omega), h1b _ (by omega)]
      have ρ4 : ρ9 g4.bo = ob := by rw [KA'.agree _ (by omega), N5.own, h1b _ (by omega)]
      have o8 : HoonMap.get g8.blocks g2.bo = some ⟨[], c8.body, c8.fin⟩ := by
        rw [BB8, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
      have z7 : HoonMap.get g7.blocks g6.bo = some ⟨[], [], Termin.brz g5.re (jmp0 g.bo) (jmp0 g1.bo)⟩ := by
        rw [B7 q6, HoonMap.get_put, if_pos rfl]
      refine ⟨ρ9, X9, Y9, ((K3.trans K4).trans (K5.trans KA')).wk fun u hu hlt => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hu ⊢ <;> omega, ?_, ?_, ?_⟩
      · intro z hz
        simp only [bondEntries, List.mem_append] at hz
        rcases hz with hz | hz
        · exact J5.up X5 KA' z hz
        · exact J9 z hz
      rotate_left
      -- the rank (track M37): the island at the `%brz` `g6.bo`
      · intro ψ H
        obtain ⟨ψ1, s1a, s1b, s1c, s1d⟩ : ∃ ψ1 : Nat → Nat, (∀ u, u < g.bo → ψ1 u = ψ u) ∧
            ψ1 g.bo = 4 * g6.bo + 2 ∧ ψ1 g1.bo = 4 * g6.bo + 2 ∧ ψ1 g2.bo = 4 * g6.bo := by
          refine ⟨fun u => if u < g.bo then ψ u else if u = g.bo ∨ u = g.bo + 1 then 4 * g6.bo + 2 else 4 * g6.bo,
            fun u hu => if_pos hu, ?_, ?_, ?_⟩
          · exact (if_neg (by omega)).trans (if_pos (by omega))
          · exact (if_neg (by omega)).trans (if_pos (by omega))
          · exact (if_neg (by omega)).trans (if_neg (by omega))
        obtain ⟨ψ2, s2a, s2b, H5, P5⟩ := Q5 ψ1 (H.up (fun a _ => by rw [BL4]) (fun x c _ e => by rw [BL4]; exact e)
          X.lab s1a (by omega))
        obtain ⟨ψ3, s3a, s3b⟩ : ∃ ψ3 : Nat → Nat, (∀ u, u < g6.bo → ψ3 u = ψ2 u) ∧ ψ3 g6.bo = 4 * g6.bo + 3 :=
          ⟨fun u => if u = g6.bo then 4 * g6.bo + 3 else ψ2 u, fun u hu => if_neg (by omega), if_pos rfl⟩
        have O7 : ∀ a, a < g0.bo → HoonMap.get g7.blocks a = HoonMap.get g5.blocks a := fun a ha => by
          rw [B7 q6, HoonMap.get_put, if_neg (by omega), B6]
        have K57 := K6.trans K7
        have H7 : RkH F g0.bo B ψ3 g7.blocks g6.bo :=
          H5.up O7 (fun x c _ e => K57.keep x c (by omega) e) X5.lab (fun x hx => s3a x (by omega)) (by omega)
        have H8 : RkH F g0.bo B ψ3 g8.blocks g8.bo := H7.ins BB8 hob hF0 (by omega) (by omega) z7 rfl
          (fun _ h => Termin.noConfusion h) (by omega) E2
          (by omega)
        obtain ⟨ψ4, s4a, H9, P9⟩ := Q9 ψ3 H8
        have P42 : ∀ u, u < g5.bo → ψ4 u = ψ2 u := fun u hu => by rw [s4a u (by omega), s3a u (by omega)]
        have P41 : ∀ u, u < g4.bo → ψ4 u = ψ1 u := fun u hu => by rw [P42 u (by omega), s2a u hu]
        have r0 : ψ4 g.bo = 4 * g6.bo + 2 := by rw [P41 g.bo (by omega), s1b]
        have r1 : ψ4 g1.bo = 4 * g6.bo + 2 := by rw [P41 g1.bo (by omega), s1c]
        have r2 : ψ4 g2.bo = 4 * g6.bo := by rw [P41 g2.bo (by omega), s1d]
        have r4 : ψ4 g4.bo = 4 * g6.bo + 1 := by rw [P42 g4.bo (by omega), s2b, s1d]
        have r6 : ψ4 g6.bo = 4 * g6.bo + 3 := by rw [s4a g6.bo (by omega), s3b]
        have M2 : RkB F B ρ9 ψ4 g9.blocks g2.bo ⟨[], c8.body, c8.fin⟩ := RkB.moved Y7 hob hc8 hj8 ρ2
          fun hne v hf hv => by
            obtain ⟨h1, c', h2, h3, -⟩ :=
              H5 ob c8 v hob (by rw [← O7 ob hob]; exact hc8) (by rwa [← O7 ob hob]) hf hv
            have := X5.lab v c' h2
            exact ⟨by rw [P42 v (by omega)]; omega, c', KA'.keep _ _ (by omega) h2, h3⟩
        have k0 := KA'.keep _ _ (by omega) N5.kid0
        have k1 := KA'.keep _ _ (by omega) N5.kid1
        have jl := KA'.keep _ _ (by omega) N5.join
        have m2 := K9.keep _ _ (by omega) o8
        refine ⟨ψ4, fun u hu => by rw [P41 u (by omega), s1a u hu], H9, ?_⟩
        exact (((((RkR.one k0 (RkB.kid cl0 (by omega) (by omega) jl)).app
          (RkR.one k1 (RkB.kid cl1 (by omega) (by omega) jl)) (by omega)).app (RkR.one m2 M2) (by omega)).app
          ((RkR.one jl (RkB.join (by omega) (by omega) m2 rfl)).app
            (P5.up (by omega) (Nat.le_refl _) (fun x c _ e => KA'.keep x c (by omega) e) X5.lab P42 KA'.agree)
            (Nat.le_refl _)) (by omega)).app
          (RkR.one (K79.keep _ _ (by omega) z7) (RkB.brz (by omega) (by omega) (by omega) (by omega) k0 k1 rfl rfl))
            (by omega)).app P9 (by omega)
      -- what the entry made (track M34): two kids, the moved body, the loop, the `%brz`, the rest
      generalize hES0 : bondEntries ((ob, lb) :: rest) = ES
      generalize hKS0 : bondEntries ((g.bo, l0) :: q0) ++ bondEntries ((g1.bo, l1) :: q1) = KS
      have hES : ∀ e, e = (ob, lb) ∨ e ∈ entries lb ∨ e ∈ bondEntries rest → e ∈ ES :=
        fun e he => by rw [← hES0]; rcases he with h | h | h <;> simp [bondEntries, h]
      have hKS : ∀ e, (e = (g.bo, l0) ∨ e ∈ entries l0) ∨ (e = (g1.bo, l1) ∨ e ∈ entries l1) ∨
          e ∈ bondEntries q0 ∨ e ∈ bondEntries q1 → e ∈ KS :=
        fun e he => by rw [← hKS0]; rcases he with (h | h) | (h | h) | h | h <;> simp [bondEntries, h]
      have PK : Made B ρ9 ES KS g.bo (g2.bo + 1) g9.blocks :=
        ((Made.one (KA'.keep _ _ (by omega) N5.kid0) (MadeB.kid (hKS _ (by simp)))).app
          (Made.one (KA'.keep _ _ (by omega) N5.kid1) (MadeB.kid (hKS _ (by simp)))) (by omega)).app
          (Made.one (K9.keep _ _ (by omega) o8) (MadeB.moved (by rw [ρ2]; exact Y7.at hob hc8) ⟨jt8, hj8⟩)) (by omega)
      have PL : Made B ρ9 ES KS g4.bo g5.bo g9.blocks :=
        (Made.one (KA'.keep _ _ (by omega) N5.join) (MadeB.join (hES _ (by simp)) ρ4)).app
          (N5.made.up (fun u b h1 e => KA'.keep u b (by omega) e) KA'.agree (fun e he => hES e (by simp [he]))
            (fun e he => hKS e (by rcases List.mem_append.mp he with h | h <;> simp [h]))) (Nat.le_refl _)
      exact (((PK.app PL (by omega)).app (Made.one (K79.keep _ _ (by omega) z7) MadeB.brz) (by omega)).app
        (M9.up (fun _ _ _ e => e) (fun _ _ => rfl) (fun e he => hES e (by simp [he]))
          (fun e he => hKS e (by rcases List.mem_append.mp he with h | h <;> simp [h]))) (by omega))
end

/-- **`+fork`'s loop on a node** (track M18; from `forkLoop_specX`, track M22), at any mode (`FkOut`: the counters, the
copies, fresh registers and labels), and at `drop = false` from a state with the invariant (`FkX`), the kids `o0`,
`o1` new, apart, without a block and owned by the owner of `o`: the invariant at the end, the run (`FkK`, only the
kids changed below `g.bo`), and a join for every node, owned by the owner of `o` at the root and by the entry's label
below. -/
theorem forkLoop_spec : ∀ (l : Lazy S) (o o0 o1 : Nat) (g g' : Gen Map) (l0 l1 : Lazy S),
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some ((l0, l1), g') →
    FkOut (2 * (lregs l).length + (llabs l).length) (1 + 5 * (llabs l).length) (LCopy l l0 ∧ LCopy l l1)
      (lregs l0 ++ lregs l1) (llabs l0 ++ llabs l1) g g' ∧
    (g.drop = false → ∀ ρ, FkX rc E top g0 ρ g → (∀ e ∈ entries l, E e.1 ∧ e.1 < g0.bo) →
      (o < g.bo ∨ o = top ∧ ρ o = top) →
      g0.bo ≤ o0 → o0 < g.bo → g0.bo ≤ o1 → o1 < g.bo → o0 ≠ o1 →
      HoonMap.get g.blocks o0 = none → HoonMap.get g.blocks o1 = none → ρ o0 = ρ o → ρ o1 = ρ o →
      ∃ ρ', FkX rc E top g0 ρ' g' ∧ FkK g0.bo [o0, o1] g ρ g' ρ' ∧ JoinsAt g0.bo ρ' g'.blocks ((ρ o, l) :: entries l)) := by
  intro l o o0 o1 g g' l0 l1 e
  refine ⟨(forkLoop_specX rc E top g0 l o o0 o1 g g' l0 l1 e).1, fun hd ρ X he ho h00 h01 h10 h11 hne n0 n1 r0 r1 => ?_⟩
  obtain ⟨ρ', X', -, K, ⟨J, -⟩, -⟩ := (forkLoop_specX rc E top g0 l o o0 o1 g g' l0 l1 e).2 hd ρ (g.bo + 1) g.blocks X
    (FkY.init X.lab (by omega)) he ho h00 h01 h10 h11 hne n0 n1 r0 r1 (Or.inr rfl) (by have := X.bo; omega)
  exact ⟨ρ', X', K, J⟩

end Loop

/-- **`+fork`, all of it** (track M18): the goal's need forked on `rc` into two goals at the kids `g.bo` and
`g.bo + 1`; at any mode the counters, two copies of the tree with fresh registers and labels, nothing else at
`drop = true`; at `drop = false`, from a state whose blocks are below `bo` and whose tree's entries are old, an owner
map `ρ` with the invariant `FkX` against the start (the entries `E` are those of the tree, the top target is the
goal's), and a join for every node of the tree. -/
theorem forkL_spec {nex : NextL S} {rc : Nat} {g g' : Gen Map} {x : NextL S × NextL S}
    (e : (forkL nex rc : CM Map (NextL S × NextL S)) g = some (x, g')) :
    nex.th.args = [] ∧ x.1.th = jmp0 g.bo ∧ x.2.th = jmp0 (g.bo + 1) ∧
    FkOut (2 * (lregs nex.laz).length + (llabs nex.laz).length) (3 + 5 * (llabs nex.laz).length)
      (LCopy nex.laz x.1.laz ∧ LCopy nex.laz x.2.laz) (lregs x.1.laz ++ lregs x.2.laz)
      (llabs x.1.laz ++ llabs x.2.laz) g g' ∧
    (g.drop = false → (∀ u b, HoonMap.get g.blocks u = some b → u < g.bo) → (∀ e ∈ entries nex.laz, e.1 < g.bo) →
      ∃ ρ, FkX rc (fun a => ∃ e ∈ entries nex.laz, e.1 = a) nex.th.there g ρ g' ∧
        JoinsAt g.bo ρ g'.blocks ((nex.th.there, nex.laz) :: entries nex.laz)) := by
  unfold forkL at e
  obtain ⟨o0, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, ⟨r1, b1, i1, d1⟩, S1⟩ := oo_eq e1
  obtain ⟨o1, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, ⟨r2, b2, i2, d2⟩, S2⟩ := oo_eq e2
  split at e
  · cases e
  rename_i hth
  obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
  dsimp only at e
  rw [pure_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨⟨⟨r3, b3, i3, d3⟩, cp, R3, L3, D3⟩, St3⟩ :=
    forkLoop_spec rc (fun a => ∃ e ∈ entries nex.laz, e.1 = a) nex.th.there g nex.laz _ _ _ g2 g3 l0 l1 e3
  refine ⟨Decidable.of_not_not hth, rfl, by rw [b1], ⟨⟨by omega, by omega, by omega, by rw [d3, d2, d1]⟩, cp,
    R3.mono (by omega) (Nat.le_refl _), L3.mono (by omega) (Nat.le_refl _), S1.si.tr d1 (S2.si.tr d2 D3)⟩, ?_⟩
  intro hd hl he
  obtain ⟨ρ1, h1a, h1b, h1c⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = u) ∧
      (∀ u, g.bo ≤ u → ρ1 u = nex.th.there) ∧ ρ1 nex.th.there = nex.th.there :=
    ⟨fun u => if u < g.bo then u else nex.th.there, fun u hu => if_pos hu, fun u hu => if_neg (by omega),
      by dsimp only; split <;> rfl⟩
  have X0 := FkX.init rc (fun a => ∃ e ∈ entries nex.laz, e.1 = a) nex.th.there hl h1a
  obtain ⟨X2, -⟩ := X0.same (S1.trans S2) (by omega) (by omega) (fun _ _ => rfl)
  obtain ⟨ρ3, X3, -, J3⟩ := St3 (by rw [d2, d1, hd]) ρ1 X2 (fun e he' => ⟨⟨e, he', rfl⟩, he e he'⟩)
    (Or.inr ⟨rfl, h1c⟩) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega)
    (by rw [(S1.trans S2).bl]; exact X0.empty (Nat.le_refl _))
    (by rw [(S1.trans S2).bl]; exact X0.empty (by omega))
    (by rw [h1b g.bo (Nat.le_refl _), h1c]) (by rw [h1b g1.bo (by omega), h1c])
  rw [h1c] at J3
  exact ⟨ρ3, X3, J3⟩

end Comp
end SkaModel
end Formalization
