import lemmas.Ska.RawStFin

/-!
# `+soft-done` along `RG`: the rank of a batch of re-pointed blocks (track O14)

`+soft-emit` (`softEmit`) puts blocks at labels that OLD blocks already jump to: the entry's `head`
and `last` (bare hops at `+soft-bond`), the call block `plain` (`%call`, `%mean`) and the epilogue
(`%mean`), each re-pointed into fresh blocks that end at old labels.  No single step keeps a rank:
the fresh blocks must rank between their old exits and the re-pointed block.

**`rg_batch`**: a state `g1` reached from `g0` (with `RG` and a rank `ρ0`) where every old block off
a set `R` is kept (`SameAt`), every block at a label of `R` was there and jumps to old labels below it
in `ρ0` or to fresh labels whose `cap` is at most its `ρ0`, and every fresh block jumps down in label
order to fresh labels of no greater `cap` or to old labels below its `cap`, has `RG` (given
`ArityOK` and `TwoNA` of `g1`).  The rank: `M ρ0 x + M - 1` at an old label, `M cap n + (n - g0.bo)` at
a fresh one, `M = g1.bo - g0.bo + 1`.  Each branch of `softEmit` gives its own `cap` (constant on
each segment of fresh blocks: the `ρ0` of its old exit, plus one).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The rank of `rg_batch`. -/
def batchRk (bo M : Nat) (ρ0 cap : Nat → Nat) (x : Nat) : Nat :=
  if x < bo then M * ρ0 x + (M - 1) else M * cap x + (x - bo)

/-- **A batch of re-pointed old blocks and fresh blocks keeps `RG`** (see the header). -/
theorem rg_batch {g0 g1 : Comp.Gen Map} {ρ0 : Nat → Nat} (cap : Nat → Nat) (R : Nat → Prop)
    (h : RG g0) (hρ : DownRk ρ0 g0.blocks) (hbo : g0.bo ≤ g1.bo) (hd : g1.drop = g0.drop)
    (hold : ∀ x, x < g0.bo → ¬ R x → SameAt x g0.blocks g1.blocks)
    (hrep : ∀ a b', R a → HoonMap.get g1.blocks a = some b' →
      (∃ b, HoonMap.get g0.blocks a = some b) ∧ ∀ j ∈ finJumps b'.fin, 1 ≤ j.there ∧
        ((g0.bo ≤ j.there ∧ j.there < g1.bo ∧ cap j.there ≤ ρ0 a) ∨ (j.there < g0.bo ∧ ρ0 j.there < ρ0 a)))
    (hnew : ∀ n b', g0.bo ≤ n → HoonMap.get g1.blocks n = some b' → n < g1.bo ∧ ∀ j ∈ finJumps b'.fin,
      1 ≤ j.there ∧ ((g0.bo ≤ j.there ∧ j.there < n ∧ cap j.there ≤ cap n) ∨ (j.there < g0.bo ∧ ρ0 j.there < cap n)))
    (har : Compiler.ArityOK g1.blocks) (htw : Compiler.TwoNA g1.blocks) : RG g1 := by
  have b1 := h.rk.1
  -- the old block at an old label off `R`
  have oldB : ∀ x b', x < g0.bo → ¬ R x → HoonMap.get g1.blocks x = some b' →
      ∃ b, HoonMap.get g0.blocks x = some b ∧ b'.fin = b.fin := fun x b' hx hR hb' => by
    cases e : HoonMap.get g0.blocks x with
    | none => rw [(hold x hx hR).2 e] at hb'; cases hb'
    | some b =>
      obtain ⟨b'', h'', -, f⟩ := (hold x hx hR).1 b e
      rw [hb'] at h''; cases h''
      exact ⟨b, rfl, f⟩
  -- every block of `g1` is below `g1.bo`, and so is every jump
  have labB : ∀ k b', HoonMap.get g1.blocks k = some b' → k < g1.bo ∧ ∀ j ∈ finJumps b'.fin, j.there < g1.bo := by
    intro k b' hk
    by_cases hk0 : k < g0.bo
    · by_cases hR : R k
      · refine ⟨Nat.lt_of_lt_of_le hk0 hbo, fun j hj => ?_⟩
        rcases ((hrep k b' hR hk).2 j hj).2 with ⟨-, l, -⟩ | ⟨l, -⟩
        · exact l
        · exact Nat.lt_of_lt_of_le l hbo
      · obtain ⟨b, hb, f⟩ := oldB k b' hk0 hR hk
        refine ⟨Nat.lt_of_lt_of_le hk0 hbo, fun j hj => ?_⟩
        rw [f] at hj
        exact Nat.lt_of_lt_of_le (h.rk.2.2 k b hb j hj) hbo
    · obtain ⟨l, J⟩ := hnew k b' (Nat.le_of_not_lt hk0) hk
      refine ⟨l, fun j hj => ?_⟩
      rcases (J j hj).2 with ⟨-, l', -⟩ | ⟨l', -⟩
      · exact Nat.lt_trans l' l
      · exact Nat.lt_of_lt_of_le l' hbo
  refine ⟨hd.trans h.drop, ⟨Nat.le_trans b1 hbo, ⟨batchRk g0.bo (g1.bo - g0.bo + 1) ρ0 cap, ?_⟩,
    fun k b' hk => (labB k b' hk).2⟩, fun k b' hk => (labB k b' hk).1, har, htw⟩
  intro k b' hk
  have hM : 1 ≤ g1.bo - g0.bo + 1 := Nat.le_add_left _ _
  generalize hMd : g1.bo - g0.bo + 1 = M at hM
  by_cases hk0 : k < g0.bo
  · by_cases hR : R k
    · obtain ⟨⟨b, hb⟩, J⟩ := hrep k b' hR hk
      refine ⟨(hρ k b hb).1, fun j hj => ⟨(J j hj).1, ?_⟩⟩
      simp only [batchRk, if_pos hk0]
      rcases (J j hj).2 with ⟨l, l', c⟩ | ⟨l, r⟩
      · rw [if_neg (Nat.not_lt.mpr l)]
        have := Nat.mul_le_mul_left M c
        omega
      · rw [if_pos l]
        have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt r)
        rw [Nat.mul_succ] at this
        omega
    · obtain ⟨b, hb, f⟩ := oldB k b' hk0 hR hk
      refine ⟨(hρ k b hb).1, fun j hj => ?_⟩
      rw [f] at hj
      obtain ⟨j1, r⟩ := (hρ k b hb).2 j hj
      refine ⟨j1, ?_⟩
      simp only [batchRk, if_pos hk0, if_pos (h.rk.2.2 k b hb j hj)]
      have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt r)
      rw [Nat.mul_succ] at this
      omega
  · obtain ⟨l, J⟩ := hnew k b' (Nat.le_of_not_lt hk0) hk
    refine ⟨Nat.le_trans b1 (Nat.le_of_not_lt hk0), fun j hj => ⟨(J j hj).1, ?_⟩⟩
    simp only [batchRk, if_neg hk0]
    rcases (J j hj).2 with ⟨l1, l2, c⟩ | ⟨l1, r⟩
    · rw [if_neg (Nat.not_lt.mpr l1)]
      have := Nat.mul_le_mul_left M c
      omega
    · rw [if_pos l1]
      have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt r)
      rw [Nat.mul_succ] at this
      omega

/-! ## The batch state: the premises of `rg_batch` along the steps -/

/-- **`ArityOK` and `TwoNA` of a put** whose jumps fit and into whose label every jump fits. -/
theorem arTwo_put {bl : Map Blob} {p : Nat} {b : Blob} (har : Compiler.ArityOK bl) (htw : Compiler.TwoNA bl)
    (hin : ∀ k c, HoonMap.get bl k = some c → ∀ j ∈ finJumps c.fin, j.there = p → j.args.length = b.par.length)
    (hj : ∀ j ∈ finJumps b.fin, j.there ≠ p ∧ ∀ b2, HoonMap.get bl j.there = some b2 → j.args.length = b2.par.length)
    (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = []) :
    Compiler.ArityOK (HoonMap.put bl p b) ∧ Compiler.TwoNA (HoonMap.put bl p b) := by
  refine ⟨fun k c j b2 hk hjm ht => ?_, fun k c j hk tw hjm => ?_⟩
  · rw [getJmps_eq] at hjm
    rw [HoonMap.get_put] at hk ht
    split at hk
    · cases hk
      rw [if_neg (hj j hjm).1] at ht
      exact (hj j hjm).2 b2 ht
    · split at ht
      · rename_i e; cases ht; exact hin k c hk j hjm e
      · exact har k c j b2 hk (by rw [getJmps_eq]; exact hjm) ht
  · rw [HoonMap.get_put] at hk
    split at hk
    · cases hk; exact h2 tw j (by rw [← getJmps_eq]; exact hjm)
    · exact htw k c j hk tw hjm

/-- **The batch state** from `g0` (rank `ρ0`) at `g`: the premises of `rg_batch`, the parameters of
the re-pointed blocks kept, every jump below `bo`. -/
structure BSt (g0 : Comp.Gen Map) (ρ0 cap : Nat → Nat) (R : Nat → Prop) (g : Comp.Gen Map) : Prop where
  one : 1 ≤ g0.bo
  bo : g0.bo ≤ g.bo
  drop : g.drop = false
  rlt : ∀ a, R a → a < g0.bo
  old : ∀ x, x < g0.bo → ¬ R x → SameAt x g0.blocks g.blocks
  rpar : ∀ a b, R a → HoonMap.get g0.blocks a = some b → ∃ b', HoonMap.get g.blocks a = some b' ∧ b'.par = b.par
  rep : ∀ a b', R a → HoonMap.get g.blocks a = some b' →
    (∃ b, HoonMap.get g0.blocks a = some b) ∧ ∀ j ∈ finJumps b'.fin, 1 ≤ j.there ∧
      ((g0.bo ≤ j.there ∧ j.there < g.bo ∧ cap j.there ≤ ρ0 a) ∨ (j.there < g0.bo ∧ ρ0 j.there < ρ0 a))
  new : ∀ n b', g0.bo ≤ n → HoonMap.get g.blocks n = some b' → n < g.bo ∧ ∀ j ∈ finJumps b'.fin,
    1 ≤ j.there ∧ ((g0.bo ≤ j.there ∧ j.there < n ∧ cap j.there ≤ cap n) ∨ (j.there < g0.bo ∧ ρ0 j.there < cap n))
  jl : ∀ k b, HoonMap.get g.blocks k = some b → k < g.bo ∧ ∀ j ∈ finJumps b.fin, j.there < g.bo
  ar : Compiler.ArityOK g.blocks
  two : Compiler.TwoNA g.blocks

variable {g0 : Comp.Gen Map} {ρ0 cap : Nat → Nat} {R : Nat → Prop}

theorem BSt.start (h : RG g0) (hρ : DownRk ρ0 g0.blocks) (hR : ∀ a, R a → a < g0.bo) : BSt g0 ρ0 cap R g0 where
  one := h.rk.1
  bo := Nat.le_refl _
  drop := h.drop
  rlt := hR
  old := fun x _ _ => SameAt.refl x _
  rpar := fun a b _ hb => ⟨b, hb, rfl⟩
  rep := fun a b' _ hb => ⟨⟨b', hb⟩, fun j hj => ⟨((hρ a b' hb).2 j hj).1,
    Or.inr ⟨h.rk.2.2 a b' hb j hj, ((hρ a b' hb).2 j hj).2⟩⟩⟩
  new := fun n b' hn hb => absurd (h.lab n b' hb) (Nat.not_lt.mpr hn)
  jl := fun k b hb => ⟨h.lab k b hb, h.rk.2.2 k b hb⟩
  ar := h.ar
  two := h.two

/-- **The end of a batch**: `RG` (`rg_batch`) and the frame. -/
theorem BSt.rg {g : Comp.Gen Map} (h : RG g0) (hρ : DownRk ρ0 g0.blocks) (B : BSt g0 ρ0 cap R g) :
    RG g ∧ Fr (fun _ => True) g0 g := by
  refine ⟨rg_batch cap R h hρ B.bo (B.drop.trans h.drop.symm) B.old (fun a b' hR hb => B.rep a b' hR hb)
    B.new B.ar B.two, B.bo, B.drop.trans h.drop.symm, fun k b hb => ?_, fun k b' h0 h1 hk => ?_,
    fun _ _ _ _ _ _ => Or.inl trivial⟩
  · by_cases hR : R k
    · exact B.rpar k b hR hb
    · obtain ⟨b', h', p, -⟩ := (B.old k (h.lab k b hb) hR).1 b hb
      exact ⟨b', h', p⟩
  · by_cases hR : R k
    · obtain ⟨⟨b, hb⟩, -⟩ := B.rep k b' hR h1
      rw [h0] at hb; cases hb
    · rw [(B.old k hk hR).2 h0] at h1; cases h1

/-- **Blocks kept with their parameters and ends** (a quiet step, `+add-ops`) keep the batch state. -/
theorem BSt.same {g g' : Comp.Gen Map} (B : BSt g0 ρ0 cap R g) (hs : ∀ y, SameAt y g.blocks g'.blocks)
    (hbo : g'.bo = g.bo) (hd : g'.drop = g.drop) : BSt g0 ρ0 cap R g' := by
  have back : ∀ y b', HoonMap.get g'.blocks y = some b' →
      ∃ b, HoonMap.get g.blocks y = some b ∧ b'.par = b.par ∧ b'.fin = b.fin := fun y b' hb' => by
    cases e : HoonMap.get g.blocks y with
    | none => rw [(hs y).2 e] at hb'; cases hb'
    | some b =>
      obtain ⟨b'', h'', p, f⟩ := (hs y).1 b e
      rw [hb'] at h''; cases h''
      exact ⟨b, rfl, p, f⟩
  refine ⟨B.one, hbo ▸ B.bo, hd.trans B.drop, B.rlt, fun x hx hR => (B.old x hx hR).trans (hs x),
    fun a b hR hb => ?_, fun a b' hR hb' => ?_, fun n b' hn hb' => ?_, fun k b' hb' => ?_, ?_, ?_⟩
  · obtain ⟨b1, h1, p1⟩ := B.rpar a b hR hb
    obtain ⟨b2, h2, p2, -⟩ := (hs a).1 b1 h1
    exact ⟨b2, h2, p2.trans p1⟩
  · obtain ⟨b, hb, -, f⟩ := back a b' hb'
    rw [f, hbo]; exact B.rep a b hR hb
  · obtain ⟨b, hb, -, f⟩ := back n b' hb'
    rw [f, hbo]; exact B.new n b hn hb
  · obtain ⟨b, hb, -, f⟩ := back k b' hb'
    rw [f, hbo]; exact B.jl k b hb
  · intro k b' j b2' hk hj ht
    obtain ⟨b, hb, -, f⟩ := back k b' hk
    obtain ⟨b2, hb2, p2, -⟩ := back _ b2' ht
    rw [p2]; rw [f] at hj
    exact B.ar k b j b2 hb hj hb2
  · intro k b' j hk h2 hj
    obtain ⟨b, hb, -, f⟩ := back k b' hk
    rw [f] at h2 hj
    exact B.two k b j hb h2 hj

/-- **`+emit` of a fresh block** whose jumps go below its label, to fresh labels of no greater `cap`
or to old labels below its `cap`, with their arity (a two-way end passing nothing). -/
theorem BSt.emit {g g' : Comp.Gen Map} {b : Blob} {o : Nat} (B : BSt g0 ρ0 cap R g)
    (e : (Comp.emit b : CM Map Nat) g = some (o, g'))
    (hj : ∀ j ∈ finJumps b.fin, 1 ≤ j.there ∧ ((g0.bo ≤ j.there ∧ j.there < g.bo ∧ cap j.there ≤ cap g.bo) ∨
      (j.there < g0.bo ∧ ρ0 j.there < cap g.bo)))
    (ha : ∀ j ∈ finJumps b.fin, ∀ b2, HoonMap.get g.blocks j.there = some b2 → j.args.length = b2.par.length)
    (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = []) :
    BSt g0 ρ0 cap R g' ∧ o = g.bo ∧ g'.bo = g.bo + 1 ∧ HoonMap.get g'.blocks o = some b := by
  obtain ⟨rfl, rfl⟩ := emit_lab e
  have hd := B.drop
  have hput : (g.emitted b).blocks = HoonMap.put g.blocks g.bo b := by simp [Gen.emitted, hd]
  have hlt : ∀ j ∈ finJumps b.fin, j.there < g.bo := fun j hj' => by
    rcases (hj j hj').2 with ⟨-, l, -⟩ | ⟨l, -⟩
    · exact l
    · exact Nat.lt_of_lt_of_le l B.bo
  have gp : ∀ k, HoonMap.get (g.emitted b).blocks k = if k = g.bo then some b else HoonMap.get g.blocks k := fun k => by
    rw [hput, HoonMap.get_put]
  have none0 : HoonMap.get g.blocks g.bo = Option.none := by
    cases e' : HoonMap.get g.blocks g.bo with
    | none => rfl
    | some c => exact absurd (B.jl _ c e').1 (Nat.lt_irrefl _)
  obtain ⟨AR, TW⟩ := arTwo_put (p := g.bo) (b := b) B.ar B.two
    (fun k c hk j hjm et => absurd ((B.jl k c hk).2 j hjm) (by rw [et]; exact Nat.lt_irrefl _))
    (fun j hjm => ⟨Nat.ne_of_lt (hlt j hjm), ha j hjm⟩) h2
  rw [← hput] at AR TW
  refine ⟨⟨B.one, Nat.le_trans B.bo (Nat.le_succ _), by simp [Gen.emitted, hd], B.rlt, fun x hx hR => ?_,
    fun a c hR hc => ?_, fun a b' hR hb' => ?_, fun n b' hn hb' => ?_, fun k b' hb' => ?_, AR, TW⟩,
    rfl, rfl, by rw [gp, if_pos rfl]⟩
  · rw [hput]; exact (B.old x hx hR).trans (SameAt.put (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx B.bo)))
  · have ne : a ≠ g.bo := Nat.ne_of_lt (Nat.lt_of_lt_of_le (B.rlt a hR) B.bo)
    rw [gp, if_neg ne]; exact B.rpar a c hR hc
  · have ne : a ≠ g.bo := Nat.ne_of_lt (Nat.lt_of_lt_of_le (B.rlt a hR) B.bo)
    rw [gp, if_neg ne] at hb'
    obtain ⟨X, J⟩ := B.rep a b' hR hb'
    refine ⟨X, fun j hjm => ⟨(J j hjm).1, ?_⟩⟩
    rcases (J j hjm).2 with ⟨l1, l2, c⟩ | r
    · exact Or.inl ⟨l1, Nat.lt_succ_of_lt l2, c⟩
    · exact Or.inr r
  · rw [gp] at hb'
    split at hb'
    · rename_i en; cases hb'; subst en
      exact ⟨Nat.lt_succ_self _, hj⟩
    · obtain ⟨l, J⟩ := B.new n b' hn hb'
      exact ⟨Nat.lt_succ_of_lt l, J⟩
  · rw [gp] at hb'
    split at hb'
    · rename_i en; cases hb'; subst en
      exact ⟨Nat.lt_succ_self _, fun j hjm => Nat.lt_succ_of_lt (hlt j hjm)⟩
    · obtain ⟨l, J⟩ := B.jl k b' hb'
      exact ⟨Nat.lt_succ_of_lt l, fun j hjm => Nat.lt_succ_of_lt (J j hjm)⟩

/-- **`+emir` at a re-pointed label** (in `R`) of a block with the parameters of the block there,
whose jumps go to fresh labels of `cap` at most its `ρ0` or to old labels below its `ρ0`, with their
arity (a two-way end passing nothing). -/
theorem BSt.emir {g g' : Comp.Gen Map} {a : Nat} {b' : Blob} {u : Unit} (B : BSt g0 ρ0 cap R g)
    (e : (Comp.emir a b' : CM Map Unit) g = some (u, g')) (hR : R a)
    (hp : ∃ b, HoonMap.get g.blocks a = some b ∧ b.par = b'.par)
    (hj : ∀ j ∈ finJumps b'.fin, 1 ≤ j.there ∧ ((g0.bo ≤ j.there ∧ j.there < g.bo ∧ cap j.there ≤ ρ0 a) ∨
      (j.there < g0.bo ∧ ρ0 j.there < ρ0 a)))
    (ha : ∀ j ∈ finJumps b'.fin, ∀ b2, HoonMap.get g.blocks j.there = some b2 → j.args.length = b2.par.length)
    (h2 : Compiler.twoWay b'.fin = true → ∀ j ∈ finJumps b'.fin, j.args = []) : BSt g0 ρ0 cap R g' := by
  have hd := B.drop
  simp only [Comp.emir, hd, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  obtain ⟨b, hb, pb⟩ := hp
  have al := B.rlt a hR
  have hne : ∀ j ∈ finJumps b'.fin, j.there ≠ a := fun j hjm en => by
    rcases (hj j hjm).2 with ⟨l1, -, -⟩ | ⟨-, r⟩
    · omega
    · rw [en] at r; exact Nat.lt_irrefl _ r
  have gp : ∀ k, HoonMap.get (HoonMap.put g.blocks a b') k = if k = a then some b' else HoonMap.get g.blocks k :=
    fun k => HoonMap.get_put _ _ _ _
  obtain ⟨AR, TW⟩ := arTwo_put (p := a) (b := b') B.ar B.two
    (fun k c hk j hjm et => by
      rw [← pb]; exact B.ar k c j b hk (by rw [getJmps_eq]; exact hjm) (by rw [et]; exact hb))
    (fun j hjm => ⟨hne j hjm, ha j hjm⟩) h2
  obtain ⟨X0, -⟩ := B.rep a b hR hb
  refine ⟨B.one, B.bo, rfl, B.rlt, fun x hx hR' => ?_, fun a' c hR' hc => ?_, fun a' c hR' hc => ?_,
    fun n c hn hc => ?_, fun k c hc => ?_, AR, TW⟩
  · have ne : x ≠ a := fun en => hR' (en ▸ hR)
    exact (B.old x hx hR').trans (SameAt.put ne)
  · dsimp only; rw [gp]
    split
    · rename_i en; subst en
      obtain ⟨b1, h1, p1⟩ := B.rpar a' c hR' hc
      rw [hb] at h1; cases h1
      exact ⟨b', rfl, pb.symm.trans p1⟩
    · exact B.rpar a' c hR' hc
  · dsimp only at hc; rw [gp] at hc
    split at hc
    · rename_i en; subst en; cases hc
      exact ⟨X0, hj⟩
    · exact B.rep a' c hR' hc
  · dsimp only at hc; rw [gp] at hc
    split at hc
    · rename_i en; omega
    · exact B.new n c hn hc
  · dsimp only at hc; rw [gp] at hc
    split at hc
    · rename_i en; subst en; cases hc
      refine ⟨(B.jl _ b hb).1, fun j hjm => ?_⟩
      rcases (hj j hjm).2 with ⟨-, l, -⟩ | ⟨l, -⟩
      · exact l
      · exact Nat.lt_of_lt_of_le l B.bo
    · exact B.jl k c hc

/-- **A quiet step** keeps the batch state. -/
theorem BSt.quiet {g g' : Comp.Gen Map} (B : BSt g0 ρ0 cap R g) (q : Quiet g g') : BSt g0 ρ0 cap R g' := by
  refine B.same (fun y => ⟨fun b hb => q.1.keep y b (B.jl y b hb).1 hb, fun hn => ?_⟩) q.2 q.1.drop
  cases e' : HoonMap.get g'.blocks y with
  | none => rfl
  | some b' =>
    rcases q.1.new y b' e' with ⟨b, hb, -⟩ | ⟨l, u, -⟩
    · rw [hn] at hb; cases hb
    · rw [q.2] at u; omega

/-- **A jump a fresh block of `cap` `c` may hold**: to an old label below `c` in `ρ0`, or to a fresh
one of `cap` at most `c`, with the arity of the block there. -/
def BEx (g0 : Comp.Gen Map) (ρ0 cap : Nat → Nat) (c : Nat) (g : Comp.Gen Map) (j : Jmp) : Prop :=
  1 ≤ j.there ∧ ((g0.bo ≤ j.there ∧ j.there < g.bo ∧ cap j.there ≤ c) ∨ (j.there < g0.bo ∧ ρ0 j.there < c)) ∧
    ∀ b, HoonMap.get g.blocks j.there = some b → j.args.length = b.par.length

theorem BEx.lt {c : Nat} {j : Jmp} {g : Comp.Gen Map} (h : BEx g0 ρ0 cap c g j) (B : BSt g0 ρ0 cap R g) :
    j.there < g.bo := by
  rcases h.2.1 with ⟨-, l, -⟩ | ⟨l, -⟩
  · exact l
  · exact Nat.lt_of_lt_of_le l B.bo

theorem BEx.mono {c c' : Nat} {j : Jmp} {g : Comp.Gen Map} (h : BEx g0 ρ0 cap c g j) (hc : c ≤ c') :
    BEx g0 ρ0 cap c' g j := by
  refine ⟨h.1, ?_, h.2.2⟩
  rcases h.2.1 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
  · exact Or.inl ⟨a1, a2, Nat.le_trans a3 hc⟩
  · exact Or.inr ⟨a1, Nat.lt_of_lt_of_le a2 hc⟩

theorem BEx.emit {c : Nat} {j : Jmp} {g : Comp.Gen Map} {b : Blob} (h : BEx g0 ρ0 cap c g j) (B : BSt g0 ρ0 cap R g) :
    BEx g0 ρ0 cap c (g.emitted b) j := by
  have hput : (g.emitted b).blocks = HoonMap.put g.blocks g.bo b := by simp [Gen.emitted, B.drop]
  refine ⟨h.1, ?_, fun b2 hb2 => h.2.2 b2 (by
    rw [hput, HoonMap.get_put, if_neg (Nat.ne_of_lt (h.lt B))] at hb2; exact hb2)⟩
  rcases h.2.1 with ⟨a1, a2, a3⟩ | r
  · exact Or.inl ⟨a1, Nat.lt_succ_of_lt a2, a3⟩
  · exact Or.inr r

theorem BEx.quiet {c : Nat} {j : Jmp} {g g' : Comp.Gen Map} (h : BEx g0 ρ0 cap c g j) (B : BSt g0 ρ0 cap R g)
    (q : Quiet g g') : BEx g0 ρ0 cap c g' j := by
  refine ⟨h.1, by rw [q.2]; exact h.2.1, fun b2 hb2 => ?_⟩
  rcases q.1.new _ b2 hb2 with ⟨b, hb, p, -⟩ | ⟨l, u, -⟩
  · rw [p]; exact h.2.2 b hb
  · rw [q.2] at u; omega

/-- **A step of a batch**: the batch state at its end, every `BEx` kept (at every bound). -/
def BMove (g0 : Comp.Gen Map) (ρ0 cap : Nat → Nat) (R : Nat → Prop) (g g' : Comp.Gen Map) : Prop :=
  BSt g0 ρ0 cap R g' ∧ ∀ c j, BEx g0 ρ0 cap c g j → BEx g0 ρ0 cap c g' j

theorem BMove.trans {g g1 g2 : Comp.Gen Map} (a : BMove g0 ρ0 cap R g g1) (b : BMove g0 ρ0 cap R g1 g2) :
    BMove g0 ρ0 cap R g g2 :=
  ⟨b.1, fun c t h => b.2 c t (a.2 c t h)⟩

theorem BMove.refl {g : Comp.Gen Map} (B : BSt g0 ρ0 cap R g) : BMove g0 ρ0 cap R g g := ⟨B, fun _ _ h => h⟩

theorem BSt.quietM {g g' : Comp.Gen Map} (B : BSt g0 ρ0 cap R g) (q : Quiet g g') : BMove g0 ρ0 cap R g g' :=
  ⟨B.quiet q, fun _ _ h => h.quiet B q⟩

/-- **`+emit` of a block in a segment of `cap` `c`** whose jumps are `BEx` (a two-way end passing
nothing): a jump into its label with its arity is `BEx`. -/
theorem BSt.emitB {c : Nat} {g g' : Comp.Gen Map} {b : Blob} {o : Nat} (B : BSt g0 ρ0 cap R g)
    (e : (Comp.emit b : CM Map Nat) g = some (o, g')) (hc : cap g.bo = c)
    (hj : ∀ j ∈ finJumps b.fin, BEx g0 ρ0 cap c g j)
    (h2 : Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = []) :
    BMove g0 ρ0 cap R g g' ∧ (∀ as : List (Option Nat), as.length = b.par.length → BEx g0 ρ0 cap c g' ⟨as, o⟩) ∧
      g'.bo = g.bo + 1 := by
  obtain ⟨B', ho, hbo, hb⟩ := B.emit e (fun j hj' => by rw [hc]; exact ⟨(hj j hj').1, (hj j hj').2.1⟩)
    (fun j hj' => (hj j hj').2.2) h2
  obtain ⟨rfl, rfl⟩ := emit_lab e
  refine ⟨⟨B', fun c' t ht => ht.emit B⟩, fun as ha => ⟨Nat.le_trans B.one B.bo,
    Or.inl ⟨B.bo, Nat.lt_succ_self _, Nat.le_of_eq hc⟩, fun b2 hb2 => ?_⟩, rfl⟩
  rw [hb] at hb2; cases hb2; exact ha

/-- `BSt.emitB` for a block with no parameter: the jump with no argument into its label. -/
theorem BSt.emitB0 {c : Nat} {g g' : Comp.Gen Map} {b : Blob} {o : Nat} (B : BSt g0 ρ0 cap R g)
    (e : (Comp.emit b : CM Map Nat) g = some (o, g')) (hc : cap g.bo = c) (hp : b.par = [])
    (hj : ∀ j ∈ finJumps b.fin, BEx g0 ρ0 cap c g j ∧ j.args = []) :
    BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 o) ∧ g'.bo = g.bo + 1 := by
  obtain ⟨M, J, b⟩ := B.emitB e hc (fun j hj' => (hj j hj').1) (fun _ j hj' => (hj j hj').2)
  exact ⟨M, J [] (by rw [hp]; rfl), b⟩

theorem monoTryLoop_bo (fail : Nat) : ∀ (ned : Need) (r o : Nat) {g g' : Comp.Gen Map} {x : Nat},
    (monoTryLoop fail ned r o : CM Map Nat) g = some (x, g') → g.bo ≤ g'.bo := by
  intro ned
  induction ned with
  | none => intro r o g g' x e; simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at e; exact e.2 ▸ Nat.le_refl _
  | this rn =>
    intro r o g g' x e; simp only [monoTryLoop] at e
    split at e
    · cases e
    · obtain ⟨-, rfl⟩ := emit_lab e; exact Nat.le_succ _
  | pair hd tl ihh iht =>
    intro r o g g' x e; simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    obtain ⟨os, g5, e5, e⟩ := bind_some e
    rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
    obtain ⟨-, rfl⟩ := e1; obtain ⟨-, rfl⟩ := e2
    obtain ⟨-, rfl⟩ := emit_lab e5; obtain ⟨-, rfl⟩ := emit_lab e
    have := iht _ _ e3; have := ihh _ _ e4
    simp only [emitted_bo] at *; omega
  | both rn hd tl ihh iht =>
    intro r o g g' x e; simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    split at e
    · cases e
    obtain ⟨os, g5, e5, e⟩ := bind_some e
    rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
    obtain ⟨-, rfl⟩ := e1; obtain ⟨-, rfl⟩ := e2
    obtain ⟨-, rfl⟩ := emit_lab e5; obtain ⟨-, rfl⟩ := emit_lab e
    have := iht _ _ e3; have := ihh _ _ e4
    simp only [emitted_bo] at *; omega

/-- One cell of `+mono-try-call`'s loop: the two sub-loops (tail first), the block that takes the
cell apart, the cell test. -/
theorem monoTryStep (fail c hi : Nat) {hd tl : Need} {r o rt rh ot oh os x : Nat} {ops : List Pole}
    {g g2 g3 g4 g5 g' : Comp.Gen Map}
    (B : BSt g0 ρ0 cap R g) (hq : Quiet g g2) (hc : ∀ n, g.bo ≤ n → n < hi → cap n = c) (Jo : BEx g0 ρ0 cap c g (jmp0 o))
    (Jf : BEx g0 ρ0 cap c g (jmp0 fail)) (hhi : g'.bo ≤ hi)
    (ihh : ∀ {g g' : Comp.Gen Map} {x : Nat}, BSt g0 ρ0 cap R g → (∀ n, g.bo ≤ n → n < hi → cap n = c) →
      BEx g0 ρ0 cap c g (jmp0 ot) → BEx g0 ρ0 cap c g (jmp0 fail) →
      (monoTryLoop fail hd rh ot : CM Map Nat) g = some (x, g') → g'.bo ≤ hi →
      BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 x))
    (iht : ∀ {g g' : Comp.Gen Map} {x : Nat}, BSt g0 ρ0 cap R g → (∀ n, g.bo ≤ n → n < hi → cap n = c) →
      BEx g0 ρ0 cap c g (jmp0 o) → BEx g0 ρ0 cap c g (jmp0 fail) →
      (monoTryLoop fail tl rt o : CM Map Nat) g = some (x, g') → g'.bo ≤ hi →
      BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 x))
    (e3 : (monoTryLoop fail tl rt o : CM Map Nat) g2 = some (ot, g3))
    (e4 : (monoTryLoop fail hd rh ot : CM Map Nat) g3 = some (oh, g4))
    (e5 : (Comp.emit ⟨[], ops, Termin.hop (jmp0 oh)⟩ : CM Map Nat) g4 = some (os, g5))
    (e6 : (Comp.emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩ : CM Map Nat) g5 = some (x, g')) :
    BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 x) := by
  have Q := B.quietM hq
  have q2 := hq.2
  have l4 := monoTryLoop_bo fail hd _ _ e4
  have l3 := monoTryLoop_bo fail tl _ _ e3
  have h5 := (emit_lab e5).2; have h6 := (emit_lab e6).2
  have b6 : g'.bo = g4.bo + 2 := by rw [h6, h5]; simp only [emitted_bo]
  obtain ⟨M3, J3⟩ := iht Q.1 (fun n l u => hc n (by omega) u) (Q.2 _ _ Jo) (Q.2 _ _ Jf) e3 (by omega)
  obtain ⟨M4, J4⟩ := ihh M3.1 (fun n l u => hc n (by omega) u) J3 (M3.2 _ _ (Q.2 _ _ Jf)) e4
    (by omega)
  have Jf4 := M4.2 _ _ (M3.2 _ _ (Q.2 _ _ Jf))
  obtain ⟨M5, J5, b5⟩ := M4.1.emitB0 e5 (hc g4.bo (by omega) (by omega)) rfl
    (fun j hj => by rw [finJumps_hop _ hj]; exact ⟨J4, rfl⟩)
  obtain ⟨M6, J6, -⟩ := M5.1.emitB0 e6 (hc g5.bo (by omega) (by omega)) rfl
    (fun j hj => by
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨J5, rfl⟩
      · exact ⟨M5.2 _ _ Jf4, rfl⟩)
  exact ⟨Q.trans (M3.trans (M4.trans (M5.trans M6))), J6⟩

/-- **`+mono-try-call`'s loop in a segment of `cap` `c`** (every label it makes below `hi`): its
blocks jump to `o`, `fail` and each other; the jump into the block it returns is `BEx`. -/
theorem bst_monoTryLoop (fail c hi : Nat) : ∀ (ned : Need) (r o : Nat) {g g' : Comp.Gen Map} {x : Nat},
    BSt g0 ρ0 cap R g → (∀ n, g.bo ≤ n → n < hi → cap n = c) → BEx g0 ρ0 cap c g (jmp0 o) → BEx g0 ρ0 cap c g (jmp0 fail) →
    (monoTryLoop fail ned r o : CM Map Nat) g = some (x, g') → g'.bo ≤ hi →
    BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 x) := by
  intro ned
  induction ned with
  | none =>
    intro r o g g' x B hc Jo Jf e hhi
    simp only [monoTryLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨BMove.refl B, Jo⟩
  | this rn =>
    intro r o g g' x B hc Jo Jf e hhi
    simp only [monoTryLoop] at e
    split at e
    · cases e
    · have hb := (emit_lab e).2
      obtain ⟨M', J', -⟩ := B.emitB0 e (hc g.bo (Nat.le_refl _) (by rw [hb] at hhi; exact hhi)) rfl
        (fun j hj => by rw [finJumps_hop _ hj]; exact ⟨Jo, rfl⟩)
      exact ⟨M', J'⟩
  | pair hd tl ihh iht =>
    intro r o g g' x B hc Jo Jf e hhi
    simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    obtain ⟨os, g5, e5, e6⟩ := bind_some e
    rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
    obtain ⟨-, rfl⟩ := e1; obtain ⟨-, rfl⟩ := e2
    exact monoTryStep fail c hi B ((quiet_re _).trans (quiet_re _)) hc Jo Jf hhi (ihh rh ot) (iht rt o) e3 e4 e5 e6
  | both rn hd tl ihh iht =>
    intro r o g g' x B hc Jo Jf e hhi
    simp only [monoTryLoop] at e
    obtain ⟨rt, g1, e1, e⟩ := bind_some e
    obtain ⟨rh, g2, e2, e⟩ := bind_some e
    obtain ⟨ot, g3, e3, e⟩ := bind_some e
    obtain ⟨oh, g4, e4, e⟩ := bind_some e
    by_cases hr : r = rn
    · rw [if_pos hr] at e; cases e
    rw [if_neg hr] at e
    obtain ⟨os, g5, e5, e6⟩ := bind_some e
    rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
    obtain ⟨-, rfl⟩ := e1; obtain ⟨-, rfl⟩ := e2
    exact monoTryStep fail c hi B ((quiet_re _).trans (quiet_re _)) hc Jo Jf hhi (ihh rh ot) (iht rt o) e3 e4 e5 e6

#check @rg_batch
#check @arTwo_put
#check @BSt
#check @BSt.start
#check @BSt.rg
#check @BSt.same
#check @BSt.emit
#check @BSt.emir
#check @BSt.quiet
#check @BEx
#check @BSt.emitB
#check @BSt.emitB0
#check @BEx.mono
#check @monoTryLoop_bo
#check @bst_monoTryLoop
#check @monoTryStep
#check @BMove
#print axioms rg_batch
#print axioms BSt.rg
#print axioms BSt.emit
#print axioms BSt.emir

end Raw
end SkaModel
end Formalization
