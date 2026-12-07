import lemmas.Ska.RunTotalSoft
import lemmas.Ska.SccLoopSoftFin
import lemmas.Ska.ShapeColKept
import lemmas.Ska.CompCoerce
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.SccLoopRanked
import lemmas.Ska.SoftRunArgs

/-!
# `+coerce-lazy` of the finish returns (track W13, aim 2)

`finishLFCS2` runs `+coerce-lazy` (`coerceLazyLS`) with the allocated need `nedF` (the answer of
`+need-ord-alloc-regs` at the collapse's `ord`) as the source, at every node of the run's lazy need.
At a node with the sure need `s`, it keeps the looks `coerceLok s.lok less nedF`, makes the target
`tgt` by `+sure-require-look`, and runs `sure-loop` (`sureLoopS`) from `nedF` to `tgt`.

* `CovOrd fb u src tgt`: the shapes `sure-loop` accepts (no `%none` source under a target, no
  `%pair` source under a `%this` or `%both` target, unless a register above holds the noun: `u`, and
  `fb` for the registers of the `%both`s of the source, track L2).  `covOrd_of_ordLe`: the climb
  order gives `CovOrd false false`, but it is weaker: a `%both` source covers a `%this` target
  (executed: `checks/Ska/FinCoverCheck.lean`, 2 of the 2250 nodes of the corpus have it, so the
  collapse fact is `CovOrd`, NOT `OrdLe`).  `CovOrd.mono`: more registers above, more covered.
* **`sureLoopS_ret`**: `sure-loop` returns from a covering source (`CovOrd true`, `.up` the register
  above) whose registers are not the target's, all below the counter, at a block that is there.
* `coerceLok_some`: the looks are kept where no look is at axis `0` (`LokOK`).
* `CovNode`: the collapse fact at one node: every target `+sure-require-look` makes of the node is
  covered (`CovOrd true false`: a part the collapse leaves out under a `%both` is read from the
  `%both`'s register).  It is a hypothesis here: a model fact of `+shape-collapse` against the
  nodes (`l2i`), EXECUTED at every node of the 501 `%done` runs of the registered corpus.
* **`coerceLazyLS_ret`**: `+coerce-lazy` returns at every node with `FinNode` (its block there, no
  look at `0`, its registers below `lo`, `CovNode`), the source's registers in `[lo, g0.re)`.
* **`coerceFin_ret`**: at the finish, every fact but `CovNode` is a theorem: the blocks and the
  registers of the lazy need from the run's `Post` (`runLCS2_ret`, `NOK`, `lok_nodes`), the
  allocated registers above the run's (`needOrdAllocRegs_ge`).

Track W14: `CovNode` was FALSE in general (a compiler crash, guard `W14` of
`checks/Ska/FinCoverCheck.lean`).  Track L2: after the author's patch of `+coerce-lazy` (`sure-loop`
carries `.up`, the nearest whole register above, and reads a part the collapse left out from it)
`CovNode` is the cover with that fallback, and it holds at W14's witness (the same guard).  `+coerce-soft` returns (`coerceSoftM_ret`: `softConsM_ret` on a
sock that is not `%void`, the walk's `req` entries `coerceSoftW_req`, the fold `monoTryFold_ret`);
`finPes_of` (both ends, track W15: `+to-straight` at the entry or at `+coerce-soft`'s first block) and **`finishLFCS2_of`** (the
finish from `CovNode`, `+soft-done`'s answer and the end's answer).

Track W15: `noInto_emitted` (now in `RunTotal.lean`; the cases of `monoTryLoop_into` folded into
`monoTryLoop_ret`, which now gives both conclusions); `monoTryFold_ret` and `coerceSoftM_ret` also say
that their answer is led to by no block where their start was not; **`finPes_of`** (both ends of
the finish, one lemma over `pes`) at a state with `BG`, `GX`, the entry there and `NoInto`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The shapes `sure-loop` accepts -/

/-- **What `sure-loop` accepts of a (source, target) pair of shapes.**  `fb`: a part may be read
from the register of a `%both` above it (`sure-loop` since the author's patch of `+coerce-lazy`,
`fb = true`; `+coerce-soft` has no such fallback, `fb = false`); `u`: such a register is above
(`.up` of `sure-loop`).  A `%none` source covers a `%none` target, and any target under a
register; a `%this` source any; a `%pair` source a `%none`, a `%pair` pointwise, and any target
under a register; a `%both` source a `%none`, a `%this`, or a cell pointwise, its own register
above its parts when `fb`.  At `fb = u = false` these are the shapes of the old `sure-loop`. -/
def CovOrd (fb u : Bool) : NeedOrd → NeedOrd → Prop
  | NeedOrd.none, t => match u with
    | false => t = NeedOrd.none
    | true => True
  | NeedOrd.this, _ => True
  | NeedOrd.pair _ _, NeedOrd.none => True
  | NeedOrd.pair p q, NeedOrd.pair a b => CovOrd fb u p a ∧ CovOrd fb u q b
  | NeedOrd.pair _ _, _ => u = true
  | NeedOrd.both _ _, NeedOrd.none => True
  | NeedOrd.both _ _, NeedOrd.this => True
  | NeedOrd.both p q, NeedOrd.pair a b => CovOrd fb fb p a ∧ CovOrd fb fb q b
  | NeedOrd.both p q, NeedOrd.both a b => CovOrd fb fb p a ∧ CovOrd fb fb q b

/-- **The climb order gives the cover** (the converse fails at a `%both` source over a `%this`
target). -/
theorem covOrd_of_ordLe : ∀ {s t : NeedOrd}, OrdLe t s → CovOrd false false s t
  | NeedOrd.none, _, h => ordLe_none h
  | NeedOrd.this, _, _ => trivial
  | NeedOrd.pair _ _, NeedOrd.none, _ => trivial
  | NeedOrd.pair _ _, NeedOrd.this, h => by simp [OrdLe] at h
  | NeedOrd.pair _ _, NeedOrd.pair _ _, h => ⟨covOrd_of_ordLe h.1, covOrd_of_ordLe h.2⟩
  | NeedOrd.pair _ _, NeedOrd.both _ _, h => by simp [OrdLe] at h
  | NeedOrd.both _ _, NeedOrd.none, _ => trivial
  | NeedOrd.both _ _, NeedOrd.this, _ => trivial
  | NeedOrd.both _ _, NeedOrd.pair _ _, h => ⟨covOrd_of_ordLe h.1, covOrd_of_ordLe h.2⟩
  | NeedOrd.both _ _, NeedOrd.both _ _, h => ⟨covOrd_of_ordLe h.1, covOrd_of_ordLe h.2⟩

/-- The cover is monotone in both flags. -/
theorem CovOrd.mono {fb fb' : Bool} (hf : fb = true → fb' = true) :
    ∀ (s t : NeedOrd) {u u' : Bool}, (u = true → u' = true) → CovOrd fb u s t → CovOrd fb' u' s t := by
  intro s
  induction s with
  | none =>
    intro t u u' hu h
    cases u <;> cases u'
    · exact h
    · trivial
    · exact absurd (hu rfl) (by decide)
    · trivial
  | this => intro _ _ _ _ _; trivial
  | pair p q ihp ihq =>
    intro t u u' hu h
    cases t with
    | none => trivial
    | pair a b => exact ⟨ihp a hu h.1, ihq b hu h.2⟩
    | this => exact hu h
    | both _ _ => exact hu h
  | both p q ihp ihq =>
    intro t u u' hu h
    cases t with
    | none => trivial
    | this => trivial
    | pair a b => exact ⟨ihp a hf h.1, ihq b hf h.2⟩
    | both a b => exact ⟨ihp a hf h.1, ihq b hf h.2⟩

/-! ## `sure-loop` returns -/

theorem upDown_isSome (up : Option (Nat × Nat)) (i : Nat) : (upDown up i).isSome = up.isSome := by
  cases up <;> rfl

/-- `.up` one level down keeps its register. -/
theorem upDown_reg {up : Option (Nat × Nat)} {i r a : Nat} (h : upDown up i = some (r, a)) :
    ∃ a', up = some (r, a') := by
  cases up with
  | none => cases h
  | some u =>
    obtain ⟨r0, a0⟩ := u
    simp only [upDown, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨a0, by rw [h.1]⟩

/-- **`sure-loop` at a `%none` part returns** on a `%none` target, or under the register of
`.up` (below the counter, not the target's). -/
theorem sureNoneS_ret (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) (s : GenSf Map)
    (hc : tgt = Need.none ∨ up.isSome = true) (hu : ∀ r a, up = some (r, a) → r < s.g.re ∧ ¬ NMem tgt r)
    (ht : NB s.g.re tgt) (hb : HasB s.g o) :
    Ret (sureNoneS o up tgt) s fun _ s' => Up s.g s'.g := by
  unfold sureNoneS
  by_cases e : tgt = Need.none
  · rw [if_pos e]; exact Ret.pure (Up.refl _)
  rw [if_neg e]
  match up, hc, hu with
  | Option.none, hc, _ => simp [e] at hc
  | some (r, a), _, hu =>
    obtain ⟨lr, nr⟩ := hu r a rfl
    dsimp only
    apply ret_withSoft
    by_cases hsf : s.isSoft o = true
    · rw [if_pos hsf]
      exact (softAsk_ret hsf).mono fun _ s' h => by rw [h.1]; exact Up.refl _
    · rw [if_neg hsf]
      refine liftRet_liftS.q (Q := fun _ g' => Up s.g g') ?_
      unfold kernNeed
      refine Ret.bind (kernLoop_ret (fromPath tgt a) r [] s.g (fun e => nr (nmem_fromPath tgt a r e))
        (fun y hy => ht y (nmem_fromPath tgt a y hy)) lr) fun ops g1 h1 => ?_
      exact (addOps_ret ((OnlyRe.up h1).blocks _ hb) ops).mono fun _ g2 h2 => (OnlyRe.up h1).trans h2.1

/-- **`sure-loop` returns** from a source that covers the target (`CovOrd true`: a part the source
leaves out is read from the register of `.up`), whose registers are not the target's, both below
the counter, `.up`'s register too, at a block that is there; the `Gen` part grows (`Up`). -/
theorem sureLoopS_ret (o : Nat) : ∀ (up : Option (Nat × Nat)) (src tgt : Need) (s : GenSf Map),
    CovOrd true up.isSome (needToOrd src) (needToOrd tgt) →
    (∀ r, NMem src r → ¬ NMem tgt r) → NB s.g.re src → NB s.g.re tgt → HasB s.g o →
    (∀ r a, up = some (r, a) → r < s.g.re ∧ ¬ NMem tgt r) →
    Ret (sureLoopS o up src tgt) s fun _ s' => Up s.g s'.g := by
  intro up src
  induction src generalizing up with
  | none =>
    intro tgt s hc _ _ ht hb hu
    unfold sureLoopS
    refine sureNoneS_ret o up tgt s ?_ hu ht hb
    cases e : up.isSome
    · rw [e] at hc; left; cases tgt <;> simp_all [CovOrd, needToOrd]
    · exact Or.inr rfl
  | this r =>
    intro tgt s _ hd hs ht hb _
    unfold sureLoopS
    apply ret_withSoft
    by_cases hsf : s.isSoft o = true
    · rw [if_pos hsf]
      exact (softAsk_ret hsf).mono fun _ s' h => by rw [h.1]; exact Up.refl _
    · rw [if_neg hsf]
      refine liftRet_liftS.q (Q := fun _ g' => Up s.g g') ?_
      unfold kernNeed
      refine Ret.bind (kernLoop_ret tgt r [] s.g (hd r rfl) ht (hs r rfl)) fun ops g1 h1 => ?_
      exact (addOps_ret ((OnlyRe.up h1).blocks _ hb) ops).mono fun _ g2 h2 => (OnlyRe.up h1).trans h2.1
  | pair p q ihp ihq =>
    intro tgt s hc hd hs ht hb hu
    have hu' : ∀ i r a, upDown up i = some (r, a) → r < s.g.re ∧ ¬ NMem tgt r := fun i r a e => by
      obtain ⟨a', e'⟩ := upDown_reg e; exact hu r a' e'
    cases tgt with
    | none => unfold sureLoopS; exact Ret.pure (Up.refl _)
    | this d => unfold sureLoopS; exact sureNoneS_ret o up _ s (Or.inr hc) hu ht hb
    | both d a b => unfold sureLoopS; exact sureNoneS_ret o up _ s (Or.inr hc) hu ht hb
    | pair a b =>
      unfold sureLoopS
      simp only [needToOrd, CovOrd] at hc
      refine Ret.bind (ihp (upDown up 2) a s (by rw [upDown_isSome]; exact hc.1)
        (fun x hx hx' => hd x (Or.inl hx) (Or.inl hx'))
        (fun x hx => hs x (Or.inl hx)) (fun x hx => ht x (Or.inl hx)) hb
        (fun r a' e => ⟨(hu' 2 r a' e).1, fun h => (hu' 2 r a' e).2 (Or.inl h)⟩)) fun _ s1 h1 => ?_
      exact (ihq (upDown up 3) b s1 (by rw [upDown_isSome]; exact hc.2)
        (fun x hx hx' => hd x (Or.inr hx) (Or.inr hx'))
        (fun x hx => Nat.lt_of_lt_of_le (hs x (Or.inr hx)) h1.re)
        (fun x hx => Nat.lt_of_lt_of_le (ht x (Or.inr hx)) h1.re) (h1.blocks _ hb)
        (fun r a' e => ⟨Nat.lt_of_lt_of_le (hu' 3 r a' e).1 h1.re, fun h => (hu' 3 r a' e).2 (Or.inr h)⟩)).mono
        fun _ s2 h2 => h1.trans h2
  | both r p q ihp ihq =>
    intro tgt s hc hd hs ht hb _
    have lr := hs r (Or.inl rfl)
    have nr := hd r (Or.inl rfl)
    cases tgt with
    | none => unfold sureLoopS; exact Ret.pure (Up.refl _)
    | this d =>
      simp only [sureLoopS]
      rw [if_neg (fun e => hd r (Or.inl rfl) (by simp [NMem, e]))]
      exact liftRet_liftS.q (Q := fun _ g' => Up s.g g') ((addOps_ret hb _).mono fun _ _ h => h.1)
    | pair a b =>
      unfold sureLoopS
      simp only [needToOrd, CovOrd] at hc
      refine Ret.bind (ihp (some (r, 2)) a s hc.1 (fun x hx hx' => hd x (Or.inr (Or.inl hx)) (Or.inl hx'))
        (fun x hx => hs x (Or.inr (Or.inl hx))) (fun x hx => ht x (Or.inl hx)) hb
        (fun r' a' e => by cases e; exact ⟨lr, fun h => nr (Or.inl h)⟩)) fun _ s1 h1 => ?_
      exact (ihq (some (r, 3)) b s1 hc.2 (fun x hx hx' => hd x (Or.inr (Or.inr hx)) (Or.inr hx'))
        (fun x hx => Nat.lt_of_lt_of_le (hs x (Or.inr (Or.inr hx))) h1.re)
        (fun x hx => Nat.lt_of_lt_of_le (ht x (Or.inr hx)) h1.re) (h1.blocks _ hb)
        (fun r' a' e => by cases e; exact ⟨Nat.lt_of_lt_of_le lr h1.re, fun h => nr (Or.inr h)⟩)).mono
        fun _ s2 h2 => h1.trans h2
    | both d a b =>
      simp only [sureLoopS]
      simp only [needToOrd, CovOrd] at hc
      rw [if_neg (fun (e : r = d) => hd r (Or.inl rfl) (Or.inl e))]
      refine Ret.bind (liftRet_liftS.q (Q := fun _ g' => Up s.g g') ((addOps_ret hb _).mono fun _ _ h => h.1))
        fun _ s0 h0 => ?_
      refine Ret.bind (ihp (some (r, 2)) a s0 hc.1 (fun x hx hx' => hd x (Or.inr (Or.inl hx)) (Or.inr (Or.inl hx')))
        (fun x hx => Nat.lt_of_lt_of_le (hs x (Or.inr (Or.inl hx))) h0.re)
        (fun x hx => Nat.lt_of_lt_of_le (ht x (Or.inr (Or.inl hx))) h0.re) (h0.blocks _ hb)
        (fun r' a' e => by cases e; exact ⟨Nat.lt_of_lt_of_le lr h0.re, fun h => nr (Or.inr (Or.inl h))⟩))
        fun _ s1 h1 => ?_
      exact (ihq (some (r, 3)) b s1 hc.2 (fun x hx hx' => hd x (Or.inr (Or.inr hx)) (Or.inr (Or.inr hx')))
        (fun x hx => Nat.lt_of_lt_of_le (hs x (Or.inr (Or.inr hx))) (Nat.le_trans h0.re h1.re))
        (fun x hx => Nat.lt_of_lt_of_le (ht x (Or.inr (Or.inr hx))) (Nat.le_trans h0.re h1.re))
        (h1.blocks _ (h0.blocks _ hb))
        (fun r' a' e => by
          cases e; exact ⟨Nat.lt_of_lt_of_le lr (Nat.le_trans h0.re h1.re), fun h => nr (Or.inr (Or.inr h))⟩)).mono
        fun _ s2 h2 => (h0.trans h1).trans h2

/-! ## The looks `+coerce-lazy` keeps -/

theorem coerceFold_some (less : Cape) (ned : Need) : ∀ (xs : List Nat) (s0 : S), (∀ y ∈ xs, y ≠ 0) →
    ∃ l, xs.foldl (coerceStep less ned) (some s0) = some l
  | [], s0, _ => ⟨s0, rfl⟩
  | x :: xs, s0, h => by
    rw [List.foldl_cons]
    have hx : x ≠ 0 := h x List.mem_cons_self
    have e : ∃ s1, coerceStep less ned (some s0) x = some s1 := by
      unfold coerceStep
      simp only [axeInLessCape, if_neg hx, Option.bind_some]
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
    obtain ⟨s1, e⟩ := e
    rw [e]
    exact coerceFold_some less ned xs s1 fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **The looks of `+coerce-lazy` are kept** where no look is at axis `0`; they are looks of the
sure need. -/
theorem coerceLok_some {s : Sure S} (hl : LokOK s) (less : Cape) (ned : Need) :
    ∃ l, coerceLok s.lok less ned = some l ∧ LokOK (⟨s.ned, l⟩ : Sure S) := by
  obtain ⟨l, e⟩ := coerceFold_some less ned (HoonSet.toList s.lok) (HoonSet.empty : S) hl
  refine ⟨l, by rw [coerceLok_eq]; exact e, fun y hy => ?_⟩
  rcases (coerceFold_spec (S := S) less ned _ _ l e).1 y hy with h | h
  · exact absurd h (HoonSet.mem_empty y)
  · exact hl y h

/-! ## `+coerce-lazy` returns -/

/-- **The collapse fact at one node** (a hypothesis; EXECUTED, `checks/Ska/FinCoverCheck.lean`):
every target `+sure-require-look` makes of the node's sure need, with the looks `+coerce-lazy`
keeps, is covered by the source `ned` (`CovOrd true false`).  Where `+inter2-orig` caps one fork's
MSG to `%this` (`msgCap`) and joins it (`+uni-need-ord`) with another fork's uncapped cell, the join
is a `%both` whose part may be `%none` under a node's need (track W14, guard `W14` there): the
compiler crashed there in `sure-loop` before the author's patch; since it the part is read from the
register of the `%both` (`fb = true`), and the guard holds at the witness too. -/
def CovNode (Map : Type → Type) [HoonMap Map] (ned : Need) (less : Cape) (s : Sure S) : Prop :=
  ∀ (lok' : S) (g : Gen Map) (tgt : Need) (g' : Gen Map), coerceLok s.lok less ned = some lok' →
    (sureRequireLook (⟨s.ned, lok'⟩ : Sure S) : CM Map Need) g = some (tgt, g') →
    CovOrd true false (needToOrd ned) (needToOrd tgt)

/-- **What `+coerce-lazy` asks at a node** at `o` with the sure need `s`, from the start `g0`: the
block is there, no look at `0`, the registers below `lo`, the collapse fact. -/
def FinNode (g0 : Gen Map) (lo : Nat) (ned : Need) (less : Cape) (o : Nat) (s : Sure S) : Prop :=
  HasB g0 o ∧ LokOK s ∧ NB lo s.ned ∧ CovNode Map ned less s

section Coerce
variable {g0 : Gen Map} {lo : Nat} {ned : Need} {less : Cape}
  (hlo : ∀ r, NMem ned r → lo ≤ r) (hhi : NB g0.re ned) (hle : lo ≤ g0.re)
include hlo hhi hle

/-- **`+coerce-lazy` returns at one node.** -/
theorem coerceLazyS_ret (o : Nat) (laz : Sure S) (s : GenSf Map) (hn : FinNode g0 lo ned less o laz)
    (hu : Up g0 s.g) : Ret (coerceLazyS ned o laz less) s fun _ s' => Up g0 s'.g := by
  obtain ⟨hb, hl, hnb, hcov⟩ := hn
  obtain ⟨lok', e1, hl'⟩ := coerceLok_some hl less ned
  unfold coerceLazyS
  refine Ret.bind (Q := fun x s1 => x = lok' ∧ s1 = s) ⟨lok', s, by simp [liftS, e1], rfl, rfl⟩ fun x s1 h1 => ?_
  obtain ⟨hx, hs⟩ := h1
  rw [hx, hs]
  refine Ret.bind (liftRet_liftS.q (Ret.spec (sureRequireLook_ret hl' s.g)
    (P := fun tgt g' => CovOrd true false (needToOrd ned) (needToOrd tgt)) fun tgt g' e => hcov lok' s.g tgt g' e1 e))
    fun tgt s2 h2 => ?_
  obtain ⟨⟨o2, hm0⟩, hc⟩ := h2
  have hm : ∀ r, NMem tgt r → NMem laz.ned r ∨ (s.g.re ≤ r ∧ r < s2.g.re) := hm0
  have u2 : Up g0 s2.g := hu.trans (OnlyRe.up o2)
  have l0 : g0.re ≤ s.g.re := hu.re
  have l2 : s.g.re ≤ s2.g.re := o2.le
  refine (sureLoopS_ret o Option.none ned tgt s2 hc (fun r hr hr' => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (u2.blocks _ hb) nofun).mono fun _ s3 h3 => u2.trans h3
  · have a := hlo r hr
    have b := hhi r hr
    rcases hm r hr' with h | h
    · have := hnb r h; omega
    · omega
  · have := hhi x hx; omega
  · rcases hm x hx with h | h
    · have := hnb x h; omega
    · omega

mutual
/-- **`+coerce-lazy` returns** at every node with `FinNode`, keeping `Up` from the start. -/
theorem coerceLazyLS_ret : ∀ (o : Nat) (l : Lazy S) (s : GenSf Map), Nodes (FinNode g0 lo ned less) o l →
    Up g0 s.g → Ret (coerceLazyLS ned less o l) s fun _ s' => Up g0 s'.g
  | o, mk sr f b, s, hn, hu => by
    unfold coerceLazyLS
    refine Ret.bind (coerceLazyS_ret hlo hhi hle o sr s hn.1 hu) fun _ s1 h1 => ?_
    split
    · exact Ret.pure h1
    · refine Ret.bind (coerceBondsS_ret b s1 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inl he)) h1) fun _ s2 h2 => ?_
      exact coerceForksS_ret f s2 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inr he)) h2

theorem coerceBondsS_ret : ∀ (bd : List (Nat × Lazy S)) (s : GenSf Map),
    (∀ e ∈ bondEntries bd, FinNode g0 lo ned less e.1 e.2.sure) → Up g0 s.g →
    Ret (coerceBondsS ned less bd) s fun _ s' => Up g0 s'.g
  | [], s, _, hu => by unfold coerceBondsS; exact Ret.pure hu
  | (o, l) :: rest, s, hn, hu => by
    unfold coerceBondsS
    have hl : Nodes (FinNode g0 lo ned less) o l :=
      ⟨hn (o, l) (by simp [bondEntries]), fun e he => hn e (by simp [bondEntries, he])⟩
    refine Ret.bind (coerceLazyLS_ret o l s hl hu) fun _ s1 h1 => ?_
    exact coerceBondsS_ret rest s1 (fun e he => hn e (by simp [bondEntries, he])) h1

theorem coerceForksS_ret : ∀ (fk : List (ForkE S)) (s : GenSf Map),
    (∀ e ∈ forkEntries fk, FinNode g0 lo ned less e.1 e.2.sure) → Up g0 s.g →
    Ret (coerceForksS ned less fk) s fun _ s' => Up g0 s'.g
  | [], s, _, hu => by unfold coerceForksS; exact Ret.pure hu
  | ((oy, y), (on, n)) :: rest, s, hn, hu => by
    unfold coerceForksS
    have hy : Nodes (FinNode g0 lo ned less) oy y :=
      ⟨hn (oy, y) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    have hnn : Nodes (FinNode g0 lo ned less) on n :=
      ⟨hn (on, n) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    refine Ret.bind (coerceLazyLS_ret oy y s hy hu) fun _ s1 h1 => ?_
    refine Ret.bind (coerceLazyLS_ret on n s1 hnn h1) fun _ s2 h2 => ?_
    exact coerceForksS_ret rest s2 (fun e he => hn e (by simp [forkEntries, he])) h2
end

end Coerce

/-! ## At the finish -/

/-- **The registers `+need-ord-alloc-regs` makes are new** (every answer, no `OrdAlloc` asked): only
`re` grows, and every register of the need is at least the counter it starts at and below the one it
ends at. -/
theorem needOrdAllocRegs_ge : ∀ (ord : NeedOrd) (g : Gen Map) (ned : Need) (g' : Gen Map),
    (needOrdAllocRegs ord : CM Map Need) g = some (ned, g') → OnlyRe g g' ∧ ∀ r, NMem ned r → g.re ≤ r ∧ r < g'.re := by
  intro ord
  induction ord with
  | none =>
    intro g ned g' e
    simp only [needOrdAllocRegs, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨OnlyRe.refl _, fun r hr => by simp [NMem] at hr⟩
  | this =>
    intro g ned g' e
    simp only [needOrdAllocRegs] at e
    obtain ⟨r, g1, e1, e2⟩ := bind_some e
    obtain ⟨r', g1', e1', rfl, rfl⟩ := ret_re g
    rw [e1'] at e1
    cases e1
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact ⟨OnlyRe.succ g, fun x hx => by simp [NMem] at hx; subst hx; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  | pair p q ihp ihq =>
    intro g ned g' e
    simp only [needOrdAllocRegs] at e
    obtain ⟨h, g1, e1, e2⟩ := bind_some e
    obtain ⟨t, g2, e3, e4⟩ := bind_some e2
    obtain ⟨o1, m1⟩ := ihp g h g1 e1
    obtain ⟨o2, m2⟩ := ihq g1 t g2 e3
    have l1 := o1.le
    have l2 := o2.le
    split at e4
    · cases e4
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e4
      obtain ⟨rfl, rfl⟩ := e4
      refine ⟨o1.trans o2, fun x hx => ?_⟩
      rcases hx with hx | hx
      · have := m1 x hx; omega
      · have := m2 x hx; omega
  | both p q ihp ihq =>
    intro g ned g' e
    simp only [needOrdAllocRegs] at e
    obtain ⟨r, g0, e0, e1'⟩ := bind_some e
    obtain ⟨r', g0', e0', rfl, rfl⟩ := ret_re g
    rw [e0'] at e0
    cases e0
    obtain ⟨h, g1, e1, e2⟩ := bind_some e1'
    obtain ⟨t, g2, e3, e4⟩ := bind_some e2
    obtain ⟨o1, m1⟩ := ihp _ h g1 e1
    obtain ⟨o2, m2⟩ := ihq g1 t g2 e3
    have l1 := o1.le
    have l2 := o2.le
    simp only at l1 m1
    split at e4
    · cases e4
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e4
      obtain ⟨rfl, rfl⟩ := e4
      refine ⟨((OnlyRe.succ g).trans o1).trans o2, fun x hx => ?_⟩
      rcases hx with hx | hx | hx
      · omega
      · have := m1 x hx; omega
      · have := m2 x hx; omega

/-- **`+coerce-lazy` of the finish returns** (`finishLFCS2`, the step after `+need-ord-alloc-regs`):
from the `Post` of the run (`runLCS2_ret`: the blocks of the jump and of the lazy entries are there,
no look at `0`, the registers below the counter) and the collapse fact at every node (`CovNode`),
the only hypothesis that is not a theorem. -/
theorem coerceFin_ret {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map}
    (hr : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    {ord : NeedOrd} {nedF : Need} {g2 : Gen Map} (ha : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (less : Cape) (hcov : Nodes (fun _ s => CovNode Map nedF less s) 0 nex.laz) :
    ∃ u g3, coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3) ∧ Up g2 g3.g := by
  obtain ⟨x, g1', e, π', -, -, hn, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hT (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below trivial (softHeads_ofGen gen0)
  rw [hr] at e
  cases e
  obtain ⟨hnod, hent⟩ := lok_nodes hn.laz
  obtain ⟨o12, hge⟩ := needOrdAllocRegs_ge ord g1.g nedF g2 ha
  have u12 : Up g1.g g2 := OnlyRe.up o12
  have hN : Nodes (FinNode g2 g1.g.re nedF less) nex.th.there nex.laz :=
    ⟨⟨u12.blocks _ hn.th, hnod.1.1, hnod.1.2, hcov.1⟩, fun e he =>
      ⟨u12.blocks _ (hent e he).1, (hnod.2 e he).1, (hnod.2 e he).2, hcov.2 e he⟩⟩
  obtain ⟨u, g3, e3, h3⟩ := coerceLazyLS_ret (g0 := g2) (lo := g1.g.re) (ned := nedF) (less := less)
    (fun r hr => (hge r hr).1) (fun r hr => (hge r hr).2) o12.le nex.th.there nex.laz ⟨g2, g1.soft⟩ hN (Up.refl _)
  exact ⟨u, g3, e3, h3⟩

/-! ## `+add-ops` of the baked immediates at the jump's block (aim 3) -/

theorem hasB_fr {T : Nat → Prop} {g g' : Gen Map} (F : Raw.Fr T g g') {k : Nat} (h : HasB g k) : HasB g' k := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨b', e', -⟩ := F.par k b e
  unfold HasB; rw [e']; rfl

/-- **`+add-ops` at the jump's block returns** after `+soft-done` (`finishLFCS2`): the block of the
run's jump is there (`runLCS2_ret`, `NOK`), and `+need-ord-alloc-regs`, `+coerce-lazy` (quiet) and
`+soft-done` (`SoftDoneSt`: a frame, which keeps every block) keep it. -/
theorem addOpsFin_ret {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map SoftCall → List (Nat × SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm)
    (hS : Raw.SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map} {g3' : Gen Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3))
    (h4 : softDone softEmit tapS g3 = some g3') (ops : List Pole) :
    ∃ g4, (addOps nex.th.there ops : CM Map Unit) g3' = some ((), g4) ∧ HasB g3' nex.th.there ∧ Up g3' g4 ∧
      g4.re = g3'.re := by
  obtain ⟨x, g1', e, π', -, -, hn, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hT (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  have P := Raw.runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 Raw.rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), Raw.softI_empty _,
      fun x hp => absurd hp (Raw.pl_empty x)⟩
  obtain ⟨R2, F2, -, -⟩ := Raw.rg_qm (T := fun _ => True) (Raw.kdl_qm_needOrd ord) P.rg h2
  obtain ⟨R3, F3⟩ := Raw.rg_quiet (T := fun _ => True) R2 ((Raw.qs_coerceLazyLS nedF less _ _).q _ _ _ h3)
  obtain ⟨-, F3'⟩ := hS nex g1 nedF g2 u g3 g3' h1 h2 h3 h4 R3
  have hb : HasB g3' nex.th.there := hasB_fr F3' (hasB_fr F3 (hasB_fr F2 hn.th))
  obtain ⟨⟨⟩, g4, e4, u4, r4⟩ := addOps_ret hb ops
  exact ⟨g4, e4, hb, u4, r4⟩

/-! ## `+coerce-soft` at the kept join (aim 3) -/

theorem covOrd_refl : ∀ a : NeedOrd, CovOrd false false a a
  | NeedOrd.none => rfl
  | NeedOrd.this => trivial
  | NeedOrd.pair p q => ⟨covOrd_refl p, covOrd_refl q⟩
  | NeedOrd.both h t => ⟨covOrd_refl h, covOrd_refl t⟩

/-- Every shape covers `%none`. -/
theorem covOrd_none : ∀ a : NeedOrd, CovOrd false false a NeedOrd.none
  | NeedOrd.none => rfl
  | NeedOrd.this => trivial
  | NeedOrd.pair _ _ => trivial
  | NeedOrd.both _ _ => trivial

/-- `+msg-need-ord` of `%this` with a cell is `%this` or a `%both`, which cover `%this`. -/
theorem msgOne_this_cov (d : NeedOrd) (c : Cape) : CovOrd false false (msgOne NeedOrd.this d c) NeedOrd.this := by
  unfold msgOne
  cases c with
  | cell lh lt =>
    simp only [decide_true, Bool.true_or, if_true]
    rcases msgCap_or (NeedOrd.both (msgNone (ordHed d) lh) (msgNone (ordTel d) lt)) with e | e <;> rw [e] <;> trivial
  | _ => trivial

/-- **The kept join covers the new shape** (`CovOrd`, what `+coerce-soft` asks; the climb order
`OrdLe new ..` FAILS: `msgOrd_falls`, a `%both` over a `%this`). -/
theorem kept_covers : ∀ (new old : NeedOrd) (less : Cape), Canon new → CovOrd false false (msgOrdKept new old less) new := by
  intro new
  induction new with
  | none => intro old less _; exact covOrd_none _
  | this =>
    intro old less _
    unfold msgOrdKept
    split
    · trivial
    · rename_i hne
      cases old with
      | none => simp [msgOrd]; trivial
      | this => trivial
      | pair p q => dsimp only; rw [msgOrd_this_l _ _ (by simp) (by simp)]; exact msgOne_this_cov _ _
      | both h t => dsimp only; rw [msgOrd_this_l _ _ (by simp) (by simp)]; exact msgOne_this_cov _ _
  | pair p q ihp ihq =>
    intro old less hc
    unfold msgOrdKept
    split
    · exact covOrd_refl _
    · rename_i hne
      cases old with
      | none =>
        dsimp only
        rw [msgOrd_none_r _ _ (by simp) (by simp)]
        cases less with
        | cell a b =>
          rw [msgOne_pair_none]
          rcases msgCap_or (Compiler.consOrd (msgNone p a) (msgNone q b)) with e | e <;> rw [e]
          · trivial
          · have hn : ¬ (msgNone p a = NeedOrd.none ∧ msgNone q b = NeedOrd.none) := by
              rintro ⟨e1, e2⟩
              exact hc.1 ⟨msgNone_eq_none p a hc.2.1 e1, msgNone_eq_none q b hc.2.2 e2⟩
            rw [consOrd_pair hn]
            exact ⟨covOrd_of_ordLe (msgNone_le p a hc.2.1), covOrd_of_ordLe (msgNone_le q b hc.2.2)⟩
        | _ => unfold msgOne; trivial
      | this => trivial
      | pair p' q' =>
        simp only
        have c1 := ihp p' (capeHed less) hc.2.1
        have c2 := ihq q' (capeTel less) hc.2.2
        have hn : ¬ (msgOrdKept p p' (capeHed less) = NeedOrd.none ∧
            msgOrdKept q q' (capeTel less) = NeedOrd.none) := by
          rintro ⟨e1, e2⟩
          rw [e1] at c1; rw [e2] at c2
          exact hc.1 ⟨c1, c2⟩
        rw [consOrd_pair hn]; exact ⟨c1, c2⟩
      | both h t => exact ⟨ihp h _ hc.2.1, ihq t _ hc.2.2⟩
  | both h t ihh iht =>
    intro old less hc
    unfold msgOrdKept
    split
    · exact covOrd_refl _
    · rename_i hne
      cases old with
      | none =>
        dsimp only
        rw [msgOrd_none_r _ _ (by simp) (by simp)]
        cases less with
        | cell a b =>
          rw [msgOne_both]
          rcases msgCap_or (NeedOrd.both (msgNone h a) (msgNone t b)) with e | e <;> rw [e]
          · trivial
          · exact ⟨covOrd_of_ordLe (msgNone_le h a hc.1), covOrd_of_ordLe (msgNone_le t b hc.2)⟩
        | _ => unfold msgOne; trivial
      | this => trivial
      | pair p q => exact ⟨ihh p _ hc.1, iht q _ hc.2⟩
      | both h' t' => exact ⟨ihh h' _ hc.1, iht t' _ hc.2⟩

/-- **The walk of `+coerce-soft` returns** at a pessimized shape `np` that covers the need's shape and
is in the author's normal form (`OrdAlloc`: no `%pair` / `%both` of two `[%none ~]`); only `re`
grows, and the need returned has the shape `np`. -/
theorem coerceSoftW_ret : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Gen Map),
    CovOrd false false np (needToOrd ned) → OrdAlloc np →
    Ret (coerceSoftW np ned req : CM Map (Need × List (Nat × Need))) g fun x g' => OnlyRe g g' ∧ needToOrd x.1 = np := by
  intro np
  induction np with
  | none =>
    intro ned req g hc _
    have hn : ned = Need.none := by cases ned <;> simp_all [CovOrd, needToOrd]
    subst hn
    unfold coerceSoftW
    rw [if_pos rfl]
    exact Ret.pure ⟨OnlyRe.refl g, rfl⟩
  | this =>
    intro ned req g _ _
    unfold coerceSoftW
    cases ned with
    | this r => exact Ret.pure ⟨OnlyRe.refl g, rfl⟩
    | none =>
      refine Ret.bind (ret_re g) fun r g1 e => ?_
      obtain ⟨rfl, rfl⟩ := e
      exact Ret.pure ⟨OnlyRe.succ g, rfl⟩
    | pair a b =>
      refine Ret.bind (ret_re g) fun r g1 e => ?_
      obtain ⟨rfl, rfl⟩ := e
      exact Ret.pure ⟨OnlyRe.succ g, rfl⟩
    | both x a b =>
      refine Ret.bind (ret_re g) fun r g1 e => ?_
      obtain ⟨rfl, rfl⟩ := e
      exact Ret.pure ⟨OnlyRe.succ g, rfl⟩
  | pair p q ihp ihq =>
    intro ned req g hc ha
    have go : ∀ (a b : Need) (g0 : Gen Map), OnlyRe g g0 → CovOrd false false p (needToOrd a) → CovOrd false false q (needToOrd b) →
        Ret (do
          let (hed, req1) ← coerceSoftW p a req
          let (tel, req2) ← coerceSoftW q b req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2) :
            CM Map (Need × List (Nat × Need))) g0 fun x g' => OnlyRe g g' ∧ needToOrd x.1 = NeedOrd.pair p q := by
      intro a b g0 o0 c1 c2
      refine Ret.bind (ihp a req g0 c1 ha.1) fun x1 g1 h1 => ?_
      obtain ⟨hed, req1⟩ := x1
      refine Ret.bind (ihq b req1 g1 c2 ha.2.1) fun x2 g2 h2 => ?_
      obtain ⟨tel, req2⟩ := x2
      have hn : ¬ (hed = Need.none ∧ tel = Need.none) := by
        rintro ⟨rfl, rfl⟩
        exact ha.2.2 ⟨h1.2.symm, h2.2.symm⟩
      simp only [if_neg hn]
      exact Ret.pure ⟨(o0.trans h1.1).trans h2.1, by simp only [needToOrd, h1.2, h2.2]⟩
    unfold coerceSoftW
    cases ned with
    | none => exact go _ _ g (OnlyRe.refl g) (covOrd_none _) (covOrd_none _)
    | pair a b => exact go _ _ g (OnlyRe.refl g) hc.1 hc.2
    | this _ => simp [CovOrd, needToOrd] at hc
    | both _ _ _ => simp [CovOrd, needToOrd] at hc
  | both p q ihp ihq =>
    intro ned req g hc ha
    have go : ∀ (r : Nat) (a b : Need) (g0 : Gen Map), OnlyRe g g0 → CovOrd false false p (needToOrd a) → CovOrd false false q (needToOrd b) →
        Ret (do
          let (hed, req1) ← coerceSoftW p a req
          let (tel, req2) ← coerceSoftW q b req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, req2) :
            CM Map (Need × List (Nat × Need))) g0 fun x g' => OnlyRe g g' ∧ needToOrd x.1 = NeedOrd.both p q := by
      intro r a b g0 o0 c1 c2
      refine Ret.bind (ihp a req g0 c1 ha.1) fun x1 g1 h1 => ?_
      obtain ⟨hed, req1⟩ := x1
      refine Ret.bind (ihq b req1 g1 c2 ha.2.1) fun x2 g2 h2 => ?_
      obtain ⟨tel, req2⟩ := x2
      have hn : ¬ (hed = Need.none ∧ tel = Need.none) := by
        rintro ⟨rfl, rfl⟩
        exact ha.2.2 ⟨h1.2.symm, h2.2.symm⟩
      simp only [if_neg hn]
      exact Ret.pure ⟨(o0.trans h1.1).trans h2.1, by simp only [needToOrd, h1.2, h2.2]⟩
    unfold coerceSoftW
    cases ned with
    | none =>
      refine Ret.bind (ret_re g) fun r g1 e => ?_
      obtain ⟨rfl, rfl⟩ := e
      exact go _ _ _ _ (OnlyRe.succ g) (covOrd_none _) (covOrd_none _)
    | this r => exact go r _ _ g (OnlyRe.refl g) (covOrd_none _) (covOrd_none _)
    | pair a b =>
      refine Ret.bind (ret_re g) fun r g1 e => ?_
      obtain ⟨rfl, rfl⟩ := e
      exact go _ _ _ _ (OnlyRe.succ g) hc.1 hc.2
    | both r a b => exact go r _ _ g (OnlyRe.refl g) hc.1 hc.2

/-- **The walk of `+coerce-soft` returns at the kept join** of the pessimized finish: the kept join
of a canonical new shape covers it (`kept_covers`); `OrdAlloc` of the join is asked (it is
`kept_alloc` of two `OrdAlloc` shapes, track W12). -/
theorem coerceSoftW_kept {ned : Need} (prev : NeedOrd) (less : Cape) (hc : Canon (needToOrd ned))
    (ha : OrdAlloc (msgOrdKept (needToOrd ned) prev less)) (g : Gen Map) :
    ∃ x g', (coerceSoftW (msgOrdKept (needToOrd ned) prev less) ned [] : CM Map (Need × List (Nat × Need))) g =
      some (x, g') ∧ OnlyRe g g' :=
  let ⟨x, g', e, o, _⟩ := coerceSoftW_ret _ ned [] g (kept_covers _ prev less hc) ha
  ⟨x, g', e, o⟩

/-- **The walk of `+coerce-soft` returns at the kept join of the finish** (`MemFinS2`'s pessimized
finish): the new shape is the bake's (`bakeNeed_ord`, in the author's normal form,
`ordAlloc_bakeNeedOrd`), so where the entry is `OrdAlloc` (`entInv_finalSt` of `entKeep_alloc`, track
W12) the join is (`kept_alloc`) and covers it (`kept_covers`). -/
theorem coerceSoftW_fin (nedF : Need) (k : Sock) {prev : NeedOrd} (hp : OrdAlloc prev) (less : Cape) (g : Gen Map) :
    ∃ x g', (coerceSoftW (msgOrdKept (needToOrd (bakeNeed nedF k).1) prev less) (bakeNeed nedF k).1 [] :
      CM Map (Need × List (Nat × Need))) g = some (x, g') ∧ OnlyRe g g' := by
  have ha : OrdAlloc (needToOrd (bakeNeed nedF k).1) := by
    rw [bakeNeed_ord]; exact SccLoop.ordAlloc_bakeNeedOrd _ _
  exact coerceSoftW_kept prev less (SccLoop.canon_of_ordAlloc ha) (SccLoop.kept_alloc _ _ less ha hp).1 g

/-! ## `+coerce-soft`: `+soft-cons` and the `req` fold (track W14, aim 2) -/

theorem soHed_ne_void {k : Sock} (h : k ≠ Sock.void) : So.hed k ≠ Sock.void := by
  cases k with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.hed, Sock.dunno]

theorem soTel_ne_void {k : Sock} (h : k ≠ Sock.void) : So.tel k ≠ Sock.void := by
  cases k with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.tel, Sock.dunno]

/-- **`+soft-cons` returns** on a sock that is not `%void` (`So.hed` / `So.tel` keep it so, so the
`%void` crash at a `[%none ~]` leaf is never reached): only the register counter grows. -/
theorem softConsM_ret (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock) (g : Gen Map),
    k ≠ Sock.void → Ret (softConsM tom ned axe k : CM Map (List Pole × Nat)) g fun _ g' => OnlyRe g g' := by
  intro ned
  induction ned with
  | none =>
    intro axe k g hk
    unfold softConsM
    split
    · exact Ret.pure (OnlyRe.refl g)
    · refine Ret.bind (ret_re g) fun r g1 e => ?_
      obtain ⟨rfl, rfl⟩ := e
      cases k with
      | void => exact absurd rfl hk
      | mk c d => exact Ret.pure (OnlyRe.succ g)
  | this r =>
    intro axe k g hk
    unfold softConsM
    split <;> exact Ret.pure (OnlyRe.refl g)
  | both r h t =>
    intro axe k g hk
    unfold softConsM
    split <;> exact Ret.pure (OnlyRe.refl g)
  | pair h t ihh iht =>
    intro axe k g hk
    unfold softConsM
    split
    · exact Ret.pure (OnlyRe.refl g)
    · refine Ret.bind (ihh _ _ g (soHed_ne_void hk)) fun x1 g1 h1 => ?_
      obtain ⟨oh, rh⟩ := x1
      refine Ret.bind (iht _ _ g1 (soTel_ne_void hk)) fun x2 g2 h2 => ?_
      obtain ⟨ot, rt⟩ := x2
      refine Ret.bind (ret_re g2) fun r g3 e => ?_
      obtain ⟨rfl, rfl⟩ := e
      exact Ret.pure ((h1.trans h2).trans (OnlyRe.succ g2))

/-- **The entries the walk of `+coerce-soft` adds to `req`** (every answer): only `re` grows, every
added register is at least the counter the walk starts at, and every added need's registers are the
entry need's. -/
theorem coerceSoftW_req : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Gen Map)
    (x : Need × List (Nat × Need)) (g' : Gen Map), (coerceSoftW np ned req : CM Map (Need × List (Nat × Need))) g =
      some (x, g') → OnlyRe g g' ∧ ∃ new, x.2 = new ++ req ∧ ∀ e ∈ new, g.re ≤ e.1 ∧ ∀ r, NMem e.2 r → NMem ned r
  | NeedOrd.none, ned, req, g, x, g', h => by
    unfold coerceSoftW at h
    split at h
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨OnlyRe.refl g, [], rfl, fun e he => by cases he⟩
    · cases h
  | NeedOrd.this, ned, req, g, x, g', h => by
    unfold coerceSoftW at h
    cases ned with
    | this r =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨OnlyRe.refl g, [], rfl, fun e he => by cases he⟩
    | none =>
      obtain ⟨r, g1, e1, e2⟩ := bind_some h
      obtain ⟨r', g1', e1', rfl, rfl⟩ := ret_re g
      rw [e1'] at e1
      cases e1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨OnlyRe.succ g, [], rfl, fun e he => by cases he⟩
    | pair a b =>
      obtain ⟨r, g1, e1, e2⟩ := bind_some h
      obtain ⟨r', g1', e1', rfl, rfl⟩ := ret_re g
      rw [e1'] at e1
      cases e1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      refine ⟨OnlyRe.succ g, [(g.re, Need.pair a b)], rfl, fun e he => ?_⟩
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨Nat.le_refl _, fun r hr => hr⟩
    | both y a b =>
      obtain ⟨r, g1, e1, e2⟩ := bind_some h
      obtain ⟨r', g1', e1', rfl, rfl⟩ := ret_re g
      rw [e1'] at e1
      cases e1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      refine ⟨OnlyRe.succ g, [(g.re, Need.both y a b)], rfl, fun e he => ?_⟩
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨Nat.le_refl _, fun r hr => hr⟩
  | NeedOrd.pair p q, ned, req, g, x, g', h => by
    have go : ∀ (a b : Need) (g0 : Gen Map), OnlyRe g g0 → (∀ r, NMem a r → NMem ned r) →
        (∀ r, NMem b r → NMem ned r) → ((do
          let (hed, req1) ← coerceSoftW p a req
          let (tel, req2) ← coerceSoftW q b req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2) :
            CM Map (Need × List (Nat × Need))) g0 = some (x, g')) →
        OnlyRe g g' ∧ ∃ new, x.2 = new ++ req ∧ ∀ e ∈ new, g.re ≤ e.1 ∧ ∀ r, NMem e.2 r → NMem ned r := by
      intro a b g0 o0 ma mb h0
      obtain ⟨⟨hed, req1⟩, g1, e1, h0⟩ := bind_some h0
      obtain ⟨⟨tel, req2⟩, g2, e2, h0⟩ := bind_some h0
      obtain ⟨o1, n1, q1, m1⟩ := coerceSoftW_req p a req g0 _ g1 e1
      obtain ⟨o2, n2, q2, m2⟩ := coerceSoftW_req q b req1 g1 _ g2 e2
      dsimp only at h0
      split at h0
      · cases h0
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        simp only at q1 q2
        refine ⟨(o0.trans o1).trans o2, n2 ++ n1, by rw [q2, q1, List.append_assoc], fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · have := m2 e he
          exact ⟨Nat.le_trans (o0.trans o1).le this.1, fun r hr => mb r (this.2 r hr)⟩
        · have := m1 e he
          exact ⟨Nat.le_trans o0.le this.1, fun r hr => ma r (this.2 r hr)⟩
    unfold coerceSoftW at h
    cases ned with
    | none => exact go _ _ g (OnlyRe.refl g) (fun r hr => hr) (fun r hr => hr) h
    | pair a b => exact go _ _ g (OnlyRe.refl g) (fun r hr => Or.inl hr) (fun r hr => Or.inr hr) h
    | this _ => cases h
    | both _ _ _ => cases h
  | NeedOrd.both p q, ned, req, g, x, g', h => by
    have go : ∀ (y : Nat) (a b : Need) (g0 : Gen Map), OnlyRe g g0 → (∀ r, NMem a r → NMem ned r) →
        (∀ r, NMem b r → NMem ned r) → ((do
          let (hed, req1) ← coerceSoftW p a req
          let (tel, req2) ← coerceSoftW q b req1
          if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both y hed tel, req2) :
            CM Map (Need × List (Nat × Need))) g0 = some (x, g')) →
        OnlyRe g g' ∧ ∃ new, x.2 = new ++ req ∧ ∀ e ∈ new, g.re ≤ e.1 ∧ ∀ r, NMem e.2 r → NMem ned r := by
      intro y a b g0 o0 ma mb h0
      obtain ⟨⟨hed, req1⟩, g1, e1, h0⟩ := bind_some h0
      obtain ⟨⟨tel, req2⟩, g2, e2, h0⟩ := bind_some h0
      obtain ⟨o1, n1, q1, m1⟩ := coerceSoftW_req p a req g0 _ g1 e1
      obtain ⟨o2, n2, q2, m2⟩ := coerceSoftW_req q b req1 g1 _ g2 e2
      dsimp only at h0
      split at h0
      · cases h0
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        simp only at q1 q2
        refine ⟨(o0.trans o1).trans o2, n2 ++ n1, by rw [q2, q1, List.append_assoc], fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · have := m2 e he
          exact ⟨Nat.le_trans (o0.trans o1).le this.1, fun r hr => mb r (this.2 r hr)⟩
        · have := m1 e he
          exact ⟨Nat.le_trans o0.le this.1, fun r hr => ma r (this.2 r hr)⟩
    unfold coerceSoftW at h
    cases ned with
    | none =>
      obtain ⟨r, g1, e1, e2⟩ := bind_some h
      obtain ⟨r', g1', e1', rfl, rfl⟩ := ret_re g
      rw [e1'] at e1
      cases e1
      have := go _ _ _ _ (OnlyRe.succ g) (fun r hr => hr) (fun r hr => hr) e2
      exact this
    | this y => exact go y _ _ g (OnlyRe.refl g) (fun r hr => by cases hr) (fun r hr => by cases hr) h
    | pair a b =>
      obtain ⟨r, g1, e1, e2⟩ := bind_some h
      obtain ⟨r', g1', e1', rfl, rfl⟩ := ret_re g
      rw [e1'] at e1
      cases e1
      exact go _ _ _ _ (OnlyRe.succ g) (fun r hr => Or.inl hr) (fun r hr => Or.inr hr) e2
    | both y a b => exact go y _ _ g (OnlyRe.refl g) (fun r hr => Or.inr (Or.inl hr)) (fun r hr => Or.inr (Or.inr hr)) h

/-- **The `req` fold of `+mono-try-call` returns** (each entry's register at least `lo`, its need's
registers below `lo`), blocks there, `drop` false; track W15: and its answer is led to by no block
where its start was not (`monoTryLoop_ret`). -/
theorem monoTryFold_ret (fail lo : Nat) : ∀ (req : List (Nat × Need)) (o : Nat) (g : Gen Map), g.drop = false →
    HasB g o → HasB g fail → lo ≤ g.re → (∀ e ∈ req, lo ≤ e.1 ∧ NB lo e.2) →
    Ret (req.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) o : CM Map Nat) g
      fun o' g' => Up g g' ∧ g'.drop = false ∧ HasB g' o' ∧ (BG g → NoInto g o → NoInto g' o')
  | [], o, g, hd, hb, _, _, _ => Ret.pure ⟨Up.refl g, hd, hb, fun _ h => h⟩
  | (r, n) :: rest, o, g, hd, hb, hf, hlo, he => by
    rw [List.foldlM_cons]
    obtain ⟨h1, h2⟩ := he (r, n) List.mem_cons_self
    refine Ret.bind ((monoTryLoop_ret fail (W := fun _ => False) n r o g (fun x hx => by have := h2 x hx; omega)
      (topNe_of_not_mem fun hm => by have := h2 _ hm; simp only at h1; omega)).mono fun _ _ h => h.2 hd hb hf)
      fun o1 g1 h => ?_
    obtain ⟨u1, d1, b1, n1⟩ := h
    refine (monoTryFold_ret fail lo rest o1 g1 d1 b1 (u1.blocks _ hf) (Nat.le_trans hlo u1.re)
      fun e' he' => he e' (List.mem_cons_of_mem _ he')).mono fun _ _ h => ⟨u1.trans h.1, h.2.1, h.2.2.1, ?_⟩
    intro hbg hni
    refine h.2.2.2 (u1.gr hbg) ?_
    rcases n1 with ⟨rfl, rfl⟩ | n1
    · exact hni
    · exact n1 hbg

/-- **`+coerce-soft` returns** (`coerceSoftM`, the pessimized finish before `+to-straight`) at a
pessimized shape that covers the entry need and is in the author's normal form, on a bell whose sock
is not `%void`, from a state whose block `o` is there and whose counter is above the entry need's
registers: the entry need has the pessimized shape and the block it returns is there. -/
theorem coerceSoftM_ret (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) (g : Gen Map)
    (hc : CovOrd false false np (needToOrd ned)) (ha : OrdAlloc np) (hk : b.less ≠ Sock.void) (hb : HasB g o)
    (hn : NB g.re ned) :
    Ret (coerceSoftM b rin np ned o : CM Map (Need × Nat)) g
      fun x g' => Up g g' ∧ HasB g' x.2 ∧ needToOrd x.1 = np ∧ (BG g → NoInto g o → NoInto g' x.2) := by
  obtain ⟨⟨nd, req⟩, g1, e1, o1, hnd⟩ := coerceSoftW_ret np ned [] g hc ha
  obtain ⟨-, new, hq, hnew⟩ := coerceSoftW_req np ned [] g _ g1 e1
  have hq' : req = new := by simpa using hq
  subst hq'
  simp only at hnd
  have u1 : Up g g1 := OnlyRe.up o1
  unfold coerceSoftM
  refine Ret.bind (Q := fun x g' => x = (nd, req) ∧ g' = g1) ⟨_, _, e1, rfl, rfl⟩ fun x g1' hx => ?_
  obtain ⟨h1, h2⟩ := hx
  subst x
  subst g1'
  refine Ret.bind (ret_get g1) fun x g1' hx => ?_
  obtain ⟨h1, h2⟩ := hx
  subst x
  subst g1'
  by_cases hif : req = [] ∨ g1.drop = true
  · rw [if_pos hif]
    exact Ret.pure ⟨u1, u1.blocks _ hb, hnd, fun _ hni => by obtain ⟨k, rfl, -⟩ := o1; exact hni⟩
  · rw [if_neg hif]
    have hd : g1.drop = false := by simpa using (not_or.mp hif).2
    refine Ret.bind (softConsM_ret [] nd 1 b.less g1 hk) fun kr g2 o2 => ?_
    obtain ⟨kon, rub⟩ := kr
    have u2 : Up g1 g2 := OnlyRe.up o2
    have d2 : g2.drop = false := u2.drop.trans hd
    refine Ret.bind (emit_ret _ d2 (blkN_nil (by cases rin <;> rfl) (by cases rin <;> rfl))) fun fail g3 h3 => ?_
    obtain ⟨-, u3, b3, -, -, -, e31, e32⟩ := h3
    -- the block `fail` leads nowhere, the others are kept
    have n3 : NoInto g1 o → NoInto g3 o := fun hni k b' hk j hj => by
      by_cases hk2 : k = g2.bo
      · subst hk2
        rw [e31] at hk
        cases hk
        have hf0 : finTs (jumpOpR b rin (some rub) []) = [] := by cases rin <;> rfl
        rw [hf0] at hj
        cases hj
      · rw [e32 k hk2] at hk
        obtain ⟨k2, rfl, -⟩ := o2
        exact hni k b' hk j hj
    have u13 : Up g1 g3 := u2.trans u3
    refine Ret.bind (monoTryFold_ret fail g.re req o g3 (u3.drop.trans d2) (u13.blocks _ (u1.blocks _ hb)) b3
      (Nat.le_trans u1.re u13.re) fun e he => ⟨(hnew e he).1, fun r hr => hn r ((hnew e he).2 r hr)⟩)
      fun first g4 h4 => ?_
    refine Ret.pure ⟨(u1.trans u13).trans h4.1, h4.2.2.1, hnd, fun hbg hni => h4.2.2.2 ((u1.trans u13).gr hbg) (n3 ?_)⟩
    obtain ⟨k1, rfl, -⟩ := o1
    exact hni

/-- **The bake keeps no register the need does not have** (`+bake-need`'s residual need): with
`NB` below, the residual need is below the same counter (`bakeNeed_nb`, the `NB` premise of
`coerceSoftM_ret` at the finish). -/
theorem bakeGo_nmem : ∀ (n : Need) (k : Sock) (imm : List (Nat × Noun)) (r : Nat),
    NMem (bakeGo n k imm).1 r → NMem n r
  | Need.none, _, _, _, h => h
  | Need.this x, k, imm, r, h => by
    simp only [bakeGo] at h
    split at h
    · cases h
    · exact h
  | Need.pair p q, k, imm, r, h => by
    simp only [bakeGo] at h
    split at h
    · cases h
    · rcases nmem_consNeed h with h | h
      · exact Or.inl (bakeGo_nmem p _ _ r h)
      · exact Or.inr (bakeGo_nmem q _ _ r h)
  | Need.both x hh t, k, imm, r, h => by
    simp only [bakeGo] at h
    split at h
    · cases h
    · split at h
      · rename_i a b heq
        rcases h with h | h | h
        · exact Or.inl h
        · have hp : NMem (Need.pair a b) r := Or.inl h
          rw [← heq] at hp
          rcases nmem_consNeed hp with h' | h'
          · exact Or.inr (Or.inl (bakeGo_nmem hh _ _ r h'))
          · exact Or.inr (Or.inr (bakeGo_nmem t _ _ r h'))
        · have hp : NMem (Need.pair a b) r := Or.inr h
          rw [← heq] at hp
          rcases nmem_consNeed hp with h' | h'
          · exact Or.inr (Or.inl (bakeGo_nmem hh _ _ r h'))
          · exact Or.inr (Or.inr (bakeGo_nmem t _ _ r h'))
      · exact Or.inl h

theorem bakeNeed_nb {lo : Nat} {n : Need} (h : NB lo n) (k : Sock) : NB lo (bakeNeed n k).1 :=
  fun r hr => h r (bakeGo_nmem n k [] r hr)

/-- **Both ends of the finish answer** (`finPes`; track W15, generalized in place from the
pessimized end `finPes_some_of` over `pes`) at a state with the block graph and the complete graph
(`BG`, `GX`) whose entry `o` is there and led to by no block: at `~`, `+to-straight` at `o`
(`toStraightF_at`, every need); at a pessimized need, `+coerce-soft` answers (`coerceSoftM_ret`),
keeps both graphs, and its first block is led to by no block, so `+to-straight` answers there. -/
theorem finPes_of [HoonMapKeys Map] (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) (ned : Need)
    (o : Nat) (g : Gen Map) (hbg : BG g) (hx : GX g) (hb : HasB g o) (hni : NoInto g o)
    (hsome : ∀ b np, pes = some (b, np) →
      CovOrd false false np (needToOrd ned) ∧ OrdAlloc np ∧ b.less ≠ Sock.void ∧ NB g.re ned) :
    ∃ s, finPes ring pes ned o g = some s := by
  cases pes with
  | none => exact toStraightF_at (StraightAt.of_gx hbg hx hb hni) ned
  | some p =>
    obtain ⟨b, np⟩ := p
    obtain ⟨hc, ha, hk, hn⟩ := hsome b np rfl
    obtain ⟨⟨nd, first⟩, g', e, u, hb', hnd, hni'⟩ := coerceSoftM_ret b (ring b) np ned o g hc ha hk hb hn
    obtain ⟨s, es⟩ := toStraightF_at (StraightAt.of_gx (u.gr hbg) (u.gx hbg hx) hb' (hni' hbg hni)) nd
    exact ⟨s, by simp only [finPes, e, Option.bind_some, es]⟩

/-- A quiet step (`+coerce-lazy`: no new block, every end kept) keeps `NoInto`. -/
theorem noInto_quiet {g g' : Gen Map} (h : Quiet g g') {x : Nat} (hn : NoInto g x) : NoInto g' x :=
  fun k b hk j hj => by
    rcases h.1.new k b hk with ⟨b0, e0, -, hf⟩ | ⟨h1, h2, -⟩
    · rw [hf] at hj
      exact hn k b0 e0 j hj
    · rw [h.2] at h2
      omega

/-- `+add-ops` (ops in front of one body) keeps `NoInto`. -/
theorem noInto_addOps {g g' : Gen Map} {o : Nat} {ops : List Pole}
    (e : (addOps o ops : CM Map Unit) g = some ((), g')) {x : Nat} (hn : NoInto g x) : NoInto g' x := by
  unfold addOps at e
  split at e
  · cases e; exact hn
  · cases eb : HoonMap.get g.blocks o with
    | none => rw [eb] at e; cases e
    | some b =>
      rw [eb] at e
      cases e
      intro k b' hk j hj
      simp only [HoonMap.get_put] at hk
      split at hk
      · cases hk
        exact hn o b eb j hj
      · exact hn k b' hk j hj

/-- **What the finish asks of `+soft-done`** (track W15; L1): it answers, the register counter
grows, and it keeps the block graph `BG`, the complete graph `GX` and that no block leads to the
entry `o`. -/
def SoftDoneFin (tapS : Map SoftCall → List (Nat × SoftCall)) (g3 : GenSf Map) (o : Nat) : Prop :=
  ∃ g3', softDone softEmit tapS g3 = some g3' ∧ g3.g.re ≤ g3'.re ∧
    (BG g3.g → GX g3.g → NoInto g3.g o → BG g3' ∧ GX g3' ∧ NoInto g3' o)

/-- **The finish answers from its open items** (`finishLFCS2`, the tail of `MemFinS2` at the
collapse's `ord`): the collapse covers every node (`CovNode`, with the fallback to a `%both`'s
register since track L2; executed, `checks/Ska/FinCoverCheck.lean`), `+soft-done` answers and keeps the graphs (`SoftDoneFin`), and no
block leads to the `%done` run's entry (`hent`, a fact of the run; executed at the 501 runs of the
corpus, `checks/Ska/FinCoverCheck.lean`); at a pessimized need, the facts of `+coerce-soft`'s need
(`hpes`).  The run, the jump with no argument, `+coerce-lazy`, `+add-ops` and both ends are theorems
(`runLCS2_done_args`, `coerceFin_ret`, `addOpsFin_ret`, `finPes_of`).  Track W15: restated in place,
the end's answer (`hend`) is no longer asked. -/
theorem finishLFCS2_of [HoonMapKeys Map] {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {bake : Need → Need × List (Nat × Noun)} {pes : Option (Bell × NeedOrd)}
    (hpre : RunPre env snd true Option.none nm) (hT : SoftCases env nm)
    (hS : Raw.SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less)
    {nex : NextL S} {g1 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    {nedF : Need} {g2 : Gen Map} (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (hcov : Nodes (fun _ s => CovNode Map nedF less s) 0 nex.laz)
    (hent : NoInto g1.g nex.th.there)
    (hsd : ∀ u g3, coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3) →
      SoftDoneFin tapS g3 nex.th.there)
    (hpes : ∀ b np, pes = some (b, np) →
      CovOrd false false np (needToOrd (bake nedF).1) ∧ OrdAlloc np ∧ b.less ≠ Sock.void ∧ NB g2.re (bake nedF).1) :
    ∃ s, finishLFCS2 (S := S) (Map := Map) env snd tapS nm ord less bake pes = some s := by
  obtain ⟨u, g3, e3, u23⟩ := coerceFin_ret hpre hT h1 h2 less hcov
  obtain ⟨g3', e3', re3, fr3⟩ := hsd u g3 e3
  obtain ⟨g4, e4, hb3, u4, r4⟩ := addOpsFin_ret hpre hT hS h1 h2 e3 e3' ((bake nedF).2.map fun (r, v) => Pole.imm v r)
  -- the graphs: the run keeps them from the empty state, the registers and `+coerce-lazy` too
  obtain ⟨x, g1', e, π', w, -, -, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hT (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  have B1 : BG g1.g := w.1.gr bg_gen0
  have X1 : GX g1.g := w.1.gx bg_gen0 gx_gen0
  obtain ⟨o12, -⟩ := needOrdAllocRegs_ge ord g1.g nedF g2 h2
  have u13 := (OnlyRe.up o12).trans u23
  have N2 : NoInto g2 nex.th.there := by obtain ⟨k, rfl, -⟩ := o12; exact hent
  have N3 : NoInto g3.g nex.th.there := noInto_quiet ((Raw.qs_coerceLazyLS nedF less _ _).q _ _ _ e3) N2
  obtain ⟨B3, X3, N3'⟩ := fr3 (u13.gr B1) (u13.gx B1 X1) N3
  obtain ⟨s, es⟩ := finPes_of env.ring pes (bake nedF).1 nex.th.there g4 (u4.gr B3) (u4.gx B3 X3) (u4.blocks _ hb3)
    (noInto_addOps e4 N3') fun b np hp => by
      obtain ⟨hc, ha, hk, hn⟩ := hpes b np hp
      refine ⟨hc, ha, hk, fun r hr => ?_⟩
      have := hn r hr
      have := u23.re
      omega
  refine ⟨s, ?_⟩
  unfold finishLFCS2
  rw [h1]
  simp only [Option.bind_some, runLCS2_done_args h1, ne_eq, not_true_eq_false, if_false, h2]
  simp only [e3, Option.bind_some, e3', e4, es]

#check @CovOrd
#check @covOrd_of_ordLe
#check @CovOrd.mono
#check @upDown_isSome
#check @upDown_reg
#check @sureNoneS_ret
#check @sureLoopS_ret
#check @coerceLok_some
#check @CovNode
#check @FinNode
#check @coerceLazyS_ret
#check @coerceLazyLS_ret
#check @needOrdAllocRegs_ge
#check @coerceFin_ret
#print axioms sureLoopS_ret
#print axioms sureNoneS_ret
#print axioms CovOrd.mono
#print axioms coerceLazyLS_ret
#print axioms coerceFin_ret
#check @hasB_fr
#check @addOpsFin_ret
#check @covOrd_refl
#check @covOrd_none
#check @msgOne_this_cov
#check @kept_covers
#check @coerceSoftW_ret
#check @coerceSoftW_kept
#print axioms addOpsFin_ret
#print axioms kept_covers
#print axioms coerceSoftW_ret
#print axioms coerceSoftW_kept
#check @coerceSoftW_fin
#print axioms coerceSoftW_fin
#check @soHed_ne_void
#check @softConsM_ret
#check @coerceSoftW_req
#check @monoTryFold_ret
#check @coerceSoftM_ret
#print axioms coerceSoftM_ret
#check @bakeGo_nmem
#check @bakeNeed_nb
#check @noInto_emitted
#check @finPes_of
#check @noInto_quiet
#check @noInto_addOps
#check @SoftDoneFin
#check @finishLFCS2_of
#print axioms finPes_of
#print axioms finishLFCS2_of

end Comp
end SkaModel
end Formalization
