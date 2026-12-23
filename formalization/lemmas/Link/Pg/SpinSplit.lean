import lemmas.Link.Lib.Higher
import lemmas.Run.Model.Ska.CompLazyArms

/-!
# `+spin-split` with a gate that is linked along the run (track PG, run three)

`+spin-split` (Hoon 8440; a wet gate of `nock-compilation.hoon`) is `+spin` that returns two lists: the gate `c` is
slammed on each element in order with the state `b`, it returns `[[h t] b']`, the heads go to one list and the tails
to the other (`+flop` of layer two at the end).  The old proof (`spsp_loop`, `spsp_gate` of
lemmas/Compiler/CompSpinSplit.lean) is on the core `compK` and asks the gate's own link at EVERY state noun.  A
gate of the compiler is linked only at the encodings of states of the model, where its model returns and its
invariant holds (the mode of `gen`).  Here, in the shape of `spin_loop_T` (lemmas/Hoon/LibSpin.lean):

* `spinSplitT gf L s`: the fold of a typed partial gate; `spinSplitT_model`: it is the model's monadic `spinSplit`.
* `spinSplit_loop`, `spinSplit_gate`: the Nock of the loop and of the gate on ANY core `K` that holds layer two at
  slot 65535 (the place `+flop` is read from), heads and tails with their own encoders, an invariant `I` carried.
* `spinSplit_l2`: the same on `minkR`, in the binder order of `spin_l2` (lemmas/Link/Lib/Higher.lean), for the row
  of `FOLDS` (tools/linkgen/l2gen.py).

The two nouns are the battery of the gate that the arm `+spin-split` builds and its loop, as in the old file; a
generated table ties its own row to `spsBat` by `kernel_rfl`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

set_option linter.unusedSimpArgs false


def spsLoopN : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (C (C (A 8) (C (C (A 9) (C (A 0x2fbd7f) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 0x2fbd7f) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 0) (A 122))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 248)) (C (A 0) (A 250)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 250) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 249))) (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 4)) (C (A 0) (A 28))) (C (C (A 0) (A 5)) (C (A 0) (A 29))))) (C (A 0) (A 3)))))))))))))))))))

def spsBat : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) spsLoopN) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))


/-- `+spin-split` of a typed partial gate: the two lists of products in the order of the list, and the last state. -/
def spinSplitT {α β γ σ : Type} (gf : α → σ → Option ((β × γ) × σ)) : List α → σ → Option ((List β × List γ) × σ)
  | [], s => some (([], []), s)
  | x :: xs, s => (gf x s).bind fun r => (spinSplitT gf xs r.2).map fun q => ((r.1.1 :: q.1.1, r.1.2 :: q.1.2), q.2)

/-- `spinSplitT` is the model's `spinSplit` in the state monad of the compiler model. -/
theorem spinSplitT_model {α β γ σ : Type} (f : α → StateT σ Option (β × γ)) : ∀ (L : List α) (s : σ),
    spinSplitT (fun x s => f x s) L s = (SkaModel.Comp.Lazy.spinSplit f L) s
  | [], s => by simp [spinSplitT, SkaModel.Comp.Lazy.spinSplit, pure, StateT.pure]
  | x :: xs, s => by
    simp only [spinSplitT, SkaModel.Comp.Lazy.spinSplit, bind, StateT.bind, pure, StateT.pure]
    cases h : f x s with
    | none => first | rfl | simp
    | some r =>
      obtain ⟨⟨b, c⟩, s1⟩ := r
      simp only [Option.bind_some]
      rw [spinSplitT_model f xs s1]
      cases h2 : (SkaModel.Comp.Lazy.spinSplit f xs) s1 with
      | none => first | rfl | simp
      | some q =>
        obtain ⟨⟨bs, cs⟩, s2⟩ := q
        first | rfl | simp

theorem sps_flop (pacc : List Noun) : nock (C flop.battery (C (listN pacc) layer2)) flop.battery
    = some (listN pacc.reverse) := flop_gate layer2 homoIn_layer2 pacc

/-- The loop of `+spin-split` from the accumulators `pacc`, `qacc` (in reverse order), for a gate `[cp cs cc]`
linked along the run. -/
theorem spinSplit_loop (K : Noun) (hK : slot? 65535 K = some layer2) (cp cs cc : Noun) {α β γ σ : Type}
    (pn : α → Noun) (ph : β → Noun) (pt : γ → Noun) (toN : σ → Noun) (gf : α → σ → Option ((β × γ) × σ))
    (I : σ → Prop) (hI : ∀ p s r, I s → gf p s = some r → I r.2) : ∀ (L : List α),
    (∀ p ∈ L, ∀ s r, I s → gf p s = some r →
      nock (C cp (C (C (pn p) (toN s)) cc)) cp = some (C (C (ph r.1.1) (pt r.1.2)) (toN r.2))) →
    ∀ (pacc qacc : List Noun) (s s' : σ) (R : List β × List γ), I s → spinSplitT gf L s = some (R, s') →
    nock (C spsLoopN (C (C (listN pacc) (listN qacc)) (C spsBat
        (C (C (listN (L.map pn)) (C (toN s) (C cp (C cs cc)))) K)))) spsLoopN
      = some (C (C (listN (pacc.reverse ++ R.1.map ph)) (listN (qacc.reverse ++ R.2.map pt))) (toN s')) := by
  intro L
  induction L with
  | nil =>
    intro _ pacc qacc s s' R _ h
    simp only [spinSplitT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    nock_open spsLoopN
    simp [nock_exec, hK, flop.arm_at, flop_arm, sps_flop]
  | cons p L ih =>
    intro hf pacc qacc s s' R hs h
    simp only [spinSplitT, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, h1, q, h2, rfl, rfl⟩ := h
    have hx := hf p (by simp) s r hs h1
    have hxs := ih (fun y hy => hf y (by simp [hy])) (ph r.1.1 :: pacc) (pt r.1.2 :: qacc) r.2 q.2 q.1
      (hI p s r hs h1) (by rw [h2])
    simp only [listN_cons] at hxs
    nock_open spsLoopN
    simp [nock_exec, hx, hxs]

/-- Slamming the gate of `+spin-split` on a list, a state and a gate linked along the run. -/
theorem spinSplit_gate (K : Noun) (hK : slot? 65535 K = some layer2) (cp cs cc : Noun) {α β γ σ : Type}
    (pn : α → Noun) (ph : β → Noun) (pt : γ → Noun) (toN : σ → Noun) (gf : α → σ → Option ((β × γ) × σ))
    (I : σ → Prop) (hI : ∀ p s r, I s → gf p s = some r → I r.2) (L : List α)
    (hf : ∀ p ∈ L, ∀ s r, I s → gf p s = some r →
      nock (C cp (C (C (pn p) (toN s)) cc)) cp = some (C (C (ph r.1.1) (pt r.1.2)) (toN r.2)))
    (s s' : σ) (R : List β × List γ) (hs : I s) (hr : spinSplitT gf L s = some (R, s')) :
    nock (C spsBat (C (C (listN (L.map pn)) (C (toN s) (C cp (C cs cc)))) K)) spsBat
      = some (C (C (listN (R.1.map ph)) (listN (R.2.map pt))) (toN s')) := by
  have h := spinSplit_loop K hK cp cs cc pn ph pt toN gf I hI L hf [] [] s s' R hs hr
  simp only [List.reverse_nil, List.nil_append] at h
  have h0 : listN [] = A 0 := rfl
  rw [h0] at h
  nock_open spsBat
  simp [nock_exec, h]

/-- **`+spin-split`** with a gate whose model is the partial `gf` on an item and a state: where the model of the
fold returns the two lists `R` and the state `s'`, the cell of their encodings.  `I` is an invariant of the state
(for a gate of the door: the mode of `gen`); `K` is the core that holds `+spin-split`. -/
theorem spinSplit_l2 (lib : Lib) {α β γ σ : Type} (pn : α → Noun) (ph : β → Noun) (pt : γ → Noun) (toN : σ → Noun)
    (gf : α → σ → Option ((β × γ) × σ)) (I : σ → Prop) {L : List α} {s s' : σ} {R : List β × List γ}
    {xl x cp cs cc K : Noun}
    (hr : spinSplitT gf L s = some (R, s')) (hl : xl = listNoun pn L) (hx : x = toN s) (h0 : I s)
    (hI : ∀ p s r, I s → gf p s = some r → I r.2)
    (hf : ∀ p ∈ L, ∀ s r, I s → gf p s = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C cp (C (C (pn p) (toN s)) cc)) cp
        = some (Tone.zero (C (C (ph r.1.1) (pt r.1.2)) (toN r.2))))
    (hK : slot? 65535 K = some layer2) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C spsBat (C (C xl (C x (C cp (C cs cc)))) K)) spsBat
      = some (Tone.zero (C (C (listNoun ph R.1) (listNoun pt R.2)) (toN s'))) := by
  subst hl hx
  have h := spinSplit_gate K hK cp cs cc pn ph pt toN gf I hI L
    (fun p hp s r hs h' => nock_of_minkR (hf p hp s r hs h' (A 0) [])) s s' R h0 hr
  rw [listNoun_listN, listNoun_listN, listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-! ## The core that holds `+spin-split`

A caller of the door knows layer two at an axis of its payload (`hl2 : slot? 262143 pay = some Pill.layer2`); the
core `K` of `+spin-split` is a part of that payload on the way (slot 7 of `pay` for an arm of the door `comp`), with
layer two at slot 65535.  `slot_split` gives `K` and the two facts from `hl2` (the paths by evaluation):
`obtain ⟨K6, hl6, hl6k⟩ := slot_split 7 65535 262143 rfl rfl rfl hl2`. -/

theorem spsPath_append : ∀ (p q : List Bool) (x : Noun),
    slotAtPath x (p ++ q) = (slotAtPath x p).bind fun y => slotAtPath y q
  | [], q, x => by cases x <;> simp [slotAtPath]
  | _ :: _, q, .atom _ => by simp [slotAtPath]
  | false :: p, q, .cell h _ => by simpa [slotAtPath] using spsPath_append p q h
  | true :: p, q, .cell _ t => by simpa [slotAtPath] using spsPath_append p q t

/-- A read at a joined axis is a read of the part. -/
theorem slot_join (a b m : Nat) {p q : List Bool} (hp : axisPath a = some p) (hq : axisPath b = some q)
    (hm : axisPath m = some (p ++ q)) (x : Noun) : slot? m x = (slot? a x).bind (slot? b) := by
  have e : ∀ y, slot? b y = slotAtPath y q := fun y => by simp only [slot?, hq]
  have e1 : slot? a x = slotAtPath x p := by simp only [slot?, hp]
  have e2 : slot? m x = slotAtPath x (p ++ q) := by simp only [slot?, hm]
  rw [e1, e2, spsPath_append]
  congr 1
  funext y
  exact (e y).symm

/-- Where `z` is read at the joined axis `m` of `x`, the part at `a` is there and holds `z` at `b`. -/
theorem slot_split {x z : Noun} (a b m : Nat) {p q : List Bool} (hp : axisPath a = some p) (hq : axisPath b = some q)
    (hm : axisPath m = some (p ++ q)) (h : slot? m x = some z) : ∃ K, slot? a x = some K ∧ slot? b K = some z := by
  rw [slot_join a b m hp hq hm x] at h
  cases hk : slot? a x with
  | none => rw [hk] at h; simp at h
  | some K => rw [hk] at h; exact ⟨K, rfl, by simpa using h⟩

example {pay : Noun} (hl2 : slot? 262143 pay = some layer2) : ∃ K, slot? 7 pay = some K ∧ slot? 65535 K = some layer2 :=
  slot_split 7 65535 262143 rfl rfl rfl hl2

/-! ## The arm

`+spin-split` is a wet gate whose bunt is computed (`a=(list)`: the arm `+list` of the core at slot 3 of layer two,
kicked twice; the bunt of `c` is a gate that holds the subject), so the bell `s6/spin-split` is CALLED by a caller's
nomm, as with `+spin` (lemmas/Link/Pg/SpinArm.lean).  Its subject is the core `K` that holds `+spin-split`, which
is no constant of a generated table (a caller reads it off its context): the fact is stated at any `K` with layer
two at slot 65535.  The bunt of `(list)` is computed by the kernel once, on the closed core. -/

/-- The arm `+spin-split` (the formula of the bell `s6/spin-split`). -/
def spsArm : Noun :=
  (C (A 8) (C (C (C (A 7) (C (C (A 7) (C (C (A 9) (C (A 1407) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (C (A 1) (C (A 0) (A 0))) (C (A 0) (A 13)))) (C (A 0) (A 1))))))) (C (C (A 1) spsBat) (C (A 0) (A 1)))))

/-- The core that holds `+list`: slot 3 of layer two. -/
noncomputable def listCore : Noun := (slot? 3 layer2).getD (A 0)

theorem listCore_at : slot? 3 layer2 = some listCore := by kernel_rfl

/-- `(list)`, then its bunt: the arm `+list` kicked twice. -/
def listBuntF : Noun :=
  (C (A 7) (C (C (A 7) (C (C (A 9) (C (A 1407) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

noncomputable def listBunt : Noun := (evalFuel 2000 listCore listBuntF).getD (A 0)

theorem listBunt_nock : nock listCore listBuntF = some listBunt := nock_of_evalFuel (fuel := 2000) (by kernel_rfl)

/-- The bunt of the sample of `+spin-split` on the core `K`: the bunt of `(list)`, `0`, the bunt gate of `c` (it holds `K`). -/
noncomputable def spsBunt (K : Noun) : Noun :=
  C listBunt (C (A 0) (C (C (C (A 1) (C (A 0) (A 0))) (C (A 0) (A 13))) (C (C (A 0) (A 0)) K)))

theorem spinSplitArm_nock (K : Noun) (hK : slot? 65535 K = some layer2) :
    nock K spsArm = some (C spsBat (C (spsBunt K) K)) := by
  have h3 : slot? 0x1ffff K = some listCore := by
    rw [slot_join 65535 3 0x1ffff rfl rfl rfl K, hK]
    exact listCore_at
  have hb := listBunt_nock
  unfold listBuntF at hb
  simp only [nock_exec] at hb
  unfold spsArm spsBunt
  simp [nock_exec, h3, hb]

/-- **The arm of the wet `+spin-split`** on the core that holds it: the gate with the battery `spsBat`, its bunt,
the core. -/
theorem spinSplitArm_l2 (lib : Lib) (K : Noun) (hK : slot? 65535 K = some layer2) (gul : Noun) (tr : Trace) :
    minkR lib gul tr K spsArm = some (Tone.zero (C spsBat (C (spsBunt K) K))) :=
  minkR_of_nock lib gul tr (spinSplitArm_nock K hK)

#print axioms spinSplitT_model
#print axioms spinSplitArm_l2
#print axioms spinSplit_l2
#print axioms slot_split

end Link
end Formalization
