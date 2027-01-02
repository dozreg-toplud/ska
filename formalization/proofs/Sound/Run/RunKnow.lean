import proofs.Sound.Run.RunSpy
import proofs.Sound.Run.RunMeanMono
import proofs.Sound.Run.RunTenN
import proofs.Sound.Run.RunLoob
import proofs.Sound.Run.RunInc
import proofs.Sound.Run.RunDirect

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The sock of a direct call holds on every run: `KnowAt`

`+know` writes a sock `a` into the info of every direct call that it makes: `[%2 p q ~ bell key a]`.  The soft
test of `+run` reads it (`+cell-sound`), and what makes the reading true is the last premise of `Annot.direct`
(`proofs/Model/Ska/NommSem.lean`): whenever the call is reached, the subject of the callee fits `a` in the strict
reading, `FitsStrict`, where a cell cape asks for a cell noun.

That premise speaks of the formula of `p` under `+mink`.  This file says the same fact about the nomm under
`nommF`, at every direct call that a run from a given subject meets, in the shape of `FolAt` of `LawRun.lean`:

* `KnowAt code nm x`: at every direct call `[%2 p q ~ bell key a]` of `nm` that a run from the subject `x`
  meets, every product of `p` fits `a` in the strict reading.  The walk is the walk of the plain interpreter, as
  in `FolAt`: every part of a nomm is run on the subject of the nomm, but the tail of a `%7`, which is run on
  the products of its head.  Example: `KnowAt code [%7 [%0 3] %2 [%0 1] [%1 f] ~ b k a] [1 2 3]` says that
  `[2 3]`, the one product of `[%0 3]` on `[1 2 3]`, fits `a` in the strict reading.
* `knowAt_of_annot`: an annotated nomm has it on every subject of its annotation, for a table whose every nomm is
  annotated (`CodeOK`).
* `Fits.know`: so `Fits code nm x`, what (RUN) takes of the subject, gives `KnowAt code nm x`.  That is why
  `Fits` did not get a third conjunct for it.

The laws of `+run` do not use `KnowAt`: the law of a direct call takes the fact at its own call by
`Fits.directStrict` (`RunDirect.lean`).  The definition and the two lemmas are here for a reader who wants the
fact for a whole nomm at once.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {gul : Noun}

/-- **The socks of the direct calls of `nm` hold from the subject `x`**: at every direct call
`[%2 p q ~ bell key a]` that a run of `nm` from `x` meets, every product of `p` fits `a` in the strict reading. -/
def KnowAt (code : Bell → Option Nomm) : Nomm → Noun → (gul : Noun := A 0) → Prop
  | Nomm.cons p q, x, gul => KnowAt (gul := gul) code p x ∧ KnowAt (gul := gul) code q x
  | Nomm.n0 _, _, _ => True
  | Nomm.n1 _, _, _ => True
  | Nomm.n2 p q Option.none, x, gul => KnowAt (gul := gul) code p x ∧ KnowAt (gul := gul) code q x
  | Nomm.n2 p q (some (_, _, a)), x, gul => KnowAt (gul := gul) code p x ∧ KnowAt (gul := gul) code q x ∧
      ∀ m t v, nommF libT gul code m t x p = some (Tone.zero v) → FitsStrict a v
  | Nomm.n3 p, x, gul => KnowAt (gul := gul) code p x
  | Nomm.n4 p, x, gul => KnowAt (gul := gul) code p x
  | Nomm.n5 p q, x, gul => KnowAt (gul := gul) code p x ∧ KnowAt (gul := gul) code q x
  | Nomm.n6 p q r, x, gul =>
      KnowAt (gul := gul) code p x ∧ KnowAt (gul := gul) code q x ∧ KnowAt (gul := gul) code r x
  | Nomm.n7 p q, x, gul => KnowAt (gul := gul) code p x ∧
      ∀ m t v, nommF libT gul code m t x p = some (Tone.zero v) → KnowAt (gul := gul) code q v
  | Nomm.n10 _ v q, x, gul => KnowAt (gul := gul) code v x ∧ KnowAt (gul := gul) code q x
  | Nomm.n11s _ q _, x, gul => KnowAt (gul := gul) code q x
  | Nomm.n11d _ h q _, x, gul => KnowAt (gul := gul) code h x ∧ KnowAt (gul := gul) code q x
  | Nomm.n12 p q, x, gul => KnowAt (gul := gul) code p x ∧ KnowAt (gul := gul) code q x
  | Nomm.mean p _ q _ _, x, gul => KnowAt (gul := gul) code p x ∧ KnowAt (gul := gul) code q x

/-- **An annotated nomm has `KnowAt` on every subject of its annotation**, for a table whose every nomm is
annotated.  At a direct call the fact is the last premise of `Annot.direct`, moved from the formula of `p` under
`+mink` to the nomm `p` under `nommF` by `img_nomm`; at a `%7` the annotation of the tail is on a set that holds
every product of the head (`annot_seven`). -/
theorem knowAt_of_annot {code : Bell → Option Nomm} (hc : CodeOK libT code) (nm : Nomm) :
    ∀ {P : Noun → Prop} {f : Noun} {x : Noun}, Annot libT code P f nm → P x →
      KnowAt (gul := gul) code nm x := by
  induction nm with
  | cons p q ihp ihq =>
    intro P f x h hx
    obtain ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ := annot_cons h rfl
    simp only [KnowAt]
    exact ⟨ihp hp hx, ihq hq hx⟩
  | n0 _ => intro P f x _ _; simp only [KnowAt]
  | n1 _ => intro P f x _ _; simp only [KnowAt]
  | n2 p q info ihp ihq =>
    intro P f x h hx
    rcases info with _ | ⟨bl, k, a⟩
    · obtain ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ := annot_two h rfl
      simp only [KnowAt]
      exact ⟨ihp hp hx, ihq hq hx⟩
    · obtain ⟨_, _, _, hp, hq, _, _⟩ := annot_direct h rfl
      obtain ⟨_, hp', hka⟩ := annot_direct_strict h rfl
      simp only [KnowAt]
      refine ⟨ihp hp hx, ihq hq hx, fun m t v hv => ?_⟩
      obtain ⟨x', gul', hx', hm⟩ := img_nomm hc hp' hx hv
      exact hka x' gul' v hx' hm
  | n3 p ih =>
    intro P f x h hx
    obtain ⟨_, hp⟩ := annot_three h rfl
    simp only [KnowAt]
    exact ih hp hx
  | n4 p ih =>
    intro P f x h hx
    obtain ⟨_, hp⟩ := annot_four h rfl
    simp only [KnowAt]
    exact ih hp hx
  | n5 p q ihp ihq =>
    intro P f x h hx
    obtain ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ := annot_five h rfl
    simp only [KnowAt]
    exact ⟨ihp hp hx, ihq hq hx⟩
  | n6 p q r ihp ihq ihr =>
    intro P f x h hx
    obtain ⟨⟨_, hp⟩, ⟨_, hq⟩, ⟨_, hr⟩⟩ := annot_six h rfl
    simp only [KnowAt]
    exact ⟨ihp hp hx, ihq hq hx, ihr hr hx⟩
  | n7 p q ihp ihq =>
    intro P f x h hx
    obtain ⟨⟨_, hp⟩, Q, _, hq, hQ⟩ := annot_seven hc h p q rfl
    simp only [KnowAt]
    exact ⟨ihp hp hx, fun m t v hv => ihq hq (hQ x gul m t v hx hv)⟩
  | n10 a v q ihv ihq =>
    intro P f x h hx
    obtain ⟨⟨_, hv⟩, ⟨_, hq⟩⟩ := annot_ten h rfl
    simp only [KnowAt]
    exact ⟨ihv hv hx, ihq hq hx⟩
  | n11s tag q body ih =>
    intro P f x h hx
    obtain ⟨_, hq⟩ := annot_hintS h rfl
    simp only [KnowAt]
    exact ih hq hx
  | n11d tag hh q body ihh ihq =>
    intro P f x h hx
    obtain ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ := annot_hintD h rfl
    simp only [KnowAt]
    exact ⟨ihh hp hx, ihq hq hx⟩
  | n12 p q ihp ihq =>
    intro P f x h hx
    obtain ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ := annot_twelve h rfl
    simp only [KnowAt]
    exact ⟨ihp hp hx, ihq hq hx⟩
  | mean p b q body k ihp ihq =>
    intro P f x h hx
    obtain ⟨_, hd⟩ := annot_mean h rfl
    obtain ⟨⟨_, hp⟩, ⟨_, hq⟩⟩ := annot_hintD hd rfl
    simp only [KnowAt]
    exact ⟨ihp hp hx, ihq hq hx⟩

/-- **What (RUN) takes of the subject gives `KnowAt`.** -/
theorem Fits.know {code : Bell → Option Nomm} (hc : CodeOK libT code) {nm : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code nm subj) : KnowAt (gul := gul) code nm subj := by
  obtain ⟨⟨P, f, ha, hx⟩, _⟩ := h
  exact knowAt_of_annot hc nm ha hx

/-- `KnowAt` read at a direct call: every product of `p` fits the sock of the call's info in the strict
reading. -/
theorem KnowAt.direct {code : Bell → Option Nomm} {p q : Nomm} {bl : Bell} {k : Option Noun} {ka : SiteK}
    {subj : Noun} (h : KnowAt (gul := gul) code (Nomm.n2 p q (some (bl, k, ka))) subj) :
    ∀ m t vp, nommF libT gul code m t subj p = some (Tone.zero vp) → FitsStrict ka vp := by
  simp only [KnowAt] at h
  exact h.2.2

end Formalization.SkaModel.RunSpec
