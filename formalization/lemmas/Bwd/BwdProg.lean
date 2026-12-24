import lemmas.Bwd.BwdDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part three: the recursion (track BWD, run one, 2026-12-22)

**The oracle of the compiled program is a backward oracle, at every depth** (`prog_bwd`).  The knot is an
induction on the depth with no fuel in it: at the depth 0 no call is answered; a call answered at the depth
`d + 1` is a run of the callee's straight under the oracle of the depth `d`, which is backward by induction, so
(BWD) of the straight gives a return of the reference.  That the answer is then the reference's is the FORWARD
recursion (`prog_oracle`, `Fin/FinProg.lean`) at a depth large enough for that fuel, brought down by `progO_mono`
(`BwdMono.lean`): a call that returns at a depth returns the same at every larger depth.

The hypotheses, all NAMED, none proved here:

* of the forward recursion: `CodeOK`, `FolOK`, `NeedDet`, `P.Closed`, `FinAt` and `FinMonoAt` of every straight,
  and the indirect call `nk` answering as `+mink` where `+mink` returns;
* new: `FinBwd` of every straight by arguments, `FinMonoBwd` of every straight by subject, `NeedDetT`, and the
  indirect call `nk` answering only where `+mink` returns.

`prog_bwd_args`, `prog_bwd_subj`: the corollaries at a bell, the converses of `prog_args` and `prog_subj`.
`prog_bwd_args_mink`, `prog_bwd_subj_mink`: the same against `+mink` on the formula of the bell (`nomm_agree`):
the shape of `ContractBwd` (`Ska/Contract.lean`) on the model of the round. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

section Knot

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

theorem sameAnswer_some_unit {a : Tone × Unit} {b : Option (Tone × Unit)} {r : Tone} (hb : b = some a)
    (h : sameAnswer b (some (r, ()))) : sameAnswer (some a) (some (r, ())) := by
  rw [← hb]; exact h

/-- **(BWD-PROG), the oracle of the compiled program is a backward oracle**, at every depth: what a compiled
callee returns, entered to any depth, the reference returns. -/
theorem prog_bwd (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need) (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r) :
    ∀ d, OracleBwd (gul := gul) (progO P nk d) code P.need := by
  have hnokB : ∀ d (st : Unit) u f a, (progO P nk d).nok st u f gul = some a →
      ∃ m r, minkF libT gul m [] u f = some r ∧ a = (r, st) := by
    intro d st u f a h
    rw [progO_nok] at h
    cases hn : nk u f gul with
    | none => rw [hn] at h; cases h
    | some r =>
      rw [hn] at h
      obtain ⟨m, hm⟩ := hnkB u f r hn
      exact ⟨m, r, hm, (Option.some.inj h).symm⟩
  intro d
  induction d with
  | zero =>
    exact
      { args := fun st b nm x vals t a _ _ _ h => by cases h
        subj := fun st b nm x t a _ _ h => by cases h
        soft := fun st b nm nd x y t a _ _ _ _ h => by cases h
        nok := hnokB 0 }
  | succ d ih =>
    -- a call by subject answered at the depth `d + 1`, on the subject or on the rebuilt one
    have hS : ∀ (b : Bell) (nm : Nomm) (x y : Noun) (t : Trace) (a : Tone × Unit), code b = some nm →
        SkaModel.Fits b.less x → ((∃ nd, P.need b = some nd ∧ Reb nd b.less x y) ∨ x = y) →
        (progO P nk (d + 1)).call () b true [y] t gul = some a →
        ∃ m r, nommF libT gul code m t x nm = some r ∧ sameAnswer (some a) (some (r, ())) := by
      intro b nm x y t a hb hx hxy h
      have h0 := h
      rw [progO_call] at h
      cases hp : P.pick b true with
      | none => rw [hp] at h; cases h
      | some str =>
        rw [hp] at h
        have h1 : execEntry libT (progO P nk d) () str [y] t gul = some a := h
        have hs : P.mono b = some str := hp
        have hy : SkaModel.Fits b.less y := by
          cases hxy with
          | inl e => obtain ⟨nd, _, hreb⟩ := e; exact hreb.fits hx
          | inr e => subst e; exact hx
        obtain ⟨fy, hfy⟩ := hMB b nm str hb hs (progO P nk d) () t y ih (progO_trace P nk d)
          (fits_of_table hc hfol hb hy) (by rw [h1]; rfl)
        have hxr : ∃ m, (nommF libT gul code m t x nm).isSome = true := by
          cases hxy with
          | inl e => obtain ⟨nd, hn, hreb⟩ := e; exact hdetT b nm nd x y t fy hb hn hx hreb hfy
          | inr e => subst e; exact ⟨fy, hfy⟩
        obtain ⟨m, hm⟩ := hxr
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hm
        refine ⟨m, r, hr, ?_⟩
        have hmono : P.hasMono b = true := by simp [Prog.hasMono, hs]
        have hle := (progO_mono P nk (Nat.le_max_left (d + 1) (2 * m))).call () b true [y] t gul a h0
        have hD : OracleOn (gul := gul) (progO P nk (max (d + 1) (2 * m))) code P.need P.hasMono (m + 1) 0 :=
          prog_oracle (gul := gul) (N := m + 1) hc hfol hdet hcl hA hM (fun u f r j _ h => hnk u f r j h) m (by omega) _
            (Nat.le_max_right _ _)
        cases hxy with
        | inl e =>
          obtain ⟨nd, hn, hreb⟩ := e
          exact sameAnswer_some_unit hle (hD.soft () b nm nd x y t r m (by omega) hmono hb hn hx hreb hr)
        | inr e =>
          subst e
          exact sameAnswer_some_unit hle (hD.subj () b nm x t r m (by omega) hmono hb hx hr)
    exact
      { args := fun st b nm x vals t a hb hx hv h => by
          have h0 := h
          rw [progO_call] at h
          cases hn : P.nary b with
          | none => simp [Prog.need, hn] at hv
          | some str =>
            have hp : P.pick b false = some str := hn
            rw [hp] at h
            have h1 : execEntry libT (progO P nk d) st str vals t gul = some a := h
            have hv' : split str.need x = some vals := by simpa [Prog.need, hn] using hv
            obtain ⟨m, hm⟩ := hAB b nm str hb hn (progO P nk d) st t x vals ih (progO_trace P nk d)
              (fits_of_table hc hfol hb hx) hx hv' (by rw [h1]; rfl)
            obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hm
            refine ⟨m, r, hr, ?_⟩
            have hle := (progO_mono P nk (Nat.le_max_left (d + 1) (2 * m))).call () b false vals t gul a h0
            have hD : OracleOn (gul := gul) (progO P nk (max (d + 1) (2 * m))) code P.need P.hasMono (m + 1) 0 :=
              prog_oracle (gul := gul) (N := m + 1) hc hfol hdet hcl hA hM (fun u f r j _ h => hnk u f r j h) m (by omega) _
                (Nat.le_max_right _ _)
            exact sameAnswer_some_unit hle (hD.args () b nm x vals t r m (by omega) hb hx hv hr)
        subj := fun st b nm x t a hb hx h => hS b nm x x t a hb hx (Or.inr rfl) h
        soft := fun st b nm nd x y t a hb hn hx hreb h => hS b nm x y t a hb hx (Or.inl ⟨nd, hn, hreb⟩) h
        nok := hnokB (d + 1) }

/-- **(BWD-PROG) at a bell, by arguments**, the converse of `prog_args`: where the straight by arguments of a
bell of the table, entered on the split of a subject that fits the bell, with the compiled code of the callees to
ANY depth for its calls, returns, the reference returns, and the two outcomes are the same up to the content of
mean frames. -/
theorem prog_bwd_args (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need) (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals)
    (h : execEntry libT (progO P nk d) () str vals t gul = some a) :
    ∃ m r, nommF libT gul code m t x nm = some r ∧ blur (some a.1) = blur (some r) := by
  have hO := prog_bwd (gul := gul) hc hfol hdet hcl hA hM hnk hAB hMB hdetT hnkB (d + 1)
  have hp : P.pick b false = some str := hs
  have hcall : (progO P nk (d + 1)).call () b false vals t gul = some a := by rw [progO_call, hp]; exact h
  obtain ⟨m, r, hr, hsa⟩ := hO.args () b nm x vals t a hb hx (by simp [Prog.need, hs, hv]) hcall
  exact ⟨m, r, hr, hsa.1⟩

/-- **(BWD-PROG) at a bell, by subject**, the converse of `prog_subj`. -/
theorem prog_bwd_subj (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need) (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (h : execEntry libT (progO P nk d) () str [x] t gul = some a) :
    ∃ m r, nommF libT gul code m t x nm = some r ∧ blur (some a.1) = blur (some r) := by
  have hO := prog_bwd (gul := gul) hc hfol hdet hcl hA hM hnk hAB hMB hdetT hnkB (d + 1)
  have hp : P.pick b true = some str := hs
  have hcall : (progO P nk (d + 1)).call () b true [x] t gul = some a := by rw [progO_call, hp]; exact h
  obtain ⟨m, r, hr, hsa⟩ := hO.subj () b nm x t a hb hx hcall
  exact ⟨m, r, hr, hsa.1⟩

/-- **The shape of `ContractBwd`, by arguments**: what the compiled code of a bell returns, entered on the split
of a subject that fits, `+mink` returns on the subject and the formula of the bell, the same up to the content of
mean frames. -/
theorem prog_bwd_args_mink (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals)
    (h : execEntry libT (progO P nk d) () str vals t gul = some a) :
    ∃ r, Mink libT gul t x b.fol r ∧ blur (some a.1) = blur (some r) := by
  obtain ⟨m, r, hr, hbl⟩ := prog_bwd_args (gul := gul) hc hfol hdet hcl hA hM hnk hAB hMB hdetT hnkB hb hs hx hv h
  exact ⟨r, (nomm_agree libT gul code hc (hc b nm hb) hx t r).2 ⟨m, hr⟩, hbl⟩

/-- **The shape of `ContractBwd`, by subject.** -/
theorem prog_bwd_subj_mink (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (h : execEntry libT (progO P nk d) () str [x] t gul = some a) :
    ∃ r, Mink libT gul t x b.fol r ∧ blur (some a.1) = blur (some r) := by
  obtain ⟨m, r, hr, hbl⟩ := prog_bwd_subj (gul := gul) hc hfol hdet hcl hA hM hnk hAB hMB hdetT hnkB hb hs hx h
  exact ⟨r, (nomm_agree libT gul code hc (hc b nm hb) hx t r).2 ⟨m, hr⟩, hbl⟩

end Knot

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms prog_bwd
open Formalization.SkaModel.RunSpec in
#print axioms prog_bwd_args_mink
open Formalization.SkaModel.RunSpec in
#print axioms prog_bwd_subj_mink
