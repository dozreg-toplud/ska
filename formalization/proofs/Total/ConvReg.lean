import proofs.Total.PesMidProof
import proofs.Sound.Run.RunSoftCallParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The registers of the block of `+soft-back` and of the calls of a soft call

`softBack_open`: the block of a tail call's subject version (`+soft-back` in front of no ops) as one `+emit`, with what
the registers of its text are: at the shape `~` the jump, at a pair the call, `+conv` and `%dox`.

`callAt_*`, `movs_*`: the same of the call op with its `%rtl`, and of the moves of the merge block.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

/-! ## `+soft-back` -/

/-- **What the text of the block of a tail call's subject version names**: it reads `rub` and what it defines before,
defines registers from `lo` to `R`, each once, and has no parameter and no jump. -/
structure BackText (bP : Blob) (rub lo R : Nat) : Prop where
  par : bP.par = []
  jmps : getJmps bP.fin = []
  two : twoWay bP.fin = false
  read : ∀ i r, ReadAt bP i r → r = rub ∨ r ∈ (bP.body.take i).filterMap aliasDst
  defs : ∀ r ∈ blockDefs bP, lo ≤ r ∧ r < R
  nodup : (blockDefs bP).Nodup
  regs : ∀ r ∈ bP.body.flatMap poleRegs ++ finRegs bP.fin, r = rub ∨ (lo ≤ r ∧ r < R)

/-- **The block of `+soft-back` in front of no ops is one `+emit`** behind the taking of new registers, and its text
reads `rub` and what it defines before, defines new registers, each once, and has no jump. -/
theorem softBack_open {mine : Rets} {b : Bell} {rin : Option Ring} {rub : Nat} {g gp : Comp.Gen TM} {pes : Nat}
    (h : softBack mine [] b rin rub g = some (pes, gp)) :
    ∃ (bP : Blob) (R : Nat), g.re ≤ R ∧ (emit bP : CM TM Nat) { g with re := R } = some (pes, gp) ∧
      BackText bP rub g.re R := by
  obtain ⟨bP, R, h1, h2, T⟩ := softBack_kon (S := fun x => x = rub) h trivial List.nodup_nil
    (fun d hd => absurd hd List.not_mem_nil) (Or.inl rfl)
  have hd : ∀ r ∈ blockDefs bP, g.re ≤ r ∧ r < R := fun r hr => by
    rcases T.defs r hr with c | c
    · exact absurd c List.not_mem_nil
    · exact c
  refine ⟨bP, R, h1, h2, T.par, T.jmps, T.two, fun i r hr => (T.read i r hr).symm, hd,
    (by show (bP.par ++ bP.body.filterMap aliasDst).Nodup; rw [T.par]; exact T.nodup), fun r hr => ?_⟩
  rcases blob_regs hr with ⟨i, hi⟩ | hr
  · rcases T.read i r hi with c | c
    · exact Or.inr (hd r (take_defs c))
    · exact Or.inl c
  · exact Or.inr (hd r hr)

/-! ## The call with its `%rtl`, and the moves -/

theorem rtls_dsts : ∀ (l : List Nat) (i : Nat), (rtlsFrom i l).filterMap aliasDst = l
  | [], _ => rfl
  | r :: l, i => congrArg (r :: ·) (rtls_dsts l (i + 1))

theorem callAt_dsts {c : SoftCall} {v l : List Nat} (hl : l ≠ []) : (softCallAt c v l).filterMap aliasDst = l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    have hd : aliasDst (softCallP c v a) = some a := by
      unfold softCallP
      cases c.key with
      | some k => rfl
      | none => cases c.rin <;> rfl
    show (softCallP c v a :: rtls t).filterMap aliasDst = _
    rw [List.filterMap_cons, hd]
    exact congrArg (a :: ·) (rtls_dsts t 1)

theorem rtls_reads {l : List Nat} {i : Nat} {p : Pole} (hp : p ∈ rtlsFrom i l) {r : Nat} (hr : r ∈ aliasReads p) : False := by
  obtain ⟨j, x, _, rfl⟩ := mem_rtlsFrom _ _ hp
  have hr : r ∈ [x].erase x := hr
  simp at hr

theorem movs_static : ∀ (as bs : List Nat) (l : List Pole), movsOf as bs = some l → as.length = bs.length →
    l.filterMap aliasDst = bs ∧ (∀ p ∈ l, ∀ r ∈ aliasReads p, r ∈ as) ∧ ∀ p ∈ l, ∀ x ∈ poleRegs p, x ∈ as ∨ x ∈ bs
  | [], bs, l, h, hl => by
    rw [movsOf] at h
    cases h
    have : bs = [] := List.length_eq_zero_iff.1 hl.symm
    subst this
    exact ⟨rfl, fun p hp => absurd hp List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
  | a :: as, [], l, _, hl => by cases hl
  | a :: as, b :: bs, l, h, hl => by
    rw [movsOf] at h
    obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i1, i2, i3⟩ := movs_static as bs l' h1 (Nat.succ.inj hl)
    refine ⟨?_, fun p hp r hr => ?_, fun p hp x hx => ?_⟩
    · show b :: l'.filterMap aliasDst = _
      rw [i1]
    · rcases List.mem_cons.1 hp with rfl | hp
      · rw [two_reads rfl rfl hr]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (i2 p hp r hr)
    · rcases List.mem_cons.1 hp with rfl | hp
      · have hx : x ∈ [a, b] := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl List.mem_cons_self
        · exact Or.inr List.mem_cons_self
      · exact (i3 p hp x hx).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-! ## The cold call with its `+conv` -/

theorem callS_dst (c : SoftCall) (s d : Nat) : aliasDst (softCallS c s d) = some d := by
  unfold softCallS
  cases c.key with
  | some k => rfl
  | none => cases c.rin <;> rfl

/-- **What the ops of the block `pes` of a call name**: they read `rub` and what they define before, define new
registers, each once, and all registers `pv`. -/
theorem pes_static {e : SoftCall} {r R : Nat} {opt mer pv : List Nat} {movs kon : List Pole}
    (T : Text0 e r R opt mer pv movs kon) (rub : Nat) :
    KonOK (fun x => x = rub) (softCallS e rub (r + 2 * e.ret.size) :: kon) ∧
      ((softCallS e rub (r + 2 * e.ret.size) :: kon).filterMap aliasDst).Nodup ∧
      (∀ d ∈ (softCallS e rub (r + 2 * e.ret.size) :: kon).filterMap aliasDst, r + 2 * e.ret.size ≤ d ∧ d < R) ∧
      (∀ x ∈ pv, x ∈ (softCallS e rub (r + 2 * e.ret.size) :: kon).filterMap aliasDst) ∧
      ∀ p ∈ softCallS e rub (r + 2 * e.ret.size) :: kon, ∀ x ∈ poleRegs p,
        x = rub ∨ (r + 2 * e.ret.size ≤ x ∧ x < R) := by
  obtain ⟨g, g', h, h1, h2⟩ := T.convE
  have hle := T.le
  obtain ⟨s1, s2, s3, s4⟩ := conv_static _ _ _ _ _ _ h T.pvL (by rw [T.pvE]; exact List.nodup_range')
    (fun x hx => by have := T.pvM hx; omega)
  have hd := callS_dst e rub (r + 2 * e.ret.size)
  have ed : (softCallS e rub (r + 2 * e.ret.size) :: kon).filterMap aliasDst =
      (r + 2 * e.ret.size) :: kon.filterMap aliasDst := by rw [List.filterMap_cons, hd]
  have hk : ∀ d ∈ kon.filterMap aliasDst, r + 2 * e.ret.size < d ∧ d < R := fun d hd' => by
    rcases s3 d hd' with c | c
    · have := T.pvM c; omega
    · omega
  refine ⟨⟨fun x hx => two_reads hd (poleRegs_softCallS _ _ _) hx,
    KonOK.mono (fun x hx => Or.inr (by rw [hx]; exact hd)) s1⟩, ?_, ?_, ?_, ?_⟩
  · rw [ed]
    exact List.nodup_cons.2 ⟨fun hm => by have := hk _ hm; omega, s2⟩
  · intro d hd'
    rw [ed] at hd'
    rcases List.mem_cons.1 hd' with c | c
    · omega
    · have := hk d c; omega
  · intro x hx
    rw [ed]
    exact List.mem_cons_of_mem _ (s4 x hx)
  · intro p hp x hx
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [poleRegs_softCallS] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with c | c
      · exact Or.inl c
      · right; omega
    · exact Or.inr (T.konM hp hx)

/-- The ops of the call into other registers read what the call reads, and only the call reads. -/
theorem callAt_reads (u : Nat → Nat) (c : SoftCall) (v pa pb : List Nat) {i : Nat} {op : Pole} {r : Nat}
    (hop : (softCallAt c v pa)[i]? = some op) (hr : r ∈ aliasReads (renPole u op)) :
    i = 0 ∧ r ∈ v.map u ∧ ∃ op0, (softCallAt c v pb)[0]? = some op0 ∧ r ∈ aliasReads (renPole u op0) := by
  have hreads : ∀ d, aliasReads (renPole u (softCallP c v d)) = v.map u := by
    intro d
    rw [renPole_softCallP]
    have hd : aliasDst (softCallP c (v.map u) (u d)) = some (u d) := by
      unfold softCallP
      cases c.key with
      | some k => rfl
      | none => cases c.rin <;> rfl
    unfold aliasReads
    rw [hd, poleRegs_softCallP]
    simp
  cases i with
  | zero =>
    have e : softCallP c v (pa.headD 0) = op := by simpa [softCallAt] using hop
    rw [← e, hreads] at hr
    exact ⟨rfl, hr, softCallP c v (pb.headD 0), rfl, by rw [hreads]; exact hr⟩
  | succ i =>
    have h : op ∈ rtls pa.tail := List.mem_of_getElem? (i := i) (by simpa [softCallAt] using hop)
    obtain ⟨j, x, _, rfl⟩ := mem_rtlsFrom _ _ h
    have hr : r ∈ [u x].erase (u x) := hr
    simp at hr

end Formalization.SkaModel.Total
