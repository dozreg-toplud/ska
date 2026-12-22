import lemmas.Fin.FinEnvCong
import lemmas.Fin.FinShapeTab

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (SCC-CONG): the congruence of `+compile-scc` at the bells it reads (track FIN, run fourteen)

One level above `envCong` (`FinEnvCong.lean`): `Drv.compileScc` of an SCC that the cache does not hold whole gives
the same straights, and the same sure needs of the members, under two tables and two caches that read alike at the
members and at the bells that the members' inlined nomms call (`sccBells`), with the same two orders and ANY two
fuels.

THE STATEMENT is the totality track's `Total.SccCong` of `lemmas/Total/GhostRun.lean` (branch
`dozreg/formalization-ska-tot2`, commit `45c0f333`), a `def` there, not proved.  That file is not in this tree, so
`TabAgree`, `CacheAgree` and `sccBells` are stated here again with the same text, in the namespace `Drv`.

ONE HYPOTHESIS MORE than that text: **`∀ b ∈ order, b ∈ scc`**.  The sweeps (`%may` and `%must`) walk `order`, not
`scc`: they read `T.inl`, `T.calls` and `sure.cache` at every bell of `order`, and the agreement is stated at
`sccBells T scc` alone, so a bell of `order` outside the SCC is read where nothing is known.  The hypothesis is
`SccCov.ord` of `FinShapeCover.lean` (`sccCov_scan` for the table of the scan, from `sccOrd_mem`).  `SccCong` below
is the totality track's text with this hypothesis; `sccCong : SccCong` is the theorem.

THE TWO FUELS need no monotonicity lemma: the sweep loop is walked by induction on the first fuel with the second
general; both runs return, so neither fuel is `0` where the other makes a sweep, and the two loops stop at the same
sweep because the tick state (`Tick`) of the two runs is the same.

A STRONGER FORM, `compileScc_cong`: the agreement of the tables and of the caches at ANY set of bells `bs` that
holds `sccBells T scc`; the caches behind the two compiles read alike at `bs` again (need and sure, at every bell
of `bs`), so the statement can be walked along a list of SCCs.  `sccCong` is its case `bs = sccBells T scc`.

WHAT THE TWO RUNS SHARE (the relation the folds carry): `map-local`, the tick state of the sweep loop, the
straights made by the final pass, and the caches up to `CacheAgree` at `sccBells`.  The logs differ (an event
records the cache it was run in); nothing reads them.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Total (callB)
open Formalization.Compiler (TreapMap)

/-! ## The statement (the text of the totality track) -/

/-- **Two tables of the driver read alike at the bells `bs`**: the fields that a compile of a member reads at the
member and at a called bell, and the code table through `+sound-far` from a nomm that calls only bells of `bs`.
(The text of `Total.TabAgree`.) -/
structure TabAgree (bs : List Bell) (T T' : Tab) : Prop where
  inl : ∀ b ∈ bs, T'.inl b = T.inl b
  flag : ∀ b ∈ bs, T'.flag b = T.flag b
  cole : ∀ b ∈ bs, T'.cole b = T.cole b
  hot : ∀ b ∈ bs, T'.hot b = T.hot b
  calls : ∀ b ∈ bs, T'.calls b = T.calls b
  code : ∀ (m : Nomm) (nd : NeedOrd), (∀ x ∈ callB m, x ∈ bs) → soundFar T'.code 3 m nd = soundFar T.code 3 m nd
  /-- `+mean-konst` at the bell (round of 2026-12-22, track RN1: it runs `+eval-finalized` on the bell's entry
  of the code table). -/
  konst : ∀ b ∈ bs, Drv.konstOf T' b = Drv.konstOf T b

/-- **Two caches read alike at the bells `bs`**: the need of the straight by arguments, and the sure need.
(The text of `Total.CacheAgree`.) -/
structure CacheAgree (bs : List Bell) (c c' : Cache) : Prop where
  need : ∀ b ∈ bs, tabNeed c' b = tabNeed c b
  sure : ∀ b ∈ bs, get c'.sure b = get c.sure b

/-- **The bells that the compile of an SCC reads**: its members and the bells that their inlined nomms call.
(The text of `Total.sccBells`.) -/
def sccBells (T : Tab) (scc : List Bell) : List Bell :=
  scc ++ scc.flatMap fun b => ((T.inl b).map callB).getD []

/-- **(SCC-CONG), the congruence of `+compile-scc` at the bells it reads.**  The text of `Total.SccCong` with one
hypothesis more: the bells of `order` are members of the SCC.  Proved below: `sccCong`. -/
def SccCong : Prop :=
  ∀ (T T' : Tab) (fuel fuel' : Nat) (scc order : List Bell) (c c' : Cache) (log log' : List Ev)
    (r r' : Tbl (Straight TM) × Cache × List Ev),
    TabAgree (sccBells T scc) T T' → CacheAgree (sccBells T scc) c c' →
    (∀ b ∈ order, b ∈ scc) →
    scc.all (fun b => (get c.nary b).isSome) = false →
    compileScc T fuel scc order c log = some r → compileScc T' fuel' scc order c' log' = some r' →
    r'.1 = r.1 ∧ ∀ b ∈ scc, get r'.2.1.sure b = get r.2.1.sure b

/-! ## The bells of an SCC -/

theorem mem_sccBells_self {T : Tab} {scc : List Bell} {b : Bell} (hb : b ∈ scc) : b ∈ sccBells T scc :=
  List.mem_append_left _ hb

theorem mem_sccBells_call {T : Tab} {scc : List Bell} {b x : Bell} {nm : Nomm} (hb : b ∈ scc)
    (hi : T.inl b = some nm) (hx : x ∈ callB nm) : x ∈ sccBells T scc := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, ?_⟩)
  rw [hi]
  exact hx

/-! ## The two environments of a compile -/

/-- The agreement of two environments of `+run-shape` at a set of bells is the agreement at every smaller one. -/
theorem ShapeAgree.mono {bs bs' : List Bell} {senv senv' : ShapeEnv} (h : ShapeAgree bs senv senv')
    (hs : ∀ b ∈ bs', b ∈ bs) : ShapeAgree bs' senv senv' :=
  ⟨fun b hb => h.need b (hs b hb), fun b hb => h.sure b (hs b hb), fun b hb => h.jet b (hs b hb),
    fun b hb => h.pure b (hs b hb), fun m nd hm => h.cod m nd (fun x hx => hs x (hm x hx)),
    fun b hb => h.konst b (hs b hb)⟩

/-- `+callee-need` under two tables and two caches that read alike. -/
theorem needOf_agree {bs : List Bell} {T T' : Tab} {c c' : Cache} (HT : TabAgree bs T T')
    (HC : CacheAgree bs c c') (scc : List Bell) (ml top : Tbl NeedOrd) (x : Bell) (hx : x ∈ bs) :
    needOf T' scc ml top c' x = needOf T scc ml top c x := by
  have h0 : (get c'.nary x).map (·.need) = (get c.nary x).map (·.need) := HC.need x hx
  unfold needOf
  rw [HT.hot x hx, h0]

/-- `b-sur` under two tables and two caches that read alike. -/
theorem sureOf_agree {bs : List Bell} {T T' : Tab} {c c' : Cache} (HT : TabAgree bs T T')
    (HC : CacheAgree bs c c') (x : Bell) (hx : x ∈ bs) : sureOf T' c' x = sureOf T c x := by
  unfold sureOf
  rw [HT.hot x hx, HC.sure x hx]

/-- The environments of `+run-shape` of the two runs read alike. -/
theorem senvOf_agree {bs : List Bell} {T T' : Tab} {c c' : Cache} (HT : TabAgree bs T T')
    (HC : CacheAgree bs c c') (scc : List Bell) (ml top : Tbl NeedOrd) :
    ShapeAgree bs (senvOf T scc ml top c) (senvOf T' scc ml top c') where
  need := needOf_agree HT HC scc ml top
  sure := fun x hx => by
    show (get c'.sure x).getD NeedOrd.none = (get c.sure x).getD NeedOrd.none
    rw [HC.sure x hx]
  jet := fun x hx => by
    show (T'.hot x).isSome = (T.hot x).isSome
    rw [HT.hot x hx]
  pure := HT.flag
  cod := HT.code
  konst := fun x hx => by
    show konS T' x = konS T x
    unfold konS
    rw [HT.konst x hx]

/-- The call environments of the two runs, with their `snd`, read alike. -/
theorem envOf_agree {bs : List Bell} {T T' : Tab} {c c' : Cache} (HT : TabAgree bs T T')
    (HC : CacheAgree bs c c') (scc : List Bell) (ml top : Tbl NeedOrd) :
    CallAgree bs (envOf T scc ml top c) (envOf T' scc ml top c') (sndOf T.code) (sndOf T'.code) where
  need := needOf_agree HT HC scc ml top
  sure := sureOf_agree HT HC
  pure := fun x hx => by
    show (T'.flag x).getD false = (T.flag x).getD false
    rw [HT.flag x hx]
  ring := HT.cole
  cod := HT.flag
  sof := fun m p q b nd hb hm hp hq => by
    show sofTestS (sndOf T'.code) T'.flag (sureOf T' c') m p q b nd
      = sofTestS (sndOf T.code) T.flag (sureOf T c) m p q b nd
    simp only [sofTestS, sndOf]
    rw [HT.code m nd hm, sureOf_agree HT HC b hb, hinted_agree p (fun x hx => HT.flag x (hp x hx)),
      hinted_agree q (fun x hx => HT.flag x (hq x hx))]
  snd := fun m nd hm => by
    unfold sndOf
    rw [HT.code m nd hm]
  konst := fun x hx => by
    show (konstOf T' x).getD Option.none = (konstOf T x).getD Option.none
    rw [HT.konst x hx]

/-! ## The caches behind a compile -/

/-- The agreement of two caches after the same sure need is put at a bell. -/
theorem cacheAgree_put {bs : List Bell} {c c' : Cache} (HC : CacheAgree bs c c') (b : Bell) (v : NeedOrd) :
    CacheAgree bs { c with sure := put c.sure b v } { c' with sure := put c'.sure b v } where
  need := fun x hx => HC.need x hx
  sure := fun x hx => by
    show get (put c'.sure b v) x = get (put c.sure b v) x
    rw [get_put, get_put, HC.sure x hx]

/-- The agreement of two caches after the same straights are put in front of `nary.cache`. -/
theorem cacheAgree_nary {bs : List Bell} {c c' : Cache} (HC : CacheAgree bs c c') (fin : Tbl (Straight TM)) :
    CacheAgree bs { c with nary := fin ++ c.nary } { c' with nary := fin ++ c'.nary } where
  need := fun x hx => by
    have h0 : (get c'.nary x).map (·.need) = (get c.nary x).map (·.need) := HC.need x hx
    show (get (fin ++ c'.nary) x).map (·.need) = (get (fin ++ c.nary) x).map (·.need)
    rw [get_append, get_append]
    cases get fin x with
    | none => exact h0
    | some v => rfl
  sure := fun x hx => HC.sure x hx

/-! ## One member -/

/-- **`member` in a sweep, under two tables and two caches that read alike**: the same output, the same
`map-local`, and caches that read alike again. -/
theorem sweepMember_cong {T T' : Tab} {scc bs : List Bell} {c c' : Cache} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs)
    (HT : TabAgree bs T T') (HC : CacheAgree bs c c') (must keep : Bool) (top ml : Tbl NeedOrd) {b : Bell} (hb : b ∈ scc)
    {o o' : SweepOut} {ml1 ml1' : Tbl NeedOrd} {c1 c1' : Cache}
    (h : sweepMember T scc must keep top b ml c = some (o, ml1, c1))
    (h' : sweepMember T' scc must keep top b ml c' = some (o', ml1', c1')) :
    o' = o ∧ ml1' = ml1 ∧ CacheAgree bs c1 c1' := by
  unfold sweepMember at h h'
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h h'
  obtain ⟨nm, hi, w, hw, e1, e2, e3⟩ := h
  obtain ⟨nm', hi', w', hw', e1', e2', e3'⟩ := h'
  rw [HT.inl b (hsub _ (mem_sccBells_self hb)), hi] at hi'
  have en : nm = nm' := Option.some.inj hi'
  rw [← en, memberSweep_agree _ _ b nm must keep _ _ _
    ((senvOf_agree HT HC scc ml top).mono (fun x hx => hsub _ (mem_sccBells_call hb hi hx))),
    HC.sure b (hsub _ (mem_sccBells_self hb)), hw] at hw'
  have ew : w = w' := Option.some.inj hw'
  rw [← e1, ← e2, ← e3, ← e1', ← e2', ← e3', ← ew]
  exact ⟨rfl, rfl, cacheAgree_put HC b _⟩

/-- **`member` at `%done`, under two tables and two caches that read alike.** -/
theorem doneMember_cong {T T' : Tab} {scc bs : List Bell} {c c' : Cache} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs)
    (HT : TabAgree bs T T') (HC : CacheAgree bs c c') (keep : Bool) (ml : Tbl NeedOrd) {b : Bell} (hb : b ∈ scc)
    {o o' : MemOut TM} {ml1 ml1' : Tbl NeedOrd} {c1 c1' : Cache}
    (h : doneMember T scc keep b ml c = some (o, ml1, c1))
    (h' : doneMember T' scc keep b ml c' = some (o', ml1', c1')) :
    o' = o ∧ ml1' = ml1 ∧ CacheAgree bs c1 c1' := by
  unfold doneMember at h h'
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h h'
  obtain ⟨nm, hi, w, hw, e1, e2, e3⟩ := h
  obtain ⟨nm', hi', w', hw', e1', e2', e3'⟩ := h'
  rw [HT.inl b (hsub _ (mem_sccBells_self hb)), hi] at hi'
  have en : nm = nm' := Option.some.inj hi'
  have hsb : ∀ x ∈ b :: callB nm, x ∈ bs := fun x hx => by
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]
      exact hsub _ (mem_sccBells_self hb)
    · exact hsub _ (mem_sccBells_call hb hi hx)
  rw [← en, memberDone_agree _ _ _ _ b nm keep _ _ _ ((envOf_agree HT HC scc ml []).mono hsb),
    HC.sure b (hsub _ (mem_sccBells_self hb)), hw] at hw'
  have ew : w = w' := Option.some.inj hw'
  rw [← e1, ← e2, ← e3, ← e1', ← e2', ← e3', ← ew]
  exact ⟨rfl, rfl, cacheAgree_put HC b _⟩

/-! ## The folds -/

/-- A relation between two folds, whose step may use that the element is of the list; both folds return. -/
theorem foldlM_rel {σ σ' α : Type} (f : σ → α → Option σ) (f' : σ' → α → Option σ') (R : σ → σ' → Prop) :
    ∀ (l : List α) (s r : σ) (s' r' : σ'),
      (∀ s s' a t t', a ∈ l → R s s' → f s a = some t → f' s' a = some t' → R t t') → R s s' →
      l.foldlM f s = some r → l.foldlM f' s' = some r' → R r r'
  | [], s, r, s', r', _, hs, h, h' => by
    rw [List.foldlM_nil] at h h'
    cases h
    cases h'
    exact hs
  | a :: l, s, r, s', r', hf, hs, h, h' => by
    rw [List.foldlM_cons] at h h'
    cases e : f s a with
    | none => rw [e] at h; cases h
    | some t =>
      cases e' : f' s' a with
      | none => rw [e'] at h'; cases h'
      | some t' =>
        rw [e] at h
        rw [e'] at h'
        exact foldlM_rel f f' R l t r t' r' (fun s s' a t t' ha => hf s s' a t t' (List.mem_cons_of_mem _ ha))
          (hf s s' a t t' List.mem_cons_self hs e e') h h'

/-- The states of a sweep of the two runs: the same `map-local`, caches that read alike. -/
abbrev SwRel (bs : List Bell) (x x' : SwSt) : Prop := x'.1 = x.1 ∧ CacheAgree bs x.2.1 x'.2.1

/-- The states of the sweep loop, and of the final pass, of the two runs: the same tick state (the same straights
made), the same `map-local`, caches that read alike. -/
abbrev StRel {α : Type} (bs : List Bell) (x x' : α × Tbl NeedOrd × Cache × List Ev) : Prop :=
  x'.1 = x.1 ∧ x'.2.1 = x.2.1 ∧ CacheAgree bs x.2.2.1 x'.2.2.1

/-- The states of the final pass of the two runs. -/
abbrev FinRel (bs : List Bell) (x x' : FinSt) : Prop :=
  x'.1 = x.1 ∧ x'.2.1 = x.2.1 ∧ CacheAgree bs x.2.2.1 x'.2.2.1

/-- One member of the `%may` sweep. -/
theorem mayOne_cong {T T' : Tab} {scc bs : List Bell} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs) (HT : TabAgree bs T T') {b : Bell}
    (hb : b ∈ scc) {ml : Tbl NeedOrd} {c c' : Cache} {lg lg' : List Ev} (HC : CacheAgree bs c c')
    {t t' : SwSt} (h : mayOne T scc (ml, c, lg) b = some t) (h' : mayOne T' scc (ml, c', lg') b = some t') :
    SwRel bs t t' := by
  simp only [mayOne, Option.map_eq_some_iff] at h h'
  obtain ⟨⟨o, ml1, c1⟩, hm, rfl⟩ := h
  obtain ⟨⟨o', ml1', c1'⟩, hm', rfl⟩ := h'
  obtain ⟨-, e2, HC2⟩ := sweepMember_cong hsub HT HC false false [] ml hb hm hm'
  exact ⟨e2, HC2⟩

/-- `dirty` of a member in a `%must` sweep. -/
def swDirty (T : Tab) (scc : List Bell) (st : Tick) (b : Bell) : Bool :=
  match get st.ran b with
  | Option.none => true
  | some r => (kids T scc b).any fun k => decide (r ≤ (get st.chg k).getD 0)

/-- `free` of a member in a `%must` sweep. -/
def swFree (st : Tick) (b : Bell) : Bool :=
  match get st.ran b with
  | Option.none => true
  | some l => decide (l ≤ st.ned)

/-- The tick state behind a member of a `%must` sweep. -/
def swTick (st : Tick) (prev : Option NeedOrd) (b : Bell) (o : SweepOut) : Tick :=
  let t := st.tick + 1
  let nee : Bool := match prev with
    | Option.none => true
    | some n => n != o.need
  ⟨true, t, if nee then t else st.ned, put st.ran b t, if o.chg then put st.chg b t else st.chg⟩

/-- `sweepOne` by its parts. -/
theorem sweepOne_eq (T : Tab) (scc : List Bell) (top : Tbl NeedOrd) (x : Tick × SwSt) (b : Bell) :
    sweepOne T scc top x b =
      if !swDirty T scc x.1 b then some x else
        (sweepMember T scc true (!swFree x.1 b) top b x.2.1 x.2.2.1).map fun (o, ml', c') =>
          (swTick x.1 (get x.2.1 b) b o, ml', c',
            ⟨scc, x.2.1, top, x.2.2.1, b, Kind.must, !swFree x.1 b⟩ :: x.2.2.2) := rfl

/-- The callees of a member in the SCC, under two tables that read alike. -/
theorem kids_agree {bs : List Bell} {T T' : Tab} (HT : TabAgree bs T T') (scc : List Bell) {b : Bell}
    (hb : b ∈ bs) : kids T' scc b = kids T scc b := by
  unfold kids
  rw [HT.calls b hb]

/-- One member of a `%must` sweep. -/
theorem sweepOne_cong {T T' : Tab} {scc bs : List Bell} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs) (HT : TabAgree bs T T')
    (top : Tbl NeedOrd) {b : Bell} (hb : b ∈ scc) {st : Tick} {ml : Tbl NeedOrd} {c c' : Cache}
    {lg lg' : List Ev} (HC : CacheAgree bs c c') {t t' : Tick × SwSt}
    (h : sweepOne T scc top (st, ml, c, lg) b = some t) (h' : sweepOne T' scc top (st, ml, c', lg') b = some t') :
    StRel bs t t' := by
  rw [sweepOne_eq] at h h'
  have hd : swDirty T' scc st b = swDirty T scc st b := by
    unfold swDirty
    rw [kids_agree HT scc (hsub _ (mem_sccBells_self hb))]
  simp only [hd] at h h'
  cases hdd : swDirty T scc st b with
  | false =>
    simp only [hdd, Bool.not_false, if_true, Option.some.injEq] at h h'
    subst h
    subst h'
    exact ⟨rfl, rfl, HC⟩
  | true =>
    simp only [hdd, Bool.not_true, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h h'
    obtain ⟨⟨o, ml1, c1⟩, hm, rfl⟩ := h
    obtain ⟨⟨o', ml1', c1'⟩, hm', rfl⟩ := h'
    obtain ⟨eo, e2, HC2⟩ := sweepMember_cong hsub HT HC true _ top ml hb hm hm'
    subst eo
    subst e2
    exact ⟨rfl, rfl, HC2⟩

/-- A step of a fold over related states, from the step at states given by their parts. -/
theorem stRel_parts {α : Type} {bs : List Bell} {P : (α × Tbl NeedOrd × Cache × List Ev) →
    (α × Tbl NeedOrd × Cache × List Ev) → Prop}
    (H : ∀ (a : α) (ml : Tbl NeedOrd) (c c' : Cache) (lg lg' : List Ev), CacheAgree bs c c' →
      P (a, ml, c, lg) (a, ml, c', lg')) :
    ∀ s s', StRel bs s s' → P s s' := by
  intro s s' hs
  obtain ⟨a, ml, c, lg⟩ := s
  obtain ⟨a', ml', c', lg'⟩ := s'
  have e1 : a' = a := hs.1
  have e2 : ml' = ml := hs.2.1
  have HC : CacheAgree bs c c' := hs.2.2
  rw [e1, e2]
  exact H a ml c c' lg lg' HC

/-- **The sweep loop** of the two runs, with any two fuels: the state it hands to the final pass. -/
theorem sweepLoop_cong {T T' : Tab} {scc order bs : List Bell} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs) (HT : TabAgree bs T T')
    (horder : ∀ b ∈ order, b ∈ scc) (top : Tbl NeedOrd) :
    ∀ (k k' : Nat) (st : Tick) (x x' r r' : SwSt), SwRel bs x x' →
      sweepLoop T scc order top k st x = some r → sweepLoop T' scc order top k' st x' = some r' →
      SwRel bs r r' := by
  intro k
  induction k with
  | zero =>
    intro k' st x x' r r' _ h _
    rw [sweepLoop] at h
    cases h
  | succ k ih =>
    intro k' st x x' r r' hx h h'
    cases k' with
    | zero =>
      rw [sweepLoop] at h'
      cases h'
    | succ k' =>
      rw [sweepLoop] at h h'
      simp only [Option.bind_eq_some_iff] at h h'
      obtain ⟨y, hf, h⟩ := h
      obtain ⟨y', hf', h'⟩ := h'
      have hy : StRel bs y y' :=
        foldlM_rel (sweepOne T scc top) (sweepOne T' scc top) (StRel bs) order (st, x) y (st, x') y'
          (fun s s' a t t' ha hs =>
            stRel_parts (P := fun s s' => sweepOne T scc top s a = some t → sweepOne T' scc top s' a = some t' →
                StRel bs t t')
              (fun _ _ _ _ _ _ HC e e' => sweepOne_cong hsub HT top (horder a ha) HC e e') s s' hs)
          ⟨rfl, hx.1, hx.2⟩ hf hf'
      obtain ⟨sy, mly, cy, lgy⟩ := y
      obtain ⟨sy', mly', cy', lgy'⟩ := y'
      have e1 : sy' = sy := hy.1
      have e2 : mly' = mly := hy.2.1
      have HCy : CacheAgree bs cy cy' := hy.2.2
      rw [e1, e2] at h'
      cases ha : sy.any with
      | false =>
        simp only [ha, Bool.not_false, if_true, Option.some.injEq] at h h'
        subst h
        subst h'
        exact hx
      | true =>
        simp only [ha, Bool.not_true, Bool.false_eq_true, if_false] at h h'
        exact ih k' _ (mly, cy, lgy) (mly, cy', lgy') r r' ⟨rfl, HCy⟩ h h'

/-- One member of the final pass. -/
theorem finalOne_cong {T T' : Tab} {scc bs : List Bell} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs) (HT : TabAgree bs T T') (keep : Bool)
    {b : Bell} (hb : b ∈ scc) {fin : Tbl (Straight TM)} {ml : Tbl NeedOrd} {c c' : Cache} {lg lg' : List Ev}
    (HC : CacheAgree bs c c') {t t' : FinSt}
    (h : finalOne T scc keep (ml, fin, c, lg) b = some t) (h' : finalOne T' scc keep (ml, fin, c', lg') b = some t') :
    FinRel bs t t' := by
  simp only [finalOne, Option.map_eq_some_iff] at h h'
  obtain ⟨⟨o, ml1, c1⟩, hm, rfl⟩ := h
  obtain ⟨⟨o', ml1', c1'⟩, hm', rfl⟩ := h'
  obtain ⟨eo, e2, HC2⟩ := doneMember_cong hsub HT HC keep ml hb hm hm'
  subst eo
  subst e2
  exact ⟨rfl, rfl, HC2⟩

/-- **`final`** of the two runs: the same straights, caches that read alike. -/
theorem final_cong {T T' : Tab} {scc bs : List Bell} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs) (HT : TabAgree bs T T') (keep : Bool)
    (ml : Tbl NeedOrd) {c c' : Cache} (HC : CacheAgree bs c c') {lg lg' : List Ev}
    {r r' : Tbl (Straight TM) × Cache × List Ev} (h : final T scc keep ml c lg = some r)
    (h' : final T' scc keep ml c' lg' = some r') :
    r'.1 = r.1 ∧ CacheAgree bs r.2.1 r'.2.1 := by
  simp only [final, Option.map_eq_some_iff] at h h'
  obtain ⟨⟨ml1, fin, c1, lg1⟩, hf, rfl⟩ := h
  obtain ⟨⟨ml1', fin', c1', lg1'⟩, hf', rfl⟩ := h'
  have hr : FinRel bs (ml1, fin, c1, lg1) (ml1', fin', c1', lg1') :=
    foldlM_rel (finalOne T scc keep) (finalOne T' scc keep) (FinRel bs) scc (ml, [], c, lg)
      (ml1, fin, c1, lg1) (ml, [], c', lg') (ml1', fin', c1', lg1')
      (fun s s' a t t' ha hs e e' => by
        obtain ⟨m, f, cc, l⟩ := s
        obtain ⟨m', f', cc', l'⟩ := s'
        have e1 : m' = m := hs.1
        have e2 : f' = f := hs.2.1
        have HC' : CacheAgree bs cc cc' := hs.2.2
        rw [e1, e2] at e'
        exact finalOne_cong hsub HT keep ha HC' e e')
      ⟨rfl, rfl, HC⟩ hf hf'
  have e2 : fin' = fin := hr.2.1
  have HC1 : CacheAgree bs c1 c1' := hr.2.2
  rw [e2]
  exact ⟨rfl, cacheAgree_nary HC1 fin⟩

/-! ## The SCC -/

theorem all_congr_mem {α : Type} (p q : α → Bool) : ∀ l : List α, (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons]
    rw [h a List.mem_cons_self, all_congr_mem p q l (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- `done` of `+compile-scc-in` under two tables that read alike at the members. -/
theorem alone_agree {T T' : Tab} {scc bs : List Bell} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs) (HT : TabAgree bs T T') :
    alone T' scc = alone T scc := by
  cases scc with
  | nil => rfl
  | cons b l =>
    cases l with
    | nil =>
      simp only [alone]
      rw [kids_agree HT [b] (hsub _ (mem_sccBells_self List.mem_cons_self))]
    | cons b2 l2 => rfl

/-- **The congruence of `+compile-scc` at any set of bells that holds the bells it reads**: an SCC that the first
cache does not hold whole, compiled under two tables and two caches that read alike at `bs ⊇ sccBells T scc`, with
the same two orders (the bells of `order` members of the SCC) and any two fuels: the same straights of the
members, and the caches behind the two compiles read alike at `bs` again (so the statement can be walked along a
list of SCCs). -/
theorem compileScc_cong {T T' : Tab} {fuel fuel' : Nat} {scc order bs : List Bell} {c c' : Cache}
    {log log' : List Ev} {r r' : Tbl (Straight TM) × Cache × List Ev} (hsub : ∀ x ∈ sccBells T scc, x ∈ bs)
    (HT : TabAgree bs T T') (HC : CacheAgree bs c c') (horder : ∀ b ∈ order, b ∈ scc)
    (hnot : scc.all (fun b => (get c.nary b).isSome) = false)
    (h : compileScc T fuel scc order c log = some r) (h' : compileScc T' fuel' scc order c' log' = some r') :
    r'.1 = r.1 ∧ CacheAgree bs r.2.1 r'.2.1 := by
  have hnot' : scc.all (fun b => (get c'.nary b).isSome) = false := by
    rw [← hnot]
    refine all_congr_mem _ _ scc (fun b hb => ?_)
    have h0 : (get c'.nary b).map (·.need) = (get c.nary b).map (·.need) :=
      HC.need b (hsub _ (mem_sccBells_self hb))
    have h1 := congrArg Option.isSome h0
    simpa using h1
  have hn : ¬ (scc.all (fun b => (get c.nary b).isSome) = true) := by
    rw [hnot]
    exact Bool.false_ne_true
  have hn' : ¬ (scc.all (fun b => (get c'.nary b).isSome) = true) := by
    rw [hnot']
    exact Bool.false_ne_true
  unfold compileScc at h h'
  rw [if_neg hn] at h
  rw [if_neg hn', alone_agree hsub HT] at h'
  by_cases hal : alone T scc = true
  · rw [if_pos hal] at h h'
    exact final_cong hsub HT false [] HC h h'
  · rw [if_neg hal] at h h'
    simp only [Option.bind_eq_some_iff] at h h'
    obtain ⟨m, hmay, x, hx, hf⟩ := h
    obtain ⟨m', hmay', x', hx', hf'⟩ := h'
    have hm : SwRel bs m m' :=
      foldlM_rel (mayOne T scc) (mayOne T' scc) (SwRel bs) order ([], c, log) m ([], c', log') m'
        (fun s s' a t t' ha hs e e' => by
          obtain ⟨ml, cc, l⟩ := s
          obtain ⟨ml', cc', l'⟩ := s'
          have e1 : ml' = ml := hs.1
          have HC' : CacheAgree bs cc cc' := hs.2
          rw [e1] at e'
          exact mayOne_cong hsub HT (horder a ha) HC' e e')
        ⟨rfl, HC⟩ hmay hmay'
    obtain ⟨m1, mc, mlg⟩ := m
    obtain ⟨m1', mc', mlg'⟩ := m'
    have e1 : m1' = m1 := hm.1
    have HCm : CacheAgree bs mc mc' := hm.2
    rw [e1] at hx'
    have hxx : SwRel bs x x' :=
      sweepLoop_cong hsub HT horder m1 fuel fuel' _ ([], mc, mlg) ([], mc', mlg') x x' ⟨rfl, HCm⟩ hx hx'
    obtain ⟨x1, xc, xlg⟩ := x
    obtain ⟨x1', xc', xlg'⟩ := x'
    have e2 : x1' = x1 := hxx.1
    have HCx : CacheAgree bs xc xc' := hxx.2
    rw [e2] at hf'
    exact final_cong hsub HT true x1 HCx hf hf'

/-- **(SCC-CONG)**: `+compile-scc` of an SCC that the cache does not hold whole, under two tables and two caches
that read alike at the members and at the bells their inlined nomms call, with the same two orders (the bells of
`order` members of the SCC) and any two fuels: the same straights of the members, and the same sure needs of the
members behind the compile. -/
theorem sccCong : SccCong := by
  intro T T' fuel fuel' scc order c c' log log' r r' HT HC horder hnot h h'
  obtain ⟨e, HC2⟩ := compileScc_cong (fun _ hx => hx) HT HC horder hnot h h'
  exact ⟨e, fun b hb => HC2.sure b (mem_sccBells_self hb)⟩

end Drv
end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec.Drv
#print axioms sweepMember_cong
#print axioms doneMember_cong
#print axioms sweepLoop_cong
#print axioms final_cong
#print axioms compileScc_cong
#print axioms sccCong
end Axioms
