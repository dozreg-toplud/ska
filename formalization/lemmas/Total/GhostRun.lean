import lemmas.Fin.FinShapeStart
import lemmas.Total.EnvCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The run of the driver at the ghost table (track TOT, run twenty-three, task 4)

The model cuts the cache behind a compile (`pruneC`), so an entry that stays can lose the need of a bell that its
compile read, and FIN's `NaryOK (tabNeed c) ..` of the cache of the state is false after a cut (run twenty-one,
section 24.3 of the report).  The ghost route of ruling R1 keeps `NaryOK` at a table `Q` that is never cut.  This
file has the step of that table over ONE run of the driver:

* `naryOK_of_run_made`: FIN's `naryOK_of_run_start` WITHOUT its premise `hold`, at an entry that the run made (the
  start cache has no straight at the bell).  It is the second case of FIN's proof, word for word; `hold` is read
  only in the first case.
* `naryOK_ghost_step`: with a ghost table `Q` that holds the start cache and has `RunSpec.NaryOK` at its own needs, the
  table "the cache behind the run, then `Q`" (`gjoin`) has `RunSpec.NaryOK` at its own needs, at every entry.  FIN's
  `RunSpec.NaryOK` is monotone in the need function (`naryOK_mono`), so the only premise beside FIN's is
  **`NeedSame`**: a bell that the run compiled and that `Q` has gets the NEED that `Q` has.
* `SccCong`, a `def`, NOT proved: the statement asked of track FIN from which `NeedSame` is to come.  One level
  above `envCong`: `Drv.compileScc` of an SCC that the cache does not hold gives the same straights, and the same
  sure needs of the members, under two tables and two caches that read alike at the members and at the bells that
  the members' nomms call.  (The model's `order` is a function of the table at the members and of the SCC,
  `sccOrd`; so the same `order` on both sides.)  The lift from `SccCong` to `NeedSame` of a run (the list, the
  provenance of the entries of `Q`) is this track's and is not done.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.Compiler (TreapMap)

variable {gul : Noun}

/-! ## FIN's theorem without `hold`, at an entry the run made -/

/-- **`RunSpec.NaryOK` of an entry that the run made**, at the needs of the cache behind the run: FIN's
`naryOK_of_run_start` without `hold`. -/
theorem naryOK_of_run_made {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {sccs : List (List Bell)}
    (hfl : PokeF.sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0) (hr0 : Drv.ReadOK (gul := gul) T c0)
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {b : Bell} {nm : Nomm} {s : Straight TM}
    (hg : Drv.get c.nary b = some s) (hnew : Drv.get c0.nary b = Option.none) (hinl : T.inl b = some nm)
    (hcl : ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ e ∈ log, e.kind = Kind.done → e.b = b → ∀ (out : MemOut TM) (pes : Option NeedOrd)
      (S : MemberSteps (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true) :
    RunSpec.NaryOK (gul := gul) (Drv.tabNeed c) T.code b nm s := by
  rcases compileAll_src_start h b s hg with ho | ⟨e, he, hk, hb, nm', out, hnm', hm, rfl⟩
  · rw [hnew] at ho
    cases ho
  · rw [hinl] at hnm'
    cases hnm'
    subst hb
    obtain ⟨hcok, hlok⟩ := compileAll_ok l _ _ c log hc0 (fun _ h => by cases h) h
    have htab : TabAt T (Drv.tabNeed c) e := compileAll_tab_start hhot htb hls hcov hpart hw hc0 h e he hk
    obtain ⟨henv, hsr⟩ := env_of_run_stat_start
      ⟨fun b nd hb => (by rw [hhot b] at hb; cases hb), fun b nd hb => (by rw [hhot b] at hb; cases hb)⟩
      hc hn hfl hf hi htb (fun so hso => (hcov so hso).mem) hls hc0 hr0 h e he
    obtain ⟨sf, hc'⟩ := hcl e he hk rfl
    have htb' : Drv.tabNeed c e.b = some out.str.need := by unfold Drv.tabNeed; rw [hg]; rfl
    have hcong : ∀ a ∈ callsOf nm, (if a = e.b then Drv.tabNeed c e.b else (e.env T).need a) = (e.env T).need a := by
      intro a ha
      by_cases hab : a = e.b
      · subst hab
        rw [if_pos rfl]
        obtain ⟨nd, h1, h2⟩ := htab.2 nm hinl ha
        rw [h1, h2]
      · rw [if_neg hab]
    have hm' : memberDone (ovr (e.env T) e.b (Drv.tabNeed c e.b)) (sndOf T.code) e.b nm e.keep (Drv.get e.c.sure e.b)
        (Drv.get e.ml e.b) NeedOrd.none = some out := by
      unfold ovr
      rw [memberDone_cong _ _ _ _ _ _ _ _ _ hcong]
      exact hm
    refine ⟨ovr (e.env T) e.b (Drv.tabNeed c e.b), sndOf T.code, sf, e.keep, _, _, _, out, ?_, ?_, hsr, hc', hm', rfl,
      fun pes S => ?_⟩
    · intro a nd hn'
      rw [ovr_need] at hn'
      by_cases hab : a = e.b
      · rw [if_pos hab] at hn'; rw [hab]; exact hn'
      · rw [if_neg hab] at hn'; exact htab.1 a nd hab hn'
    · refine envOK_ovr henv hsr (fun n hn' => ?_) (cacheOK_sure (hlok e he).c e.b)
      rw [htb'] at hn'
      cases hn'
      exact hcok.nary e.b out.str hg
    · exact ⟨hrest e he hk rfl out pes S, fun _ => by rw [ovr_need, if_pos rfl]; exact htb'⟩

/-! ## The step of the ghost table -/

/-- **The ghost table behind a run**: the straights of the cache behind the run, then those of the ghost table. -/
def gjoin (c Q : Drv.Tbl (Straight TM)) (b : Bell) : Option (Straight TM) := (Drv.get c b).or (Drv.get Q b)

/-- The needs of a ghost table. -/
def gneed (G : Bell → Option (Straight TM)) (a : Bell) : Option NeedOrd := (G a).map (·.need)

/-- **A bell that the run compiled again gets the need the ghost table has.**  A PREMISE of the step; to come from
`SccCong` below. -/
def NeedSame (c : Drv.Tbl (Straight TM)) (Q : Bell → Option (Straight TM)) : Prop :=
  ∀ b s s', Drv.get c b = some s → Q b = some s' → s.need = s'.need

/-- The needs of the ghost table are needs of the joined table, under `NeedSame`. -/
theorem gneed_join {c Q : Drv.Tbl (Straight TM)} (hs : NeedSame c (Drv.get Q)) :
    ∀ a nd, gneed (Drv.get Q) a = some nd → gneed (gjoin c Q) a = some nd := by
  intro a nd ha
  unfold gneed at ha ⊢
  obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ha
  unfold gjoin
  cases hca : Drv.get c a with
  | none => rw [Option.or, hs']; rfl
  | some s =>
    rw [Option.or]
    show some s.need = some s'.need
    rw [hs a s s' hca hs']

/-- The needs of the cache behind the run are needs of the joined table. -/
theorem tabNeed_join (c : Drv.Cache) (Q : Drv.Tbl (Straight TM)) :
    ∀ a nd, Drv.tabNeed c a = some nd → gneed (gjoin c.nary Q) a = some nd := by
  intro a nd ha
  unfold Drv.tabNeed at ha
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 ha
  unfold gneed gjoin
  rw [hs]
  rfl

/-- **The step of the ghost table over one run of the driver.**  `Q` holds the start cache (`hsub`) and has
`RunSpec.NaryOK` at its own needs (`hQ`); the run compiles again no bell at another need (`hsame`).  Then every entry of
the joined table has `RunSpec.NaryOK` at the needs of the joined table.  The premises `hcl`, `hrest` are FIN's, asked
at the bells the run made. -/
theorem naryOK_ghost_step {T : Drv.Tab} (hhot : ∀ a, T.hot a = Option.none) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : PokeF.FlagTab} {sccs : List (List Bell)}
    (hfl : PokeF.sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hi : InlAnnot T) {fuel : Nat} {l : List (List Bell × List Bell)} {c0 c : Drv.Cache}
    {log : List Drv.Ev} (htb : Total.TabOK T) (hls : ListStat T l c0)
    (hcov : ∀ so ∈ l, SccCov T so) (hpart : ListPart l) (hw : ∀ so ∈ l, Whole c0 so.1)
    (hc0 : Drv.CacheOK c0) (hr0 : Drv.ReadOK (gul := gul) T c0)
    (h : Drv.compileAll T fuel l c0 [] = some (c, log)) {Q : Drv.Tbl (Straight TM)}
    (hsub : ∀ b s, Drv.get c0.nary b = some s → Drv.get Q b = some s)
    (hQ : ∀ b s nm, Drv.get Q b = some s → T.inl b = some nm → RunSpec.NaryOK (gul := gul) (gneed (Drv.get Q)) T.code b nm s)
    (hsame : NeedSame c.nary (Drv.get Q))
    (hcl : ∀ b nm, Drv.get c0.nary b = Option.none → T.inl b = some nm → ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∃ sf, Cls (gul := gul) (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ b nm, Drv.get c0.nary b = Option.none → T.inl b = some nm → ∀ e ∈ log, e.kind = Kind.done → e.b = b →
      ∀ (out : MemOut TM) (pes : Option NeedOrd)
        (S : MemberSteps (ovr (e.env T) b (Drv.tabNeed c b)) (sndOf T.code) b nm pes out.str),
        capeNorm S.cape = true) :
    ∀ b s nm, gjoin c.nary Q b = some s → T.inl b = some nm →
      RunSpec.NaryOK (gul := gul) (gneed (gjoin c.nary Q)) T.code b nm s := by
  have hkeep := compileAll_keep hhot htb l _ _ c log hls hcov hpart hw hc0 (fun _ h => by cases h)
    (fun _ h => by cases h) h
  intro b s nm hg hinl
  unfold gjoin at hg
  cases hcb : Drv.get c.nary b with
  | none =>
    rw [hcb, Option.or] at hg
    exact naryOK_mono (hQ b s nm hg hinl) (gneed_join hsame)
  | some s1 =>
    rw [hcb, Option.or] at hg
    cases hg
    cases h0 : Drv.get c0.nary b with
    | some s0 =>
      have h1 := hkeep b s0 h0
      rw [hcb] at h1
      cases h1
      exact naryOK_mono (hQ b s nm (hsub b s h0) hinl) (gneed_join hsame)
    | none =>
      exact naryOK_mono
        (naryOK_of_run_made hhot hc hn hfl hf hi htb hls hcov hpart hw hc0 hr0 h hcb h0 hinl (hcl b nm h0 hinl)
          (hrest b nm h0 hinl))
        (tabNeed_join c Q)

/-! ## The statement asked of track FIN: the congruence of `+compile-scc` -/

/-- **Two tables of the driver read alike at the bells `bs`**: the fields that a compile of a member reads at the
member and at a called bell, and the code table through `+sound-far` from a nomm that calls only bells of `bs`. -/
structure TabAgree (bs : List Bell) (T T' : Drv.Tab) : Prop where
  inl : ∀ b ∈ bs, T'.inl b = T.inl b
  flag : ∀ b ∈ bs, T'.flag b = T.flag b
  cole : ∀ b ∈ bs, T'.cole b = T.cole b
  hot : ∀ b ∈ bs, T'.hot b = T.hot b
  calls : ∀ b ∈ bs, T'.calls b = T.calls b
  code : ∀ (m : Nomm) (nd : NeedOrd), (∀ x ∈ callB m, x ∈ bs) → soundFar T'.code 3 m nd = soundFar T.code 3 m nd
  /-- `+mean-konst` at the bell (round of 2026-12-22, track RN1: it runs `+eval-finalized` on the bell's entry
  of the code table). -/
  konst : ∀ b ∈ bs, Drv.konstOf T' b = Drv.konstOf T b

/-- **Two caches read alike at the bells `bs`**: the need of the straight by arguments, and the sure need. -/
structure CacheAgree (bs : List Bell) (c c' : Drv.Cache) : Prop where
  need : ∀ b ∈ bs, Drv.tabNeed c' b = Drv.tabNeed c b
  sure : ∀ b ∈ bs, Drv.get c'.sure b = Drv.get c.sure b

/-- **The bells that the compile of an SCC reads**: its members and the bells that their inlined nomms call. -/
def sccBells (T : Drv.Tab) (scc : List Bell) : List Bell :=
  scc ++ scc.flatMap fun b => ((T.inl b).map callB).getD []

/-- **(SCC-CONG), the congruence of `+compile-scc` at the bells it reads.**  NOT proved; asked of track FIN.  An SCC
that the first cache does not hold whole (so the driver compiles it), compiled under two tables and two caches
that read alike at `sccBells`, with the same two orders and any two fuels: the same straights of the members, and
the same sure needs of the members behind the compile. -/
def SccCong : Prop :=
  ∀ (T T' : Drv.Tab) (fuel fuel' : Nat) (scc order : List Bell) (c c' : Drv.Cache) (log log' : List Drv.Ev)
    (r r' : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev),
    TabAgree (sccBells T scc) T T' → CacheAgree (sccBells T scc) c c' →
    scc.all (fun b => (Drv.get c.nary b).isSome) = false →
    Drv.compileScc T fuel scc order c log = some r → Drv.compileScc T' fuel' scc order c' log' = some r' →
    r'.1 = r.1 ∧ ∀ b ∈ scc, Drv.get r'.2.1.sure b = Drv.get r.2.1.sure b

end Formalization.SkaModel.Total
