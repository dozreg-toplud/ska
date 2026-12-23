import lemmas.Opt.BellsPasses
import lemmas.Total.StrClosedDefs

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (BELLS) through the driver and the compile step (track SC, 2026-12-23)

The walk, the finish and `+optimize` keep "every bell of a call op, of a call end and of a `%hmp` is in `P`"
(`BL.BellsB P`; `lemmas/Run/BellsWalk.lean`, `lemmas/Run/BellsFinish.lean`, `lemmas/Opt/BellsPasses.lean`), from
"every bell of the nomm is in `P`" (`BL.nommOK P`).  This file is the glue to the poke:

* `strBells_iff`: `StrBells P s` is `BL.BellsB P s.blocks`, word for word.
* `nommOK_of_callB`: the bells of a nomm are those `callB` lists; with (CALLS-COVER) the bells of the nomm of an
  entry of the code table are reached from its bell in one step (`callB_reach`).
* `inlinedM_ok`: every bell of `+inlined` of `b` is reached from `b` (a spliced callee is reached, and its bells
  are reached from it: induction on the depth).
* `compileAll_bq`, `compileUnary_bq`, `demandRun_bq`, `demandScc_bq`: the driver (`Drv`, `demandRun`, `demandScc`)
  keeps a predicate `Q` of the entries of `nary.cache` when `member` at `%done` establishes it (`MemQ`).  No return
  theorem is used: the hypothesis is that the run returned.
* `unaryArmX_bells`, `sccArmX_bells`: `+compile-unary` and `+compile-scc` of the instance.
* `stepBells`: the compile step (`+scc-of`, `+compiled-mono` or `+compiled-nary`, `+optimize`), on a hit and on a
  miss of the cache.
* `direBells`, `fullBells`, `fastBells`: the three pokes.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## `StrBells` is `BellsB` -/

theorem opOK_iff {P : Bell → Prop} (p : Pole) :
    BL.opOK P p ↔ ((∀ c, poleCall p = some c → P c.1) ∧ ∀ a, poleMeaf p = some a → P a) := by
  cases p <;> simp [BL.opOK, poleCall, poleMeaf]

theorem finOK_iff {P : Bell → Prop} (t : Termin) : BL.finOK P t ↔ ∀ c, finCall t = some c → P c.1 := by
  cases t <;> simp [BL.finOK, finCall]

/-- **`StrBells P s` is `BL.BellsB P s.blocks`.** -/
theorem strBells_iff {P : Bell → Prop} {s : Straight TM} : StrBells P s ↔ BL.BellsB P s.blocks := by
  constructor
  · intro h o b e
    exact ⟨(finOK_iff _).2 (h o b e).2, fun p hp => (opOK_iff p).2 ((h o b e).1 p hp)⟩
  · intro h o b e
    exact ⟨fun p hp => (opOK_iff p).1 ((h o b e).2 p hp), (finOK_iff _).1 (h o b e).1⟩

/-- (BELLS) of two maps of straights against a code table, in the carried form. -/
def CacheB (code : M Bell (VarEntry M)) (mono nary : M Bell (Straight TM)) : Prop :=
  (∀ b s, Treap.get mono b = some s → BL.BellsB (fun a => CReach code b a) s.blocks) ∧
  (∀ b s, Treap.get nary b = some s → BL.BellsB (fun a => CReach code b a) s.blocks)

theorem cacheBells_iff (st : CSt M TM (JX M Regs) H (CRX M)) :
    CacheBells st ↔ CacheB st.long.code st.cache.mono st.cache.nary :=
  ⟨fun h => ⟨fun b s e => strBells_iff.1 (h.1 b s e), fun b s e => strBells_iff.1 (h.2 b s e)⟩,
    fun h => ⟨fun b s e => strBells_iff.2 (h.1 b s e), fun b s e => strBells_iff.2 (h.2 b s e)⟩⟩

/-- A larger code table reaches more. -/
theorem cacheB_le {code code' : M Bell (VarEntry M)} {mono nary : M Bell (Straight TM)}
    (hold : ∀ b e, Treap.get code b = some e → Treap.get code' b = some e) (h : CacheB code mono nary) :
    CacheB code' mono nary :=
  ⟨fun b s e => BL.BellsB.mono (fun _ ha => creach_le hold ha) (h.1 b s e),
    fun b s e => BL.BellsB.mono (fun _ ha => creach_le hold ha) (h.2 b s e)⟩

/-! ## The bells of a nomm -/

/-- **The bells of a nomm are those `callB` lists.** -/
theorem nommOK_of_callB {P : Bell → Prop} : ∀ nm : Nomm, (∀ k, k ∈ callB nm → P k) → BL.nommOK P nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk])⟩
  | n0 a => intro _; trivial
  | n1 x => intro _; trivial
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none =>
      exact ⟨ihp fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk]),
        fun x hx => nomatch hx⟩
    | some x =>
      obtain ⟨b, key⟩ := x
      exact ⟨ihp fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk]),
        fun x hx => by cases hx; exact h _ (by simp [callB])⟩
  | n3 p ihp => intro h; exact ihp fun k hk => h k (by simp [callB, hk])
  | n4 p ihp => intro h; exact ihp fun k hk => h k (by simp [callB, hk])
  | n5 p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk])⟩
  | n6 p q r ihp ihq ihr =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk]),
      ihr fun k hk => h k (by simp [callB, hk])⟩
  | n7 p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk])⟩
  | n10 ax v q ihv ihq =>
    intro h
    exact ⟨ihv fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk])⟩
  | n11s tag q body ihq => intro h; exact ihq fun k hk => h k (by simp [callB, hk])
  | n11d tag hh q body ihh ihq =>
    intro h
    exact ⟨ihh fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk])⟩
  | n12 p q ihp ihq =>
    intro h
    exact ⟨ihp fun k hk => h k (by simp [callB, hk]), ihq fun k hk => h k (by simp [callB, hk])⟩
  | mean p b q body k ihp ihq =>
    intro h
    exact ⟨h _ (by simp [callB]), ihp fun k hk => h k (by simp [callB, hk]),
      ihq fun k hk => h k (by simp [callB, hk])⟩

theorem nommOK_mono {P Q : Bell → Prop} (hPQ : ∀ a, P a → Q a) : ∀ nm : Nomm, BL.nommOK P nm → BL.nommOK Q nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => intro h; exact ⟨ihp h.1, ihq h.2⟩
  | n0 a => intro _; trivial
  | n1 x => intro _; trivial
  | n2 p q info ihp ihq => intro h; exact ⟨ihp h.1, ihq h.2.1, fun x hx => hPQ _ (h.2.2 x hx)⟩
  | n3 p ihp => intro h; exact ihp h
  | n4 p ihp => intro h; exact ihp h
  | n5 p q ihp ihq => intro h; exact ⟨ihp h.1, ihq h.2⟩
  | n6 p q r ihp ihq ihr => intro h; exact ⟨ihp h.1, ihq h.2.1, ihr h.2.2⟩
  | n7 p q ihp ihq => intro h; exact ⟨ihp h.1, ihq h.2⟩
  | n10 ax v q ihv ihq => intro h; exact ⟨ihv h.1, ihq h.2⟩
  | n11s tag q body ihq => intro h; exact ihq h
  | n11d tag hh q body ihh ihq => intro h; exact ⟨ihh h.1, ihq h.2⟩
  | n12 p q ihp ihq => intro h; exact ⟨ihp h.1, ihq h.2⟩
  | mean p b q body k ihp ihq => intro h; exact ⟨hPQ _ h.1, ihp h.2.1, ihq h.2.2⟩

/-- **The walk of `+inlined` keeps the bells in `P`**, when what it splices at a callee in `P` has its bells in
`P`. -/
theorem inlWalk_ok {P : Bell → Prop} {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rec : Bell → Option Nomm}
    (hrec : ∀ c m, rec c = some m → P c → BL.nommOK P m) :
    ∀ (nm r : Nomm), BL.nommOK P nm → Total.inlWalk T S rec nm = some r → BL.nommOK P r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ihp _ h.1 ha, ihq _ h.2 hd⟩
  | n0 a => intro r _ e; cases e; trivial
  | n1 x => intro r _ e; cases e; trivial
  | n2 p q info ihp ihq =>
    intro r h e
    obtain ⟨p', hp', e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨q', hq', e⟩ := Option.bind_eq_some_iff.1 e
    cases info with
    | none => cases e; exact ⟨ihp _ h.1 hp', ihq _ h.2.1 hq', fun x hx => nomatch hx⟩
    | some x =>
      obtain ⟨c, k⟩ := x
      dsimp only at e
      split at e
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 e
        split
        · exact ⟨ihp _ h.1 hp', ihq _ h.2.1 hq', h.2.2⟩
        · exact ⟨ihp _ h.1 hp', hrec c m hm (h.2.2 _ rfl)⟩
      · cases e; exact ⟨ihp _ h.1 hp', ihq _ h.2.1 hq', h.2.2⟩
  | n3 p ihp =>
    intro r h e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ihp d h hd
  | n4 p ihp =>
    intro r h e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ihp d h hd
  | n5 p q ihp ihq =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ihp _ h.1 ha, ihq _ h.2 hd⟩
  | n6 p q r' ihp ihq ihr =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ihp _ h.1 ha, ihq _ h.2.1 hd, ihr _ h.2.2 hx⟩
  | n7 p q ihp ihq =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ihp _ h.1 ha, ihq _ h.2 hd⟩
  | n10 ax v q ihv ihq =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ihv _ h.1 ha, ihq _ h.2 hd⟩
  | n11s tag q body ihq =>
    intro r h e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ihq d h hd
  | n11d tag hh q body ihh ihq =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ihh _ h.1 ha, ihq _ h.2 hd⟩
  | n12 p q ihp ihq =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ihp _ h.1 ha, ihq _ h.2 hd⟩
  | mean p b q body k ihp ihq =>
    intro r h e
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h.1, ihp _ h.2.1 ha, ihq _ h.2.2 hd⟩

/-- **Every bell of `+inlined` of `b` is reached from `b`** in the call graph: the bells of its own nomm in one
step ((CALLS-COVER)), the bells of a spliced callee from the callee. -/
theorem inlinedM_ok {code : M Bell (VarEntry M)} (hcov : CallsCover code) {T : Drv.Tab} (hT : T.code = realOf code)
    (S : Bell → List Bell × List Bell) :
    ∀ (n : Nat) (b : Bell) (m : Nomm), Total.inlinedM T S n b = some m → BL.nommOK (fun a => CReach code b a) m
  | 0, _, _, h => nomatch h
  | n + 1, b, m, h => by
    simp only [Total.inlinedM] at h
    obtain ⟨nm, hnm, hw⟩ := Option.bind_eq_some_iff.1 h
    rw [hT] at hnm
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hnm
    exact inlWalk_ok
      (fun c m' hm' hc => nommOK_mono (fun a ha => hc.trans ha) _ (inlinedM_ok hcov hT S n c m' hm')) _ _
      (nommOK_of_callB _ fun k hk => callB_reach hcov he hk) hw

/-! ## The driver -/

/-- **`member` at `%done` gives a straight with `Q`**, at the nomm the table gives the bell. -/
def MemQ (T : Drv.Tab) (Q : Bell → Straight TM → Prop) : Prop :=
  ∀ (env : CallEnv) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd) (top : NeedOrd)
    (out : MemOut TM), T.inl b = some nm → memberDone env (sndOf T.code) b nm keep was prev top = some out →
    Q b out.str

section
variable {T : Drv.Tab} {Q : Bell → Straight TM → Prop}

theorem doneMember_bq (hQ : MemQ T Q) {scc : List Bell} {keep : Bool} {b : Bell} {ml : Drv.Tbl NeedOrd}
    {c : Drv.Cache} {r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache} (h : Drv.doneMember T scc keep b ml c = some r) :
    r.2.2.nary = c.nary ∧ Q b r.1.str := by
  unfold Drv.doneMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨nm, hnm, o, ho, rfl⟩ := h
  exact ⟨rfl, hQ _ _ _ _ _ _ _ _ hnm ho⟩

theorem finalOne_bq (hQ : MemQ T Q) {scc : List Bell} {keep : Bool} (x : Drv.FinSt) (b : Bell) (x' : Drv.FinSt)
    (hx : NaryQ Q x.2.1 ∧ NaryQ Q x.2.2.1.nary) (h : Drv.finalOne T scc keep x b = some x') :
    NaryQ Q x'.2.1 ∧ NaryQ Q x'.2.2.1.nary := by
  unfold Drv.finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  obtain ⟨hn, hq⟩ := doneMember_bq hQ hs
  refine ⟨fun k s hg => ?_, ?_⟩
  · have hg' : Drv.get (Drv.put x.2.1 b o.str) k = some s := hg
    by_cases e : b = k
    · subst e
      rw [get_put_self] at hg'
      cases hg'
      exact hq
    · rw [get_put_ne _ e] at hg'
      exact hx.1 k s hg'
  · show NaryQ Q c'.nary
    rw [show c'.nary = x.2.2.1.nary from hn]
    exact hx.2

theorem final_bq (hQ : MemQ T Q) {scc : List Bell} {keep : Bool} {ml : Drv.Tbl NeedOrd} {c : Drv.Cache}
    {log : List Drv.Ev} {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hc : NaryQ Q c.nary)
    (h : Drv.final T scc keep ml c log = some r) : NaryQ Q r.1 ∧ NaryQ Q r.2.1.nary := by
  unfold Drv.final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, rfl⟩ := h
  have hh : NaryQ Q fin1 ∧ NaryQ Q c1.nary :=
    Drv.foldlM_inv (Drv.finalOne T scc keep) (fun x => NaryQ Q x.2.1 ∧ NaryQ Q x.2.2.1.nary)
      (fun s a s' hs hh => finalOne_bq hQ s a s' hs hh) scc (ml, [], c, log) _ ⟨(fun _ _ h => nomatch h), hc⟩ hf
  refine ⟨hh.1, fun k s hg => ?_⟩
  have hg' : Drv.get (fin1 ++ c1.nary) k = some s := hg
  rw [get_append] at hg'
  cases h1 : Drv.get fin1 k with
  | some v => rw [h1] at hg'; cases hg'; exact hh.1 k _ h1
  | none => rw [h1] at hg'; exact hh.2 k s hg'

/-- **`Drv.compileScc` keeps `Q` of `nary.cache`**, and the straights it hands back have it. -/
theorem compileScc_bq (hQ : MemQ T Q) {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hc : NaryQ Q c.nary)
    (h : Drv.compileScc T fuel scc order c log = some r) : NaryQ Q r.1 ∧ NaryQ Q r.2.1.nary := by
  unfold Drv.compileScc at h
  by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    cases h
    exact ⟨get_cachedQ hc scc, hc⟩
  · rw [if_neg hall] at h
    by_cases hal : Drv.alone T scc = true
    · rw [if_pos hal] at h
      exact final_bq hQ hc h
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : m.2.1.nary = c.nary :=
        Drv.foldlM_inv (Drv.mayOne T scc) (fun y => y.2.1.nary = c.nary)
          (fun s a s' hs hh => (mayOne_nary hh).trans hs) order ([], c, log) m rfl hm
      have h2 : x.2.1.nary = m.2.1.nary := sweepLoop_nary fuel _ ([], m.2.1, m.2.2) x hx
      exact final_bq hQ (by rw [h2, h1]; exact hc) hf

/-- **`Drv.compileAll` keeps `Q` of `nary.cache`.** -/
theorem compileAll_bq (hQ : MemQ T Q) {fuel : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev) (r : Drv.Cache × List Drv.Ev), NaryQ Q c.nary →
    Drv.compileAll T fuel l c log = some r → NaryQ Q r.1.nary
  | [], c, log, r, hc, h => by
    simp only [Drv.compileAll, Option.some.injEq] at h
    subst h
    exact hc
  | (scc, order) :: l, c, log, r, hc, h => by
    simp only [Drv.compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    exact compileAll_bq hQ l _ _ r (compileScc_bq hQ hc h1).2 h2

/-- **`Drv.compileUnary` keeps `Q` of `nary.cache`**, and the straight by subject has `Q'` when `unaryDone` of the
code of the bell has. -/
theorem compileUnary_bq (hQ : MemQ T Q) {Q' : Straight TM → Prop} {func : Bell}
    (hU : ∀ (env : CallEnv) (nm : Nomm) (s : Straight TM), T.code func = some nm →
      unaryDone env (sndOf T.code) nm = some s → Q' s)
    {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {u : Straight TM × Drv.Cache × List Drv.Ev} (hc : NaryQ Q c.nary)
    (h : Drv.compileUnary T fuel scc order func c log = some u) : Q' u.1 ∧ NaryQ Q u.2.1.nary := by
  unfold Drv.compileUnary at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨nm, hnm, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨hU _ nm s hnm hs, (compileScc_bq hQ hc hr).2⟩

/-- **`+compile-unary` on demand keeps `Q` of `nary.cache`.** -/
theorem demandRun_bq (hQ : MemQ T Q) {Q' : Straight TM → Prop} {func : Bell}
    (hU : ∀ (env : CallEnv) (nm : Nomm) (s : Straight TM), T.code func = some nm →
      unaryDone env (sndOf T.code) nm = some s → Q' s)
    {n : Nat} {pl : List (List Bell × List Bell)} {cands scc order : List Bell} {c : Drv.Cache}
    {u : Straight TM × Drv.Cache × List Drv.Ev} (hc : NaryQ Q c.nary)
    (h : demandRun T n pl cands scc order func c = some u) : Q' u.1 ∧ NaryQ Q u.2.1.nary := by
  unfold demandRun at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u0, hu0, rfl⟩ := Option.map_eq_some_iff.1 h
  have hq' : Drv.compileAll T n pl c [] = some q.1 := by
    rw [← compileAllD_fst, hq]
    rfl
  obtain ⟨a, b⟩ := compileUnary_bq hQ hU (compileAll_bq hQ pl c [] q.1 hc hq') hu0
  exact ⟨a, naryQ_prune _ b⟩

/-- **`+compile-scc` on demand keeps `Q` of `nary.cache`.** -/
theorem demandScc_bq (hQ : MemQ T Q) {n : Nat} {pl : List (List Bell × List Bell)} {roots : List Bell}
    {c : Drv.Cache} {u : Drv.Cache × List Drv.Ev} (hc : NaryQ Q c.nary)
    (h : demandScc T n pl roots c = some u) : NaryQ Q u.1.nary := by
  unfold demandScc at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have hq' : Drv.compileAll T n pl c [] = some q.1 := by
    rw [← compileAllD_fst, hq]
    rfl
  exact naryQ_prune _ (compileAll_bq hQ pl c [] q.1 hc hq')

end

/-! ## The instance -/

/-- **`member` on the table of the instance**: the bells of the straight of `k` are reached from `k`. -/
theorem memQ_tabX {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm}
    {sc : Bell → List Bell} (hcov : CallsCover L.code) (hinl : InlInv L j inl) (hT : SccT L.code sc) :
    MemQ (tabX sccFuelX L j sccs scc inl) (fun k s => BL.BellsB (fun a => CReach L.code k a) s.blocks) := by
  intro env b nm keep was prev top out hnm ho
  have hnm' : (Treap.get inl b).or ((tabX0 sccFuelX L j sccs scc).inl b) = some nm := hnm
  have hok : BL.nommOK (fun a => CReach L.code b a) nm := by
    cases hg : Treap.get inl b with
    | some n =>
      rw [hg] at hnm'
      have e : some n = some nm := hnm'
      cases e
      exact inlinedM_ok (T := tab0X L j) hcov rfl _ _ b _ (hinl sc hT b _ hg)
    | none =>
      rw [hg] at hnm'
      have h2 : Total.inlinedM (tab0X L j) (ordX sccFuelX L j sccs scc) ((Treap.tap L.code).length + 1) b
          = some nm := hnm'
      exact inlinedM_ok (T := tab0X L j) hcov rfl _ _ b nm h2
  exact BL.memberDone_bells hok (CReach.refl b) ho

/-- **The code by subject on the table of the instance**: the bells of the straight are reached from `func`. -/
theorem unaryQ_tabX {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {inl : M Bell Nomm}
    (hcov : CallsCover L.code) (func : Bell) (env : CallEnv) (nm : Nomm) (s : Straight TM)
    (hnm : (tabX sccFuelX L j sccs scc inl).code func = some nm)
    (hs : unaryDone env (sndOf (tabX sccFuelX L j sccs scc inl).code) nm = some s) :
    BL.BellsB (fun a => CReach L.code func a) s.blocks := by
  have hnm' : (Treap.get L.code func).map (·.nomm) = some nm := hnm
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hnm'
  exact BL.unaryDone_bells (nommOK_of_callB _ fun k hk => callB_reach hcov he hk) hs

/-- **`+compile-unary` of the instance**: the bells of the straight by subject are reached from `func`; the
`nary.cache` it leaves keeps (BELLS); `mono.cache` is not written. -/
theorem unaryArmX_bells {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit} {func : Bell}
    {sc : Bell → List Bell} (hcov : CallsCover L.code) (hinl : InlInv L j c.rest.inl) (hT : SccT L.code sc)
    (hq : ∀ k s, Treap.get c.nary k = some s → BL.BellsB (fun a => CReach L.code k a) s.blocks) {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX (unaFuelX sccFuelX) func scc L j h c = some u) :
    BL.BellsB (fun a => CReach L.code func a) u.1.1.blocks ∧
      (∀ k s, Treap.get u.2.nary k = some s → BL.BellsB (fun a => CReach L.code k a) s.blocks) ∧
      u.2.mono = c.mono := by
  unfold unaryArmX at hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
  unfold unaryRunX at hw
  obtain ⟨a, b⟩ := demandRun_bq (Q' := fun s => BL.BellsB (fun a => CReach L.code func a) s.blocks)
    (memQ_tabX hcov hinl hT) (unaryQ_tabX hcov func) (naryQ_tap hq) hw
  exact ⟨a, writeBack_q hq b, rfl⟩

/-- **`+compile-scc` of the instance**: the straights it hands back and the `nary.cache` it leaves keep (BELLS);
`mono.cache` is not written. -/
theorem sccArmX_bells {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {sc : Bell → List Bell} (hcov : CallsCover L.code) (hinl : InlInv L j c.rest.inl) (hT : SccT L.code sc)
    (hq : ∀ k s, Treap.get c.nary k = some s → BL.BellsB (fun a => CReach L.code k a) s.blocks) {h : H}
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)}
    (hu : sccArmX sccFuelX (sccCFuelX sccFuelX) scc L j h c = some u) :
    (∀ k s, Treap.get u.1 k = some s → BL.BellsB (fun a => CReach L.code k a) s.blocks) ∧
      (∀ k s, Treap.get u.2.nary k = some s → BL.BellsB (fun a => CReach L.code k a) s.blocks) ∧
      u.2.mono = c.mono := by
  unfold sccArmX at hu
  split at hu
  · cases hu
    exact ⟨fun k s hk => by simp [Treap.get_empty] at hk, hq, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold sccRunX at hw
    have b := demandScc_bq (memQ_tabX hcov hinl hT) (naryQ_tap hq) hw
    exact ⟨fun k s hk => b k s (readMembers_get hk), writeBack_q hq b, rfl⟩

/-! ## The compile step -/

/-- What the compile step reads of the invariant of the state. -/
structure StepFacts (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  cover : CallsCover st.long.code
  callsIn : CallsIn st.long.code
  sccs : SccsOK st.long.code st.cache.sccs
  inl : InlInv st.long st.jets st.cache.rest.inl

/-- **The compile step keeps (BELLS)**: the bells of the straight it returns are reached from its bell, on a hit
of a cache (by (BELLS) of the cache) and on a miss (by the driver), through `+optimize`; the two caches behind it
keep (BELLS). -/
theorem stepBells {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {st : CSt M TM (JX M R) H (CRX M)}
    (hF : StepFacts st) (hC : CacheB st.long.code st.cache.mono st.cache.nary) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A (optArm passesH) st b m = some p) :
    BL.BellsB (fun a => CReach st.long.code b a) p.1.blocks ∧
      CacheB st.long.code p.2.cache.mono p.2.cache.nary := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', hs', h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hF.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hF.sccs.closed hF.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hF.sccs hF.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hF.inl
  suffices hs : BL.BellsB (fun a => CReach st.long.code b a) p0.1.blocks ∧
      CacheB st.long.code p0.2.mono p0.2.nary from ⟨BL.optArm_bells hs.1 hs', hs.2⟩
  cases m with
  | true =>
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact ⟨hC.1 b s0 hs0, hC⟩
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      obtain ⟨h1, h2, h3⟩ :=
        unaryArmX_bells (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hF.cover hinl1 hT0
          hC.2 hu
      refine ⟨h1, fun k s hk => ?_, h2⟩
      have hk' : Treap.get (Treap.put u.2.mono b u.1.1) k = some s := hk
      rw [Treap.get_put] at hk'
      split at hk'
      · rename_i e
        cases hk'
        subst e
        exact h1
      · rw [h3] at hk'
        exact hC.1 k s hk'
  | false =>
    simp only [Bool.false_eq_true, if_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact ⟨hC.2 b s0 hs0, hC⟩
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨h1, h2, h3⟩ :=
        sccArmX_bells (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hF.cover hinl1 hT0
          hC.2 hu
      refine ⟨h1 b s0 hs0, fun k s hk => ?_, h2⟩
      have hk' : Treap.get u.2.mono k = some s := hk
      rw [h3] at hk'
      exact hC.1 k s hk'

/-! ## The three pokes -/

/-- **A `%dire` poke keeps (BELLS)**: the bells of the straight it returns are reached from its bell, and the
caches behind it keep `CacheBells`. -/
theorem direBells {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RGN st) (hC : CacheBells st)
    {b0 : Bell} {m : Bool} {b : Bell} {c : Straight TM} {new : Noun} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF A (optArm passesH) st (Ovum.dire b0 m) = some (Prod.ir b c new, st')) :
    StrBells (fun a => CReach st'.long.code b a) c ∧ CacheBells st' := by
  simp only [pokeSF] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  have hl := step_long hp1
  have hJ := hI.inv.inv.inv
  obtain ⟨h1, h2⟩ := stepBells hA ⟨hJ.cover, hJ.callsIn, hJ.sccs, hJ.inl⟩ ((cacheBells_iff st).1 hC) hp1
  rw [cacheBells_iff, strBells_iff, hl]
  exact ⟨h1, h2⟩

/-- **A `%full` poke keeps (BELLS)**: the scan grows the code table (what was reached is reached), then the
compile step. -/
theorem fullBells (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXN (M := M) (H := H) lib RGN st) (hC : CacheBells st)
    {s f : Noun} {b : Bell} {c : Straight TM} {new : Noun} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.full s f) = some (Prod.ir b c new, st')) :
    StrBells (fun a => CReach st'.long.code b a) c ∧ CacheBells st' := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hk' : scanArmX env (jetX XN) fold frozen (anaFuel env (regX XN)) bakeFuel XN s f st.long st.jets st.hot
      = some r := hk
  have hJ := hI.inv.inv.inv
  obtain ⟨hB, hcov, hin, -, -, hold, -, -⟩ :=
    scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hJ.flags hk'
  have hS := sccsOK_scan hJ.sccs hold
  have hinl : InlInv r.2.1 r.2.2.1 st.cache.rest.inl :=
    inlInv_scan hJ.scan.invB hJ.callsIn hB hcov hold hJ.inl
  have hC1 : CacheB r.2.1.code st.cache.mono st.cache.nary := cacheB_le hold ((cacheBells_iff st).1 hC)
  split at hp
  · rename_i out hout
    have e : (Option.none : Option (Straight TM)) = some out := hout
    cases e
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    have hl := step_long hp1
    obtain ⟨h1, h2⟩ := stepBells (stepArms_I A0 env fold frozen)
      (st := ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M Regs) H (CRX M)))
      ⟨hcov, hin, hS, hinl⟩ hC1 hp1
    rw [cacheBells_iff, strBells_iff, hl]
    exact ⟨h1, h2⟩

/-- **A `%fast` poke keeps `CacheBells`**: the two caches are kept or emptied, the code table is not written. -/
theorem fastBells (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    {st : CSt M TM (JX M Regs) H (CRX M)} (hC : CacheBells st) {reset : Bool} {q : Noun} {out : Prod TM}
    {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.fast reset q) = some (out, st')) :
    CacheBells st' := by
  simp only [pokeSF] at hp
  obtain ⟨x, hx, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hx' : fastPokeN st reset q = some x := hx
  rcases fastPokeN_cache hx' with e | e
  · refine ⟨fun b s hb => ?_, fun b s hb => ?_⟩
    · have hb' : Treap.get x.2.mono b = some s := hb
      rw [e] at hb'
      exact hC.1 b s hb'
    · have hb' : Treap.get x.2.nary b = some s := hb
      rw [e] at hb'
      exact hC.2 b s hb'
  · refine ⟨fun b s hb => ?_, fun b s hb => ?_⟩
    · have hb' : Treap.get x.2.mono b = some s := hb
      rw [e] at hb'
      simp [dropCache, Treap.get_empty] at hb'
    · have hb' : Treap.get x.2.nary b = some s := hb
      rw [e] at hb'
      simp [dropCache, Treap.get_empty] at hb'

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.stepBells
#print axioms Formalization.SkaModel.Total.direBells
#print axioms Formalization.SkaModel.Total.fullBells
#print axioms Formalization.SkaModel.Total.fastBells
