import lemmas.Run.LawsSix
import lemmas.Run.Model.Ska.NommA
import lemmas.Ska.MinkTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The oracle of the laws, by fuel (`OracleAt`), and the subject that `+soft-cons` rebuilds (`Reb`)

Moved here from `lemmas/Fin/FinProgDef.lean` on 2026-12-20 (track FIN, run seven), the same text and the same
names, so that (RUN) (`LawRun.lean` and its family in `lemmas/RunS`) can name them: (RUN) takes `OracleAt w.O code
env.need fuel 0` in place of `OracleOK w.O code env.need`, with `fuel` the fuel of the law.  Why the old predicate
could not stay is in `lemmas/Fin/FinOracleGap.lean` (two witnesses); what stayed behind in `FinProgDef.lean` is
`Reb.sameOn` and `OracleOK.toAt` (they read `sameOn_refl` and `sameAnswer_trans` of `lemmas/RunS`) and the laws
`FinAt`, `FinMonoAt`.  New here: `OracleAt.pred`, `OracleAt.one`, `OracleAt.oneS` (steps of `weaken`, for the
sub-nomm of a case of (RUN)), and `OracleSame`: clause (a) of `OracleBlind`, the ONE hypothesis that (SOFT-EMIT)
still takes beside `OracleAt` (the open point of the re-index, see its docstring). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The subject that `+soft-cons` rebuilds -/

/-- **`y` is `x` rebuilt for the need `nd` under the sock `k`** (`+soft-cons`, Hoon 5808 to 5829; `subjectOf`,
`Run/RunSoft.lean`): at a leaf that the need does not have, the noun itself (a noun that was tried is whole in its
source) or the data of the sock there (Hoon 5820 to 5822: "the noun of its bell, which has what the bell knows,
and elsewhere what nothing reads"); at a pair, the noun whole or a cell of its halves rebuilt; elsewhere (a
register of the need, an atom where the need has a pair) the noun itself. -/
def Reb : NeedOrd → Sock → Noun → Noun → Prop
  | NeedOrd.none, k, x, y => y = x ∨ ∃ c d, k = Sock.mk c d ∧ y = d
  | NeedOrd.pair p q, k, Noun.cell a b, y =>
      y = C a b ∨ ∃ c e, y = C c e ∧ Reb p (So.hed k) a c ∧ Reb q (So.tel k) b e
  | NeedOrd.pair _ _, _, Noun.atom a, y => y = Noun.atom a
  | NeedOrd.this, _, x, y => y = x
  | NeedOrd.both _ _, _, x, y => y = x
  | NeedOrd.lax _ _, _, x, y => y = x

theorem Reb.refl : ∀ (nd : NeedOrd) (k : Sock) (x : Noun), Reb nd k x x
  | NeedOrd.none, _, _ => Or.inl rfl
  | NeedOrd.pair _ _, _, Noun.cell _ _ => Or.inl rfl
  | NeedOrd.pair _ _, _, Noun.atom _ => rfl
  | NeedOrd.this, _, _ => rfl
  | NeedOrd.both _ _, _, _ => rfl
  | NeedOrd.lax _ _, _, _ => rfl

/-- The data of a sock fits the sock when anything does. -/
theorem fitsCape_data : ∀ {c : Cape} {d x : Noun}, FitsCape c d x → FitsCape c d d
  | Cape.yes, _, _, _ => rfl
  | Cape.no, _, _, _ => trivial
  | Cape.cell _ _, _, _, h => by
    cases h with
    | inl h => exact Or.inl h
    | inr h =>
      obtain ⟨dh, dt, nh, nt, rfl, rfl, hh, ht⟩ := h
      exact Or.inr ⟨dh, dt, dh, dt, rfl, rfl, fitsCape_data hh, fitsCape_data ht⟩

theorem fitsCape_no : ∀ {c : Cape}, c.isNo = true → ∀ d n, FitsCape c d n
  | Cape.yes, h, _, _ => by simp [Cape.isNo] at h
  | Cape.no, _, _, _ => trivial
  | Cape.cell _ _, h, _, _ => Or.inl h

/-- The head of a cell that fits a sock fits the head of the sock, and so does the tail. -/
theorem fits_hed_tel {k : Sock} {a b : Noun} (h : SkaModel.Fits k (C a b)) :
    SkaModel.Fits (So.hed k) a ∧ SkaModel.Fits (So.tel k) b := by
  cases k with
  | void => exact h.elim
  | mk c d =>
    cases c with
    | no => exact ⟨trivial, trivial⟩
    | yes =>
      have h' : C a b = d := h
      subst h'
      exact ⟨rfl, rfl⟩
    | cell ch ct =>
      cases d with
      | atom n => exact ⟨trivial, trivial⟩
      | cell dh dt =>
        cases h with
        | inl h =>
          have h2 : ch.isNo = true ∧ ct.isNo = true := by simpa using h
          exact ⟨fitsCape_no h2.1 _ _, fitsCape_no h2.2 _ _⟩
        | inr h =>
          obtain ⟨dh', dt', nh, nt, e1, e2, hh, ht⟩ := h
          cases e1; cases e2
          exact ⟨hh, ht⟩

/-- A cell of nouns that fit the halves of a sock fits the sock, when some cell does. -/
theorem fits_cell {k : Sock} {a b c e : Noun} (h : SkaModel.Fits k (C a b)) (hc : SkaModel.Fits (So.hed k) c)
    (he : SkaModel.Fits (So.tel k) e) : SkaModel.Fits k (C c e) := by
  cases k with
  | void => exact h.elim
  | mk cp d =>
    cases cp with
    | no => exact trivial
    | yes =>
      have h' : C a b = d := h
      subst h'
      have hc' : c = a := hc
      have he' : e = b := he
      subst hc'; subst he'
      rfl
    | cell ch ct =>
      cases h with
      | inl h => exact Or.inl h
      | inr h =>
        obtain ⟨dh, dt, nh, nt, e1, e2, _, _⟩ := h
        subst e1
        exact Or.inr ⟨dh, dt, c, e, rfl, rfl, hc, he⟩

/-- **A rebuilt subject fits the sock** when the subject does. -/
theorem Reb.fits : ∀ {nd : NeedOrd} {k : Sock} {x y : Noun}, SkaModel.Fits k x → Reb nd k x y → SkaModel.Fits k y
  | NeedOrd.none, k, x, y, hx, h => by
    cases h with
    | inl h => subst h; exact hx
    | inr h =>
      obtain ⟨c, d, rfl, rfl⟩ := h
      exact fitsCape_data hx
  | NeedOrd.pair p q, k, Noun.cell a b, y, hx, h => by
    cases h with
    | inl h => subst h; exact hx
    | inr h =>
      obtain ⟨c, e, rfl, hc, he⟩ := h
      obtain ⟨ha, hb⟩ := fits_hed_tel hx
      exact fits_cell hx (Reb.fits ha hc) (Reb.fits hb he)
  | NeedOrd.pair _ _, _, Noun.atom _, _, hx, h => by
    have h' : _ = Noun.atom _ := h
    subst h'; exact hx
  | NeedOrd.this, _, _, _, hx, h => by
    have h' : _ = _ := h
    subst h'; exact hx
  | NeedOrd.both _ _, _, _, _, hx, h => by
    have h' : _ = _ := h
    subst h'; exact hx
  | NeedOrd.lax _ _, _, _, _, hx, h => by
    have h' : _ = _ := h
    subst h'; exact hx

/-! ## 2. The oracle of the laws, by fuel -/

/-- **The oracle answers as the reference, below a fuel.**  The clauses of `OracleOK`, restricted: (i) to the
subjects that fit the bell; (ii) to the scry gate `0`; (iii) to the calls by arguments and the indirect calls that
the reference runs with less than `n` fuel, and the calls by subject that it runs with less than `n + k`.

* `args`: the first half of the first clause of `OracleOK`.
* `subj`: (ORACLE-S), `OracleSub`: the code by subject on every subject that fits.
* `soft`: `OracleBlind` (a) with `OracleSub`, on the pairs that are asked: the code by subject on the subject `y`
  that `+soft-cons` rebuilds of `x` (`Reb`) answers as the reference on `x`.
* `nok`: the second clause of `OracleOK`.
* `trace`: `OracleBlind` (b), as it is: at every gate, on every call. -/
structure OracleAt (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (n k : Nat) (gul : Noun := A 0) :
    Prop where
  args : ∀ st b nm x vals t r m, m < n → code b = some nm → SkaModel.Fits b.less x →
    (need b).bind (fun nd => split nd x) = some vals → nommF libT gul code m t x nm = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st))
  subj : ∀ st b nm x t r m, m < n + k → code b = some nm → SkaModel.Fits b.less x →
    nommF libT gul code m t x nm = some r → sameAnswer (O.call st b true [x] t gul) (some (r, st))
  soft : ∀ st b nm nd x y t r m, m < n + k → code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    nommF libT gul code m t x nm = some r → sameAnswer (O.call st b true [y] t gul) (some (r, st))
  nok : ∀ st u f r m, m < n → minkF libT gul m [] u f = some r → O.nok st u f gul = some (r, st)
  trace : ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- A smaller fuel, a smaller bound of the calls by subject: a weaker predicate. -/
theorem OracleAt.weaken {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {n k n' k' : Nat}
    (h : OracleAt (gul := gul) O code need n k) (hn : n' ≤ n) (hk : n' + k' ≤ n + k) : OracleAt (gul := gul) O code need n' k' where
  args := fun st b nm x vals t r m hm => h.args st b nm x vals t r m (by omega)
  subj := fun st b nm x t r m hm => h.subj st b nm x t r m (by omega)
  soft := fun st b nm nd x y t r m hm => h.soft st b nm nd x y t r m (by omega)
  nok := fun st u f r m hm => h.nok st u f r m (by omega)
  trace := h.trace

/-- One step down in the fuel: what a case of (RUN) at the fuel `n + 1` hands to the law of a sub-nomm at `n`. -/
theorem OracleAt.pred {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {n k : Nat}
    (h : OracleAt (gul := gul) O code need (n + 1) k) : OracleAt (gul := gul) O code need n k :=
  h.weaken (Nat.le_succ n) (by omega)

/-- Down to the fuel 1, where the reference returns at `n` (so `n` is not 0): what a case of (RUN) hands to the law
of `[%0 1]`, which is run at the fuel 1. -/
theorem OracleAt.one {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {n k : Nat}
    (h : OracleAt (gul := gul) O code need n k) {t : Trace} {x : Noun} {nm : Nomm} {r : Tone}
    (hr : nommF libT gul code n t x nm = some r) : OracleAt (gul := gul) O code need 1 k := by
  cases n with
  | zero => cases hr
  | succ m => exact h.weaken (by omega) (by omega)

theorem OracleAt.oneS {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {n k : Nat}
    (h : OracleAt (gul := gul) O code need n k) {t : Trace} {x : Noun} {nm : Nomm}
    (hr : (nommF libT gul code n t x nm).isSome = true) : OracleAt (gul := gul) O code need 1 k := by
  cases n with
  | zero => cases hr
  | succ m => exact h.weaken (by omega) (by omega)

/-- **(SOFT-EMIT) still takes this of the oracle** (clause (a) of `OracleBlind`, `LawRun.lean`, the same text): a
callee called by subject answers the same, up to the content of mean frames, on two subjects that have the same
parts at the need of the bell.  THE OPEN POINT OF THE RE-INDEX (track FIN, run seven, 2026-12-20; report section
41).  The three laws of `+soft-emit` with tries (`RunSoftEmitFree0.lean`, `RunSoftEmitFlag1.lean`,
`RunSoftEmitFree1.lean`) compare the open code with the emitted code, over every store, at the fall of a soft
call: the hook calls the callee on `S` (`subjectOf` over the FAILED tries: a noun rebuilt per cell), the emitted
`+soft-cons` on `S'` (the noun of every part handed on whole, Hoon 5816).  The two are the same at the need and
NOT the same noun (executed: rows `eFreeEq`, `eSubjEq` on the set `EmitSet`, 35,730 false of 63,853; the smallest
state: need `[~ [T [[T T] ~]]]`, the noun `[5 [7 5]]` handed on at node 3, `S'` holds `[5 [7 5]]`, `S` holds
`[5 [7 0]]`).  `OracleAt.soft` would answer both calls if `S'` were known to fit the bell with the reference
returning on it below the bound; a law over every store does not know that.  `OracleAt` does not imply this
clause, and the compiled program does not have it on subjects that do not fit (`Gap.not_oracleOK`), so a law
that takes it is not yet a law of the compiled program. -/
def OracleSame (O : Oracle σ) (need : Bell → Option NeedOrd) : Prop :=
  ∀ st b nd x y t gul, need b = some nd → sameOn nd x y = true →
    sameAnswer (O.call st b true [x] t gul) (O.call st b true [y] t gul)


/-! ## 3. The oracle of the laws over answers

`OracleAt` with the answers `ans` in the place of the reference of the callee, at the scry gate `gul`, and what the walk of (RUN) takes
of the answers themselves.  At the answers of the reference (`CallAns.ref`) it is `OracleAt`
(`OracleAtA.ofRef`, `RunS/RunRef.lean`). -/

variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]

/-- **The frames of the code at a `%mean`, as frames of a trace register** (track RN1, run forty-two; the node
facts of the class `BlurAt`): each frame that the code pushes at a `[%mean p b q body k]` is alike, as a frame of a
trace register, to the frame `[%mean trap]` of the reference, for a trap that fits the sock of the bell and has
the formula of the bell at its head, at a bell that has code (three of the four facts that `Annot.mean` carries).
`konst`: the constant of `+mean-konst`.  `hot`: the frame of `%hmp`, the bell with the split of the trap by the
need of the arm, at a bell whose formula is a cell (the fourth fact of `Annot.mean`, since 2026-12-23: the bell
of the frame is then one that `+validate-bell` takes).  `cold`: the frame `[%mean S]` of a failed try, `S` what `+soft-cons` takes back (`Reb`), with the formula of the
bell at its head (the seventh Hoon round).  At the
coarse instance all three are trivial (`MeanFrames.coarse`); at another instance its owner proves them. -/
structure MeanFrames (env : CallEnv) (code : Bell → Option Nomm) : Prop where
  konst : ∀ b n trap, meanKonst env b = some n → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
    (∃ t, trap = C b.fol t) → blurT (Tag.meac, n) = blurT (Tag.mean, trap)
  hot : ∀ b nd trap vals, env.need b = some nd → (∃ nb, code b = some nb) → (∃ a c, b.fol = C a c) →
    SkaModel.Fits b.less trap → (∃ t, trap = C b.fol t) → split nd trap = some vals →
    blurT (Tag.meaf, C b.toNoun (listNoun id vals)) = blurT (Tag.mean, trap)
  cold : ∀ b nd trap S, env.need b = some nd → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
    (∃ t, trap = C b.fol t) → Reb nd b.less trap S → (∃ t', S = C b.fol t') →
    blurT (Tag.mean, S) = blurT (Tag.mean, trap)

/-- **The oracle answers as `ans` answers, below a fuel**, and what the laws take of the answers.  The last three
fields are (PURE), (SURE), (SURE-READ) of the answers, each under the fact of the reference that the law of a
direct call has as a hypothesis (`PureOK`, `SureAt`, `SureRead` of `lemmas/RunS`, written out): at the answers of
the reference they are those hypotheses. -/
structure OracleAtA (O : Oracle σ) (ans : CallAns) (gul : Noun) (code : Bell → Option Nomm) (env : CallEnv) (n k : Nat) :
    Prop where
  args : ∀ st b nm x vals t r m, m < n → code b = some nm → SkaModel.Fits b.less x →
    (env.need b).bind (fun nd => split nd x) = some vals → ans.ask m t x b = some r → traceG t →
    sameAnswer (O.call st b false vals t gul) (some (r, st))
  subj : ∀ st b nm x t r m, m < n + k → code b = some nm → SkaModel.Fits b.less x →
    ans.ask m t x b = some r → traceG t → sameAnswer (O.call st b true [x] t gul) (some (r, st))
  soft : ∀ st b nm nd x y t r m, m < n + k → code b = some nm → env.need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    ans.ask m t x b = some r → traceG t → sameAnswer (O.call st b true [y] t gul) (some (r, st))
  nok : ∀ st u f r m, m < n → ans.askN m [] u f = some r → O.nok st u f gul = some (r, st)
  /-- the oracle does not tell apart two traces alike as trace registers (at every trace: an oracle that is right
  at the traces of the set only is first cut to the set, `lemmas/RunS/RunGate.lean`) -/
  trace : ∀ st b m vals t t' gul, t.map blurT = t'.map blurT →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)
  /-- the answers grow with the fuel -/
  mono : ∀ m t x b r, ans.ask m t x b = some r → ans.ask (m + 1) t x b = some r
  monoN : ∀ m t u f r, ans.askN m t u f = some r → ans.askN (m + 1) t u f = some r
  /-- an indirect call from a trace is the call from the empty trace (`minkF_trace`) -/
  mkTr : ∀ m t u f, ans.askN m t u f = (ans.askN m [] u f).map (Tone.app t)
  /-- a product of an answer is a product of the reference, at a bell that has code -/
  prod : ∀ m t x b v, ans.ask m t x b = some (Tone.zero v) →
    ∃ nb m', code b = some nb ∧ nommF libT gul code m' t x nb = some (Tone.zero v)
  prodN : ∀ m u f v, ans.askN m [] u f = some (Tone.zero v) →
    ∃ m', minkF libT gul m' [] u f = some (Tone.zero v)
  /-- an answer does not read the content of mean frames -/
  tr : ∀ m b x t t', t.map blurT = t'.map blurT → blur (ans.ask m t x b) = blur (ans.ask m t' x b)
  /-- the frame of `%mean` of the answers is alike to the frame of the reference -/
  frm : ∀ b k trap, blurT (ans.frm b k trap) = blurT (Tag.mean, trap)
  /-- the frames of the code at a `%mean` are alike to the frame of the reference -/
  mean : MeanFrames env code
  /-- (PURE) of the answers, under (PURE) of the reference -/
  pure : (∀ b nb, (env.pure b = true ∨ env.cod b = some true) → code b = some nb → ∀ x,
      SkaModel.Fits b.less x → ∀ m t r, nommF libT gul code m t x nb = some r → ∃ v, r = Tone.zero v) →
    ∀ m b nb, (env.pure b = true ∨ env.cod b = some true) → code b = some nb → ∀ x,
      SkaModel.Fits b.less x → ∀ t r, ans.ask m t x b = some r → ∃ v, r = Tone.zero v
  /-- (SURE) of the answers at a callee, under (SURE) of the reference there -/
  sure : ∀ m b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
    (∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → hasPartsOrd ned x = false →
      ∀ m t r, nommF libT gul code m t x nb = some r → r = Tone.two t) →
    ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → hasPartsOrd ned x = false →
      ∀ t r, ans.ask m t x b = some r → r = Tone.two t
  /-- (SURE-READ) of the answers, under (SURE-READ) of the reference -/
  read : (∀ b nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ z a,
      sureAt z (env.sure b) b.less = some true → slot? z x = some (Noun.atom a) →
      ∀ m t r, nommF libT gul code m t x nb = some r → r = Tone.two t) →
    ∀ m b nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ z a,
      sureAt z (env.sure b) b.less = some true → slot? z x = some (Noun.atom a) →
      ∀ t r, ans.ask m t x b = some r → r = Tone.two t

/-- The node facts at the coarse instance: every frame of a `%mean` is the same mean frame. -/
theorem MeanFrames.coarse (env : CallEnv) (code : Bell → Option Nomm) :
    @MeanFrames _ blurFrame blurFrame (fun _ => True) blurCoarse env code :=
  ⟨fun _ _ _ _ _ _ _ => by show blurFrame _ = blurFrame _; simp [blurFrame],
   fun _ _ _ _ _ _ _ _ _ _ => by show blurFrame _ = blurFrame _; simp [blurFrame],
   fun _ _ _ _ _ _ _ _ _ _ => by show blurFrame _ = blurFrame _; simp [blurFrame]⟩

theorem OracleAtA.weaken {O : Oracle σ} {ans : CallAns} {gul : Noun} {code : Bell → Option Nomm} {env : CallEnv}
    {n k n' k' : Nat} (h : OracleAtA O ans gul code env n k) (hn : n' ≤ n) (hk : n' + k' ≤ n + k) :
    OracleAtA O ans gul code env n' k' :=
  { h with
    args := fun st b nm x vals t r m hm => h.args st b nm x vals t r m (by omega)
    subj := fun st b nm x t r m hm => h.subj st b nm x t r m (by omega)
    soft := fun st b nm nd x y t r m hm => h.soft st b nm nd x y t r m (by omega)
    nok := fun st u f r m hm => h.nok st u f r m (by omega) }

theorem OracleAtA.pred {O : Oracle σ} {ans : CallAns} {gul : Noun} {code : Bell → Option Nomm} {env : CallEnv} {n k : Nat}
    (h : OracleAtA O ans gul code env (n + 1) k) : OracleAtA O ans gul code env n k :=
  h.weaken (Nat.le_succ n) (by omega)

theorem OracleAtA.one {O : Oracle σ} {ans : CallAns} {gul : Noun} {code : Bell → Option Nomm} {env : CallEnv} {n k : Nat}
    (h : OracleAtA O ans gul code env n k) {t : Trace} {x : Noun} {nm : Nomm} {r : Tone}
    (hr : nommA libT gul ans n t x nm = some r) : OracleAtA O ans gul code env 1 k := by
  cases n with
  | zero => cases hr
  | succ m => exact h.weaken (by omega) (by omega)

theorem OracleAtA.oneS {O : Oracle σ} {ans : CallAns} {gul : Noun} {code : Bell → Option Nomm} {env : CallEnv} {n k : Nat}
    (h : OracleAtA O ans gul code env n k) {t : Trace} {x : Noun} {nm : Nomm}
    (hr : (nommA libT gul ans n t x nm).isSome = true) : OracleAtA O ans gul code env 1 k := by
  cases n with
  | zero => cases hr
  | succ m => exact h.weaken (by omega) (by omega)

end Formalization.SkaModel.RunSpec
