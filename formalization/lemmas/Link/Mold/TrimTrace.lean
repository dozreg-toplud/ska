import lemmas.Link.Mold.TrimOps
import lemmas.Link.Mold.Op

/-!
# `+trim-trace-hints`: the inlined gate `trace` and the frame of an op with no key, each as ONE step (track TRM, run two)

`trace` (Hoon 9279) is no bell: its body stands inline in every bell that calls it, as six tests on the op.  Run
branch by branch by a script, the tests multiply with everything behind them (the trap over a body that makes `end`
died of the heartbeats at the split of the op).  Here the piece of nomm is folded into a run of its own name before
the simp set opens it (`traceR_fold`, used downwards: `'↓traceR_fold'` in an entry's `extra`), and the named run has
its value as the twin writes it (`traceR_val`: the encoding of `Opt.traceKey op`), proved once by the cases of the
op.  The same for the piece `?+  i.body  ~  [%hdp ?(%hunk %hand %lose) *] ..` of `frame` (Hoon 9380): `noKeyR`,
the encoding of `frameNoKey op`.  The pattern is helper k27's (`lemmas/Link/Mold/SoftWalkRe.lean`, note 22 of
`S/l2k/NOTES-2026-12-24.md`).

The texts of the two pieces are cut from the nomm of the bell `s5/trim-trace-hints/$/^4/$/^0/$` by a program
(`S/trm/r2/gentrace.py`); the last argument of the hint `%toss` (a noun of the table's store that the run does not
read) is a variable, so that the fold meets the piece in every table.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-- What `trace` returns under its unit: `[open=? =key]`. -/
def traceNoun (p : Bool × Opt.TKey) : Noun := C (flag p.1) (tkeyNoun p.2)

theorem traceNoun_mk (o : Bool) (k : Opt.TKey) : traceNoun (o, k) = C (flag o) (tkeyNoun k) := rfl

/-- What `frame` holds under its unit: `[open=? k=(unit key)]`. -/
def frameNoun (p : Bool × Option Opt.TKey) : Noun := C (flag p.1) (unitNoun tkeyNoun p.2)

theorem frameNoun_mk (o : Bool) (k : Option Opt.TKey) : frameNoun (o, k) = C (flag o) (unitNoun tkeyNoun k) := rfl

/-- The body of the gate `trace`, as the bells have it inline (`e`: the noun of the hint `%toss`, not read). -/
local macro "traceTree% " e:ident : term => `(
  (Nomm.n6
    (Nomm.n6
      (Nomm.n3 (Nomm.n0 6))
      (Nomm.n6
        (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12))
        (Nomm.n6
          (Nomm.n3 (Nomm.n0 13))
          (Nomm.n6
            (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26))
            (Nomm.n1 (A 0))
            (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26)))
          (Nomm.n1 (A 1)))
        (Nomm.n1 (A 1)))
      (Nomm.n1 (A 1)))
    (Nomm.cons
      (Nomm.n1 (A 0))
      (Nomm.cons
        (Nomm.n1 (A 0))
        (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54)))))
    (Nomm.n6
      (Nomm.n6
        (Nomm.n3 (Nomm.n0 6))
        (Nomm.n6
          (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12))
          (Nomm.n6
            (Nomm.n3 (Nomm.n0 13))
            (Nomm.n6
              (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26))
              (Nomm.n1 (A 0))
              (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26)))
            (Nomm.n1 (A 1)))
          (Nomm.n1 (A 1)))
        (Nomm.n1 (A 1)))
      (Nomm.cons
        (Nomm.n1 (A 0))
        (Nomm.cons
          (Nomm.n1 (A 1))
          (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54)))))
      (Nomm.n6
        (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n1 (A 1)))
        (Nomm.cons
          (Nomm.n1 (A 0))
          (Nomm.cons
            (Nomm.n1 (A 0))
            (Nomm.cons
              (Nomm.n1 (A 491327481188))
              (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55))))))
        (Nomm.n6
          (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n1 (A 1)))
          (Nomm.cons
            (Nomm.n1 (A 0))
            (Nomm.cons
              (Nomm.n1 (A 1))
              (Nomm.cons
                (Nomm.n1 (A 491327481188))
                (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55))))))
          (Nomm.n6
            (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 1)))
            (Nomm.cons
              (Nomm.n1 (A 0))
              (Nomm.cons
                (Nomm.n1 (A 0))
                (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)))))
            (Nomm.n6
              (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 12)) (Nomm.n1 (A 1)))
              (Nomm.cons
                (Nomm.n1 (A 0))
                (Nomm.cons
                  (Nomm.n1 (A 1))
                  (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)))))
              (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) $e))))))))

/-- The piece of `frame` for an op with no key. -/
local macro "noKeyTree% " e:ident : term => `(
  (Nomm.n6
    (Nomm.n6
      (Nomm.n3 (Nomm.n0 58))
      (Nomm.n6
        (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 116))
        (Nomm.n6
          (Nomm.n3 (Nomm.n0 117))
          (Nomm.n6
            (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 234))
            (Nomm.n1 (A 0))
            (Nomm.n6
              (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 234))
              (Nomm.n1 (A 0))
              (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 234))))
          (Nomm.n1 (A 1)))
        (Nomm.n1 (A 1)))
      (Nomm.n1 (A 1)))
    (Nomm.n1 (C (A 0) (C (A 0) (A 0))))
    (Nomm.n6
      (Nomm.n6
        (Nomm.n3 (Nomm.n0 58))
        (Nomm.n6
          (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 116))
          (Nomm.n6
            (Nomm.n3 (Nomm.n0 117))
            (Nomm.n6
              (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 234))
              (Nomm.n1 (A 0))
              (Nomm.n6
                (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 234))
                (Nomm.n1 (A 0))
                (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 234))))
            (Nomm.n1 (A 1)))
          (Nomm.n1 (A 1)))
        (Nomm.n1 (A 1)))
      (Nomm.n1 (C (A 0) (C (A 1) (A 0))))
      (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) $e))))

/-- The simp set that runs a piece on an op at a constructor. -/
local macro "op_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
    simp [nommG, nock_exec, eqCode, stopTag, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con,
      Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp,
      Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_hme, Pole.toNoun_hcp,
      Pole.toNoun_hce, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam,
      Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal,
      Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy,
      Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.spot, Tag.mean, Tag.hunk, Tag.hand, Tag.lose,
      traceKey_imm, traceKey_mov, traceKey_inc, traceKey_con, traceKey_hed, traceKey_tal, traceKey_cel, traceKey_lob,
      traceKey_equ, traceKey_hsp, traceKey_hse, traceKey_hdp, traceKey_hde, traceKey_hmp, traceKey_hme, traceKey_hcp,
      traceKey_hce, traceKey_spy, traceKey_nok, traceKey_cal, traceKey_caf, traceKey_cam, traceKey_csl, traceKey_csf,
      traceKey_csm, frameNoKey_imm, frameNoKey_mov, frameNoKey_inc, frameNoKey_con, frameNoKey_hed, frameNoKey_tal,
      frameNoKey_cel, frameNoKey_lob, frameNoKey_equ, frameNoKey_hsp, frameNoKey_hse, frameNoKey_hdp, frameNoKey_hde,
      frameNoKey_hmp, frameNoKey_hme, frameNoKey_hcp, frameNoKey_hce, frameNoKey_spy, frameNoKey_nok, frameNoKey_cal,
      frameNoKey_caf, frameNoKey_cam, frameNoKey_csl, frameNoKey_csf, frameNoKey_csm, unitNoun, traceNoun, frameNoun,
      flag, tkeyNoun_clue, tkeyNoun_defer, tkeyNoun_konst, $ts,*])

/-- The body of `trace`, run on its gate. -/
noncomputable def traceR (lib : Lib) (gul : Noun) (tr : Trace) (x e : Noun) : Option Tone :=
  nommG lib gul tr x (traceTree% e)

theorem traceR_fold (lib : Lib) (gul : Noun) (tr : Trace) (x e : Noun) :
    nommG lib gul tr x (traceTree% e) = traceR lib gul tr x e := rfl

/-- **`trace` as one step**: on the gate with the op as its sample, the encoding of the twin's `Opt.traceKey`. -/
theorem traceR_val (lib : Lib) (gul : Noun) (tr : Trace) (b c e : Noun) (op : Pole) :
    traceR lib gul tr (C b (C op.toNoun c)) e = some (Tone.zero (unitNoun traceNoun (Opt.traceKey op))) := by
  unfold traceR
  cases op
  case hdp n p f =>
    by_cases h1 : n = 1851876717
    · subst h1; op_simp []
    · by_cases h2 : n = 1953460339
      · subst h2; op_simp []
      · have h1' : ¬ 1851876717 = n := fun h => h1 h.symm
        have h2' : ¬ 1953460339 = n := fun h => h2 h.symm
        op_simp [h1, h2, h1', h2']
  case hde n p f =>
    by_cases h1 : n = 1851876717
    · subst h1; op_simp []
    · by_cases h2 : n = 1953460339
      · subst h2; op_simp []
      · have h1' : ¬ 1851876717 = n := fun h => h1 h.symm
        have h2' : ¬ 1953460339 = n := fun h => h2 h.symm
        op_simp [h1, h2, h1', h2']
  all_goals op_simp []

/-- The piece of `frame` for an op with no key, run where the op stands in the subject of the trap. -/
noncomputable def noKeyR (lib : Lib) (gul : Noun) (tr : Trace) (x e : Noun) : Option Tone :=
  nommG lib gul tr x (noKeyTree% e)

theorem noKeyR_fold (lib : Lib) (gul : Noun) (tr : Trace) (x e : Noun) :
    nommG lib gul tr x (noKeyTree% e) = noKeyR lib gul tr x e := rfl

/-- **The frame of an op with no key as one step**: the encoding of the twin's `frameNoKey`. -/
theorem noKeyR_val (lib : Lib) (gul : Noun) (tr : Trace) (h a g bt rest e : Noun) (op : Pole) :
    noKeyR lib gul tr (C h (C a (C (C g (C op.toNoun bt)) rest))) e
      = some (Tone.zero (unitNoun frameNoun (frameNoKey op))) := by
  unfold noKeyR
  cases op
  case hdp n p f =>
    by_cases h1 : n = 1802401128
    · subst h1; op_simp []
    · by_cases h2 : n = 1684955496
      · subst h2; op_simp []
      · by_cases h3 : n = 1702063980
        · subst h3; op_simp []
        · have h1' : ¬ 1802401128 = n := fun h => h1 h.symm
          have h2' : ¬ 1684955496 = n := fun h => h2 h.symm
          have h3' : ¬ 1702063980 = n := fun h => h3 h.symm
          op_simp [h1, h2, h3, h1', h2', h3']
  case hde n p f =>
    by_cases h1 : n = 1802401128
    · subst h1; op_simp []
    · by_cases h2 : n = 1684955496
      · subst h2; op_simp []
      · by_cases h3 : n = 1702063980
        · subst h3; op_simp []
        · have h1' : ¬ 1802401128 = n := fun h => h1 h.symm
          have h2' : ¬ 1684955496 = n := fun h => h2 h.symm
          have h3' : ¬ 1702063980 = n := fun h => h3 h.symm
          op_simp [h1, h2, h3, h1', h2', h3']
  all_goals op_simp []

/-- The frame as the trap of `end` writes it from a hint: `[~ open ?:((drop key) `key ~)]`, read as the encoding. -/
theorem frame_fold (o : Bool) (k : Option Opt.TKey) : C (flag o) (unitNoun tkeyNoun k) = frameNoun (o, k) := rfl

/-! ## The frames compared as nouns -/

theorem ukey_inj (a b : Option Opt.TKey) : unitNoun tkeyNoun a = unitNoun tkeyNoun b ↔ a = b := by
  cases a <;> cases b <;> simp [unitNoun]

theorem ukey_eq_some (a : Option Opt.TKey) (k : Opt.TKey) : unitNoun tkeyNoun a = C (A 0) (tkeyNoun k) ↔ a = some k :=
  ukey_inj a (some k)

theorem ukey_eq_none (a : Option Opt.TKey) : unitNoun tkeyNoun a = A 0 ↔ a = none := ukey_inj a none

/-! ## The trap over a body that makes `end`, in the order of the Hoon's tests -/

/-- The twin's `framesT` with the cases written as the Hoon decides them (`trace`, then `drop` of the key, or the
frame of an op with no key; then whether the frame opens; then the frame on top): the induction of this text hands a
script each case with its facts, so the run of a case has no test left to split (`framesC_eq`). -/
noncomputable def framesC (uns opened : KSet) : List Pole → List (Option Opt.TKey) → Option (List (Option Opt.TKey))
  | [], g => some g
  | op :: body, g =>
    match Opt.traceKey op with
    | some (true, k) =>
      if trimDropT uns opened k = true then framesC uns opened body (some k :: g)
      else framesC uns opened body (none :: g)
    | some (false, k) =>
      if trimDropT uns opened k = true then
        match g with
        | i :: t => if i = some k then framesC uns opened body t else none
        | [] => none
      else
        match g with
        | i :: t => if i = none then framesC uns opened body t else none
        | [] => none
    | none =>
      match frameNoKey op with
      | none => framesC uns opened body g
      | some (true, kk) => framesC uns opened body (kk :: g)
      | some (false, kk) =>
        match g with
        | i :: t => if i = kk then framesC uns opened body t else none
        | [] => none

theorem framesC_eq (uns opened : KSet) : ∀ (body : List Pole) (g : List (Option Opt.TKey)),
    framesC uns opened body g = framesT uns opened body g
  | [], g => by simp [framesC, framesT]
  | op :: body, g => by
    have ih := framesC_eq uns opened body
    simp only [framesC, framesT, frameT]
    rcases h1 : Opt.traceKey op with _ | ⟨_ | _, k⟩
    · rcases h2 : frameNoKey op with _ | ⟨_ | _, kk⟩
      · simp [ih]
      · rcases g with _ | ⟨i, t⟩ <;> simp [ih]
      · simp [ih]
    · by_cases hd : trimDropT uns opened k = true <;> rcases g with _ | ⟨i, t⟩ <;> simp [ih, hd]
    · by_cases hd : trimDropT uns opened k = true <;> simp [ih, hd]

#print axioms traceR_val
#print axioms noKeyR_val
#print axioms framesC_eq

end Link
end Formalization
