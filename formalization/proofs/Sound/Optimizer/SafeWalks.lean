import proofs.Sound.Optimizer.SafeStruct
import proofs.Sound.Optimizer.OptAliasResult
import proofs.Sound.Optimizer.OptTrimSim

/-!
# The static bracket of the hints through `+alias` and `+trim-trace-hints`

* `alias_safe`: `+alias` keeps `Safe` at every block it keeps.  It renames registers, drops ops that are no hint
  ops, and folds a two-way end to a hop to one of its targets or to a `%bom`.
* `trim_safe`: `+trim-trace-hints` keeps `Safe` at block `0` with the empty stack.  The stack after the pass is
  the stack before without the trace frames whose pushing op the pass drops (`trimH`); the sites of the trace
  frames that are open on a path agree with the stack of the walk at the block up to sites that stay
  (`SameKept`), so a pop is dropped exactly when the push of the frame that it closes was.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {Map : Type → Type} [HoonMap Map]

/-! ## `+alias` -/

theorem renameP_hin (σ : Nat → Nat) (op : Pole) (h : List Hin) : evalPairN (renameP σ op) h = evalPairN op h := by
  cases op <;> rfl

theorem aop_drop_quiet {pick : List Nat → Nat} {st st2 : ABody} {op : Pole}
    (h : aliasOp pick st op = some (none, st2)) : QuietOp op := by
  cases op <;> first | (exact fun _ => rfl) | (simp [aliasOp] at h)

theorem abody_stepHin {pick : List Nat → Nat} : ∀ (ops : List Pole) (st : ABody) (out : List Pole) (st' : ABody),
    aliasBody pick ops st = some (out, st') → ∀ h : List Hin, stepHin out h = stepHin ops h
  | [], st, out, st', h, hh => by
    simp only [aliasBody, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | op :: l, st, out, st', h, hh => by
    simp only [aliasBody] at h
    obtain ⟨⟨res, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out2, st2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have ih := abody_stepHin l st1 out2 st2 h2
    cases res with
    | none =>
      simp only [Option.toList_none, List.nil_append]
      rw [stepHin_cons_quiet (aop_drop_quiet h1), ih]
    | some o1 =>
      simp only [Option.toList_some, List.singleton_append, stepHin]
      rw [aop_rename h1, renameP_hin]
      cases evalPairN op hh with
      | none => rfl
      | some h1' => simp only [Option.bind_some]; exact ih h1'

theorem afold_ends (rev : Nat → List Nat) (o go cut : Nat) : endsAct (aliasFold rev o go cut).1 = false := rfl

/-- An end of an activation after the pass was one before it. -/
theorem afin_ends {old : Nat → Nat} {loc : AInfo} {rev : Nat → List Nat} {f : Bool} {o : Nat} {fin : Termin}
    {r : Termin × (Nat → List Nat) × Bool} (h : aliasFin old loc rev f o fin = some r) (hx : endsAct r.1 = true) :
    endsAct fin = true := by
  cases fin
  case clq s z o' =>
    exfalso
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, rfl⟩ := Option.map_eq_some_iff.mp h
      revert hx
      repeat' split
      all_goals simp [endsAct, aliasFold]
  case eqq l r' z o' =>
    exfalso
    simp only [aliasFin] at h
    split at h
    · cases h
    · split at h <;> cases h <;> simp [endsAct, aliasFold] at hx
  case brn s z o' =>
    exfalso
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, rfl⟩ := Option.map_eq_some_iff.mp h
      revert hx
      repeat' split
      all_goals simp [endsAct, aliasFold]
  case brz s z o' =>
    exfalso
    simp only [aliasFin] at h
    split at h
    · cases h
    · obtain ⟨ic, -, rfl⟩ := Option.map_eq_some_iff.mp h
      revert hx
      repeat' split
      all_goals simp [endsAct, aliasFold]
  all_goals first
    | rfl
    | (simp only [aliasFin, Option.some.injEq] at h; subst h; simp [endsAct] at hx)

theorem alias_safe {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)}
    [MapKeys Map] (hT : TopoInvR bl topo rev) {g : AGen Map}
    (h : aliasWalk pick nargs bl topo (aliasInit rev) = some g) {o : Nat} {hh : List Hin} (hs : SkaModel.Safe bl o hh) :
    (HoonMap.get g.new o).isSome → SkaModel.Safe g.new o hh := by
  induction hs with
  | @mk o b h0 h' hb h1 h2 _ ih =>
    intro hsome
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_pre, _l, _g1, _g2, b2, _st0, rb, rf, _e1, _e2, _e3, _e4, _e5, hb2, _e7, hrb, hrf, _e10, hbe⟩ :=
      aw_new hT.1.1 hT.2 h hb'
    rw [hb] at hb2; cases hb2
    subst hbe
    refine SkaModel.Safe.mk hb' (h' := h') ?_ (fun hx => h2 (afin_ends hrf hx)) (fun j' hj' => ?_)
    · show stepHin rb.1 h0 = some h'
      rw [abody_stepHin b.body _ rb.1 rb.2 hrb h0]; exact h1
    · obtain ⟨⟨j, hj, hjt⟩, -⟩ := afin_jmps hrf hj'
      rw [← hjt]
      exact ih j hj (by rw [hjt]; exact alias_closed hT h hb' hj')

/-! ## `+trim-trace-hints` -/

/-- The stack of open hints without the trace frames whose push the pass drops; `g` names the sites of the pushes
of its trace frames, the innermost first. -/
def trimH (keep : Keep) : List Hin → List Site → List Hin
  | [], _ => []
  | x :: h, g =>
    if x.1 = Hin.t then
      match g with
      | [] => x :: trimH keep h []
      | s :: g' => if keep s = true then x :: trimH keep h g' else trimH keep h g'
    else x :: trimH keep h g

theorem trimH_other {keep : Keep} {x : Hin} (hx : x.1 ≠ Hin.t) (h : List Hin) (g : List Site) :
    trimH keep (x :: h) g = x :: trimH keep h g := by
  simp only [trimH, hx, ite_false]

theorem trimH_trace {keep : Keep} {x : Hin} (hx : x.1 = Hin.t) (h : List Hin) (s : Site) (g : List Site) :
    trimH keep (x :: h) (s :: g) = if keep s = true then x :: trimH keep h g else trimH keep h g := by
  simp only [trimH, hx, ite_true]

theorem SameKept.trans {keep : Keep} : ∀ (a b c : List Site), SameKept keep a b → SameKept keep b c →
    SameKept keep a c
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | x :: a, y :: b, z :: c, ⟨h1, h2⟩, ⟨h3, h4⟩ => by
    refine ⟨?_, SameKept.trans a b c h2 h4⟩
    rcases h1 with rfl | ⟨k1, k2⟩
    · exact h3
    · rcases h3 with rfl | ⟨_, k4⟩
      · exact Or.inr ⟨k1, k2⟩
      · exact Or.inr ⟨k1, k4⟩

theorem closeHin_inv {k : Nat} {tag : Option Nat} {h h1 : List Hin} (he : closeHin k tag h = some h1) :
    ∃ x, h = x :: h1 ∧ x.1 = k ∧ closeHin k tag (x :: h1) = some h1 := by
  cases h with
  | nil => cases he
  | cons x t =>
    by_cases hk : x.1 = k
    · cases tag with
      | none =>
        have : t = h1 := by simpa [closeHin, hk] using he
        subst this; exact ⟨x, rfl, hk, he⟩
      | some n =>
        by_cases hn : n = x.2
        · have : t = h1 := by simpa [closeHin, hk, hn] using he
          subst this; exact ⟨x, rfl, hk, he⟩
        · simp [closeHin, hk, hn] at he
    · simp [closeHin, hk] at he

theorem closeHin_cons {k : Nat} {tag : Option Nat} {x : Hin} {h1 : List Hin}
    (he : closeHin k tag (x :: h1) = some h1) (h2 : List Hin) : closeHin k tag (x :: h2) = some h2 := by
  by_cases hk : x.1 = k
  · cases tag with
    | none => simp [closeHin, hk]
    | some n =>
      by_cases hn : n = x.2
      · simp [closeHin, hk, hn]
      · simp [closeHin, hk, hn] at he
  · simp [closeHin, hk] at he

theorem hin_s_ne : Hin.s ≠ Hin.t := by decide

theorem hin_d_ne : Hin.d ≠ Hin.t := by decide

theorem trimKind_push {op : Pole} {stay : Bool} (hk : trimKind op = TOp.push stay) (h : List Hin) :
    evalPairN op h = some ((Hin.t, 0) :: h) := by
  cases op <;> first | rfl | (simp only [trimKind] at hk; first | cases hk | (split at hk <;> cases hk))

theorem trimKind_pop {op : Pole} (hk : trimKind op = TOp.pop) : op = Pole.hte := by
  cases op <;> first | rfl | (simp only [trimKind] at hk; first | cases hk | (split at hk <;> cases hk))

/-- An op that is no push and no pop of a trace frame steps the stack without the dropped frames as it steps the
stack with them. -/
theorem evalPairN_trimH {keep : Keep} {op : Pole} {h h1 : List Hin} {ga : List Site}
    (hk : ∀ stay, trimKind op ≠ TOp.push stay) (hp : trimKind op ≠ TOp.pop) (he : evalPairN op h = some h1) :
    evalPairN op (trimH keep h ga) = some (trimH keep h1 ga) := by
  have close : ∀ (k : Nat) (tag : Option Nat), k ≠ Hin.t → closeHin k tag h = some h1 →
      closeHin k tag (trimH keep h ga) = some (trimH keep h1 ga) := by
    intro k tag hkt hc
    obtain ⟨x, rfl, hx, hc'⟩ := closeHin_inv hc
    rw [trimH_other (by rw [hx]; exact hkt)]
    exact closeHin_cons hc' _
  cases op
  case hsp n f =>
    simp only [evalPairN, Option.some.injEq] at he ⊢; subst he
    exact (trimH_other (x := (Hin.s, n)) hin_s_ne h ga).symm
  case hdp n p f =>
    simp only [evalPairN, Option.some.injEq] at he ⊢; subst he
    exact (trimH_other (x := (Hin.d, n)) hin_d_ne h ga).symm
  case hse n f => exact close Hin.s (some n) hin_s_ne he
  case hde n p f => exact close Hin.d (some n) hin_d_ne he
  case htp n p f => exact absurd rfl (hk _)
  case hmp a v f => exact absurd rfl (hk _)
  case hcp n f => exact absurd rfl (hk _)
  case hte => exact absurd rfl hp
  all_goals (simp only [evalPairN, Option.some.injEq] at he ⊢; subst he; rfl)

/-- **The body after the pass steps the stack without the dropped frames**, from any place of the body. -/
theorem trimOps_stepHin (keep : Keep) (ends : Ends) (o : Nat) : ∀ (body : List Pole) (i : Nat) (h h' : List Hin)
    (gw ga gw' : List Site), stepHin body h = some h' → stkBody o i body gw = some gw' → SameKept keep gw ga →
    (∀ pre op rest gm, body = pre ++ op :: rest → stkBody o i pre gw = some gm →
      OpOK keep ends (o, i + pre.length) gm op) →
    ∃ ga', SameKept keep gw' ga' ∧
      stepHin (trimOps keep ends o i body) (trimH keep h ga) = some (trimH keep h' ga')
  | [], i, h, h', gw, ga, gw', hs, hk, hsk, _ => by
    simp only [stepHin, Option.some.injEq] at hs; subst hs
    simp only [stkBody, Option.some.injEq] at hk; subst hk
    exact ⟨ga, hsk, rfl⟩
  | op :: body, i, h, h', gw, ga, gw', hs, hk, hsk, hok => by
    have h0 : OpOK keep ends (o, i) gw op := hok [] op body gw rfl rfl
    simp only [stepHin, Option.bind_eq_some_iff] at hs
    obtain ⟨h1, he, hs⟩ := hs
    simp only [stkBody, Option.bind_eq_some_iff] at hk
    obtain ⟨gw1, hso, hk⟩ := hk
    have hok' : ∀ pre op' rest gm, body = pre ++ op' :: rest → stkBody o (i + 1) pre gw1 = some gm →
        OpOK keep ends (o, i + 1 + pre.length) gm op' := by
      intro pre op' rest gm e hg
      have := hok (op :: pre) op' rest gm (by rw [e]; rfl)
        (by simp only [stkBody, hso, Option.bind_some]; exact hg)
      rwa [show i + (op :: pre).length = i + 1 + pre.length by simp only [List.length_cons]; omega] at this
    have hto : trimOps keep ends o i (op :: body) = if trimDrops keep ends (o, i) op then
        trimOps keep ends o (i + 1) body else op :: trimOps keep ends o (i + 1) body := rfl
    rw [hto]
    cases hkd : trimKind op with
    | push stay =>
      rw [hkd] at hso; simp only [stkOp, Option.some.injEq] at hso; subst hso
      rw [trimKind_push hkd h] at he; simp only [Option.some.injEq] at he; subst he
      obtain ⟨ga', i1, i2⟩ := trimOps_stepHin keep ends o body (i + 1) _ h' _ ((o, i) :: ga) gw' hs hk
        ⟨Or.inl rfl, hsk⟩ hok'
      refine ⟨ga', i1, ?_⟩
      have hd : trimDrops keep ends (o, i) op = !keep (o, i) := by simp only [trimDrops, hkd]
      rw [trimH_trace rfl] at i2
      rw [hd]
      cases hkp : keep (o, i)
      · rw [hkp] at i2
        simpa using i2
      · rw [hkp] at i2
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, stepHin, trimKind_push hkd, Option.bind_some]
        simpa using i2
    | pop =>
      have hop := trimKind_pop hkd; subst hop
      unfold OpOK at h0; rw [hkd] at h0
      obtain ⟨e, g', rfl, hends⟩ := h0
      rw [hkd] at hso; simp only [stkOp, Option.some.injEq] at hso; subst hso
      cases ga with
      | nil => exact hsk.elim
      | cons e' ga0 =>
        obtain ⟨hee, hsk'⟩ := hsk
        obtain ⟨x, rfl, hx, hc'⟩ := closeHin_inv (show closeHin Hin.t none h = some h1 from he)
        obtain ⟨ga', i1, i2⟩ := trimOps_stepHin keep ends o body (i + 1) h1 h' _ ga0 gw' hs hk hsk' hok'
        refine ⟨ga', i1, ?_⟩
        have hd : trimDrops keep ends (o, i) Pole.hte = !keep e := by simp only [trimDrops, hkd, hends]
        have hke : keep e = keep e' := by
          rcases hee with rfl | ⟨a, b⟩
          · rfl
          · rw [a, b]
        rw [hd, hke, trimH_trace hx]
        cases hkp : keep e'
        · simpa using i2
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, stepHin]
          rw [show evalPairN Pole.hte (x :: trimH keep h1 ga0) = closeHin Hin.t none (x :: trimH keep h1 ga0)
            from rfl, closeHin_cons hc' _]
          exact i2
    | quiet =>
      rw [hkd] at hso; simp only [stkOp, Option.some.injEq] at hso; subst hso
      have he' := evalPairN_trimH (keep := keep) (ga := ga) (by rw [hkd]; intro s hc; cases hc)
        (by rw [hkd]; intro hc; cases hc) he
      obtain ⟨ga', i1, i2⟩ := trimOps_stepHin keep ends o body (i + 1) h1 h' gw ga gw' hs hk hsk hok'
      refine ⟨ga', i1, ?_⟩
      have hd : trimDrops keep ends (o, i) op = false := by simp only [trimDrops, hkd]
      rw [hd]
      simp only [Bool.false_eq_true, ite_false, stepHin, he', Option.bind_some]
      exact i2
    | loud =>
      rw [hkd] at hso; simp only [stkOp, Option.some.injEq] at hso; subst hso
      have he' := evalPairN_trimH (keep := keep) (ga := ga) (by rw [hkd]; intro s hc; cases hc)
        (by rw [hkd]; intro hc; cases hc) he
      obtain ⟨ga', i1, i2⟩ := trimOps_stepHin keep ends o body (i + 1) h1 h' gw ga gw' hs hk hsk hok'
      refine ⟨ga', i1, ?_⟩
      have hd : trimDrops keep ends (o, i) op = false := by simp only [trimDrops, hkd]
      rw [hd]
      simp only [Bool.false_eq_true, ite_false, stepHin, he', Option.bind_some]
      exact i2

section
variable [MapKeys Map]

theorem trimRun_blob (bl : Map Blob) (S : TSt Map) (o : Nat) :
    HoonMap.get (trimRun bl S) o = (HoonMap.get bl o).map (trimBlob S o) :=
  trimRun_fold bl (trimBlob S) (MapKeys.keys bl) bl (fun o' ho' => by
    have : HoonMap.get bl o' = none := by
      cases e : HoonMap.get bl o' with
      | none => rfl
      | some b => exact absurd ((MapKeys.mem_keys bl o').mpr (by simp [e])) ho'
    rw [this]; rfl) (fun _ => Or.inl rfl) o

/-- A block that the walk reached, entered with a stack whose trace frames agree with the stack of the walk, is
safe after the pass at the stack without the dropped frames. -/
theorem trimRun_safe {bl : Map Blob} {S : TSt Map} (hT : TrimOK bl S) {o : Nat} {hh : List Hin}
    (hs : SkaModel.Safe bl o hh) : Reach bl o → ∀ top ga, HoonMap.get S.stk o = some top → SameKept S.keep top ga →
      SkaModel.Safe (trimRun bl S) o (trimH S.keep hh ga) := by
  induction hs with
  | @mk o b h0 h' hb h1 h2 _ ih =>
    intro hR top ga htop hsk
    obtain ⟨top', g, hst, hbody, hop, -, hj⟩ := hT.2 o b hR hb
    rw [htop] at hst; cases hst
    obtain ⟨ga', i1, i2⟩ := trimOps_stepHin S.keep S.ends o b.body 0 h0 h' top ga g h1 hbody hsk
      (fun pre op rest gm e hg => by rw [Nat.zero_add]; exact hop pre op rest gm e hg)
    have hb' : HoonMap.get (trimRun bl S) o = some { b with body := trimOps S.keep S.ends o 0 b.body } := by
      rw [trimRun_blob, hb]
      simp only [Option.map_some, trimBlob, htop, Option.isSome_some, ite_true]
    refine SkaModel.Safe.mk hb' i2 (fun hx => ?_) (fun j hj' => ?_)
    · rw [h2 hx]; rfl
    · obtain ⟨had, hhad, hsame⟩ := hj j hj'
      exact ih j hj' (Reach.jump hR hb hj') had ga' hhad (SameKept.trans _ _ _ hsame i1)

/-- **`+trim-trace-hints` keeps the bracket**, on a `topo` with `TopoOK`. -/
theorem trim_safe {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob} (ht : TopoOK bl topo)
    (h : trimTraceHints bl topo rev = some bl') (hs : SkaModel.Safe bl 0 []) : SkaModel.Safe bl' 0 [] := by
  unfold trimTraceHints at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | none => exact hs
  | some S =>
    have hT := trimWalk_ok ht hr
    exact trimRun_safe hT hs Reach.zero [] [] hT.1 trivial

end

end Opt
end SkaModel
end Formalization
