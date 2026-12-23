import lemmas.Link.ModelEq.AliasLink

/-!
# `+alias`: the loops of `join-info` and `join-imms` in the form of the run (track L2M, run four)

```hoon
++  join-info
  |=  [a=(map @uvre info-reg) b=(map @uvre info-reg)]
  |-  ^-  (map @uvre info-reg)
  ?~  b  ~
  ?~  a  ~
  ?:  =(a b)  a
  ?:  (mor p.n.a p.n.b)
    ?:  =(p.n.b p.n.a)
      %=  b
        n  [p.n.b (join-reg q.n.a q.n.b)]
        l  $(a l.a, b l.b)
        r  $(a r.a, b r.b)
      ==
    ?:  (gor p.n.b p.n.a)
      (~(uni by $(a l.a, r.b ~)) $(b r.b))
    (~(uni by $(a r.a, l.b ~)) $(b l.b))
  ?:  (gor p.n.a p.n.b)
    (~(uni by $(b l.b, r.a ~)) $(a r.a))
  (~(uni by $(b r.b, l.a ~)) $(a l.a))
```

The twin (`KTr.joinF` of `lemmas/Link/ModelEq/KTree.lean`) is a total function of a fuel with `+uni:by` a
parameter.  The trap of the pill is linked to a GUARDED loop (`KTr.joinP`: no value at fuel 0, and no value where a
`+uni:by` is called on a tree that is no map), stated on any two trees: the induction of the run needs no
invariant.  `KTr.joinP_eq`: on two maps with enough fuel the guarded loop returns the twin's tree.

The script proves a trap by the induction of its model (`fun_induction`), so each of the two loops is written out
on its own values (`joinInfoP`, `joinImmsP`) and shown to be the guarded loop.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

namespace KTr

section guarded

variable {κ ν : Type} [TKey κ] [DecidableEq κ]

/-- **`+uni:by` where both trees are maps** (the library's link says nothing of any other tree). -/
noncomputable def uniG (x y : KTr κ ν) : Option (KTr κ ν) := by
  classical exact if x.Ok ∧ y.Ok then some (uniK x y) else none

theorem uniG_some {x y r : KTr κ ν} (h : uniG x y = some r) : x.Ok ∧ y.Ok ∧ r = uniK x y := by
  classical
  unfold uniG at h
  by_cases c : x.Ok ∧ y.Ok
  · rw [if_pos c] at h; exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
  · rw [if_neg c] at h; cases h

theorem uniG_ok {x y : KTr κ ν} (hx : x.Ok) (hy : y.Ok) : uniG x y = some (uniK x y) := by
  classical
  unfold uniG; rw [if_pos ⟨hx, hy⟩]

/-- **The guarded loop**: the branches of `joinF` at `uniK`, with no value at fuel 0 and each `+uni:by` guarded. -/
noncomputable def joinP (jv : ν → ν → Option ν) : Nat → KTr κ ν → KTr κ ν → Option (KTr κ ν)
  | 0, _, _ => none
  | _ + 1, _, nil => some nil
  | _ + 1, nil, node _ _ _ _ => some nil
  | n + 1, node ka va la ra, node kb vb lb rb =>
    if eqb (node ka va la ra) (node kb vb lb rb) then some (node ka va la ra)
    else if morF mugF (TKey.enc ka) (TKey.enc kb) then
      if kb = ka then
        (joinP jv n la lb).bind fun l => (joinP jv n ra rb).bind fun r =>
          match jv va vb with
          | some v => some (node kb v l r)
          | none => uniG l r
      else if gorF mugF (TKey.enc kb) (TKey.enc ka) then
        (joinP jv n la (node kb vb lb nil)).bind fun x =>
          (joinP jv n (node ka va la ra) rb).bind fun y => uniG x y
      else
        (joinP jv n ra (node kb vb nil rb)).bind fun x =>
          (joinP jv n (node ka va la ra) lb).bind fun y => uniG x y
    else if gorF mugF (TKey.enc ka) (TKey.enc kb) then
      (joinP jv n (node ka va la nil) lb).bind fun x =>
        (joinP jv n ra (node kb vb lb rb)).bind fun y => uniG x y
    else
      (joinP jv n (node ka va nil ra) rb).bind fun x =>
        (joinP jv n la (node kb vb lb rb)).bind fun y => uniG x y

theorem joinP_node (jv : ν → ν → Option ν) (n : Nat) (ka : κ) (va : ν) (la ra : KTr κ ν) (kb : κ) (vb : ν)
    (lb rb : KTr κ ν) :
    joinP jv (n + 1) (node ka va la ra) (node kb vb lb rb) =
      if eqb (node ka va la ra) (node kb vb lb rb) then some (node ka va la ra)
      else if morF mugF (TKey.enc ka) (TKey.enc kb) then
        if kb = ka then
          (joinP jv n la lb).bind fun l => (joinP jv n ra rb).bind fun r =>
            match jv va vb with
            | some v => some (node kb v l r)
            | none => uniG l r
        else if gorF mugF (TKey.enc kb) (TKey.enc ka) then
          (joinP jv n la (node kb vb lb nil)).bind fun x =>
            (joinP jv n (node ka va la ra) rb).bind fun y => uniG x y
        else
          (joinP jv n ra (node kb vb nil rb)).bind fun x =>
            (joinP jv n (node ka va la ra) lb).bind fun y => uniG x y
      else if gorF mugF (TKey.enc ka) (TKey.enc kb) then
        (joinP jv n (node ka va la nil) lb).bind fun x =>
          (joinP jv n ra (node kb vb lb rb)).bind fun y => uniG x y
      else
        (joinP jv n (node ka va nil ra) rb).bind fun x =>
          (joinP jv n la (node kb vb lb rb)).bind fun y => uniG x y := rfl

/-- **On two maps with enough fuel the guarded loop returns the twin's tree.** -/
theorem joinP_eq (jv : ν → ν → Option ν) : ∀ (n : Nat) (a b : KTr κ ν),
    a.size + b.size < n → a.Ok → b.Ok → joinP jv n a b = some (joinF uniK jv n a b) := by
  intro n
  induction n with
  | zero => intro a b hs; omega
  | succ n ih =>
    intro a b hs ha hb
    cases b with
    | nil => cases a <;> rfl
    | node kb vb lb rb =>
      cases a with
      | nil => rfl
      | node ka va la ra =>
        have J : ∀ x y : KTr κ ν, x.size + y.size < n → x.Ok → y.Ok → (joinF uniK jv n x y).Ok :=
          fun x y h hx hy => (joinF_spec uniLaw_uniK jv n x y h hx hy).ok
        simp only [size] at hs
        rw [joinF_node, joinP_node]
        by_cases c1 : eqb (node ka va la ra) (node kb vb lb rb) = true
        · rw [if_pos c1, if_pos c1]
        rw [if_neg c1, if_neg c1]
        by_cases c2 : morF mugF (TKey.enc ka) (TKey.enc kb) = true
        · rw [if_pos c2, if_pos c2]
          by_cases c3 : kb = ka
          · rw [if_pos c3, if_pos c3]
            have s1 : la.size + lb.size < n := by omega
            have s2 : ra.size + rb.size < n := by omega
            rw [ih _ _ s1 ha.1 hb.1, ih _ _ s2 ha.2.1 hb.2.1]
            simp only [Option.bind_some]
            cases jv va vb with
            | some v => rfl
            | none => exact uniG_ok (J _ _ s1 ha.1 hb.1) (J _ _ s2 ha.2.1 hb.2.1)
          rw [if_neg c3, if_neg c3]
          by_cases c4 : gorF mugF (TKey.enc kb) (TKey.enc ka) = true
          · rw [if_pos c4, if_pos c4]
            have s1 : la.size + (node kb vb lb nil).size < n := by simp only [size]; omega
            have s2 : (node ka va la ra).size + rb.size < n := by simp only [size]; omega
            rw [ih _ _ s1 ha.1 hb.cutR, ih _ _ s2 ha hb.2.1]
            simp only [Option.bind_some]
            exact uniG_ok (J _ _ s1 ha.1 hb.cutR) (J _ _ s2 ha hb.2.1)
          · rw [if_neg c4, if_neg c4]
            have s1 : ra.size + (node kb vb nil rb).size < n := by simp only [size]; omega
            have s2 : (node ka va la ra).size + lb.size < n := by simp only [size]; omega
            rw [ih _ _ s1 ha.2.1 hb.cutL, ih _ _ s2 ha hb.1]
            simp only [Option.bind_some]
            exact uniG_ok (J _ _ s1 ha.2.1 hb.cutL) (J _ _ s2 ha hb.1)
        rw [if_neg c2, if_neg c2]
        by_cases c4 : gorF mugF (TKey.enc ka) (TKey.enc kb) = true
        · rw [if_pos c4, if_pos c4]
          have s1 : (node ka va la nil).size + lb.size < n := by simp only [size]; omega
          have s2 : ra.size + (node kb vb lb rb).size < n := by simp only [size]; omega
          rw [ih _ _ s1 ha.cutR hb.1, ih _ _ s2 ha.2.1 hb]
          simp only [Option.bind_some]
          exact uniG_ok (J _ _ s1 ha.cutR hb.1) (J _ _ s2 ha.2.1 hb)
        · rw [if_neg c4, if_neg c4]
          have s1 : (node ka va nil ra).size + rb.size < n := by simp only [size]; omega
          have s2 : la.size + (node kb vb lb rb).size < n := by simp only [size]; omega
          rw [ih _ _ s1 ha.cutL hb.2.1, ih _ _ s2 ha.1 hb]
          simp only [Option.bind_some]
          exact uniG_ok (J _ _ s1 ha.cutL hb.2.1) (J _ _ s2 ha.1 hb)

/-- **`+uni:by` on two trees that are maps**, at any encoder of the values. -/
theorem uniG_l2 (lib : Lib) (f : ν → Noun) (x y r : KTr κ ν) (h : uniG x y = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.uni.battery (C (y.toNoun f) (C by.battery (C (x.toNoun f) layer2)))) by.uni.battery
      = some (Tone.zero (r.toNoun f)) := by
  obtain ⟨hx, hy, rfl⟩ := uniG_some h
  rw [uniK_toNoun, ← fin_toNoun f hx, ← fin_toNoun f hy]
  exact uniByT_l2 lib f (fin x) (fin y) (uniF (fin x) (fin y)) gul tr (fun k => rfl)

end guarded

end KTr

/-! ## The induction hypotheses out of the way of `simp [*]`

The run of a loop with two `$` in one branch is staged (see the entries of the two traps in
`tools/linkgen/spec-l2m.txt`): while the run is simplified with every hypothesis as a rule, the induction
hypotheses stay under `Kept`, and come back for `l2_rec`. -/

/-- A hypothesis that `simp [*]` reads as an opaque fact. -/
structure Kept (p : Prop) : Prop where
  out : p

open Lean Elab Tactic Meta in
/-- Put every induction hypothesis of the run (a local `∀ .., minkR .. = ..`) under `Kept`. -/
elab "l2m_keep" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData.headBeta.consumeMData
    unless t.isForall do continue
    let concl := t.getForallBody
    unless concl.isAppOfArity ``Eq 3 && (concl.getArg! 1).isAppOf ``Formalization.SkaModel.minkR do continue
    let (pf, ty) ← g.withContext do
      let pf ← mkAppM ``Kept.mk #[d.toExpr]
      pure (pf, ← inferType pf)
    let g1 ← g.assert d.userName ty pf
    let (_, g2) ← g1.intro1P
    g ← g2.clear d.fvarId
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- Take the hypotheses under `Kept` out again. -/
elab "l2m_unkeep" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Kept 1 do continue
    let pf ← g.withContext <| mkAppM ``Kept.out #[d.toExpr]
    let g1 ← g.assert d.userName (t.getArg! 0) pf
    let (_, g2) ← g1.intro1P
    g ← g2.clear d.fvarId
  replaceMainGoal [g]

example (lib : Lib) (s f : Noun) (ih : ∀ (gul : Noun) (tr : Trace), minkR lib gul tr s f = some (Tone.zero (A 0)))
    (gul : Noun) (tr : Trace) : minkR lib gul tr s f = some (Tone.zero (A 0)) := by
  l2m_keep
  fail_if_success (simp [*]; done)
  l2m_unkeep
  exact ih gul tr

/-! ## The two orders as tests that no tactic evaluates

A hypothesis `morF mugF a b = true` of a case of the induction is evaluated by `contradiction` (it looks for two
constructors) and the evaluation of `+mug` on a variable runs out of recursion depth; the loops below test the
orders through these two names. -/

/-- `+mor` on two nouns. -/
@[irreducible] def morT (a b : Noun) : Bool := morF mugF a b

/-- `+gor` on two nouns. -/
@[irreducible] def gorT (a b : Noun) : Bool := gorF mugF a b

theorem morT_eq (a b : Noun) : morF mugF a b = morT a b := by unfold morT; rfl

theorem gorT_eq (a b : Noun) : gorF mugF a b = gorT a b := by unfold gorT; rfl

/-! ## `join-info`: the trees of `(map @uvre info-reg)` -/

theorem flag_eq (a b : Bool) : (flag a = flag b) = (a = b) := by
  cases a <;> cases b <;> simp [flag]

theorem setNounA_eq (a b : FinMap Nat Unit) : (Treap.setNoun a = Treap.setNoun b) = (a = b) :=
  propext ⟨fun h => State.setNoun_inj h, fun h => h ▸ rfl⟩

/-- The encoder of `info-reg` is injective (the test `=(a b)` of the loop is the equality of the values). -/
theorem InfoRegT.toNoun_eq (a b : InfoRegT FinMap) : (a.toNoun = b.toNoun) = (a = b) := by
  apply propext
  constructor
  · intro h
    cases a; cases b
    simp only [InfoRegT.toNoun_mk, Noun.cell.injEq, flag_eq, setNounA_eq, unitNoun_A_eq, unitNoun_n_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    subst h1 h2 h3 h4 h5 h6 h7 h8
    rfl
  · intro h; rw [h]

section info

attribute [local instance] SkaModel.Ana.tkeyNat

/-- A tree of registers with their `info-reg`. -/
abbrev InfoTree := KTr Nat (InfoRegT FinMap)

/-- **The noun of a tree** of `(map @uvre info-reg)`. -/
noncomputable def infoTreeNoun (t : InfoTree) : Noun := t.toNoun InfoRegT.toNoun

theorem infoTreeNoun_nil : infoTreeNoun KTr.nil = A 0 := rfl

theorem infoTreeNoun_node (k : Nat) (v : InfoRegT FinMap) (l r : InfoTree) :
    infoTreeNoun (KTr.node k v l r) = C (C (A k) v.toNoun) (C (infoTreeNoun l) (infoTreeNoun r)) := rfl

theorem infoTreeNoun_inj : ∀ a b : InfoTree, infoTreeNoun a = infoTreeNoun b → a = b
  | KTr.nil, KTr.nil, _ => rfl
  | KTr.nil, KTr.node _ _ _ _, h => by cases h
  | KTr.node _ _ _ _, KTr.nil, h => by cases h
  | KTr.node ka va la ra, KTr.node kb vb lb rb, h => by
    simp only [infoTreeNoun_node, Noun.cell.injEq, Noun.atom.injEq, InfoRegT.toNoun_eq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [h1, h2, infoTreeNoun_inj la lb h3, infoTreeNoun_inj ra rb h4]

theorem infoTreeNoun_eq (a b : InfoTree) : (infoTreeNoun a = infoTreeNoun b) = (a = b) :=
  propext ⟨infoTreeNoun_inj a b, fun h => h ▸ rfl⟩

open Classical in
/-- **The loop of `join-info`** as the run meets it, on any two trees.  The test of `+mor` is the outermost one (the
Hoon tests `=(a b)` first; the two tests are pure): every case of the induction then has the order of the two keys as
a hypothesis, and the run never simplifies a branch under an order that nothing decides (that simp runs out of
memory: `S/l2m/r4/a4-d49.log` against `a4-d50.log`). -/
noncomputable def joinInfoP : Nat → InfoTree → InfoTree → Option InfoTree
  | 0, _, _ => none
  | _ + 1, _, KTr.nil => some KTr.nil
  | _ + 1, KTr.nil, KTr.node _ _ _ _ => some KTr.nil
  | n + 1, KTr.node ka va la ra, KTr.node kb vb lb rb =>
    if morT (A ka) (A kb) then
      if (ka = kb ∧ va = vb) ∧ la = lb ∧ ra = rb then some (KTr.node ka va la ra)
      else if kb = ka then
        (joinInfoP n la lb).bind fun l => (joinInfoP n ra rb).bind fun r =>
          some (KTr.node kb (joinRegT va vb) l r)
      else if gorT (A kb) (A ka) then
        (joinInfoP n la (KTr.node kb vb lb KTr.nil)).bind fun x =>
          (joinInfoP n (KTr.node ka va la ra) rb).bind fun y => KTr.uniG x y
      else
        (joinInfoP n ra (KTr.node kb vb KTr.nil rb)).bind fun x =>
          (joinInfoP n (KTr.node ka va la ra) lb).bind fun y => KTr.uniG x y
    else if (ka = kb ∧ va = vb) ∧ la = lb ∧ ra = rb then some (KTr.node ka va la ra)
    else if gorT (A ka) (A kb) then
      (joinInfoP n (KTr.node ka va la KTr.nil) lb).bind fun x =>
        (joinInfoP n ra (KTr.node kb vb lb rb)).bind fun y => KTr.uniG x y
    else
      (joinInfoP n (KTr.node ka va KTr.nil ra) rb).bind fun x =>
        (joinInfoP n la (KTr.node kb vb lb rb)).bind fun y => KTr.uniG x y

/-- The written-out loop is the guarded loop at `join-reg`. -/
theorem joinInfoP_joinP : ∀ (n : Nat) (a b : InfoTree),
    joinInfoP n a b = KTr.joinP (fun x y => some (joinRegT x y)) n a b := by
  intro n
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    cases b with
    | nil => cases a <;> rfl
    | node kb vb lb rb =>
      cases a with
      | nil => rfl
      | node ka va la ra =>
        rw [KTr.joinP_node, joinInfoP]
        have e : (KTr.eqb (KTr.node ka va la ra) (KTr.node kb vb lb rb) = true)
            = ((ka = kb ∧ va = vb) ∧ la = lb ∧ ra = rb) := by
          apply propext
          rw [KTr.eqb_iff]
          constructor
          · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
        by_cases c : KTr.eqb (KTr.node ka va la ra) (KTr.node kb vb lb rb) = true
        · rw [if_pos c]; simp only [if_pos (e ▸ c), ite_self]
        · rw [if_neg c]; simp only [if_neg (e ▸ c)]
          simp only [ih, ← morT_eq, ← gorT_eq]
          rfl

/-- **`+uni:by`** in the loop of `join-info`. -/
theorem uniInfo_l2 (lib : Lib) (x y r : InfoTree) (h : KTr.uniG x y = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.uni.battery (C (infoTreeNoun y) (C by.battery (C (infoTreeNoun x) layer2))))
      by.uni.battery = some (Tone.zero (infoTreeNoun r)) :=
  KTr.uniG_l2 lib InfoRegT.toNoun x y r h gul tr

/-- The tree that `join-info` returns on two maps of the compiler model. -/
noncomputable def joinInfoR (a b : TreapMap mugF (InfoRegT FinMap)) : InfoTree :=
  KTr.join KTr.uniK (fun x y => some (joinRegT x y)) (KTr.ofTr a.1) (KTr.ofTr b.1)

/-- The noun of a map of the compiler model is the noun of its tree. -/
theorem infoMap_noun (a : TreapMap mugF (InfoRegT FinMap)) :
    HoonMap.toNoun InfoRegT.toNoun a = infoTreeNoun (KTr.ofTr a.1) :=
  (KTr.ofTr_toNoun InfoRegT.toNoun a.1).symm

theorem joinInfoT_noun (a b : TreapMap mugF (InfoRegT FinMap)) :
    HoonMap.toNoun InfoRegT.toNoun (joinInfoT joinRegT a b) = infoTreeNoun (joinInfoR a b) :=
  joinInfoT_toNoun InfoRegT.toNoun joinRegT a b

/-- **The trap's model returns on the trees of two maps**, with the fuel of the twin. -/
theorem joinInfoP_run (a b : TreapMap mugF (InfoRegT FinMap)) :
    joinInfoP ((KTr.ofTr a.1).size + (KTr.ofTr b.1).size + 1) (KTr.ofTr a.1) (KTr.ofTr b.1)
      = some (joinInfoR a b) := by
  rw [joinInfoP_joinP]
  exact KTr.joinP_eq _ _ _ _ (Nat.lt_succ_self _) (KTr.ofTr_ok a) (KTr.ofTr_ok b)

end info

/-! ## `join-imms`: the trees of `(jug * @uvre)`

```hoon
    ?:  =(p.n.b p.n.a)
      =/  v  (~(int in q.n.a) q.n.b)
      =/  l  $(a l.a, b l.b)
      =/  r  $(a r.a, b r.b)
      ?:  =(~ v)  (~(uni by l) r)
      [[p.n.b v] l r]
```
the other branches as `join-info`. -/

section imms

/-- A tree of nouns with their sets of registers. -/
abbrev ImmsTree := KTr Noun (FinMap Nat Unit)

/-- **The noun of a tree** of `(jug * @uvre)`. -/
noncomputable def immsTreeNoun (t : ImmsTree) : Noun := t.toNoun (fun s : FinMap Nat Unit => Treap.setNoun s)

theorem immsTreeNoun_nil : immsTreeNoun KTr.nil = A 0 := rfl

theorem immsTreeNoun_node (k : Noun) (v : FinMap Nat Unit) (l r : ImmsTree) :
    immsTreeNoun (KTr.node k v l r) = C (C k (Treap.setNoun v)) (C (immsTreeNoun l) (immsTreeNoun r)) := rfl

theorem immsTreeNoun_inj : ∀ a b : ImmsTree, immsTreeNoun a = immsTreeNoun b → a = b
  | KTr.nil, KTr.nil, _ => rfl
  | KTr.nil, KTr.node _ _ _ _, h => by cases h
  | KTr.node _ _ _ _, KTr.nil, h => by cases h
  | KTr.node ka va la ra, KTr.node kb vb lb rb, h => by
    simp only [immsTreeNoun_node, Noun.cell.injEq, setNounA_eq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [h1, h2, immsTreeNoun_inj la lb h3, immsTreeNoun_inj ra rb h4]

theorem immsTreeNoun_eq (a b : ImmsTree) : (immsTreeNoun a = immsTreeNoun b) = (a = b) :=
  propext ⟨immsTreeNoun_inj a b, fun h => h ▸ rfl⟩

/-- The test `=(~ v)` of the loop. -/
theorem setNoun_nil_eq (s : FinMap Nat Unit) : (A 0 = Treap.setNoun s) = ((Treap.tap s).isEmpty = true) :=
  propext ⟨fun h => (fs_nil_iff s).1 h.symm, fun h => ((fs_nil_iff s).2 h).symm⟩

open Classical in
/-- **The loop of `join-imms`** as the run meets it, on any two trees. -/
noncomputable def joinImmsP : Nat → ImmsTree → ImmsTree → Option ImmsTree
  | 0, _, _ => none
  | _ + 1, _, KTr.nil => some KTr.nil
  | _ + 1, KTr.nil, KTr.node _ _ _ _ => some KTr.nil
  | n + 1, KTr.node ka va la ra, KTr.node kb vb lb rb =>
    if morT ka kb then
      if (ka = kb ∧ va = vb) ∧ la = lb ∧ ra = rb then some (KTr.node ka va la ra)
      else if kb = ka then
        if (Treap.tap (intIn va vb)).isEmpty then
          (joinImmsP n la lb).bind fun l => (joinImmsP n ra rb).bind fun r => KTr.uniG l r
        else
          (joinImmsP n la lb).bind fun l => (joinImmsP n ra rb).bind fun r =>
            some (KTr.node kb (intIn va vb) l r)
      else if gorT kb ka then
        (joinImmsP n la (KTr.node kb vb lb KTr.nil)).bind fun x =>
          (joinImmsP n (KTr.node ka va la ra) rb).bind fun y => KTr.uniG x y
      else
        (joinImmsP n ra (KTr.node kb vb KTr.nil rb)).bind fun x =>
          (joinImmsP n (KTr.node ka va la ra) lb).bind fun y => KTr.uniG x y
    else if (ka = kb ∧ va = vb) ∧ la = lb ∧ ra = rb then some (KTr.node ka va la ra)
    else if gorT ka kb then
      (joinImmsP n (KTr.node ka va la KTr.nil) lb).bind fun x =>
        (joinImmsP n ra (KTr.node kb vb lb rb)).bind fun y => KTr.uniG x y
    else
      (joinImmsP n (KTr.node ka va KTr.nil ra) rb).bind fun x =>
        (joinImmsP n la (KTr.node kb vb lb rb)).bind fun y => KTr.uniG x y

/-- The value at a key of both roots, as the loop tests it. -/
theorem immsV_match (kb : Noun) (va vb : FinMap Nat Unit) (l r : ImmsTree) :
    (if (Treap.tap (intIn va vb)).isEmpty then KTr.uniG l r else some (KTr.node kb (intIn va vb) l r)) =
      (match immsV va vb with
       | some v => some (KTr.node kb v l r)
       | none => KTr.uniG l r) := by
  unfold immsV
  by_cases c : (Treap.tap (intIn va vb)).isEmpty = true
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c]

/-- The written-out loop is the guarded loop at the value of `join-imms`. -/
theorem joinImmsP_joinP : ∀ (n : Nat) (a b : ImmsTree), joinImmsP n a b = KTr.joinP immsV n a b := by
  intro n
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    cases b with
    | nil => cases a <;> rfl
    | node kb vb lb rb =>
      cases a with
      | nil => rfl
      | node ka va la ra =>
        rw [KTr.joinP_node, joinImmsP]
        have e : (KTr.eqb (KTr.node ka va la ra) (KTr.node kb vb lb rb) = true)
            = ((ka = kb ∧ va = vb) ∧ la = lb ∧ ra = rb) := by
          apply propext
          rw [KTr.eqb_iff]
          constructor
          · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
        by_cases c : KTr.eqb (KTr.node ka va la ra) (KTr.node kb vb lb rb) = true
        · rw [if_pos c]; simp only [if_pos (e ▸ c), ite_self]
        · rw [if_neg c]; simp only [if_neg (e ▸ c)]
          have ek : ∀ k : Noun, (TKey.enc k : Noun) = k := fun _ => rfl
          simp only [ih, ek, ← morT_eq, ← gorT_eq]
          by_cases c2 : morF mugF ka kb = true
          · rw [if_pos c2, if_pos c2]
            by_cases c3 : kb = ka
            · rw [if_pos c3, if_pos c3]
              by_cases c4 : (Treap.tap (intIn va vb)).isEmpty = true
              · have hv : immsV va vb = none := by unfold immsV; rw [if_pos c4]
                rw [if_pos c4, hv]
              · have hv : immsV va vb = some (intIn va vb) := by unfold immsV; rw [if_neg c4]
                rw [if_neg c4, hv]
            · rw [if_neg c3, if_neg c3]
          · rw [if_neg c2, if_neg c2]

/-- **`+uni:by`** in the loop of `join-imms`. -/
theorem uniImms_l2 (lib : Lib) (x y r : ImmsTree) (h : KTr.uniG x y = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.uni.battery (C (immsTreeNoun y) (C by.battery (C (immsTreeNoun x) layer2))))
      by.uni.battery = some (Tone.zero (immsTreeNoun r)) :=
  KTr.uniG_l2 lib (fun s : FinMap Nat Unit => Treap.setNoun s) x y r h gul tr

/-- The tree that `join-imms` returns on two jugs of the driver. -/
noncomputable def joinImmsR (a b : FinMap Noun (FinMap Nat Unit)) : ImmsTree :=
  KTr.join KTr.uniK immsV (KTr.treeOf a) (KTr.treeOf b)

/-- The noun of a jug of the driver is the noun of its tree. -/
theorem immsJug_noun (a : FinMap Noun (FinMap Nat Unit)) : jugN a = immsTreeNoun (KTr.treeOf a) :=
  (KTr.treeOf_toNoun _ a).symm

theorem joinImmsT_noun (a b : FinMap Noun (FinMap Nat Unit)) :
    jugN (joinImmsT a b) = immsTreeNoun (joinImmsR a b) :=
  joinImmsT_toNoun _ a b

/-- **The trap's model returns on the trees of two jugs**, with the fuel of the twin. -/
theorem joinImmsP_run (a b : FinMap Noun (FinMap Nat Unit)) :
    joinImmsP ((KTr.treeOf a).size + (KTr.treeOf b).size + 1) (KTr.treeOf a) (KTr.treeOf b)
      = some (joinImmsR a b) := by
  rw [joinImmsP_joinP]
  exact KTr.joinP_eq _ _ _ _ (Nat.lt_succ_self _) (KTr.treeOf_ok a) (KTr.treeOf_ok b)

end imms

end Link
end Formalization

#print axioms Formalization.Link.KTr.joinP_eq
#print axioms Formalization.Link.KTr.uniG_l2
#print axioms Formalization.Link.InfoRegT.toNoun_eq
#print axioms Formalization.Link.infoTreeNoun_eq
#print axioms Formalization.Link.joinInfoP_joinP
#print axioms Formalization.Link.uniInfo_l2
#print axioms Formalization.Link.joinInfoT_noun
#print axioms Formalization.Link.joinInfoP_run
#print axioms Formalization.Link.morT_eq
#print axioms Formalization.Link.gorT_eq
#print axioms Formalization.Link.immsTreeNoun_eq
#print axioms Formalization.Link.setNoun_nil_eq
#print axioms Formalization.Link.joinImmsP_joinP
#print axioms Formalization.Link.uniImms_l2
#print axioms Formalization.Link.joinImmsT_noun
#print axioms Formalization.Link.joinImmsP_run
