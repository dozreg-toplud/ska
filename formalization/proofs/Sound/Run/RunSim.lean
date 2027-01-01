import proofs.Sound.Run.RunReq
import proofs.Sound.Run.RunParts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Runs on two stores and two codes

The layer that every law with emitted operations reads.  A law of an arm that puts operations in front of a block
(`+mede`, `+kern`, `+copy`) says: the new code under fewer requests does what the old code does under more.  The
two runs are on stores that differ in registers the old code never names.

* `Agree N m m'`: two stores hold the same below `N`.  `Above N m a`: `a` is `m` from `N` up.
* `execPole_agree`, `runOps_agree`, `evalPass_agree`, `finStep_agree`, `fills_agree`: an op, a body, the passing
  of arguments, a terminator, a list of requests, whose registers are below `N`, do the same on two stores that
  agree below `N`, and leave both as they are from `N` up.
* `BRel`, `ORel`: two outcomes of a block are the same up to a relation on the stores.
* `runFrom_sim2`, `runFrom_sim`: **the simulation principle** (a relation on store and jump together; the form
  with one jump and a relation on the stores).  Two codes and two request lists whose blocks give related outcomes
  on related stores, at every jump of a set closed under what the blocks jump to, give the same run.
* `runOps_append`: a body in two parts.
* `EntryRel`, `blockRest_pre`, `blockStep_pre`: a block with the ops `K` in front under the requests `M`, against
  the block without them under the requests `L`, when `M` then `K` do to a store what `L` does (`EntryRel`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Stores that agree below a bound -/

/-- Two stores hold the same below `N`. -/
def Agree (N : Nat) (m m' : Regs) : Prop := ∀ x, x < N → HoonMap.get m' x = HoonMap.get m x

/-- The store `a` is `m` from `N` up. -/
def Above (N : Nat) (m a : Regs) : Prop := ∀ x, N ≤ x → HoonMap.get a x = HoonMap.get m x

theorem Agree.refl (N : Nat) (m : Regs) : Agree N m m := fun _ _ => rfl

theorem Agree.symm {N : Nat} {m m' : Regs} (h : Agree N m m') : Agree N m' m := fun x hx => (h x hx).symm

theorem Agree.trans {N : Nat} {m a b : Regs} (h1 : Agree N m a) (h2 : Agree N a b) : Agree N m b :=
  fun x hx => (h2 x hx).trans (h1 x hx)

theorem Above.refl (N : Nat) (m : Regs) : Above N m m := fun _ _ => rfl

theorem Above.trans {N : Nat} {m a b : Regs} (h1 : Above N m a) (h2 : Above N a b) : Above N m b :=
  fun x hx => (h2 x hx).trans (h1 x hx)

theorem Agree.put {N : Nat} {m m' : Regs} (h : Agree N m m') (d : Nat) (u : Option Noun) :
    Agree N (HoonMap.put m d u) (HoonMap.put m' d u) := by
  intro x hx
  simp only [HoonMap.get_put]
  split
  · rfl
  · exact h x hx

/-- A put at or above `N` on one side keeps the agreement. -/
theorem Agree.put_right {N : Nat} {m m' : Regs} (h : Agree N m m') (d : Nat) (u : Option Noun) (hd : N ≤ d) :
    Agree N m (HoonMap.put m' d u) := by
  intro x hx
  rw [HoonMap.get_put, ite_eq_right (by omega)]
  exact h x hx

theorem Above.put (N : Nat) (m : Regs) (d : Nat) (u : Option Noun) (hd : d < N) : Above N m (HoonMap.put m d u) := by
  intro x hx
  rw [HoonMap.get_put, ite_eq_right (by omega)]

theorem read_agree {N : Nat} {m m' : Regs} (h : Agree N m m') {s : Nat} (hs : s < N) : read s m' = read s m := by
  unfold read; rw [h s hs]

theorem mapM_read_agree {N : Nat} {m m' : Regs} (h : Agree N m m') :
    ∀ (v : List Nat), (∀ s ∈ v, s < N) → v.mapM (read · m') = v.mapM (read · m)
  | [], _ => rfl
  | a :: t, hv => by
    simp only [List.mapM_cons]
    rw [read_agree h (hv a (by simp)), mapM_read_agree h t (fun s hs => hv s (by simp [hs]))]

/-! ## 2. An op on two stores -/

/-- Two results of a local op on the stores `m` and `m'`: the same tone and trace, stores that agree below `N`
and are `m` and `m'` from `N` up. -/
def LRel (N : Nat) (m m' : Regs) : Option (Tone × Regs × Trace) → Option (Tone × Regs × Trace) → Prop
  | none, none => True
  | some (t, a, tr), some (t', a', tr') => t = t' ∧ tr = tr' ∧ Agree N a a' ∧ Above N m a ∧ Above N m' a'
  | _, _ => False

/-- The same for an op that may call. -/
def PRel (N : Nat) (m m' : Regs) :
    Option (Tone × Regs × Trace × σ) → Option (Tone × Regs × Trace × σ) → Prop
  | none, none => True
  | some (t, a, tr, st), some (t', a', tr', st') =>
      t = t' ∧ tr = tr' ∧ st = st' ∧ Agree N a a' ∧ Above N m a ∧ Above N m' a'
  | _, _ => False

theorem LRel.bind {N : Nat} {m m' : Regs} {α : Type} (o : Option α) {f f' : α → Option (Tone × Regs × Trace)}
    (h : ∀ v, LRel N m m' (f v) (f' v)) : LRel N m m' (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some v => exact h v

theorem LRel.same {N : Nat} {m m' : Regs} (h : Agree N m m') (t : Tone) (tr : Trace) :
    LRel N m m' (some (t, m, tr)) (some (t, m', tr)) := ⟨rfl, rfl, h, Above.refl _ _, Above.refl _ _⟩

theorem LRel.put {N : Nat} {m m' : Regs} (h : Agree N m m') (t : Tone) (tr : Trace) {d : Nat} (hd : d < N)
    (u : Option Noun) : LRel N m m' (some (t, HoonMap.put m d u, tr)) (some (t, HoonMap.put m' d u, tr)) :=
  ⟨rfl, rfl, h.put d u, Above.put _ _ _ _ hd, Above.put _ _ _ _ hd⟩

theorem PRel.bind {N : Nat} {m m' : Regs} {α : Type} (o : Option α)
    {f f' : α → Option (Tone × Regs × Trace × σ)}
    (h : ∀ v, PRel N m m' (f v) (f' v)) : PRel N m m' (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some v => exact h v

theorem PRel.same {N : Nat} {m m' : Regs} (h : Agree N m m') (t : Tone) (tr : Trace) (st : σ) :
    PRel N m m' (some (t, m, tr, st)) (some (t, m', tr, st)) :=
  ⟨rfl, rfl, rfl, h, Above.refl _ _, Above.refl _ _⟩

theorem PRel.put {N : Nat} {m m' : Regs} (h : Agree N m m') (t : Tone) (tr : Trace) (st : σ) {d : Nat}
    (hd : d < N) (u : Option Noun) :
    PRel N m m' (some (t, HoonMap.put m d u, tr, st)) (some (t, HoonMap.put m' d u, tr, st)) :=
  ⟨rfl, rfl, rfl, h.put d u, Above.put _ _ _ _ hd, Above.put _ _ _ _ hd⟩

/-- A local op whose registers are below `N`, on two stores that agree below `N`. -/
theorem localPole_agree {N : Nat} {m m' : Regs} (h : Agree N m m') (scry : Noun) (p : Pole) (tr : Trace)
    (hp : ∀ x ∈ Opt.poleRegs p, x < N) :
    LRel N m m' (localPole libT scry p m tr) (localPole libT scry p m' tr) := by
  have hr : ∀ s, s ∈ Opt.poleRegs p → read s m' = read s m := fun s hs => read_agree h (hp s hs)
  have hg : ∀ s, s ∈ Opt.poleRegs p → HoonMap.get m' s = HoonMap.get m s := fun s hs => h s (hp s hs)
  cases p with
  | imm n d => exact LRel.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | mov s d =>
    simp only [localPole, move]
    rw [hg s (by simp [Opt.poleRegs])]
    cases HoonMap.get m s with
    | none => trivial
    | some u => exact LRel.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | inc s d =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRel.bind _ fun v => ?_
    cases v with
    | atom a => exact LRel.put h _ _ (hp d (by simp [Opt.poleRegs])) _
    | cell _ _ => exact LRel.same h _ _
  | con a t d =>
    simp only [localPole]
    rw [hr a (by simp [Opt.poleRegs]), hr t (by simp [Opt.poleRegs])]
    refine LRel.bind _ fun v => LRel.bind _ fun v' => ?_
    exact LRel.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | hed s d =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRel.bind _ fun v => ?_
    cases v with
    | atom a => trivial
    | cell _ _ => exact LRel.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | tal s d =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRel.bind _ fun v => ?_
    cases v with
    | atom a => trivial
    | cell _ _ => exact LRel.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | cel s =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRel.bind _ fun v => ?_
    cases v <;> exact LRel.same h _ _
  | lob s =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRel.bind _ fun v => ?_
    split <;> exact LRel.same h _ _
  | equ l r =>
    simp only [localPole]
    rw [hr l (by simp [Opt.poleRegs]), hr r (by simp [Opt.poleRegs])]
    exact LRel.bind _ fun v => LRel.bind _ fun v' => LRel.same h _ _
  | hsp _ _ => exact LRel.same h _ _
  | hse _ _ => exact LRel.same h _ _
  | hdp n s _ => exact LRel.same h _ _
  | hde n _ _ => exact LRel.same h _ _
  | htp n s _ =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact LRel.bind _ fun v => LRel.same h _ _
  | hmp a v _ =>
    simp only [localPole]
    rw [mapM_read_agree h v (fun s hs => hp s (by simpa [Opt.poleRegs] using hs))]
    exact LRel.bind _ fun v => LRel.same h _ _
  | hcp _ _ => exact LRel.same h _ _
  | hte => exact LRel.bind _ fun v => LRel.same h _ _
  | spy e s d =>
    simp only [localPole]
    rw [hr e (by simp [Opt.poleRegs]), hr s (by simp [Opt.poleRegs])]
    split
    · exact LRel.same h _ _
    · refine LRel.bind _ fun v => LRel.bind _ fun v' => LRel.bind _ fun x => LRel.bind _ fun y => ?_
      cases y with
      | block => exact LRel.same h _ _
      | hunk => exact LRel.same h _ _
      | val z => exact LRel.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | nok _ _ _ => trivial
  | cal _ _ _ => trivial
  | caf _ _ _ _ => trivial
  | cam _ _ _ _ => trivial
  | csl _ _ _ => trivial
  | csf _ _ _ _ => trivial
  | csm _ _ _ _ => trivial
  | rtl _ _ => trivial

theorem afterCall_agree {N : Nat} {m m' : Regs} (h : Agree N m m') (st : σ) (tr : Trace) {d : Nat} (hd : d < N)
    (ton : Tone) : PRel N m m' (afterCall st m tr d ton) (afterCall st m' tr d ton) := by
  cases ton with
  | zero p => exact PRel.put h _ _ _ hd _
  | one b => exact PRel.same h _ _ _
  | two t => exact PRel.same h _ _ _

/-- **An op whose registers are below `N`, on two stores that agree below `N`.** -/
theorem execPole_agree {N : Nat} {m m' : Regs} (h : Agree N m m') (O : Oracle σ) (scry : Noun) (st : σ) (p : Pole)
    (tr : Trace) (hp : ∀ x ∈ Opt.poleRegs p, x < N) :
    PRel N m m' (execPole libT O scry st p m tr) (execPole libT O scry st p m' tr) := by
  have hr : ∀ s, s ∈ Opt.poleRegs p → read s m' = read s m := fun s hs => read_agree h (hp s hs)
  have hloc : ∀ q : Pole, q = p →
      PRel N m m' ((localPole libT scry q m tr).map fun (x : Tone × Regs × Trace) => (x.1, x.2.1, x.2.2, st))
        ((localPole libT scry q m' tr).map fun (x : Tone × Regs × Trace) => (x.1, x.2.1, x.2.2, st)) := by
    intro q hq
    subst hq
    have := localPole_agree h scry q tr hp
    cases h1 : localPole libT scry q m tr with
    | none =>
      cases h2 : localPole libT scry q m' tr with
      | none => trivial
      | some y => rw [h1, h2] at this; exact this.elim
    | some x =>
      cases h2 : localPole libT scry q m' tr with
      | none => rw [h1, h2] at this; exact this.elim
      | some y =>
        rw [h1, h2] at this
        obtain ⟨t, a, tr1⟩ := x
        obtain ⟨t', a', tr1'⟩ := y
        exact ⟨this.1, this.2.1, rfl, this.2.2⟩
  cases p with
  | nok u f d =>
    simp only [execPole]
    rw [hr u (by simp [Opt.poleRegs]), hr f (by simp [Opt.poleRegs])]
    refine PRel.bind _ fun v => PRel.bind _ fun v' => PRel.bind _ fun x => ?_
    obtain ⟨ton, st'⟩ := x
    cases ton with
    | zero p => exact PRel.put h _ _ _ (hp d (by simp [Opt.poleRegs])) _
    | one b => exact PRel.same h _ _ _
    | two t => exact PRel.same h _ _ _
  | cal a v d =>
    simp only [execPole]
    rw [mapM_read_agree h v (fun s hs => hp s (by simp [Opt.poleRegs, hs]))]
    exact PRel.bind _ fun vs => PRel.bind _ fun x => afterCall_agree h _ _ (hp d (by simp [Opt.poleRegs])) _
  | caf a v d _ =>
    simp only [execPole]
    rw [mapM_read_agree h v (fun s hs => hp s (by simp [Opt.poleRegs, hs]))]
    exact PRel.bind _ fun vs => PRel.bind _ fun x => afterCall_agree h _ _ (hp d (by simp [Opt.poleRegs])) _
  | cam a v d _ =>
    simp only [execPole]
    rw [mapM_read_agree h v (fun s hs => hp s (by simp [Opt.poleRegs, hs]))]
    exact PRel.bind _ fun vs => PRel.bind _ fun x => afterCall_agree h _ _ (hp d (by simp [Opt.poleRegs])) _
  | csl a s d =>
    simp only [execPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact PRel.bind _ fun vs => PRel.bind _ fun x => afterCall_agree h _ _ (hp d (by simp [Opt.poleRegs])) _
  | csf a s d _ =>
    simp only [execPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact PRel.bind _ fun vs => PRel.bind _ fun x => afterCall_agree h _ _ (hp d (by simp [Opt.poleRegs])) _
  | csm a s d _ =>
    simp only [execPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact PRel.bind _ fun vs => PRel.bind _ fun x => afterCall_agree h _ _ (hp d (by simp [Opt.poleRegs])) _
  | imm _ _ => exact hloc _ rfl
  | mov _ _ => exact hloc _ rfl
  | inc _ _ => exact hloc _ rfl
  | con _ _ _ => exact hloc _ rfl
  | hed _ _ => exact hloc _ rfl
  | tal _ _ => exact hloc _ rfl
  | cel _ => exact hloc _ rfl
  | lob _ => exact hloc _ rfl
  | equ _ _ => exact hloc _ rfl
  | hsp _ _ => exact hloc _ rfl
  | hse _ _ => exact hloc _ rfl
  | hdp _ _ _ => exact hloc _ rfl
  | hde _ _ _ => exact hloc _ rfl
  | rtl _ _ => exact hloc _ rfl
  | hmp _ _ _ => exact hloc _ rfl
  | htp _ _ _ => exact hloc _ rfl
  | hcp _ _ => exact hloc _ rfl
  | hte => exact hloc _ rfl
  | spy _ _ _ => exact hloc _ rfl

/-- What `PRel` says of two results that are there. -/
theorem PRel.cases {N : Nat} {m m' : Regs} {x y : Option (Tone × Regs × Trace × σ)} (h : PRel N m m' x y) :
    (x = none ∧ y = none) ∨ ∃ t a a' tr st, x = some (t, a, tr, st) ∧ y = some (t, a', tr, st) ∧ Agree N a a' ∧
      Above N m a ∧ Above N m' a' := by
  cases x with
  | none =>
    cases y with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some y => exact h.elim
  | some x =>
    cases y with
    | none => exact h.elim
    | some y =>
      obtain ⟨t, a, tr, st⟩ := x
      obtain ⟨t', a', tr', st'⟩ := y
      obtain ⟨rfl, rfl, rfl, h1, h2, h3⟩ := h
      exact Or.inr ⟨_, _, _, _, _, rfl, rfl, h1, h2, h3⟩

/-- Two results of the taking apart of a product behind a call, on the stores `m` and `m'`: the same ops left,
stores that agree below `N` and are `m` and `m'` from `N` up. -/
def TRel (N : Nat) (m m' : Regs) : Option (Regs × List Pole) → Option (Regs × List Pole) → Prop
  | none, none => True
  | some (a, K), some (a', K') => K = K' ∧ Agree N a a' ∧ Above N m a ∧ Above N m' a'
  | _, _ => False

theorem TRel.cases {N : Nat} {m m' : Regs} {x y : Option (Regs × List Pole)} (h : TRel N m m' x y) :
    (x = none ∧ y = none) ∨ ∃ a a' K, x = some (a, K) ∧ y = some (a', K) ∧ Agree N a a' ∧
      Above N m a ∧ Above N m' a' := by
  cases x with
  | none =>
    cases y with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some y => exact h.elim
  | some x =>
    cases y with
    | none => exact h.elim
    | some y =>
      obtain ⟨a, K⟩ := x
      obtain ⟨a', K'⟩ := y
      obtain ⟨rfl, h1, h2, h3⟩ := h
      exact Or.inr ⟨_, _, _, rfl, rfl, h1, h2, h3⟩

/-- A result on two stores made from `m` and `m'` by a put below `N` is a result on `m` and `m'`. -/
theorem TRel.above {N : Nat} {m m' a a' : Regs} (hU : Above N m a) (hU' : Above N m' a')
    {x y : Option (Regs × List Pole)} (h : TRel N a a' x y) : TRel N m m' x y := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨b, b', K, rfl, rfl, hB, hV, hV'⟩
  · trivial
  · exact ⟨rfl, hB, hU.trans hV, hU'.trans hV'⟩

/-- The loop over the `%rtl` ops behind a call, whose registers are below `N`, on two stores that agree below
`N`. -/
theorem rtlLoop_agree {N : Nat} (parts : List Noun) :
    ∀ (bod : List Pole), (∀ p ∈ bod, ∀ x ∈ Opt.poleRegs p, x < N) → ∀ (m m' : Regs), Agree N m m' →
      TRel N m m' (rtlLoop parts m bod) (rtlLoop parts m' bod)
  | [], _, m, m', h => by
    rw [rtlLoop_nil, rtlLoop_nil]; exact ⟨rfl, h, Above.refl _ _, Above.refl _ _⟩
  | p :: bod, hops, m, m', h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      have hd : d < N := hops (Pole.rtl i d) (by simp) d (by simp [Opt.poleRegs])
      rw [rtlLoop_rtl, rtlLoop_rtl]
      cases parts[i]? with
      | none => trivial
      | some v =>
        exact TRel.above (Above.put _ _ _ _ hd) (Above.put _ _ _ _ hd)
          (rtlLoop_agree parts bod (fun q hq => hops q (by simp [hq])) _ _ (h.put d (some v)))
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts m h1, rtlLoop_stop parts m' h1]
      exact ⟨rfl, h, Above.refl _ _, Above.refl _ _⟩

/-- The taking apart behind a call into `d`, on two stores that agree below `N`. -/
theorem takeCall_agree {N : Nat} (sap : Rets) {d : Nat} (hd : d < N) (bod : List Pole)
    (hops : ∀ p ∈ bod, ∀ x ∈ Opt.poleRegs p, x < N) {m m' : Regs} (h : Agree N m m') :
    TRel N m m' (takeCall sap d m bod) (takeCall sap d m' bod) := by
  cases sap with
  | one => exact ⟨rfl, h, Above.refl _ _, Above.refl _ _⟩
  | pair p q =>
    simp only [takeCall]
    rw [read_agree h hd]
    cases read d m with
    | none => trivial
    | some w =>
      simp only [Option.bind_some]
      cases (Rets.pair p q).parts w with
      | none => trivial
      | some parts =>
        simp only [Option.bind_some]
        cases parts[0]? with
        | none => trivial
        | some v =>
          exact TRel.above (Above.put _ _ _ _ hd) (Above.put _ _ _ _ hd)
            (rtlLoop_agree parts bod hops _ _ (h.put d (some v)))

/-- **What `+eval-blob` does behind an op, on two stores that agree below `N`.** -/
theorem takeParts_agree {N : Nat} (R : Bell → Option Rets) (p : Pole) (hp : ∀ x ∈ Opt.poleRegs p, x < N)
    (bod : List Pole) (hops : ∀ q ∈ bod, ∀ x ∈ Opt.poleRegs q, x < N) {m m' : Regs} (h : Agree N m m') :
    TRel N m m' (takeParts R p m bod) (takeParts R p m' bod) := by
  cases p
  case cal a v d => exact takeCall_agree _ (hp d (by simp [Opt.poleRegs])) bod hops h
  case caf a v d n => exact takeCall_agree _ (hp d (by simp [Opt.poleRegs])) bod hops h
  all_goals exact ⟨rfl, h, Above.refl _ _, Above.refl _ _⟩

theorem runOps_agree_le {N : Nat} (O : Oracle σ) (scry : Noun) :
    ∀ (n : Nat) (ops : List Pole), ops.length ≤ n → (∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, x < N) →
      ∀ (st : σ) (m m' : Regs) (tr : Trace),
      Agree N m m' → PRel N m m' (runOps O scry st m tr ops) (runOps O scry st m' tr ops)
  | _, [], _, _, st, m, m', tr, h => by rw [runOps_nil, runOps_nil]; exact PRel.same h _ _ _
  | 0, p :: rest, hn, _, _, _, _, _, _ => by simp at hn
  | n + 1, p :: rest, hn, hops, st, m, m', tr, h => by
    rw [runOps_cons, runOps_cons]
    rcases (execPole_agree h O scry st p tr (hops p (by simp))).cases with ⟨e1, e2⟩ | ⟨t, a, a', tr1, st1, e1, e2, hA, hU, hU'⟩
    · rw [e1, e2]; trivial
    · rw [e1, e2]
      simp only [Option.bind_some]
      cases t with
      | zero v =>
        simp only
        rcases (takeParts_agree (O.rets st1) p (hops p (by simp)) rest
            (fun q hq => hops q (by simp [hq])) hA).cases with ⟨g1, g2⟩ | ⟨b0, b0', K, g1, g2, hA0, hW, hW'⟩
        · rw [g1, g2]; trivial
        · rw [g1, g2]
          simp only [Option.bind_some]
          have hK : K <:+ rest := takeParts_suffix g1
          rcases (runOps_agree_le O scry n K
              (Nat.le_trans (takeParts_length g1) (Nat.le_of_succ_le_succ hn))
              (fun q hq => hops q (List.mem_cons_of_mem _ (hK.subset hq))) st1 b0 b0' tr1 hA0).cases with
            ⟨f1, f2⟩ | ⟨t2, b, b', tr2, st2, f1, f2, hB, hV, hV'⟩
          · rw [f1, f2]; trivial
          · rw [f1, f2]; exact ⟨rfl, rfl, rfl, hB, (hU.trans hW).trans hV, (hU'.trans hW').trans hV'⟩
      | one b => exact ⟨rfl, rfl, rfl, hA, hU, hU'⟩
      | two b => exact ⟨rfl, rfl, rfl, hA, hU, hU'⟩

/-- **A body whose registers are below `N`, on two stores that agree below `N`.** -/
theorem runOps_agree {N : Nat} (O : Oracle σ) (scry : Noun) (ops : List Pole)
    (hops : ∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, x < N) (st : σ) (m m' : Regs) (tr : Trace) (h : Agree N m m') :
    PRel N m m' (runOps O scry st m tr ops) (runOps O scry st m' tr ops) :=
  runOps_agree_le O scry ops.length ops (Nat.le_refl _) hops st m m' tr h

/-- Two stores after the same step: both there or both not, agreeing below `N`, as before from `N` up. -/
def SRel (N : Nat) (m m' : Regs) : Option Regs → Option Regs → Prop
  | none, none => True
  | some a, some a' => Agree N a a' ∧ Above N m a ∧ Above N m' a'
  | _, _ => False

theorem SRel.cases {N : Nat} {m m' : Regs} {x y : Option Regs} (h : SRel N m m' x y) :
    (x = none ∧ y = none) ∨ ∃ a a', x = some a ∧ y = some a' ∧ Agree N a a' ∧ Above N m a ∧ Above N m' a' := by
  cases x with
  | none =>
    cases y with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some y => exact h.elim
  | some x =>
    cases y with
    | none => exact h.elim
    | some y => exact Or.inr ⟨_, _, rfl, rfl, h⟩

theorem evalPassLoop_agree {N : Nat} :
    ∀ (args : List (Option Nat)) (par : List Nat) (m m' : Regs), Agree N m m' →
      (∀ r ∈ args.filterMap id, r < N) → (∀ p ∈ par, p < N) →
      SRel N m m' (evalPassLoop args par m) (evalPassLoop args par m')
  | [], par, m, m', h, _, _ => by
    simp only [evalPassLoop]
    split
    · exact ⟨h, Above.refl _ _, Above.refl _ _⟩
    · trivial
  | _ :: _, [], _, _, _, _, _ => trivial
  | a :: args, p :: par, m, m', h, ha, hp => by
    have hpN : p < N := hp p (by simp)
    have ih := fun (x x' : Regs) (hx : Agree N x x') => evalPassLoop_agree args par x x' hx
      (fun r hr => ha r (by
        cases a with
        | none => simpa using hr
        | some z => simp only [List.filterMap_cons, id]; exact List.mem_cons_of_mem _ hr))
      (fun q hq => hp q (by simp [hq]))
    simp only [evalPassLoop]
    cases a with
    | none =>
      simp only [poison, Option.bind_some]
      rcases (ih _ _ (h.put p none)).cases with ⟨e1, e2⟩ | ⟨b, b', e1, e2, hB, hV, hV'⟩
      · rw [e1, e2]; trivial
      · rw [e1, e2]
        exact ⟨hB, (Above.put N m p none hpN).trans hV, (Above.put N m' p none hpN).trans hV'⟩
    | some r =>
      have hrN : r < N := ha r (by simp)
      simp only [move]
      rw [h r hrN]
      cases HoonMap.get m r with
      | none => trivial
      | some u =>
        simp only [Option.map_some, Option.bind_some]
        rcases (ih _ _ (h.put p u)).cases with ⟨e1, e2⟩ | ⟨b, b', e1, e2, hB, hV, hV'⟩
        · rw [e1, e2]; trivial
        · rw [e1, e2]
          exact ⟨hB, (Above.put N m p u hpN).trans hV, (Above.put N m' p u hpN).trans hV'⟩

/-- **The passing of arguments below `N` to parameters below `N`.** -/
theorem evalPass_agree {N : Nat} (args : List (Option Nat)) (par : List Nat) (m m' : Regs) (h : Agree N m m')
    (ha : ∀ r ∈ args.filterMap id, r < N) (hp : ∀ p ∈ par, p < N) :
    SRel N m m' (evalPass args par m) (evalPass args par m') := by
  unfold evalPass
  split
  · exact evalPassLoop_agree args par m m' h ha hp
  · trivial

/-! ## 3. Requests on two stores -/

theorem rests_agree {N : Nat} (d : Nat → Noun) : ∀ (rs : List Nat) (m m' : Regs), Agree N m m' →
    Agree N (rests d rs m) (rests d rs m')
  | [], _, _, h => h
  | a :: rs, _, _, h => rests_agree d rs _ _ (h.put a _)

theorem fillWhole_agree {N : Nat} (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) {m m' : Regs}
    (hA : Agree N m m') : Agree N (fillWhole d g r h t v m) (fillWhole d g r h t v m') :=
  rests_agree d _ _ _ ((hA.put g _).put r _)

theorem rests_get (d : Nat → Noun) : ∀ (rs : List Nat) (m : Regs) (x : Nat), x ∉ rs →
    HoonMap.get (rests d rs m) x = HoonMap.get m x
  | [], _, _, _ => rfl
  | a :: rs, m, x, hx => by
    show HoonMap.get (rests d rs (HoonMap.put m a (some (d a)))) x = HoonMap.get m x
    rw [rests_get d rs _ x (fun e => hx (by simp [e])), HoonMap.get_put, ite_eq_right (fun e => hx (by simp [e]))]

theorem fillWhole_get (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m : Regs) (x : Nat)
    (hx : x ∉ flattenNeed (Need.lax g r h t)) : HoonMap.get (fillWhole d g r h t v m) x = HoonMap.get m x := by
  unfold fillWhole
  rw [rests_get d _ _ x (fun e => hx (by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr e))),
    HoonMap.get_put, ite_eq_right (fun e => hx (by simp [flattenNeed, e])),
    HoonMap.get_put, ite_eq_right (fun e => hx (by simp [flattenNeed, e]))]

theorem fillNeed_agree {N : Nat} (f : Form) :
    ∀ (n : Need) (v : Noun) (m m' : Regs), Agree N m m' →
      match fillNeed f n v m, fillNeed f n v m' with
      | none, none => True
      | some a, some a' => Agree N a a'
      | _, _ => False
  | Need.none, _, m, m', h => h
  | Need.this r, v, m, m', h => h.put r _
  | Need.pair p q, Noun.cell a b, m, m', h => by
    simp only [fillNeed]
    have h1 := fillNeed_agree f p a m m' h
    cases e1 : fillNeed f p a m with
    | none =>
      cases e2 : fillNeed f p a m' with
      | none => trivial
      | some y => rw [e1, e2] at h1; exact h1.elim
    | some x =>
      cases e2 : fillNeed f p a m' with
      | none => rw [e1, e2] at h1; exact h1.elim
      | some y => rw [e1, e2] at h1; exact fillNeed_agree f q b x y h1
  | Need.pair _ _, Noun.atom _, _, _, _ => trivial
  | Need.both r hh t, Noun.cell a b, m, m', h => by
    simp only [fillNeed]
    have h1 := fillNeed_agree f hh a _ _ (h.put r (some (Noun.cell a b)))
    cases e1 : fillNeed f hh a (HoonMap.put m r (some (Noun.cell a b))) with
    | none =>
      cases e2 : fillNeed f hh a (HoonMap.put m' r (some (Noun.cell a b))) with
      | none => trivial
      | some y => rw [e1, e2] at h1; exact h1.elim
    | some x =>
      cases e2 : fillNeed f hh a (HoonMap.put m' r (some (Noun.cell a b))) with
      | none => rw [e1, e2] at h1; exact h1.elim
      | some y => rw [e1, e2] at h1; exact fillNeed_agree f t b x y h1
  | Need.both _ _ _, Noun.atom _, _, _, _ => trivial
  | Need.lax g r hh t, Noun.cell a b, m, m', h => by
    rw [fillNeed_lax_cell, fillNeed_lax_cell]
    by_cases hw : f.isWhole g = true ∨ ¬(fits hh a = true ∧ fits t b = true)
    · rw [ite_eq_left hw, ite_eq_left hw]; exact fillWhole_agree _ g r hh t _ h
    · rw [ite_eq_right hw, ite_eq_right hw]
      have h1 := fillNeed_agree f hh a _ _ ((h.put g (some (A 1))).put r (some (f.rest r)))
      cases e1 : fillNeed f hh a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r))) with
      | none =>
        cases e2 : fillNeed f hh a (HoonMap.put (HoonMap.put m' g (some (A 1))) r (some (f.rest r))) with
        | none => trivial
        | some y => rw [e1, e2] at h1; exact h1.elim
      | some x =>
        cases e2 : fillNeed f hh a (HoonMap.put (HoonMap.put m' g (some (A 1))) r (some (f.rest r))) with
        | none => rw [e1, e2] at h1; exact h1.elim
        | some y => rw [e1, e2] at h1; exact fillNeed_agree f t b x y h1
  | Need.lax g r hh t, Noun.atom k, m, m', h => fillWhole_agree _ g r hh t _ h

/-- A need filled leaves the store as it is outside its registers. -/
theorem fillNeed_get (f : Form) :
    ∀ (n : Need) (v : Noun) (m a : Regs), fillNeed f n v m = some a → ∀ x, x ∉ flattenNeed n →
      HoonMap.get a x = HoonMap.get m x
  | Need.none, _, m, a, h, x, _ => by cases h; rfl
  | Need.this r, v, m, a, h, x, hx => by
    cases h
    rw [HoonMap.get_put, ite_eq_right (fun e => hx (by simp [flattenNeed, e]))]
  | Need.pair p q, Noun.cell c d, m, a, h, x, hx => by
    simp only [fillNeed] at h
    cases e1 : fillNeed f p c m with
    | none => rw [e1] at h; cases h
    | some y =>
      rw [e1] at h
      exact (fillNeed_get f q d y a h x (fun e => hx (by simp [flattenNeed, e]))).trans
        (fillNeed_get f p c m y e1 x (fun e => hx (by simp [flattenNeed, e])))
  | Need.pair _ _, Noun.atom _, _, _, h, _, _ => by cases h
  | Need.both r hh t, Noun.cell c d, m, a, h, x, hx => by
    simp only [fillNeed] at h
    cases e1 : fillNeed f hh c (HoonMap.put m r (some (Noun.cell c d))) with
    | none => rw [e1] at h; cases h
    | some y =>
      rw [e1] at h
      refine (fillNeed_get f t d y a h x (fun e => hx (by simp [flattenNeed, e]))).trans
        ((fillNeed_get f hh c _ y e1 x (fun e => hx (by simp [flattenNeed, e]))).trans ?_)
      rw [HoonMap.get_put, ite_eq_right (fun e => hx (by simp [flattenNeed, e]))]
  | Need.both _ _ _, Noun.atom _, _, _, h, _, _ => by cases h
  | Need.lax g r hh t, Noun.cell c d, m, a, h, x, hx => by
    rw [fillNeed_lax_cell] at h
    by_cases hw : f.isWhole g = true ∨ ¬(fits hh c = true ∧ fits t d = true)
    · rw [ite_eq_left hw] at h; cases h; exact fillWhole_get _ g r hh t _ m x hx
    · rw [ite_eq_right hw] at h
      cases e1 : fillNeed f hh c (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r))) with
      | none => rw [e1] at h; cases h
      | some y =>
        rw [e1] at h
        refine (fillNeed_get f t d y a h x (fun e => hx (by simp [flattenNeed, e]))).trans
          ((fillNeed_get f hh c _ y e1 x (fun e => hx (by simp [flattenNeed, e]))).trans ?_)
        rw [HoonMap.get_put, ite_eq_right (fun e => hx (by simp [flattenNeed, e])),
          HoonMap.get_put, ite_eq_right (fun e => hx (by simp [flattenNeed, e]))]
  | Need.lax g r hh t, Noun.atom k, m, a, h, x, hx => by
    cases h; exact fillWhole_get _ g r hh t _ m x hx

theorem fillReq_agree {N : Nat} (q : Req) (m m' : Regs) (h : Agree N m m') :
    match fillReq m q, fillReq m' q with
    | none, none => True
    | some a, some a' => Agree N a a'
    | _, _ => False := by
  unfold fillReq
  by_cases hc : ((HoonSet.toList q.sur.lok).all fun a => (slot? a q.v).isSome) = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact fillNeed_agree _ _ _ _ _ h
  · rw [ite_eq_right hc, ite_eq_right hc]; trivial

/-- Requests honoured on two stores that agree below `N`: both fail or both are there and agree. -/
theorem fills_agree {N : Nat} :
    ∀ (l : List Req) (m m' : Regs), Agree N m m' →
      match fills m l, fills m' l with
      | none, none => True
      | some a, some a' => Agree N a a'
      | _, _ => False
  | [], _, _, h => h
  | q :: l, m, m', h => by
    rw [fills_cons, fills_cons]
    have h1 := fillReq_agree q m m' h
    cases e1 : fillReq m q with
    | none =>
      cases e2 : fillReq m' q with
      | none => trivial
      | some y => rw [e1, e2] at h1; exact h1.elim
    | some x =>
      cases e2 : fillReq m' q with
      | none => rw [e1, e2] at h1; exact h1.elim
      | some y => rw [e1, e2] at h1; exact fills_agree l x y h1

/-- Requests honoured leave the store as it is outside their registers. -/
theorem fills_get :
    ∀ (l : List Req) (m a : Regs), fills m l = some a → ∀ x, (∀ q ∈ l, x ∉ flattenNeed q.sur.ned) →
      HoonMap.get a x = HoonMap.get m x
  | [], m, a, h, x, _ => by cases h; rfl
  | q :: l, m, a, h, x, hx => by
    rw [fills_cons] at h
    cases e1 : fillReq m q with
    | none => rw [e1] at h; cases h
    | some y =>
      rw [e1] at h
      refine (fills_get l y a h x (fun q' hq' => hx q' (by simp [hq']))).trans ?_
      unfold fillReq at e1
      split at e1
      · exact fillNeed_get _ _ _ _ _ e1 x (hx q (by simp))
      · cases e1

/-! ## 4. A terminator on two stores -/

/-- Two outcomes of a block: the same result, or the same state, trace and jump with stores related by `R` and a
jump that meets `J`. -/
def BRel (R : Regs → Regs → Prop) (J : Jmp → Prop) : BOut σ → BOut σ → Prop
  | .inl r, .inl r' => r = r'
  | .inr (st, m, tr, j), .inr (st', m', tr', j') => st = st' ∧ tr = tr' ∧ j = j' ∧ R m m' ∧ J j
  | _, _ => False

/-- Two blocks: both stuck, or two outcomes with `BRel`. -/
def ORel (R : Regs → Regs → Prop) (J : Jmp → Prop) : Option (BOut σ) → Option (BOut σ) → Prop
  | none, none => True
  | some x, some x' => BRel R J x x'
  | _, _ => False

theorem ORel.mono {R R' : Regs → Regs → Prop} {J J' : Jmp → Prop} (hR : ∀ a a', R a a' → R' a a')
    (hJ : ∀ j, J j → J' j) {x y : Option (BOut σ)} (h : ORel R J x y) : ORel R' J' x y := by
  cases x with
  | none =>
    cases y with
    | none => trivial
    | some y => exact h.elim
  | some x =>
    cases y with
    | none => exact h.elim
    | some y =>
      cases x with
      | inl r =>
        cases y with
        | inl r' => exact h
        | inr y => exact h.elim
      | inr x =>
        cases y with
        | inl r' => exact h.elim
        | inr y =>
          obtain ⟨st, m, tr, j⟩ := x
          obtain ⟨st', m', tr', j'⟩ := y
          exact ⟨h.1, h.2.1, h.2.2.1, hR _ _ h.2.2.2.1, hJ _ h.2.2.2.2⟩

theorem ORel.bind {R : Regs → Regs → Prop} {J : Jmp → Prop} {α : Type} (o : Option α)
    {f f' : α → Option (BOut σ)} (h : ∀ v, ORel R J (f v) (f' v)) : ORel R J (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some v => exact h v

theorem ite_mem_pair (c : Prop) [Decidable c] (z o : Jmp) : (if c then z else o) ∈ [z, o] := by
  split <;> simp

/-- **A terminator whose registers are below `N`, on two stores that agree below `N`**: the same outcome, the
stores as they are, the next jump one of the terminator's. -/
theorem finStep_agree {N : Nat} {m m' : Regs} (h : Agree N m m') (O : Oracle σ) (scry : Noun) (fin : Termin)
    (st : σ) (tr : Trace) (hf : ∀ x ∈ Opt.finRegs fin, x < N) :
    ORel (fun a a' => a = m ∧ a' = m') (fun j => j ∈ Opt.getJmps fin)
      (finStep O scry fin st m tr) (finStep O scry fin st m' tr) := by
  have hr : ∀ s, s ∈ Opt.finRegs fin → read s m' = read s m := fun s hs => read_agree h (hf s hs)
  cases fin with
  | lti n r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ite_mem_pair _ z o⟩
  | clq r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
    cases v <;> simp [Opt.getJmps]
  | eqq l r z o =>
    simp only [finStep]
    rw [hr l (by simp [Opt.finRegs]), hr r (by simp [Opt.finRegs])]
    exact ORel.bind _ fun v => ORel.bind _ fun v' => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ite_mem_pair _ z o⟩
  | brn r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ?_
    split
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [Opt.getJmps]⟩
    · split
      · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [Opt.getJmps]⟩
      · exact rfl
  | brz r z o =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    exact ORel.bind _ fun v => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ite_mem_pair _ z o⟩
  | hop t => exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [Opt.getJmps]⟩
  | jmp a v =>
    simp only [finStep]
    rw [mapM_read_agree h v (fun s hs => hf s (by simpa [Opt.finRegs] using hs))]
    refine ORel.bind _ fun vs => ?_
    cases O.call st a false vs tr scry with
    | none => trivial
    | some x => exact rfl
  | jmf a v _ =>
    simp only [finStep]
    rw [mapM_read_agree h v (fun s hs => hf s (by simpa [Opt.finRegs] using hs))]
    refine ORel.bind _ fun vs => ?_
    cases O.call st a false vs tr scry with
    | none => trivial
    | some x => exact rfl
  | jsp a r =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ?_
    cases O.call st a true [v] tr scry with
    | none => trivial
    | some x => exact rfl
  | jsf a r _ =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    refine ORel.bind _ fun v => ?_
    cases O.call st a true [v] tr scry with
    | none => trivial
    | some x => exact rfl
  | don r =>
    simp only [finStep]
    rw [hr r (by simp [Opt.finRegs])]
    exact ORel.bind _ fun v => rfl
  | dox v n =>
    simp only [finStep]
    rw [mapM_read_agree h v (fun s hs => hf s (by simpa [Opt.finRegs] using hs))]
    exact ORel.bind _ fun vs => ORel.bind _ fun w => rfl
  | bom _ => exact rfl

/-! ## 5. The simulation principle -/

/-- Two outcomes of a block: the same result, or the same state and trace, with the two stores and the two next
jumps related by `Q`. -/
def BRel2 (Q : Regs → Jmp → Regs → Jmp → Prop) : BOut σ → BOut σ → Prop
  | .inl r, .inl r' => r = r'
  | .inr (st, m, tr, j), .inr (st', m', tr', j') => st = st' ∧ tr = tr' ∧ Q m j m' j'
  | _, _ => False

/-- Two blocks: both stuck, or two outcomes with `BRel2`. -/
def ORel2 (Q : Regs → Jmp → Regs → Jmp → Prop) : Option (BOut σ) → Option (BOut σ) → Prop
  | none, none => True
  | some x, some x' => BRel2 Q x x'
  | _, _ => False

theorem BRel2.flip {Q : Regs → Jmp → Regs → Jmp → Prop} {x y : BOut σ} (h : BRel2 Q x y) :
    BRel2 (fun a i a' i' => Q a' i' a i) y x := by
  cases x with
  | inl r =>
    cases y with
    | inl r' => exact (Eq.symm h : r' = r)
    | inr y => exact h.elim
  | inr x =>
    cases y with
    | inl r' => exact h.elim
    | inr y =>
      obtain ⟨st, m, tr, j⟩ := x
      obtain ⟨st', m', tr', j'⟩ := y
      obtain ⟨rfl, rfl, hQ⟩ := h
      exact ⟨rfl, rfl, hQ⟩

/-- `ORel` as an `ORel2`: the same next jump. -/
theorem ORel.to2 {R : Regs → Regs → Prop} {J : Jmp → Prop} {a b : Option (BOut σ)} (h : ORel R J a b) :
    ORel2 (fun m j m' j' => R m m' ∧ J j ∧ j' = j) a b := by
  cases a with
  | none =>
    cases b with
    | none => trivial
    | some y => exact h.elim
  | some x =>
    cases b with
    | none => exact h.elim
    | some y =>
      cases x with
      | inl r =>
        cases y with
        | inl r' => exact h
        | inr y => exact h.elim
      | inr x =>
        cases y with
        | inl r' => exact h.elim
        | inr y =>
          obtain ⟨st, m, tr, j⟩ := x
          obtain ⟨st', m', tr', j'⟩ := y
          obtain ⟨rfl, rfl, rfl, hR, hJ⟩ := h
          exact ⟨rfl, rfl, hR, hJ, rfl⟩

/-- One direction of `runFrom_sim2`. -/
theorem runFrom_sim2_le {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req}
    (Q : Regs → Jmp → Regs → Jmp → Prop)
    (hstep : ∀ m j m' j', Q m j m' j' → ∀ (st : σ) (tr : Trace) b x, HoonMap.get bl j.there = some b →
      blockStep O scry b (rq.filter (·.o == j.there)) st m tr j = some x →
      ∃ b' x', HoonMap.get bl' j'.there = some b' ∧
        blockStep O scry b' (rq'.filter (·.o == j'.there)) st m' tr j' = some x' ∧ BRel2 Q x x') :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runFrom O bl rq scry st m tr j = some r → ∀ m' j', Q m j m' j' →
        runFrom O bl' rq' scry st m' tr j' = some r := by
  apply runFrom_induct
  intro st m tr j b x r hb hx hrec m' j' hQ
  obtain ⟨b', x', hb', hx', hrel⟩ := hstep m j m' j' hQ st tr b x hb hx
  rw [runFrom_eq, hb']
  simp only [Option.bind_some]
  rw [hx']
  simp only [Option.bind_some]
  cases x with
  | inl r1 =>
    cases x' with
    | inl r2 =>
      have e : r1 = r2 := hrel
      subst e
      simp only [runCont]; rw [hrec]
    | inr y => exact hrel.elim
  | inr y =>
    cases x' with
    | inl r2 => exact hrel.elim
    | inr y' =>
      obtain ⟨st1, m1, tr1, j1⟩ := y
      obtain ⟨st1', m1', tr1', j1'⟩ := y'
      obtain ⟨rfl, rfl, hQ1⟩ := hrel
      exact hrec.2 m1' j1' hQ1

/-- **The simulation principle.**  `Q` relates a store and a jump of one run to a store and a jump of the other.
If from every related pair the block of the code `bl` under the requests `rq` and the block of `bl'` under `rq'`
are both stuck or give outcomes with `BRel2 Q` (the same result, or stores and next jumps again related), then
the two runs from a related pair are the same. -/
theorem runFrom_sim2 {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req}
    (Q : Regs → Jmp → Regs → Jmp → Prop)
    (hstep : ∀ m j m' j', Q m j m' j' → ∀ (st : σ) (tr : Trace),
      ORel2 Q ((HoonMap.get bl j.there).bind fun b => blockStep O scry b (rq.filter (·.o == j.there)) st m tr j)
        ((HoonMap.get bl' j'.there).bind fun b => blockStep O scry b (rq'.filter (·.o == j'.there)) st m' tr j'))
    (st : σ) (m m' : Regs) (tr : Trace) (j j' : Jmp) (hQ : Q m j m' j') :
    runFrom O bl rq scry st m tr j = runFrom O bl' rq' scry st m' tr j' := by
  have d1 := runFrom_sim2_le (O := O) (scry := scry) (bl := bl) (bl' := bl') (rq := rq) (rq' := rq') Q
    (by
      intro m j m' j' hQ st tr b x hb hx
      have h := hstep m j m' j' hQ st tr
      rw [hb] at h
      simp only [Option.bind_some] at h
      rw [hx] at h
      cases hb' : HoonMap.get bl' j'.there with
      | none => rw [hb'] at h; exact h.elim
      | some b' =>
        rw [hb'] at h
        simp only [Option.bind_some] at h
        cases hx' : blockStep O scry b' (rq'.filter (·.o == j'.there)) st m' tr j' with
        | none => rw [hx'] at h; exact h.elim
        | some x' => rw [hx'] at h; exact ⟨b', x', rfl, hx', h⟩)
  have d2 := runFrom_sim2_le (O := O) (scry := scry) (bl := bl') (bl' := bl) (rq := rq') (rq' := rq)
    (fun a i a' i' => Q a' i' a i)
    (by
      intro m' j' m j hQ st tr b' x' hb' hx'
      have h := hstep m j m' j' hQ st tr
      rw [hb'] at h
      simp only [Option.bind_some] at h
      rw [hx'] at h
      cases hb : HoonMap.get bl j.there with
      | none => rw [hb] at h; exact h.elim
      | some b =>
        rw [hb] at h
        simp only [Option.bind_some] at h
        cases hx : blockStep O scry b (rq.filter (·.o == j.there)) st m tr j with
        | none => rw [hx] at h; exact h.elim
        | some x => rw [hx] at h; exact ⟨b, x, rfl, hx, BRel2.flip h⟩)
  cases e1 : runFrom O bl rq scry st m tr j with
  | some r => exact (d1 st m tr j r e1 m' j' hQ).symm
  | none =>
    cases e2 : runFrom O bl' rq' scry st m' tr j' with
    | none => rfl
    | some r => rw [d2 st m' tr j' r e2 m j hQ] at e1; cases e1

/-- **The simulation principle with one jump.**  `C` is a set of jumps and `R` a relation on stores.  If at every
jump of `C`, on stores related by `R`, the block of the code `bl` under the requests `rq` and the block of `bl'`
under `rq'` are both stuck or give outcomes with `BRel R C` (the same result, or the same next jump, again in
`C`, with stores related by `R`), then the two runs from a jump of `C` on stores related by `R` are the same. -/
theorem runFrom_sim {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req} (C : Jmp → Prop)
    (R : Regs → Regs → Prop)
    (hstep : ∀ j, C j → ∀ (st : σ) (m m' : Regs) (tr : Trace), R m m' →
      ORel R C ((HoonMap.get bl j.there).bind fun b => blockStep O scry b (rq.filter (·.o == j.there)) st m tr j)
        ((HoonMap.get bl' j.there).bind fun b => blockStep O scry b (rq'.filter (·.o == j.there)) st m' tr j))
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hC : C j) (hR : R m m') :
    runFrom O bl rq scry st m tr j = runFrom O bl' rq' scry st m' tr j :=
  runFrom_sim2 (fun a i a' i' => R a a' ∧ C i ∧ i' = i)
    (by
      intro a i a' i' hQ st tr
      obtain ⟨hR', hC', e⟩ := hQ
      rw [e]
      exact (hstep i hC' st a a' tr hR').to2) st m m' tr j j ⟨hR, hC, rfl⟩

/-! ## 6. Ops in front of a block -/

/-! The append law of a body in two parts is in `proofs/Sound/Run/RunParts.lean`: `runOps_append` asks that the
second part does not begin with a `%rtl`, `runOps_append_end` that the first part does not end in a `%cal`, a
`%caf` or a `%rtl`, and `runOps_append_or` takes either. -/

/-- A property of the code side's store that no write below `N` breaks. -/
def Stable (N : Nat) (P : Regs → Prop) : Prop := ∀ a a', P a → Above N a a' → P a'

theorem Stable.true (N : Nat) : Stable N (fun _ => True) := fun _ _ _ _ => trivial

/-- **The entry of a block on the two sides.**  `x` is what the requests of the reference side give.  On the code
side the requests `rqs'` are honoured on `m'` and the ops `K` run.  If the reference side crashes, so does the
code side, at its requests or in `K`.  If it gives a store, the code side gives one that agrees with it below `N`
and meets `P`. -/
def EntryRel (O : Oracle σ) (scry : Noun) (N : Nat) (P : Regs → Prop) (K : List Pole) (st : σ) (tr : Trace)
    (x : Option Regs) (m' : Regs) (rqs' : List Req) : Prop :=
  match x with
  | none => fills m' rqs' = none ∨
      ∃ m2' m3', fills m' rqs' = some m2' ∧ runOps O scry st m2' tr K = some (Tone.two tr, m3', tr, st)
  | some m2 => ∃ m2' m3', fills m' rqs' = some m2' ∧
      runOps O scry st m2' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3' ∧ P m3'

/-- A block after its parameters: the requests, the body, the terminator. -/
def blockRest (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (tr : Trace) (a : Regs) :
    Option (BOut σ) :=
  match rqs.foldlM fillReq a with
  | Option.none => some (.inl (Tone.two tr, st))
  | some regs2 =>
    (runOps O scry st regs2 tr b.body).bind fun x =>
      match x.1 with
      | Tone.zero _ => finStep O scry b.fin x.2.2.2 x.2.1 x.2.2.1
      | _ => some (.inl (x.1, x.2.2.2))

theorem blockStep_rest (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (m : Regs) (tr : Trace)
    (j : Jmp) : blockStep O scry b rqs st m tr j = (evalPass j.args b.par m).bind (blockRest O scry b rqs st tr) :=
  rfl

/-- **A block with the ops `K` in front, after its parameters.**  The block `b` names registers below `N` only.
The ops `K` do not end in a call, or the body of `b` does not begin with a `%rtl` (`hKb`). -/
theorem blockRest_pre {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun) (b : Blob)
    (K : List Pole) (hKb : endsPlain K = true ∨ rtlHead b.body = false) (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N) (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N)
    (rqs rqs' : List Req) (st : σ) (tr : Trace) (a a' : Regs)
    (hE : EntryRel O scry N P K st tr (fills a rqs) a' rqs') :
    ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin)
      (blockRest O scry b rqs st tr a) (blockRest O scry ⟨b.par, K ++ b.body, b.fin⟩ rqs' st tr a') := by
  unfold blockRest
  unfold EntryRel at hE
  unfold fills at hE
  cases e : List.foldlM fillReq a rqs with
  | none =>
    rw [e] at hE
    rcases hE with h1 | ⟨m2', m3', h1, h2⟩
    · rw [h1]; exact rfl
    · rw [h1]
      simp only [runOps_append_or O scry K hKb, h2, Option.bind_some]
      exact rfl
  | some m2 =>
    rw [e] at hE
    obtain ⟨m2', m3', h1, h2, hA, hPm⟩ := hE
    rw [h1]
    simp only [runOps_append_or O scry K hKb, h2, Option.bind_some]
    rcases (runOps_agree O scry b.body hbody st m2 m3' tr hA).cases with ⟨f1, f2⟩ | ⟨t, c, c', tr1, st1, f1, f2, hC, hV, hV'⟩
    · rw [f1, f2]; trivial
    · rw [f1, f2]
      simp only [Option.bind_some]
      cases t with
      | zero v =>
        exact ORel.mono (fun x x' hx => by rw [hx.1, hx.2]; exact ⟨hC, hP _ _ hPm hV'⟩) (fun _ hj => hj)
          (finStep_agree hC O scry b.fin st1 tr1 hfin)
      | one v => exact rfl
      | two v => exact rfl

/-- **A block with the ops `K` in front.**  The block `b` and the arguments of the jump name registers below `N`
only; the stores agree below `N` and the code side's meets `P`; after the parameters the entries are related. -/
theorem blockStep_pre {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun) (b : Blob)
    (K : List Pole) (hKb : endsPlain K = true ∨ rtlHead b.body = false) (hpar : ∀ p ∈ b.par, p < N) (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, x < N)
    (hfin : ∀ x ∈ Opt.finRegs b.fin, x < N) (rqs rqs' : List Req) (st : σ) (tr : Trace) (m m' : Regs) (j : Jmp)
    (hj : ∀ r ∈ j.args.filterMap id, r < N) (h : Agree N m m') (hPm : P m')
    (hE : ∀ a a', Agree N a a' → P a' → EntryRel O scry N P K st tr (fills a rqs) a' rqs') :
    ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin)
      (blockStep O scry b rqs st m tr j) (blockStep O scry ⟨b.par, K ++ b.body, b.fin⟩ rqs' st m' tr j) := by
  rw [blockStep_rest, blockStep_rest]
  rcases (evalPass_agree j.args b.par m m' h hj hpar).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA, hV, hV'⟩
  · rw [e1, e2]; trivial
  · rw [e1, e2]
    exact blockRest_pre hP O scry b K hKb hbody hfin rqs rqs' st tr a a' (hE a a' hA (hP _ _ hPm hV'))

/-- **One block on each side, then the rest.**  Two runs whose first blocks give related outcomes, and whose
continuations from related outcomes are the same, are the same. -/
theorem runFrom_step_rel {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {rq rq' : List Req}
    {R : Regs → Regs → Prop} {J : Jmp → Prop} {b b' : Blob} {st : σ} {m m' : Regs} {tr : Trace} {j j' : Jmp}
    (hb : HoonMap.get bl j.there = some b) (hb' : HoonMap.get bl' j'.there = some b')
    (h : ORel R J (blockStep O scry b (rq.filter (·.o == j.there)) st m tr j)
      (blockStep O scry b' (rq'.filter (·.o == j'.there)) st m' tr j'))
    (hrest : ∀ (st1 : σ) (a a' : Regs) (tr1 : Trace) (j1 : Jmp), R a a' → J j1 →
      runFrom O bl rq scry st1 a tr1 j1 = runFrom O bl' rq' scry st1 a' tr1 j1) :
    runFrom O bl rq scry st m tr j = runFrom O bl' rq' scry st m' tr j' := by
  rw [runFrom_eq, runFrom_eq (bl := bl'), hb, hb']
  simp only [Option.bind_some]
  cases e1 : blockStep O scry b (rq.filter (·.o == j.there)) st m tr j with
  | none =>
    cases e2 : blockStep O scry b' (rq'.filter (·.o == j'.there)) st m' tr j' with
    | none => rfl
    | some y => rw [e1, e2] at h; exact h.elim
  | some x =>
    cases e2 : blockStep O scry b' (rq'.filter (·.o == j'.there)) st m' tr j' with
    | none => rw [e1, e2] at h; exact h.elim
    | some y =>
      rw [e1, e2] at h
      simp only [Option.bind_some]
      cases x with
      | inl r =>
        cases y with
        | inl r' => have e : r = r' := h; rw [e]; rfl
        | inr y => exact h.elim
      | inr x =>
        cases y with
        | inl r' => exact h.elim
        | inr y =>
          obtain ⟨st1, a, tr1, j1⟩ := x
          obtain ⟨st1', a', tr1', j1'⟩ := y
          obtain ⟨rfl, rfl, rfl, hR, hJ⟩ := h
          exact hrest _ _ _ _ _ hR hJ

/-- A block without parameters entered by a jump without arguments: its requests, its body, its terminator. -/
theorem blockStep_nopar (O : Oracle σ) (scry : Noun) (b : Blob) (hpar : b.par = []) (rqs : List Req) (st : σ)
    (m : Regs) (tr : Trace) (t : Nat) :
    blockStep O scry b rqs st m tr ⟨[], t⟩ = blockRest O scry b rqs st tr m := by
  rw [blockStep_rest]
  simp [hpar, evalPass, evalPassLoop]

/-! ## 7. The simulation principle for `runSoft`

The principles of section 5, and the principle of one block on each side, with `stepX` for one block: two hooks,
one on each side. -/

/-- One direction of `runSoft_sim2`. -/
theorem runSoft_sim2_le {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (Q : Regs → Jmp → Regs → Jmp → Prop)
    (hstep : ∀ m j m' j', Q m j m' j' → ∀ (st : σ) (tr : Trace) b x, HoonMap.get bl j.there = some b →
      stepX O scry X b (rq.filter (·.o == j.there)) st m tr j = some x →
      ∃ b' x', HoonMap.get bl' j'.there = some b' ∧
        stepX O scry X' b' (rq'.filter (·.o == j'.there)) st m' tr j' = some x' ∧ BRel2 Q x x') :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r → ∀ m' j', Q m j m' j' →
        runSoft O bl' X' rq' scry st m' tr j' = some r := by
  apply runSoft_induct
  intro st m tr j b x r hb hx hrec m' j' hQ
  obtain ⟨b', x', hb', hx', hrel⟩ := hstep m j m' j' hQ st tr b x hb hx
  rw [runSoft_eq, hb']
  simp only [Option.bind_some]
  rw [hx']
  simp only [Option.bind_some]
  cases x with
  | inl r1 =>
    cases x' with
    | inl r2 =>
      have e : r1 = r2 := hrel
      subst e
      simp only [runCont]; rw [hrec]
    | inr y => exact hrel.elim
  | inr y =>
    cases x' with
    | inl r2 => exact hrel.elim
    | inr y' =>
      obtain ⟨st1, m1, tr1, j1⟩ := y
      obtain ⟨st1', m1', tr1', j1'⟩ := y'
      obtain ⟨rfl, rfl, hQ1⟩ := hrel
      exact hrec.2 m1' j1' hQ1

/-- **The simulation principle.**  `Q` relates a store and a jump of one run to a store and a jump of the other.
If from every related pair the block of the code `bl` under the requests `rq` and the block of `bl'` under `rq'`
are both stuck or give outcomes with `BRel2 Q` (the same result, or stores and next jumps again related), then
the two runs from a related pair are the same. -/
theorem runSoft_sim2 {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (Q : Regs → Jmp → Regs → Jmp → Prop)
    (hstep : ∀ m j m' j', Q m j m' j' → ∀ (st : σ) (tr : Trace),
      ORel2 Q ((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j)
        ((HoonMap.get bl' j'.there).bind fun b => stepX O scry X' b (rq'.filter (·.o == j'.there)) st m' tr j'))
    (st : σ) (m m' : Regs) (tr : Trace) (j j' : Jmp) (hQ : Q m j m' j') :
    runSoft O bl X rq scry st m tr j = runSoft O bl' X' rq' scry st m' tr j' := by
  have d1 := runSoft_sim2_le (O := O) (scry := scry) (bl := bl) (bl' := bl') (X := X) (X' := X') (rq := rq) (rq' := rq') Q
    (by
      intro m j m' j' hQ st tr b x hb hx
      have h := hstep m j m' j' hQ st tr
      rw [hb] at h
      simp only [Option.bind_some] at h
      rw [hx] at h
      cases hb' : HoonMap.get bl' j'.there with
      | none => rw [hb'] at h; exact h.elim
      | some b' =>
        rw [hb'] at h
        simp only [Option.bind_some] at h
        cases hx' : stepX O scry X' b' (rq'.filter (·.o == j'.there)) st m' tr j' with
        | none => rw [hx'] at h; exact h.elim
        | some x' => rw [hx'] at h; exact ⟨b', x', rfl, hx', h⟩)
  have d2 := runSoft_sim2_le (O := O) (scry := scry) (bl := bl') (bl' := bl) (X := X') (X' := X) (rq := rq') (rq' := rq)
    (fun a i a' i' => Q a' i' a i)
    (by
      intro m' j' m j hQ st tr b' x' hb' hx'
      have h := hstep m j m' j' hQ st tr
      rw [hb'] at h
      simp only [Option.bind_some] at h
      rw [hx'] at h
      cases hb : HoonMap.get bl j.there with
      | none => rw [hb] at h; exact h.elim
      | some b =>
        rw [hb] at h
        simp only [Option.bind_some] at h
        cases hx : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
        | none => rw [hx] at h; exact h.elim
        | some x => rw [hx] at h; exact ⟨b, x, rfl, hx, BRel2.flip h⟩)
  cases e1 : runSoft O bl X rq scry st m tr j with
  | some r => exact (d1 st m tr j r e1 m' j' hQ).symm
  | none =>
    cases e2 : runSoft O bl' X' rq' scry st m' tr j' with
    | none => rfl
    | some r => rw [d2 st m' tr j' r e2 m j hQ] at e1; cases e1

/-- **The simulation principle with one jump.**  `C` is a set of jumps and `R` a relation on stores.  If at every
jump of `C`, on stores related by `R`, the block of the code `bl` under the requests `rq` and the block of `bl'`
under `rq'` are both stuck or give outcomes with `BRel R C` (the same result, or the same next jump, again in
`C`, with stores related by `R`), then the two runs from a jump of `C` on stores related by `R` are the same. -/
theorem runSoft_sim {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req} (C : Jmp → Prop)
    (R : Regs → Regs → Prop)
    (hstep : ∀ j, C j → ∀ (st : σ) (m m' : Regs) (tr : Trace), R m m' →
      ORel R C ((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j)
        ((HoonMap.get bl' j.there).bind fun b => stepX O scry X' b (rq'.filter (·.o == j.there)) st m' tr j))
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hC : C j) (hR : R m m') :
    runSoft O bl X rq scry st m tr j = runSoft O bl' X' rq' scry st m' tr j :=
  runSoft_sim2 (fun a i a' i' => R a a' ∧ C i ∧ i' = i)
    (by
      intro a i a' i' hQ st tr
      obtain ⟨hR', hC', e⟩ := hQ
      rw [e]
      exact (hstep i hC' st a a' tr hR').to2) st m m' tr j j ⟨hR, hC, rfl⟩

/-- **One block on each side, then the rest.**  Two runs whose first blocks give related outcomes, and whose
continuations from related outcomes are the same, are the same. -/
theorem runSoft_step_rel {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    {R : Regs → Regs → Prop} {J : Jmp → Prop} {b b' : Blob} {st : σ} {m m' : Regs} {tr : Trace} {j j' : Jmp}
    (hb : HoonMap.get bl j.there = some b) (hb' : HoonMap.get bl' j'.there = some b')
    (h : ORel R J (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j)
      (stepX O scry X' b' (rq'.filter (·.o == j'.there)) st m' tr j'))
    (hrest : ∀ (st1 : σ) (a a' : Regs) (tr1 : Trace) (j1 : Jmp), R a a' → J j1 →
      runSoft O bl X rq scry st1 a tr1 j1 = runSoft O bl' X' rq' scry st1 a' tr1 j1) :
    runSoft O bl X rq scry st m tr j = runSoft O bl' X' rq' scry st m' tr j' := by
  rw [runSoft_eq, runSoft_eq (bl := bl'), hb, hb']
  simp only [Option.bind_some]
  cases e1 : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
  | none =>
    cases e2 : stepX O scry X' b' (rq'.filter (·.o == j'.there)) st m' tr j' with
    | none => rfl
    | some y => rw [e1, e2] at h; exact h.elim
  | some x =>
    cases e2 : stepX O scry X' b' (rq'.filter (·.o == j'.there)) st m' tr j' with
    | none => rw [e1, e2] at h; exact h.elim
    | some y =>
      rw [e1, e2] at h
      simp only [Option.bind_some]
      cases x with
      | inl r =>
        cases y with
        | inl r' => have e : r = r' := h; rw [e]; rfl
        | inr y => exact h.elim
      | inr x =>
        cases y with
        | inl r' => exact h.elim
        | inr y =>
          obtain ⟨st1, a, tr1, j1⟩ := x
          obtain ⟨st1', a', tr1', j1'⟩ := y
          obtain ⟨rfl, rfl, rfl, hR, hJ⟩ := h
          exact hrest _ _ _ _ _ hR hJ

end Formalization.SkaModel.RunSpec
