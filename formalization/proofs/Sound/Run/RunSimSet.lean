import proofs.Sound.Run.RunSoftEmitFlag1

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Ops on two stores that agree on a set of registers

`RunSim.lean` section 2 with a set `D` of registers in place of the registers below a bound `N`: ops that name
registers of `D` only, on two stores that agree on `D`, give the same tone, trace and state, and stores that
agree on `D` and are as they were off `D`.  The text is that of `RunSim.lean` (lines 73 to 342) with `D x` for
`x < N`.  It is what the second phase of a call closed with tries needs: after a failed try the two stores agree
off the registers of the call, which is no set of registers below a bound. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- Two stores agree on the registers of `D`. -/
def AgreeD (D : Nat → Prop) (m m' : Regs) : Prop := ∀ x, D x → HoonMap.get m' x = HoonMap.get m x

/-- The store `a` is `m` off the registers of `D`. -/
def AboveD (D : Nat → Prop) (m a : Regs) : Prop := ∀ x, ¬ D x → HoonMap.get a x = HoonMap.get m x

theorem AboveD.refl (D : Nat → Prop) (m : Regs) : AboveD D m m := fun _ _ => rfl

theorem AboveD.trans {D : Nat → Prop} {m a b : Regs} (h1 : AboveD D m a) (h2 : AboveD D a b) : AboveD D m b :=
  fun x hx => (h2 x hx).trans (h1 x hx)

theorem AgreeD.put {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (d : Nat) (u : Option Noun) :
    AgreeD D (HoonMap.put m d u) (HoonMap.put m' d u) := by
  intro x hx
  simp only [HoonMap.get_put]
  split
  · rfl
  · exact h x hx

theorem AboveD.put (D : Nat → Prop) (m : Regs) (d : Nat) (u : Option Noun) (hd : D d) :
    AboveD D m (HoonMap.put m d u) := by
  intro x hx
  rw [HoonMap.get_put, ite_eq_right (fun e => hx (by rw [e]; exact hd))]

theorem read_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') {s : Nat} (hs : D s) : read s m' = read s m := by
  unfold read; rw [h s hs]

theorem mapM_read_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') :
    ∀ (v : List Nat), (∀ s ∈ v, D s) → v.mapM (read · m') = v.mapM (read · m)
  | [], _ => rfl
  | a :: t, hv => by
    simp only [List.mapM_cons]
    rw [read_agreeD h (hv a (by simp)), mapM_read_agreeD h t (fun s hs => hv s (by simp [hs]))]



/-- Two results of a local op on the stores `m` and `m'`: the same tone and trace, stores that agree below `N`
and are `m` and `m'` from `N` up. -/
def LRelD (D : Nat → Prop) (m m' : Regs) : Option (Tone × Regs × Trace) → Option (Tone × Regs × Trace) → Prop
  | none, none => True
  | some (t, a, tr), some (t', a', tr') => t = t' ∧ tr = tr' ∧ AgreeD D a a' ∧ AboveD D m a ∧ AboveD D m' a'
  | _, _ => False

/-- The same for an op that may call. -/
def PRelD (D : Nat → Prop) (m m' : Regs) :
    Option (Tone × Regs × Trace × σ) → Option (Tone × Regs × Trace × σ) → Prop
  | none, none => True
  | some (t, a, tr, st), some (t', a', tr', st') =>
      t = t' ∧ tr = tr' ∧ st = st' ∧ AgreeD D a a' ∧ AboveD D m a ∧ AboveD D m' a'
  | _, _ => False

theorem LRelD.bind {D : Nat → Prop} {m m' : Regs} {α : Type} (o : Option α) {f f' : α → Option (Tone × Regs × Trace)}
    (h : ∀ v, LRelD D m m' (f v) (f' v)) : LRelD D m m' (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some v => exact h v

theorem LRelD.same {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (t : Tone) (tr : Trace) :
    LRelD D m m' (some (t, m, tr)) (some (t, m', tr)) := ⟨rfl, rfl, h, AboveD.refl _ _, AboveD.refl _ _⟩

theorem LRelD.put {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (t : Tone) (tr : Trace) {d : Nat} (hd : D d)
    (u : Option Noun) : LRelD D m m' (some (t, HoonMap.put m d u, tr)) (some (t, HoonMap.put m' d u, tr)) :=
  ⟨rfl, rfl, h.put d u, AboveD.put _ _ _ _ hd, AboveD.put _ _ _ _ hd⟩

theorem PRelD.bind {D : Nat → Prop} {m m' : Regs} {α : Type} (o : Option α)
    {f f' : α → Option (Tone × Regs × Trace × σ)}
    (h : ∀ v, PRelD D m m' (f v) (f' v)) : PRelD D m m' (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some v => exact h v

theorem PRelD.same {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (t : Tone) (tr : Trace) (st : σ) :
    PRelD D m m' (some (t, m, tr, st)) (some (t, m', tr, st)) :=
  ⟨rfl, rfl, rfl, h, AboveD.refl _ _, AboveD.refl _ _⟩

theorem PRelD.put {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (t : Tone) (tr : Trace) (st : σ) {d : Nat}
    (hd : D d) (u : Option Noun) :
    PRelD D m m' (some (t, HoonMap.put m d u, tr, st)) (some (t, HoonMap.put m' d u, tr, st)) :=
  ⟨rfl, rfl, rfl, h.put d u, AboveD.put _ _ _ _ hd, AboveD.put _ _ _ _ hd⟩

/-- A local op whose registers are below `N`, on two stores that agree below `N`. -/
theorem localPole_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (scry : Noun) (p : Pole) (tr : Trace)
    (hp : ∀ x ∈ Opt.poleRegs p, D x) :
    LRelD D m m' (localPole libT scry p m tr) (localPole libT scry p m' tr) := by
  have hr : ∀ s, s ∈ Opt.poleRegs p → read s m' = read s m := fun s hs => read_agreeD h (hp s hs)
  have hg : ∀ s, s ∈ Opt.poleRegs p → HoonMap.get m' s = HoonMap.get m s := fun s hs => h s (hp s hs)
  cases p with
  | imm n d => exact LRelD.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | rtl i d => trivial
  | mov s d =>
    simp only [localPole, move]
    rw [hg s (by simp [Opt.poleRegs])]
    cases HoonMap.get m s with
    | none => trivial
    | some u => exact LRelD.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | inc s d =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRelD.bind _ fun v => ?_
    cases v with
    | atom a => exact LRelD.put h _ _ (hp d (by simp [Opt.poleRegs])) _
    | cell _ _ => exact LRelD.same h _ _
  | con a t d =>
    simp only [localPole]
    rw [hr a (by simp [Opt.poleRegs]), hr t (by simp [Opt.poleRegs])]
    refine LRelD.bind _ fun v => LRelD.bind _ fun v' => ?_
    exact LRelD.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | hed s d =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRelD.bind _ fun v => ?_
    cases v with
    | atom a => trivial
    | cell _ _ => exact LRelD.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | tal s d =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRelD.bind _ fun v => ?_
    cases v with
    | atom a => trivial
    | cell _ _ => exact LRelD.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | cel s =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRelD.bind _ fun v => ?_
    cases v <;> exact LRelD.same h _ _
  | lob s =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    refine LRelD.bind _ fun v => ?_
    split <;> exact LRelD.same h _ _
  | equ l r =>
    simp only [localPole]
    rw [hr l (by simp [Opt.poleRegs]), hr r (by simp [Opt.poleRegs])]
    exact LRelD.bind _ fun v => LRelD.bind _ fun v' => LRelD.same h _ _
  | hsp _ _ => exact LRelD.same h _ _
  | hse _ _ => exact LRelD.same h _ _
  | hdp n s _ => exact LRelD.same h _ _
  | hde n _ _ => exact LRelD.same h _ _
  | htp n s _ =>
    simp only [localPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact LRelD.bind _ fun v => LRelD.same h _ _
  | hmp a v _ =>
    simp only [localPole]
    rw [mapM_read_agreeD h v (fun s hs => hp s (by simpa [Opt.poleRegs] using hs))]
    exact LRelD.bind _ fun v => LRelD.same h _ _
  | hcp _ _ => exact LRelD.same h _ _
  | hte => exact LRelD.bind _ fun v => LRelD.same h _ _
  | spy e s d =>
    simp only [localPole]
    rw [hr e (by simp [Opt.poleRegs]), hr s (by simp [Opt.poleRegs])]
    split
    · exact LRelD.same h _ _
    · refine LRelD.bind _ fun v => LRelD.bind _ fun v' => LRelD.bind _ fun x => LRelD.bind _ fun y => ?_
      cases y with
      | block => exact LRelD.same h _ _
      | hunk => exact LRelD.same h _ _
      | val z => exact LRelD.put h _ _ (hp d (by simp [Opt.poleRegs])) _
  | nok _ _ _ => trivial
  | cal _ _ _ => trivial
  | caf _ _ _ _ => trivial
  | cam _ _ _ _ => trivial
  | csl _ _ _ => trivial
  | csf _ _ _ _ => trivial
  | csm _ _ _ _ => trivial

theorem afterCall_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (st : σ) (tr : Trace) {d : Nat} (hd : D d)
    (ton : Tone) : PRelD D m m' (afterCall st m tr d ton) (afterCall st m' tr d ton) := by
  cases ton with
  | zero p => exact PRelD.put h _ _ _ hd _
  | one b => exact PRelD.same h _ _ _
  | two t => exact PRelD.same h _ _ _

/-- **An op whose registers are below `N`, on two stores that agree below `N`.** -/
theorem execPole_agreeD {D : Nat → Prop} {m m' : Regs} (h : AgreeD D m m') (O : Oracle σ) (scry : Noun) (st : σ) (p : Pole)
    (tr : Trace) (hp : ∀ x ∈ Opt.poleRegs p, D x) :
    PRelD D m m' (execPole libT O scry st p m tr) (execPole libT O scry st p m' tr) := by
  have hr : ∀ s, s ∈ Opt.poleRegs p → read s m' = read s m := fun s hs => read_agreeD h (hp s hs)
  have hloc : ∀ q : Pole, q = p →
      PRelD D m m' ((localPole libT scry q m tr).map fun (x : Tone × Regs × Trace) => (x.1, x.2.1, x.2.2, st))
        ((localPole libT scry q m' tr).map fun (x : Tone × Regs × Trace) => (x.1, x.2.1, x.2.2, st)) := by
    intro q hq
    subst hq
    have := localPole_agreeD h scry q tr hp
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
    refine PRelD.bind _ fun v => PRelD.bind _ fun v' => PRelD.bind _ fun x => ?_
    obtain ⟨ton, st'⟩ := x
    cases ton with
    | zero p => exact PRelD.put h _ _ _ (hp d (by simp [Opt.poleRegs])) _
    | one b => exact PRelD.same h _ _ _
    | two t => exact PRelD.same h _ _ _
  | cal a v d =>
    simp only [execPole]
    rw [mapM_read_agreeD h v (fun s hs => hp s (by simp [Opt.poleRegs, hs]))]
    exact PRelD.bind _ fun vs => PRelD.bind _ fun x => afterCall_agreeD h _ _ (hp d (by simp [Opt.poleRegs])) _
  | caf a v d _ =>
    simp only [execPole]
    rw [mapM_read_agreeD h v (fun s hs => hp s (by simp [Opt.poleRegs, hs]))]
    exact PRelD.bind _ fun vs => PRelD.bind _ fun x => afterCall_agreeD h _ _ (hp d (by simp [Opt.poleRegs])) _
  | cam a v d _ =>
    simp only [execPole]
    rw [mapM_read_agreeD h v (fun s hs => hp s (by simp [Opt.poleRegs, hs]))]
    exact PRelD.bind _ fun vs => PRelD.bind _ fun x => afterCall_agreeD h _ _ (hp d (by simp [Opt.poleRegs])) _
  | csl a s d =>
    simp only [execPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact PRelD.bind _ fun vs => PRelD.bind _ fun x => afterCall_agreeD h _ _ (hp d (by simp [Opt.poleRegs])) _
  | csf a s d _ =>
    simp only [execPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact PRelD.bind _ fun vs => PRelD.bind _ fun x => afterCall_agreeD h _ _ (hp d (by simp [Opt.poleRegs])) _
  | csm a s d _ =>
    simp only [execPole]
    rw [hr s (by simp [Opt.poleRegs])]
    exact PRelD.bind _ fun vs => PRelD.bind _ fun x => afterCall_agreeD h _ _ (hp d (by simp [Opt.poleRegs])) _
  | imm _ _ => exact hloc _ rfl
  | rtl _ _ => exact hloc _ rfl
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
  | hmp _ _ _ => exact hloc _ rfl
  | htp _ _ _ => exact hloc _ rfl
  | hcp _ _ => exact hloc _ rfl
  | hte => exact hloc _ rfl
  | spy _ _ _ => exact hloc _ rfl

/-- What `PRelD` says of two results that are there. -/
theorem PRelD.cases {D : Nat → Prop} {m m' : Regs} {x y : Option (Tone × Regs × Trace × σ)} (h : PRelD D m m' x y) :
    (x = none ∧ y = none) ∨ ∃ t a a' tr st, x = some (t, a, tr, st) ∧ y = some (t, a', tr, st) ∧ AgreeD D a a' ∧
      AboveD D m a ∧ AboveD D m' a' := by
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
stores that agree in `D` and are `m` and `m'` outside `D`. -/
def TRelD (D : Nat → Prop) (m m' : Regs) : Option (Regs × List Pole) → Option (Regs × List Pole) → Prop
  | none, none => True
  | some (a, K), some (a', K') => K = K' ∧ AgreeD D a a' ∧ AboveD D m a ∧ AboveD D m' a'
  | _, _ => False

theorem TRelD.cases {D : Nat → Prop} {m m' : Regs} {x y : Option (Regs × List Pole)} (h : TRelD D m m' x y) :
    (x = none ∧ y = none) ∨ ∃ a a' K, x = some (a, K) ∧ y = some (a', K) ∧ AgreeD D a a' ∧
      AboveD D m a ∧ AboveD D m' a' := by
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

/-- A result on two stores made from `m` and `m'` by a put in `D` is a result on `m` and `m'`. -/
theorem TRelD.above {D : Nat → Prop} {m m' a a' : Regs} (hU : AboveD D m a) (hU' : AboveD D m' a')
    {x y : Option (Regs × List Pole)} (h : TRelD D a a' x y) : TRelD D m m' x y := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨b, b', K, rfl, rfl, hB, hV, hV'⟩
  · trivial
  · exact ⟨rfl, hB, hU.trans hV, hU'.trans hV'⟩

/-- The loop over the `%rtl` ops behind a call, whose registers are in `D`, on two stores that agree in
`D`. -/
theorem rtlLoop_agreeD {D : Nat → Prop} (parts : List Noun) :
    ∀ (bod : List Pole), (∀ p ∈ bod, ∀ x ∈ Opt.poleRegs p, D x) → ∀ (m m' : Regs), AgreeD D m m' →
      TRelD D m m' (rtlLoop parts m bod) (rtlLoop parts m' bod)
  | [], _, m, m', h => by
    rw [rtlLoop_nil, rtlLoop_nil]; exact ⟨rfl, h, AboveD.refl _ _, AboveD.refl _ _⟩
  | p :: bod, hops, m, m', h => by
    by_cases hp : p.isRtl = true
    · cases p <;> simp [Pole.isRtl] at hp
      rename_i i d
      have hd : D d := hops (Pole.rtl i d) (by simp) d (by simp [Opt.poleRegs])
      rw [rtlLoop_rtl, rtlLoop_rtl]
      cases parts[i]? with
      | none => trivial
      | some v =>
        exact TRelD.above (AboveD.put _ _ _ _ hd) (AboveD.put _ _ _ _ hd)
          (rtlLoop_agreeD parts bod (fun q hq => hops q (by simp [hq])) _ _ (h.put d (some v)))
    · have h1 : rtlHead (p :: bod) = false := by simpa [rtlHead] using hp
      rw [rtlLoop_stop parts m h1, rtlLoop_stop parts m' h1]
      exact ⟨rfl, h, AboveD.refl _ _, AboveD.refl _ _⟩

/-- The taking apart behind a call into `d`, on two stores that agree in `D`. -/
theorem takeCall_agreeD {D : Nat → Prop} (sap : Rets) {d : Nat} (hd : D d) (bod : List Pole)
    (hops : ∀ p ∈ bod, ∀ x ∈ Opt.poleRegs p, D x) {m m' : Regs} (h : AgreeD D m m') :
    TRelD D m m' (takeCall sap d m bod) (takeCall sap d m' bod) := by
  cases sap with
  | one => exact ⟨rfl, h, AboveD.refl _ _, AboveD.refl _ _⟩
  | pair p q =>
    simp only [takeCall]
    rw [read_agreeD h hd]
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
          exact TRelD.above (AboveD.put _ _ _ _ hd) (AboveD.put _ _ _ _ hd)
            (rtlLoop_agreeD parts bod hops _ _ (h.put d (some v)))

/-- **What `+eval-blob` does behind an op, on two stores that agree in `D`.** -/
theorem takeParts_agreeD {D : Nat → Prop} (R : Bell → Option Rets) (p : Pole) (hp : ∀ x ∈ Opt.poleRegs p, D x)
    (bod : List Pole) (hops : ∀ q ∈ bod, ∀ x ∈ Opt.poleRegs q, D x) {m m' : Regs} (h : AgreeD D m m') :
    TRelD D m m' (takeParts R p m bod) (takeParts R p m' bod) := by
  cases p
  case cal a v d => exact takeCall_agreeD _ (hp d (by simp [Opt.poleRegs])) bod hops h
  case caf a v d n => exact takeCall_agreeD _ (hp d (by simp [Opt.poleRegs])) bod hops h
  all_goals exact ⟨rfl, h, AboveD.refl _ _, AboveD.refl _ _⟩

theorem runOps_agreeD_le {D : Nat → Prop} (O : Oracle σ) (scry : Noun) :
    ∀ (n : Nat) (ops : List Pole), ops.length ≤ n → (∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, D x) →
      ∀ (st : σ) (m m' : Regs) (tr : Trace),
      AgreeD D m m' → PRelD D m m' (runOps O scry st m tr ops) (runOps O scry st m' tr ops)
  | _, [], _, _, st, m, m', tr, h => by rw [runOps_nil, runOps_nil]; exact PRelD.same h _ _ _
  | 0, p :: rest, hn, _, _, _, _, _, _ => by simp at hn
  | n + 1, p :: rest, hn, hops, st, m, m', tr, h => by
    rw [runOps_cons, runOps_cons]
    rcases (execPole_agreeD h O scry st p tr (hops p (by simp))).cases with ⟨e1, e2⟩ | ⟨t, a, a', tr1, st1, e1, e2, hA, hU, hU'⟩
    · rw [e1, e2]; trivial
    · rw [e1, e2]
      simp only [Option.bind_some]
      cases t with
      | zero v =>
        simp only
        rcases (takeParts_agreeD (O.rets st1) p (hops p (by simp)) rest
            (fun q hq => hops q (by simp [hq])) hA).cases with ⟨g1, g2⟩ | ⟨b0, b0', K, g1, g2, hA0, hW, hW'⟩
        · rw [g1, g2]; trivial
        · rw [g1, g2]
          simp only [Option.bind_some]
          have hK : K <:+ rest := takeParts_suffix g1
          rcases (runOps_agreeD_le O scry n K
              (Nat.le_trans (takeParts_length g1) (Nat.le_of_succ_le_succ hn))
              (fun q hq => hops q (List.mem_cons_of_mem _ (hK.subset hq))) st1 b0 b0' tr1 hA0).cases with
            ⟨f1, f2⟩ | ⟨t2, b, b', tr2, st2, f1, f2, hB, hV, hV'⟩
          · rw [f1, f2]; trivial
          · rw [f1, f2]; exact ⟨rfl, rfl, rfl, hB, (hU.trans hW).trans hV, (hU'.trans hW').trans hV'⟩
      | one b => exact ⟨rfl, rfl, rfl, hA, hU, hU'⟩
      | two b => exact ⟨rfl, rfl, rfl, hA, hU, hU'⟩

/-- **A body whose registers are in `D`, on two stores that agree in `D`.** -/
theorem runOps_agreeD {D : Nat → Prop} (O : Oracle σ) (scry : Noun) (ops : List Pole)
    (hops : ∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, D x) (st : σ) (m m' : Regs) (tr : Trace) (h : AgreeD D m m') :
    PRelD D m m' (runOps O scry st m tr ops) (runOps O scry st m' tr ops) :=
  runOps_agreeD_le O scry ops.length ops (Nat.le_refl _) hops st m m' tr h

end Formalization.SkaModel.RunSpec
