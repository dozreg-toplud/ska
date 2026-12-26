import proofs.Sound.Interpreter.MinkExec
import proofs.Link.Interpreter.MinkPill
import proofs.Link.Interpreter.Mook
import proofs.generated.Pill.Cuts

/-!
# The mold `+tank` under `+mink`

`(soft tank)` (`+soft` of layer 4) runs `+mole` on a trap that slams the mold
`+tank` of layer 2: `+mure` runs the trap under `+monk` (`+mink`, the trace
dropped), and `+mole` runs it again as plain Nock when that returned `%0`.
The mold crashes on a noun that is no tank, and then `+mink` returns a `%2`,
which `nock` cannot say.  So the molds are run with `minkR`
(`proofs/Sound/Interpreter/MinkExec.lean`), where a crash is a tone.

* `isTank`: what `+tank` accepts: a cord, `[%leaf tape]`,
  `[%palm [tape tape tape tape] (list tank)]`, `[%rose [tape tape tape] (list tank)]`.
* `MoldOn`: a gate slams under `+mink` as a mold that accepts `p`: it returns
  its sample when `p` holds, and crashes with `[%2 t]` else (no mold here
  leaves a frame, so the trace is the one it started from).
* `cord_mold`, `list_mold` (for any item mold), `tape_mold`, `qual_mold`,
  `trel_mold`, and `tank_mold`, by induction on the noun.

The molds read their arms from layer 2 `l2` and layer 1 `l1` (`TankIn`);
`tankIn_layer2` is that of the pill.

* `mure_gate`, `mole_gate`: `+mure` and `+mole` (of the door `+vi`, `SoftIn`)
  on any trap that `+mink` runs to `v` or to a crash, from every trace and
  with every scry gate: `[~ v]` or `~`.
* **`soft_tank`**: `(soft tank)` is `[~ n]` on a tank and `~` on any other
  noun; `softIn_layer4` is what layer 4 of the pill gives it.
-/

namespace Formalization
namespace Hoon

open Nock Pill SkaModel Compiler

/-! ## What the molds accept -/

/-- An atom. -/
def atomB : Noun → Bool
  | Noun.atom _ => true
  | Noun.cell _ _ => false

/-- A `~`-terminated list whose items `p` accepts. -/
def isListOf (p : Noun → Bool) : Noun → Bool
  | Noun.atom a => a == 0
  | Noun.cell h tl => p h && isListOf p tl

/-- `[a b c d]`, each accepted by `p`. -/
def isQualOf (p : Noun → Bool) : Noun → Bool
  | Noun.cell a (Noun.cell b (Noun.cell c d)) => p a && p b && p c && p d
  | _ => false

/-- `[a b c]`, each accepted by `p`. -/
def isTrelOf (p : Noun → Bool) : Noun → Bool
  | Noun.cell a (Noun.cell b c) => p a && p b && p c
  | _ => false

/-- The tags of `+tank`: `%leaf`, `%palm`, `%rose`. -/
def leafTag : Nat := 0x6661656c
def palmTag : Nat := 0x6d6c6170
def roseTag : Nat := 0x65736f72

mutual
/-- The mold `+tank` accepts `n`. -/
def isTank : Noun → Bool
  | Noun.atom _ => true
  | Noun.cell (Noun.atom tag) d =>
    if tag = leafTag then isListOf atomB d
    else if tag = palmTag then
      (match d with
       | Noun.cell q l => isQualOf (isListOf atomB) q && isTanks l
       | Noun.atom _ => false)
    else if tag = roseTag then
      (match d with
       | Noun.cell q l => isTrelOf (isListOf atomB) q && isTanks l
       | Noun.atom _ => false)
    else false
  | Noun.cell (Noun.cell _ _) _ => false

/-- `isListOf isTank` (`isTanks_eq`). -/
def isTanks : Noun → Bool
  | Noun.atom a => a == 0
  | Noun.cell h tl => isTank h && isTanks tl
end

theorem isTanks_eq : ∀ n, isTanks n = isListOf isTank n
  | Noun.atom a => by simp [isTanks, isListOf]
  | Noun.cell h tl => by simp [isTanks, isListOf, isTanks_eq tl]

theorem isTank_leaf (d : Noun) : isTank (Noun.cell (Noun.atom leafTag) d) = isListOf atomB d := by
  cases d <;> simp [isTank]

theorem isTank_other (a : Nat) (d : Noun) (h1 : ¬ a = leafTag) (h2 : ¬ a = palmTag) (h3 : ¬ a = roseTag) :
    isTank (C (A a) d) = false := by
  cases d <;> simp [isTank, h1, h2, h3]

/-- The items of a list noun. -/
def items : Noun → List Noun
  | Noun.atom _ => []
  | Noun.cell h tl => h :: items tl

theorem sizeOf_items : ∀ (l h : Noun), h ∈ items l → sizeOf h < sizeOf l
  | Noun.atom _, _, hm => by simp [items] at hm
  | Noun.cell x tl, h, hm => by
    simp only [items, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp; omega
    · have := sizeOf_items tl h hm
      simp; omega

/-! ## Molds under `+mink` -/

/-- **The gate `[bat [_ ctx]]` slams under `+mink` as a mold that accepts
`p`, on `n`**: from any trace `t` it returns `n` when `p n`, and crashes with
`[%2 t]` else. -/
def MoldOn (lib : Lib) (gul : Noun) (bat ctx : Noun) (p : Noun → Bool) (n : Noun) : Prop :=
  ∀ t, minkR lib gul t (C bat (C n ctx)) bat = some (if p n then Tone.zero n else Tone.two t)

/-- Open the formula of a goal `minkR lib gul t subject formula = _`. -/
syntax "mink_open " ident : tactic

macro_rules
  | `(tactic| mink_open $name:ident) =>
    `(tactic| conv => { lhs; arg 5; unfold $name:ident })

/-! ## The arms build their gates -/

@[nock_exec] theorem cord_arm (c : Noun) : nock c cordArm = some (C cordBat (C (A 0) c)) := by
  nock_open cordArm; simp only [nock_exec]

@[nock_exec] theorem tape_arm (c : Noun) : nock c tapeArm = some (C tapeBat (C (A 0) c)) := by
  nock_open tapeArm; simp only [nock_exec]

theorem list_arm (c : Noun) : ∃ D, nock c listArm = some (C listGate (C D c)) := by
  have h : nock c listArm = nock c listArm := rfl
  conv at h => rhs; arg 2; unfold listArm
  simp only [nock_exec] at h
  exact ⟨_, h⟩

theorem qual_arm (c : Noun) : ∃ D, nock c qualArm = some (C qualGate (C D c)) := by
  have h : nock c qualArm = nock c qualArm := rfl
  conv at h => rhs; arg 2; unfold qualArm
  simp only [nock_exec] at h
  exact ⟨_, h⟩

theorem trel_arm (c : Noun) : ∃ D, nock c trelArm = some (C trelGate (C D c)) := by
  have h : nock c trelArm = nock c trelArm := rfl
  conv at h => rhs; arg 2; unfold trelArm
  simp only [nock_exec] at h
  exact ⟨_, h⟩

theorem list_gate (i c : Noun) :
    nock (C listGate (C i c)) listGate = some (C listMold (C (A 0) (C listGate (C i c)))) := by
  nock_open listGate; simp only [nock_exec]

theorem qual_gate (m : Noun) (c : Noun) (mb ms mc : Noun) (hm : m = C mb (C ms mc)) :
    ∃ S, nock (C qualGate (C (C m (C m (C m m))) c)) qualGate
      = some (C qualMold (C S (C qualGate (C (C m (C m (C m m))) c)))) := by
  subst hm
  have h : nock (C qualGate (C (C (C mb (C ms mc)) (C (C mb (C ms mc)) (C (C mb (C ms mc))
      (C mb (C ms mc))))) c)) qualGate = nock (C qualGate (C (C (C mb (C ms mc))
      (C (C mb (C ms mc)) (C (C mb (C ms mc)) (C mb (C ms mc))))) c)) qualGate := rfl
  conv at h => rhs; arg 2; unfold qualGate
  simp only [nock_exec] at h
  exact ⟨_, h⟩

theorem trel_gate (m : Noun) (c : Noun) (mb ms mc : Noun) (hm : m = C mb (C ms mc)) :
    ∃ S, nock (C trelGate (C (C m (C m m)) c)) trelGate
      = some (C trelMold (C S (C trelGate (C (C m (C m m)) c)))) := by
  subst hm
  have h : nock (C trelGate (C (C (C mb (C ms mc)) (C (C mb (C ms mc)) (C mb (C ms mc)))) c))
      trelGate = nock (C trelGate (C (C (C mb (C ms mc)) (C (C mb (C ms mc)) (C mb (C ms mc))))
      c)) trelGate := rfl
  conv at h => rhs; arg 2; unfold trelGate
  simp only [nock_exec] at h
  exact ⟨_, h⟩

section molds
variable (lib : Lib) (gul : Noun)

/-! ## The molds -/

/-- `+cord`, also the item of `+tape`: an atom. -/
theorem cord_mold (c n : Noun) : MoldOn lib gul cordBat c atomB n := by
  intro t
  mink_open cordBat
  cases n <;> simp [mink_exec, nock_exec, atomB]

/-- **`(list item)`**, for an item mold that accepts `p` on the items. -/
theorem list_mold (l1 : Noun) (hl : slot? armtab.«s16/list».cax l1 = some listArm)
    (ibat isam ictx : Noun) (p : Noun → Bool) :
    ∀ n, (∀ h ∈ items n, MoldOn lib gul ibat ictx p h) →
      MoldOn lib gul listMold (C listGate (C (C ibat (C isam ictx)) l1)) (isListOf p) n := by
  intro n
  induction n with
  | atom a =>
    intro _ t
    mink_open listMold
    by_cases ha : a = 0
    · subst ha; simp [mink_exec, nock_exec, isListOf]
    · simp [mink_exec, nock_exec, isListOf, ha, Ne.symm ha]
  | cell h tl _ ih =>
    intro hit t
    obtain ⟨D, hD⟩ := list_arm l1
    have hh := hit h (by simp [items]) t
    have htl := ih (fun x hx => hit x (by simp [items, hx])) t
    mink_open listMold
    cases hp : p h <;> cases hq : isListOf p tl <;> simp only [hp, hq] at hh htl <;>
      simp [mink_exec, nock_exec, hl, hh, htl, minkR_of_nock lib gul t hD,
        minkR_of_nock lib gul t (list_gate (C ibat (C isam ictx)) l1), isListOf, hp, hq]

/-- **`(qual m m m m)`**, for an item mold `m = [mbat [msam mctx]]` that
accepts `p`. -/
theorem qual_mold (l1 mbat msam mctx : Noun) (p : Noun → Bool)
    (hm : ∀ h, MoldOn lib gul mbat mctx p h) (n : Noun) :
    MoldOn lib gul qualMold (C qualGate (C (C (C mbat (C msam mctx)) (C (C mbat (C msam mctx))
      (C (C mbat (C msam mctx)) (C mbat (C msam mctx))))) l1)) (isQualOf p) n := by
  intro t
  mink_open qualMold
  rcases n with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩
  · simp [mink_exec, nock_exec, isQualOf]
  · simp [mink_exec, nock_exec, isQualOf, hm a t]
  · simp [mink_exec, nock_exec, isQualOf, hm a t, hm b t]
  · simp [mink_exec, nock_exec, isQualOf, hm a t, hm b t, hm c t, hm d t]
    cases p a <;> cases p b <;> cases p c <;> cases p d <;> simp

/-- **`(trel m m m)`**, for an item mold `m = [mbat [msam mctx]]` that
accepts `p`. -/
theorem trel_mold (l1 mbat msam mctx : Noun) (p : Noun → Bool)
    (hm : ∀ h, MoldOn lib gul mbat mctx p h) (n : Noun) :
    MoldOn lib gul trelMold (C trelGate (C (C (C mbat (C msam mctx)) (C (C mbat (C msam mctx))
      (C mbat (C msam mctx)))) l1)) (isTrelOf p) n := by
  intro t
  mink_open trelMold
  rcases n with _ | ⟨a, _ | ⟨b, c⟩⟩
  · simp [mink_exec, nock_exec, isTrelOf]
  · simp [mink_exec, nock_exec, isTrelOf, hm a t]
  · simp [mink_exec, nock_exec, isTrelOf, hm a t, hm b t, hm c t]
    cases p a <;> cases p b <;> cases p c <;> simp

/-- **`+tape`**: `(list @tD)`. -/
theorem tape_mold (l2 l1 : Noun) (h21 : slot? 3 l2 = some l1)
    (hl : slot? armtab.«s16/list».cax l1 = some listArm) (d : Noun) :
    MoldOn lib gul tapeBat l2 (isListOf atomB) d := by
  intro t
  obtain ⟨D, hD⟩ := list_arm l1
  have hL := list_mold lib gul l1 hl cordBat (A 0) l2 atomB d
    (fun h _ => cord_mold lib gul l2 h) t
  mink_open tapeBat
  simp [mink_exec, nock_exec, h21, hl, minkR_of_nock lib gul t hD, minkR_of_nock lib gul t (cord_arm l2),
    minkR_of_nock lib gul t (list_gate (C cordBat (C (A 0) l2)) l1), hL]

/-- The battery of the mold `+tank`, as cut by path. -/
theorem tankBat_eq : tank.battery = tankBat := by kernel_rfl

/-- What the mold `+tank` reads: in layer 2 `l2`, `+tape`, `+cord` and
`+tank` itself; in its tail, layer 1 `l1`, `+list`, `+qual` and `+trel`. -/
structure TankIn (l2 l1 : Noun) : Prop where
  tail : slot? 3 l2 = some l1
  tape : slot? armtab.«s15/tape».cax l2 = some tapeArm
  cord : slot? armtab.«s15/cord».cax l2 = some cordArm
  tank : slot? tank.axis l2 = some tank.arm
  list : slot? armtab.«s16/list».cax l1 = some listArm
  qual : slot? armtab.«s16/qual».cax l1 = some qualArm
  trel : slot? armtab.«s16/trel».cax l1 = some trelArm

/-- **The mold `+tank` under `+mink`**: on every noun it returns the noun
when `isTank` accepts it and crashes with `[%2 t]` else, from any trace `t`,
with any scry gate. -/
theorem tank_mold (l2 l1 : Noun) (hT : TankIn l2 l1) : ∀ n, MoldOn lib gul tankBat l2 isTank n := by
  suffices h : ∀ k n, sizeOf n < k → MoldOn lib gul tankBat l2 isTank n from
    fun n => h _ n (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n hn t
    have htape := tape_mold lib gul l2 l1 hT.tail hT.list
    obtain ⟨DL, hDL⟩ := list_arm l1
    obtain ⟨DQ, hDQ⟩ := qual_arm l1
    obtain ⟨DT, hDT⟩ := trel_arm l1
    obtain ⟨SQ, hSQ⟩ := qual_gate _ l1 tapeBat (A 0) l2 rfl
    obtain ⟨ST, hST⟩ := trel_gate _ l1 tapeBat (A 0) l2 rfl
    have hq := qual_mold lib gul l1 tapeBat (A 0) l2 (isListOf atomB) htape
    have hr := trel_mold lib gul l1 tapeBat (A 0) l2 (isListOf atomB) htape
    have hl := fun l (hs : sizeOf l < k) =>
      list_mold lib gul l1 hT.list tankBat tankBunt l2 isTank l
        (fun h hm => ih h (Nat.lt_trans (sizeOf_items l h hm) hs))
    have F1 := minkR_of_nock lib gul t (tape_arm l2)
    have F2 := minkR_of_nock lib gul t hDL
    have F3 := minkR_of_nock lib gul t hDQ
    have F4 := minkR_of_nock lib gul t hDT
    have F5 := minkR_of_nock lib gul t hSQ
    have F6 := minkR_of_nock lib gul t hST
    have F7 := minkR_of_nock lib gul t (tank_arm l2)
    rw [tankBat_eq] at F7
    have F8 := minkR_of_nock lib gul t (list_gate (C tankBat (C tankBunt l2)) l1)
    have F9 := minkR_of_nock lib gul t (cord_arm l2)
    mink_open tankBat
    rcases n with a | ⟨a | ⟨x, y⟩, d⟩
    · simp [mink_exec, nock_exec, hT.cord, F9, cord_mold lib gul l2 (A a) t, isTank, atomB]
    · by_cases h1 : a = leafTag
      · subst h1
        rw [isTank_leaf]
        simp [mink_exec, nock_exec, hT.tape, F1, htape d t, leafTag]
        cases isListOf atomB d <;> simp
      have h1' := Ne.symm h1
      simp only [leafTag] at h1 h1'
      by_cases h2 : a = palmTag
      · subst h2
        rcases d with _ | ⟨q, l⟩
        · simp [mink_exec, nock_exec, isTank, hT.tail, hT.qual, hT.tape, F1, F3, F5, palmTag, leafTag]
        · have hs : sizeOf l < k := by simp at hn; omega
          simp [mink_exec, nock_exec, isTank, hT.tail, hT.qual, hT.list, hT.tape, hT.tank, F1, F2, F3,
            F5, F7, F8, hq q t, hl l hs t, isTanks_eq, palmTag, leafTag]
          cases isQualOf (isListOf atomB) q <;> cases isListOf isTank l <;> simp
      have h2' := Ne.symm h2
      simp only [palmTag] at h2 h2'
      by_cases h3 : a = roseTag
      · subst h3
        rcases d with _ | ⟨q, l⟩
        · simp [mink_exec, nock_exec, isTank, hT.tail, hT.trel, hT.tape, F1, F4, F6, roseTag, palmTag,
            leafTag]
        · have hs : sizeOf l < k := by simp at hn; omega
          simp [mink_exec, nock_exec, isTank, hT.tail, hT.trel, hT.list, hT.tape, hT.tank, F1, F2, F4,
            F6, F7, F8, hr q t, hl l hs t, isTanks_eq, roseTag, palmTag, leafTag]
          cases isTrelOf (isListOf atomB) q <;> cases isListOf isTank l <;> simp
      rw [isTank_other a d h1 h2 h3]
      simp only [roseTag] at h3
      simp [mink_exec, nock_exec, h1', h2', h3]
    · simp [mink_exec, nock_exec, isTank]

end molds

/-! ## `+mole` and `+mure` -/

/-- What `(soft tank)` reads from layer 4 `l4`: `+mole`, the door `+vi`
(its battery `vb`, with `+mole` and `+mure`), and `+monk` with what it
reads (`MackIn`). -/
structure SoftIn (l4 vb : Noun) : Prop where
  mole : slot? armtab.«s13/mole».cax l4 = some moleArm
  vi : slot? armtab.«s13/vi».cax l4 = some armtab.«s13/vi».arm
  viArm : nock l4 armtab.«s13/vi».arm = some (C vb (C (A 0) l4))
  viMole : slot? armtab.«s13/vi/mole».bax vb = some viMoleArm
  viMure : slot? armtab.«s13/vi/mure».bax vb = some viMureArm
  monk : MackIn l4

theorem vi_mole_arm (c : Noun) : ∃ B, nock c viMoleArm = some (C moleBat (C B c)) := by
  have h : nock c viMoleArm = nock c viMoleArm := rfl
  conv at h => rhs; arg 2; unfold viMoleArm
  simp only [nock_exec] at h
  exact ⟨_, h⟩

theorem vi_mure_arm (c : Noun) : ∃ B, nock c viMureArm = some (C mureBat (C B c)) := by
  have h : nock c viMureArm = nock c viMureArm := rfl
  conv at h => rhs; arg 2; unfold viMureArm
  simp only [nock_exec] at h
  exact ⟨_, h⟩

/-- `+mole` of layer 4 builds the gate of `mole:vi`. -/
theorem mole_arm {l4 vb : Noun} (hS : SoftIn l4 vb) :
    ∃ B, nock l4 moleArm = some (C moleBat (C B (C vb (C (A 0) l4)))) := by
  obtain ⟨B, hB⟩ := vi_mole_arm (C vb (C (A 0) l4))
  refine ⟨B, ?_⟩
  nock_open moleArm
  simp only [nock_exec, hS.vi, hS.viArm, hS.viMole, hB]

/-- **`+mure` on a trap that `+mink` runs to `v` (`b`) or to a crash
(`¬ b`)**: `[~ v]` or `~`. -/
theorem mure_gate {l4 vb : Noun} (hS : SoftIn l4 vb) (lib : Lib) (hslam : SlamIsNock lib)
    (tap v : Noun) (b : Bool)
    (htap : ∀ gul t, minkR lib gul t tap (C (A 9) (C (A 2) (C (A 0) (A 1))))
      = some (if b then Tone.zero v else Tone.two t)) :
    nock (C mureBat (C tap (C vb (C (A 0) l4)))) mureBat = some (unitN (if b then some v else none)) := by
  have hmonk : ∀ gul, nock (C monk.battery (C (C (C tap (C (A 9) (C (A 2) (C (A 0) (A 1))))) gul) l4))
      monk.battery = some (monkToon (if b then Tone.zero v else Tone.two [])).toNoun :=
    fun gul => (monk_gate_iff lib l4 hS.monk.2 hslam _ _ gul _).mpr
      ⟨_, minkR_eq_some.mp (htap gul []), rfl⟩
  nock_open mureBat
  cases b <;> simp [nock_exec, hS.monk.1, hmonk, monkToon, Toon.toNoun, unitN, listNoun]

/-- **`+mole` on such a trap**: `[~ v]` or `~`; on `[~ v]` it runs the trap
again as plain Nock (`nock_of_minkR`). -/
theorem mole_gate {l4 vb : Noun} (hS : SoftIn l4 vb) (lib : Lib) (hslam : SlamIsNock lib)
    (tap v : Noun) (b : Bool)
    (htap : ∀ (lib : Lib) gul t, minkR lib gul t tap (C (A 9) (C (A 2) (C (A 0) (A 1))))
      = some (if b then Tone.zero v else Tone.two t)) :
    nock (C moleBat (C tap (C vb (C (A 0) l4)))) moleBat = some (unitN (if b then some v else none)) := by
  obtain ⟨B, hB⟩ := vi_mure_arm (C vb (C (A 0) l4))
  have hmure := mure_gate hS lib hslam tap v b (htap lib)
  nock_open moleBat
  cases b
  · simp_all [nock_exec, hS.viMure, unitN]
  · have hrun := nock_of_minkR (htap lib (A 0) [])
    simp_all [nock_exec, hS.viMure, unitN]

/-- The gate of `+soft`, as cut by path. -/
theorem softGate_eq : soft.gate.battery = softGate := by kernel_rfl

/-- **`(soft tank)`**: `[~ n]` on a tank, `~` on any other noun. -/
theorem soft_tank {l4 vb l2 l1 : Noun} (hS : SoftIn l4 vb) (hT : TankIn l2 l1) (lib : Lib)
    (hslam : SlamIsNock lib) (n : Noun) :
    nock (C soft.gate.battery (C n (C soft.battery (C (C tank.battery (C tankBunt l2)) l4))))
      soft.gate.battery = some (unitN (if isTank n then some n else none)) := by
  obtain ⟨B, hB⟩ := mole_arm hS
  rw [softGate_eq, tankBat_eq]
  nock_open softGate
  simp only [nock_exec, hS.mole, hB]
  refine mole_gate hS lib hslam _ n (isTank n) ?_
  intro lib gul t
  simp [mink_exec, nock_exec, tank_mold lib gul l2 l1 hT n t]

/-! ## The pill -/

theorem vi_arm_eq : armtab.«s13/vi».arm = C (A 7) (C (C (A 8) (C (C (A 1) (A 0))
    (C (C (A 1) armtab.«s13/vi».bat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166)
    (C (A 1) (C (A 0x6976) (C (C (A 0) (A 7)) (C (C (A 0x6572756d) (C (A 9)
    (C (A armtab.«s13/vi/mure».cax) (C (A 0) (A 1))))) (C (C (A 0x6574756d) (C (A 9)
    (C (A armtab.«s13/vi/mute».cax) (C (A 0) (A 1))))) (A 0))))))) (C (A 0) (A 1))))) := by
  kernel_rfl

theorem softIn_layer4 : SoftIn layer4 armtab.«s13/vi».bat where
  mole := by kernel_rfl
  vi := by kernel_rfl
  viArm := by rw [vi_arm_eq]; simp only [nock_exec]
  viMole := by kernel_rfl
  viMure := by kernel_rfl
  monk := mackIn_layer4

theorem tankIn_layer2 : TankIn layer2 layer1 where
  tail := layer2_layer1
  tape := by kernel_rfl
  cord := by kernel_rfl
  tank := by kernel_rfl
  list := by kernel_rfl
  qual := by kernel_rfl
  trel := by kernel_rfl

end Hoon
end Formalization
