import lemmas.Compiler.PokeLinkFast

/-!
# `+register-template` keeps `core` a jug of sets with path keys (track P, README Gaps 23)

```hoon
++  register-template
  |=  [pax=path tem=sock clue=* reg=regs]
  ^-  regs
  ?>  ?=(^ tem)
  =.  tem  (the normalize trap)
  ?:  (~(has ju core.reg) pax tem)  reg
  =/  batt=sock  (hed:so tem)
  ?>  &(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))
  =.  new.reg   [[pax tem clue] new.reg]
  =.  core.reg  (~(put ju core.reg) pax tem)
  =.  arms.reg  (index-arms data.batt pax arms.reg)
  ?.  ?=([* ~] pax)
    reg(batt (~(put ju batt.reg) data.batt pax))
  ?>  (all:ca cape.tem)
  reg(root (~(put ju root.reg) data.tem pax))
```

The cut (`tools/gen/rtcut.py`) leaves the parts that do not write `core` opaque: the
normalize trap, `hed:so`, the test, `index-arms`, and the branch on `pax` (it edits `root` or
`batt` of the regs, not `core`).  `has:ju` and `put:ju` on `core` are run by `ju_has_gate` and
`ju_put_gate`.

* `registerTemplateP_core`: on regs whose `core` is a jug of sets, the regs it answers have
  `core` kept or `put:ju` of `pax` and some sock;
* `RegCore`: `core` of the regs is a jug of sets whose keys are paths (`PathKeys`);
  `registerTemplateP_regCore` and `fastRollO_regCore`: the step and the roll of `%fast` keep it
  where every `pax` is a path.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.PokeM FinMap

-- BEGIN gen rtcut
/-- the arm `+register-template`: its gate, 369 cells. -/
def rtArm : Noun := armtab.«s8/register-template».arm
/-- the battery of the gate, 355 cells: axis `29` of `rtArm`. -/
def rtBat : Noun := (slot? 29 rtArm).getD (A 0)
/-- the normalize trap on `tem`, 107 cells: axis `469` of `rtBat`. -/
def rtNorm : Noun := (slot? 469 rtBat).getD (A 0)
/-- `(hed:so tem)`, 17 cells: axis `1918` of `rtBat`. -/
def rtHed : Noun := (slot? 1918 rtBat).getD (A 0)
/-- `&(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))`, 34 cells: axis `7678` of `rtBat`. -/
def rtTest : Noun := (slot? 7678 rtBat).getD (A 0)
/-- `(index-arms data.batt pax arms.reg)`, 16 cells: axis `7863797` of `rtBat`. -/
def rtIdx : Noun := (slot? 7863797 rtBat).getD (A 0)
/-- the branch on `?=([* ~] pax)`, 88 cells: axis `982975` of `rtBat`. -/
def rtTail : Noun := (slot? 982975 rtBat).getD (A 0)
/-- `(all:ca cape.tem)`, 17 cells: axis `58` of `rtTail`. -/
def rtAllT : Noun := (slot? 58 rtTail).getD (A 0)
/-- `(~(put ju root.reg) data.tem pax)`, 23 cells: axis `949` of `rtTail`. -/
def rtRoot : Noun := (slot? 949 rtTail).getD (A 0)
/-- `(~(put ju batt.reg) data.batt pax)`, 23 cells: axis `125` of `rtTail`. -/
def rtBatt : Noun := (slot? 125 rtTail).getD (A 0)

theorem rtArm_eq : rtArm = (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))) (C (C (A 1) rtBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem rtBat_eq : rtBat = (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 7) (C (C (A 10) (C (C (A 26) rtNorm) (C (A 0) (A 1)))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 478))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 58)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 55)) (C (A 8) (C rtHed (C (A 6) (C rtTest (C (C (A 7) (C (C (A 10) (C (C (A 1919) (C (C (C (A 0) (A 28)) (C (C (A 0) (A 58)) (C (A 0) (A 118)))) (C (A 0) (A 1919)))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 478) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 990))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 122)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 1918) rtIdx) (C (A 0) (A 1)))) rtTail)))))) (C (A 0) (A 0)))))))))))) (C (A 0) (A 0))))) := by kernel_rfl
theorem rtNorm_eq : rtNorm = (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 59)))) (C (A 0) (A 3)))))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 12)) (C (C (A 0) (A 12)) (C (A 0) (A 4)))))) (C (C (A 0) (A 13)) (C (A 0) (A 5)))))))))))))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) := by kernel_rfl
theorem rtHed_eq : rtHed = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtTest_eq : rtTest = (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 63)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) := by kernel_rfl
theorem rtIdx_eq : rtIdx = (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (C (A 0) (A 60)) (C (A 0) (A 3966))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtTail_eq : rtTail = (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 28))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 57)))) (C (A 1) (A 1))))) (C (C (A 6) (C rtAllT (C (C (A 10) (C (C (A 2) rtRoot) (C (A 0) (A 119)))) (C (A 0) (A 0))))) (C (A 10) (C (C (A 14) rtBatt) (C (A 0) (A 119))))))) := by kernel_rfl
theorem rtAllT_eq : rtAllT = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 63)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 244))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtRoot_eq : rtRoot = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 494))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 245)) (C (A 0) (A 60)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtBatt_eq : rtBatt = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 1982))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 60)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem ana_rtArm : slot? armtab.«s8/register-template».cax ana = some rtArm := by kernel_rfl
-- END gen rtcut

/-- `+register-template` read back is its battery on `[sam ana]`. -/
theorem registerTemplateP_bat (pax tem clue reg : Noun) :
    registerTemplateP pax tem clue reg = nock (C rtBat (C (C pax (C tem (C clue reg))) ana)) rtBat := by
  unfold registerTemplateP gateSlamCall
  simp [nock_exec, ana_rtArm, rtArm_eq]

/-- `has:ju` answers on a jug of sets. -/
theorem juHasF_sets_some {a b c : Noun} (h : JugSets a) : ∃ t, juHasF mugF b c a = some t := by
  obtain ⟨g, hg, hd⟩ : ∃ g, getF mugF b a = some g ∧ IsSet mugF (unUnit g) := by
    by_cases hx : ∃ s, Get a b s
    · obtain ⟨s, hs⟩ := hx
      exact ⟨_, getF_some h.1 hs, h.2 _ _ hs⟩
    · exact ⟨_, getF_none h.1 (fun v hv => hx ⟨v, hv⟩), IsMap.nil⟩
  obtain ⟨t, ht, -⟩ := hasInF_spec mugF (unUnit g) c hd
  exact ⟨t, by simp only [juHasF, juGetF, hg, Option.map_some, Option.bind_some, ht]⟩

set_option maxHeartbeats 2000000 in
/-- **The branch on `pax` keeps `core`**: it edits `root` or `batt` of the regs. -/
theorem rtTail_core {r1 co r3 ar nw out : Noun} (S : Noun) (hS : slot? 119 S = some (C r1 (C co (C r3 (C ar nw)))))
    (h : nock S rtTail = some out) :
    ∃ r1' r3' ar' nw', out = C r1' (C co (C r3' (C ar' nw'))) := by
  rw [rtTail_eq] at h
  simp only [nock_exec, Option.bind_eq_some_iff] at h
  obtain ⟨a, -, a3, hp, h⟩ := h
  rcases pick_eq_some hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp only [nock_exec, hS, Option.bind_eq_some_iff] at h
    obtain ⟨tst, -, nx, hp2, h⟩ := h
    rcases pick_eq_some hp2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp only [nock_exec, hS, Option.bind_eq_some_iff] at h
      obtain ⟨r, -, hr⟩ := h
      exact ⟨_, _, _, _, (Option.some.inj hr).symm⟩
    · simp [nock_exec] at h
  · simp only [nock_exec, hS, Option.bind_eq_some_iff] at h
    obtain ⟨r, -, hr⟩ := h
    exact ⟨_, _, _, _, (Option.some.inj hr).symm⟩

set_option maxHeartbeats 2000000 in
/-- **What the battery of `+register-template` does to `core`** (any head `B` of the subject):
on regs whose `core` is a jug of sets, the regs it answers have `core` kept or `put:ju` of
`pax` and some sock. -/
theorem rtBat_core (B pax tem clue r1 co r3 ar nw out : Noun) (hco : JugSets co)
    (h : nock (C B (C (C pax (C tem (C clue (C r1 (C co (C r3 (C ar nw))))))) ana)) rtBat = some out) :
    ∃ r1' co' r3' ar' nw', out = C r1' (C co' (C r3' (C ar' nw'))) ∧
      (co' = co ∨ ∃ t, juPutF mugF pax t co = some co') := by
  rw [rtBat_eq] at h
  cases tem with
  | atom a => simp [nock_exec] at h
  | cell tc td =>
  cases hN : nock (C B (C (C pax (C (C tc td) (C clue (C r1 (C co (C r3 (C ar nw))))))) ana)) rtNorm with
  | none => simp [nock_exec, hN] at h
  | some t =>
  obtain ⟨b, hb⟩ := juHasF_sets_some (b := pax) (c := t) hco
  have hhas := ju_has_gate layer2 juIn_layer2 pax t co b hb
  cases b with
  | true =>
    simp [nock_exec, hN, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob] at h
    exact ⟨_, _, _, _, _, h.symm, Or.inl rfl⟩
  | false =>
    obtain ⟨co', hco'⟩ := juPutF_sets_some (b := pax) (c := t) hco
    have hput := ju_put_gate layer2 juIn_layer2 pax t co co' hco'
    simp only [nock_exec, hN, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, Option.bind_eq_some_iff] at h
    obtain ⟨bt, -, tst, -, nx, hp, h⟩ := h
    rcases pick_eq_some hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp only [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput, Option.bind_eq_some_iff] at h
      obtain ⟨_, ⟨ix, -, hx⟩, h⟩ := h
      cases Option.some.inj hx
      obtain ⟨r1', r3', ar', nw', rfl⟩ := rtTail_core (r1 := r1) (co := co') (r3 := r3) (ar := ix)
        (nw := C (C pax (C t clue)) nw) _ (by simp [nock_exec]) h
      exact ⟨_, _, _, _, _, rfl, Or.inr ⟨t, hco'⟩⟩
    · simp [nock_exec] at h

/-- **What `+register-template` does to `core`**: on regs whose `core` is a jug of sets, the
regs it answers have `core` kept or `put:ju` of `pax` and some sock. -/
theorem registerTemplateP_core {pax tem clue r1 co r3 ar nw out : Noun} (hco : JugSets co)
    (h : registerTemplateP pax tem clue (C r1 (C co (C r3 (C ar nw)))) = some out) :
    ∃ r1' co' r3' ar' nw', out = C r1' (C co' (C r3' (C ar' nw'))) ∧
      (co' = co ∨ ∃ t, juPutF mugF pax t co = some co') := by
  rw [registerTemplateP_bat] at h
  exact rtBat_core _ _ _ _ _ _ _ _ _ _ hco h

/-! ## The invariant of the registrations -/

/-- The keys of a map are paths. -/
def PathKeys (a : Noun) : Prop := ∀ k v, Get a k v → PathN k

theorem pathKeys_nil : PathKeys (A 0) := fun _ _ h => absurd h Get_atom

/-- **The registrations' `core` is a jug of sets whose keys are paths**, on the regs noun
`[root core batt arms new]`.  (The predicate `RG` of `FastKeep` / `FastOK` at the regs noun:
`+register-fast` registers through `+register-template`.) -/
def RegCore (reg : Noun) : Prop :=
  ∃ r1 co r3 ar nw, reg = C r1 (C co (C r3 (C ar nw))) ∧ JugSets co ∧ PathKeys co

theorem regCore_bunt : RegCore regsBunt := ⟨_, _, _, _, _, rfl, jugSets_nil, pathKeys_nil⟩

/-- `put:ju` at a path keeps a jug of sets with path keys. -/
theorem pathKeys_put {co co' pax t : Noun} (h : JugSets co) (hk : PathKeys co) (hp : PathN pax)
    (e : juPutF mugF pax t co = some co') : JugSets co' ∧ PathKeys co' := by
  refine ⟨jugSets_put h e, fun k v hk' => ?_⟩
  obtain ⟨E, -, -, -, hg⟩ := juPutF_spec h.1 h.2 e
  rcases (hg k v).1 hk' with ⟨rfl, -⟩ | ⟨-, hk''⟩
  · exact hp
  · exact hk k v hk''

/-- **`+register-template` at a path keeps `RegCore`.** -/
theorem registerTemplateP_regCore {pax tem clue reg out : Noun} (hp : PathN pax) (hr : RegCore reg)
    (h : registerTemplateP pax tem clue reg = some out) : RegCore out := by
  obtain ⟨r1, co, r3, ar, nw, rfl, hs, hk⟩ := hr
  obtain ⟨r1', co', r3', ar', nw', rfl, e⟩ := registerTemplateP_core hs h
  rcases e with rfl | ⟨t, e⟩
  · exact ⟨_, _, _, _, _, rfl, hs, hk⟩
  · exact ⟨_, _, _, _, _, rfl, pathKeys_put hs hk hp e⟩

/-- **The roll of `%fast` keeps `RegCore`** on items the mold keeps. -/
theorem fastRollO_regCore : ∀ (l : List Noun) (reg out : Noun), (∀ x ∈ l, FastItemN x) → RegCore reg →
    fastRollO reg l = some out → RegCore out
  | [], reg, out, _, hr, h => by cases h; exact hr
  | x :: t, reg, out, hl, hr, h => by
    cases x with
    | atom a => simp [fastRollO] at h
    | cell pax tem =>
      simp only [fastRollO] at h
      obtain ⟨reg', h1, h2⟩ := Option.bind_eq_some_iff.1 h
      exact fastRollO_regCore t reg' out (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (registerTemplateP_regCore (hl (C pax tem) List.mem_cons_self).1 hr h1) h2

/-- The items of a list the mold keeps. -/
theorem listOf_mem {Q : Noun → Prop} : ∀ {n : Noun} {l : List Noun}, ListOf Q n → nounList? n = some l →
    ∀ x ∈ l, Q x
  | Noun.atom a, l, h, e => by
    simp only [ListOf] at h; subst h
    simp only [nounList?, Option.some.injEq] at e; subst e
    simp
  | Noun.cell y t, l, h, e => by
    simp only [nounList?] at e
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 e
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact listOf_mem h.2 hl' x hx

/-- **Open (P): the `+cole-match` shape lemma**: on a core that is a jug of sets with path keys,
the pill's `+cole-match` at `hot = ~` answers a crash, `~` or `[~ ring]` (its answer
`[~ [p.n.core axe]]` has a key of `core` and an atom `axe`). -/
def CmShape : Prop :=
  ∀ x sek co ar, JugSets co → PathKeys co → CmRing (coleMatchP x sek co ar (A 0))

/-- The regs `[root core batt arms ~]` of a jets noun. -/
theorem regCore_regOfP {r1 r2 r3 r4 j5 : Noun} (h : RegCore (regOfP (C r1 (C r2 (C r3 (C r4 j5)))))) :
    JugSets r2 ∧ PathKeys r2 := by
  obtain ⟨_, _, _, _, _, e, hs, hk⟩ := h
  simp only [regOfP_shape, Noun.cell.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  exact ⟨hs, hk⟩

/-- **The regs after the roll of `%fast`** keep `RegCore`: from `*regs` on `reset`, else from
the jets' regs. -/
theorem fastRegO_regCore {j p out : Noun} {rs : Bool} (hp : FastListN p) (hj : rs = false → RegCore (regOfP j))
    (h : fastRegO j rs p = some out) : RegCore out := by
  unfold fastRegO at h
  split at h
  · rename_i r1 r2 r3 ar _ _
    obtain ⟨l, hl⟩ := listOf_list hp
    rw [hl, Option.getD_some] at h
    refine fastRollO_regCore l _ out (listOf_mem hp hl) ?_ h
    cases rs with
    | true => exact regCore_bunt
    | false =>
      obtain ⟨hs, hk⟩ := regCore_regOfP (hj rfl)
      exact ⟨_, _, _, _, _, rfl, hs, hk⟩
  · cases h

end Compiler
end Formalization
