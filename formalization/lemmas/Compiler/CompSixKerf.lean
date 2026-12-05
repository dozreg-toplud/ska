import lemmas.Compiler.CompRunSixNext
import lemmas.Compiler.CompLeapGate
import lemmas.Compiler.CompKernGen

/-!
# The test of `+kerf` in the case `%6`, and phase K

The test that sends a `%next` goal with forks or bonds to `+kerf` (phase K)
rather than to `+fork` (phase F) is

    ?|  &((whole q.nomm) (whole r.nomm))
        (this-only laz.goal)
        (lazy-big (soft-less laz.goal))
        (soft-fork laz.goal q.nomm r.nomm)
    ==

(`cr6TK` of `CompRunSixN.lean`).  Here:

* `+this-only` (`compK` arm `s6/this-only`, `thoBat`) on every lazy need is the
  model's `thisOnly` (`tho_all`).  Its battery is that of
  `+none-equivalent` (`neBat`) but for the first test,
  `?=(?(%this %none) -.ned.sure.laz)`, which reads only the head of the need;
  the two `+levy` gates are the nouns `neGF` and `neGB` of
  `CompClaGen.lean` (they call the gate's own core).  No departure.
* `+soft-fork` (door arm `221182`, `sfkBat`): with an empty `soft` it is `|`
  on every lazy need (`sfk_all`): each bond's test `(~(has by soft.gen) o.e)`
  fails (`crn_has`), so `?&` never reaches `+need-to-ordered` or `+sound`
  (`sfkSnd`), and the recursion into the bonds and forks gives `|`.  The
  model's `softFork noSoft` is `false` (`softFork_noSoft`).  No departure.
* `cr6tk_eq`: the test is the model's, `kerfTest`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-! ## `+this-only` -/

/-- The battery of `+this-only` (`compK` arm `s6/this-only`): the battery of
`+none-equivalent` with the first test `?=(?(%this %none) -.ned.sure.laz)`. -/
def thoBat : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 48)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 48))))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 3) (C (A 0) (A 25))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 50)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 51))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 102)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 103)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x2fbc) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)))) (C (A 0) (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)))))) (C (C (A 1) neGF) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x2fbc) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 59)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))))) (C (C (A 1) neGB) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))

def thoBunt : Noun :=
  (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0)))

def thoArm : Noun := C (A 8) (C (C (A 1) thoBunt) (C (C (A 1) thoBat) (C (A 0) (A 1))))

theorem tho_at : slot? armtab.«s6/this-only».cax compK = some thoArm := by kernel_rfl

theorem tho_arm (d : Noun) : nock d thoArm = some (C thoBat (C thoBunt d)) := by
  unfold thoArm; simp only [nock_exec]

theorem thisOnlyForks_all : ∀ f : List (Lazy.ForkE CSet),
    thisOnlyForks f = f.all fun e => thisOnly e.1.2 && thisOnly e.2.2
  | [] => rfl
  | ((oy, y), (on, n)) :: rest => by simp [thisOnlyForks, thisOnlyForks_all rest]

theorem thisOnlyBonds_all : ∀ b : List (Nat × Lazy CSet),
    thisOnlyBonds b = b.all fun e => thisOnly e.2
  | [] => rfl
  | (o, l) :: rest => by simp [thisOnlyBonds, thisOnlyBonds_all rest]

mutual
/-- **`+this-only` on every lazy need** (forks and bonds to any depth). -/
theorem tho_all : ∀ laz : Lazy CSet,
    nock (C thoBat (C laz.toNoun compK)) thoBat = some (loob (thisOnly laz))
  | Lazy.mk ⟨ned, lok⟩ fk bd => by
    have hL := compK_layer2
    have hLF := levy_gate_map forkE layer2 neGF (C (C (A 0) lzBunt) (C (A 0) lzBunt))
      (C thoBat (C (C (Sure.toNoun ⟨ned, lok⟩) (C (listN (fk.map forkE)) (listN (bd.map bondE)))) compK))
      (fun e => thisOnly e.1.2 && thisOnly e.2.2) fk
      (fun e he => tho_forks fk e he _)
    have hLB := levy_gate_map bondE layer2 neGB (C (A 0) lzBunt)
      (C thoBat (C (C (Sure.toNoun ⟨ned, lok⟩) (C (listN (fk.map forkE)) (listN (bd.map bondE)))) compK))
      (fun e => thisOnly e.2) bd
      (fun e he => tho_bonds bd e he _)
    unfold lzBunt at hLF hLB
    rw [lazy_toNoun_mk]
    simp only [thisOnly, ← thisOnlyForks_all, ← thisOnlyBonds_all] at hLF hLB ⊢
    cases ned with
    | pair p q =>
      obtain ⟨a, b, hp⟩ := cd_need_cell p
      conv => { lhs; arg 2; unfold thoBat }
      simp [nock_exec, Need.toNoun, Sure.toNoun, hp, eqCode, loob]
    | both r h t =>
      conv => { lhs; arg 2; unfold thoBat }
      simp [nock_exec, Need.toNoun, Sure.toNoun, eqCode_atom, Tag.both, loob]
    | none =>
      simp only [Sure.toNoun, Need.toNoun, Tag.none] at hLF hLB ⊢
      conv => { lhs; arg 2; unfold thoBat }
      rcases cs_small_cases lok with ⟨hsm, hl | hl⟩ | ⟨hsm, n, l, r, hl, hne⟩
      · rw [hl] at hLF hLB ⊢
        cases hb1 : thisOnlyForks fk <;> cases hb2 : thisOnlyBonds bd <;>
          simp [nock_exec, hL, levy_arm, levy.arm_at, hLF, hLB, hsm, loob, hb1, hb2]
      · rw [hl] at hLF hLB ⊢
        cases hb1 : thisOnlyForks fk <;> cases hb2 : thisOnlyBonds bd <;>
          simp [nock_exec, hL, levy_arm, levy.arm_at, hLF, hLB, hsm, loob, hb1, hb2]
      · rw [hl]
        rcases n with k | ⟨n1, n2⟩
        · by_cases hk : k = 1
          · subst hk
            rcases l with l | ⟨l1, l2⟩
            · by_cases hl0 : l = 0
              · subst hl0
                rcases r with r | ⟨r1, r2⟩
                · have hr0 : r ≠ 0 := fun e => hne ⟨rfl, rfl, by rw [e]⟩
                  simp [nock_exec, hsm, loob, eqCode_atom, Ne.symm hr0]
                · simp [nock_exec, hsm, loob, eqCode_atom, eqCode]
              · simp [nock_exec, hsm, loob, eqCode_atom, Ne.symm hl0]
            · simp [nock_exec, hsm, loob, eqCode_atom, eqCode]
          · simp [nock_exec, hsm, loob, eqCode_atom, Ne.symm hk]
        · simp [nock_exec, hsm, loob, eqCode_atom, eqCode]
    | this r0 =>
      simp only [Sure.toNoun, Need.toNoun, Tag.this] at hLF hLB ⊢
      conv => { lhs; arg 2; unfold thoBat }
      rcases cs_small_cases lok with ⟨hsm, hl | hl⟩ | ⟨hsm, n, l, r, hl, hne⟩
      · rw [hl] at hLF hLB ⊢
        cases hb1 : thisOnlyForks fk <;> cases hb2 : thisOnlyBonds bd <;>
          simp [nock_exec, hL, levy_arm, levy.arm_at, hLF, hLB, hsm, loob, hb1, hb2]
      · rw [hl] at hLF hLB ⊢
        cases hb1 : thisOnlyForks fk <;> cases hb2 : thisOnlyBonds bd <;>
          simp [nock_exec, hL, levy_arm, levy.arm_at, hLF, hLB, hsm, loob, hb1, hb2]
      · rw [hl]
        rcases n with k | ⟨n1, n2⟩
        · by_cases hk : k = 1
          · subst hk
            rcases l with l | ⟨l1, l2⟩
            · by_cases hl0 : l = 0
              · subst hl0
                rcases r with r | ⟨r1, r2⟩
                · have hr0 : r ≠ 0 := fun e => hne ⟨rfl, rfl, by rw [e]⟩
                  simp [nock_exec, hsm, loob, eqCode_atom, Ne.symm hr0]
                · simp [nock_exec, hsm, loob, eqCode_atom, eqCode]
              · simp [nock_exec, hsm, loob, eqCode_atom, Ne.symm hl0]
            · simp [nock_exec, hsm, loob, eqCode_atom, eqCode]
          · simp [nock_exec, hsm, loob, eqCode_atom, Ne.symm hk]
        · simp [nock_exec, hsm, loob, eqCode_atom, eqCode]

theorem tho_forks : ∀ (fk : List (Lazy.ForkE CSet)), ∀ e ∈ fk, ∀ L : Noun,
    nock (C neGF (C (forkE e) (C thoBat (C L compK)))) neGF
      = some (loob (thisOnly e.1.2 && thisOnly e.2.2))
  | [], e, he => absurd he List.not_mem_nil
  | ((oy, y), (on, n)) :: rest, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · intro L
      have hy := tho_all y
      have hn := tho_all n
      unfold neGF
      cases ey : thisOnly y <;> cases en : thisOnly n <;>
        simp [nock_exec, forkE, hy, hn, ey, en, loob]
    · exact tho_forks rest e he'

theorem tho_bonds : ∀ (bd : List (Nat × Lazy CSet)), ∀ e ∈ bd, ∀ L : Noun,
    nock (C neGB (C (bondE e) (C thoBat (C L compK)))) neGB = some (loob (thisOnly e.2))
  | [], e, he => absurd he List.not_mem_nil
  | (ob, l) :: rest, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · intro L
      have hl := tho_all l
      unfold neGB
      simp [nock_exec, bondE, hl]
    · exact tho_bonds rest e he'
end

/-! ## `+soft-fork` -/

/-- The `+need-to-ordered` and `+sound` part of the bond gate of `+soft-fork`:
`=/  ned  (need-to-ordered ned.sure.laz.e)  !&((sound q ned) (sound r ned))`.
It runs only when the block is a key of `soft`. -/
def sfkSnd : Noun :=
  (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A armtab.«s6/need-to-ordered».cax) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 116))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5556) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 506)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5556) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 507)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))

/-- The gate of the `+lien` over the bonds: `(~(has by soft.gen) o.e)` and
`sfkSnd`, or `^$(laz laz.e)`. -/
def sfkGB : Noun :=
  (C (A 6) (C (C (A 6) (C slHas (C sfkSnd (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 13))) (C (A 0) (A 7)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))

/-- The gate of the `+lien` over the forks: `|(^$(laz laz.y.e) ^$(laz laz.n.e))`. -/
def sfkGF : Noun :=
  (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 25))) (C (A 0) (A 7)))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 27))) (C (A 0) (A 7)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))

/-- The battery of `+soft-fork` (door arm `221182`). -/
def sfkBat : Noun :=
  (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x2fbde) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) lzBunt)) (C (C (A 1) sfkGB) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x2fbde) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 114)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) lzBunt) (C (A 0) lzBunt))) (C (C (A 1) sfkGF) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))

def sfkBunt : Noun :=
  (C lzBunt (C (C (A 0) (A 0)) (C (A 0) (A 0))))

def sfkArm : Noun := C (A 8) (C (C (A 1) sfkBunt) (C (C (A 1) sfkBat) (C (A 0) (A 1))))

theorem sfk_at : slot? 221182 comp.door = some sfkArm := by kernel_rfl

theorem sfk_arm (d : Noun) : nock d sfkArm = some (C sfkBat (C sfkBunt d)) := by
  unfold sfkArm; simp only [nock_exec]

/-- With an empty `soft`, the model's `+soft-fork` is `false`. -/
theorem softFork_noSoft (u : Need → Bool) : ∀ l : Lazy CSet, softFork Lazy.noSoft u l = false
  | Lazy.mk s f b => by
    simp only [softFork, softForkBonds_noSoft u b, softForkForks_noSoft u f, Bool.or_self]
where
  softForkBonds_noSoft (u : Need → Bool) : ∀ b : List (Nat × Lazy CSet), softForkBonds Lazy.noSoft u b = false
    | [] => rfl
    | (o, l) :: rest => by
      simp only [softForkBonds, Lazy.noSoft, Bool.false_and, Bool.false_or, softFork_noSoft u l,
        softForkBonds_noSoft u rest, Bool.or_self]
  softForkForks_noSoft (u : Need → Bool) : ∀ f : List (Lazy.ForkE CSet), softForkForks Lazy.noSoft u f = false
    | [] => rfl
    | ((oy, y), (on, n)) :: rest => by
      simp only [softForkForks, softFork_noSoft u y, softFork_noSoft u n, softForkForks_noSoft u rest,
        Bool.or_self]

/-- `+lien` over the nouns `E a` of a list, with a gate that says `p a` (`lien_gate` through a
predicate on the nouns; the form of `levy_gate_map`). -/
theorem lien_gate_map {α : Type} (E : α → Noun) (c bp bs bc : Noun) (p : α → Bool) (l : List α)
    (hf : ∀ a ∈ l, nock (C bp (C (E a) bc)) bp = some (loob (p a))) :
    nock (C lien.battery (C (C (listN (l.map E)) (C bp (C bs bc))) c)) lien.battery
      = some (loob (l.any p)) := by
  classical
  let p' : Noun → Bool := fun x => match l.find? (fun a => decide (E a = x)) with
    | some a => p a
    | none => false
  have hp : ∀ a ∈ l, p' (E a) = p a := by
    intro a ha
    have hfa := hf a ha
    cases e : l.find? (fun b => decide (E b = E a)) with
    | none =>
      exfalso
      have := List.find?_eq_none.1 e a ha
      simp at this
    | some b =>
      have hb := List.mem_of_find?_eq_some e
      have hbe : E b = E a := by simpa using List.find?_some e
      have hfb := hf b hb
      rw [hbe, hfa] at hfb
      have : p a = p b := by
        cases h1 : p a <;> cases h2 : p b <;> simp_all [loob]
      simp only [p', e, this]
  rw [lien_gate c bp bs bc p' (l.map E) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [hp a ha]; exact hf a ha)]
  congr 2
  rw [List.any_map]
  have hany : ∀ (t : List α), (∀ a ∈ t, p' (E a) = p a) → t.any (p' ∘ E) = t.any p := by
    intro t
    induction t with
    | nil => intro _; rfl
    | cons a t ih =>
      intro h
      simp only [List.any_cons, Function.comp_apply, h a (by simp), ih (fun b hb => h b (by simp [hb]))]
  exact hany l hp

/-- The model's `+soft-fork` over the bonds, as `any`. -/
theorem softForkBonds_any (sf : Nat → Bool) (uns : Need → Bool) : ∀ bd : List (Nat × Lazy CSet),
    softForkBonds sf uns bd = bd.any fun e => (sf e.1 && uns e.2.sure.ned) || softFork sf uns e.2
  | [] => by simp [softForkBonds]
  | (o, l) :: rest => by simp only [softForkBonds, List.any_cons, softForkBonds_any sf uns rest]

/-- The model's `+soft-fork` over the forks, as `any`. -/
theorem softForkForks_any (sf : Nat → Bool) (uns : Need → Bool) : ∀ fk : List (Lazy.ForkE CSet),
    softForkForks sf uns fk = fk.any fun e => softFork sf uns e.1.2 || softFork sf uns e.2.2
  | [] => by simp [softForkForks]
  | ((oy, y), (on, n)) :: rest => by simp only [softForkForks, List.any_cons, softForkForks_any sf uns rest]

section
variable (hc : CompIn ctx) (x : GenRest) (G0 : Gen (TreapMap mugF)) (sf : Nat → Bool)
  (hhas : ∀ o, nock (C by.has.battery (C (A o) (C by.battery (C x.soft layer2)))) by.has.battery = some (loob (sf o)))
  (uns : Need → Bool) (qn rn : Noun)
  (hsnd : ∀ (e : Nat × Lazy CSet) (Lz : Noun), sf e.1 = true →
    nock (C sfkGB (C (C (A e.1) e.2.toNoun) (C sfkBat (C (C Lz (C qn rn)) (C comp.door (C (genNoun G0 x) ctx))))))
      sfkSnd = some (loob (uns e.2.sure.ned)))
include hc hhas hsnd

mutual
/-- **`+soft-fork` at ANY answer `sf` of `(~(has by soft.gen) o)` and any answer `uns` of its
`!&((sound q ned) (sound r ned))`** (track K41: it was at an empty `soft`, where the model is `|`,
`sfk_all`, now the instance `sf := Lazy.noSoft`): the model's `softFork sf uns`, on every lazy need
(forks and bonds to any depth).  `hsnd` is the link of `sfkSnd` (`+need-to-ordered`, then `+sound`
of `q` and of `r`) at a bond whose block is a key of `soft`: the gate runs it nowhere else. -/
theorem sfk_gate : ∀ (laz : Lazy CSet),
    nock (C sfkBat (C (C laz.toNoun (C qn rn)) (C comp.door (C (genNoun G0 x) ctx)))) sfkBat
      = some (loob (softFork sf uns laz))
  | Lazy.mk s fk bd => by
    rw [lazy_toNoun_mk]
    have hB := lien_gate_map bondE layer2 sfkGB (C (A 0) lzBunt)
      (C sfkBat (C (C (C s.toNoun (C (listN (fk.map forkE)) (listN (bd.map bondE)))) (C qn rn))
        (C comp.door (C (genNoun G0 x) ctx))))
      (fun e => (sf e.1 && uns e.2.sure.ned) || softFork sf uns e.2) bd (fun e he => sfk_bonds bd e he _)
    have hF := lien_gate_map forkE layer2 sfkGF (C (C (A 0) lzBunt) (C (A 0) lzBunt))
      (C sfkBat (C (C (C s.toNoun (C (listN (fk.map forkE)) (listN (bd.map bondE)))) (C qn rn))
        (C comp.door (C (genNoun G0 x) ctx))))
      (fun e => softFork sf uns e.1.2 || softFork sf uns e.2.2) fk (fun e he => sfk_forks fk e he _)
    rw [← softForkBonds_any] at hB
    rw [← softForkForks_any] at hF
    simp only [softFork]
    generalize softForkBonds sf uns bd = tb at hB ⊢
    generalize softForkForks sf uns fk = tf at hF ⊢
    conv => { lhs; arg 2; unfold sfkBat }
    cases tb <;> cases tf <;> simp [nock_exec, hc, lien.arm_at, lien_arm, hB, hF, loob]

theorem sfk_bonds : ∀ (bd : List (Nat × Lazy CSet)), ∀ e ∈ bd, ∀ (Lz : Noun),
    nock (C sfkGB (C (bondE e) (C sfkBat (C (C Lz (C qn rn)) (C comp.door (C (genNoun G0 x) ctx)))))) sfkGB
      = some (loob ((sf e.1 && uns e.2.sure.ned) || softFork sf uns e.2))
  | [], e, he => absurd he List.not_mem_nil
  | (ob, l) :: rest, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · intro Lz
      have ihl := sfk_gate l
      have hh := hhas ob
      have hs := hsnd (ob, l) Lz
      simp only [genNoun] at ihl hs
      generalize softFork sf uns l = tl at ihl ⊢
      conv => { lhs; arg 2; unfold sfkGB }
      rcases eso : sf ob with _ | _
      · rw [eso] at hh
        cases tl <;>
          simp [nock_exec, bondE, slHas, ihl, hc, by_arm, by.arm_at, by.has.arm_at, has_arm, hh, genNoun, loob]
      · rw [eso] at hh
        have hs' := hs eso
        generalize uns l.sure.ned = tu at hs' ⊢
        cases tu <;> cases tl <;>
          simp [nock_exec, bondE, slHas, ihl, hc, by_arm, by.arm_at, by.has.arm_at, has_arm, hh, hs', genNoun, loob]
    · exact sfk_bonds rest e he'

theorem sfk_forks : ∀ (fk : List (Lazy.ForkE CSet)), ∀ e ∈ fk, ∀ (Lz : Noun),
    nock (C sfkGF (C (forkE e) (C sfkBat (C (C Lz (C qn rn)) (C comp.door (C (genNoun G0 x) ctx)))))) sfkGF
      = some (loob (softFork sf uns e.1.2 || softFork sf uns e.2.2))
  | [], e, he => absurd he List.not_mem_nil
  | ((oy, y), (on, n)) :: rest, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · intro Lz
      have ihy := sfk_gate y
      have ihn := sfk_gate n
      generalize softFork sf uns y = ty at ihy ⊢
      generalize softFork sf uns n = tn at ihn ⊢
      unfold sfkGF
      cases ty <;> cases tn <;> simp [nock_exec, forkE, ihy, ihn, loob]
    · exact sfk_forks rest e he'
end

end

/-- **`+soft-fork` with an empty `soft`** is `|` on every lazy need (forks and bonds to any
depth), whatever `q` and `r`: the instance of `sfk_gate` at `Lazy.noSoft` (statement unchanged). -/
theorem sfk_all (hc : CompIn ctx) (x : GenRest) (hx : x.NoSoft) (G0 : Gen (TreapMap mugF)) (laz : Lazy CSet)
    (qn rn : Noun) :
    nock (C sfkBat (C (C laz.toNoun (C qn rn)) (C comp.door (C (genNoun G0 x) ctx)))) sfkBat = some (A 1) := by
  have h := sfk_gate hc x G0 Lazy.noSoft (fun o => crn_has x o (hx o)) (fun _ => false) qn rn
    (fun e Lz he => by simp [Lazy.noSoft] at he) laz
  rw [softFork_noSoft] at h
  exact h

/-! ## The test of `+kerf` -/

/-- The model's test of `+kerf` in `sixNextLC` (with an empty `soft`). -/
noncomputable def kerfTest (q r : Nomm) (laz : Lazy CSet) : Bool :=
  (whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess Lazy.noSoft laz) ||
    softFork Lazy.noSoft (fun _ => false) laz

/-- `ana` is at axis `63` of the context. -/
theorem ctx_ana (h7 : slot? 7 ctx = some compK) : slot? 63 ctx = some ana := by
  have := slot_spine (by omega) (by omega) (show slot? 7 ctx = slot? 1 compK from h7) 3
  simp only [show 2 ^ 3 * (7 + 1) - 1 = 63 from rfl, show 2 ^ 3 * (1 + 1) - 1 = 15 from rfl] at this
  rw [this]; rfl

/-- **The test of `+kerf`** (`cr6TK`) on the subject of the case `%6` with `lep` pushed, under a
`%next` goal, AT ANY ANSWER `sf` of `(~(has by soft.gen) o)` and any answer `uns` of the
`!&((sound q ned) (sound r ned))` of `+soft-fork` (track K41: it was at an empty `soft`,
`cr6tk_eq`, now the instance): the test of the model `sixNextLCS`, `+whole` of both branches
(`wh_gate`), `+this-only` (`tho_all`), `+lazy-big` of `+soft-less` (`lg_gate`, `sl_all`),
`+soft-fork` (`sfk_gate`). -/
theorem cr6tk_gate (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (g : Gen (TreapMap mugF)) (sf : Nat → Bool)
    (hhas : ∀ o, nock (C by.has.battery (C (A o) (C by.battery (C x.soft layer2)))) by.has.battery = some (loob (sf o)))
    (uns : Need → Bool)
    (hsnd : ∀ (e : Nat × Lazy CSet) (Lz : Noun), sf e.1 = true →
      nock (C sfkGB (C (C (A e.1) e.2.toNoun) (C sfkBat (C (C Lz (C q.toNoun r.toNoun))
        (C comp.door (C (genNoun g x) ctx)))))) sfkSnd = some (loob (uns e.2.sure.ned)))
    (mono sup LEP : Noun) :
    nock (C LEP (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx))) cr6TK
      = some (loob ((whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess sf laz) ||
          softFork sf uns laz)) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h63 := ctx_ana h7
  have hwq := wh_gate ana q
  have hwr := wh_gate ana r
  have htho := tho_all laz
  have hsl := sl_all hc x sf hhas g laz
  have hlg := lg_gate (Lazy.softLess sf laz)
  have hsf := sfk_gate hc x g sf hhas uns q.toNoun r.toNoun hsnd laz
  have hD1 := sl_at
  have hD2 := sfk_at
  have hD0 := wh_at
  have hDt := tho_at
  simp only [crSubj, compCore] at hsl hsf ⊢
  generalize softFork sf uns laz = tf at hsf ⊢
  generalize comp.door = Dr at hsl hsf hD1 hD2 ⊢
  unfold cr6TK
  cases ewq : whole q <;> cases ewr : whole r <;> cases et : thisOnly laz <;>
    cases eb : Lazy.lazyBig (Lazy.softLess sf laz) <;> cases tf <;>
    simp [nock_exec, Nomm.toNoun, CGoalL.toNoun, h7, h63, hD0, wh_arm, hwq, hwr, hDt, tho_arm, htho, lg_at,
      lg_arm, hlg, hD1, sl_arm, hsl, hD2, sfk_arm, hsf, loob, ewq, ewr, et, eb]

/-- **The test of `+kerf` at an empty `soft`** is the model's `kerfTest`: the instance of
`cr6tk_gate` at `Lazy.noSoft` (statement unchanged). -/
theorem cr6tk_eq (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF)) (mono sup LEP : Noun) :
    nock (C LEP (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx))) cr6TK = some (loob (kerfTest q r laz)) :=
  cr6tk_gate h7 p q r laz th region x g Lazy.noSoft (hhas_noSoft hx) (fun _ => false)
    (fun e Lz he => by simp [Lazy.noSoft] at he) mono sup LEP

/-! ## Phase K: `+kerf`, then the case again on a fork-free goal -/

/-- What `+kerf` returns: the new block is the label counter, the register
is fresh and below the counter after it, the mode is kept. -/
theorem kerf_inv {laz : Lazy CSet} {th : Jmp} {g g' : Gen (TreapMap mugF)} {out pro : Nat}
    (h : kerf ⟨laz, th⟩ g = some ((out, pro), g')) :
    out = g.bo ∧ g.re ≤ pro ∧ pro < g'.re ∧ g.bo < g'.bo ∧ g'.drop = g.drop := by
  unfold kerf at h
  obtain ⟨o, g1, h1, h⟩ := bind_some h
  rw [emit_apply] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨r, g2, h2, h⟩ := bind_some h
  rw [pure_apply] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨er, lr⟩ := kern_reg h2
  obtain ⟨-, kb, kd⟩ := (km_kern (Map := TreapMap mugF) (S := CSet) _ _).keep _ _ _ h2
  simp only [emitted_bo, emitted_re, emitted_drop] at er lr kb kd
  exact ⟨rfl, er ▸ Nat.le_refl _, er ▸ lr, by omega, kd⟩

/-- The goal of phase K after `+kerf` meets `GInv`. -/
theorem ginv_kerf {laz : Lazy CSet} {th : Jmp} {g g' : Gen (TreapMap mugF)} {out pro : Nat}
    (h : kerf ⟨laz, th⟩ g = some ((out, pro), g')) (hd : g.drop = false) :
    GInv g' (CGoalL.next (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) := by
  obtain ⟨-, -, hp, -, kd⟩ := kerf_inv h
  refine ginv_ofSure (fun y hy => ?_) (fun y hy => ?_) trivial (kd.trans hd)
  · exact absurd hy (HoonSet.mem_empty y)
  · simp only [NMem] at hy; omega

/-- The model of `%6` under a `%next` goal whose `+leap` is `~`, whose need
with the bunt sure is not `+none-equivalent` and whose `+kerf` test holds:
`+kerf`, then the case on the goal `[%next [[%this pro] ~] ~ ~] ~ out]`. -/
theorem runLC_n6_k (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (hlp : leap laz q r = some Option.none)
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false) (hkt : kerfTest q r laz = true) :
    (runLC env msup (Nomm.n6 p q r) (CGoalL.next laz th) region : CM (TreapMap mugF) (NextL CSet))
      = (do
          let (out, pro) ← kerf ⟨laz, th⟩
          runLC env msup (Nomm.n6 p q r)
            (CGoalL.next (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) region) := by
  show sixNextLC env.cod _ _ _ p q r 3 laz th region = _
  unfold kerfTest at hkt
  rw [sixNextLC.eq_2]
  simp only [hlp, hne, Bool.not_false, if_true, hkt]
  congr 1
  funext v
  obtain ⟨out, pro⟩ := v
  have e : ∀ L J, (runLC env msup (Nomm.n6 p q r) (CGoalL.next L J) region : CM (TreapMap mugF) (NextL CSet))
      = sixNextLC env.cod (runLC env msup p) (runLC env msup q) (runLC env msup r) p q r 3 L J region :=
    fun _ _ => rfl
  rw [e]
  simp only [Lazy.ofSure, sixNextLC_fork_free]

/-- The noun of the goal of phase K after `+kerf`. -/
theorem goalK_noun (pro out : Nat) :
    (CGoalL.next (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)) (jmp0 out) : CGoalL CSet).toNoun
      = C (A 0x7478656e) (C (C (C (C (A 0x73696874) (A pro)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A out))) := by
  rw [next_jmp0_noun, Lazy.toNoun_ofSure]
  simp [lazyNoun, Sure.toNoun, Need.toNoun, Tag.this, HoonSet.toNoun_empty]

/-- **Phase K** (`cr6K0`, `cr6K1`): `+kerf` of the goal (`comp_kerf_all`),
the state put back, then `$` again on the goal `[%next (lazy-from-need
this+pro) ~ out]`, given the link of that run. -/
theorem cr6k_eq (h7 : slot? 7 ctx = some compK) (env : CallEnv) (msup : Option Nomm) (p q r : Nomm)
    (laz : Lazy CSet) (th : Jmp) (region : List Nat) (x : GenRest) (g : Gen (TreapMap mugF))
    (mono sup LEP : Noun) (hP : WalkP (mdP x) g.bo laz)
    (hK : ∀ out pro g', kerf ⟨laz, th⟩ g = some ((out, pro), g') →
      nock (crSubj mono (Nomm.n6 p q r).toNoun
        (CGoalL.next (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)) (jmp0 out)).toNoun
          (listNoun A region) sup
        (compCore g' x ctx)) crDol
      = (runLC (S := CSet) env msup (Nomm.n6 p q r)
          (CGoalL.next (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) region g').map
          fun p => C p.1.goal.toNoun (genNoun p.2 x)) :
    nock (C LEP (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx))) cr6K0
      = ((do
          let (out, pro) ← kerf ⟨laz, th⟩
          runLC env msup (Nomm.n6 p q r)
            (CGoalL.next (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) region :
            CM (TreapMap mugF) (NextL CSet)) g).map
          fun p => C p.1.goal.toNoun (genNoun p.2 x) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  have hkf := comp_kerf_all hc hl hm x g ⟨laz, th⟩ hP
  have hD := comp_kerf_at
  simp only [compCore] at hkf
  rw [bind_apply]
  cases ek : kerf ⟨laz, th⟩ g with
  | none =>
    rw [ek] at hkf
    simp only [Option.bind_none, Option.map_none]
    simp only [crSubj, compCore, CGoalL.toNoun] at hkf ⊢
    generalize comp.door = Dr at hD hkf ⊢
    unfold cr6K0
    simp [nock_exec, hD, comp_kerf_arm, hkf]
  | some v =>
    obtain ⟨⟨out, pro⟩, g'⟩ := v
    rw [ek] at hkf
    have hr := hK out pro g' ek
    rw [goalK_noun] at hr
    simp only [Option.bind_some, Option.map_some] at hkf ⊢
    simp only [crSubj, compCore, CGoalL.toNoun] at hkf hr ⊢
    generalize comp.door = Dr at hD hkf hr ⊢
    unfold cr6K0 cr6K1
    simp [nock_exec, hD, comp_kerf_arm, hkf, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, cr_bat_dol, hr]

/-- **The head of `%6` on the way to phase K**: `lep` is `~` (given the
Nock of `+leap`), `?^  lep` fails, `+none-equivalent` of the need with the
bunt sure is `|`, and the test of `+kerf` holds (`cr6tk_eq`): `cr6K0` runs
with `lep` pushed. -/
theorem cr6k_head (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (hx : x.NoSoft) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (hLp : nock (C lp6Bat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore g x ctx))) lp6Bat = some (A 0))
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false) (hkt : kerfTest q r laz = true) :
    nock (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx)) crDol
      = nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
          (compCore g x ctx))) cr6K0 := by
  have hD := lp6_at
  have htk := cr6tk_eq h7 p q r laz th region x hx g mono sup (A 0)
  rw [hkt] at htk
  obtain ⟨s, fk, bd⟩ := laz
  have hn := ne_all (Lazy.mk Sure.bunt fk bd)
  simp only [Lazy.fork, Lazy.bond] at hne
  rw [hne] at hn
  simp only [CGoalL.toNoun, lazy_toNoun_mk] at hn hLp htk ⊢
  simp only [Sure.toNoun, Sure.bunt, Need.toNoun, Tag.none, HoonSet.toNoun_empty] at hn
  rw [Nomm.toNoun, cr_disp_n6, cr6_eq]
  simp only [crSubj, compCore, Nomm.toNoun] at hLp htk ⊢
  generalize comp.door = Dr at hD hLp htk ⊢
  generalize s.toNoun = SN at hLp htk ⊢
  unfold cr6Head cr6NoLep cr6Lep cr6T2 cr6KF
  simp [nock_exec, hD, lp6_arm, hLp, h7, compK_ne, ne_arm, hn, htk, loob]

/-- **The case `%6` of `+run` in phase K**: under a `%next` goal with
`GInv` whose `+leap` is `~` (`hlp`, in the model; the Nock of `+leap` is the
model's by `lp6_leap_none`, for `q` and `r` with no axis `0`, `hq`, `hr`),
whose need with the bunt sure is not `+none-equivalent` and whose `+kerf`
test holds, given the parts (`SixParts`, the branches in the regions
`rid :: region`): `+kerf`, then phase S on the fork-free goal
(`comp_run_n6_nf`). -/
theorem comp_run_n6_k (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (P : SixParts env msup ctx p region) (Q : ∀ rid, SixParts env msup ctx q (rid :: region))
    (R : ∀ rid, SixParts env msup ctx r (rid :: region))
    (laz : Lazy CSet) (th : Jmp) (g : Gen (TreapMap mugF)) (hinv : GInv g (CGoalL.next laz th))
    (hlp : leap laz q r = some Option.none) (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false)
    (hkt : kerfTest q r laz = true) :
    CompRunAtR (runLC env msup) ctx (Nomm.n6 p q r) (CGoalL.next laz th) region g := by
  intro x mono sup hx
  have hd := ginv_drop hinv
  have hl : LAll CrLok laz := lall_mono (fun _ h => h.1) hinv.1.1
  rw [cr6k_head h7 p q r laz th region x hx g mono sup (lp6_leap_none h7 hl hq hr g hlp x hx) hne hkt,
    runLC_n6_k env msup p q r laz th region hlp hne hkt]
  exact cr6k_eq h7 env msup p q r laz th region x g mono sup (A 0) (walk_mdP hx _ hl)
    (fun out pro g' ek => comp_run_n6_nf h7 hcode env msup p q r region P Q R ⟨Need.this pro, HoonSet.empty⟩
      (jmp0 out) g' (ginv_kerf ek hd) x mono sup hx)

/-- **What `%6` returns in phase K**: `GRes`, given what the runs of the
parts return (`res_n6_nf` after `+kerf`; the register of `+kerf` is fresh). -/
theorem res_n6_k {env : CallEnv} {msup : Option Nomm} {p q r : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ∀ rid, ResFor env msup q (rid :: region))
    (ihr : ∀ rid, ResFor env msup r (rid :: region))
    (laz : Lazy CSet) (th : Jmp) (g g' : Gen (TreapMap mugF)) (nex : NextL CSet)
    (hi : GInv g (CGoalL.next laz th)) (hlp : leap laz q r = some Option.none)
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false)
    (hkt : kerfTest q r laz = true)
    (h : runLC env msup (Nomm.n6 p q r) (CGoalL.next laz th) region g = some (nex, g')) :
    GRes g (CGoalL.next laz th) g' nex := by
  rw [runLC_n6_k env msup p q r laz th region hlp hne hkt] at h
  obtain ⟨⟨out, pro⟩, g1, ek, h⟩ := bind_some h
  obtain ⟨-, hrp, hp, hb, -⟩ := kerf_inv ek
  obtain ⟨r1, b1, gi, fr⟩ := res_n6_nf ihp ihq ihr ⟨Need.this pro, HoonSet.empty⟩ (jmp0 out) g1 g' nex
    (ginv_kerf ek (ginv_drop hi)) h
  refine ⟨by omega, by omega, gi, fun y hy => Or.inl ?_⟩
  rcases fr y hy with e | e
  · omega
  · change y ∈ lregs (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)) at e
    rw [show (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet) = lazyReg pro from rfl, lregs_reg pro] at e
    have ey : y = pro := by simpa using e
    omega

end Compiler
end Formalization
#check @Formalization.Compiler.lien_gate_map
#check @Formalization.Compiler.softForkBonds_any
#check @Formalization.Compiler.softForkForks_any
#check @Formalization.Compiler.sfk_gate
#check @Formalization.Compiler.sfk_all
#print axioms Formalization.Compiler.sfk_gate
#print axioms Formalization.Compiler.sfk_all
#check @Formalization.Compiler.cr6tk_gate
#check @Formalization.Compiler.cr6tk_eq
#print axioms Formalization.Compiler.cr6tk_gate
