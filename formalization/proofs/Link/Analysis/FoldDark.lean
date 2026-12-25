import proofs.Link.Analysis.GitMi
import proofs.generated.Pill.Arms
import proofs.Nock.KernelRfl

/-!
# `+fold-dark`

```hoon
++  fold-dark
  |=  s=sock
  ^-  sock
  ?@  s  s
  ?@  cape.s  s
  ~+
  =/  l=sock  $(s [-.cape.s -.data.s])
  =/  r=sock  $(s [+.cape.s +.data.s])
  ?>  &(?=(^ l) ?=(^ r))
  ?:  &(?=(%| cape.l) ?=(%| cape.r))  |+~
  ?:  &(=(cape.l -.cape.s) =(cape.r +.cape.s))  s
  [[cape.l cape.r] data.l data.r]
```

against `foldDark` of `proofs/Sound/Analysis/Sock.lean`, on every sock and in every
context: the gate reads nothing from its context.  The `~+` is a hint, so the
link is the plain recursion on the cape.  The gate crashes where a cell of the
cape lies over an atom of the data (the `-.data.s` of the first recursion);
the `?>` never fails, because the gate returns a cell on a sock that is a cell.

The generated files name no noun of `+fold-dark` but its place in the arm table,
so its nouns are defined here, under the names a generated arm has, and tied to
the pill by the kernel: the arm `fold_dark.arm` is the arm `fold_dark.axis` of
`ana` (`fold_dark.arm_at`; the axis is `armtab.«s8/fold-dark».cax`), and its
battery is `fold_dark.battery`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel

set_option linter.unusedSimpArgs false

/-- `?@((slot x) & |)`: the loobean of "the noun at `x` is an atom". -/
def foldDarkAtom (x : Nat) : Noun := C (A 6) (C (C (A 3) (C (A 0) (A x))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))

/-- `&(p q)` of two tests: `?:(p ?:(q & |) |)`. -/
def foldDarkAnd (p q : Noun) : Noun :=
  C (A 6) (C p (C (C (A 6) (C q (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))

/-- A recursion of `+fold-dark`: the gate at `core`, slammed on `[(slot x) (slot y)]`. -/
def foldDarkRec (x y core : Nat) : Noun :=
  C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A x)) (C (A 0) (A y)))) (C (A 0) (A core)))))

/-- What `+fold-dark` makes of the two halves, on the subject `[r l gate]`:
the `?>`, then `|+~`, the sock itself or the cell of the halves. -/
def foldDarkJoin : Noun :=
  C (A 6) (C (foldDarkAnd (C (A 3) (C (A 0) (A 6))) (C (A 3) (C (A 0) (A 2))))
    (C (C (A 6) (C (foldDarkAnd (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12))))
          (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))))
        (C (C (A 1) (C (A 1) (A 0)))
          (C (A 6) (C (foldDarkAnd (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 120))))
              (C (A 5) (C (C (A 0) (A 4)) (C (A 0) (A 121)))))
            (C (C (A 0) (A 30))
              (C (C (C (A 0) (A 12)) (C (A 0) (A 4))) (C (C (A 0) (A 13)) (C (A 0) (A 5))))))))))
      (C (A 0) (A 0))))

/-- The part of `+fold-dark` under `~+`: the two recursions, pushed, then `foldDarkJoin`. -/
def foldDarkWalk : Noun :=
  C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0)))
    (C (A 8) (C (foldDarkRec 24 26 1) (C (A 8) (C (foldDarkRec 57 59 3) foldDarkJoin)))))

/-- The battery of the gate `+fold-dark`. -/
def fold_dark.battery : Noun :=
  C (A 6) (C (foldDarkAtom 6) (C (C (A 0) (A 6))
    (C (A 6) (C (foldDarkAtom 12) (C (C (A 0) (A 6)) foldDarkWalk)))))

/-- The arm `+fold-dark` of `ana`: the gate with the sample `[| ~]`. -/
def fold_dark.arm : Noun := C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) fold_dark.battery) (C (A 0) (A 1))))

/-- The axis of the arm `+fold-dark` in `ana`, from the arm table. -/
abbrev fold_dark.axis : Nat := armtab.«s8/fold-dark».cax

/-- The arm is the pill's: the arm `+fold-dark` of `ana`. -/
theorem fold_dark.arm_at : slot? fold_dark.axis ana = some fold_dark.arm := by kernel_rfl

@[nock_exec] theorem fold_dark_arm (c : Noun) :
    nock c fold_dark.arm = some (C fold_dark.battery (C (C (A 1) (A 0)) c)) := by
  unfold fold_dark.arm; simp only [nock_exec]

private theorem cape_no_iff (c : Cape) : A 1 = c.toNoun ↔ c = Cape.no := by
  cases c <;> simp [Cape.toNoun]

private theorem cape_no_comm (c : Cape) : Cape.no = c ↔ c = Cape.no := eq_comm

private theorem cape_eq_iff (a b : Cape) : a.toNoun = b.toNoun ↔ a = b :=
  ⟨SkaModel.Ana.Cape.toNoun_inj a b, fun h => h ▸ rfl⟩

/-- **`+fold-dark` on a sock that is a cell is `foldDarkGo`**, in every
context `ctx`, a crash where a cell of the cape lies over an atom: by the
recursion of `foldDarkGo`, the two recursive calls on the halves. -/
theorem fold_dark_go (ctx : Noun) : ∀ (c : Cape) (d : Noun),
    nock (C fold_dark.battery (C (C c.toNoun d) ctx)) fold_dark.battery
      = (foldDarkGo c d).map fun r => C r.1.toNoun r.2
  | Cape.yes, d => by
    nock_open fold_dark.battery; simp [nock_exec, foldDarkAtom, Cape.toNoun, foldDarkGo]
  | Cape.no, d => by
    nock_open fold_dark.battery; simp [nock_exec, foldDarkAtom, Cape.toNoun, foldDarkGo]
  | Cape.cell c1 c2, Noun.atom a => by
    nock_open fold_dark.battery
    simp [nock_exec, foldDarkAtom, foldDarkWalk, foldDarkRec, Cape.toNoun, foldDarkGo]
  | Cape.cell c1 c2, Noun.cell d1 d2 => by
    have e1 := fold_dark_go ctx c1 d1
    have e2 := fold_dark_go ctx c2 d2
    nock_open fold_dark.battery
    rcases h1 : foldDarkGo c1 d1 with _ | ⟨cl, dl⟩
    · rw [h1] at e1
      simp [nock_exec, foldDarkAtom, foldDarkWalk, foldDarkRec, Cape.toNoun, foldDarkGo, e1, h1]
    rcases h2 : foldDarkGo c2 d2 with _ | ⟨cr, dr⟩
    · rw [h1] at e1; rw [h2] at e2
      simp [nock_exec, foldDarkAtom, foldDarkWalk, foldDarkRec, Cape.toNoun, foldDarkGo, e1, e2, h1, h2]
    rw [h1] at e1; rw [h2] at e2
    simp only [Option.map_some] at e1 e2
    by_cases n1 : cl = Cape.no <;> by_cases n2 : cr = Cape.no <;>
      by_cases s1 : cl = c1 <;> by_cases s2 : cr = c2 <;>
      (try subst n1) <;> (try subst n2) <;> (try subst s1) <;> (try subst s2) <;>
      (try simp only [Cape.toNoun, foldDarkGo, cape_no_comm, Option.some.injEq, Prod.mk.injEq, true_and] at *) <;>
      (try subst_vars) <;>
      simp [nock_exec, foldDarkAtom, foldDarkAnd, foldDarkWalk, foldDarkRec, foldDarkJoin, Cape.toNoun,
        foldDarkGo, eqCode, cape_no_iff, cape_no_comm, cape_eq_iff, *]

/-- **The gate `+fold-dark`** slammed on a sock, in every context `ctx`: `foldDark`. -/
theorem fold_dark_gate (ctx : Noun) (s : Sock) :
    nock (C fold_dark.battery (C s.toNoun ctx)) fold_dark.battery = (foldDark s).map Sock.toNoun := by
  cases s with
  | void =>
    nock_open fold_dark.battery; simp [nock_exec, foldDarkAtom, Sock.toNoun, foldDark]
  | mk c d =>
    simp only [Sock.toNoun, foldDark, Option.map_map]
    rw [fold_dark_go]
    rfl

/-- The gate `+fold-dark` in the analysis core `ana`. -/
theorem fold_dark_pill (s : Sock) :
    nock (C fold_dark.battery (C s.toNoun ana)) fold_dark.battery = (foldDark s).map Sock.toNoun :=
  fold_dark_gate ana s

end Compiler
end Formalization
