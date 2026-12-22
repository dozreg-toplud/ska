import lemmas.Opt.OptInOK
import lemmas.Fin.FinGapC

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The distance (OPT) of the assembly, reduced to one straight (track OPT, run one)

`Assembly.Gap.contract` is `Sound lib pk InvC` (`lemmas/Ska/Contract.lean`): the contract PER CODE, against every
oracle, at every gate, at related traces.  Track FIN's `QRet.OptStep lib A Inv` (`lemmas/Fin/FinGapC.lean`) is the
part of it that `+optimize` owes: the two code clauses of `Sound` at the poke that hands out the cache entry
(`pokeSF A some`) give them at the poke that hands out `optArm passesH` of it.

`Opt.Keeps c c'` is already in the form the contract needs: it speaks of THE SAME executor
(`execEntry lib O st c args t gul`, `lemmas/Ska/Interp.lean`), of every type of oracle states, every oracle, gate,
state, list of values and trace, and it gives EQUALITY of the two results (tone, trace content and state together), so
both directions at once and nothing to relate.  Its one hypothesis per run is `EntryOK lib O c gul st vals t` of the
code before.  So:

* `EntryAll lib c args`: `EntryOK` of `c` at `args` against every oracle, gate, state and trace.
* `contractFwdAt_keeps`, `contractBwd_keeps`, `slackContract_keeps`: `Keeps c c'` and `EntryAll` at the arguments
  carry the two halves of the contract and the bell contract (at any slack) from `c` to `c'`.
* `contractFwdAt_needs`, `contractBwd_needs`, `slackContract_needs`: a contract against the needs `N` is a
  contract against any `N' ≥ N`.
* **`StraightOK lib c`**: what `+optimize` owes AT ONE STRAIGHT: `optArm passesH` returns on it, what it returns
  `Keeps` it, and `EntryOK` holds of it against every oracle on at least `c.nargs` values.
* **`optStep_of_straight`**: `OptStep lib A Inv` from `StraightOK` of every straight the two pokes take from the
  cache (`OptAt`), and `PokeSteps` of the poke with `optArm passesH` (to know that the state after a poke has `Inv`:
  the needs are read off the poke at that state).

The needs: `needOf` is read off the poke, and the poke with `optArm passesH` answers a `%dire` wherever the poke
with `some` does (`StraightOK.ret`) with the same need (`Keeps`), so `needOf (pokeSF A some) st ≤
needOf (pokeSF A (optArm passesH)) st` at a state with `Inv` (`needOf_some_le`), which is the direction the contract
needs.

WHAT IS LEFT of `StraightOK` at a cache entry `c` (owners in the report of the track):
`ret` and `keeps` follow from `Total.OptOK c` (the invariant of the totality track holds it of every entry of both
caches) and the bracket of the trace hints (`optOK_keeps`; the plain bracket `Bracketed` is false at the join of a
deferred `%mean` of `+soft-emit`, so the clause to supply is the weaker one, not yet in this tree); `entry` is static
(`DefFirst`, `ReadsIn`, a poison certificate and a cell annotation of the blocks: the old `entryOK_ofK`, not yet
carried to this head).  `fit` (`c.nargs` is at most the number of values the contract enters the code with) is a
fact of the straight and its need.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake

section Gen
variable {Map : Type → Type} [HoonMap Map]

/-- **`EntryOK` against every oracle**: on the values `args`, at every type of oracle states, oracle, gate, state
and trace. -/
def EntryAll (lib : Lib) (c : Straight Map) (args : List Noun) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (gul : Noun) (st : σ) (t : Trace), EntryOK lib O c gul st args t

/-- **`Keeps` carries the forward half of the contract.** -/
theorem contractFwdAt_keeps {lib : Lib} {N : Needs} {k : Nat} {s f : Noun} {args : List Noun} {c c' : Straight Map}
    (hk : Keeps c c') (hE : EntryAll lib c args) (h : ContractFwdAt lib N k s f args c) :
    ContractFwdAt lib N k s f args c' := by
  intro σ Inv ν O n gul ti tm r hN hS hF hm st hst htr
  obtain ⟨ton, st', he, ht⟩ := h σ Inv ν O n gul ti tm r hN hS hF hm st hst htr
  exact ⟨ton, st', by rw [(hk.2.2.2 lib σ O gul st args ti (hE σ O gul st ti)).1]; exact he, ht⟩

/-- **`Keeps` carries the backward half of the contract.** -/
theorem contractBwd_keeps {lib : Lib} {N : Needs} {s f : Noun} {args : List Noun} {c c' : Straight Map}
    (hk : Keeps c c') (hE : EntryAll lib c args) (h : ContractBwd lib N s f args c) :
    ContractBwd lib N s f args c' := by
  intro σ Inv ν O gul ti tm hN hS hB st ton st' hst htr he
  rw [(hk.2.2.2 lib σ O gul st args ti (hE σ O gul st ti)).1] at he
  exact h σ Inv ν O gul ti tm hN hS hB st ton st' hst htr he

/-- **`Keeps` carries the bell contract**, at any slack: the need is kept, so the code is entered with the same
values. -/
theorem slackContract_keeps {lib : Lib} {N : Needs} {k : Nat} {b : Bell} {mono : Bool} {c c' : Straight Map}
    (hk : Keeps c c')
    (hE : ∀ s args, Fits b.less s → (if mono then some [s] else split c.need s) = some args → EntryAll lib c args)
    (h : SlackContract lib N k b mono c) : SlackContract lib N k b mono c' := by
  intro s hs args ha
  rw [hk.1] at ha
  exact ⟨contractFwdAt_keeps hk (hE s args hs ha) (h s hs args ha).1,
    contractBwd_keeps hk (hE s args hs ha) (h s hs args ha).2⟩

/-- A forward contract against `N` is one against any `N' ≥ N`. -/
theorem contractFwdAt_needs {lib : Lib} {N N' : Needs} {k : Nat} {s f : Noun} {args : List Noun} {c : Straight Map}
    (hN : N ≤ N') (h : ContractFwdAt lib N k s f args c) : ContractFwdAt lib N' k s f args c :=
  fun σ Inv ν O n gul ti tm r hN' => h σ Inv ν O n gul ti tm r fun st hst => Needs.le_trans hN (hN' st hst)

/-- A backward contract against `N` is one against any `N' ≥ N`. -/
theorem contractBwd_needs {lib : Lib} {N N' : Needs} {s f : Noun} {args : List Noun} {c : Straight Map}
    (hN : N ≤ N') (h : ContractBwd lib N s f args c) : ContractBwd lib N' s f args c :=
  fun σ Inv ν O gul ti tm hN' => h σ Inv ν O gul ti tm fun st hst => Needs.le_trans hN (hN' st hst)

/-- A bell contract against `N` is one against any `N' ≥ N`. -/
theorem slackContract_needs {lib : Lib} {N N' : Needs} {k : Nat} {b : Bell} {mono : Bool} {c : Straight Map}
    (hN : N ≤ N') (h : SlackContract lib N k b mono c) : SlackContract lib N' k b mono c :=
  fun s hs args ha => ⟨contractFwdAt_needs hN (h s hs args ha).1, contractBwd_needs hN (h s hs args ha).2⟩

end Gen

/-- **What `+optimize` owes at one straight**: the arm of the poke model returns on it, what it returns keeps it,
and the straight has `EntryOK` against every oracle on at least `nargs` values. -/
structure StraightOK (lib : Lib) (c : Straight TM) : Prop where
  ret : ∃ c', optArm passesH c = some c'
  keeps : ∀ c', optArm passesH c = some c' → Keeps c c'
  entry : ∀ args, c.nargs ≤ args.length → EntryAll lib c args

section Poke
variable {M : Type → Type → Type} [Treap M] {J H CR : Type}

/-- A compile step with a fuelled `+optimize` is the step with none, then the `+optimize`. -/
theorem compileStepF_split {A : Arms M TM J H CR} {opt : Straight TM → Option (Straight TM)}
    {st st' : CSt M TM J H CR} {b : Bell} {mono : Bool} {c' : Straight TM}
    (h : compileStepF A opt st b mono = some (c', st')) :
    ∃ c, compileStepF A some st b mono = some (c, st') ∧ opt c = some c' := by
  unfold compileStepF at h ⊢
  cases hs : A.sccOf b st.long st.cache.sccs with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs] at h
    simp only [Option.bind_some] at h ⊢
    cases hp : (if mono = true then compiledMono A _ b r.1 else compiledNary A _ b r.1) with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      simp only [Option.bind_some] at h ⊢
      cases ho : opt p.1 with
      | none => rw [ho] at h; cases h
      | some s =>
        rw [ho] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨p.1, rfl, ho⟩

/-- The converse: the step with none, then an `+optimize` that returns. -/
theorem compileStepF_join {A : Arms M TM J H CR} {opt : Straight TM → Option (Straight TM)}
    {st st' : CSt M TM J H CR} {b : Bell} {mono : Bool} {c c' : Straight TM}
    (h : compileStepF A some st b mono = some (c, st')) (ho : opt c = some c') :
    compileStepF A opt st b mono = some (c', st') := by
  unfold compileStepF at h ⊢
  cases hs : A.sccOf b st.long st.cache.sccs with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs] at h
    simp only [Option.bind_some] at h ⊢
    cases hp : (if mono = true then compiledMono A _ b r.1 else compiledNary A _ b r.1) with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      rw [ho]
      rfl

end Poke

namespace QRetO

open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **What `+optimize` owes at the straights a poke takes from the cache**: `StraightOK` of the straight of a
`%dire`, which the contract enters with at least `nargs` values (`[s]` by subject, the split of `s` by its need
else), and `StraightOK` of the straight of a `%full` that is compiled (a jet root is handed out as it is). -/
structure OptAt (lib : Lib) (A : Arms M TM (JX M Total.Regs) H (CRX M)) (Inv : StX M H → Prop) : Prop where
  dire : ∀ st b m c st', Inv st → compileStepF A some st b m = some (c, st') →
    StraightOK lib c ∧
      ∀ s args, Fits b.less s → (if m then some [s] else split c.need s) = some args → c.nargs ≤ args.length
  full : ∀ st s f r c st', Inv st → A.skaPoke s f st.long st.jets st.hot = some r →
    A.jetRoot r.2.2.1 st.hot r.1 = none →
    compileStepF A some { st with long := r.2.1, jets := r.2.2.1 } r.1 true = some (c, st') → StraightOK lib c

/-- The needs of the poke with `optArm passesH` hold those of the poke with none, at a state with `Inv`. -/
theorem needOf_some_le {lib : Lib} {A : Arms M TM (JX M Total.Regs) H (CRX M)} {Inv : StX M H → Prop}
    (hA : OptAt lib A Inv) {st : StX M H} (hI : Inv st) :
    needOf (pokeSF A some) st ≤ needOf (pokeSF A (optArm passesH)) st := by
  intro b m x hx
  obtain ⟨b', c, new, st', hp, hc⟩ := needOf_some hx
  simp only [pokeSF] at hp
  cases hcs : compileStepF A some st b m with
  | none => rw [hcs] at hp; cases hp
  | some q =>
    obtain ⟨c0, st0⟩ := q
    rw [hcs] at hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.ir.injEq] at hp
    obtain ⟨⟨-, rfl, -⟩, -⟩ := hp
    obtain ⟨hok, -⟩ := hA.dire st b m c0 st0 hI hcs
    obtain ⟨c', hc'⟩ := hok.ret
    have hk := hok.keeps c' hc'
    have : pokeSF A (optArm passesH) st (Ovum.dire b m) = some (Prod.ir b c' (Noun.atom 0), st0) := by
      simp only [pokeSF, compileStepF_join hcs hc', Option.map_some]
    rw [needOf_of_poke this, hk.1, hc]

/-- **The distance (OPT) from the statement about one straight**: `OptStep` from `OptAt` and `PokeSteps` of the
poke with `optArm passesH`. -/
theorem optStep_of_straight {lib : Lib} {A : Arms M TM (JX M Total.Regs) H (CRX M)} {Inv : StX M H → Prop}
    (hs : PokeSteps (pokeSF A (optArm passesH)) Inv) (hA : OptAt lib A Inv) : OptStep lib A Inv := by
  intro hd hf
  refine ⟨fun st b m p st' hI hp => ?_, fun st s f p st' hI hp => ?_⟩
  · have hI' := (hs.dire st b m p st' hI hp).1
    simp only [pokeSF] at hp
    cases hcs : compileStepF A (optArm passesH) st b m with
    | none => rw [hcs] at hp; cases hp
    | some q =>
      obtain ⟨c', st0⟩ := q
      rw [hcs] at hp
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨c, hc, ho⟩ := compileStepF_split hcs
      have hps : pokeSF A some st (Ovum.dire b m) = some (Prod.ir b c (Noun.atom 0), st0) := by
        simp only [pokeSF, hc, Option.map_some]
      obtain ⟨b1, c1, new1, he, hcon⟩ := hd st b m _ st0 hI hps
      simp only [Prod.ir.injEq] at he
      obtain ⟨-, rfl, -⟩ := he
      obtain ⟨hok, hfit⟩ := hA.dire st b m c st0 hI hc
      have hk := hok.keeps c' ho
      exact ⟨b, c', Noun.atom 0, rfl, slackContract_needs (needOf_some_le hA hI')
        (slackContract_keeps hk (fun s args hs' ha => hok.entry args (hfit s args hs' ha)) hcon)⟩
  · have hI' := (hs.full st s f p st' hI hp).1
    simp only [pokeSF] at hp
    cases hsk : A.skaPoke s f st.long st.jets st.hot with
    | none => rw [hsk] at hp; cases hp
    | some r =>
      rw [hsk] at hp
      simp only [Option.bind_some] at hp
      cases hj : A.jetRoot r.2.2.1 st.hot r.1 with
      | some out =>
        rw [hj] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have hps : pokeSF A some st (Ovum.full s f) =
            some (Prod.ir r.1 out r.2.2.2, { st with long := r.2.1, jets := r.2.2.1 }) := by
          simp only [pokeSF, hsk, Option.bind_some, hj]
        obtain ⟨b1, c1, new1, he, h1, h2, h3, h4⟩ := hf st s f _ _ hI hps
        exact ⟨b1, c1, new1, he, h1, h2, contractFwdAt_needs (needOf_some_le hA hI') h3,
          contractBwd_needs (needOf_some_le hA hI') h4⟩
      | none =>
        rw [hj] at hp
        cases hcs : compileStepF A (optArm passesH) { st with long := r.2.1, jets := r.2.2.1 } r.1 true with
        | none => rw [hcs] at hp; cases hp
        | some q =>
          obtain ⟨c', st0⟩ := q
          rw [hcs] at hp
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          obtain ⟨c, hc, ho⟩ := compileStepF_split hcs
          have hps : pokeSF A some st (Ovum.full s f) = some (Prod.ir r.1 c r.2.2.2, st0) := by
            simp only [pokeSF, hsk, Option.bind_some, hj, hc, Option.map_some]
          obtain ⟨b1, c1, new1, he, h1, h2, h3, h4⟩ := hf st s f _ st0 hI hps
          simp only [Prod.ir.injEq] at he
          obtain ⟨-, rfl, -⟩ := he
          have hok := hA.full st s f r c st0 hI hsk hj hc
          have hk := hok.keeps c' ho
          have hE : EntryAll lib c [s] := hok.entry [s] (by rw [h1]; exact Nat.le_refl 1)
          exact ⟨r.1, c', r.2.2.2, rfl, by rw [hk.2.1, h1], by rw [hk.1, h2],
            contractFwdAt_needs (needOf_some_le hA hI') (contractFwdAt_keeps hk hE h3),
            contractBwd_needs (needOf_some_le hA hI') (contractBwd_keeps hk hE h4)⟩

end QRetO

#check @EntryAll
#check @contractFwdAt_keeps
#check @contractBwd_keeps
#check @slackContract_keeps
#check @StraightOK
#check @QRetO.OptAt
#check @QRetO.needOf_some_le
#check @QRetO.optStep_of_straight
#print axioms contractFwdAt_keeps
#print axioms contractBwd_keeps
#print axioms slackContract_keeps
#print axioms QRetO.needOf_some_le
#print axioms QRetO.optStep_of_straight

end Opt
end SkaModel
end Formalization
