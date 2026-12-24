import lemmas.Fin.FinContract
import lemmas.Fin.FinQRetPure
import lemmas.Ska.PokeAna

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The root bell of a `%full` poke: the subject fits it and its formula is the ovum's (track FIN, run seventeen,
2026-12-22)

`FullMono` (`FinContract.lean`) asks four things of the code `c` of a `%full` poke `[u f]`: a bell `b'` with code
in the table behind the poke, `c` is the entry by subject of `b'` in the program, the subject `u` fits `b'`, and
the formula of `b'` is `f`.  Three of them are theorems of the scan here, at `b'` = the bell of the `%ir`:

* `scanArmX_root`: the scan is entered at the root `[[& u] f]` (Hoon 1812), so the root bell that it returns has
  the formula `f` (by computation) and a sock that `u` fits (`skaPoke_root_fits`: the bake only forgets);
* `full_root`: the same of the `%ir` of the poke, and the bell has code in the table behind the poke
  (`scanArmX_keeps`);
* `fullMono_pokes`: `FullMono` of the pokes at the code table `realOf st.long.code`, from ONE hypothesis left:
  the code of the poke is the entry by subject of its bell in the program of the state behind it (`hmono`).

`hmono` is the mismatch (M1) of the report, section 76.5 (owner: the totality track): at `progD`
(`FinClosed.lean`) it says that a `%dire` poke by subject of the root bell, from the state behind the `%full`
poke, answers with the straight that the `%full` poke returned (a hit of `mono.cache`).  The instance of the top
statement has no jetted root (`armsI_jetRoot`), and then the code of the `%full` poke IS the answer of a `%dire`
poke by subject from the state behind the scan (`full_dire`); so `hmono` at `progD` is one case of "a `%dire`
poke answers the same from the state it leaves". -/

namespace Formalization
variable {gul : Noun}

namespace SkaModel
namespace QRet

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The root bell of the scan arm of `%full`**: its formula is the formula of the poke, and the subject of the
poke fits its sock. -/
theorem scanArmX_root {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} (hB : InvB lib L) {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    r.1.fol = f ∧ SkaModel.Fits r.1.less s := by
  replace h := scanArmX_some h
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨code, hpi, -⟩ := hB.ghost
  unfold skaPokeB at hk
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, -, he⟩ := hk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -⟩ := he
  exact ⟨rfl, skaPoke_root_fits env hpi (wf_root s) (normSock_yes s) hroot hsk s rfl⟩

/-- **The bell of the `%ir` of a `%full` poke**: its formula is the formula of the ovum, the subject of the ovum
fits its sock, and it has code in the table behind the poke. -/
theorem full_root {A : Arms M TM (JX M R) H (CRX M)} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} {u f : Noun} {b : Bell} {c : Straight TM} {new : Noun}
    {st' : CSt M TM (JX M R) H (CRX M)} (hP : InvP (gul := gul) st.long st.jets)
    (hp : pokeSF A opt st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st')) :
    b.fol = f ∧ SkaModel.Fits b.less u ∧ ∃ nb, realOf st'.long.code b = some nb := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  rw [hA] at hk
  obtain ⟨hf, hfit⟩ := scanArmX_root hP.invK.invB hk
  obtain ⟨-, -, -, -, hcode, -, -, -⟩ := scanArmX_keeps hP.invK.invB hP.cover hP.callsIn hP.flags hk
  split at hp
  · cases hp
    exact ⟨hf, hfit, hcode⟩
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    refine ⟨hf, hfit, ?_⟩
    rw [step_long hp1]
    exact hcode

/-- **`FullMono` of the pokes, at the code table of the state**, from the one component that is not a fact of the
scan: the code of the poke is the entry by subject of its bell in the program of the state behind it. -/
theorem fullMono_pokes {A : Arms M TM (JX M R) H (CRX M)} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    (hA : A.skaPoke = scanArmX env jet fold frozen fuel bf X) (opt : Straight TM → Option (Straight TM))
    {Inv : CSt M TM (JX M R) H (CRX M) → Prop} (hInv : ∀ st, Inv st → InvP (gul := gul) st.long st.jets)
    {PG : CSt M TM (JX M R) H (CRX M) → Prog}
    (hmono : ∀ st u f b c new st1, Inv st →
      pokeSF A opt st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) → (PG st1).mono b = some c) :
    FullMono (poke := pokeSF A opt) (Inv := Inv) (PG := PG) (fun st => realOf st.long.code) := by
  intro st u f b c new st1 hI hp
  obtain ⟨hf, hfit, nb, hnb⟩ := full_root (gul := gul) hA opt (hInv st hI) hp
  exact ⟨b, nb, hnb, hmono st u f b c new st1 hI hp, hfit, hf⟩

/-- **With no jetted root, the code of a `%full` poke is the answer of a `%dire` poke by subject at its bell, from
the state behind the scan**, and the two pokes leave the same state.  So `hmono` of `fullMono_pokes` at the program
of what the `%dire` pokes answer is one case of "a `%dire` poke answers the same from the state it leaves". -/
theorem full_dire {A : Arms M TM (JX M R) H (CRX M)} (hj : ∀ j h b, A.jetRoot j h b = none)
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M R) H (CRX M)} {u f : Noun} {b : Bell}
    {c : Straight TM} {new : Noun} {st' : CSt M TM (JX M R) H (CRX M)}
    (hp : pokeSF A opt st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st')) :
    ∃ r, A.skaPoke u f st.long st.jets st.hot = some r ∧ r.1 = b ∧
      pokeSF A opt { st with long := r.2.1, jets := r.2.2.1 } (Ovum.dire b true) =
        some (SkaModel.Prod.ir b c (Noun.atom 0), st') := by
  simp only [pokeSF] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  rw [hj] at hp
  obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
  cases hp2
  refine ⟨r, hk, rfl, ?_⟩
  simp only [pokeSF, hp1, Option.map_some]

/-- The instance of the pokes of the top statement has no jetted root (the totality track's `jetRootN`: the top
admits no `%jets` poke, so `jets-hot` stays empty). -/
theorem armsI_jetRoot (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool) :
    ∀ j h b, (armsI A0 env fold frozen).jetRoot j h b = none := fun _ _ _ => rfl

end QRet
end SkaModel
end Formalization

section Axioms
open Formalization.SkaModel.QRet
#print axioms scanArmX_root
#print axioms full_root
#print axioms fullMono_pokes
#print axioms full_dire
#print axioms armsI_jetRoot
end Axioms
