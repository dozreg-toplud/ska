import lemmas.Link.Drv.LoopNock
import lemmas.Total.Order

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The DFS of `order` in `+compile-scc-in`, on the pill (track DRV, run seven)

Hoon 3675 to 3696 (`desk/lib/nock-compilation.hoon`):

```hoon
=/  order=(list bell)
  =|  [vis=(set bell) out=(list bell)]
  =|  stk=(list [b=bell kids=(list bell)])
  =/  roots=(list bell)  ~(tap in scc)
  |-  ^+  out
  ?~  stk
    ?~  roots  (flop out)
    ?:  (~(has in vis) i.roots)  $(roots t.roots)
    %=  $
      roots  t.roots
      vis    (~(put in vis) i.roots)
      stk    [[i.roots ~(tap in (~(get ju kids) i.roots))] ~]
    ==
  ?~  kids.i.stk
    $(stk t.stk, out [b.i.stk out])
  =/  k=bell  i.kids.i.stk
  =/  stk1=(list [b=bell kids=(list bell)])  [[b.i.stk t.kids.i.stk] t.stk]
  ?:  (~(has in vis) k)  $(stk stk1)
  %=  $
    vis  (~(put in vis) k)
    stk  [[k ~(tap in (~(get ju kids) k))] stk1]
  ==
```

The formula of the trap is the part `csiOrderBody` of `fol3` (260 cells), cut here into three literal parts
(`csiOrd_skel`, kernel).  The trap's core is `ordLC = [csiOrderBody roots stk [vis out] S0]`, `S0` the subject of
the fixed point (`kids` at its axis 30, the library at 8388607).

* one lemma for each branch of the trap, on plain nouns, with the library's answers as hypotheses: `ord_end`,
  `ord_root_skip`, `ord_root_push`, `ord_pop`, `ord_kid_skip`, `ord_kid_push`;
* **`ord_trap`**: wherever the model's trap `Total.orderGo` returns on the lists of kids that the Nock reads
  (`~(tap in (~(get ju kids) k))`, `kidsTap`), the Nock of the trap returns the noun of the same list;
* **`tapKeys_int`**: `~(tap in (~(int in a) b))` is `~(tap in a)` filtered by `b` (both are in strictly
  decreasing `+gor` order: `Hoon.tapList_set_pairwise`, `Hoon.pairwise_ext`);
* **`orderGo_congr`**: the trap reads `kids` at members of the class only;
* **`csiOrder_run`**: the Nock of `csiOrderF` on the subject of the fixed point is the noun of `orderM T (tapKeys
  sc)`, the model's order, at a table whose `calls` are the state's.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

/-! ## The parts of the trap -/

/-- The part at axis 2147479535 of `fol3`. -/
def csiOrdStkF : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 57)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 61) (C (C (A 0) (A 56)) (C (A 0) (A 61)))) (C (A 10) (C (C (A 14) (C (A 0) (A 29))) (C (A 0) (A 1)))))))) (C (A 8) (C (C (A 0) (A 114)) (C (A 8) (C (C (C (C (A 0) (A 120)) (C (A 0) (A 243))) (C (A 0) (A 61))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 508))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 2))) (C (A 0) (A 7)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 508))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (C (C (A 0) (A 6)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 536870911)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 4094))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 2)))) (C (A 0) (A 7))))))))))))))))))

/-- The part at axis 2147479534 of `fol3`. -/
def csiOrdRootsF : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 125))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 14) (C (C (C (A 0) (A 12)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 134217727)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2))))))))) (C (A 1) (A 0)))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1))))))))))))))))

/-- The part at axis 268434941 of `fol3`. -/
def csiOrdL : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C csiOrdRootsF csiOrdStkF)))


theorem csiOrd_skel : csiOrderBody = csiOrdL := by kernel_rfl

/-- **The core of the trap of the DFS** with the battery `tb`: `[tb roots stk [vis out] S0]`. -/
def ordLC (tb roots stk vis out S0 : Noun) : Noun := C tb (C roots (C stk (C (C vis out) S0)))

/-! ## The branches of the trap, on plain nouns

Each lemma runs the body `csiOrderBody` on a core with ANY battery `tb` and ends in the kick of that core's
battery (`$` is `9 2` of the core as edited).  The answers of the library are hypotheses. -/

section Branches

variable {S0 kdN : Noun}

/-- `?~  roots  (flop out)`. -/
theorem ord_end (hl : slot? 8388607 S0 = some layer2) (tb vis out outR : Noun)
    (hf : nock (C flop.battery (C out layer2)) flop.battery = some outR) :
    nock (ordLC tb (A 0) (A 0) vis out S0) csiOrderBody = some outR := by
  unfold ordLC
  rw [csiOrd_skel]
  unfold csiOrdL csiOrdRootsF
  simp [nock_exec, hl, flop.arm_at, hf]

/-- A root already visited: `$(roots t.roots)`. -/
theorem ord_root_skip (hl : slot? 8388607 S0 = some layer2) (tb r roots vis out : Noun)
    (hh : nock (C in.has.battery (C r (C in.battery (C vis layer2)))) in.has.battery = some (A 0)) :
    nock (ordLC tb (C r roots) (A 0) vis out S0) csiOrderBody = nock (ordLC tb roots (A 0) vis out S0) tb := by
  unfold ordLC
  rw [csiOrd_skel]
  unfold csiOrdL csiOrdRootsF
  simp [nock_exec, hl, in.arm_at, in.has.arm_at, hh]

/-- A root not visited: `$(roots t.roots, vis (~(put in vis) i.roots), stk [[i.roots kids] ~])`. -/
theorem ord_root_push (hl : slot? 8388607 S0 = some layer2) (hk : slot? 30 S0 = some kdN)
    (tb r roots vis out vis' X ks : Noun)
    (hh : nock (C in.has.battery (C r (C in.battery (C vis layer2)))) in.has.battery = some (A 1))
    (hp : nock (C in.put.battery (C r (C in.battery (C vis layer2)))) in.put.battery = some vis')
    (hg : nock (C ju.get.battery (C r (C ju.battery (C kdN layer2)))) ju.get.battery = some X)
    (ht : nock (C in.battery (C X layer2)) by.tap.arm = some ks) :
    nock (ordLC tb (C r roots) (A 0) vis out S0) csiOrderBody =
      nock (ordLC tb roots (C (C r ks) (A 0)) vis' out S0) tb := by
  unfold ordLC
  rw [csiOrd_skel]
  unfold csiOrdL csiOrdRootsF
  simp [nock_exec, hl, hk, in.arm_at, in.has.arm_at, in.put.arm_at, in.tap.arm_at, ju.arm_at, ju.get.arm_at, hh,
    hp, hg, ht]

/-- The kids of the top frame are done: `$(stk t.stk, out [b.i.stk out])`. -/
theorem ord_pop (tb b stk roots vis out : Noun) :
    nock (ordLC tb roots (C (C b (A 0)) stk) vis out S0) csiOrderBody =
      nock (ordLC tb roots stk vis (C b out) S0) tb := by
  unfold ordLC
  rw [csiOrd_skel]
  unfold csiOrdL csiOrdStkF
  simp [nock_exec]

/-- A kid already visited: `$(stk stk1)`. -/
theorem ord_kid_skip (hl : slot? 8388607 S0 = some layer2) (tb b k ks stk roots vis out : Noun)
    (hh : nock (C in.has.battery (C k (C in.battery (C vis layer2)))) in.has.battery = some (A 0)) :
    nock (ordLC tb roots (C (C b (C k ks)) stk) vis out S0) csiOrderBody =
      nock (ordLC tb roots (C (C b ks) stk) vis out S0) tb := by
  unfold ordLC
  rw [csiOrd_skel]
  unfold csiOrdL csiOrdStkF
  simp [nock_exec, hl, in.arm_at, in.has.arm_at, hh]

/-- A kid not visited: `$(vis (~(put in vis) k), stk [[k kids] stk1])`. -/
theorem ord_kid_push (hl : slot? 8388607 S0 = some layer2) (hk : slot? 30 S0 = some kdN)
    (tb b k ks stk roots vis out vis' X ks' : Noun)
    (hh : nock (C in.has.battery (C k (C in.battery (C vis layer2)))) in.has.battery = some (A 1))
    (hp : nock (C in.put.battery (C k (C in.battery (C vis layer2)))) in.put.battery = some vis')
    (hg : nock (C ju.get.battery (C k (C ju.battery (C kdN layer2)))) ju.get.battery = some X)
    (ht : nock (C in.battery (C X layer2)) by.tap.arm = some ks') :
    nock (ordLC tb roots (C (C b (C k ks)) stk) vis out S0) csiOrderBody =
      nock (ordLC tb roots (C (C k ks') (C (C b ks) stk)) vis' out S0) tb := by
  unfold ordLC
  rw [csiOrd_skel]
  unfold csiOrdL csiOrdStkF
  simp [nock_exec, hl, hk, in.arm_at, in.has.arm_at, in.put.arm_at, in.tap.arm_at, ju.arm_at, ju.get.arm_at, hh,
    hp, hg, ht]

end Branches

/-! ## The trap against the model's -/

/-- The noun of a list of bells. -/
noncomputable abbrev bellsN (l : List Bell) : Noun := listNoun (fun p : Bell => p.toNoun) l

/-- The noun of the stack of the DFS: a list of `[b kids]`. -/
noncomputable def stkN (stk : List (Bell × List Bell)) : Noun :=
  listNoun (fun f : Bell × List Bell => C f.1.toNoun (bellsN f.2)) stk

/-- **The kids that the Nock reads**: `~(tap in (~(get ju kids) k))`. -/
noncomputable def kidsTap (kd : FinMap Bell (FinMap Bell Unit)) (k : Bell) : List Bell := tapKeys (getJuB kd k)

theorem getJu_setNounB (kd : FinMap Bell (FinMap Bell Unit)) (r : Bell) :
    ((Treap.get kd r).map fun s : FinMap Bell Unit => Treap.setNoun s).getD (A 0) =
      FinMap.setNoun (getJuB kd r) := by
  unfold getJuB
  cases Treap.get kd r with
  | none => exact fs_empty.symm
  | some v => rfl

theorem has_insB (s : FinMap Bell Unit) (i k : Bell) :
    Treap.has (Treap.ins s i) k = true ↔ k = i ∨ Treap.has s k = true := by
  unfold Treap.has Treap.ins
  rw [Treap.get_put]
  split <;> simp_all

/-- The answers of the library at a bell `k`, a set `V` of visited bells and the jug `kd`. -/
theorem ord_lib (kd : FinMap Bell (FinMap Bell Unit)) (V : FinMap Bell Unit) (k : Bell) :
    nock (C in.has.battery (C k.toNoun (C in.battery (C (FinMap.setNoun V) layer2)))) in.has.battery =
        some (flag (Treap.has V k)) ∧
      nock (C in.put.battery (C k.toNoun (C in.battery (C (FinMap.setNoun V) layer2)))) in.put.battery =
        some (FinMap.setNoun (Treap.ins V k)) ∧
      nock (C ju.get.battery (C k.toNoun (C ju.battery (C (jugN kd) layer2)))) ju.get.battery =
        some (FinMap.setNoun (getJuB kd k)) ∧
      nock (C in.battery (C (FinMap.setNoun (getJuB kd k)) layer2)) by.tap.arm = some (bellsN (kidsTap kd k)) :=
  ⟨nock_of_minkR (hasInT_l2 rpLib V k (A 0) []), nock_of_minkR (putInT_l2 rpLib V k (A 0) []),
    getJu_setNounB kd k ▸
      nock_of_minkR (getJuT_l2 rpLib (fun s : FinMap Bell Unit => Treap.setNoun s) kd k ju.battery (A 0) []),
    nock_of_minkR (tapInB_l2 rpLib (getJuB kd k) layer2 (A 0) [])⟩

/-- **The trap of the DFS returns what the model's trap returns**, on the kids that the Nock reads. -/
theorem ord_trap {S0 : Noun} (hl : slot? 8388607 S0 = some layer2) (kd : FinMap Bell (FinMap Bell Unit))
    (hk : slot? 30 S0 = some (jugN kd)) :
    ∀ (n : Nat) (vis : List Bell) (V : FinMap Bell Unit) (out : List Bell) (stk : List (Bell × List Bell))
      (roots o : List Bell), (∀ k, Treap.has V k = true ↔ k ∈ vis) →
      orderGo (kidsTap kd) n vis out stk roots = some o →
      nock (ordLC csiOrderBody (bellsN roots) (stkN stk) (FinMap.setNoun V) (bellsN out) S0) csiOrderBody =
        some (bellsN o)
  | 0, _, _, _, _, _, _, _, h => by simp [orderGo] at h
  | n + 1, vis, V, out, [], [], o, hV, h => by
    simp only [orderGo, Option.some.injEq] at h
    subst h
    exact ord_end hl _ _ _ _ (nock_of_minkR (flop_l2 rpLib (fun p : Bell => p.toNoun) out (A 0) []))
  | n + 1, vis, V, out, [], r :: roots, o, hV, h => by
    simp only [orderGo] at h
    obtain ⟨hh, hp, hg, ht⟩ := ord_lib kd V r
    have e0 : nock (ordLC csiOrderBody (bellsN (r :: roots)) (stkN []) (FinMap.setNoun V) (bellsN out) S0)
        csiOrderBody = nock (ordLC csiOrderBody (C r.toNoun (bellsN roots)) (A 0) (FinMap.setNoun V) (bellsN out) S0)
        csiOrderBody := rfl
    rw [e0]
    by_cases hr : r ∈ vis
    · simp only [hr, if_true] at h
      rw [(hV r).mpr hr] at hh
      rw [ord_root_skip hl _ _ _ _ _ hh]
      exact ord_trap hl kd hk n vis V out [] roots o hV h
    · simp only [hr, if_false] at h
      have e : Treap.has V r = false := by
        cases hx : Treap.has V r with
        | false => rfl
        | true => exact absurd ((hV r).mp hx) hr
      rw [e] at hh
      rw [ord_root_push hl hk _ _ _ _ _ _ _ _ hh hp hg ht]
      exact ord_trap hl kd hk n (r :: vis) (Treap.ins V r) out [(r, kidsTap kd r)] roots o
        (fun k => (has_insB V r k).trans ⟨fun hx => hx.elim (fun e => e ▸ List.mem_cons_self)
          (fun hx => List.mem_cons_of_mem _ ((hV k).mp hx)),
          fun hx => (List.mem_cons.mp hx).elim Or.inl (fun hx => Or.inr ((hV k).mpr hx))⟩) h
  | n + 1, vis, V, out, (b, []) :: stk, roots, o, hV, h => by
    simp only [orderGo] at h
    have e0 : nock (ordLC csiOrderBody (bellsN roots) (stkN ((b, []) :: stk)) (FinMap.setNoun V) (bellsN out) S0)
        csiOrderBody = nock (ordLC csiOrderBody (bellsN roots) (C (C b.toNoun (A 0)) (stkN stk)) (FinMap.setNoun V)
        (bellsN out) S0) csiOrderBody := rfl
    rw [e0, ord_pop]
    exact ord_trap hl kd hk n vis V (b :: out) stk roots o hV h
  | n + 1, vis, V, out, (b, k :: ks) :: stk, roots, o, hV, h => by
    simp only [orderGo] at h
    obtain ⟨hh, hp, hg, ht⟩ := ord_lib kd V k
    have e0 : nock (ordLC csiOrderBody (bellsN roots) (stkN ((b, k :: ks) :: stk)) (FinMap.setNoun V) (bellsN out)
        S0) csiOrderBody = nock (ordLC csiOrderBody (bellsN roots) (C (C b.toNoun (C k.toNoun (bellsN ks)))
        (stkN stk)) (FinMap.setNoun V) (bellsN out) S0) csiOrderBody := rfl
    rw [e0]
    by_cases hr : k ∈ vis
    · simp only [hr, if_true] at h
      rw [(hV k).mpr hr] at hh
      rw [ord_kid_skip hl _ _ _ _ _ _ _ _ hh]
      exact ord_trap hl kd hk n vis V out ((b, ks) :: stk) roots o hV h
    · simp only [hr, if_false] at h
      have e : Treap.has V k = false := by
        cases hx : Treap.has V k with
        | false => rfl
        | true => exact absurd ((hV k).mp hx) hr
      rw [e] at hh
      rw [ord_kid_push hl hk _ _ _ _ _ _ _ _ _ _ _ hh hp hg ht]
      exact ord_trap hl kd hk n (k :: vis) (Treap.ins V k) out ((k, kidsTap kd k) :: (b, ks) :: stk) roots o
        (fun x => (has_insB V k x).trans ⟨fun hx => hx.elim (fun e => e ▸ List.mem_cons_self)
          (fun hx => List.mem_cons_of_mem _ ((hV x).mp hx)),
          fun hx => (List.mem_cons.mp hx).elim Or.inl (fun hx => Or.inr ((hV x).mpr hx))⟩) h

/-! ## The tap of an intersection -/

theorem has_iff_tapKeys (s : FinMap Bell Unit) (k : Bell) : Treap.has s k = true ↔ k ∈ tapKeys s := by
  rw [mem_tapKeys]
  unfold Treap.has
  cases Treap.get s k <;> simp

/-- The keys of `~(tap in s)` as pairs `[k ~]`, on the noun of the set. -/
theorem tapKeys_enc (s : FinMap Bell Unit) :
    (tapKeys s).map (fun k : Bell => C k.toNoun (A 0)) = (tapList (Treap.setNoun s)).map fun n => C n (A 0) := by
  rw [fs_tapList]
  simp only [tapKeys, List.map_map]
  rfl

/-- **`~(tap in (~(int in a) b))` is `~(tap in a)` filtered by `b`**: both lists are in strictly decreasing
`+gor` order and have the same members. -/
theorem tapKeys_int (a b : FinMap Bell Unit) :
    tapKeys (csiIntF a b) = (tapKeys a).filter fun k => Treap.has b k := by
  have inj : Function.Injective (fun k : Bell => C k.toNoun (A 0)) := by
    intro x y h
    simp only [Noun.cell.injEq, and_true] at h
    exact TKey.enc_inj x y h
  refine (List.map_inj_right (fun x y h => inj h)).mp ?_
  refine pairwise_ext (R := TapBefore mugF) (fun _ _ => TapBefore.asymm) ?_ ?_ ?_
  · rw [tapKeys_enc]
    exact tapList_set_pairwise (fs_isSet _)
  · have h := tapList_set_pairwise (mug := mugF) (fs_isSet a)
    rw [← tapKeys_enc] at h
    exact List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) h
  · intro x
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h1 := (has_iff_tapKeys _ k).mpr hk
      rw [has_csiIntF, Bool.and_eq_true] at h1
      exact ⟨k, ⟨(has_iff_tapKeys a k).mp h1.1, h1.2⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hb⟩, rfl⟩
      refine ⟨k, (has_iff_tapKeys _ k).mp ?_, rfl⟩
      rw [has_csiIntF, Bool.and_eq_true]
      exact ⟨(has_iff_tapKeys a k).mpr hk, hb⟩

/-! ## The trap reads `kids` at members only -/

theorem ordUnv_congr {kids kids' : Bell → List Bell} (vis : List Bell) : ∀ (l : List Bell),
    (∀ u, u ∈ l → kids u = kids' u) → ordUnv kids vis l = ordUnv kids' vis l
  | [], _ => rfl
  | u :: l, h => by
    simp only [ordUnv]
    rw [h u List.mem_cons_self, ordUnv_congr vis l fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **Two tables of kids that agree on the class give one run of the trap**, from a state whose stack and roots
are in the class. -/
theorem orderGo_congr {kids kids' : Bell → List Bell} {scc : List Bell} (hk : ∀ b, b ∈ scc → kids b = kids' b)
    (hc : ∀ b k, k ∈ kids b → k ∈ scc) :
    ∀ (n : Nat) (vis out : List Bell) (stk : List (Bell × List Bell)) (roots : List Bell),
      (∀ f, f ∈ stk → ∀ k, k ∈ f.2 → k ∈ scc) → (∀ r, r ∈ roots → r ∈ scc) →
      orderGo kids n vis out stk roots = orderGo kids' n vis out stk roots
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, vis, out, [], [], _, _ => rfl
  | n + 1, vis, out, [], r :: roots, hs, hr => by
    have hrs : r ∈ scc := hr r List.mem_cons_self
    have hr' : ∀ x, x ∈ roots → x ∈ scc := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    simp only [orderGo]
    rw [← hk r hrs]
    by_cases h : r ∈ vis
    · simp only [h, if_true]
      exact orderGo_congr hk hc n vis out [] roots hs hr'
    · simp only [h, if_false]
      refine orderGo_congr hk hc n (r :: vis) out [(r, kids r)] roots (fun f hf k hkf => ?_) hr'
      rw [List.mem_singleton.mp hf] at hkf
      exact hc r k hkf
  | n + 1, vis, out, (b, []) :: stk, roots, hs, hr => by
    simp only [orderGo]
    exact orderGo_congr hk hc n vis (b :: out) stk roots (fun f hf => hs f (List.mem_cons_of_mem _ hf)) hr
  | n + 1, vis, out, (b, k :: ks) :: stk, roots, hs, hr => by
    have hks : k ∈ scc := hs (b, k :: ks) List.mem_cons_self k List.mem_cons_self
    have hs1 : ∀ f, f ∈ (b, ks) :: stk → ∀ x, x ∈ f.2 → x ∈ scc := by
      intro f hf x hx
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hs (b, k :: ks) List.mem_cons_self x (List.mem_cons_of_mem _ hx)
      · exact hs f (List.mem_cons_of_mem _ hf) x hx
    simp only [orderGo]
    rw [← hk k hks]
    by_cases h : k ∈ vis
    · simp only [h, if_true]
      exact orderGo_congr hk hc n vis out ((b, ks) :: stk) roots hs1 hr
    · simp only [h, if_false]
      refine orderGo_congr hk hc n (k :: vis) out ((k, kids k) :: (b, ks) :: stk) roots (fun f hf x hx => ?_) hr
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hc k x hx
      · exact hs1 f hf x hx

/-! ## `order` on the pill -/

/-- **The kids of the model are the kids that the Nock reads**, at a member of the class: the filter of the tap
of `calls` is the tap of the intersection. -/
theorem kids_kidsTap (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b))
    (sc : FinMap Bell Unit) (b : Bell) (hb : b ∈ tapKeys sc) :
    Drv.kids T (tapKeys sc) b = kidsTap (kidsJ L sc) b := by
  unfold kidsTap getJuB Drv.kids
  rw [kidsJ_get L sc b hb, Option.getD_some, tapKeys_int, hT b]
  apply List.filter_congr
  intro k _
  rw [Bool.eq_iff_iff, has_iff_tapKeys]
  simp

/-- **The Nock of `order` (Hoon 3675 to 3696) is the model's `orderM`**, on a subject `S0` of the fixed point
with the class at 508, `kids` at 30 and the library at 8388607, at a table whose `calls` are the state's. -/
theorem csiOrder_run {S0 : Noun} (hl : slot? 8388607 S0 = some layer2) (L : LongB FinMap) (T : Drv.Tab)
    (hT : ∀ b, T.calls b = tapKeys (callsAt L b)) (sc : FinMap Bell Unit)
    (hk : slot? 30 S0 = some (jugN (kidsJ L sc))) (hs : slot? 508 S0 = some (FinMap.setNoun sc)) :
    nock S0 csiOrderF = some (bellsN ((orderM T (tapKeys sc)).getD [])) := by
  obtain ⟨o, ho, -⟩ := orderM_ret T (tapKeys sc)
  have hkc : ∀ b k, k ∈ Drv.kids T (tapKeys sc) b → k ∈ tapKeys sc := by
    intro b k hkb
    unfold Drv.kids at hkb
    exact of_decide_eq_true (List.mem_filter.mp hkb).2
  have hke : ∀ b, b ∈ tapKeys sc → Drv.kids T (tapKeys sc) b = kidsTap (kidsJ L sc) b :=
    fun b hb => kids_kidsTap L T hT sc b hb
  have hgo : orderGo (kidsTap (kidsJ L sc)) (ordFuel (Drv.kids T (tapKeys sc)) (tapKeys sc)) [] [] []
      (tapKeys sc) = some o := by
    rw [← orderGo_congr hke hkc _ [] [] [] (tapKeys sc) (fun _ h => nomatch h) (fun _ h => h)]
    exact ho
  have htr := ord_trap hl (kidsJ L sc) hk _ [] (Treap.empty : FinMap Bell Unit) [] [] (tapKeys sc) o
    (fun k => by simp [Treap.has, Treap.get_empty]) hgo
  have e1 : FinMap.setNoun (Treap.empty : FinMap Bell Unit) = A 0 := fs_empty
  have e2 : stkN [] = A 0 := rfl
  have e3 : bellsN [] = A 0 := rfl
  rw [e1, e2, e3] at htr
  have htap := nock_of_minkR (tapInB_l2 rpLib sc layer2 (A 0) [])
  rw [ho, Option.getD_some, ← htr]
  unfold ordLC csiOrderF
  simp [nock_exec, hl, hs, in.arm_at, in.tap.arm_at, htap]

end Formalization.Link

#print axioms Formalization.Link.ord_trap
#print axioms Formalization.Link.tapKeys_int
#print axioms Formalization.Link.orderGo_congr
#print axioms Formalization.Link.csiOrder_run
