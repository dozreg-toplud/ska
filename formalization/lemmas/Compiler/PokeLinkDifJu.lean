import lemmas.Compiler.PokeLinkColeMatch
import lemmas.Compiler.OptLinkAlJInfo

/-!
# `+dif-ju` linked (track P, README Gaps 23)

```hoon
++  dif-ju
  |*  a=(jug)
  |*  b=_a
  ^+  a
  =/  c=_a  (~(dif by a) b)
  =/  i=_a  (~(int by b) a)
  ?:  =(~ i)  c
  %-  ~(rep by i)
  |=  [[p=_?>(?=(^ i) p.n.i) q=_?>(?=(^ i) q.n.i)] =_c]
  =/  r=_q  (~(get ju b) p)
  =/  s=_q  (~(dif in q) r)
  ?:  =(~ s)  c
  (~(put by c) p s)
```

The cut (`tools/gen/fastcut.py`): `djBatB` the gate on `b`, `djRep` the `+rep:by` of `i`,
`djSam` and `djStep` its step gate.

* `+int:by` of hoon.hoon is the loop of `join-info` (`JIR` of `OptLinkAlJInfo.lean`) with the
  value of the gate's map kept at a key of both (`intJr`) and without the first test `=(a b)`:
  on a map the loop returns the map itself (`int_by_self`), so `int_by_loop` runs it on every
  `JIR intJr` derivation from a map, and `jiP_of_maps` gives the derivation on two maps.
  `intByO` is its product.
* `djStep_run`: the step gate is `difJuStep`; **`difJu_run`**: the pill's `((dif-ju a) b)` on
  jugs of sets is the model `difJuO` (`+dif:by`, `+int:by`, the `+rep:by` of `difJuStep`),
  and `difJuO_sets`: it answers a jug of sets.  `difJuP_sets`: what `%fast` asks of
  `+dif-ju` holds where the rolled core and the old core are jugs of sets.
* `pokeN_fast_good`: the pill's `%fast` is `fastPokeP` on every `PGood7` state with
  `jets-hot = ~` (here since `difJuP_sets`: it asks `RegCore` of the state's regs,
  `PokeLinkRegTem.lean`; the `+cole-match` shape is `cmShape`, `PokeLinkColeMatch.lean`);
  `pokeOther_fast`, the `%fast` case of `PokeOther13`, from it.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-! ## `+int:by` -/

/-- At a key of both maps `+int:by` keeps the value of the gate's map `b`. -/
def intJr (_ vb v : Noun) : Prop := v = vb

/-- The arm `int` of a door `+by` builds its gate, whose sample bunt is the door's map. -/
theorem int_by_arm (a ctx : Noun) :
    nock (C by.battery (C a ctx)) by.int.arm = some (C by.int.battery (C a (C by.battery (C a ctx)))) := by
  nock_open by.int.arm
  simp [nock_exec]

/-- The arm `dif` of a door `+by` builds its gate, whose sample bunt is the door's map. -/
theorem dif_by_arm (a ctx : Noun) :
    nock (C by.battery (C a ctx)) by.dif.arm = some (C by.dif.battery (C a (C by.battery (C a ctx)))) := by
  nock_open by.dif.arm
  simp [nock_exec]

/-- The loop of `+int:by` on a map and itself returns the map. -/
theorem int_by_self (ctx : Noun) (hc : GorIn mugF ctx ∧ MorIn mugF ctx) : ∀ {a : Noun}, IsMap mugF a →
    nock (C by.int.loop (C by.int.battery (C a (C by.battery (C a ctx))))) by.int.loop = some a := by
  have hmor := mor_gate (mug := mugF) ctx hc.2.2
  have hm := hc.2.1
  intro a ha
  induction ha with
  | nil =>
    nock_open by.int.loop
    simp [nock_exec]
  | node _ _ _ _ ihl ihr =>
    nock_open by.int.loop
    simp [nock_exec, eqCode, hm, hmor, morF_refl, ihl, ihr]

/-- **The loop of `+int:by`** on every `JIR intJr` derivation from a map. -/
theorem int_by_loop (ctx : Noun) (hc : GorIn mugF ctx ∧ MorIn mugF ctx) :
    ∀ {a b out : Noun}, JIR intJr a b out → IsMap mugF a →
      nock (C by.int.loop (C by.int.battery (C b (C by.battery (C a ctx))))) by.int.loop = some out := by
  have hgor := gor_gate (mug := mugF) ctx hc.1.2
  have hmor := mor_gate (mug := mugF) ctx hc.2.2
  have hg := hc.1.1
  have hm := hc.2.1
  intro a b out h
  induction h with
  | nilB a =>
    intro _
    nock_open by.int.loop
    simp [nock_exec]
  | nilA b hb =>
    intro _
    nock_open by.int.loop
    simp [nock_exec, eqCode, Ne.symm hb]
  | eq _ => exact int_by_self ctx hc
  | same _ hv _ _ ih1 ih2 =>
    intro hA
    obtain ⟨hla, hra, -, -⟩ := IsMap_node hA
    unfold intJr at hv
    subst hv
    nock_open by.int.loop
    simp [nock_exec, eqCode, hm, hmor, morF_refl, ih1 hla, ih2 hra]
  | mg _ e m g _ _ hu ih1 ih2 =>
    intro hA
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (IsMap_node hA).1, ih2 hA, by.uni.arm_at,
      uni_by_arm, hun]
  | mn _ e m g _ _ hu ih1 ih2 =>
    intro hA
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (IsMap_node hA).2.1, ih2 hA, by.uni.arm_at,
      uni_by_arm, hun]
  | @ng ka _ _ _ kb _ _ _ _ _ _ _ m g _ _ hu ih1 ih2 =>
    intro hA
    have e : ka ≠ kb := fun h => by subst h; simp [morF_refl] at m
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (isMap_cutR hA),
      ih2 (IsMap_node hA).2.1, by.uni.arm_at, uni_by_arm, hun]
  | @nn ka _ _ _ kb _ _ _ _ _ _ _ m g _ _ hu ih1 ih2 =>
    intro hA
    have e : ka ≠ kb := fun h => by subst h; simp [morF_refl] at m
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (isMap_cutL hA),
      ih2 (IsMap_node hA).1, by.uni.arm_at, uni_by_arm, hun]

/-- The gate `int` of the door `by` with map `a`, slammed on `b`. -/
theorem int_by_gate (ctx : Noun) (hc : GorIn mugF ctx ∧ MorIn mugF ctx) {a b out : Noun}
    (h : JIR intJr a b out) (ha : IsMap mugF a) :
    nock (C by.int.battery (C b (C by.battery (C a ctx)))) by.int.battery = some out := by
  nock_open by.int.battery
  simp only [nock_exec, int_by_loop ctx hc h ha]

open Classical in
/-- `~(int by a) b`: the product of the loop (unique on a map `a`, `intByO_eq`). -/
noncomputable def intByO (a b : Noun) : Option Noun :=
  if h : ∃ out, JIR intJr a b out then some (Classical.choose h) else none

theorem intByO_eq {a b out : Noun} (ha : IsMap mugF a) (h : JIR intJr a b out) : intByO a b = some out := by
  have hx : ∃ o, JIR intJr a b o := ⟨out, h⟩
  unfold intByO
  rw [dif_pos hx]
  have e1 := int_by_gate layer2 gorIn_morIn_layer2 (Classical.choose_spec hx) ha
  rw [int_by_gate layer2 gorIn_morIn_layer2 h ha] at e1
  exact e1.symm

/-- **`+int:by` on two maps**: a derivation to a map holding the pairs of `b` whose key `a`
holds. -/
theorem intBy_spec {a b : Noun} (ha : IsMap mugF a) (hb : IsMap mugF b) :
    ∃ out, JIR intJr a b out ∧ IsMap mugF out ∧ ∀ k v, Get out k v ↔ Get b k v ∧ KIn a k := by
  obtain ⟨out, hJ, hm, hv, hk⟩ := jiP_of_maps (jr := intJr) _ a b (Nat.le_refl _) ha hb
    (fun _ _ vb _ _ => ⟨vb, rfl⟩)
  have hv' : ∀ k v, Get out k v → Get b k v ∧ KIn a k := fun k v h => by
    obtain ⟨va, vb, h1, h2, h3⟩ := hv k v h
    have e : v = vb := by
      rcases h3 with ⟨rfl, rfl⟩ | h3
      · rfl
      · exact h3
    subst e
    exact ⟨h2, va, h1⟩
  refine ⟨out, hJ, hm, fun k v => ⟨hv' k v, fun ⟨h1, h2⟩ => ?_⟩⟩
  obtain ⟨w, hw⟩ := (hk k).2 ⟨h2, v, h1⟩
  rw [Get.unique hb h1 (hv' k w hw).1]
  exact hw

/-! ## The model of `+dif-ju` -/

/-- The step of `+dif-ju` on a node `[p q]` of `i`: `s := (~(dif in q) (~(get ju b) p))`, the
accumulator kept where `s` is `~`, else `(~(put by acc) p s)`. -/
def difJuStep (b : Noun) : Noun → Noun → Option Noun
  | Noun.cell p q, acc => (juGetF mugF p b).bind fun r => (difInF mugF q r).bind fun s =>
      if s = A 0 then some acc else putF mugF p s acc
  | _, _ => none

/-- **`((dif-ju a) b)`**: `+rep:by` of `difJuStep` over `~(int by b) a` from `~(dif by a) b`
(the test `=(~ i)` of the pill gives the same: the fold over `~` is its start). -/
noncomputable def difJuO (a b : Noun) : Option Noun :=
  (difByF mugF a b).bind fun c => (intByO b a).bind fun i => repO (difJuStep b) i c

/-- The step of `+dif-ju` keeps a jug of sets, on a node whose value is a set. -/
theorem difJuStep_sets {b n acc out : Noun} (hb : JugSets b) (h : JugSets acc)
    (hn : ∃ p q, n = C p q ∧ IsSet mugF q) (e : difJuStep b n acc = some out) : JugSets out := by
  obtain ⟨p, q, rfl, hq⟩ := hn
  simp only [difJuStep] at e
  obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨s, hs, e⟩ := Option.bind_eq_some_iff.1 e
  rw [juGetF_some hb.1, Option.some.injEq] at hr
  have hrs : IsSet mugF r := by
    rw [← hr]; split
    · rename_i hx; exact hb.2 _ _ hx.choose_spec
    · exact IsMap.nil
  obtain ⟨s', hs', hss, -⟩ := difInF_spec hrs q hq
  rw [hs', Option.some.injEq] at hs
  subst hs
  split at e
  · cases e; exact h
  · obtain ⟨o, ho, hm, hg⟩ := putF_spec mugF acc p s' h.1
    rw [ho, Option.some.injEq] at e
    subst e
    refine ⟨hm, fun k v hk => ?_⟩
    rcases (hg k v).1 hk with ⟨-, rfl⟩ | ⟨-, hk'⟩
    · exact hss
    · exact h.2 k v hk'

set_option maxHeartbeats 2000000 in
/-- **The step gate of `+dif-ju`** on a node `[p q]` with `q` a set, `b` a jug of sets and a
map as accumulator: `difJuStep`. -/
theorem djStep_run (p q acc i c a b : Noun) (hq : IsSet mugF q) (hb : JugSets b) (hacc : IsMap mugF acc) :
    nock (C djStep (C (C (C p q) acc) (C i (C c (C djBatB (C b (C djBatA (C a ana)))))))) djStep =
      difJuStep b (C p q) acc := by
  obtain ⟨g, hg, hd⟩ : ∃ g, getF mugF p b = some g ∧ IsSet mugF (unUnit g) := by
    by_cases hx : ∃ s, Get b p s
    · obtain ⟨s, hs⟩ := hx
      exact ⟨_, getF_some hb.1 hs, hb.2 _ _ hs⟩
    · exact ⟨_, getF_none hb.1 (fun v hv => hx ⟨v, hv⟩), IsMap.nil⟩
  have hget := ju_get_gate layer2 juIn_layer2 ju.battery p b g hg
  obtain ⟨s, hs, -, -⟩ := difInF_spec hd q hq
  have hdif := dif_in_gate (mug := mugF) layer2 gorIn_morIn_layer2 q (unUnit g) s hs
  have hJ : juGetF mugF p b = some (unUnit g) := by simp [juGetF, hg]
  by_cases h0 : s = A 0
  · subst h0
    have hR : difJuStep b (C p q) acc = some acc := by simp [difJuStep, hJ, hs]
    rw [hR, djStep_eq]
    simp [nock_exec, in.arm_at, in_arm, in.dif.arm_at, dif_in_arm, ju.arm_at,
      ju_arm, ju.get.arm_at, ju_get_arm, hget, hdif]
  · obtain ⟨o, ho, -, -⟩ := putF_spec mugF acc p s hacc
    have hput := put_gate (mug := mugF) layer2 gorIn_morIn_layer2 p s acc o ho
    have hR : difJuStep b (C p q) acc = some o := by simp [difJuStep, hJ, hs, h0, ho]
    rw [hR, djStep_eq]
    simp [nock_exec, by.arm_at, by_arm, by.put.arm_at, put_arm, in.arm_at, in_arm, in.dif.arm_at,
      dif_in_arm, ju.arm_at, ju_arm, ju.get.arm_at, ju_get_arm, hget, hdif, hput, eqCode, Ne.symm h0]

set_option maxHeartbeats 4000000 in
/-- **`((dif-ju a) b)` of the pill on jugs of sets is `difJuO a b`**: the gate on `b` (its
subject `[djBatB [b [djBatA [a ana]]]]`). -/
theorem difJu_run (a b : Noun) (ha : JugSets a) (hb : JugSets b) :
    nock (C djBatB (C b (C djBatA (C a ana)))) djBatB = difJuO a b := by
  have hc := gorIn_morIn_layer2
  obtain ⟨c, hcd, hcm, hck⟩ := difByF_spec hb.1 a ha.1
  have hcs : JugSets c := ⟨hcm, fun k v h => ha.2 k v ((hck k v).1 h).1⟩
  obtain ⟨i, hJ, him, hik⟩ := intBy_spec hb.1 ha.1
  have hint := int_by_gate layer2 hc hJ hb.1
  have hdif := dif_by_gate layer2 hc a b c hcd
  have hQ : ∀ n ∈ preorder i, ∃ p q, n = C p q ∧ IsSet mugF q := fun n hn => by
    obtain ⟨k, v, rfl, hk⟩ := (mem_preorder him n).1 hn
    exact ⟨k, v, rfl, ha.2 _ _ ((hik k v).1 hk).1⟩
  have hrep := fun e => rep_gateP by.battery layer2 djStep e c
    (C i (C c (C djBatB (C b (C djBatA (C a ana)))))) (difJuStep b) JugSets
    (fun n => ∃ p q, n = C p q ∧ IsSet mugF q)
    (fun x acc hx hacc => by obtain ⟨p, q, rfl, hq⟩ := hx; exact djStep_run p q acc i c a b hq hb hacc.1)
    (fun _ _ _ hq h e => difJuStep_sets hb h hq e) i (Tree.of_isMap him) hQ hcs
  unfold difJuO
  rw [hcd, Option.bind_some, intByO_eq hb.1 hJ, Option.bind_some]
  rcases Tree.of_isMap him with _ | @⟨n, l, r, _, _⟩
  · rw [djBatB_eq]
    simp [nock_exec, by.arm_at, by_arm, by.dif.arm_at, dif_by_arm, by.int.arm_at, int_by_arm, hint,
      hdif, repO]
  · obtain ⟨k, v, rfl, -⟩ := hQ n (by simp [preorder])
    rw [djBatB_eq, djRep_eq, djSam_eq]
    simp [nock_exec, by.arm_at, by_arm, by.dif.arm_at, dif_by_arm, by.int.arm_at, int_by_arm, hint,
      hdif, by.rep.arm_at, rep_arm]
    exact hrep _

/-- **`difJuO` keeps jugs of sets.** -/
theorem difJuO_sets {a b d : Noun} (ha : JugSets a) (hb : JugSets b) (h : difJuO a b = some d) : JugSets d := by
  obtain ⟨c, hcd, hcm, hck⟩ := difByF_spec hb.1 a ha.1
  obtain ⟨i, hJ, him, hik⟩ := intBy_spec hb.1 ha.1
  unfold difJuO at h
  rw [hcd, Option.bind_some, intByO_eq hb.1 hJ, Option.bind_some] at h
  refine repO_keeps_on (difJuStep b) JugSets (fun n => ∃ p q, n = C p q ∧ IsSet mugF q)
    (fun _ _ _ hq h e => difJuStep_sets hb h hq e) i c d (fun n hn => ?_)
    ⟨hcm, fun k v h => ha.2 k v ((hck k v).1 h).1⟩ h
  obtain ⟨k, v, rfl, hk⟩ := (mem_preorder him n).1 hn
  exact ⟨k, v, rfl, ha.2 _ _ ((hik k v).1 hk).1⟩

/-- **What `%fast` asks of `+dif-ju`** on jugs of sets: the pill's `((dif-ju a) b)` is the
model's and answers a jug of sets. -/
theorem difJuP_sets {a b d : Noun} (ha : JugSets a) (hb : JugSets b) (h : difJuP a b = some d) : JugSets d := by
  rw [difJuP_eq, difJu_run a b ha hb] at h
  exact difJuO_sets ha hb h

/-! ## The `%fast` case of `PokeOther13` -/

/-- **The pill's `%fast` on a `PGood7` state with `jets-hot = ~` is the model's `fastPokeP`**
(`pokeN_fast` with its premises from the state: the regs have `RegCore`, so the rolled `core`
is a jug of sets with path keys, `fastRegO_regCore`, and the pill's `+dif-ju` answers a jug of
sets, `difJuP_sets`; `+cole-match` has its shape by `cmShape`). -/
theorem pokeN_fast_good {Cls : Straight (TreapMap mugF) → Prop} (fl : Flags) {st : PSt} (hg : PGood7 Cls st)
    (hh : st.hot = A 0) (rs : Bool) (p : Noun) :
    pokeN (enc fl st) (Ovum.fast rs p).toNoun =
      (fastPokeP st rs p).map fun q => C (A 0) (enc fl { st with jets := q.1, cache := q.2 }) := by
  obtain ⟨r1, r2, r3, r4, pd, ca, bk, hj, -, -, -, -, hpm, -, -⟩ := hg.good6.good5.good4.good3.good2.good.maps
  have hpd : JugSets pd := ⟨hpm, hg.pendSets r1 r2 r3 r4 pd ca bk hj⟩
  have hR := hg.regsOK.regCore
  have hr2 : JugSets r2 := (regCore_regOfP (by rw [hj] at hR; exact hR)).1
  have hco : FastListN p → ∀ ro co ba ar nw, fastRegO st.jets rs p = some (C ro (C co (C ba (C ar nw)))) →
      JugSets co ∧ PathKeys co := by
    intro hf ro co ba ar nw hr
    obtain ⟨_, _, _, _, _, e, hs, hk⟩ := fastRegO_regCore hf (fun _ => hR) hr
    simp only [Noun.cell.injEq] at e
    obtain ⟨-, rfl, -⟩ := e
    exact ⟨hs, hk⟩
  exact pokeN_fast fl st rs p hh hj hpd (fun _ hf ro co ba ar nw d hr hd =>
    difJuP_sets (hco hf ro co ba ar nw hr).1 hr2 hd)
    (fun _ hf ro co ba ar nw hr x _ sek => cmShape x sek co ar (hco hf ro co ba ar nw hr).1 (hco hf ro co ba ar nw hr).2)

/-- **The `%fast` case of `PokeOther13`**, for every `Ar` whose `fastPoke` is the model:
on every reached core (all `PGood9`) the pill's `%fast` is the lifted model
(`pokeN_fast_good`). -/
theorem pokeOther_fast {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)} {Cls : Straight (TreapMap mugF) → Prop}
    (hF : Ar.fastPoke = fastPokeP) (hG : ∀ cr, PokeReach cr → ∃ st, PGood9 Cls st ∧ enc flagsOf st = cr) :
    ∀ cr, CorIn cr → ∀ (rs : Bool) (p : Noun), pokeN cr (Ovum.fast rs p).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.fast rs p)).map fun r => C r.1.toNoun r.2 := by
  intro cr hc rs p
  obtain ⟨st, hg, rfl⟩ := hG cr hc.2.2
  rw [pokeN_fast_good flagsOf hg.good8.good7 hg.hot, liftPoke_enc_fl]
  simp only [pokeS, hF, Option.map_map]
  rfl

end Compiler
end Formalization
