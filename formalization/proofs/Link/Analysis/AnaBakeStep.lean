import proofs.Link.Analysis.AnaBakeKnow
import proofs.Link.Hoon.TailCall
import proofs.Sound.Analysis.KnowMeets

/-!
# `+bake-graph`: one evaluation of the worklist, and the worklist

The pill's worklist `|-` of `+bake-graph` against the model's `bakeStep` and
`bakeLoop` (`proofs/Sound/Analysis/BakeGraph.lean`), on the cut of `AnaBakeCut.lean` and
the pieces of `AnaBakeLink.lean`, `AnaBakeTouch.lean`, `AnaBakeKnow.lean`.

* `bg_delQs`, `bg_fresh`, `bg_weld`, `bg_gas`: the pieces of the step not
  linked before (`del:in`, `skip` with `has:in`, `weld`, `gas:in`).
* `bgWS`: the subject of the worklist at a model state `(q, qs, st)`.
* **`bg_step`**: one evaluation `bgStep` ends in the pull of the worklist on
  the subject of `bakeStep`'s state, or crashes where `bakeStep` does
  (`tailCore`, `proofs/Link/Hoon/TailCall.lean`).
* **`bg_work`**: the worklist from `(q, qs, st)` is the end `bgEnd` on the
  state `bakeLoop` ends in, at any fuel where it ends.
* **`bg_work_ends`**: where the pill's worklist returns, the model's loop ends
  at some fuel (induction on the pill's evaluation, `Fu`).

Hypotheses, the same in every lemma: the gate `dat` computes `datF` (the shape
of `DatLinkAt`), the gate `jetted` computes `E.jetted` (the shape of
`JetLinkAt`), `E.fold` is `&` (the pill's `bake-mode`), and no datum has a
`%10` at axis `0` (`NoAx0Dat E`, `poke_datFacts`).
-/

namespace Formalization
/-! The declarations are in the namespace `AnaR`. -/

namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-! ## Sets: `del:in`, `gas:in` -/

/-- **`(~(del in s) k)` on the noun of a set.** -/
theorem del_in_setNoun (s : FinMap Bell Unit) (k : Bell) :
    nock (C in.del.battery (C (TKey.enc k) (C in.battery (C (FinMap.setNoun s) layer2)))) in.del.battery
      = some (FinMap.setNoun (Treap.del s k)) := by
  obtain ⟨out, hn, hs, hh⟩ := del_in (mug := mugF) layer2 gorIn_morIn_layer2 (FinMap.setNoun s) (TKey.enc k)
    (FinMap.isSet_setNoun s)
  rw [nock_of_eval hn]
  congr 1
  apply setNoun_of_has _ hs
  intro kn
  rw [hh, FinMap.has_setNoun]
  simp only [← finHas_iff, has_del]
  constructor
  · rintro ⟨hne, k', h1, rfl⟩
    exact ⟨k', ⟨h1, fun e => hne (by rw [e])⟩, rfl⟩
  · rintro ⟨k', ⟨h1, hne⟩, rfl⟩
    exact ⟨fun e => hne (TKey.enc_inj _ _ e), k', h1, rfl⟩

/-- `+gas:in` on the noun of a set is the noun of `gasIn`. -/
theorem gasInF_setNoun : ∀ (l : List Bell) (s : FinMap Bell Unit),
    gasInF mugF (FinMap.setNoun s) (l.map Bell.toNoun) = some (FinMap.setNoun (gasIn s l))
  | [], s => rfl
  | k :: l, s => by
    have hp : putInF mugF (Bell.toNoun k) (FinMap.setNoun s) = some (FinMap.setNoun (Treap.put s k ())) :=
      FinMap.putInF_setNoun s k
    simp only [List.map_cons, gasInF, hp]
    exact gasInF_setNoun l (Treap.put s k ())

/-- **`(~(gas in s) l)` on the noun of a set.** -/
theorem gas_in_setNoun (s : FinMap Bell Unit) (l : List Bell) :
    nock (C in.gas.battery (C (listN (l.map Bell.toNoun)) (C in.battery (C (FinMap.setNoun s) layer2)))) in.gas.battery
      = some (FinMap.setNoun (gasIn s l)) :=
  gas_in_gate _ _ _ (gasInF_setNoun l s)

/-! ## The pieces of the step not linked before -/

/-- **`(~(del in qs) cur)`** in the step, with `rest` and `cur` pushed. -/
theorem bg_delQs (restN wb qN stN frN idcN pb gb rootN datN jetN varsN : Noun) (qs : FinMap Bell Unit) (cur : Bell) :
    nock (C restN (C cur.toNoun (bgW wb (FinMap.setNoun qs) qN stN frN idcN pb (bgG0 gb rootN datN jetN varsN))))
        bgDelQs = some (FinMap.setNoun (Treap.del qs cur)) := by
  have hd := del_in_setNoun qs cur
  have hc : (TKey.enc cur : Noun) = C cur.less.toNoun cur.fol := rfl
  rw [hc] at hd
  rw [bgDelQs_eq]
  simp [nock_exec, bgW, bgG0, Bell.toNoun, in.arm_at, in_arm, in.del.arm_at, del_in_arm, hd]

/-- **`(skip changed ~(has in qs))`** in the tail of the step, with `changed`
pushed on the subject of the touched roll. -/
theorem bg_fresh (a1 a2 a3 a4 a5 a6 a7 wb qN stN frN idcN pb gb rootN datN jetN varsN : Noun)
    (qs : FinMap Bell Unit) (changed : List Bell) :
    nock (C (listN (changed.map Bell.toNoun)) (tgS a1 a2 a3 a4 a5 a6 a7
        (bgW wb (FinMap.setNoun qs) qN stN frN idcN pb (bgG0 gb rootN datN jetN varsN)))) bgFresh
      = some (listN ((changed.filter fun c => !Treap.has qs c).map Bell.toNoun)) := by
  have hs := skip_gate_map Bell.toNoun layer2 in.has.battery (A 0) (C in.battery (C (FinMap.setNoun qs) layer2))
    (fun c => Treap.has qs c) changed (fun a _ => has_in_setNoun qs a)
  rw [bgFresh_eq]
  simp [nock_exec, tgS, bgW, bgG0, skip.arm_at, skip_arm, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hs]

/-- **`(weld rest fresh)`** in the tail of the step, with `fresh` and
`changed` pushed. -/
theorem bg_weld (chN a1 a2 a3 a4 a5 a7 wb qsN qN stN frN idcN pb gb rootN datN jetN varsN : Noun)
    (rest fresh : List Bell) :
    nock (C (listN (fresh.map Bell.toNoun)) (C chN (tgS a1 a2 a3 a4 a5 (listN (rest.map Bell.toNoun)) a7
        (bgW wb qsN qN stN frN idcN pb (bgG0 gb rootN datN jetN varsN))))) bgWeld
      = some (listN ((rest ++ fresh).map Bell.toNoun)) := by
  have hw := weld_gate_list layer2 (rest.map Bell.toNoun) (fresh.map Bell.toNoun)
  rw [bgWeld_eq]
  simp [nock_exec, tgS, bgW, bgG0, weld.arm_at, weld_arm, hw]

/-- **`(~(gas in qs) fresh)`** in the tail of the step, with `fresh` and
`changed` pushed. -/
theorem bg_gas (chN a1 a2 a3 a4 a5 a6 a7 wb qN stN frN idcN pb gb rootN datN jetN varsN : Noun)
    (qs : FinMap Bell Unit) (fresh : List Bell) :
    nock (C (listN (fresh.map Bell.toNoun)) (C chN (tgS a1 a2 a3 a4 a5 a6 a7
        (bgW wb (FinMap.setNoun qs) qN stN frN idcN pb (bgG0 gb rootN datN jetN varsN))))) bgGas
      = some (FinMap.setNoun (gasIn qs fresh)) := by
  have hg := gas_in_setNoun qs fresh
  rw [bgGas_eq]
  simp [nock_exec, tgS, bgW, bgG0, in.arm_at, in_arm, in.gas.arm_at, gas_in_arm, hg]

/-! ## One evaluation of the worklist -/

/-- The subject of the worklist at the model's state `(q, qs, st)`: the gates
`dat` and `jetted` as passed, `idc` and `pick` as built by the gate. -/
noncomputable def bgWS (E : BEnv FinMap) (idcS idcC pb gb datG jetG : Noun) (q : List Bell) (qs : FinMap Bell Unit)
    (st : BSt FinMap) (pN : Noun) : Noun :=
  bgW bgWork (FinMap.setNoun qs) (listN (q.map Bell.toNoun)) (bstN st pN) (loob E.frozen) (C bgIdcBat (C idcS idcC)) pb
    (bgG0 gb E.root.toNoun datG jetG (E.vars.toNoun FinMap.setNoun))

section Step

variable (E : BEnv FinMap) (idcS idcC pb gb datB datS datC jetB jetS jetC : Noun)
  (datF : Bell → Option (FDatum FinMap)) (J : Bell → Prop)

/-- The hypotheses of the link of the worklist: the gates passed as `dat` and
`jetted` compute the model's (`jetted` on the bells with `J`: the pill's gate may
crash where the model's `jetted` is a total function, and the worklist slams it
only on the callees it touches), `fold` is `&`, no datum has a `%10` at axis `0`. -/
structure BgHyp : Prop where
  dat : ∀ b : Bell, nock (C datB (C b.toNoun datC)) datB = some (unitNoun FDatum.toNoun (datF b))
  datEq : ∀ b, E.dat b = (datF b).map fun d => d.core
  jet : ∀ b : Bell, J b → nock (C jetB (C b.toNoun jetC)) jetB = some (A (if E.jetted b then 0 else 1))
  fold : E.fold = true
  noAx0 : NoAx0Dat E

variable {E idcS idcC pb gb datB datS datC jetB jetS jetC datF J}

/-- The trap of `+know` on the nomm of a datum, with any `res` gate that
computes `res`. -/
theorem BgHyp.kw (H : BgHyp E datB datC jetB jetC datF J) (res : Bell → Sock → Option Bell) (resB resS resC pG : Noun)
    (hres : ∀ b k, nock (C resB (C (C b.toNoun k.toNoun) resC)) resB = (res b k).map Bell.toNoun)
    (subN : Noun) (t : Bell) (d : FDatum FinMap) (hd : datF t = some d) :
    KwAt true E.dat res subN (C datB (C datS datC)) (C (C resB (C resS resC)) pG) d.nomm :=
  kw_trap true E.dat res subN datF datB datS datC resB resS resC pG H.dat H.datEq hres d.nomm
    (H.noAx0 t d.core (by rw [H.datEq, hd]; rfl))

/-- **The sites of `cur`** (`sites:(know ..)`) in the step, with `rest` and
`cur` pushed: `sitesOf`, and the cache that `+know` leaves. -/
theorem bg_sitesOf (H : BgHyp E datB datC jetB jetC datF J) (restN qsN qN jetN : Noun)
    (bak : FinMap Bell Sock) (fix : FinMap Bell Unit) (out : FinMap Bell (FinMap Bell Unit))
    (inn : FinMap Bell (FinMap Bell (List Sock))) (evals grew : Nat) (cur : Bell) (p : Par) : ∃ p' : Par,
    nock (C restN (C cur.toNoun (bgW bgWork qsN qN (bstN ⟨bak, fix, out, inn, evals, grew⟩ p.1) (loob E.frozen)
        (C bgIdcBat (C idcS idcC)) pb (bgG0 gb E.root.toNoun (C datB (C datS datC)) jetN
          (E.vars.toNoun FinMap.setNoun))))) bgSites
      = (sitesOf E ⟨bak, fix, out, inn, evals, grew⟩ cur).map fun sites => C (listN (sites.map siteN)) p'.1 := by
  obtain ⟨p', hs⟩ := bg_sites restN bgWork qsN qN (FinMap.setNoun fix) (out.toNoun FinMap.setNoun)
    (inn.toNoun fun m => m.toNoun socksN) (A evals) (A grew) (loob E.frozen) idcS idcC pb gb E.root.toNoun
    datB datS datC jetN (E.vars.toNoun FinMap.setNoun) E.dat datF H.dat H.datEq bak cur p
    (fun d s hd _ => H.kw idc bgIdcBat idcS idcC p.1 (fun b k => bg_idc idcC b k) s.toNoun cur d hd)
  refine ⟨p', ?_⟩
  simp only [bstN]
  rw [hs]
  unfold sitesOf
  rw [H.fold]
  rcases E.dat cur with _ | d
  · rfl
  simp only [Option.bind_some]
  rcases Treap.get bak cur with _ | s
  · rfl
  simp only [Option.bind_some]
  rcases know true d.nomm s E.dat idc with _ | ⟨n, sites⟩
  · rfl
  rfl

/-- The callees a step from `(cur :: rest, st)` touches have `J`. -/
def TouchJ (E : BEnv FinMap) (J : Bell → Prop) (cur : Bell) (st : BSt FinMap) : Prop :=
  ∀ sites new, sitesOf E st cur = some sites → sites.foldl (newStep E.vars) (some Treap.empty) = some new →
    ∀ c ∈ (Treap.tap (uniIn (Treap.gut st.out cur Treap.empty) (keySet new))).map Prod.fst, J c

/-- A set `Rs` of states of the worklist that every step keeps, from which the
callees a step touches have `J`. -/
structure BgInv (E : BEnv FinMap) (J : Bell → Prop) (Rs : List Bell → FinMap Bell Unit → BSt FinMap → Prop) :
    Prop where
  touch : ∀ cur rest qs st, Rs (cur :: rest) qs st → TouchJ E J cur st
  step : ∀ cur rest qs st r, Rs (cur :: rest) qs st → bakeStep E cur rest qs st = some r → Rs r.1 r.2.1 r.2.2

set_option maxHeartbeats 4000000 in
/-- **One evaluation of the worklist** (`bgStep`): it ends in the pull of the
worklist on the subject of `bakeStep`'s state, and crashes where `bakeStep`
does. -/
theorem bg_step (H : BgHyp E datB datC jetB jetC datF J) (cur : Bell) (rest : List Bell) (qs : FinMap Bell Unit)
    (st : BSt FinMap) (p : Par) (hJ : TouchJ E J cur st) : ∃ p' : Par,
    tailCore bgStep (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) (cur :: rest) qs st p.1)
      = (bakeStep E cur rest qs st).map fun r =>
          bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) r.1 r.2.1 r.2.2 p'.1 := by
  obtain ⟨bak, fix, out, inn, evals, grew⟩ := st
  have hdel := bg_delQs (listN (rest.map Bell.toNoun)) bgWork (listN ((cur :: rest).map Bell.toNoun))
    (bstN ⟨bak, fix, out, inn, evals, grew⟩ p.1) (loob E.frozen) (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun
    (C datB (C datS datC)) (C jetB (C jetS jetC)) (E.vars.toNoun FinMap.setNoun) qs cur
  obtain ⟨p1, hsites⟩ := bg_sitesOf (idcS := idcS) (idcC := idcC) (pb := pb) (gb := gb) (datS := datS) H
    (listN (rest.map Bell.toNoun)) (FinMap.setNoun (Treap.del qs cur))
    (listN ((cur :: rest).map Bell.toNoun)) (C jetB (C jetS jetC)) bak fix out inn evals grew cur p
  refine ⟨p1, ?_⟩
  have hnew := bg_newRoll (listN (rest.map Bell.toNoun)) cur.toNoun bgWork (FinMap.setNoun (Treap.del qs cur))
    (listN ((cur :: rest).map Bell.toNoun)) (bstN ⟨bak, fix, out, inn, evals + 1, grew⟩ p1.1) (loob E.frozen)
    (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun (C datB (C datS datC)) (C jetB (C jetS jetC)) E.vars
  have hkey := fun sitesN => bg_key sitesN (listN (rest.map Bell.toNoun)) cur.toNoun bgWork
    (FinMap.setNoun (Treap.del qs cur)) (listN ((cur :: rest).map Bell.toNoun))
    (bstN ⟨bak, fix, out, inn, evals + 1, grew⟩ p1.1) (loob E.frozen) (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun
    (C datB (C datS datC)) (C jetB (C jetS jetC)) (E.vars.toNoun FinMap.setNoun)
  have hprev := fun nbN newN sitesN => bg_prev nbN newN sitesN (listN (rest.map Bell.toNoun)) bgWork
    (FinMap.setNoun (Treap.del qs cur)) (listN ((cur :: rest).map Bell.toNoun)) (bak.toNoun Sock.toNoun)
    (FinMap.setNoun fix) (C (inn.toNoun fun m => m.toNoun socksN) (C (A (evals + 1)) (C (A grew) p1.1))) (loob E.frozen)
    (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun (C datB (C datS datC)) (C jetB (C jetS jetC))
    (E.vars.toNoun FinMap.setNoun) out cur
  have hout := fun prevN newN sitesN => bg_outPut prevN newN sitesN (listN (rest.map Bell.toNoun)) bgWork
    (FinMap.setNoun (Treap.del qs cur)) (listN ((cur :: rest).map Bell.toNoun)) (bak.toNoun Sock.toNoun)
    (FinMap.setNoun fix) (C (inn.toNoun fun m => m.toNoun socksN) (C (A (evals + 1)) (C (A grew) p1.1))) (loob E.frozen)
    (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun (C datB (C datS datC)) (C jetB (C jetS jetC))
    (E.vars.toNoun FinMap.setNoun) out cur
  have htouched := fun newN sitesN stN => bg_touched newN sitesN (listN (rest.map Bell.toNoun)) cur.toNoun bgWork
    (FinMap.setNoun (Treap.del qs cur)) (listN ((cur :: rest).map Bell.toNoun)) stN (loob E.frozen)
    (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun (C datB (C datS datC)) (C jetB (C jetS jetC))
    (E.vars.toNoun FinMap.setNoun)
  have hroll := fun a2 a3 a5 => bg_touchRoll p1.1 a2 a3 a5 (listN (rest.map Bell.toNoun)) bgWork
    (FinMap.setNoun (Treap.del qs cur)) (listN ((cur :: rest).map Bell.toNoun)) (C bgIdcBat (C idcS idcC)) pb gb
    (C datB (C datS datC)) jetB jetS jetC (E.vars.toNoun FinMap.setNoun) E cur
  have hfresh := fun a1 a2 a3 a4 a5 stN => bg_fresh a1 a2 a3 a4 a5 (listN (rest.map Bell.toNoun)) cur.toNoun bgWork
    (listN ((cur :: rest).map Bell.toNoun)) stN (loob E.frozen) (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun
    (C datB (C datS datC)) (C jetB (C jetS jetC)) (E.vars.toNoun FinMap.setNoun) (Treap.del qs cur)
  have hweld := fun chN a1 a2 a3 a4 a5 stN => bg_weld chN a1 a2 a3 a4 a5 cur.toNoun bgWork
    (FinMap.setNoun (Treap.del qs cur)) (listN ((cur :: rest).map Bell.toNoun)) stN (loob E.frozen)
    (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun (C datB (C datS datC)) (C jetB (C jetS jetC))
    (E.vars.toNoun FinMap.setNoun) rest
  have hgas := fun chN a1 a2 a3 a4 a5 stN => bg_gas chN a1 a2 a3 a4 a5 (listN (rest.map Bell.toNoun)) cur.toNoun bgWork
    (listN ((cur :: rest).map Bell.toNoun)) stN (loob E.frozen) (C bgIdcBat (C idcS idcC)) pb gb E.root.toNoun
    (C datB (C datS datC)) (C jetB (C jetS jetC)) (E.vars.toNoun FinMap.setNoun) (Treap.del qs cur)
  unfold bakeStep
  rw [bgStep_eq, bgTail_eq]
  simp only [bgWS, bstN, tgS, bgW, bgG0, Bell.toNoun, List.map_cons, listN_cons] at hdel hsites hnew hkey hprev hout
  simp only [bgWS, bstN, tgS, bgW, bgG0, Bell.toNoun, List.map_cons, listN_cons] at htouched hroll hfresh hweld hgas ⊢
  rcases hso : sitesOf E ⟨bak, fix, out, inn, evals, grew⟩ cur with _ | sites <;> rw [hso] at hsites
  · simp [tailCore_op7, tailCore_op8, nock_exec, hdel, hsites]
  have hnw := hnew sites
  rcases hnf : sites.foldl (newStep E.vars) (some Treap.empty) with _ | new <;> rw [hnf] at hnw
  · simp [tailCore_op7, tailCore_op8, nock_exec, hdel, hsites, hnw, hnf]
  have hrl := hroll (FinMap.setNoun (Treap.gut out cur Treap.empty)) (FinMap.setNoun (keySet new))
    (listN (sites.map siteN)) new (uniIn (Treap.gut out cur Treap.empty) (keySet new))
    (fun c hc => H.jet c (hJ sites new hso hnf c hc))
    ⟨bak, fix, Treap.put out cur (keySet new), inn, evals + 1, grew⟩
  simp only [bstN, tgS, bgW, bgG0, Bell.toNoun] at hrl
  rcases hrf : ((Treap.tap (uniIn (Treap.gut out cur Treap.empty) (keySet new))).map Prod.fst).foldl
      (touchStep E cur new) (some ([], ⟨bak, fix, Treap.put out cur (keySet new), inn, evals + 1, grew⟩))
    with _ | ⟨changed, ⟨bak3, fix3, out3, inn3, evals3, grew3⟩⟩ <;> rw [hrf] at hrl
  · simp [tailCore_op7, tailCore_op8, tailCore_call, nock_exec, hdel, hsites, hnw, hnf, hkey, hprev, hout, htouched, hrl,
      hrf]
  · simp only [bstN, Option.map_some] at hrl
    simp [tailCore_op7, tailCore_op8, tailCore_call, nock_exec, hdel, hsites, hnw, hnf, hkey, hprev, hout, htouched, hrl,
      hrf, hfresh, hweld, hgas]

/-! ## The worklist -/

theorem bgStep_tail : TailShape bgStep := by
  rw [bgStep_eq, bgTail_eq]
  repeat constructor

/-- The worklist on an empty queue is the end: the print and the final pass. -/
theorem bg_work_nil (qs : FinMap Bell Unit) (st : BSt FinMap) (pN datG jetG : Noun) :
    nock (bgWS E idcS idcC pb gb datG jetG [] qs st pN) bgWork
      = nock (bgWS E idcS idcC pb gb datG jetG [] qs st pN) bgEnd := by
  rw [bgWork_eq]
  simp [nock_exec, bgWS, bgW, eqCode]

/-- The worklist on a queue `cur :: rest` is its step. -/
theorem bg_work_cons (cur : Bell) (rest : List Bell) (qs : FinMap Bell Unit) (st : BSt FinMap) (pN datG jetG : Noun) :
    nock (bgWS E idcS idcC pb gb datG jetG (cur :: rest) qs st pN) bgWork
      = nock (bgWS E idcS idcC pb gb datG jetG (cur :: rest) qs st pN) bgStep := by
  rw [bgWork_eq]
  simp [nock_exec, bgWS, bgW, eqCode]

/-- **One turn of the worklist**: the worklist again on the state of
`bakeStep`, a crash where `bakeStep` crashes. -/
theorem bg_work_step (H : BgHyp E datB datC jetB jetC datF J) (cur : Bell) (rest : List Bell) (qs : FinMap Bell Unit)
    (st : BSt FinMap) (p : Par) (hJ : TouchJ E J cur st) : ∃ p' : Par,
    nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) (cur :: rest) qs st p.1) bgWork
      = (bakeStep E cur rest qs st).bind fun r =>
          nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) r.1 r.2.1 r.2.2 p'.1) bgWork := by
  obtain ⟨p', h⟩ := bg_step (idcS := idcS) (idcC := idcC) (pb := pb) (gb := gb) (datS := datS) (jetS := jetS) H cur rest qs
    st p hJ
  refine ⟨p', ?_⟩
  rw [bg_work_cons, nock_tail bgStep_tail, h]
  cases bakeStep E cur rest qs st with
  | none => rfl
  | some r => simp [bgWS, bgW, nock_exec]

/-- **Where the model's worklist ends, the pill's is the end `bgEnd` on its
state** (the `if` half; induction on the model's fuel). -/
theorem bg_work (H : BgHyp E datB datC jetB jetC datF J) {Rs : List Bell → FinMap Bell Unit → BSt FinMap → Prop}
    (hI : BgInv E J Rs) : ∀ (m : Nat) (q : List Bell) (qs : FinMap Bell Unit)
    (st st' : BSt FinMap) (p : Par), Rs q qs st → bakeLoop E m q qs st = some st' →
    ∃ (qs' : FinMap Bell Unit) (p' : Par), nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) q qs st p.1) bgWork
      = nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) [] qs' st' p'.1) bgEnd
  | 0, _, _, _, _, _, _, h => by simp [bakeLoop] at h
  | m + 1, [], qs, st, st', p, _, h => by
    simp only [bakeLoop, Option.some.injEq] at h
    subst h
    exact ⟨qs, p, bg_work_nil qs st _ _ _⟩
  | m + 1, cur :: rest, qs, st, st', p, hR, h => by
    simp only [bakeLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q1, qs1, st1⟩, hs, hl⟩ := h
    obtain ⟨p1, h1⟩ := bg_work_step (idcS := idcS) (idcC := idcC) (pb := pb) (gb := gb) (datS := datS) (jetS := jetS) H
      cur rest qs st p (hI.touch _ _ _ _ hR)
    obtain ⟨qs', p', hq⟩ := bg_work H hI m q1 qs1 st1 st' p1 (hI.step _ _ _ _ _ hR hs) hl
    refine ⟨qs', p', ?_⟩
    rw [h1, hs]
    exact hq

/-- **Where the pill's worklist returns, the model's ends at some fuel** (the
`only if` half; induction on the pill's evaluation). -/
theorem bg_work_ends (H : BgHyp E datB datC jetB jetC datF J) {Rs : List Bell → FinMap Bell Unit → BSt FinMap → Prop}
    (hI : BgInv E J Rs) : ∀ (n : Nat) (q : List Bell) (qs : FinMap Bell Unit)
    (st : BSt FinMap) (p : Par) (X : Noun), Rs q qs st →
    Fu n (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) q qs st p.1) bgWork X →
    ∃ m st', bakeLoop E m q qs st = some st' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro q qs st p X hR hf
    cases q with
    | nil => exact ⟨1, st, rfl⟩
    | cons cur rest =>
      rw [bgWork_eq] at hf
      obtain ⟨k, s', rfl, hs', hk⟩ := fu_op7 hf
      rw [nock_op0, slot?_one, Option.some.injEq] at hs'
      subst hs'
      obtain ⟨j, rfl, hj⟩ := fu_op6 hk
      have htest : nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) (cur :: rest) qs st p.1)
          (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) = some (A 1) := by
        simp [nock_exec, bgWS, bgW, eqCode]
      rcases hj with ⟨h0, -⟩ | ⟨-, hstep⟩
      · rw [htest] at h0; cases h0
      obtain ⟨core, arm, n', hc, ha, hlt, hx⟩ := tail_fu bgStep_tail _ _ _ hstep
      obtain ⟨p1, h1⟩ := bg_step (idcS := idcS) (idcC := idcC) (pb := pb) (gb := gb) (datS := datS) (jetS := jetS) H cur
        rest qs st p (hI.touch _ _ _ _ hR)
      rw [h1] at hc
      rcases hb : bakeStep E cur rest qs st with _ | ⟨q1, qs1, st1⟩ <;> rw [hb] at hc
      · cases hc
      simp only [Option.map_some, Option.some.injEq] at hc
      subst hc
      have harm : arm = bgWork := by
        simp only [bgWS, bgW, nock_exec, Option.some.injEq] at ha
        exact ha.symm
      subst harm
      obtain ⟨m, st', hm⟩ := ih n' (by omega) q1 qs1 st1 p1 X (hI.step _ _ _ _ _ hR hb) hx
      exact ⟨m + 1, st', by simp [bakeLoop, hb, hm]⟩

/-- **The worklist of `+bake-graph`, from the gate's start**, given the end
`fin` (`bgEnd` on the state the loop ends in, whatever `qs` is left): the
model's loop at the fuel `bakeFuel`, then `fin`.  An equation of options:
the pill's worklist returns exactly where the model's ends. -/
theorem bg_work_bakeFuel (H : BgHyp E datB datC jetB jetC datF J)
    {Rs : List Bell → FinMap Bell Unit → BSt FinMap → Prop} (hI : BgInv E J Rs)
    (h0 : Rs [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E)) (fin : BSt FinMap → Option Noun)
    (p : Par) (hfin : ∀ qs st (p : Par),
      nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) [] qs st p.1) bgEnd
      = fin st) :
    nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) [E.root]
        (Treap.put Treap.empty E.root ()) (bakeInit E) p.1) bgWork
      = (bakeLoop E (bakeFuel E) [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E)).bind fin := by
  rcases hl : bakeLoop E (bakeFuel E) [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) with _ | st'
  · rcases hn : nock (bgWS E idcS idcC pb gb (C datB (C datS datC)) (C jetB (C jetS jetC)) [E.root]
        (Treap.put Treap.empty E.root ()) (bakeInit E) p.1) bgWork with _ | X
    · rfl
    obtain ⟨n, hf⟩ := fu_of_nock hn
    obtain ⟨m, st', hm⟩ := bg_work_ends H hI n _ _ _ p X h0 hf
    rw [bakeLoop_bakeFuel E m st' hm] at hl
    cases hl
  · obtain ⟨qs', p', hq⟩ := bg_work H hI _ _ _ _ st' p h0 hl
    rw [hq, hfin]
    rfl


end Step

end AnaR
end Compiler
end Formalization
