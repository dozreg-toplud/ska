import proofs.Link.Entries.WorkArms

namespace Formalization.Link.Entries.Work
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck SkaModel.Nary

noncomputable section
abbrev SetB := FinMap Bell Unit
abbrev Rev := FinMap Bell SetB
abbrev Bodies := FinMap Bell (Straight TM)

def diff (rev : Rev) (b : Bell) (q : List Bell) :=
  Treap.dif (getJuB rev b) (Treap.silt q)

def more (rev : Rev) (b : Bell) (q : List Bell) :=
  (Treap.tap (diff rev b q)).map Prod.fst

theorem more_spec (rev : Rev) (b : Bell) (q : List Bell) (a : Bell) :
    a ∈ more rev b q ↔ Treap.has (getJuB rev b) a = true ∧ a ∉ q := by
  unfold more diff
  rw [Bake.mem_tap_keys, Treap.has_iff, Treap.get_dif, Treap.has_iff (getJuB rev b) a]
  by_cases h : a ∈ q <;> simp [Treap.has_silt, h]
theorem enc_of_decode {κ : Type} [TKey κ] {kn : Noun} {k : κ} (h : FinMap.decode? (κ := κ) kn = some k) :
    TKey.enc k = kn := by
  unfold FinMap.decode? at h
  by_cases hx : ∃ k' : κ, TKey.enc k' = kn
  · rw [dite_eq_left hx] at h
    cases h
    exact Classical.choose_spec hx
  · rw [dite_eq_right hx] at h
    cases h

theorem finTap_pairwise {κ ν : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ ν) :
    (Treap.tap m).Pairwise (fun x y : κ × ν =>
      TKey.enc x.1 ≠ TKey.enc y.1 ∧ gorF mugF (TKey.enc y.1) (TKey.enc x.1) = true) := by
  show (FinMap.tap m).Pairwise _
  unfold FinMap.tap
  refine List.Pairwise.filterMap _ ?_ (tapList_pairwise (FinMap.isMap_toNoun (fun _ => A 0) m))
  intro a a' hR b hb b' hb'
  obtain ⟨kx, vx, ky, vy, rfl, rfl, ne, g⟩ := hR
  simp only [FinMap.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb hb'
  obtain ⟨k, hk, v, -, rfl⟩ := hb
  obtain ⟨k', hk', v', -, rfl⟩ := hb'
  rw [enc_of_decode hk, enc_of_decode hk']
  exact ⟨ne, g⟩

theorem more_nodup (rev : Rev) (b : Bell) (q : List Bell) (h : q.Nodup) :
    (more rev b q ++ q).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_, h, fun a ha x hx e => ((more_spec _ _ _ _).mp ha).2 (e ▸ hx)⟩
  unfold more
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h e => h.1 (congrArg TKey.enc e)) (finTap_pairwise _)

theorem pending_del (b : Bell) (q : List Bell) (h : (b :: q).Nodup) :
    Treap.setNoun (Treap.del (Treap.silt (b :: q) : SetB) b) = Treap.setNoun (Treap.silt q : SetB) := by
  apply fs_eq _ (fs_isSet _)
  intro kn
  rw [fs_has]
  refine exists_congr fun k => and_congr_left fun _ => ?_
  rw [Bake.has_del, Treap.has_silt, Treap.has_silt, List.mem_cons]
  have hn := (List.nodup_cons.mp h).1
  by_cases e : k = b <;> simp [e, hn]

theorem pending_uni (rev : Rev) (b : Bell) (q : List Bell) (a : Bell) :
    Treap.has (Treap.silt (more rev b q ++ q) : SetB) a =
      (Treap.has (Treap.silt q : SetB) a || Treap.has (diff rev b q) a) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Treap.has_silt, Treap.has_silt, List.mem_append,
    more, Bake.mem_tap_keys, or_comm]

open Trim
attribute [local irreducible] corB6 corLib layer2
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def discoverFrame (long : Noun) (cache : CacheX) (raw : Bodies) (rev : Rev)
    (order todo : List Bell) :=
  C discoverBody (C (listNoun Bell.toNoun order) (C (jugN rev) (C (FinMap.toNoun Straight.toNoun raw)
    (C compileNaryFol (C (listNoun Bell.toNoun todo) (compilerCtx long cache))))))

def queueFrame (long : Noun) (cache : CacheX) (raw : Bodies) (rev : Rev)
    (order q : List Bell) :=
  C queueBody (C (Treap.setNoun (Treap.silt q : SetB)) (C (listNoun Bell.toNoun q)
    (discoverFrame long cache raw rev order [])))

def queueRun (long : Noun) (cache : CacheX) (raw : Bodies) (rev : Rev)
    (order q : List Bell) := nock (queueFrame long cache raw rev order q) queueBody

def save (c : CacheX) (b : Bell) (out : Straight TM) : CacheX :=
  { c with nary := Treap.put c.nary b out }

def mark (c : CacheX) (b : Bell) (v : SetN) : CacheX :=
  { c with rest := { c.rest with live := Treap.put c.rest.live b v } }

variable (long : Noun) (c : CacheX) (raw : Bodies) (rev : Rev) (order : List Bell)

theorem queue_nil : queueRun long c raw rev order [] = some (cacheNoun c) := by
  unfold queueRun
  conv => lhs; arg 2; unfold queueBody
  simp [queueFrame, discoverFrame, compilerCtx, gSt, listNoun, nock_exec]

theorem queue_step (b : Bell) (q : List Bell) (hn : (b :: q).Nodup)
    (s out : Straight TM) (old v : SetN)
    (hr : Treap.get raw b = some s) (hl : Treap.get c.rest.live b = some old)
    (ht : returns trimFol (sample s c.rest.live (A 1)) optimizeContext
      (C (FinMap.setNoun v) out.toNoun)) :
    queueRun long c raw rev order (b :: q) =
      if FinMap.setNoun v = FinMap.setNoun old then queueRun long (save c b out) raw rev order q
      else queueRun long (mark (save c b out) b v) raw rev order (more rev b q ++ q) := by
  have hd := nock_of_minkR (delInT_link libP (Treap.silt (b :: q) : SetB) b (A 0) [])
  rw [pending_del b q hn] at hd
  have hg := nock_of_minkR (gotByB_link libP Straight.toNoun raw b s (A 0) [] hr)
  have ho := nock_of_minkR (gotByB_link libP FinMap.setNoun c.rest.live b old (A 0) [] hl)
  have hp := nock_of_minkR (putByB_link libP Straight.toNoun c.nary b out (A 0) [])
  have hv := nock_of_minkR (putByB_link libP FinMap.setNoun c.rest.live b v (A 0) [])
  have hj := nock_of_minkR (getJuT_link libP (fun s : SetB => Treap.setNoun s) rev b ju.battery (A 0) [])
  rw [getJuT_set] at hj
  have hf := nock_of_minkR (difInT_link libP (getJuB rev b) (Treap.silt q : SetB) (A 0) [])
  have hu := nock_of_minkR (uniInT_link libP (Treap.silt q : SetB) (diff rev b q)
    (Treap.silt (more rev b q ++ q)) (A 0) [] (pending_uni rev b q))
  have ha := nock_of_minkR (tapInT_link libP (diff rev b q) layer2 (A 0) [])
  have hw := nock_of_minkR (weld_link libP Bell.toNoun (more rev b q) q layer2 (A 0) [])
  change nock (C in.del.battery (C b.toNoun (C in.battery (C (Treap.setNoun (Treap.silt (b :: q) : SetB)) layer2)))) _ = _ at hd
  change nock (C ju.get.battery (C b.toNoun (C ju.battery (C (jugN rev) layer2)))) _ = _ at hj
  change _ = some (Treap.setNoun (diff rev b q)) at hf
  change _ = some (listNoun Bell.toNoun (more rev b q)) at ha
  unfold returns sample liveN at ht
  unfold queueRun
  conv => lhs; arg 2; unfold queueBody
  simp [queueFrame, discoverFrame, compilerCtx, gSt, save, mark, cacheNoun, listNoun, nock_exec,
    lib_layer2, lib_optimizeContext, trim_at, trim_gate, ht, by.arm_at, by_arm, by.got.arm_at,
    got_arm, by.put.arm_at, put_arm, hg, ho, hp, in.arm_at, in.del.arm_at, hd]
  split <;> simp [nock_exec, lib_layer2, hv, by.arm_at, by_arm, by.put.arm_at, put_arm, in.arm_at,
    ju.arm_at, ju.get.arm_at, hj, in.dif.arm_at, hf, in.uni.arm_at, uni_in_arm, hu,
    in.tap.arm_at, ha, weld.arm_at, weld_arm, hw]

theorem mask_eq (u v : SetN) : FinMap.setNoun u = FinMap.setNoun v ↔ mask u = mask v := by
  change HoonSet.toNoun u = HoonSet.toNoun v ↔ _
  constructor
  · intro he
    funext i
    have h := cs_has u (A i)
    rw [he, cs_has] at h
    rw [Bool.eq_iff_iff, mask, mask, decide_eq_true_iff, decide_eq_true_iff]
    simpa [A] using h.symm
  · intro he
    apply isSet_ext (cs_isSet _) (cs_isSet _)
    intro kn
    rw [cs_has,cs_has]
    refine exists_congr fun k => and_congr_left fun _ => ?_
    have e := Bool.eq_iff_iff.mp (congrFun he k)
    simpa [mask] using e

theorem mark_masks (b : Bell) (v : SetN) (a : Bell) :
    masks (mark c b v).rest.live a = if a = b then mask v else masks c.rest.live a := by
  simp only [mark, masks, Treap.get_put]
  by_cases h : a = b <;> simp only [h, ↓reduceIte]

end
end Formalization.Link.Entries.Work
