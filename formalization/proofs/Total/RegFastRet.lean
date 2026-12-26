import proofs.Total.RegFastUni
import proofs.Sound.Analysis.PassTidy
import proofs.Sound.Analysis.BakeTotal
import proofs.Sound.Analysis.PokeBake
import proofs.Sound.Analysis.FolHalts

/-!
# What the return of `+register-fast` rests on

The facts about `+darn:so`, the normalization of a template and `+pull:so` that the return of the typed
`+register-fast` (`Regs.registerFast_ret`, `RegFastTyped.lean`) uses, and the two facts about the nouns of jugs that
the links read (`JugOK`, `tapF_set`).

**Where the Hoon can crash, and why it does not on loosely tidy products** (a sock is loosely tidy when
it has `0` under every `|` and no cell cape over an atom; unlike a tidy sock it may hold `[| |]`, for example
`[[| |] 0 0]`):

* `+huge:so` of a stored template against `fore`: both loosely tidy (`huge_tidyLoose`; the stored template is
  tidy, `fore` by `tidyLoose_pullLoop`).
* `?> ?=(^ tem)` (1258): the template of a child is `(darn:so [[& |] batt ~] axis i.socks)` with `i.socks` not
  `%void` and `axis` in the tail: a cell cape `[& c]` over `[batt d]` (`darn_child`).
* `-.data.s` of the normalization: the template is loosely tidy, which means that it has no cell cape over an atom
  (`tidyLoose_darn`, `normCD_tidyLoose`).  It need not be tidy: `+darn:so` conses with `+knit:so`, which keeps
  `[| |]`, so the edit at the axis 6 of `[[& |] batt 0]` with the sock `[| 0]` is `[[& | |] batt 0 0]`.
* `?> &(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))` (1277): the head of the normalized template is `[& batt]`
  with `batt` a cell (`normCD_child`; for a root the whole is known, `normCD_all`).
* `?> (all:ca cape.tem)` (1283) on a root: `normCD_all`.  The path of a child is `[label parent-path]` with a
  parent path that is not `~` (`Pax`), so a child never takes the root branch `?=([* ~] pax)` (1281).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

/-! ## Jugs -/

/-- A jug: a map whose values are sets. -/
def JugOK (a : Noun) : Prop := IsMap mugF a ∧ ∀ k s, Get a k s → IsSet mugF s

theorem jugOK_nil : JugOK (A 0) := ⟨IsMap.nil, fun _ _ h => absurd h Get_atom⟩

/-- `+tap:in` of a set is the list of its members. -/
theorem tapF_set {s : Noun} (h : IsSet mugF s) :
    tapF s (A 0) = some (listN (tapList s)) ∧ ∀ x, x ∈ tapList s ↔ Has s x := by
  refine ⟨?_, mem_tapList_set h⟩
  have := tapF_list (Tree.of_isSet h) []
  rwa [List.append_nil] at this

/-- A cell. -/
def IsCellN (p : Noun) : Prop := ∃ x y, p = C x y

/-! ## The noun of a template -/

/-- The noun of a tidy sock that is not `%void`. -/
def TemOK (t : Noun) : Prop := ∃ k, sockOfNoun? t = some k ∧ Tidy k ∧ k ≠ Sock.void

/-! ## The template of a child and its normalization -/

theorem hed_ne_void {s : Sock} (h : s ≠ Sock.void) : So.hed s ≠ Sock.void := by
  cases s with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.hed, Sock.dunno]

theorem tel_ne_void {s : Sock} (h : s ≠ Sock.void) : So.tel s ≠ Sock.void := by
  cases s with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.tel, Sock.dunno]

theorem knit_ne_void {a b : Sock} (ha : a ≠ Sock.void) (hb : b ≠ Sock.void) : So.knit a b ≠ Sock.void := by
  cases a with
  | void => exact absurd rfl ha
  | mk c d =>
    cases b with
    | void => exact absurd rfl hb
    | mk c' d' =>
      simp [So.knit]

/-- The downward loop of `+darn:so` at an axis that is not `0` gives the upward loop of a sock that is not
`%void`. -/
theorem darnDown_up : ∀ (ax : Nat), 1 ≤ ax → ∀ (one two : Sock) (acc : List (Nat × Sock)),
    one ≠ Sock.void → two ≠ Sock.void →
    ∃ t, t ≠ Sock.void ∧ So.darnDown one ax two acc = some (So.darnUp t acc) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro hax one two acc h1 h2
  rw [So.darnDown]
  split
  · exact ⟨two, h2, rfl⟩
  · rename_i hne
    have hax2 : 2 ≤ ax := by omega
    rw [ite_eq_right (by omega)]
    split
    · obtain ⟨t, ht, e⟩ := ih (mas ax) (mas_lt ax hax2) (mas_pos ax hax2) (So.hed one) two
        ((2, So.tel one) :: acc) (hed_ne_void h1) h2
      refine ⟨So.knit t (So.tel one), knit_ne_void ht (tel_ne_void h1), ?_⟩
      rw [e, darnUp_eq, ite_eq_left rfl]
    · obtain ⟨t, ht, e⟩ := ih (mas ax) (mas_lt ax hax2) (mas_pos ax hax2) (So.tel one) two
        ((3, So.hed one) :: acc) (tel_ne_void h1) h2
      refine ⟨So.knit (So.hed one) t, knit_ne_void (hed_ne_void h1) ht, ?_⟩
      rw [e, darnUp_eq, ite_eq_right (by decide)]

/-- **The template of a child** (Hoon 1245): the parent's template `i` put into `[[& |] batt ~]` at an axis of the
tail is a cell cape `[& c]` over `[batt d]`. -/
theorem darn_child {axis : Nat} (h1 : 1 < axis) (h3 : cap axis = 3) (b : Noun) {i : Sock} (hi : i ≠ Sock.void) :
    ∃ c d, So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))) axis i = some (Sock.mk (Cape.cell Cape.yes c) (C b d)) := by
  unfold So.darn
  rw [ite_eq_right (by omega), ite_eq_right (by simp [hi])]
  rw [So.darnDown, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨t, ht, e⟩ := darnDown_up (mas axis) (mas_pos axis (by omega))
    (So.tel (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0)))) i
    [(3, So.hed (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))))] (tel_ne_void (by simp)) hi
  rw [e]
  cases t with
  | void => exact absurd rfl ht
  | mk c d => exact ⟨c, d, by simp [So.darnUp, So.hed, So.knit, Ca.con]⟩

/-- The normalization of a sock that is known whole is the sock, with the cape `&`. -/
theorem normCD_all : ∀ (c : Cape) (d : Noun), Ca.all c = true → TidyLooseC c d → normCD c d = some (Cape.yes, d)
  | Cape.no, _, h, _ => by simp [Ca.all] at h
  | Cape.yes, _, _, _ => rfl
  | Cape.cell _ _, Noun.atom _, _, ht => absurd ht id
  | Cape.cell l r, Noun.cell x y, h, ht => by
    simp only [Ca.all, Bool.and_eq_true] at h
    simp [normCD, normCD_all l x h.1 ht.1, normCD_all r y h.2 ht.2]

/-- The normalization of the template of a child: the head is still `[& batt]`. -/
theorem normCD_child {c : Cape} {b d : Noun} (ht : TidyLooseC c d) :
    ∃ n, normCD (Cape.cell Cape.yes c) (C b d) = some n ∧ So.hed (Sock.mk n.1 n.2) = Sock.mk Cape.yes b := by
  obtain ⟨r, hr⟩ := normCD_tidyLoose ht
  by_cases e : Cape.yes = r.1
  · exact ⟨(Cape.yes, C b r.2), by simp [normCD, hr, ← e], rfl⟩
  · refine ⟨(Cape.cell Cape.yes r.1, C b r.2), ?_, rfl⟩
    simp [normCD, hr, e]

/-! ## `+pull:so` -/

/-- `+pull:so` of a sock with a noun has a noun. -/
theorem pullLoop_mk : ∀ (axe : Nat) (c : Cape) (d : Noun), ∃ c' d', So.pullLoop c d axe = Sock.mk c' d' := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro c d
  rw [So.pullLoop.eq_def]
  split
  · exact ⟨_, _, rfl⟩
  · rename_i h
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · split <;> split <;> exact ih _ (mas_lt axe (by omega)) _ _

/-! ## The templates of `core` -/

theorem temsOK_of_has : ∀ (q : Noun), (∀ x, Has q x → TemOK x) → TemsOK q
  | Noun.cell n (Noun.cell l r), h => by
    simp only [TemsOK]
    obtain ⟨k, hk, ht, -⟩ := h n (has_node.2 (Or.inl rfl))
    exact ⟨⟨k, hk, ht⟩, temsOK_of_has l (fun x hx => h x (has_node.2 (Or.inr (Or.inl hx)))),
      temsOK_of_has r (fun x hx => h x (has_node.2 (Or.inr (Or.inr hx))))⟩
  | Noun.atom _, _ => by simp [TemsOK]
  | Noun.cell _ (Noun.atom _), _ => by simp [TemsOK]

theorem coreOK_of_get : ∀ (a : Noun), (∀ k s, Get a k s → TemsOK s) → CoreOK a
  | Noun.cell (Noun.cell p q) (Noun.cell l r), h => by
    simp only [CoreOK]
    exact ⟨h p q Get.here, coreOK_of_get l (fun k s hk => h k s (Get.left hk)),
      coreOK_of_get r (fun k s hk => h k s (Get.right hk))⟩
  | Noun.atom _, _ => by simp [CoreOK]
  | Noun.cell (Noun.atom _) _, _ => by simp [CoreOK]
  | Noun.cell (Noun.cell _ _) (Noun.atom _), _ => by simp [CoreOK]

end Formalization.SkaModel.Total
