import IGBlueprint.Lib.N72_7FinFplLft

/-!
# Node 72.7, `AngleStep`: words with the same marks and the same sums

`Wq v v'`: the two words have the same lists of positions, and at every position the same sum of weights. Such words have the same order, readiness, sums, heights,
sites; the relation is kept by a turn (`wq_turn`) and by a flow (`wq_reword`), and after a walk the words are equal (`root_eq`). `stage_eq`: two regular strands of such
words with the same path are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kan

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {v v' : Word} {a a' : Stage}

/-- The same positions, and the same sums of the weights at each position. -/
structure Wq (v v' : Word) : Prop where
  pos : ∀ s : Side, (v.atSide s).map Prod.fst = (v'.atSide s).map Prod.fst
  sum : ∀ (s : Side) (f : ℝ → ℝ), ((v.atSide s).map fun m => f m.1 * m.2).sum = ((v'.atSide s).map fun m => f m.1 * m.2).sum

theorem Wq.refl (v : Word) : Wq v v := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Wq.symm (h : Wq v v') : Wq v' v := ⟨fun s => (h.pos s).symm, fun s f => (h.sum s f).symm⟩

theorem Wq.len (h : Wq v v') (s : Side) : (v.atSide s).length = (v'.atSide s).length := by
  have := congrArg List.length (h.pos s)
  simpa using this

theorem Wq.get (h : Wq v v') (s : Side) {i : ℕ} (h1 : i < (v.atSide s).length) (h2 : i < (v'.atSide s).length) :
    ((v.atSide s)[i]).1 = ((v'.atSide s)[i]).1 := by
  have h3 := List.getElem_of_eq (h.pos s) (i := i) (by simpa using h1)
  simpa using h3

theorem Wq.ite (h : Wq v v') (s : Side) (p : ℝ → Prop) [DecidablePred p] :
    ((v.atSide s).map fun m => if p m.1 then m.2 else 0).sum = ((v'.atSide s).map fun m => if p m.1 then m.2 else 0).sum := by
  have h1 := h.sum s fun x => if p x then 1 else 0
  simpa only [ite_mul, one_mul, zero_mul] using h1

theorem Wq.cum (h : Wq v v') (s : Side) (r : ℝ) : v.cum s r = v'.cum s r := by
  rw [N61_1.cum_eq, N61_1.cum_eq]
  exact h.ite s fun x => |x| ≤ r

theorem Wq.heights (h : Wq v v') (k : ℝ) : v.heights k = v'.heights k := by
  funext x
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  have h1 := h.ite .left fun y => x < y
  have h2 := h.ite .right fun y => y ≤ x
  have h1 : (v.left.map fun m => if x < m.1 then m.2 else 0).sum = (v'.left.map fun m => if x < m.1 then m.2 else 0).sum := h1
  have h2 : (v.right.map fun m => if m.1 ≤ x then m.2 else 0).sum = (v'.right.map fun m => if m.1 ≤ x then m.2 else 0).sum := h2
  rw [h1, h2]

theorem mem_sites {s : Side} {x : ℝ} : x ∈ v.sites s ↔ x ∈ (v.atSide s).map Prod.fst := by
  simp [Word.sites]

theorem Wq.sites (h : Wq v v') (s : Side) : v.sites s = v'.sites s := by
  ext x; rw [mem_sites, mem_sites, h.pos s]

theorem Wq.breaks (h : Wq v v') : v.breaks = v'.breaks := by
  unfold Word.breaks
  rw [List.map_append, List.map_append, show v.left.map Prod.fst = v'.left.map Prod.fst from h.pos .left,
    show v.right.map Prod.fst = v'.right.map Prod.fst from h.pos .right]

theorem root_eq (h : Wq v v') (k y : ℝ) : v.atNewRoot k y = v'.atNewRoot k y := by
  unfold Word.atNewRoot
  rw [h.heights, h.breaks]

theorem forward_eq (h : Wq v v') (s : Side) : Outward.forward v s = Outward.forward v' s := by
  unfold Outward.forward
  rw [h.cum]

theorem vertex_eq (h : Wq v v') (s : Side) : Outward.lengthToVertex v s = Outward.lengthToVertex v' s := by
  unfold Outward.lengthToVertex
  rw [h.sites]

/-- A turn keeps the relation. -/
theorem wq_turn (h : Wq v v') (k δ : ℝ) : Wq (turnW k v δ) (turnW k v' δ) := by
  refine ⟨fun s => ?_, fun s f => ?_⟩
  · have := h.pos s
    cases s
    · exact congrArg (List.cons (0 : ℝ)) this
    · exact congrArg (List.cons (0 : ℝ)) this
  · have := h.sum s f
    cases s
    · exact congrArg (fun x => f 0 * -(δ * chi k / lam k) + x) this
    · exact congrArg (fun x => f 0 * (δ * chi k / lam k) + x) this

theorem Wq.ordered (h : Wq v v') (ho : v.ordered) : v'.ordered := by
  rw [N7_1K.ordered_iff] at ho ⊢
  have hL : v.left.map Prod.fst = v'.left.map Prod.fst := h.pos .left
  have hR : v.right.map Prod.fst = v'.right.map Prod.fst := h.pos .right
  have e1 : ∀ l : Marks, l.Pairwise (fun a b => b.1 ≤ a.1) ↔ (l.map Prod.fst).Pairwise fun a b => b ≤ a := fun l =>
    (List.pairwise_map (R := fun a b : ℝ => b ≤ a) (f := Prod.fst)).symm
  have e2 : ∀ l : Marks, l.Pairwise (fun a b => a.1 ≤ b.1) ↔ (l.map Prod.fst).Pairwise fun a b => a ≤ b := fun l =>
    (List.pairwise_map (R := fun a b : ℝ => a ≤ b) (f := Prod.fst)).symm
  have e3 : ∀ (l : Marks) (p : ℝ → Prop), (∀ m ∈ l, p m.1) ↔ ∀ x ∈ l.map Prod.fst, p x := fun l p => by simp
  rw [e1, e2, e3 _ fun x => x ≤ 0, e3 _ fun x => 0 ≤ x] at ho ⊢
  rwa [← hL, ← hR]

theorem Wq.ready (h : Wq v v') : v.ready ↔ v'.ready := by
  rw [ready_iff, ready_iff]
  constructor
  · exact fun h1 => ⟨h.ordered h1.1, fun s => by rw [← h.cum]; exact h1.2 s⟩
  · exact fun h1 => ⟨h.symm.ordered h1.1, fun s => by rw [h.cum]; exact h1.2 s⟩

/-- Marks at the same position have the same image. -/
theorem mark (h : Reg v a) (h' : Reg v' a') (hW : a.W = a'.W) (hl : a.life = a'.life) (h0 : 0 < a.life) (s : Side) {i j : ℕ} (hi : i < (v.atSide s).length)
    (hj : j < (v'.atSide s).length) (hx : ((v.atSide s)[i]).1 = ((v'.atSide s)[j]).1) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) : a.V s i t = a'.V s j t := by
  have hD : a.toDrive.realDriver = a'.toDrive.realDriver := by unfold Drive.realDriver; rw [hW]
  have h1 : ∀ r : ℝ≥0, (r : ℝ≥0∞) < a.life → a.V s i r = a'.V s j r := fun r hr => by
    have hr' : (r : ℝ≥0∞) < a'.life := hl ▸ hr
    cases s
    · have e1 := left_img h.fr.1 h.tr hr ⟨i, hi⟩
      have e2 := left_img h'.fr.1 h'.tr hr' ⟨j, hj⟩
      have hx : v.xL ⟨i, hi⟩ = v'.xL ⟨j, hj⟩ := hx
      rw [hx, hD, ← e2] at e1
      exact e1
    · have e1 := right_img h.fr.1 h.zero h.tr hr ⟨i, hi⟩
      have e2 := right_img h'.fr.1 h'.zero h'.tr hr' ⟨j, hj⟩
      have hx : v.xR ⟨i, hi⟩ = v'.xR ⟨j, hj⟩ := hx
      rw [hx, hD, ← e2] at e1
      exact e1
  rcases ht.lt_or_eq with h2 | h2
  · exact h1 t h2
  · refine eq_upto (h.fr.2.1 s i) (h'.fr.2.1 s j) h1 ?_ ht
    rw [← h2] at h0
    exact_mod_cast h0

/-- **Two regular strands of the two words with the same path data are equal.** -/
theorem stage_eq (hq : Wq v v') (h : Reg v a) (h' : Reg v' a') (h0 : 0 < a.life) (hs : N8_3Fin.Same a a') : a = a' := by
  obtain ⟨hl, hη, hW⟩ := hs
  have hle : ∀ (s : Side) (i : ℕ) (t : ℝ≥0), (t : ℝ≥0∞) ≤ a.life → a.V s i t = a'.V s i t := fun s i t ht => by
    by_cases hi : i < (v.atSide s).length
    · have hi' := hi
      rw [hq.len] at hi'
      exact mark h h' hW hl h0 s hi hi' (hq.get s hi hi') ht
    · have hi := not_lt.1 hi
      rw [h.fr.2.2.1 s i hi, h'.fr.2.2.1 s i (by rwa [← hq.len])]
  refine N4_1Stage.stage_ext hW ?_ hl hη
  funext s i t
  rcases le_total (t : ℝ≥0∞) a.life with ht | ht
  · exact hle s i t ht
  · have ht2 : a.life ≠ ⊤ := fun e => by rw [e, top_le_iff] at ht; exact ENNReal.coe_ne_top ht
    rw [(h.fr.2.2.2 t ht).2 s i, (h'.fr.2.2.2 t (hl ▸ ht)).2 s i, ← hl]
    exact hle s i _ (ENNReal.coe_toNNReal ht2).le

/-- The new word is the old one, with the positions changed by a function of the position. -/
theorem reword_side (h : Reg v a) (hq : Wq v v') (h0 : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (s : Side) :
    ∃ F : ℝ → ℝ, (a.reword v t).atSide s = (v.atSide s).map (fun m => (F m.1, m.2)) ∧ (a.reword v' t).atSide s = (v'.atSide s).map fun m => (F m.1, m.2) := by
  classical
  let F : ℝ → ℝ := fun x => if hx : ∃ i : Fin (v.atSide s).length, ((v.atSide s)[i]).1 = x then a.V s hx.choose t - a.W t else 0
  have h1 : ∀ i (hi : i < (v.atSide s).length), F ((v.atSide s)[i]).1 = a.V s i t - a.W t := fun i hi => by
    have hx : ∃ j : Fin (v.atSide s).length, ((v.atSide s)[j]).1 = ((v.atSide s)[i]).1 := ⟨⟨i, hi⟩, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left hx, mark h h rfl rfl h0 s hx.choose.2 hi hx.choose_spec ht]
  have h2 : ∀ i (hi : i < (v'.atSide s).length), F ((v'.atSide s)[i]).1 = a.V s i t - a.W t := fun i hi => by
    have hi' := hi
    rw [← hq.len] at hi'
    rw [← hq.get s hi' hi, h1 i hi']
  refine ⟨F, ?_, ?_⟩
  · refine List.ext_getElem (by cases s <;> simp [Word.atSide, Side.select, Stage.reword]) fun i i1 i2 => ?_
    have hi : i < (v.atSide s).length := by simpa using i2
    rw [List.getElem_map, h1 i hi]
    cases s <;> simp [Word.atSide, Side.select, Stage.reword, Drive.left, Drive.right, Word.ρL, Word.ρR]
  · refine List.ext_getElem (by cases s <;> simp [Word.atSide, Side.select, Stage.reword]) fun i i1 i2 => ?_
    have hi : i < (v'.atSide s).length := by simpa using i2
    rw [List.getElem_map, h2 i hi]
    cases s <;> simp [Word.atSide, Side.select, Stage.reword, Drive.left, Drive.right, Word.ρL, Word.ρR]

/-- **A flow keeps the relation.** -/
theorem wq_reword (h : Reg v a) (hq : Wq v v') (h0 : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) : Wq (a.reword v t) (a.reword v' t) := by
  refine ⟨fun s => ?_, fun s f => ?_⟩ <;> obtain ⟨F, e1, e2⟩ := reword_side h hq h0 ht s <;> rw [e1, e2, List.map_map, List.map_map]
  · have h1 := congrArg (List.map F) (hq.pos s)
    rwa [List.map_map, List.map_map] at h1
  · exact hq.sum s fun x => f (F x)

end IGBlueprint.Lib.N72_7Fin.Kan
