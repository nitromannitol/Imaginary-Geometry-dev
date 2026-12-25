import MoT.S08JDef

/-!
# Piece 8j, part E: what is known of the exploration at the time `T`

The lemmas `*_aux` are for one σ-algebra on `Ω`, in which the marked driver through the time `T` and the good event are measurable.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7 Anc8 Sk08

attribute [local irreducible] flR gD jD

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {a : Ω → PlaneRay} {Γ : Set Ω}

theorem Ray.contM {a : PlaneRay} (H : Ray a) : Continuous (mark a) := H.contP.prodMk H.contX

/-! ### The separation and the block ends -/

section Sep
variable (hG : ∀ ω ∈ Γ, Ray (a ω))
include hG

theorem sepO_cont (ω : Ω) : Continuous fun t => sepO a Γ t ω := by
  unfold sepO
  by_cases h : ω ∈ Γ
  · simp only [h, ite_true]; exact (hG ω h).sep_cont.comp NNReal.continuous_coe
  · simp only [h, ite_false]; exact continuous_const

omit hG in
theorem sepO_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ sepO a Γ t ω := by
  unfold sepO; split_ifs
  exacts [norm_nonneg _, le_rfl]

theorem sepO_zeros (ω : Ω) (u : ℝ≥0) : ∃ t, u ≤ t ∧ sepO a Γ t ω = 0 := by
  by_cases h : ω ∈ Γ
  · obtain ⟨v, hv, hvu⟩ := (hG ω h).early (-(u : ℝ))
    have h0 : 0 ≤ -v := by linarith [u.coe_nonneg]
    refine ⟨⟨-v, h0⟩, NNReal.coe_le_coe.1 (by show (u : ℝ) ≤ -v; linarith), ?_⟩
    simp only [sepO, h, ite_true]
    exact ((hG ω h).sep_zero _).2 (by show - -v ∈ _; rwa [neg_neg])
  · exact ⟨u, le_rfl, by simp only [sepO, h, ite_false]⟩

omit mΩ hG in
theorem mem_of_sep {t : ℝ≥0} {ω : Ω} (h : 0 < sepO a Γ t ω) : ω ∈ Γ := by
  by_contra hn; simp only [sepO, hn, ite_false, lt_irrefl] at h

theorem sepO_zero_iff {t : ℝ≥0} {ω : Ω} (h : ω ∈ Γ) : sepO a Γ t ω = 0 ↔ -(t : ℝ) ∈ collisions (a ω) := by
  simp only [sepO, h, ite_true]; exact (hG ω h).sep_zero t

theorem stopO_zero (ω : Ω) : stopO a Γ 0 ω = firstAt (fun t => sepO a Γ t ω) 0 := by
  rw [stopO, Nat.cast_zero, add_zero]; exact firstAt_zero (sepO_cont hG ω) (sepO_zeros hG ω)

theorem stopO_sep (j : ℕ) (ω : Ω) : sepO a Γ (stopO a Γ j ω) ω = 0 := (firstAt_mem (sepO_cont hG ω) (sepO_zeros hG ω) _).2

end Sep

theorem known_mark (ha : Measurable a) (hΓ : MeasurableSet Γ) (T : ℝ≥0) (r : ℝ) (hr : -(T : ℝ) ≤ r) :
    Measurable[infoF ha hΓ T] fun ω => mark (a ω) r :=
  ((measurable_mark hr).comp (comap_measurable a)).mono (driven_le_info ha hΓ T) le_rfl

theorem sepO_aux (hΓ : MeasurableSet Γ) {t : ℝ≥0} (hm : Measurable fun ω => mark (a ω) (-(t : ℝ))) : Measurable (sepO a Γ t) := by
  refine Measurable.ite hΓ ?_ measurable_const
  simp only [sepR_eq]
  exact (measurable_const.sub (S03F1.continuous_cis.measurable.comp (measurable_snd.comp hm).neg)).norm

theorem adapted_sepO (ha : Measurable a) (hΓ : MeasurableSet Γ) (t : ℝ≥0) : Measurable[infoF ha hΓ t] (sepO a Γ t) :=
  @sepO_aux Ω (infoF ha hΓ t) a Γ (good_info ha hΓ t) t (known_mark ha hΓ t _ le_rfl)

theorem stopO_meas (ha : Measurable a) (hΓ : MeasurableSet Γ) (hG : ∀ ω ∈ Γ, Ray (a ω)) (j : ℕ) (t : ℝ≥0) :
    MeasurableSet[infoF ha hΓ t] {ω | stopO a Γ j ω ≤ t} := by
  have h0 := isStoppingTime_firstAt (𝓕 := infoF ha hΓ) (f := fun ω t => sepO a Γ t ω) (sepO_cont hG) (fun ω t => sepO_nonneg t ω)
    (sepO_zeros hG) (adapted_sepO ha hΓ) (τ := fun _ => 0) fun t => @MeasurableSet.const _ (infoF ha hΓ t) _
  exact isStoppingTime_firstAt (𝓕 := infoF ha hΓ) (f := fun ω t => sepO a Γ t ω) (sepO_cont hG) (fun ω t => sepO_nonneg t ω)
    (sepO_zeros hG) (adapted_sepO ha hΓ) (stop_add h0 j) t

/-! ### Joint measurability -/

section Aux
variable {T : ℝ≥0} (hΓ : MeasurableSet Γ) (hG : ∀ ω ∈ Γ, Ray (a ω)) (hm : ∀ r : ℝ, -(T : ℝ) ≤ r → Measurable fun ω => mark (a ω) r)
include hΓ hG hm

theorem path_aux : Measurable fun p : Iic T × Ω => pathO a Γ p.1 p.2 := measurable_path hΓ (fun ω h => (hG ω h).contM) hm

theorem map_aux {z : ℂ} (hz : z ∈ D) :
    Measurable fun p : (Iic T × Iic T) × Ω => if (p.1.1 : ℝ≥0) ≤ p.1.2 then mapO a Γ p.1.1 p.1.2 p.2 z else 0 := by
  have hs : Measurable fun p : (Iic T × Iic T) × Ω => ((p.1.1 : ℝ≥0) : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
  have ht : Measurable fun p : (Iic T × Iic T) × Ω => ((p.1.2 : ℝ≥0) : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  have hp : Measurable fun p : (Iic T × Iic T) × Ω => pathO a Γ p.1.2 p.2 :=
    (path_aux hΓ hG hm).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h1 : Measurable fun p : (Iic T × Iic T) × Ω => (pathO a Γ p.1.2 p.2, (((p.1.2 : ℝ≥0) : ℝ) - ((p.1.1 : ℝ≥0) : ℝ)).toNNReal, z) :=
    hp.prodMk ((ht.sub hs).real_toNNReal.prodMk measurable_const)
  have h2 : Measurable fun p : (Iic T × Iic T) × Ω =>
      flR (pathO a Γ p.1.2 p.2) (((p.1.2 : ℝ≥0) : ℝ) - ((p.1.1 : ℝ≥0) : ℝ)).toNNReal z :=
    Measurable.comp (g := fun x : C(ℝ≥0, ℂ × ℝ) × (ℝ≥0 × ℂ) => flR x.1 x.2.1 x.2.2) measurable_flR h1
  have hle : MeasurableSet {p : (Iic T × Iic T) × Ω | (p.1.1 : ℝ≥0) ≤ p.1.2} :=
    measurableSet_le (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)) (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  have hΓ' : MeasurableSet {p : (Iic T × Iic T) × Ω | p.2 ∈ Γ} := measurable_snd hΓ
  have h3 : Measurable fun p : (Iic T × Iic T) × Ω => if (p.1.1 : ℝ≥0) ≤ p.1.2 then
      (if p.2 ∈ Γ then flR (pathO a Γ p.1.2 p.2) (((p.1.2 : ℝ≥0) : ℝ) - ((p.1.1 : ℝ≥0) : ℝ)).toNNReal z else z) else 0 :=
    Measurable.ite hle (Measurable.ite hΓ' h2 measurable_const) measurable_const
  refine (congrArg Measurable (funext fun p => ?_)).mp h3
  by_cases hω : p.2 ∈ Γ
  · simp only [mapO, pathO, hω, ite_true]
    rw [flR_eq (hG _ hω).gen (pathR_eq (hG _ hω).contM _) _ hz]; rfl
  · simp only [mapO, hω, ite_false]; rfl

variable {τ : Ω → ℝ≥0} (hτ : ∀ t ≤ T, MeasurableSet {ω | τ ω ≤ t})
include hτ

omit hΓ hG hm in
/-- After a stopping time, jointly. -/
theorem after_aux {X : Type*} [MeasurableSpace X] {s : X → ℝ≥0} (hs : Measurable s) (hsT : ∀ x, s x ≤ T) {q : X → Ω} (hq : Measurable q) :
    MeasurableSet {x | τ (q x) ≤ s x} := by
  have e : {x | τ (q x) ≤ s x} = {x | τ (q x) ≤ T} ∩ {x | min (τ (q x)) T ≤ s x} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h.trans (hsT x), (min_le_left _ _).trans h⟩, fun h => by rw [min_eq_left h.1] at h; exact h.2⟩
  rw [e]
  exact (hq (hτ T le_rfl)).inter (measurableSet_le ((measurable_min_of_le hτ).comp hq) hs)

theorem sep_aux {t : ℝ≥0} (ht : t ≤ T) : Measurable (sepO a Γ t) := sepO_aux hΓ (hm _ (neg_le_neg (NNReal.coe_le_coe.2 ht)))

/-- Positive separation between two times after `τ`, jointly. -/
theorem together_aux {X : Type*} [MeasurableSpace X] {s t : X → ℝ≥0} (hs : Measurable s) (ht : Measurable t) (hst : ∀ x, s x ≤ t x)
    (htT : ∀ x, t x ≤ T) {q : X → Ω} (hq : Measurable q) :
    MeasurableSet {x | τ (q x) ≤ s x ∧ ∀ r ∈ Icc (s x) (t x), 0 < sepO a Γ r (q x)} :=
  (after_aux hτ hs (fun x => (hst x).trans (htT x)) hq).inter
    (measurable_pos (f := fun x r => sepO a Γ r (q x)) (fun x => sepO_cont hG (q x)) (fun _ h => (sep_aux hΓ hG hm hτ h).comp hq) hs ht hst htT)

theorem chart_aux (z : ℂ) : Measurable fun p : Iic T × Ω =>
    if τ p.2 ≤ p.1 ∧ 0 < sepO a Γ p.1 p.2 then gD (pathO a Γ p.1 p.2, z) else 0 := by
  have h1 := together_aux hΓ hG hm hτ (X := Iic T × Ω) (s := fun p => p.1) (t := fun p => p.1) (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp measurable_fst) (fun _ => le_rfl) (fun p => p.1.2) measurable_snd
  have h2 : MeasurableSet {p : Iic T × Ω | τ p.2 ≤ p.1 ∧ 0 < sepO a Γ p.1 p.2} := by
    convert h1 using 1; ext p; simp
  refine Measurable.ite h2 ?_ measurable_const
  exact measurable_gD.comp ((path_aux hΓ hG hm).prodMk measurable_const)

/-- The displacement, read from the driver after the later time. -/
theorem shift_aux : Measurable fun p : (Iic T × Iic T) × Ω =>
    if τ p.2 ≤ min (p.1.1 : ℝ≥0) p.1.2 ∧ ∀ r ∈ uIcc (p.1.1 : ℝ≥0) p.1.2, 0 < sepO a Γ r p.2 then
      some (if (p.1.1 : ℝ≥0) ≤ p.1.2 then jD (pathO a Γ p.1.2 p.2, p.1.2 - p.1.1) else -jD (pathO a Γ p.1.1 p.2, p.1.1 - p.1.2)) else none := by
  have hs : Measurable fun p : (Iic T × Iic T) × Ω => (p.1.1 : ℝ≥0) := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have ht : Measurable fun p : (Iic T × Iic T) × Ω => (p.1.2 : ℝ≥0) := measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have h1 := together_aux hΓ hG hm hτ (hs.min ht) (hs.max ht) (fun _ => min_le_max) (fun p => max_le p.1.1.2 p.1.2.2) measurable_snd
  have hp1 : Measurable fun p : (Iic T × Iic T) × Ω => pathO a Γ p.1.1 p.2 :=
    (path_aux hΓ hG hm).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hp2 : Measurable fun p : (Iic T × Iic T) × Ω => pathO a Γ p.1.2 p.2 :=
    (path_aux hΓ hG hm).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : (Iic T × Iic T) × Ω => (if (p.1.1 : ℝ≥0) ≤ p.1.2 then jD (pathO a Γ p.1.2 p.2, p.1.2 - p.1.1)
      else -jD (pathO a Γ p.1.1 p.2, p.1.1 - p.1.2) : ℝ) :=
    Measurable.ite (measurableSet_le hs ht) (measurable_jD.comp (hp2.prodMk (ht.sub hs))) (measurable_jD.comp (hp1.prodMk (hs.sub ht))).neg
  exact Measurable.ite h1 (MoT.measurable_some.comp h2) measurable_const

end Aux

end MoT.S08J
