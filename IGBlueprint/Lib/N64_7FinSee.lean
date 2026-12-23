import IGBlueprint.Lib.N64_7FinOrr

/-!
# Node 64.7: seeds whose order with `i` is given by the rule

`affine`: the order of two points and the rule go together under an affine map of the half-plane. `good_seeds`: a list of points, dense in the
half-plane, for which the order with `i` is given by the rule, in both directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin
open IGBlueprint.Lib.N36_2Fin (HA Prior)

variable {K : ℝ} {s : Side} {G : HGraph}

theorem bk_aff (α x : ℝ) (v : ℂ) : ((α⁻¹ : ℝ) : ℂ) * bk 0 v = bk x (α * v + x) := by
  unfold bk
  rw [Complex.ofReal_zero, sub_zero, add_sub_cancel_right, mul_inv, Complex.ofReal_inv]; ring

/-- **The order and the rule under an affine map.** -/
theorem affine (S : N49_2Fin.Steps) (hK : narrow K) (hG : rooted K s G) {α : ℝ} (hα : 0 < α) (x : ℝ) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H)
    (hO : ∀ᵐ h ∂s.rootLaw K, Ord K s G v w h) : ∀ᵐ h ∂s.rootLaw K, Ord K s G (α * v + x) (α * w + x) h := by
  obtain ⟨hL, hsc⟩ := (S.law K s hK).2 x α hα
  have hc := chordy_of S hK hG
  rw [← hL.2] at hO hc
  have hv' := aff_H hα x hv
  filter_upwards [ae_of_ae_map hL.1 hO, ae_of_ae_map hL.1 hc, hsc, hG.2.2.2.2.2.2.2.2 x α hα, S.cov K s hK x _ hv'] with h a1 a2 a3 a4 ⟨a5, _⟩
  have h1 := (mov_aff x hα).prior a2.2.2.2 a2.2.2.1 hv hw
  rw [a4] at h1
  unfold Ord at a1 ⊢
  rw [h1, a1, a3, ruleR_scale S.scale hK (inv_pos.2 hα) (bk_mem hv 0), bk_aff α x, bk_aff α x]
  exact a5 _ (aff_H hα x hw)

theorem dense_of_ae {p : ℂ → Prop} (h : ∀ᵐ b ∂HA, p b) : H ⊆ closure {b | b ∈ H ∧ p b} := by
  intro b hb
  rw [mem_closure_iff]
  intro O hO hbO
  have h1 : HA O ≠ 0 := by
    rw [Measure.restrict_apply hO.measurableSet]
    exact ((hO.inter N49_1Fin.openH).measure_pos volume ⟨b, hbO, hb⟩).ne'
  obtain ⟨y, hy, hp, hyH⟩ := ((frequently_ae_mem_iff.2 h1).and_eventually (h.and (ae_restrict_mem N49_1Fin.openH.measurableSet))).exists
  exact ⟨y, hy, hyH, hp⟩

/-- A dense set of points contains a list of seeds. -/
theorem list_of_dense {W : Set ℂ} (hW : W ⊆ H) (hd : H ⊆ closure W) : ∃ z : SeedList, inHalf z ∧ ∀ i, z i ∈ W := by
  obtain ⟨A, hAW, hc, hA⟩ := (TopologicalSpace.IsSeparable.of_separableSpace W).exists_countable_dense_subset
  have hd' : H ⊆ closure A := hd.trans (closure_minimal hA isClosed_closure)
  have hi : A.Infinite := fun hf => by
    rw [hf.isClosed.closure_eq] at hd'
    refine (infinite_range_of_injective (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) fun a b h => ?_) (hf.subset ?_)
    · simpa using h
    · rintro _ ⟨n, rfl⟩
      refine hd' ?_
      show 0 < (((n : ℂ) + 1) * Complex.I).im
      simp; positivity
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
  have hr : range (fun n => (e n : ℂ)) = A := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  exact ⟨fun n => e n, ⟨⟨by rw [hr]; exact hAW.trans hW, by rw [hr]; exact hd'⟩, Subtype.val_injective.comp e.injective⟩, fun i => hAW (e i).2⟩

/-- **Good seeds.** -/
theorem good_seeds (S : N49_2Fin.Steps) (hK : narrow K) (hG : rooted K s G) (hN : nestedPlain K s G) :
    ∃ z : SeedList, inHalf z ∧ ∀ i, z i ≠ Complex.I ∧ ∀ᵐ h ∂s.rootLaw K, Ord K s G Complex.I (z i) h ∧ Ord K s G (z i) Complex.I h := by
  obtain ⟨v, hv, h1⟩ := one_point S hK hG hN
  have hi : 0 < v.im := hv
  set α := v.im⁻¹ with hα
  have hα0 : 0 < α := inv_pos.2 hi
  set x := -(v.re * α) with hx
  have hvI : (α : ℂ) * v + x = Complex.I := by
    apply Complex.ext
    · simp [hx]; ring
    · simp [hα, hi.ne']
  set φ : ℂ → ℂ := fun b => α * (-b⁻¹) + x with hφ
  have h2 : ∀ᵐ b ∂HA, b ≠ -v⁻¹ := (countable_singleton (-v⁻¹)).ae_notMem HA
  set B := {b : ℂ | b ∈ H ∧ b ≠ -v⁻¹ ∧ ∀ᵐ h ∂s.rootLaw K, Ord K s G v (-b⁻¹) h ∧ Ord K s G (-b⁻¹) v h} with hB
  have h3 : H ⊆ closure B := dense_of_ae (h2.and h1)
  have hWH : φ '' B ⊆ H := by rintro _ ⟨b, hb, rfl⟩; exact aff_H hα0 x (neg_inv_H hb.1)
  have hWd : H ⊆ closure (φ '' B) := fun w hw => by
    have h4 : (α⁻¹ : ℝ) * (w - x) ∈ H := smul_H (inv_pos.2 hα0) (sub_real_H hw x)
    have h5 := neg_inv_H h4
    have h6 : ContinuousAt φ (-(((α⁻¹ : ℝ) : ℂ) * (w - x))⁻¹) :=
      (continuousAt_const.mul (continuousAt_id.inv₀ (ne_zero_H h5)).neg).add continuousAt_const
    have h7 := h6.continuousWithinAt.mem_closure_image (h3 h5)
    have h8 : φ (-(((α⁻¹ : ℝ) : ℂ) * (w - x))⁻¹) = w := by
      show (α : ℂ) * (-(-(((α⁻¹ : ℝ) : ℂ) * (w - x))⁻¹)⁻¹) + x = w
      rw [inv_neg, neg_neg, inv_inv, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hα0.ne', Complex.ofReal_one, one_mul, sub_add_cancel]
    rwa [h8] at h7
  obtain ⟨z, hz, hzW⟩ := list_of_dense hWH hWd
  refine ⟨z, hz, fun i => ?_⟩
  obtain ⟨b, ⟨hb, hbv, hbo⟩, hbz⟩ := hzW i
  have hbH := neg_inv_H hb
  rw [← hbz]
  constructor
  · intro e
    rw [← hvI] at e
    have e1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hα0.ne') (add_right_cancel e)
    exact hbv (by rw [← e1, inv_neg, neg_neg, inv_inv])
  · have k1 := affine S hK hG hα0 x hv hbH (hbo.mono fun _ h => h.1)
    have k2 := affine S hK hG hα0 x hbH hv (hbo.mono fun _ h => h.2)
    rw [hvI] at k1 k2
    exact k1.and k2

end IGBlueprint.Lib.N64_7Fin
