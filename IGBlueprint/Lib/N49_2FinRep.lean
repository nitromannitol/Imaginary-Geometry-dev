import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N36_2FinOrd

/-!
# Node 49.2: tools for the rooted graph

`Chordy`: the clauses for one curve in the chart with the root at infinity. `affine_one`: the affine clause for one field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (dense_visits)
open IGBlueprint.Lib.N49_1Fin (Cts Crd openH pt_inj ae_chart ae_chart2)

variable {K : ℝ} {s : Side} {A B : Curve}

/-- The clauses for one curve with the root at infinity. -/
def Chordy (B : Curve) : Prop := B.start = pole ∧ B.finish = pole ∧ B.trace = closure half ∧ N36_2Fin.Sparse B

theorem loop_out (h : Loop A) (x : ℝ) : Chordy (A.map (rootMap x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have m := mov_map x
  exact ⟨by rw [m.start h3, h1, rootMap_zero], by rw [m.finish h3, h2, rootMap_zero], m.trace h3, m.sparse h4⟩

theorem loop_back (h : Chordy B) (x : ℝ) : Loop (B.map (rootBack x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have m := mov_back x
  exact ⟨by rw [m.start h3, h1, rootBack_pole], by rw [m.finish h3, h2, rootBack_pole], m.trace h3, m.sparse h4⟩

theorem bk_inv (x : ℝ) {v : ℂ} (_ : v ∈ H) : -(bk x v)⁻¹ + x = v := by
  unfold bk
  rw [inv_neg, inv_inv, neg_neg, sub_add_cancel]

theorem bk_surj (x : ℝ) {w : ℂ} (hw : w ∈ H) : -w⁻¹ + x ∈ H ∧ bk x (-w⁻¹ + x) = w := by
  refine ⟨add_real_H (neg_inv_H hw) x, ?_⟩
  unfold bk
  rw [add_sub_cancel_right, inv_neg, inv_inv, neg_neg]

/-- The points of a dense list in the chart at `x` are dense. -/
theorem dense_bk {z : SeedList} (hz : inHalf z) (x : ℝ) : H ⊆ closure (range fun i => bk x (z i)) := by
  intro w hw
  obtain ⟨h1, h2⟩ := bk_surj x hw
  have h3 : (-w⁻¹ + x : ℂ) ∈ closure (range z) := hz.1.2 (by
    show (-w⁻¹ + x : ℂ) ∈ points hWin
    exact h1)
  have h4 : ContinuousAt (bk x) (-w⁻¹ + x) := ((mov_back x).crd.diff.differentiableAt (openH.mem_nhds h1)).continuousAt
  have h5 := mem_closure_image h4 h3
  rw [h2, ← range_comp] at h5
  exact h5

/-- The order in the chart at the root. -/
theorem prior_out (h : Loop A) (x : ℝ) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    N36_2Fin.Prior (A.map (rootMap x)) w v ↔ N36_2Fin.Prior A (bk x w) (bk x v) := by
  have h1 := (mov_map x).prior h.2.2.2 h.2.2.1 (bk_mem hv x) (bk_mem hw x)
  rwa [bk_inv x hv, bk_inv x hw] at h1

theorem crd_smul {φ : ℂ → ℂ} (h : Crd φ) {a : ℝ} (ha : 0 < a) : Crd fun v => (a : ℂ) * φ v := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  exact ⟨h.diff.const_mul _, fun u hu v hv e => h.inj hu hv (mul_left_cancel₀ h0 e), fun v hv => smul_H ha (h.maps hv)⟩

theorem ae_HH : ∀ᵐ p ∂N36_2Fin.HA.prod N36_2Fin.HA, p ∈ H ×ˢ H := by rw [HA2]; exact ae_restrict_mem measHH

/-- **The affine clause for one field.** -/
theorem affine_one (S : Steps) (hK : narrow K) {x a : ℝ} (ha : 0 < a) {g₀ gx g' : HField} (e : g' = scaleField a⁻¹ gx)
    (hc : ∀ᵐ p ∂HA.prod HA, (RuleR K s (bk x p.1) (bk x p.2) gx ↔ RuleR K s (bk 0 p.1) (bk 0 p.2) g₀))
    (hA : Loop A) (sA : SortedR K s A g₀) (hB : Loop B) (sB : SortedR K s B g') :
    (B.map (rootMap 0)).map (translate x ∘ dilation a) = A.map (rootMap 0) := by
  have mF := mov_aff x ha
  obtain ⟨-, -, a3, a4⟩ := loop_out hA 0
  obtain ⟨-, -, b3, b4⟩ := loop_out hB 0
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine N36_2Fin.orderStep _ _ (mF.trace b3) a3 (mF.sparse b4) a4 ?_
  filter_upwards [hc, ae_chart2 (mov_back 0).crd sA, ae_chart2 (crd_smul (mov_back x).crd ha) sB, ae_HH] with p h1 h2 h3 h4
  have hu : ∀ v ∈ H, (a : ℂ) * (-(a * bk x v)⁻¹ + (0 : ℝ)) + x = v := fun v hv => by
    have h5 : bk x v ≠ 0 := ne_zero_H (bk_mem hv x)
    have h6 := bk_inv x hv
    rw [Complex.ofReal_zero, add_zero, mul_inv, mul_neg, mul_inv_cancel_left₀ h0]; exact h6
  have hm : ∀ v ∈ H, (a * bk x v : ℂ) ∈ H := fun v hv => smul_H ha (bk_mem hv x)
  have hm' : ∀ v ∈ H, (-(a * bk x v)⁻¹ + (0 : ℝ) : ℂ) ∈ H := fun v hv => add_real_H (neg_inv_H (hm v hv)) 0
  have h5 := mF.prior b4 b3 (hm' _ h4.1) (hm' _ h4.2)
  rw [hu _ h4.1, hu _ h4.2] at h5
  have h6 := (mov_map 0).prior hB.2.2.2 hB.2.2.1 (hm _ h4.1) (hm _ h4.2)
  have h7 := ruleR_scale (s := s) S.scale hK (inv_pos.2 ha) (hm _ h4.1) (a * bk x p.2) gx
  have h8 : ∀ z : ℂ, ((a⁻¹ : ℝ) : ℂ) * (a * z) = z := fun z => by push_cast; exact inv_mul_cancel_left₀ h0 z
  rw [h8, h8, ← e] at h7
  exact h5.trans (h6.trans (h3.trans (h7.trans (h1.trans (h2.symm.trans (prior_out hA 0 h4.1 h4.2).symm)))))

end IGBlueprint.Lib.N49_2Fin
