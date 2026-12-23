import IGBlueprint.S56CircleData
import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N45_1FinDisk

/-!
# Node 56.6: dimensions on the circle

`dim_cis`: on a short interval the angle does not change the dimension. `dim_of`: from local dimensions in the angle to the plane. (As in the work on
56.4.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (cis_mul)

theorem cis_dist (x y : ℝ) : dist (cis x) (cis y) = 2 * |Real.sin ((x - y) / 2)| := by
  have h1 : cis x - cis y = cis y * (cis (x - y) - 1) := by
    rw [mul_sub, ← cis_mul, mul_one, add_sub_cancel]
  rw [dist_eq_norm, h1, norm_mul, norm_cis, one_mul, ← N45_1Fin.cis_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]

theorem cis_lip : LipschitzWith 1 cis := LipschitzWith.of_dist_le_mul fun x y => by
  rw [cis_dist, Real.dist_eq, NNReal.coe_one, one_mul]
  have := Real.abs_sin_le_abs (x := (x - y) / 2)
  rw [abs_div, abs_two] at this
  linarith

/-- On a short interval the angle does not change the dimension. -/
theorem dim_cis {S : Set ℝ} {p q : ℝ} (hS : S ⊆ Ioo p q) (hpq : q - p ≤ π) : dimH (cis '' S) = dimH S := by
  refine le_antisymm (cis_lip.dimH_image_le S) ?_
  have hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (π / 2) * dist (cis x) (cis y) := fun x hx y hy => by
    have h1 : |x - y| ≤ π := by rw [abs_le]; constructor <;> linarith [(hS hx).1, (hS hx).2, (hS hy).1, (hS hy).2]
    have h2 := Real.mul_abs_le_abs_sin (x := (x - y) / 2) (by rw [abs_div, abs_two]; linarith)
    rw [cis_dist, Real.dist_eq]
    rw [abs_div, abs_two] at h2
    have hπ := Real.pi_pos
    have h3 : |x - y| / π ≤ |Real.sin ((x - y) / 2)| := by
      refine le_trans (le_of_eq ?_) h2
      field_simp
    rw [div_le_iff₀ hπ] at h3
    linarith
  have hinj : InjOn cis S := fun x hx y hy h => dist_le_zero.1 (by have := hd x hx y hy; rwa [h, dist_self, mul_zero] at this)
  have h3 : LipschitzOnWith (Real.toNNReal (π / 2)) (Function.invFunOn cis S) (cis '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, Real.coe_toNNReal _ (by positivity)]
    exact hd x hx y hy
  have h4 := h3.dimH_image_le
  rwa [hinj.leftInvOn_invFunOn.image_image] at h4

/-- From local dimensions in the angle to local dimensions in the plane. -/
theorem dim_of {L : Set ℂ} {D : ℝ} (hL : ∀ z ∈ L, ∃ (θ : ℝ) (I : Set ℝ), IsOpen I ∧ θ ∈ I ∧ cis θ = z ∧ ∀ I' ⊆ I, IsOpen I' →
    dimH {x ∈ I' | cis x ∈ L} ≤ ENNReal.ofReal D ∧ ({x ∈ I' | cis x ∈ L}.Nonempty → dimH {x ∈ I' | cis x ∈ L} = ENNReal.ofReal D))
    {U : Set ℂ} (hU : IsOpen U) (hne : (L ∩ U).Nonempty) : dimH (L ∩ U) = ENNReal.ofReal D := by
  have hpi := Real.pi_pos
  have key : ∀ z ∈ L ∩ U, ∃ p q : ℚ, ∃ θ ∈ Ioo (p : ℝ) q, cis θ = z ∧ cis '' {x ∈ Ioo (p : ℝ) q | cis x ∈ L} ⊆ L ∩ U ∧
      dimH (cis '' {x ∈ Ioo (p : ℝ) q | cis x ∈ L}) = ENNReal.ofReal D := by
    rintro z ⟨hz, hzU⟩
    obtain ⟨θ, I, hI, hθ, rfl, h⟩ := hL z hz
    have h1 : I ∩ cis ⁻¹' U ∩ Ioo (θ - 1) (θ + 1) ∈ 𝓝 θ := inter_mem (inter_mem (hI.mem_nhds hθ)
      (cis_lip.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU))) (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨l, u, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h2.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2.2
    have h4 : Ioo (p : ℝ) q ⊆ I ∩ cis ⁻¹' U ∩ Ioo (θ - 1) (θ + 1) := (Ioo_subset_Ioo hp1.le hq2.le).trans h3
    refine ⟨p, q, θ, ⟨hp2, hq1⟩, rfl, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨hx.2, (h4 hx.1).1.2⟩
    · rw [dim_cis (p := θ - 1) (q := θ + 1) (fun x hx => (h4 hx.1).2) (by linarith [Real.pi_gt_three])]
      exact (h _ (fun x hx => (h4 hx).1.1) isOpen_Ioo).2 ⟨θ, ⟨hp2, hq1⟩, hz⟩
  refine le_antisymm ?_ ?_
  · have h1 : L ∩ U ⊆ ⋃ i ∈ {i : ℚ × ℚ | dimH (cis '' {x ∈ Ioo (i.1 : ℝ) i.2 | cis x ∈ L}) ≤ ENNReal.ofReal D},
        cis '' {x ∈ Ioo (i.1 : ℝ) i.2 | cis x ∈ L} := fun z hz => by
      obtain ⟨p, q, θ, h2, h3, -, h4⟩ := key z hz
      exact mem_iUnion₂.2 ⟨(p, q), h4.le, θ, ⟨h2, h3 ▸ hz.1⟩, h3⟩
    refine (dimH_mono h1).trans ?_
    rw [dimH_bUnion (to_countable _)]
    exact iSup₂_le fun i hi => hi
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨p, q, θ, -, -, h3, h4⟩ := key z hz
    exact h4 ▸ dimH_mono h3

end IGBlueprint.Lib.N56_6Fin
