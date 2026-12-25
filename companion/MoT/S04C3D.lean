import MoT.S04C3C
import MoT.Anc4Def

/-!
# 4.C3a: disks of given perimeter
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C3

open MoT.SRO3 MoT.S06O2 MoT.Anc

variable {γ : ℝ}

instance (γ c : ℝ) : IsProbabilityMeasure (maxZero γ c) := prob_zero latH γ zero_le_two c
instance (γ c : ℝ) : IsProbabilityMeasure (maxZeroC γ c) := prob_zero latC γ zero_le_one c

theorem lat_meas (γ : ℝ) (U : Window) : Measurable (latField γ : Fld U → Fld U) :=
  Lib.N2_3R.measurable_fld_iff.2 fun ψ => (Lib.N2_3R.measurable_fld_iff.1 measurable_id ψ).add_const _

instance : Finite Side := Finite.of_injective (fun s : Side => decide (s = .left)) fun s t h => by
  cases s <;> cases t <;> simp_all

/-! ## The banks -/

/-- The bank `s` in the unit band at `x`. -/
theorem ray_band (h : HField) (s : Side) (x : ℝ) :
    qLen γ h (s.ray ∩ bnd (fun t : ℝ => ‖(t : ℂ)‖) x) = bankLen γ h s (Icc (Real.exp x) (Real.exp (x + 1))) := by
  have hm : Measurable fun t : ℝ => s.sign * t := measurable_const_mul _
  unfold bankLen
  rw [Measure.restrict_apply measurableSet_Icc, Measure.map_apply hm (measurableSet_Icc.inter measurableSet_Ioi)]
  congr 1
  ext t
  have key : 0 < s.sign * t → ‖(t : ℂ)‖ = s.sign * t := fun h => by
    have h1 : |s.sign * t| = |t| := by cases s <;> simp [Side.sign]
    rw [Complex.norm_real, Real.norm_eq_abs, ← h1, abs_of_pos h]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : 0 < s.sign * t := h1
    have h2 : ‖(t : ℂ)‖ ∈ Icc _ _ := h2
    rw [key h1] at h2
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    have h1 : 0 < s.sign * t := h1
    refine ⟨h1, ?_⟩
    show ‖(t : ℂ)‖ ∈ Icc _ _
    rw [key h1]; exact h2

theorem ray_zero (s : Side) : s.ray ∩ {t : ℝ | ‖(t : ℂ)‖ = 0} = ∅ := by
  ext t
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => h.elim⟩
  have h1 : 0 < s.sign * t := h1
  have h2 : t = 0 := by simpa using h2
  rw [h2, mul_zero] at h1
  exact lt_irrefl _ h1

/-- Moments of a bank of the disk with maximum zero, from uniform moments of the unit bands. -/
theorem bank_moment (hγ : γ ∈ Ioo 0 2) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (s : Side) {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ x : ℝ, ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ^ q ∂gaussField hWin latH ≤ C) :
    ∫⁻ h, bankTotal γ h s ^ q ∂maxZero γ c < ⊤ := by
  have H := band_moment (v := 2) (lam := γ / 2) hq two_pos hc (by linarith [hγ.1]) (r := fun t : ℝ => ‖(t : ℂ)‖)
    (Complex.measurable_ofReal.norm) (fun _ => norm_nonneg _) (meas_ray s) (μ := fun Y => qLen γ (latField γ Y))
    ((meas_qLen γ).comp (lat_meas γ hWin)) (fun Y => by rw [ray_zero]; exact measure_empty) hC (fun x => by simp only [ray_band]; exact h x)
  refine lt_of_le_of_lt (lintegral_map_le _ (aem_zero latH γ zero_le_two c)) (lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) H)
  filter_upwards [ae_sample_edge hγ] with p hp
  rw [edge_one hp.1 hp.2, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

theorem zero_edge (γ c : ℝ) : LocGFFEdge hWin {0}ᶜ (maxZero γ c) := by
  refine (S03S2.half_rad γ (P := fieldSample hWin latH) (h := Prod.snd) measurable_snd.aemeasurable
    Measure.quasiMeasurePreserving_snd.absolutelyContinuous (X := fun p x => 0 + hat 2 c p.1 x) (fun x => ?_) ?_).2
  · exact measurable_const.add ((measurable_hat 2 _).comp (measurable_fst.prodMk measurable_const))
  · exact (Measure.quasiMeasurePreserving_fst.ae S03S2.good_ae).mono fun p hp => continuous_const.add (S03S2.cont_hat hp _ _)

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_Ioi.preimage (continuous_const.mul continuous_id)

theorem ray_sub (s : Side) : s.ray ⊆ {0}ᶜ := fun t h h0 => by
  have h : 0 < s.sign * t := h
  rw [show t = 0 from h0, mul_zero] at h
  exact lt_irrefl _ h

theorem ray_ne (s : Side) : s.ray.Nonempty := ⟨s.sign, by show 0 < s.sign * s.sign; cases s <;> simp [Side.sign]⟩

theorem bank_pos (hγ : γ ∈ Ioo 0 2) (c : ℝ) : ∀ᵐ h ∂maxZero γ c, ∀ s, 0 < bankTotal γ h s := by
  filter_upwards [(S03A5.diffuse_support hγ).2 _ _ _ S03A6B.flat0 (zero_edge γ c)] with h H s
  rw [bankTotal_eq]
  unfold qLen
  rw [← edgeLen_half]
  exact H.2 _ (ray_sub s) (ray_open s) (ray_ne s)

theorem bank_fin (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂maxZero γ c, ∀ s, bankTotal γ h s < ⊤ := by
  obtain ⟨C, hC, h⟩ := (S03A6B.band_moments hγ).2.2
  have : Countable Side := Finite.to_countable
  refine ae_all_iff.2 fun s => ?_
  have H := bank_moment hγ hc one_pos s hC fun x => by simp only [ENNReal.rpow_one]; exact h s x
  simp only [ENNReal.rpow_one] at H
  exact ae_lt_top (meas_bank γ s) H.ne

theorem perim_pos (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂maxZero γ c, 0 < perimeter γ h := by
  filter_upwards [bank_pos hγ c, bank_fin hγ hc] with h h1 h2
  exact ENNReal.toReal_pos ((h1 .left).trans_le le_self_add).ne' (ENNReal.add_lt_top.2 ⟨h2 _, h2 _⟩).ne

theorem perim_shift (hγ : γ ∈ Ioo 0 2) (c : ℝ) :
    ∀ᵐ h ∂maxZero γ c, ∀ b, perimeter γ (shift h b) = Real.exp (γ / 2 * b) * perimeter γ h := by
  filter_upwards [S03A2.edge_class hγ _ _ _ S03A6B.flat0 (zero_edge γ c)] with h H b
  have e : ∀ s, bankTotal γ (shift h b) s = ENNReal.ofReal (Real.exp (γ / 2 * b)) * bankTotal γ h s := fun s => by
    rw [bankTotal_eq, bankTotal_eq]
    unfold qLen
    rw [← edgeLen_half, ← edgeLen_half, show shift h b = h + regular hWin (fun _ => b) from rfl, H.weyl _ continuousOn_const,
      withDensity_const, Measure.smul_apply, smul_eq_mul]
  unfold perimeter
  rw [e, e, ← mul_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **4.C3a, disks of given perimeter** (`eq:diskexact`). -/
theorem disk_aux (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 < W) :
    (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂Anc.maxZero γ (wedgeDrift γ W) < ⊤ →
      (∀ l : ℝ, 0 < l → IsProbabilityMeasure (diskAt γ W l) ∧ ∀ᵐ h ∂diskAt γ W l, perimeter γ h = l) ∧
      AEMeasurable (diskAt γ W) (volume.restrict (Ioi 0)) ∧
      diskField γ W = ((volume.restrict (Ioi 0)).withDensity fun l =>
        (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂Anc.maxZero γ (wedgeDrift γ W)) *
          ENNReal.ofReal (2 * wedgeDrift γ W / γ * l ^ (-(2 * wedgeDrift γ W / γ) - 1))).bind (diskAt γ W)) ∧
    ∀ l : ℝ, 0 < l → diskAt γ W l = (diskAt γ W 1).map fun h => shift h (2 / γ * Real.log l) := by
  have h0 := hγ.1
  have hc : 0 < wedgeDrift γ W := div_pos (by linarith) h0
  have hD := meas_perimeter γ
  have p1 := perim_pos hγ hc
  have p2 := perim_shift hγ (wedgeDrift γ W)
  have hl : 0 < γ / 2 := by linarith
  refine ⟨fun hE => ⟨fun l hl0 => size_spec hD hl p1 p2 hE hl0, (size_meas hD p1 hE).aemeasurable, ?_⟩, fun l hl0 => ?_⟩
  · exact (bead_prod latH zero_le_two _).trans (disint (v := 2) (c := wedgeDrift γ W) hD hl (by positivity) p1 hE (by field_simp))
  · have h := size_scale (P₀ := maxZero γ (wedgeDrift γ W)) (a := 2 * wedgeDrift γ W / γ) (lam := γ / 2) hD p1 hl0
    rw [inv_div] at h
    exact h

end MoT.S04C3
