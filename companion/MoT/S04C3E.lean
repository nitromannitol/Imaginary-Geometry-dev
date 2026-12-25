import MoT.S04C3D

/-!
# 4.C3b: spheres of given area
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C3

open MoT.SRO3 MoT.S06O2 MoT.Anc

variable {γ : ℝ}

/-- The area has no mass at the origin. -/
theorem plane_origin (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField ⊤ latC, planeArea γ (latField γ Y) {0} = 0 := by
  filter_upwards [ae_plane hγ] with Y H
  have h : qArea γ (restrictField deletedPlane Y) {0} = 0 := by
    have h1 := H.self.lim.1
    rwa [S03A6B.points_del, compl_compl] at h1
  unfold planeArea
  rw [show latField γ Y = radField γ (fun _ => 0) Y from rfl, rest_rad le_top good_zero, area_rad H S03A6B.del_ne0 continuous_const]
  exact withDensity_absolutelyContinuous _ _ (by
    rw [show latField γ (restrictField deletedPlane Y) = restrictField deletedPlane Y + regular deletedPlane (rad γ fun _ => 0) from rfl,
      H.weyl _ (rad_cts (γ := γ) zero_cont S03A6B.del_ne0)]
    exact withDensity_absolutelyContinuous _ _ h)

/-- Moments of the total area of the sphere with maximum zero, from uniform moments of the unit bands. -/
theorem tot_moment (hγ : γ ∈ Ioo 0 2) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ x : ℝ, ∫⁻ Y, planeArea γ (latField γ Y) (Anc.band x) ^ q ∂gaussField ⊤ latC ≤ C) :
    ∫⁻ h, planeArea γ h univ ^ q ∂maxZeroC γ c < ⊤ := by
  have H := band_moment (v := 1) (lam := γ) hq one_pos hc hγ.1 (r := fun z : ℂ => ‖z‖)
    measurable_norm (fun _ => norm_nonneg _) (A := {0}ᶜ) (measurableSet_singleton 0).compl (μ := fun Y => planeArea γ (latField γ Y))
    ((meas_plane γ).comp (lat_meas γ ⊤)) (fun Y => by
      rw [show ({0}ᶜ ∩ {z : ℂ | ‖z‖ = 0}) = ∅ from by
        ext z; simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, norm_eq_zero, mem_empty_iff_false]; tauto]
      exact measure_empty) hC
    (fun x => (lintegral_mono fun Y => ENNReal.rpow_le_rpow (measure_mono inter_subset_right) hq.le).trans (h x))
  refine lt_of_le_of_lt (lintegral_map_le _ (aem_zero latC γ zero_le_one c)) (lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) H)
  filter_upwards [ae_sample_plane hγ, Measure.quasiMeasurePreserving_snd.ae (plane_origin hγ)] with p hp h0
  rw [plane_one hp.1 hp.2, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  congr 1
  have e : (planeArea γ (latField γ p.2)).restrict ({0}ᶜ : Set ℂ) = planeArea γ (latField γ p.2) :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 h0)
  rw [e]

/-- The sphere with maximum zero is locally a free field off the origin. -/
theorem zero_plane (γ c : ℝ) : LocGFF deletedPlane ((maxZeroC γ c).map (restrictField deletedPlane)) := by
  have m1 : Measurable fun p : TwoSided × PlaneField => restrictField deletedPlane p.2 := S03A6B.meas_rest.comp measurable_snd
  have e1 : (fieldSample ⊤ latC).map (fun p => restrictField deletedPlane p.2) = S03A6B.latD := by
    rw [S03A6B.latD, ← (measurePreserving_snd (μ := twoSided) (ν := gaussField ⊤ latC)).map_eq,
      Measure.map_map S03A6B.meas_rest measurable_snd]
    rfl
  have h := S03S2.locGFF_add (P := fieldSample ⊤ latC) (h := fun p => restrictField deletedPlane p.2)
    (u := fun p => rad γ fun x => 0 + hat 1 c p.1 x) m1.aemeasurable (fun z => ?_) ?_ (by rw [e1]; exact S03A6B.loc_latD)
  · have e2 : (maxZeroC γ c).map (restrictField deletedPlane) = (fieldSample ⊤ latC).map fun p =>
        restrictField deletedPlane p.2 + regular deletedPlane (rad γ fun x => 0 + hat 1 c p.1 x) := by
      show ((fieldSample ⊤ latC).map fun p => beadOf γ c 1 (p, 0)).map _ = _
      rw [AEMeasurable.map_map_of_aemeasurable S03A6B.meas_rest.aemeasurable (aem_zero latC γ zero_le_one c)]
      refine Measure.map_congr ?_
      filter_upwards [ae_good_sample latC] with p hp
      exact rest_rad le_top (GoodPath.add_const (hat_good zero_le_one c hp) 0) p.2
    rw [e2]; exact h
  · exact (measurable_const.add ((measurable_hat 1 c).comp (measurable_fst.prodMk measurable_const))).sub_const _
  · filter_upwards [ae_good_sample latC] with p hp
    exact rad_cts (GoodPath.add_const (hat_good zero_le_one c hp) 0).1 S03A6B.del_ne0

theorem ae_zeroC {γ c : ℝ} {Q : Fld deletedPlane → Prop} (h : ∀ᵐ h ∂(maxZeroC γ c).map (restrictField deletedPlane), Q h) :
    ∀ᵐ h ∂maxZeroC γ c, Q (restrictField deletedPlane h) := ae_of_ae_map S03A6B.meas_rest.aemeasurable h

theorem tot_pos (hγ : γ ∈ Ioo 0 2) (c : ℝ) : ∀ᵐ h ∂maxZeroC γ c, 0 < planeArea γ h univ := by
  filter_upwards [ae_zeroC ((S03A5.diffuse_support hγ).1 _ _ (zero_plane γ c))] with h H
  refine (H.2 (points deletedPlane) subset_rfl deletedPlane.isOpen ⟨1, ?_⟩).trans_le (measure_mono (subset_univ _))
  rw [S03A6B.points_del]; simp

theorem tot_fin (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂maxZeroC γ c, planeArea γ h univ < ⊤ := by
  obtain ⟨C, hC, h⟩ := (S03A6B.band_moments hγ).2.1 1 one_pos le_rfl
  have H := tot_moment hγ hc one_pos hC h
  simp only [ENNReal.rpow_one] at H
  exact ae_lt_top (meas_ptot γ) H.ne

theorem shift_rest (h : PlaneField) (b : ℝ) :
    restrictField deletedPlane (shift h b) = restrictField deletedPlane h + regular deletedPlane fun _ => b := by
  show restrictField deletedPlane (h + regular ⊤ fun _ => b) = _
  rw [S03S2.rest_add le_top, S03S2.rest_reg le_top ((continuous_const.locallyIntegrable).locallyIntegrableOn _)]

theorem tot_shift (hγ : γ ∈ Ioo 0 2) (c : ℝ) :
    ∀ᵐ h ∂maxZeroC γ c, ∀ b, planeArea γ (shift h b) univ = ENNReal.ofReal (Real.exp (γ * b)) * planeArea γ h univ := by
  filter_upwards [ae_zeroC (S03A2.area_class hγ _ _ (zero_plane γ c))] with h H b
  unfold planeArea
  rw [shift_rest, H.weyl _ continuousOn_const, withDensity_const, Measure.smul_apply, smul_eq_mul]

theorem sphere_pos (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂maxZeroC γ c, 0 < sphereArea γ h := by
  filter_upwards [tot_pos hγ c, tot_fin hγ hc] with h h1 h2
  exact ENNReal.toReal_pos h1.ne' h2.ne

theorem sphere_shift (hγ : γ ∈ Ioo 0 2) (c : ℝ) :
    ∀ᵐ h ∂maxZeroC γ c, ∀ b, sphereArea γ (shift h b) = Real.exp (γ * b) * sphereArea γ h := by
  filter_upwards [tot_shift hγ c] with h H b
  unfold sphereArea
  rw [H, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem field_good (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hc : 0 < coneDrift γ W) :
    ∀ᵐ h ∂sphereField γ W, 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤ := by
  have e : sphereField γ W = ((maxZeroC γ (coneDrift γ W)).prod (maxInt 1 (coneDrift γ W))).map fun p => shift p.1 p.2 :=
    bead_prod latC zero_le_one _
  have hms : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := meas_shift measurable_fst measurable_snd
  have hs : MeasurableSet {h | 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤} :=
    (measurableSet_lt measurable_const (meas_ptot γ)).inter (measurableSet_lt (meas_ptot γ) measurable_const)
  rw [e, ae_map_iff hms.aemeasurable hs]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (tot_pos hγ (coneDrift γ W)), Measure.quasiMeasurePreserving_fst.ae (tot_fin hγ hc),
    Measure.quasiMeasurePreserving_fst.ae (tot_shift hγ (coneDrift γ W))] with p h1 h2 h3
  rw [h3]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h1.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩

theorem sphere_moment {c q : ℝ} (hq : 0 < q) (h : ∫⁻ h, planeArea γ h univ ^ q ∂maxZeroC γ c < ⊤) :
    ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂maxZeroC γ c < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq.le) h

/-- **4.C3b, spheres of given area** (`eq:spherexact`). -/
theorem sphere_aux (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) :
    (∀ᵐ h ∂sphereField γ W, 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ᵐ h ∂Anc.maxZeroC γ (coneDrift γ W), 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤) ∧
    (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤ →
      (∀ A : ℝ, 0 < A → IsProbabilityMeasure (sphereAt γ W A) ∧ ∀ᵐ h ∂sphereAt γ W A, sphereArea γ h = A) ∧
      AEMeasurable (sphereAt γ W) (volume.restrict (Ioi 0)) ∧
      sphereField γ W = ((volume.restrict (Ioi 0)).withDensity fun A =>
        (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂Anc.maxZeroC γ (coneDrift γ W)) *
          ENNReal.ofReal (2 * coneDrift γ W / γ * A ^ (-(2 * coneDrift γ W / γ) - 1))).bind (sphereAt γ W)) ∧
    ∀ A : ℝ, 0 < A → sphereAt γ W A = (sphereAt γ W 1).map fun h => shift h (γ⁻¹ * Real.log A) := by
  have h0 := hγ.1
  have hc : 0 < coneDrift γ W := div_pos hW (by linarith)
  have hD := meas_sphere γ
  have p1 := sphere_pos hγ hc
  have p2 := sphere_shift hγ (coneDrift γ W)
  refine ⟨field_good hγ hc, (tot_pos hγ _).and (tot_fin hγ hc), fun q hq => ⟨mass_pos hD p1 q, ?_⟩,
    fun hE => ⟨fun l hl0 => size_spec hD h0 p1 p2 hE hl0, (size_meas hD p1 hE).aemeasurable, ?_⟩, fun l hl0 => size_scale hD p1 hl0⟩
  · obtain ⟨C, hC, h⟩ := (S03A6B.band_moments hγ).2.1 q hq.1 hq.2
    exact sphere_moment hq.1 (tot_moment hγ hc hq.1 hC h)
  · exact (bead_prod latC zero_le_one _).trans (disint (v := 1) (c := coneDrift γ W) hD h0 (by positivity) p1 hE (by field_simp))

end MoT.S04C3
