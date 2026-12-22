import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N29_1GivenBank
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1MaxGraph
import IGBlueprint.S24Window
import IGBlueprint.S21Radial
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.S04Path
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N34_2_Angles
import IGBlueprint.Lib.N34_2_Reader
import IGBlueprint.Lib.N34_2_Inverse
import IGBlueprint.Lib.N34_2_InvertedChart
import IGBlueprint.Lib.N34_2_ChartLaw
import IGBlueprint.Lib.N34_2_WholeRegular
import IGBlueprint.Lib.N34_2_EarlyKernel
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N34_2_Phase
import IGBlueprint.Lib.N34_2_VisitLevels
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_LevelRead
import IGBlueprint.Lib.N34_2_TailRead
import IGBlueprint.Lib.N34_2_DiskKernel
import IGBlueprint.Lib.N34_2_KernelMarginal
import IGBlueprint.Lib.N34_2_KernelPaths
import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_WinnerLimit
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.N34_2_Rechart
import IGBlueprint.Lib.N34_2_InteriorBV
import IGBlueprint.Lib.N34_2_ItoBound
import IGBlueprint.Lib.N34_2_Occupation
import IGBlueprint.Lib.N34_2_NoEndpointDrift
import IGBlueprint.Lib.N34_2_First

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

set_option maxHeartbeats 1000000 in
/-- Card 41: restoring the field across the puncture. -/
theorem Restore (p : Seed) (hp : p.good) :
    ∃ R : ModField deletedPlane p.r → WPField p.r, Measurable R ∧
      (∀ᵐ h ∂wpField p.r, R (h.part deletedPlane) = h) ∧
      (∀ h : WPField p.r, ∀ k : WPField p.r, NegSobolev (1/8) k.rep →
        k.part deletedPlane = reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(h).rep)) →
        invertedField p h = k) := by
  have hr0 : 0 < p.r := Lib.N21_2.seed_r_pos hp
  have hne : (points deletedPlane).Nonempty := ⟨1, by
    show (1:ℂ) ∈ interior (({0} : Set ℂ)ᶜ)
    rw [isOpen_compl_singleton.interior_eq]
    simp⟩
  have htop : (points (⊤ : IGBlueprint.Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨φd, hφd⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
  obtain ⟨φt, hφt⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor htop
  obtain ⟨R₀, hR₀m, hR₀⟩ := (IGBlueprint.n4_7).2 (1/8) ⊤ (by norm_num) (by norm_num)
  have hpt : points (⊤ : IGBlueprint.Window) = univ := rfl
  have hV : win (points (⊤ : IGBlueprint.Window) \ {0}) = deletedPlane := by
    rw [hpt, ← compl_eq_univ_diff]; rfl
  have hrec : ∀ g : Fld (⊤ : IGBlueprint.Window), NegSobolev (1/8) g →
      R₀ ⟨deletedPlane, restrictField deletedPlane g⟩ = g := by
    intro g hg
    have h := hR₀ {0} (fun _ _ => trivial)
      (by rw [hpt, ← compl_eq_univ_diff]; exact isOpen_compl_singleton)
      (by rw [dimH_singleton]; exact ENNReal.ofReal_pos.2 (by norm_num)) g hg
    have e : slitRecord {0} g = ⟨deletedPlane, restrictField deletedPlane g⟩ :=
      congrArg (fun V : IGBlueprint.Window => (⟨V, restrictField V g⟩ : Patch)) hV
    rwa [e] at h
  have hrep : Measurable (fun y : ModField deletedPlane p.r => y.rep) :=
    Lib.N29_1.measurable_rep_window (U := deletedPlane) hne hr0
  let P₀ : ModField deletedPlane p.r → Patch := fun y => ⟨deletedPlane, y.rep⟩
  have hP₀ : Measurable P₀ := by
    refine measurable_comap_iff.2 (measurable_const.prodMk (Measurable.of_eval fun φ => ?_))
    change Measurable (fun y : ModField deletedPlane p.r =>
      if tsupport φ ⊆ points deletedPlane then y.rep (asTest deletedPlane φ) else 0)
    split_ifs
    · exact Lib.N2_3R.measurable_fld_iff.1 hrep (asTest deletedPlane φ)
    · exact measurable_const
  have hexact : ∀ {U : IGBlueprint.Window} (a b : Fld U), reduceField p.r a = reduceField p.r b →
      ∃ j : ℤ, b = shift a (j*p.r) := by
    intro U a b h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel x y h => exact h
    | refl x =>
      exact ⟨0, DFunLike.ext _ _ fun φ => by rw [Lib.N21_2.shift_apply_window]; simp⟩
    | symm x y _ ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨-j, DFunLike.ext _ _ fun φ => ?_⟩
      rw [hj, Lib.N21_2.shift_apply_window, Lib.N21_2.shift_apply_window]
      push_cast; ring
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨j, hj⟩ := ih1
      obtain ⟨k, hk⟩ := ih2
      refine ⟨j+k, DFunLike.ext _ _ fun φ => ?_⟩
      rw [hk, hj, Lib.N21_2.shift_apply_window, Lib.N21_2.shift_apply_window,
        Lib.N21_2.shift_apply_window]
      push_cast; ring
  have hred : ∀ {U : IGBlueprint.Window} (a : Fld U) (j : ℤ),
      reduceField p.r (shift a (j*p.r)) = reduceField p.r a :=
    fun a j => (Quot.sound (r := fieldCongr p.r) ⟨j, rfl⟩).symm
  have hL2 : ∀ K : Set ℂ, IsCompact K → ∃ D : ℝ, 0 < D ∧
      ∀ φ : Test (⊤ : IGBlueprint.Window), tsupport φ ⊆ K →
        (mass φ)^2 ≤ D * sobolevSq (1/8) φ := by
    intro K hK
    refine ⟨(volume K).toReal + 1, by positivity, fun φ hφ => ?_⟩
    have hc := φ.contDiff
    have hcs := φ.hasCompactSupport
    have hφc : Continuous (φ : ℂ → ℝ) := hc.continuous
    have hi : Integrable (φ : ℂ → ℝ) := hφc.integrable_of_hasCompactSupport hcs
    have hi2 : Integrable (fun z : ℂ => (φ z)^2) := by
      refine (hφc.pow 2).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (K := tsupport (φ : ℂ → ℝ)) hcs (fun z hz => ?_)
      have h0 : (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hz
      change (φ z)^2 = 0
      rw [h0]
      norm_num
    have h2 : ∫ z, (φ z)^2 ≤ sobolevSq (1/8) φ := by
      have hw := Lib.N4_7Reg.integrable_weight hc hcs (s := 1/8) (by norm_num)
      have hFc := InteractingSLE.Sobolev.continuous_fourier_cplx hc hcs
      have h1le : ∀ η : ℂ, (1:ℝ) ≤ (1+‖η‖^2)^((1:ℝ)/8) := fun η =>
        Real.one_le_rpow (by nlinarith [sq_nonneg ‖η‖]) (by norm_num)
      have hF : Integrable (fun η : ℂ =>
          ‖FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) η‖^2) := by
        refine hw.mono' (hFc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun η => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact le_mul_of_one_le_left (by positivity) (h1le η)
      have hP : ∫ η : ℂ, ‖FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) η‖^2
          = ∫ z, (φ z)^2 := by
        have hP := SchwartzMap.integral_norm_sq_fourier (InteractingSLE.Sobolev.schwartzCplx hc hcs)
        rw [InteractingSLE.Sobolev.fourier_cplx_eq hc hcs, hP]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [InteractingSLE.Sobolev.coe_schwartzCplx, InteractingSLE.Sobolev.cplx,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hπ : (0:ℝ) < 2*π := by positivity
      have e : sobolevSq (1/8) φ = ∫ ξ : ℂ, (1+‖ξ‖^2)^((1:ℝ)/8) *
          ‖FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) ((2*π)⁻¹ • ξ)‖^2 := by
        unfold IGBlueprint.sobolevSq
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        simp only [Lib.N4_7.inner_eq_fourier]
      have hs : Integrable (fun ξ : ℂ =>
          ‖FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) ((2*π)⁻¹ • ξ)‖^2) :=
        hF.comp_smul (R := (2*π)⁻¹) (inv_ne_zero hπ.ne')
      have ht : Integrable (fun ξ : ℂ => (1+‖ξ‖^2)^((1:ℝ)/8) *
          ‖FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) ((2*π)⁻¹ • ξ)‖^2) := by
        refine ((hw.comp_smul (R := (2*π)⁻¹) (inv_ne_zero hπ.ne')).const_mul
          (((2*π)^2)^((1:ℝ)/8))).mono' ?_ (ae_of_all _ fun ξ => ?_)
        · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const
            fun _ => Or.inr (by norm_num)).mul
              ((hFc.comp (continuous_const_smul _)).norm.pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc,
            ← Real.mul_rpow (by positivity) (by positivity)]
          refine mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (by positivity)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hπ.le)]
          have e2 : (2*π)^2 * (1 + ((2*π)⁻¹*‖ξ‖)^2) = (2*π)^2 + ‖ξ‖^2 := by
            rw [mul_add, mul_one, mul_pow (2*π)⁻¹, ← mul_assoc, inv_pow,
              mul_inv_cancel₀ (pow_ne_zero 2 hπ.ne'), one_mul]
          rw [e2]
          nlinarith [Real.pi_gt_three]
      calc ∫ z, (φ z)^2 ≤ (2*π)^2 * ∫ z, (φ z)^2 :=
            le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _)
              (by nlinarith [Real.pi_gt_three])
        _ = ∫ ξ : ℂ, ‖FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) ((2*π)⁻¹ • ξ)‖^2 := by
          rw [Measure.integral_comp_inv_smul volume
            (fun η : ℂ => ‖FourierTransform.fourier (InteractingSLE.Sobolev.cplx φ) η‖^2), hP,
            Complex.finrank_real_complex, abs_of_nonneg (by positivity), smul_eq_mul]
        _ ≤ sobolevSq (1/8) φ := by
          rw [e]
          exact integral_mono hs ht fun ξ => le_mul_of_one_le_left (by positivity) (h1le ξ)
    have h3 : (volume K).toReal * ∫ z, (φ z)^2 ≥ (mass φ)^2 := by
      set v := (volume K).toReal with hv
      set a := mass φ with ha
      have hz : ∀ z, z ∉ K → φ z = 0 := fun z hz =>
        image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
      have haK : ∫ z in K, φ z = a := setIntegral_eq_integral_of_forall_compl_eq_zero hz
      have hbK : ∫ z in K, (φ z)^2 = ∫ z, (φ z)^2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by rw [hz z h]; ring
      have hK1 : IntegrableOn (fun _ : ℂ => (1:ℝ)) K := integrableOn_const hK.measure_lt_top.ne
      have h0 : 0 ≤ ∫ z in K, (v * φ z - a)^2 := integral_nonneg fun _ => sq_nonneg _
      have hx : ∫ z in K, (v * φ z - a)^2 = v^2 * (∫ z, (φ z)^2) - v * a^2 := by
        have e : (fun z => (v * φ z - a)^2) =
            fun z => v^2 * (φ z)^2 - (2*v*a) * φ z + a^2 * 1 := by
          funext z; ring
        have i1 : IntegrableOn (fun z => v^2 * (φ z)^2) K := (hi2.const_mul _).integrableOn
        have i2 : IntegrableOn (fun z => (2*v*a) * φ z) K := (hi.const_mul _).integrableOn
        have i3 : IntegrableOn (fun z => v^2 * (φ z)^2 - (2*v*a) * φ z) K := i1.sub i2
        rw [e, integral_add i3 (hK1.const_mul _), integral_sub i1 i2,
          integral_const_mul, integral_const_mul, integral_const_mul, haK, hbK, setIntegral_const]
        simp only [smul_eq_mul, mul_one, measureReal_def, ← hv]
        ring
      rcases eq_or_lt_of_le (show 0 ≤ v from ENNReal.toReal_nonneg) with h | h
      · have h' : volume K = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).1 h.symm with h | h
          · exact h
          · exact absurd h hK.measure_lt_top.ne
        have : a = 0 := by rw [← haK, setIntegral_measure_zero _ h']
        rw [this, ← h]; simp
      · rw [hx] at h0
        have : v * a^2 ≤ v * (v * ∫ z, (φ z)^2) := by nlinarith
        exact le_of_mul_le_mul_left this h
    have hS : 0 ≤ ∫ z, (φ z)^2 := integral_nonneg fun _ => sq_nonneg _
    have hv : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
    calc (mass φ)^2 ≤ (volume K).toReal * ∫ z, (φ z)^2 := h3
      _ ≤ ((volume K).toReal + 1) * sobolevSq (1/8) φ :=
        mul_le_mul (by linarith) h2 hS (by linarith)
  have hshift : ∀ (g : Fld (⊤ : IGBlueprint.Window)) (c : ℝ), NegSobolev (1/8) g →
      NegSobolev (1/8) (shift g c) := by
    intro g c hg K hKU hK
    obtain ⟨C, hC, hg⟩ := hg K hKU hK
    obtain ⟨D, hD, hm⟩ := hL2 K hK
    refine ⟨2*C + 2*c^2*D, by positivity, fun φ hφ => ?_⟩
    rw [Lib.N21_2.shift_apply_window]
    nlinarith [hg φ hφ, sq_nonneg (g φ - c*mass φ),
      mul_le_mul_of_nonneg_left (hm φ hφ) (sq_nonneg c)]
  refine ⟨fun y => reduceField p.r (R₀ (P₀ y)), ?_, ?_, ?_⟩
  · exact (show Measurable (reduceField (U := (⊤ : IGBlueprint.Window)) p.r) from fun _ h => h).comp
      (hR₀m.comp hP₀)
  · filter_upwards [WholeRegular p hp] with h hh
    have h1 : reduceField p.r h.rep = h := (Lib.N21_2.rep_spec_window hr0 hφt h).1
    have h2 : reduceField p.r (h.part deletedPlane).rep = h.part deletedPlane :=
      (Lib.N21_2.rep_spec_window hr0 hφd _).1
    have h3 : reduceField p.r (restrictField deletedPlane h.rep) =
        reduceField p.r (h.part deletedPlane).rep := h2.symm
    obtain ⟨j, hj⟩ := hexact _ _ h3
    have hj' : (h.part deletedPlane).rep = restrictField deletedPlane (shift h.rep (j*p.r)) :=
      hj.trans (Lib.N21_2.restrict_shift le_top _ _).symm
    have e : P₀ (h.part deletedPlane) =
        ⟨deletedPlane, restrictField deletedPlane (shift h.rep (j*p.r))⟩ :=
      congrArg (fun g => (⟨deletedPlane, g⟩ : Patch)) hj'
    change reduceField p.r (R₀ (P₀ (h.part deletedPlane))) = h
    rw [e, hrec _ (hshift _ _ hh), hred]
    exact h1
  · intro h k hk heq
    have h1 : reduceField p.r k.rep = k := (Lib.N21_2.rep_spec_window hr0 hφt k).1
    obtain ⟨j, hj⟩ := hexact (restrictField deletedPlane k.rep)
      (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(h).rep)) heq
    have hk1 : inversionPair p h.rep (shift k.rep (j*p.r)) :=
      ⟨hshift _ _ hk, (Lib.N21_2.restrict_shift le_top _ _).trans hj.symm⟩
    have h2 : inversionPair p h.rep (Classical.epsilon (inversionPair p h.rep)) :=
      Classical.epsilon_spec ⟨_, hk1⟩
    have h3 : Classical.epsilon (inversionPair p h.rep) = shift k.rep (j*p.r) := by
      rw [← hrec _ h2.1, ← hrec _ hk1.1, h2.2, hk1.2]
    change reduceField p.r (Classical.epsilon (inversionPair p h.rep)) = k
    rw [h3, hred]
    exact h1

end IGBlueprint.Lib.N34_2
