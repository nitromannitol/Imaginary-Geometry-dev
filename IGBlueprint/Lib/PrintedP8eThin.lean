import IGBlueprint.RealReadings
import IGBlueprint.DiskMean
import IGBlueprint.Lib.N62_8FinRdMean
import IGBlueprint.Lib.N59_2ThinSupport

/-!
# Boundary values of a field given by a function on a half disc

A bounded continuous function on a half disc with a limit at almost every point of the diameter has
that limit as its boundary value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin IGBlueprint.Lib.N62_8Fin

theorem eventually_sq_maps {r : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hKI : Complex.re '' K ⊆ Ioo (-r) r) (hKH : K ⊆ H) :
    ∀ᶠ n in atTop, MapsTo (sq (tn n)) K (halfDisk r) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, ‖sq t z‖ < r := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have h0 : sq 0 z = (z.re : ℂ) := by simp [N59_2Fin.sq]
    have h1 : ‖sq 0 z‖ < r := by
      rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hKI ⟨z, hz, rfl⟩
    exact (continuous_norm.comp continuous_sq_pair).continuousAt.eventually_lt_const h1
  filter_upwards [tendsto_tn.eventually h] with n hn z hz
  refine ⟨?_, mem_ball_zero_iff.2 (hn z hz)⟩
  show 0 < (sq (tn n) z).im
  rw [sq_im]; exact mul_pos (tn_pos n) (hKH hz)

/-- **The boundary value of a field given by a function on a half disc.** -/
theorem thin_limit {V : ℂ → ℝ} {r C b : ℝ} (hVc : ContinuousOn V (halfDisk r))
    (hVb : ∀ z ∈ halfDisk r, |V z| ≤ C)
    (hlim : ∀ᵐ x : ℝ, x ∈ Ioo (-r) r → Tendsto V (𝓝[H] (x : ℂ)) (𝓝 b))
    (g : Fld (hCap r)) (hg : Represents g (halfDisk r) V) :
    boundaryValue g (Ioo (-r) r) b := by
  intro K hK hKH hKI Φ hΦ ⟨c, hc⟩
  have hmaps := eventually_sq_maps hK hKI hKH
  have hsupp : ∀ᶠ n in atTop, tsupport (thinTest (Φ n) n) ⊆ halfDisk r := by
    filter_upwards [hmaps] with n hn z hz
    obtain ⟨y, hy, rfl⟩ := N59_2.thinTest_support_compact hK (hΦ n) n hz
    have e : N28_3.restoreHeight (((2 : ℝ) ^ n)⁻¹, y) = sq (tn n) y := by
      simp [N28_3.restoreHeight, N59_2Fin.sq, tn]
    show N28_3.restoreHeight (((2 : ℝ) ^ n)⁻¹, y) ∈ halfDisk r
    rw [e]; exact hn hy
  have hcap : points (hCap r) = halfDisk r := (N26_2.isOpen_halfDisk r).interior_eq
  refine ⟨hsupp.mono fun n h => h.trans hcap.ge, ?_⟩
  -- the pairing with the thin tests
  have hpair : ∀ᶠ n in atTop, g (asTest (hCap r) (thinTest (Φ n) n)) - b * ∫ z, Φ n z =
      ∫ z in K, (V (sq (tn n) z) - b) * Φ n z := by
    filter_upwards [hmaps, hsupp] with n hn hs
    have hcd : ContDiff ℝ ∞ (thinTest (Φ n) n) := by
      have h1 := (Φ n).contDiff
      have e : thinTest (Φ n) n = fun z => (tn n)⁻¹ * Φ n (sq (tn n)⁻¹ z) :=
        funext fun z => thin_eq (Φ n) n z
      rw [e]
      exact contDiff_const.mul (h1.comp (contDiff_sq _))
    have hcs : HasCompactSupport (thinTest (Φ n) n) :=
      HasCompactSupport.of_support_subset_isCompact
        (hK.image (N28_3.contDiff_restoreHeight.continuous.comp
          (continuous_const.prodMk continuous_id)))
        ((subset_tsupport _).trans (N59_2.thinTest_support_compact hK (hΦ n) n))
    have hex : ∃ ψ : Test (hCap r), ∀ z, ψ z = thinTest (Φ n) n z :=
      ⟨⟨thinTest (Φ n) n, hcd, hcs, hs.trans hcap.ge⟩, fun _ => rfl⟩
    have hψ : ∀ z, asTest (hCap r) (thinTest (Φ n) n) z = thinTest (Φ n) n z :=
      Classical.epsilon_spec hex
    have h1 := hg (asTest (hCap r) (thinTest (Φ n) n))
      ((asTest (hCap r) (thinTest (Φ n) n)).tsupport_subset.trans hcap.le)
    have h2 : (∫ z, V z * asTest (hCap r) (thinTest (Φ n) n) z) = ∫ z, V (sq (tn n) z) * Φ n z := by
      simp only [hψ]
      exact integral_thin_mul (Φ n) n V
    have hz0 : ∀ z, z ∉ K → Φ n z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hΦ n h)
    have hs' : ∀ f : ℂ → ℝ, (∫ z in K, f z * Φ n z) = ∫ z, f z * Φ n z := fun f =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hz0 z hz, mul_zero]
    have hcn : ContinuousOn (fun z => V (sq (tn n) z)) K :=
      hVc.comp (continuous_sq _).continuousOn hn
    have i1 : IntegrableOn (fun z => V (sq (tn n) z) * Φ n z) K :=
      (hcn.mul (Φ n).continuous.continuousOn).integrableOn_compact hK
    have i2 : IntegrableOn (fun z => b * Φ n z) K :=
      (continuousOn_const.mul (Φ n).continuous.continuousOn).integrableOn_compact hK
    have e5 := integral_sub i1 i2
    have e6 : (∫ z in K, b * Φ n z) = b * ∫ z, Φ n z := by
      rw [hs' fun _ => b]; exact integral_const_mul _ _
    rw [h1, h2, ← hs' fun z => V (sq (tn n) z), ← e6, ← e5]
    congr 1
    funext z; ring
  refine Tendsto.congr' (hpair.mono fun _ h => h.symm) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmaps
  rw [← tendsto_add_atTop_iff_nat N]
  have hcn : ∀ n, ContinuousOn (fun z => V (sq (tn (n + N)) z)) K := fun n =>
    hVc.comp (continuous_sq _).continuousOn (hN _ (Nat.le_add_left _ _))
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hae : ∀ᵐ z : ℂ, z.re ∈ Ioo (-r) r → Tendsto V (𝓝[H] (z.re : ℂ)) (𝓝 b) := by
    obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hlim)
    have h0 : volume (Complex.measurableEquivRealProd ⁻¹' (S ×ˢ univ)) = 0 := by
      rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        (hSm.prod MeasurableSet.univ).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
        hS0, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzI
    by_contra hcon
    exact hz ⟨hsub fun h => hcon (h hzI), mem_univ _⟩
  have hL : Tendsto (fun n => ∫ z in K, (V (sq (tn (n + N)) z) - b) ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict K)
      (F := fun n z => (V (sq (tn (n + N)) z) - b) ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (C + |b|) ^ 2)
      (fun n => (((hcn n).sub continuousOn_const).pow 2).aestronglyMeasurable hK.measurableSet)
      (integrable_const _)
      (fun n => by
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
        exact add_le_add (hVb _ (hN _ (Nat.le_add_left _ _) hz)) le_rfl)
      (by
        filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hae] with z hz h3
        have h5 := h3 (hKI ⟨z, hz, rfl⟩)
        have h6 : Tendsto (fun n => sq (tn (n + N)) z) atTop (𝓝[H] (z.re : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2
            ⟨?_, Eventually.of_forall fun n => (hN _ (Nat.le_add_left _ _) hz).1⟩
          have h7 : Tendsto (fun n => sq (tn (n + N)) z) atTop (𝓝 (sq 0 z)) :=
            (continuous_sq_pair.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
              (tendsto_tn.comp (tendsto_add_atTop_nat N))
          have h8 : sq 0 z = (z.re : ℂ) := by simp [N59_2Fin.sq]
          rwa [h8] at h7
        have h9 := ((h5.comp h6).sub_const b).pow 2
        simpa using h9)
    simpa using this
  have hc0 : 0 ≤ c := (integral_nonneg fun z => sq_nonneg (Φ 0 z)).trans (test_l2 (hc 0))
  have j1 : ∀ n, IntegrableOn (fun z => (V (sq (tn (n + N)) z) - b) ^ 2) K := fun n =>
    (((hcn n).sub continuousOn_const).pow 2).integrableOn_compact hK
  have j2 : ∀ n, IntegrableOn (fun z => Φ (n + N) z ^ 2) K := fun n =>
    (((Φ (n + N)).continuous.continuousOn).pow 2).integrableOn_compact hK
  have j3 : ∀ n, (∫ z in K, Φ (n + N) z ^ 2) ≤ c := fun n => by
    refine le_trans (le_of_eq ?_) (test_l2 (hc (n + N)))
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hΦ (n + N) h)]; norm_num
  exact l2_small hc0 j1 j2 j3 hL

end IGBlueprint.PrintedIV.Segment
