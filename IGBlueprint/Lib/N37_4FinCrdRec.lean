import IGBlueprint.Lib.N37_4FinGrpTl
import IGBlueprint.Lib.N37_3Carry
import IGBlueprint.Lib.N29_7FinDense
import IGBlueprint.Lib.N30_2FinProp

/-!
# Node 37.4, `LensStep`: the harmonic mean of a free field is read from the field

`gau_free`: the characters of a free field on the half-plane with a harmonic mean. `exists_rec`: for a test `ρ` there are tests `A n`, the same
for all harmonic means, whose values converge almost surely to the integral of the mean against `ρ`. `exists_sep`: for a harmonic `m₀` there is a
measurable set of fields which has full measure for the mean `m₀` and which determines `m₀` among all harmonic means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint.Lib.N30_2AmbientCov

variable {m m₀ : ℂ → ℝ}

theorem prob_free (hm : Harmonic H m) : IsProbabilityMeasure (gffLaw hWin m) :=
  N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3Cy.locInt_harmH hm)

/-- The characters of the free field with a harmonic mean. -/
theorem gau_free (hm : Harmonic H m) : Gau hWin (gffLaw hWin m) (fun T => T) (regular hWin m) := fun φ => by
  have h1 := N37_3.integral_exp_gffLaw (N37_3Cy.locInt_harmH hm) φ
  have h2 : ∀ T : HField, cis (T φ) = Complex.exp (Complex.I * (T φ : ℂ)) := fun T => by unfold cis; rw [mul_comm]
  simp only [h2]
  rw [h1, N25_2.regular_apply (N37_3Cy.locInt_harmH hm)]
  unfold charGaussian
  congr 2
  show (((1 / 2 : ℝ) * greenCov (points hWin) φ φ : ℝ) : ℂ) = _
  push_cast; ring

/-- **The mean is read from the field**, by tests which do not depend on the mean. -/
theorem exists_rec (ρ : HTest) : ∃ A : ℕ → HTest, ∀ m, Harmonic H m →
    ∀ᵐ T ∂gffLaw hWin m, Tendsto (fun n => T (A n)) atTop (𝓝 (∫ z, m z * ρ z)) := by
  have hU := N37_3.hWin_adm
  have h1 : ∀ n : ℕ, ∃ θ : zsSub (hWin : Set ℂ), ‖ambientRiesz hWin ρ - gradFeat hWin θ.1‖ < (1 / 2 : ℝ) ^ n := fun n => by
    obtain ⟨θ, hθ⟩ := (denseRange_gradLin hWin).exists_dist_lt ⟨ambientRiesz hWin ρ, ambientRiesz_mem hWin ρ⟩
      (by positivity : (0 : ℝ) < (1 / 2) ^ n)
    exact ⟨θ, by rw [dist_eq_norm] at hθ; exact hθ⟩
  choose θ hθ using h1
  refine ⟨fun n => ρ - lapOf hWin (θ n).1, fun m hm => ?_⟩
  have := prob_free hm
  have hc := gau_free hm
  have hl := N37_3Cy.locInt_harmH hm
  have hM : ∀ n, regular hWin m (lapOf hWin (θ n).1) = 0 := fun n => by
    rw [show lapOf hWin (θ n).1 = cmTestOn (θ n) from N26_1Fin.asTest_negLap (θ n)]
    exact N30_2Fin.HD.lap hWin.isOpen (N30_2Fin.HD.regular hm) (θ n) (θ n).2.2.2
  set X : ℕ → HField → ℝ := fun n T => dev (fun T => T) (regular hWin m) ρ T - dev (fun T => T) (regular hWin m) (lapOf hWin (θ n).1) T with hX
  have hXm : ∀ n, Measurable (X n) := fun n => (measurable_dev measurable_id _).sub (measurable_dev measurable_id _)
  have hXi : ∀ n, Integrable (X n) (gffLaw hWin m) := fun n =>
    ((dev_memLp hU le_rfl (h := fun T => T) measurable_id hc _).integrable one_le_two).sub
      ((dev_memLp hU le_rfl (h := fun T => T) measurable_id hc _).integrable one_le_two)
  have h2 : ∀ n, ∫⁻ T, ‖X n T‖ₑ ∂gffLaw hWin m ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n => by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hXi n)]
    refine ENNReal.ofReal_le_ofReal ((dev_dist hU le_rfl hc ρ (lapOf hWin (θ n).1)).trans ?_)
    rw [riesz_lapOf hU le_rfl (θ n).2]
    exact (hθ n).le
  have h3 : ∫⁻ T, ∑' n, ‖X n T‖ₑ ∂gffLaw hWin m ≠ ∞ := by
    rw [lintegral_tsum fun n => (hXm n).enorm.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n => (hXm n).enorm.aemeasurable) h3] with T hT
  have h4 : Tendsto (fun n => X n T) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hT.ne
  have h5 : ∀ n, T (ρ - lapOf hWin (θ n).1) = X n T + ∫ z, m z * ρ z := fun n => by
    rw [← N25_2.regular_apply (W := hWin) hl ρ]
    show _ = T ρ - regular hWin m ρ - (T (lapOf hWin (θ n).1) - regular hWin m (lapOf hWin (θ n).1)) + _
    rw [hM, map_sub]; ring
  simp only [h5]
  simpa using h4.add_const (∫ z, m z * ρ z)

/-! ### A countable family of tests -/

/-- The listed tests of the half-plane. -/
def lst (j : ℕ × ℕ) : HTest := asTest hWin (N29_7Fin.gen hWin j)

theorem coe_asTest {W : Window} {φ : TestC} (h : tsupport (φ : ℂ → ℝ) ⊆ points W) (z : ℂ) : asTest W φ z = φ z := by
  have hex : ∃ ψ : Test W, ∀ z, ψ z = φ z := ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec hex z

theorem coe_lst {j : ℕ × ℕ} (z : ℂ) : lst j z = N29_7Fin.gen hWin j z := by
  refine coe_asTest ?_ z
  have h0 : ∀ z ∉ (exhaustK hWin j.1 : Set ℂ), N29_7Fin.gen hWin j z = 0 := fun z hz =>
    (denseSeqK hWin j.1 j.2).zero_on_compl hz
  exact (closure_minimal (fun z hz => by by_contra hn; exact hz (h0 z hn)) (exhaustK hWin j.1).isCompact.isClosed).trans
    (exhaustK_subset hWin j.1)

theorem eq_of_lst (hm : Harmonic H m) (h0 : Harmonic H m₀) (h : ∀ j, ∫ z, m z * lst j z = ∫ z, m₀ z * lst j z) : EqOn m m₀ H := by
  have key : ∀ (u : ℂ → ℝ), Harmonic H u → ∀ φ : HTest, ∀ (n : ℕ) (k : ℕ → ℕ),
      (∀ z ∉ (exhaustK hWin n : Set ℂ), φ z = 0) → (∀ i, ∀ z ∉ (exhaustK hWin n : Set ℂ), N29_7Fin.gen hWin (n, k i) z = 0) →
      ∀ φ' : TestC, (∀ z, φ' z = φ z) → (∀ g : PlaneField, Tendsto (fun i => g (N29_7Fin.gen hWin (n, k i))) atTop (𝓝 (g φ'))) →
      Tendsto (fun i => ∫ z, u z * lst (n, k i) z) atTop (𝓝 (∫ z, u z * φ z)) := by
    intro u hu φ n k h1 h2 φ' h3 h4
    set K : Set ℂ := (exhaustK hWin n : Set ℂ) with hK
    have hKc : IsCompact K := (exhaustK hWin n).isCompact
    have hKH : K ⊆ H := exhaustK_subset hWin n
    have hi : IntegrableOn u K := ((show ContinuousOn u K from fun z hz =>
      (hu z (hKH hz)).1.continuousAt.continuousWithinAt)).integrableOn_compact hKc
    have hl : LocallyIntegrableOn (K.indicator u) (points (⊤ : Window)) :=
      ((integrable_indicator_iff hKc.measurableSet).2 hi).locallyIntegrable.locallyIntegrableOn _
    have h5 := h4 (regular ⊤ (K.indicator u))
    have h6 : ∀ (ψ : TestC) (χ : ℂ → ℝ), (∀ z, χ z = ψ z) → (∀ z ∉ K, ψ z = 0) → regular ⊤ (K.indicator u) ψ = ∫ z, u z * χ z :=
      fun ψ χ e1 e2 => by
        rw [N25_2.regular_apply hl]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show K.indicator u z * ψ z = u z * χ z
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz, e1]
        · rw [e1, e2 z hz, mul_zero, mul_zero]
    rw [h6 φ' φ (fun z => (h3 z).symm) fun z hz => by rw [h3, h1 z hz]] at h5
    exact h5.congr fun i => h6 _ _ (fun z => coe_lst z) (h2 i)
  have hl := N37_3Cy.locInt_harmH hm
  have hl0 := N37_3Cy.locInt_harmH h0
  have h7 : regular hWin m = regular hWin m₀ := N25_2.fld_ext fun φ => by
    rw [N25_2.regular_apply hl, N25_2.regular_apply hl0]
    let φ' : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ _ => trivial⟩
    obtain ⟨n, k, b, -, h1, h2, -, h4⟩ := N29_7Fin.exists_gen_in hWin φ' φ.tsupport_subset
    have a1 := key m hm φ n k h1 h2 φ' (fun _ => rfl) h4
    have a2 := key m₀ h0 φ n k h1 h2 φ' (fun _ => rfl) h4
    simp only [h] at a1
    exact tendsto_nhds_unique a1 a2
  intro z hz
  obtain ⟨g, hg1, hg2⟩ := N30_2Fin.HD.regular (U := hWin) hm
  have e1 := N26_2.hvalue_eq (U := hWin) (T := regular hWin m) hWin.isOpen subset_rfl hm (fun φ _ => N25_2.regular_apply hl φ) hz
  have e2 := N26_2.hvalue_eq (U := hWin) (T := regular hWin m) hWin.isOpen subset_rfl h0 (fun φ _ => by rw [h7]; exact N25_2.regular_apply hl0 φ) hz
  rw [← e1, e2]

/-- **A set of fields which determines the harmonic mean.** -/
theorem exists_sep (h0 : Harmonic H m₀) : ∃ T : Set HField, MeasurableSet T ∧ (∀ᵐ f ∂gffLaw hWin m₀, f ∈ T) ∧
    ∀ m, Harmonic H m → (∀ᵐ f ∂gffLaw hWin m, f ∈ T) → EqOn m m₀ H := by
  choose A hA using fun j : ℕ × ℕ => exists_rec (lst j)
  refine ⟨⋂ j, {f | Tendsto (fun n => f (A j n)) atTop (𝓝 (∫ z, m₀ z * lst j z))}, ?_, ?_, fun m hm h => ?_⟩
  · refine MeasurableSet.iInter fun j => measurableSet_tendsto_fun (fun n => measurable_distOn_apply _) measurable_const
  · simp only [mem_iInter]
    exact ae_all_iff.2 fun j => hA j m₀ h0
  · have := prob_free hm
    refine eq_of_lst hm h0 fun j => ?_
    obtain ⟨f, h1, h2⟩ := (h.and (hA j m hm)).exists
    exact tendsto_nhds_unique h2 (mem_iInter.1 h1 j)

end IGBlueprint.Lib.N37_4Fin
