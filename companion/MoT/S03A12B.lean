import MoT.Anc3Def
import MoT.S03F4C
import MoT.S03A5A
import MoT.S03F1C

/-!
# A12, part B: the kernels `-log|z-w| + g` and `-log|z-w| - log|z-w̄| + g` against a test, and the shift by a test

`potL K φ z = ∫ K(w,z) φ(w) dw` is continuous on `U`, and up to a flat edge; the density `exp ((h, φ) - V/2)` shifts `h` by it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Convolution

namespace MoT.S03A12

open MoT.Anc MoT.S03F1 MoT.S03A5 MoT.S03F4

variable {U : Window}

/-- The covariance of `(h, φ)` with `h` at `z`. -/
def potL (K : ℂ → ℂ → ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ := ∫ w, K w z * φ w

/-! ## Local integrability and continuity -/

theorem loc_kerC (z : ℂ) : LocallyIntegrable fun w => kerC w z := by
  have h := (QuantumZipper.K3.locallyIntegrable_log_norm).neg
  intro x
  obtain ⟨s, hs, hi⟩ := h (x - z)
  refine ⟨(fun w => w - z) ⁻¹' s, (continuous_sub_right z).continuousAt.preimage_mem_nhds hs, ?_⟩
  exact (measurePreserving_sub_right volume z).integrableOn_comp_preimage (MeasurableEquiv.subRight z).measurableEmbedding |>.2 hi

theorem continuous_potC (φ : Test U) : Continuous (potL kerC φ) := by
  have hl : LocallyIntegrable (fun v : ℂ => -Real.log ‖v‖) := QuantumZipper.K3.locallyIntegrable_log_norm.neg
  have h := φ.hasCompactSupport.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hl φ.continuous
  convert h using 1
  funext z
  unfold potL convolution
  rw [← integral_sub_left_eq_self _ volume z]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply', kerC]
  rw [show z - t - z = -t by ring, norm_neg]

theorem int_kerC (φ : Test U) (z : ℂ) : Integrable fun w => kerC w z * φ w :=
  integrable_mul_test ((loc_kerC z).locallyIntegrableOn _) φ

section Rest
variable {g : ℂ → ℂ → ℝ} {S : Set ℂ}

theorem cont_left (hUS : points U ⊆ S) (hg : Cont2 g S) {z : ℂ} (hz : z ∈ S) : ContinuousOn (fun w => g w z) (points U) :=
  ContinuousOn.comp (f := fun w : ℂ => (w, z)) hg (by fun_prop) fun _ hw => ⟨hUS hw, hz⟩

theorem loc_g (hUS : points U ⊆ S) (hg : Cont2 g S) {z : ℂ} (hz : z ∈ S) : LocallyIntegrableOn (fun w => g w z) (points U) :=
  (cont_left hUS hg hz).locallyIntegrableOn (measurableSet_points U)

theorem continuousOn_potG (hUS : points U ⊆ S) (hg : Cont2 g S) (φ : Test U) : ContinuousOn (potL g φ) S := by
  refine continuousOn_integral_of_compact_support (f := fun z w => g w z * φ w) φ.hasCompactSupport.isCompact ?_
    fun z w _ hw => by simp only [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  rintro ⟨z, w⟩ ⟨hz, -⟩
  by_cases hw : w ∈ points U
  · have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => g p.2 p.1) (S ×ˢ points U) (z, w) :=
      (hg.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hUS hp.2, hp.1⟩) (z, w) ⟨hz, hw⟩
    have h2 : ContinuousWithinAt (fun p : ℂ × ℂ => g p.2 p.1 * φ p.2) (S ×ˢ points U) (z, w) :=
      h1.mul (φ.continuous.comp continuous_snd).continuousWithinAt
    refine h2.mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod self_mem_nhdsWithin (U.isOpen.mem_nhds hw)
  · have h1 : (tsupport φ)ᶜ ∈ 𝓝 w := (isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hw (φ.tsupport_subset h)
    refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℝ))).congr ?_)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h1] with p hp
    simp only [Function.uncurry, image_eq_zero_of_notMem_tsupport hp, mul_zero]

/-- Interior: the kernel. -/
theorem loc_bulk (hg : Cont2 g (points U)) {z : ℂ} (hz : z ∈ points U) :
    LocallyIntegrableOn (fun w => bulkKer g w z) (points U) :=
  ((loc_kerC z).locallyIntegrableOn _).add (loc_g subset_rfl hg hz)

theorem cont_bulk (hg : Cont2 g (points U)) (φ : Test U) : ContinuousOn (potL (bulkKer g) φ) (points U) := by
  refine ((continuous_potC φ).continuousOn.add (continuousOn_potG subset_rfl hg φ)).congr fun z hz => ?_
  show _ = potL kerC φ z + potL g φ z
  unfold potL
  rw [← integral_add (int_kerC φ z) (integrable_mul_test (loc_g subset_rfl hg hz) φ)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [bulkKer, kerC]; ring

/-- Edge: the kernel. -/
theorem loc_edge (hUS : points U ⊆ S) (hg : Cont2 g S) {z : ℂ} (hz : z ∈ S) :
    LocallyIntegrableOn (fun w => edgeKer g w z) (points U) := by
  have h := (((loc_kerC z).add (loc_kerC (star z))).locallyIntegrableOn (points U)).add (loc_g hUS hg hz)
  refine h.congr (ae_of_all _ fun w => ?_)
  simp only [Pi.add_apply, edgeKer, kerH_eq]

theorem cont_edge (hUS : points U ⊆ S) (hg : Cont2 g S) (φ : Test U) : ContinuousOn (potL (edgeKer g) φ) S := by
  refine (((continuous_potC φ).add ((continuous_potC φ).comp continuous_star)).continuousOn.add
    (continuousOn_potG hUS hg φ)).congr fun z hz => ?_
  show _ = potL kerC φ z + potL kerC φ (star z) + potL g φ z
  unfold potL
  rw [← integral_add (int_kerC φ z) (int_kerC φ (star z)),
    ← integral_add (f := fun w => kerC w z * φ w + kerC w (star z) * φ w) ((int_kerC φ z).add (int_kerC φ (star z))) (integrable_mul_test (loc_g hUS hg hz) φ)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [edgeKer, kerH_eq]; ring

end Rest

/-! ## The shift -/

/-- A kernel cut off outside `U`. -/
def cutK (U : Window) (g : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := if z ∈ points U ∧ w ∈ points U then g z w else 0

theorem ker_add {K g : ℂ → ℂ → ℝ} (hK : Ker U K) (hs : ∀ z ∈ points U, ∀ w ∈ points U, g z w = g w z)
    (hg : Cont2 g (points U)) : Ker U fun z w => K z w + cutK U g z w := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · rw [hK.symm]
    unfold cutK
    by_cases h : z ∈ points U ∧ w ∈ points U
    · rw [ite_eq_left h, ite_eq_left h.symm, hs z h.1 w h.2]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  · have hc : IsCompact (tsupport φ ×ˢ tsupport ψ) := φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact
    have h1 : IntegrableOn (fun p : ℂ × ℂ => g p.1 p.2 * φ p.1 * ψ p.2) (tsupport φ ×ˢ tsupport ψ) (volume.prod volume) := by
      refine ContinuousOn.integrableOn_compact hc ?_
      exact ((hg.mono (prod_mono φ.tsupport_subset ψ.tsupport_subset)).mul
        (φ.continuous.comp continuous_fst).continuousOn).mul (ψ.continuous.comp continuous_snd).continuousOn
    have h2 : Integrable (fun p : ℂ × ℂ => g p.1 p.2 * φ p.1 * ψ p.2) (volume.prod volume) := by
      refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 h1
      by_contra h
      rcases not_and_or.1 h with h | h
      · exact hp (by simp only [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_mul])
      · exact hp (by simp only [image_eq_zero_of_notMem_tsupport h, mul_zero])
    refine ((hK.int φ ψ).add h2).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, cutK]
    split_ifs with h
    · ring
    · rcases not_and_or.1 h with h | h
      · simp only [test_off φ h]; ring
      · simp only [test_off ψ h]; ring

/-- **The shift by one test**: `E e^{(h,φ)} G(h) = e^{V/2} E G(h + potL K φ)`. -/
theorem tilt_shift {K K' : ℂ → ℂ → ℝ} (hK' : Ker U K') (he : ∀ z ∈ points U, ∀ w ∈ points U, K z w = K' z w)
    {μ : Measure (Fld U)} (hμ : IsGaussField U K μ) (φ : Test U) (hl : LocallyIntegrableOn (potL K φ) (points U)) :
    ∃ c : ℝ, ∀ G : Fld U → ℝ≥0∞, Measurable G →
      ∫⁻ h, ex (h φ) * G h ∂μ = ex c * ∫⁻ h, G (h + regular U (potL K φ)) ∂μ := by
  have hp := hμ.1
  have hμ' : IsGaussField U K' μ := by
    refine ⟨hp, fun φ => (hμ.2 φ).trans ?_⟩
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
    by_cases hz : z ∈ points U
    · by_cases hw : w ∈ points U
      · simp only [he z hz w hw]
      · simp only [test_off φ hw, mul_zero]
    · simp only [test_off φ hz, mul_zero, zero_mul]
  have H : Gau ⊤ K' μ id := isGauss_iff_gau.1 (isGauss_id.2 hμ')
  have C : CG ⊤ μ id := ⟨hp, aemeasurable_id, fun ψ hψ => ⟨_, (H.law hK' hψ).2⟩⟩
  have hD : IsDir ⊤ μ id (potL K φ) fun h => h φ := by
    refine ⟨(measurable_eval φ).aemeasurable, ⟨fun _ => φ, fun _ => trivial, by simp⟩, fun ψ hψ => ?_⟩
    refine (H.mul hK' trivial hψ).trans ?_
    rw [pair_symm hK', ← integral_potT]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ points U
    · simp only [potT, potL]
      rw [mul_comm]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ points U
      · simp only [he w hw z hz, hK'.symm z w]
      · simp only [test_off φ hw, mul_zero]
    · simp only [test_off ψ hz, mul_zero, zero_mul]
  have key := law_field C hl hD
  set V := ∫ h : Fld U, (h φ) ^ 2 ∂μ
  refine ⟨V / 2, fun G hG => ?_⟩
  have hd : Measurable fun h : Fld U => ex (h φ - V / 2) := measurable_ex.comp ((measurable_eval φ).sub_const _)
  have h1 : ∫⁻ h, G h ∂(tilt μ (fun h => h φ) V) = ∫⁻ h, G (h + regular U (potL K φ)) ∂μ := by
    rw [← lintegral_map hG (Lib.N25_2.measurable_add_fld _), ← show (tilt μ (fun h : Fld U => h φ) V).map id = μ.map fun T => T + regular U (potL K φ) from key,
      Measure.map_id]
  rw [← h1]
  unfold tilt
  have h2 : ∫⁻ h, G h ∂(μ.withDensity fun h => ENNReal.ofReal (dens (fun h : Fld U => h φ) V h)) =
      ∫⁻ h, ex (h φ - V / 2) * G h ∂μ := lintegral_withDensity_eq_lintegral_mul _ hd hG
  rw [h2, ← lintegral_const_mul (f := fun h => ex (h φ - V / 2) * G h) _ (hd.mul hG)]
  refine lintegral_congr fun h => ?_
  rw [← mul_assoc, ← ex_add]
  congr 2
  ring

end MoT.S03A12
