import IGBlueprint.Lib.N39_4FinHar
import IGBlueprint.Lib.N39_4FinTrb
import IGBlueprint.Lib.N39_3FinRep
import InteractingSLE.Spec.Sobolev.ThinRange

/-!
# Node 39.4: vectors, functions and series

`sum_vec`: a square summable sequence gives a vector. `vec_fun`: a vector of the energy space is a function in the square mean. `iso_series`: the
variable of `S ρ` is almost surely the sum of its series, when the coefficients are square summable. `adj_test`: the adjoint of the cut deviation on a test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

variable {U W : Window}

theorem sum_vec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type} (b : HilbertBasis ι ℝ H) (y : ι → ℝ)
    {l : ℝ} (hl : 0 ≤ l) (h : ∑' i, ENNReal.ofReal (y i ^ 2) ≤ ENNReal.ofReal l) : ∃ ζ : H, HasSum (fun i => y i • b i) ζ ∧ ‖ζ‖ ^ 2 ≤ l := by
  have h1 : Summable fun i => y i ^ 2 := by
    have h2 := ENNReal.summable_toReal (h.trans_lt ENNReal.ofReal_lt_top).ne
    exact h2.congr fun i => ENNReal.toReal_ofReal (sq_nonneg _)
  have h3 : Memℓp y 2 := memℓp_gen (by
    refine h1.congr fun i => ?_
    simp)
  have h4 := b.hasSum_repr_symm ⟨y, h3⟩
  refine ⟨_, h4, ?_⟩
  refine le_of_tendsto ((h4.norm).pow 2) (.of_forall fun s => ?_)
  change ‖∑ i ∈ s, y i • b i‖ ^ 2 ≤ l
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  rw [← ENNReal.ofReal_le_ofReal_iff hl]
  refine le_trans (le_of_eq ?_) ((ENNReal.sum_le_tsum s).trans h)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

/-- A vector is a function in the square mean. -/
theorem vec_fun (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (ζ : EH U) :
    ∃ w : ℂ → ℝ, MemLp w 2 ∧ ∀ φ : Test U, ∫ z, w z * φ z = ⟪ζ, rz φ⟫ := by
  have hA := adm_bdd hU
  obtain ⟨y, hy, hyl⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin U ζ)
  choose u hu using hy
  have hul : Tendsto (fun k => gradLin U (u k)) atTop (𝓝 ζ) := by simpa only [hu] using hyl
  have hb : (⊥ : Window) ≤ U := bot_le
  have he : ζ ∈ (sub hb)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun v hv => ?_
    have h1 : v ∈ ({0} : Set (EH U)) := sub_ind hb isClosed_singleton (fun f => ?_) hv
    · rw [show v = 0 from h1, inner_zero_left]
    · have h2 : inc hb f = 0 := Subtype.ext (funext fun z => image_eq_zero_of_notMem_tsupport fun h => f.2.2.2 h)
      rw [h2, map_zero]; exact mem_singleton _
  obtain ⟨w, gh, h1, h2, -⟩ := lim_rep hU hne hb he hul
  refine ⟨w, h1, fun φ => ?_⟩
  have h3 := pair_lim (fun k => zs_memLp (u k).2) h1 (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport (p := 2)) h2
  have h4 : Tendsto (fun k => ⟪gradLin U (u k), rz φ⟫) atTop (𝓝 ⟪ζ, rz φ⟫) := hul.inner tendsto_const_nhds
  refine tendsto_nhds_unique h3 (h4.congr fun k => ?_)
  rw [real_inner_comm, rz_inner hA hne]

/-- **The series of a variable.** -/
theorem iso_series (hA : ZBAdmissible U) (hne : (points U).Nonempty) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ H) (S : H →L[ℝ] EH U) (ρ : H) :
    ∀ᵐ T ∂gffLaw U 0, ∀ ζ : H, HasSum (fun i => Iso hA hne (S (b i)) T • b i) ζ → Iso hA hne (S ρ) T = ⟪ζ, ρ⟫ := by
  classical
  have := prob_zero hA
  let R : H →L[ℝ] Lp ℝ 2 (gffLaw U 0) := (Iso hA hne).toContinuousLinearMap.comp S
  have h1 : HasSum (fun i => ⟪b i, ρ⟫ • R (b i)) (R ρ) := by
    have h2 := (b.hasSum_repr ρ).mapL R
    simpa only [map_smul, b.repr_apply_apply] using h2
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  have h3 := tendstoInMeasure_of_tendsto_Lp (h1.comp hs)
  obtain ⟨n, hn, h4⟩ := h3.exists_seq_tendsto_ae
  have h5 : ∀ᵐ T ∂gffLaw U 0, ∀ k, (∑ i ∈ s k, ⟪b i, ρ⟫ • R (b i) : Lp ℝ 2 (gffLaw U 0)) T = ∑ i ∈ s k, ⟪b i, ρ⟫ * R (b i) T := by
    refine ae_all_iff.2 fun k => ?_
    have h6 : ∀ᵐ T ∂gffLaw U 0, ∀ i, (⟪b i, ρ⟫ • R (b i) : Lp ℝ 2 (gffLaw U 0)) T = ⟪b i, ρ⟫ * R (b i) T :=
      ae_all_iff.2 fun i => Lp.coeFn_smul _ (R (b i))
    filter_upwards [Lp.coeFn_finsetSum (s k) fun i => ⟪b i, ρ⟫ • R (b i), h6] with T e1 e2
    rw [e1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => e2 i
  filter_upwards [h4, h5] with T h6 h7 ζ hζ
  have h8 : Tendsto (fun s : Finset ι => ⟪∑ i ∈ s, Iso hA hne (S (b i)) T • b i, ρ⟫) atTop (𝓝 ⟪ζ, ρ⟫) :=
    Tendsto.inner hζ tendsto_const_nhds
  refine tendsto_nhds_unique h6 ((h8.comp (hs.comp hn.tendsto_atTop)).congr fun k => ?_)
  change ⟪∑ i ∈ s (n k), Iso hA hne (S (b i)) T • b i, ρ⟫ = (∑ i ∈ s (n k), ⟪b i, ρ⟫ • R (b i) : Lp ℝ 2 (gffLaw U 0)) T
  rw [h7, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_comm]; rfl

namespace Cut

variable {V A : RingDomain} (C : Cut V A) {x : ℂ} {r : ℝ}

/-- **The adjoint on a test.** -/
theorem adj_test (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (hr : 0 < r) (hOb : Bornology.IsBounded (points (A.atScale x r)))
    (hOne : (points (A.atScale x r)).Nonempty) {T : EH U →L[ℝ] EH (A.atScale x r)} (hT : C.IsDev hr T) {v : EH U}
    (hv : ∀ u : zsSub (U : Set ℂ), ⟪v, gradLin U u⟫ = C.mn x r u.1) (θ : Test (A.atScale x r)) (φ : Test U) (hφ : ∀ z, φ z = C.at' x r z * θ z) :
    ContinuousLinearMap.adjoint T (rz θ) = rz φ - (∫ z, C.at' x r z * θ z) • v := by
  refine (denseRange_gradLin U).eq_of_inner_left ℝ fun u => ?_
  change ⟪ContinuousLinearMap.adjoint T (rz θ), gradLin U u⟫ = ⟪rz φ - (∫ z, C.at' x r z * θ z) • v, gradLin U u⟫
  have h0 : ⟪ContinuousLinearMap.adjoint T (rz θ), gradLin U u⟫ = ⟪rz θ, T (gradLin U u)⟫ := ContinuousLinearMap.adjoint_inner_left _ _ _
  have h1 : ⟪(∫ z, C.at' x r z * θ z) • v, gradLin U u⟫ = (∫ z, C.at' x r z * θ z) * ⟪v, gradLin U u⟫ := real_inner_smul_left v (gradLin U u) (∫ z, C.at' x r z * θ z)
  rw [h0, hT, rz_inner (adm_bdd hOb) hOne, inner_sub_left, h1, hv, rz_inner (adm_bdd hU) hne, mul_comm (∫ z, _), ← integral_const_mul]
  have hc := (C.at_smooth x r).continuous
  have i1 : Integrable fun z => u.1 z * φ z := (u.2.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have i2 : Integrable fun z => C.mn x r u.1 * (C.at' x r z * θ z) :=
    ((hc.mul θ.continuous).integrable_of_hasCompactSupport θ.hasCompactSupport.mul_left).const_mul _
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change C.at' x r z * (u.1 z - C.mn x r u.1) * θ z = u.1 z * φ z - C.mn x r u.1 * (C.at' x r z * θ z)
  rw [hφ]; ring

end Cut

/-- A function is determined by the countable family of tests. -/
theorem ae_of_fam {D : Window} {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points D))
    (h : ∀ i : InteractingSLE.Sobolev.TestIdx D, ∫ z, f z * (InteractingSLE.Sobolev.testFam i : Test D) z = 0) : ∀ᵐ y, y ∈ points D → f y = 0 := by
  have h1 : ∀ φ : Test D, regular D f φ = 0 := fun φ =>
    InteractingSLE.Sobolev.eq_zero_off_of_testFam (T := regular D f) (A := ∅) (by simp) (fun i _ => by rw [N25_2.regular_apply hf]; exact h i) φ (by simp)
  refine D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun g hg hgc hgU => ?_
  have h2 := h1 ⟨g, hg, hgc, hgU⟩
  rw [N25_2.regular_apply hf] at h2
  rw [← h2]
  exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

end IGBlueprint.Lib.N39_4Fin
