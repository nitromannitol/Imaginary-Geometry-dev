import IGBlueprint.Lib.N22_1CMCore
import LQGMetric.Field.ZeroBoundaryVar

/-!
# The zero boundary field vanishes at the edge, in the weak sense

`weak_zero`: `ψ i` are tests whose supports leave every compact set of `U` and whose variances stay bounded. Then the covariance of `h (ψ i)`
with every fixed square integrable variable tends to 0. No condition on the open set `U`, and nothing about boundary points, is needed.
Together with a bound for harmonic functions which vanish at the edge this gives the decay of second moments of a harmonic remainder.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N79_1Pos.Gen

open IGBlueprint LQGMetric LQGMetric.MQ LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {h : Ω → Fld U}

omit [IsProbabilityMeasure P] in
theorem memLp_test (hh : IsZeroBoundaryGFF U h P) (φ : Test U) : MemLp (fun ω => h ω φ) 2 P :=
  (hh.process.gaussian.hasGaussianLaw_eval φ).memLp_two

theorem mean_mul (hh : IsZeroBoundaryGFF U h P) (φ ψ : Test U) : ∫ ω, h ω φ * h ω ψ ∂P = zeroGFFTestCov U φ ψ := by
  rw [← hh.process.covariance_eq φ ψ, covariance_eq_sub (memLp_test hh φ) (memLp_test hh ψ), hh.process.centered φ, zero_mul, sub_zero]
  rfl

/-- The pairing with a test as a vector. -/
def vec (hh : IsZeroBoundaryGFF U h P) (φ : Test U) : Lp ℝ 2 P := (memLp_test hh φ).toLp _

theorem inner_vec (hh : IsZeroBoundaryGFF U h P) {X : Ω → ℝ} (hX : MemLp X 2 P) (φ : Test U) :
    ⟪hX.toLp X, vec hh φ⟫ = ∫ ω, X ω * h ω φ ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, (memLp_test hh φ).coeFn_toLp] with ω h1 h2
  rw [h1, vec, h2]
  simp [mul_comm]

theorem inner_vec_vec (hadm : ZBAdmissible U) (hh : IsZeroBoundaryGFF U h P) (φ ψ : Test U) :
    ⟪vec hh φ, vec hh ψ⟫ = ⟪zbRiesz U φ, zbRiesz U ψ⟫ := by
  rw [← zeroGFFTestCov_eq_inner hadm, ← mean_mul hh φ ψ]
  exact inner_vec hh (memLp_test hh φ) ψ

theorem dist_vec (hadm : ZBAdmissible U) (hh : IsZeroBoundaryGFF U h P) (φ ψ : Test U) :
    ‖vec hh φ - vec hh ψ‖ = ‖zbRiesz U φ - zbRiesz U ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_vec_vec hadm hh, inner_vec_vec hadm hh, inner_vec_vec hadm hh]

/-- **The field vanishes weakly at the edge.** -/
theorem weak_zero (hadm : ZBAdmissible U) (hne : (points U).Nonempty) (hh : IsZeroBoundaryGFF U h P) {ι : Type*} {l : Filter ι}
    {ψ : ι → Test U} {B : ℝ} (hB : ∀ i, ∫ ω, (h ω (ψ i)) ^ 2 ∂P ≤ B)
    (hs : ∀ C : Set ℂ, IsCompact C → C ⊆ U → ∀ᶠ i in l, Disjoint C (tsupport (ψ i : ℂ → ℝ)))
    {X : Ω → ℝ} (hX : MemLp X 2 P) : Tendsto (fun i => ∫ ω, X ω * h ω (ψ i) ∂P) l (𝓝 0) := by
  set v : ι → Lp ℝ 2 P := fun i => vec hh (ψ i) with hv
  have hvB : ∀ i, ‖v i‖ ≤ √B := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq]
    refine le_trans (le_of_eq ?_) (hB i)
    rw [show ⟪v i, v i⟫ = ∫ ω, h ω (ψ i) * h ω (ψ i) ∂P from inner_vec hh (memLp_test hh (ψ i)) (ψ i)]
    simp only [sq]
  -- approximation
  have lim : ∀ Y : Lp ℝ 2 P, (∀ ε > 0, ∃ Z : Lp ℝ 2 P, ‖Y - Z‖ < ε ∧ Tendsto (fun i => ⟪Z, v i⟫) l (𝓝 0)) →
      Tendsto (fun i => ⟪Y, v i⟫) l (𝓝 0) := by
    intro Y hY
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨Z, hZ, hZ0⟩ := hY (ε / 2 / (√B + 1)) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hZ0 (ε / 2) (by positivity)] with i hi
    rw [Real.dist_eq, sub_zero] at hi ⊢
    have h1 : ⟪Y, v i⟫ = ⟪Y - Z, v i⟫ + ⟪Z, v i⟫ := by rw [inner_sub_left]; ring
    have h2 : |⟪Y - Z, v i⟫| ≤ ε / 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖Y - Z‖ * ‖v i‖ ≤ ε / 2 / (√B + 1) * (√B + 1) :=
            mul_le_mul hZ.le ((hvB i).trans (by linarith)) (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp
    rw [h1]
    exact (abs_add_le _ _).trans_lt (by linarith)
  let W : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {Y | Tendsto (fun i => ⟪Y, v i⟫) l (𝓝 0)}
      add_mem' := fun {a b} ha hb => by
        have := Tendsto.add ha hb
        simpa only [mem_ofPred_eq, inner_add_left, add_zero] using this
      zero_mem' := by simpa only [mem_ofPred_eq, inner_zero_left] using tendsto_const_nhds
      smul_mem' := fun c a ha => by
        have := Tendsto.const_mul c ha
        simpa only [mem_ofPred_eq, real_inner_smul_left, mul_zero] using this }
  have hWc : IsClosed (W : Set (Lp ℝ 2 P)) := by
    refine isClosed_of_closure_subset fun Y hY => lim Y fun ε hε => ?_
    obtain ⟨Z, hZ, hd⟩ := Metric.mem_closure_iff.1 hY ε hε
    exact ⟨Z, by rwa [← dist_eq_norm], hZ⟩
  -- the smooth directions
  have hsm : ∀ f : zsSub (U : Set ℂ), Tendsto (fun i => ⟪vec hh (cmTestOn f), v i⟫) l (𝓝 0) := by
    intro f
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs (tsupport f.1) f.2.2.1 f.2.2.2] with i hi
    rw [hv, inner_vec_vec hadm hh, zbRiesz_cmTestOn_mq hadm, real_inner_comm,
      inner_zbRiesz_gradFeat hadm (exists_pos_energy_zeroSpace_m7d U.isOpen hne) (ψ i) f.2]
    symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport f.1
    · show f.1 x * ψ i x = 0
      rw [image_eq_zero_of_notMem_tsupport (disjoint_left.1 hi hx), mul_zero]
    · show f.1 x * ψ i x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hall : ∀ φ : Test U, vec hh φ ∈ W := by
    intro φ
    refine lim _ fun ε hε => ?_
    have hm : zbRiesz U φ ∈ closure (Submodule.span ℝ (gradFeat U '' zeroSpace U) : Set (GradSpace U)) := by
      rw [← Submodule.topologicalClosure_coe]; exact zbRiesz_mem φ
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hm ε hε
    obtain ⟨f, hf, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace (U : Set ℂ)) hw
    refine ⟨vec hh (cmTestOn ⟨f, hf⟩), ?_, hsm ⟨f, hf⟩⟩
    rw [dist_vec hadm hh, zbRiesz_cmTestOn_mq hadm, ← dist_eq_norm]
    exact hd
  have htop : W = ⊤ := by
    have : CompleteSpace W := hWc.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro Y hY
    have hYW : Y ∈ W := by
      show Tendsto (fun i => ⟪Y, v i⟫) l (𝓝 0)
      refine tendsto_const_nhds.congr fun i => ?_
      rw [real_inner_comm]
      exact ((Submodule.mem_orthogonal W Y).1 hY _ (hall (ψ i))).symm
    exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal W Y).1 hY Y hYW)
  have hXW : hX.toLp X ∈ W := htop ▸ Submodule.mem_top
  refine Tendsto.congr (fun i => ?_) (show Tendsto (fun i => ⟪hX.toLp X, v i⟫) l (𝓝 0) from hXW)
  exact inner_vec hh hX (ψ i)

end IGBlueprint.Lib.N79_1Pos.Gen
