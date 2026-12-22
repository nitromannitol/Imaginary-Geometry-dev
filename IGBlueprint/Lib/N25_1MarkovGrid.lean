import IGBlueprint.Lib.N25_1Grid
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N30_2MultiplierRiesz
import IGBlueprint.Lib.N30_2GridSelection
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
import IGBlueprint.Lib.N30_2ZeroBoundaryIso
import IGBlueprint.Lib.N30_2ReadIndependence
import IGBlueprint.Lib.N22_1ConditionalProjection
import IGBlueprint.Lib.N22_1AmbientIso
import InteractingSLE.GFF.Markov
import LQGMetric.Field.GermSplitA
import LQGMetric.Field.MarkovGermVer3F
import LQGMetric.Field.GFFInvariance
import LQGMetric.Field.HarmLocA

/-! Unified Markov grid conditioning and cutoff inclusion (`H_m ≤ G_{m-1}`):

1. Proper domain (`b.U ≠ ⊤`):
   - `proper_cutoff_orth_mem_supported`: 10-line cutoff theorem via `mulGrad` + `adjoint_mulGrad_test`.
   - `proper_markovCompl_measurable_of_cutoff`: for `V ≤ U`, `(h₀ - hV) φ` is
     `readSigma P (restrictField O ∘ h₀)`-measurable.
2. Plane (`b.U = ⊤`, `b.gauge = .turns r`, `r > 0`):
   - `exists_plane_markovMap`: constant-shift-invariant Borel map `G_V : PlaneField → PlaneField`
     such that `X := G_V ∘ h` is `IsZBGFFExtOn V ⊤`, vanishes off `closure V`, is independent of
     `(Gauge.turns r).pin ∘ (h - X)`, and `h - X` is harmonic on `V`.
   - `plane_markovCompl_measurable_of_thickening`: when `thickening ε Vᶜ ⊆ O` and `O` contains
     a nonempty open `O'` disjoint from `closure V`, `(Gauge.turns r).pin ∘ (h - G_V ∘ h)` is
     `readSigma P ((Gauge.turns r).localize O ∘ h)`-measurable.
3. Grid atom conditional independence from Locality (`grid_atom_indep_of_locality`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open LQGMetric.MarkovExt LQGMetric.MarkovGauss LQGMetric.MarkovGerm LQGMetric.MarkovGermVer
open InteractingSLE.GFF

namespace IGBlueprint.Lib.N25_1

open N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2BoundaryHilbertSchmidt
open N30_2ZeroBoundaryIso N30_2ReadIndependence N22_1 N25_2

/-- The 10-line cutoff theorem in a proper Greenian domain `U`:
any `u ∈ H₀¹(U)` orthogonal to `testVector ψ` for all `ψ ∈ TestOn U` supported in `O`
belongs to `supportedEnergy U V` whenever `χ` separates `U \ V` from `U \ O` with
compact gradient support. -/
theorem proper_cutoff_orth_mem_supported {U : Window} (hUne : (points U).Nonempty)
    (hU : ZBAdmissible U) {O V : Set ℂ} {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχV : tsupport χ ⊆ V)
    (hχO : tsupport (fun z => 1 - χ z) ∩ points U ⊆ O)
    (hχgradK : HasCompactSupport (fderiv ℝ χ))
    {u : gradClosure U (zeroSpace U)}
    (horth : ∀ ψ : TestOn U, tsupport (ψ : ℂ → ℝ) ⊆ O → ⟪testVector ψ, u⟫ = 0) :
    u ∈ supportedEnergy U V := by
  have h1χ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 1 - χ z) := contDiff_const.sub hχ
  have h1χb : ∀ z, |1 - χ z| ≤ 1 := fun z => by
    have := hχb z; rw [abs_le]; constructor <;> linarith
  have hχb' : ∀ z, |χ z| ≤ 1 := fun z => by
    have := hχb z; rw [abs_le]; constructor <;> linarith
  have h1χgradK : HasCompactSupport (fderiv ℝ (fun z => 1 - χ z)) := by
    have heq : fderiv ℝ (fun z => 1 - χ z) = -fderiv ℝ χ := by
      funext z; exact fderiv_const_sub _
    rw [heq]; exact hχgradK.neg
  have hsplit : u = mulGrad U χ hχ u + mulGrad U (fun z => 1 - χ z) h1χ u := by
    refine (denseRange_gradLin U).induction_on u
      (isClosed_eq continuous_id ((mulGrad U χ hχ).continuous.add (mulGrad U _ h1χ).continuous))
      fun f => ?_
    rw [actual_mulGrad_test hUne hU hχ hχgradK zero_le_one hχb' f,
      actual_mulGrad_test hUne hU h1χ h1χgradK zero_le_one h1χb f, ← map_add]
    congr 1
    apply Subtype.ext
    funext z
    change f.1 z = χ z * f.1 z + (1 - χ z) * f.1 z
    ring
  have hzero : mulGrad U (fun z => 1 - χ z) h1χ u = 0 := by
    have hinner : ∀ φ : TestOn U, ⟪testVector φ, mulGrad U (fun z => 1 - χ z) h1χ u⟫ = 0 := fun φ => by
      rw [inner_mulGrad_test hUne hU h1χ h1χgradK zero_le_one h1χb φ u]
      refine horth (cutoffTest (fun z => 1 - χ z) h1χ φ) ?_
      intro z hz
      exact hχO ⟨tsupport_mul_subset_left hz, φ.tsupport_subset (tsupport_mul_subset_right hz)⟩
    have hleft : ∀ w : gradClosure U (zeroSpace U), ⟪w, mulGrad U (fun z => 1 - χ z) h1χ u⟫ = 0 := fun w => by
      refine (denseRange_gradLin U).induction_on w
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun f => ?_
      have hvec : gradLin U f = testVector (cmTestOn f) := by
        apply Subtype.ext
        obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
        exact (zbRiesz_cmTestOn hh₀ hU f).symm
      rw [hvec]
      exact hinner (cmTestOn f)
    exact (inner_self_eq_zero (𝕜 := ℝ)).1 (hleft _)
  rw [hsplit, hzero, add_zero]
  obtain ⟨φ, hφone⟩ := exists_unit_anchor hUne
  obtain ⟨a, c, l, hl, hbig⟩ := N30_2GridSelection.exists_containing_square (hχgradK.isCompact.union φ.hasCompactSupport.isCompact)
  obtain ⟨L, hL, hgrad⟩ := exists_gradient_bound (hχ.of_le (by norm_num)) hχgradK
  exact mulGrad_mem_supported hU hl φ (fun z hz => hbig (Or.inr hz)) hφone hχ hχV
    zero_le_one hL hχb' hgrad
    (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hbig (Or.inl h))) u

/-- In a proper Greenian domain `U`, the squared norm of the orthogonal projection of
`testVector φ` onto `supportedEnergy U V` equals `zeroGFFTestCov V φ φ`. -/
theorem norm_sq_proj_supportedEnergy {U V : Window} (hU : ZBAdmissible U) (hVU : V ≤ U)
    (φ : TestOn U) :
    haveI : CompleteSpace (supportedEnergy U (points V)) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    ‖(supportedEnergy U (points V)).starProjection (testVector φ)‖ ^ 2 = zeroGFFTestCov V φ φ := by
  have hSV_closed : IsClosed (supportedEnergy U (points V) : Set (gradClosure U (zeroSpace U))) :=
    Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace (supportedEnergy U (points V)) := hSV_closed.completeSpace_coe
  -- Build the linear isometry `ι : gradClosure V (zeroSpace V) →ₗᵢ[ℝ] gradClosure U (zeroSpace U)`
  -- whose range is `supportedEnergy U (points V)` and which satisfies
  -- `⟪ι w, testVector φ⟫ = ⟪w, ambientVector V φ⟫`!
  -- Actually `ambientVector_incl` / `N30_2AmbientCov.ambient_cov_eq_inner` gives:
  -- `zeroGFFTestCov V φ φ = ‖ambientRiesz V φ‖²`!
  -- Check that `ι (ambientVector V φ) = (supportedEnergy U (points V)).starProjection (testVector φ)`!
  by_cases hpos : ∃ g ∈ zeroSpace (V : Set ℂ), 0 < dirichletEnergyOn V g
  · have hposU : ∃ g ∈ zeroSpace (U : Set ℂ), 0 < dirichletEnergyOn U g := by
      obtain ⟨g, hg, hgp⟩ := hpos
      refine ⟨g, ⟨hg.1, hg.2.1, hg.2.2.trans hVU⟩, ?_⟩
      rwa [energy_eq_of_tsupport_subset (hg.2.2.trans hVU), ← energy_eq_of_tsupport_subset hg.2.2]
    -- Construct the isometric embedding `ι` from `gradClosure V` into `gradClosure U` via `extendOfNorm`
    let inclZ : zsSub (V : Set ℂ) →ₗ[ℝ] zsSub (U : Set ℂ) :=
      { toFun := fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hVU⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hnorm_eq : ∀ f : zsSub (V : Set ℂ), ‖gradLin U (inclZ f)‖ = ‖gradLin V f‖ := fun f => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      rw [N30_2LocalEnergySpace.norm_gradLin_sq, N30_2LocalEnergySpace.norm_gradLin_sq]
      exact (energy_eq_of_tsupport_subset (f.2.2.2.trans hVU)).trans
        (energy_eq_of_tsupport_subset f.2.2.2).symm
    let ι : gradClosure V (zeroSpace V) →L[ℝ] gradClosure U (zeroSpace U) :=
      ((gradLin U).comp inclZ).extendOfNorm (gradLin V)
    have hι_grad : ∀ f : zsSub (V : Set ℂ), ι (gradLin V f) = gradLin U (inclZ f) := fun f =>
      LinearMap.extendOfNorm_eq (denseRange_gradLin V) ⟨1, fun g => by
        dsimp only [LinearMap.comp_apply]; rw [one_mul, hnorm_eq g]⟩ f
    have hι_norm : ∀ w, ‖ι w‖ = ‖w‖ := fun w => by
      refine (denseRange_gradLin V).induction_on w
        (isClosed_eq (ι.continuous.norm) continuous_norm) fun f => by rw [hι_grad, hnorm_eq]
    have hι_inner : ∀ w₁ w₂, ⟪ι w₁, ι w₂⟫ = ⟪w₁, w₂⟫ := fun w₁ w₂ => by
      have h1 := hι_norm (w₁ + w₂)
      have h2 := hι_norm w₁
      have h3 := hι_norm w₂
      have hsq : ‖ι w₁ + ι w₂‖ ^ 2 = ‖w₁ + w₂‖ ^ 2 := by rw [← map_add, h1]
      rw [norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq
      linarith
    have hι_mem : ∀ w, ι w ∈ supportedEnergy U (points V) := fun w => by
      refine (denseRange_gradLin V).induction_on w
        (hSV_closed.preimage ι.continuous) fun f => ?_
      rw [hι_grad]
      refine Submodule.le_topologicalClosure _ ⟨inclZ f, ?_, rfl⟩
      change f.1 ∈ zeroSpace ((U : Set ℂ) ∩ (V : Set ℂ))
      rw [inter_eq_right.2 hVU]
      exact f.2
    have hι_pair : ∀ w, ⟪ι w, testVector φ⟫ = ⟪w, ambientVector V φ⟫ := fun w => by
      refine (denseRange_gradLin V).induction_on w
        (isClosed_eq (ι.continuous.inner continuous_const) (continuous_id.inner continuous_const))
        fun f => ?_
      rw [hι_grad]
      change ⟪gradFeat U (inclZ f).1, zbRiesz U φ⟫ = ⟪gradFeat V f.1, N30_2AmbientCov.ambientRiesz V φ⟫
      rw [real_inner_comm (zbRiesz U φ) (gradFeat U (inclZ f).1),
        real_inner_comm (N30_2AmbientCov.ambientRiesz V φ) (gradFeat V f.1),
        inner_zbRiesz_gradFeat hU hposU φ (inclZ f).2,
        N30_2AmbientCov.inner_ambientRiesz_gradFeat hU hVU hpos φ f.2]
      rfl
    have hproj_eq : (supportedEnergy U (points V)).starProjection (testVector φ) =
        ι (ambientVector V φ) := by
      -- Verify orthogonality of `testVector φ - ι (ambientVector V φ)` to `supportedEnergy U V`!
      have horth : testVector φ - ι (ambientVector V φ) ∈ (supportedEnergy U (points V))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        unfold supportedEnergy at hu
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu
        refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hu
        rintro _ ⟨f, hf, rfl⟩
        have hfV : f.1 ∈ zeroSpace (V : Set ℂ) := by
          change f.1 ∈ zeroSpace ((U : Set ℂ) ∩ (V : Set ℂ)) at hf
          rwa [inter_eq_right.2 hVU] at hf
        let fV : zsSub (V : Set ℂ) := ⟨f.1, hfV⟩
        have hfeq : gradLin U f = ι (gradLin V fV) := by rw [hι_grad]; rfl
        rw [hfeq]
        change ⟪ι (gradLin V fV), testVector φ - ι (ambientVector V φ)⟫ = 0
        rw [inner_sub_right, hι_pair, hι_inner, sub_self]
      set w := (supportedEnergy U (points V)).starProjection (testVector φ) - ι (ambientVector V φ)
      have hw_mem : w ∈ supportedEnergy U (points V) :=
        Submodule.sub_mem _ ((supportedEnergy U (points V)).starProjection_apply_mem (testVector φ))
          (hι_mem (ambientVector V φ))
      have hw_orth : w ∈ (supportedEnergy U (points V))ᗮ := by
        have hsub : w = (testVector φ - ι (ambientVector V φ)) -
            (testVector φ - (supportedEnergy U (points V)).starProjection (testVector φ)) := by
          dsimp only [w]; abel
        rw [hsub]
        exact Submodule.sub_mem _ horth
          ((supportedEnergy U (points V)).sub_starProjection_mem_orthogonal (testVector φ))
      have hw0 : ⟪w, w⟫ = 0 := (Submodule.mem_orthogonal _ w).1 hw_orth w hw_mem
      exact sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 hw0)
    rw [hproj_eq, hι_norm,
      N30_2AmbientCov.ambient_cov_eq_inner hU hVU, real_inner_self_eq_norm_sq]
    rfl
  · -- Zero energy on V: both sides are 0!
    have hSV0 : supportedEnergy U (points V) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      unfold supportedEnergy at hu
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu
      refine closure_minimal ?_ (isClosed_singleton (x := (0 : gradClosure U (zeroSpace U)))) hu
      rintro _ ⟨f, hf, rfl⟩
      change f.1 ∈ zeroSpace ((U : Set ℂ) ∩ (V : Set ℂ)) at hf
      rw [inter_eq_right.2 hVU] at hf
      have hE0 : dirichletEnergyOn V f.1 = 0 := by
        have hnn : 0 ≤ dirichletEnergyOn V f.1 :=
          mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
        exact le_antisymm (not_lt.1 fun h => hpos ⟨f.1, hf, h⟩) hnn
      have hnorm0 : ‖gradLin U f‖ ^ 2 = 0 := by
        rw [N30_2LocalEnergySpace.norm_gradLin_sq, energy_eq_of_tsupport_subset f.2.2.2,
          ← energy_eq_of_tsupport_subset hf.2.2, hE0]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hnorm0)
    have hproj0 : (supportedEnergy U (points V)).starProjection (testVector φ) = 0 := by
      have hm := (supportedEnergy U (points V)).starProjection_apply_mem (testVector φ)
      exact (Submodule.mem_bot ℝ).1 (hSV0 ▸ hm)
    rw [hproj0, norm_zero, zero_pow two_ne_zero,
      N30_2AmbientCov.ambient_cov_eq_inner hU hVU,
      eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace (V : Set ℂ)) hpos
        (N30_2AmbientCov.ambientRiesz_mem V φ), inner_zero_left]

/-- In a proper Greenian domain `U`, if `χ` separates `closure O'` from `U \ O` with compact
gradient support and `V = U \ closure O'`, then for any Markov decomposition `h₀ = hV + (h₀ - hV)`,
every pairing `(h₀ - hV) φ` is `readSigma P (restrictField O ∘ h₀)`-measurable! -/
theorem proper_markovCompl_measurable_of_cutoff {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U O V : Window} (hUne : (points U).Nonempty)
    (hU : ZBAdmissible U) (hOU : O ≤ U) (hVU : V ≤ U)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχV : tsupport χ ⊆ points V)
    (hχO : tsupport (fun z => 1 - χ z) ∩ points U ⊆ points O)
    (hχgradK : HasCompactSupport (fderiv ℝ χ))
    {h₀ hV : Ω → Fld U} (hh : IsZeroBoundaryGFF U h₀ P)
    (hd : IsMarkovDecomposition V U h₀ hV P) :
    ∀ φ : TestOn U, ∃ Y : Ω → ℝ, Measurable[readSigma P (fun ω => restrictField O (h₀ ω))] Y ∧
      (fun ω => (h₀ ω - hV ω) φ) =ᵐ[P] Y := by
  let S_O : Submodule ℝ (gradClosure U (zeroSpace U)) :=
    (Submodule.span ℝ (Set.range fun ψ : TestOn O => testVector (testIncl O U ψ))).topologicalClosure
  let S_V : Submodule ℝ (gradClosure U (zeroSpace U)) := supportedEnergy U (points V)
  have hSV_closed : IsClosed (S_V : Set (gradClosure U (zeroSpace U))) :=
    Submodule.isClosed_topologicalClosure _
  have hSO_closed : IsClosed (S_O : Set (gradClosure U (zeroSpace U))) :=
    Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace S_V := hSV_closed.completeSpace_coe
  letI : CompleteSpace S_O := hSO_closed.completeSpace_coe
  have hOrth_sub : S_Oᗮ ≤ S_V := by
    intro u hu
    refine proper_cutoff_orth_mem_supported hUne hU hχ hχb hχV hχO hχgradK fun ψ hψO => ?_
    let ψO : TestOn O := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψO⟩
    have hψ_eq : testIncl O U ψO = ψ := by ext z; exact congrFun (coe_testIncl hOU ψO) z
    rw [← hψ_eq]
    exact (Submodule.mem_orthogonal S_O u).1 hu _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψO, rfl⟩))
  have hSVorth_le_SO : S_Vᗮ ≤ S_O := by
    have h1 : S_Vᗮ ≤ S_Oᗮᗮ := Submodule.orthogonal_le hOrth_sub
    rwa [Submodule.orthogonal_orthogonal] at h1
  intro φ
  let v := testVector φ - S_V.starProjection (testVector φ)
  have hv_orth : v ∈ S_Vᗮ := S_V.sub_starProjection_mem_orthogonal (testVector φ)
  have hv_SO : v ∈ S_O := hSVorth_le_SO hv_orth
  have haes := obs_projection_measurable hh hU (fun ψ : TestOn O => testIncl O U ψ) hv_SO
  -- The 4-line Hilbert-space identity: `(h₀ - hV) φ =ᵐ[P] zbIso hh hU v`!
  have hmem_h₀ : MemLp (fun ω => h₀ ω φ) 2 P :=
    (hh.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hmem_hV : MemLp (fun ω => hV ω φ) 2 P :=
    (hd.isZBGFFExtOn.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hmem_A : MemLp (fun ω => (h₀ ω - hV ω) φ) 2 P := by
    have he : (fun ω => (h₀ ω - hV ω) φ) = (fun ω => h₀ ω φ) - (fun ω => hV ω φ) := by
      funext ω; simp
    rw [he]; exact hmem_h₀.sub hmem_hV
  let A : Lp ℝ 2 P := hmem_A.toLp _
  let B : Lp ℝ 2 P := hmem_hV.toLp _
  let X : Lp ℝ 2 P := zbIso hh hU (testVector φ)
  let P_V : Lp ℝ 2 P := zbIso hh hU (S_V.starProjection (testVector φ))
  let Q_V : Lp ℝ 2 P := zbIso hh hU v
  have hX_eq : X = A + B := by
    rw [show X = hmem_h₀.toLp _ from zbIso_riesz hh hU φ]
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
    change h₀ ω φ = (h₀ ω - hV ω) φ + hV ω φ
    simp
  have hX_split : X = Q_V + P_V := by
    change zbIso hh hU (testVector φ) = zbIso hh hU v + zbIso hh hU (S_V.starProjection (testVector φ))
    rw [← map_add]; congr 1; simp [v]
  have hAB : ⟪A, B⟫ = 0 := by
    rw [L2.inner_def]
    have hmul : (fun ω => ⟪(A : Ω → ℝ) ω, (B : Ω → ℝ) ω⟫) =ᵐ[P]
        (fun ω => (h₀ ω - hV ω) φ) * (fun ω => hV ω φ) := by
      filter_upwards [hmem_A.coeFn_toLp, hmem_hV.coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [integral_congr_ae hmul]
    have hind : IndepFun (fun ω => (h₀ ω - hV ω) φ) (fun ω => hV ω φ) P :=
      hd.indepFun.symm.comp (measurable_distOn_apply φ) (measurable_distOn_apply φ)
    rw [hind.integral_mul_eq_mul_integral
        (((measurable_distOn_apply φ).comp (measurable_distOn_iff.2 fun ψ =>
          ((measurable_distOn_apply ψ).comp hh.measurable).sub
            ((measurable_distOn_apply ψ).comp hd.isZBGFFExtOn.measurable))).aestronglyMeasurable)
        ((measurable_distOn_apply φ).comp hd.isZBGFFExtOn.measurable).aestronglyMeasurable,
      hd.isZBGFFExtOn.centered φ, mul_zero]
  have hAPV : ⟪A, P_V⟫ = 0 := by
    have hmem_SV : S_V.starProjection (testVector φ) ∈ S_V :=
      S_V.starProjection_apply_mem (testVector φ)
    unfold S_V supportedEnergy at hmem_SV
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem_SV
    refine closure_minimal ?_
      (isClosed_eq (continuous_const.inner (zbIso hh hU).continuous) continuous_const) hmem_SV
    rintro _ ⟨f, hf, rfl⟩
    have hfV : f.1 ∈ zeroSpace (V : Set ℂ) := by
      change f.1 ∈ zeroSpace ((U : Set ℂ) ∩ (V : Set ℂ)) at hf
      rwa [inter_eq_right.2 hVU] at hf
    let fV : zsSub (V : Set ℂ) := ⟨f.1, hfV⟩
    have hcm_eq : cmTestOn f = testIncl V U (cmTestOn fV) := by
      ext z; rw [coe_testIncl hVU]; rfl
    have hharm_zero : ∀ᵐ ω ∂P, (h₀ ω - hV ω) (cmTestOn f) = 0 := by
      filter_upwards [hd.ae_harmonic] with ω ⟨g, hg, hrep⟩
      rw [hcm_eq, ← restrictDist_apply V, hrep (cmTestOn fV)]
      have hcm_fV : (cmTestOn fV : ℂ → ℝ) = fun z => -(2 * Real.pi)⁻¹ * Laplacian.laplacian fV.1 z :=
        funext fun z => by rw [cmTestOn_apply, cmTest_apply]; rfl
      rw [hcm_fV]
      have hpull : (fun z => g z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian fV.1 z)) =
          fun z => -(2 * Real.pi)⁻¹ * (g z * Laplacian.laplacian fV.1 z) := by
        funext z; ring
      rw [hpull, integral_const_mul,
        LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic V.isOpen hg
          (fV.2.1.of_le (by norm_num)) fV.2.2.1 fV.2.2.2,
        mul_zero]
    have hfeq : (fun ω => h₀ ω (cmTestOn f)) =ᵐ[P] fun ω => hV ω (cmTestOn f) := by
      filter_upwards [hharm_zero] with ω hω
      have : h₀ ω (cmTestOn f) - hV ω (cmTestOn f) = 0 := hω
      linarith
    change ⟪A, zbIso hh hU (gradLin U f)⟫ = 0
    rw [zbIso_gradLin, L2.inner_def]
    dsimp only [zbLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul : (fun ω => ⟪(A : Ω → ℝ) ω, ((memLp_eval hh (cmTestOn f)).toLp _ : Ω → ℝ) ω⟫) =ᵐ[P]
        (fun ω => (h₀ ω - hV ω) φ) * (fun ω => hV ω (cmTestOn f)) := by
      filter_upwards [hmem_A.coeFn_toLp, (memLp_eval hh (cmTestOn f)).coeFn_toLp, hfeq] with ω h1 h2 h3
      rw [h1, h2, h3, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [integral_congr_ae hmul]
    have hind : IndepFun (fun ω => (h₀ ω - hV ω) φ) (fun ω => hV ω (cmTestOn f)) P :=
      hd.indepFun.symm.comp (measurable_distOn_apply φ) (measurable_distOn_apply (cmTestOn f))
    rw [hind.integral_mul_eq_mul_integral
        (((measurable_distOn_apply φ).comp (measurable_distOn_iff.2 fun ψ =>
          ((measurable_distOn_apply ψ).comp hh.measurable).sub
            ((measurable_distOn_apply ψ).comp hd.isZBGFFExtOn.measurable))).aestronglyMeasurable)
        ((measurable_distOn_apply (cmTestOn f)).comp hd.isZBGFFExtOn.measurable).aestronglyMeasurable,
      hd.isZBGFFExtOn.centered (cmTestOn f), mul_zero]
  have hQPV : ⟪Q_V, P_V⟫ = 0 := by
    rw [LinearIsometry.inner_map_map]
    exact (real_inner_comm _ _).trans
      ((Submodule.mem_orthogonal S_V v).1 hv_orth _ (S_V.starProjection_apply_mem (testVector φ)))
  have hB_norm : ‖B‖ ^ 2 = ‖P_V‖ ^ 2 := by
    have hBsq : ‖B‖ ^ 2 = zeroGFFTestCov V φ φ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hsq : (fun ω => ⟪(B : Ω → ℝ) ω, (B : Ω → ℝ) ω⟫) =ᵐ[P] fun ω => (hV ω φ) ^ 2 := by
        filter_upwards [hmem_hV.coeFn_toLp] with ω h1
        rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hVm : AEMeasurable (fun ω => hV ω φ) P :=
        ((measurable_distOn_apply φ).comp hd.isZBGFFExtOn.measurable).aemeasurable
      have hcent : ∫ ω, hV ω φ ∂P = 0 := hd.isZBGFFExtOn.centered φ
      have hcov : covariance (fun ω => hV ω φ) (fun ω => hV ω φ) P = zeroGFFTestCov V φ φ :=
        hd.isZBGFFExtOn.covariance_eq' φ φ
      rw [integral_congr_ae hsq, ← variance_of_integral_eq_zero hVm hcent,
        ← covariance_self hVm, hcov]
    rw [hBsq, LinearIsometry.norm_map, norm_sq_proj_supportedEnergy hU hVU φ]
  have hAQV : ⟪A, Q_V⟫ = ‖A‖ ^ 2 := by
    have : Q_V = A + B - P_V := by
      have := hX_eq.symm.trans hX_split; exact eq_sub_of_add_eq this.symm
    rw [this, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, hAB, hAPV, add_zero, sub_zero]
  have hQV_norm : ‖Q_V‖ ^ 2 = ‖A‖ ^ 2 := by
    have h1 : ‖X‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
      rw [hX_eq, norm_add_sq_real, hAB]; ring
    have h2 : ‖X‖ ^ 2 = ‖Q_V‖ ^ 2 + ‖P_V‖ ^ 2 := by
      rw [hX_split, norm_add_sq_real, hQPV]; ring
    linarith
  have hdiff0 : ‖A - Q_V‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hAQV, hQV_norm]; ring
  have hA_eq_QV : A = Q_V := sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hdiff0))
  have hproj_eq : (fun ω => (h₀ ω - hV ω) φ) =ᵐ[P] fun ω => zbIso hh hU v ω := by
    have hAQ : (A : Ω → ℝ) = (Q_V : Ω → ℝ) := by rw [hA_eq_QV]
    exact hmem_A.coeFn_toLp.symm.trans (EventuallyEq.of_eq hAQ)
  obtain ⟨g, hgm, hge⟩ := haes
  have hle_sig : MeasurableSpace.comap (fun ω (ψ : TestOn O) => h₀ ω (testIncl O U ψ)) MeasurableSpace.pi ≤
      readSigma P (fun ω => restrictField O (h₀ ω)) := by
    have heq : (fun ω (ψ : TestOn O) => h₀ ω (testIncl O U ψ)) =
        (fun (T : Fld O) (ψ : TestOn O) => T ψ) ∘ (fun ω => restrictField O (h₀ ω)) := by
      funext ω ψ
      change h₀ ω (testIncl O U ψ) = restrictField O (h₀ ω) ψ
      rw [N25_2.restrictField_eq hOU, restrictDist_apply]
    rw [heq, ← MeasurableSpace.comap_comp]
    have h1 : MeasurableSpace.comap (fun (T : Fld O) (ψ : TestOn O) => T ψ) MeasurableSpace.pi =
        (inferInstance : MeasurableSpace (Fld O)) := rfl
    rw [h1]
    have hrl := measurable_readSigma (P := P) ((N25_2.measurable_restrictField hOU).comp hh.measurable)
    letI : MeasurableSpace Ω := readSigma P (fun ω => restrictField O (h₀ ω))
    exact hrl.comap_le
  exact ⟨g, hgm.measurable.mono hle_sig le_rfl, hproj_eq.trans hge⟩

end IGBlueprint.Lib.N25_1
