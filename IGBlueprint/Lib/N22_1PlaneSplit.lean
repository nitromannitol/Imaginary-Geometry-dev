import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1PlaneModel
import LQGMetric.Field.MarkovFinal
import LQGMetric.Field.ZeroBoundaryAffine

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric InteractingSLE.GFF Laplacian

variable {V W : Window}

/-- **Cutting off an independent harmonic part.** -/
theorem split_equiv_ref (hW : ZBAdmissible W) (hWne : (points W).Nonempty)
    (hVc : IsCompact (closure (points V))) (hVW : closure (points V) ⊆ points W)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z K : Ω → Fld W}
    (hZ : Measurable Z) (hK : Measurable K) (hZg : IsZeroBoundaryGFF W Z P)
    (hind : IndepFun Z K P) (hharm : ∀ᵐ ω ∂P, HarmonicDist (K ω) (points W)) :
    Equivalent (P.map fun ω => restrictDist V (Z ω + K ω))
      ((gffLaw W fun _ => 0).map (restrictDist V)) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have : MeasurableAdd₂ (Fld V) := measurableAdd₂_fld
  set R : Fld W → Fld V := restrictDist V
  have hR : Measurable R := measurable_restrictDist V
  have e1 : P.map (fun ω => R (Z ω + K ω)) = P.map (fun ω => R (Z ω) + R (K ω)) := by
    simp only [R, restrictDist_add]
  have e3 : P.map (fun ω => R (Z ω)) = (gffLaw W fun _ => 0).map R := by
    show P.map (R ∘ Z) = _
    rw [← Measure.map_map hR hZ, map_eq_gffLaw_zero hW hZg]
  rw [e1, ← e3]
  refine equivalent_add_indep (hR.comp hZ) (hR.comp hK) (hind.comp hR hR) ?_
  filter_upwards [hharm] with ω hT
  obtain ⟨g, hg, hgT⟩ := hT
  obtain ⟨f, hf, hfg⟩ := exists_cutoff hVc hVW hg
  have hfloc : LocallyIntegrableOn f (points W) :=
    hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hKf : R (K ω) = R (regular W f) := fld_ext fun φ => by
    show K ω (testIncl V W φ) = regular W f (testIncl V W φ)
    rw [hgT _ (testIncl V W φ).tsupport_subset, regular_apply hfloc]
    congr 1
    funext z
    rw [coe_testIncl hVW']
    by_cases hz : z ∈ points V
    · rw [hfg z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero,
        mul_zero]
  rw [hKf, e3, Measure.map_map (measurable_add_fld _) hR]
  have e4 : (fun x => x + R (regular W f)) ∘ R = R ∘ (· + regular W f) := by
    funext x
    simp only [Function.comp_apply, R, restrictDist_add]
  rw [e4, ← Measure.map_map hR (measurable_add_fld _)]
  have hcm := equivalent_shift_zb hW hWne (isZeroBoundaryGFF_gffLaw_zero hW) ⟨f, hf⟩
  rw [Measure.map_id] at hcm
  exact equivalent_map hR hcm

/-! ### The plane Markov split on a bounded window -/

theorem harmonicAt_comp_add {g : ℂ → ℝ} {z x : ℂ}
    (hg : InnerProductSpace.HarmonicAt g (x + z)) :
    InnerProductSpace.HarmonicAt (fun y => g (y + z)) x := by
  refine ⟨?_, ?_⟩
  · exact hg.1.comp x (contDiffAt_id.add contDiffAt_const)
  · have e : Δ (fun y => g (y + z)) = fun y => (Δ g) (y + z) := by
      funext y
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [iteratedFDeriv_comp_add_right]
    rw [e]
    have ht : Tendsto (fun y : ℂ => y + z) (𝓝 x) (𝓝 (x + z)) :=
      (continuous_id.add continuous_const).tendsto x
    filter_upwards [ht.eventually hg.2] with y hy
    simpa using hy

/-- **The plane Markov split.** On a bounded window `W` some whole-plane field splits as a
zero-boundary field on `W` plus an independent field that is harmonic on `W` (Leo's LM Lemma 2.1
for the normalized field, applied on a translate of `W` away from the unit circle). -/
theorem exists_plane_split {W : Window} (hWb : Bornology.IsBounded (points W)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → Fld ⊤) (Z K : Ω → Fld W),
      IsWholePlaneGFF h P ∧ Measurable Z ∧ Measurable K ∧ IsZeroBoundaryGFF W Z P ∧
      IndepFun Z K P ∧ (∀ᵐ ω ∂P, HarmonicDist (K ω) (points W)) ∧
      ∀ ω, restrictDist W (h ω) = Z ω + K ω := by
  obtain ⟨Ω, mΩ, P, hP, hN, hhN⟩ := GFFExist.exists_normalizedWPGFF
  obtain ⟨ρ, hρ⟩ := hWb.subset_ball (0 : ℂ)
  set z : ℂ := ((|ρ| + 2 : ℝ) : ℂ) with hzdef
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  set W' : TopologicalSpace.Opens ℂ := affOpens 1 z W with hW'def
  have hW'mem : ∀ x, x ∈ (W' : Set ℂ) ↔ x - z ∈ points W := by
    intro x
    show affMap 1 z x ∈ (W : Set ℂ) ↔ _
    simp [affMap, sub_eq_add_neg, points]
  have hdisj : Disjoint (W' : Set ℂ) (Metric.sphere 0 1) := by
    rw [Set.disjoint_left]
    intro x hx hs
    rw [hW'mem] at hx
    have h2 := hρ hx
    rw [Metric.mem_ball, dist_zero_right] at h2
    rw [mem_sphere_zero_iff_norm] at hs
    have hz : ‖z‖ = |ρ| + 2 := by
      rw [hzdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc ‖z‖ = ‖x - (x - z)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
    linarith [le_abs_self ρ]
  obtain ⟨hh, hz, hsum, hharm, -, hind, hzb, -, -⟩ :=
    MarkovFinal.lmLem2_1 P hN hhN W' hdisj
  set A : Fld ⊤ → Fld W := fun T => restrictDist W (affineComp 1 z T) with hAdef
  have hA_apply : ∀ (T : Fld ⊤) (φ : Test W), A T φ = restrictTo W' T (zbPull 1 z h1 φ) := by
    intro T φ
    show affineComp 1 z T (testIncl W ⊤ φ) =
      T (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (zbPull 1 z h1 φ))
    rw [GFFInv.affineComp_apply, one_pow, inv_one, one_mul]
    congr 1
    ext x
    rw [testAffinePull_apply 1 z h1, coe_testIncl le_top, TestFunction.monoCLM_apply]
    simp [affMap, sub_eq_add_neg]
  have hA : Measurable A := measurable_distOn_iff.2 fun φ => by
    have e : (fun T : Fld ⊤ => A T φ) = fun T => restrictTo W' T (zbPull 1 z h1 φ) :=
      funext fun T => hA_apply T φ
    rw [e]
    exact (measurable_distOn_apply _).comp (measurable_restrictTo W')
  have hAadd : ∀ S T : Fld ⊤, A (S + T) = A S + A T := fun S T => by
    simp only [hAdef]
    rw [show affineComp 1 z (S + T) = affineComp 1 z S + affineComp 1 z T from
      fld_ext fun φ => by
        simp only [GFFInv.affineComp_apply, add_apply]
        ring]
    exact restrictDist_add _ _
  have hZm : Measurable fun ω => A (hz ω) := measurable_distOn_iff.2 fun φ => by
    have e : (fun ω => A (hz ω) φ) = fun ω => restrictTo W' (hz ω) (zbPull 1 z h1 φ) :=
      funext fun ω => hA_apply (hz ω) φ
    rw [e]
    exact (measurable_distOn_apply _).comp hzb.measurable
  have hKm : Measurable fun ω => A (hh ω) := measurable_distOn_iff.2 fun φ => by
    have e : (fun ω => A (hh ω) φ) = fun ω => A (hN ω) φ - A (hz ω) φ := by
      funext ω
      rw [hsum ω, hAadd]
      simp
    rw [e]
    exact ((measurable_distOn_apply φ).comp (hA.comp hhN.1.measurable)).sub
      ((measurable_distOn_apply φ).comp hZm)
  refine ⟨Ω, mΩ, P, hP, fun ω => affineComp 1 z (hN ω), fun ω => A (hz ω),
    fun ω => A (hh ω), hhN.1.affineComp one_pos z, hZm, hKm, ⟨hZm, ?_⟩,
    hind.symm.comp hA hA, ?_, fun ω => ?_⟩
  · have := hzb.process.affine (r := 1) (z := z) h1
    convert this using 3 with φ ω
    rw [hA_apply]
    simp
  · filter_upwards [hharm] with ω hω
    obtain ⟨g, hg, hgrep⟩ := hω
    refine ⟨fun y => g (y + z), fun y hy => ?_, fun φ _ => ?_⟩
    · apply harmonicAt_comp_add
      apply hg
      rw [hW'mem]
      simpa using hy
    · rw [hA_apply, hgrep]
      have e := integral_add_right_eq_self (μ := (volume : Measure ℂ))
        (fun x => g x * zbPull 1 z h1 φ x) z
      rw [← e]
      congr 1
      funext y
      simp [zbPull_apply, affMap]
  · show A (hN ω) = _
    rw [hsum ω, hAadd, add_comm]

end IGBlueprint.Lib.N25_2
