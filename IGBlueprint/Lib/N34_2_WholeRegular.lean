import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N29_1GivenBank
import IGBlueprint.S04Path
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N22_1PlaneModel
import LQGMetric.Field.MarkovAsm
import LQGMetric.Field.ExistGFF
import LQGMetric.Field.GFFInvariance
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-!
The whole-plane free field is almost surely in `H^{-s}_loc`, for every lift of
the field modulo constants.  After a translation which moves a given cutoff off
the unit circle, the Markov decomposition writes the normalized field on a disc
as a harmonic function plus a zero boundary field; both have finite local norms.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Distributions
open LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N34_2
open IGBlueprint

/-- The translated field, renormalized to have unit circle average zero. -/
theorem isNormalizedWPGFF_translate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (a : ℂ) :
    IsNormalizedWPGFF
      (fun o => LQGMetric.addConst (affineComp 1 a (h o)) (-circleAvg (h o) 1 a)) P := by
  have hg : IsWholePlaneGFF (fun o => affineComp 1 a (h o)) P := hh.1.affineComp one_pos a
  have hcm : Measurable fun o => circleAvg (h o) 1 a :=
    (measurable_circleAvg_left 1 a).comp hh.1.measurable
  refine ⟨hg.addConst hcm.neg, ?_⟩
  filter_upwards [CircleAvg.ae_circleAvg_addConst hg 0 one_pos,
    CircleAvg.ae_circleAvg_affineComp hh.1 one_pos a] with o h1 h2
  rw [h1, h2]
  norm_num

/-- One cutoff norm of the normalized whole plane field is almost surely finite. -/
theorem ae_negSobolevSq_wholePlane_lt_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {ε : ℝ}
    (hε : 0 < ε) (ζ : TestOn (⊤ : TopologicalSpace.Opens ℂ)) :
    ∀ᵐ o ∂P, negSobolevSq ε (U := ⊤) (h o) ζ < ⊤ := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport ζ ⊆ ball (0 : ℂ) R :=
    ζ.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
  set a : ℂ := ((R + 3 : ℝ) : ℂ) with ha
  have hna : ‖a‖ = R + 3 := by
    rw [ha, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  set V : TopologicalSpace.Opens ℂ := ⟨ball (-a) (R + 1), isOpen_ball⟩ with hVdef
  have hVb : Bornology.IsBounded (V : Set ℂ) := isBounded_ball
  have hV : Disjoint (V : Set ℂ) (sphere (0 : ℂ) 1) := by
    refine Set.disjoint_left.2 fun x hx hs => ?_
    have h1 : ‖x + a‖ < R + 1 := by
      have : x ∈ ball (-a) (R + 1) := hx
      simpa [mem_ball, dist_eq_norm, sub_neg_eq_add] using this
    have h2 : ‖x‖ = 1 := by simpa using hs
    have h3 : ‖a‖ ≤ ‖x + a‖ + ‖x‖ := by
      have := norm_sub_le (x + a) x
      simpa using this
    rw [hna, h2] at h3
    linarith
  set h' : Ω → DistC :=
    fun o => LQGMetric.addConst (affineComp 1 a (h o)) (-circleAvg (h o) 1 a) with hh'def
  have hn : IsNormalizedWPGFF h' P := isNormalizedWPGFF_translate hh a
  obtain ⟨hm, hz, hsum, hharm, -, -, hzb, -, -⟩ :=
    MarkovAsm.lmLem2_1AE_bdd P h' hn V hV hVb
  have hsupp : tsupport (fun x => ζ (x + a)) ⊆ (V : Set ℂ) := by
    have he : tsupport (fun x => ζ (x + a)) = (fun x => x + a) ⁻¹' tsupport ζ :=
      tsupport_comp_eq_preimage (ζ : ℂ → ℝ) (Homeomorph.addRight a)
    intro x hx
    rw [he] at hx
    have h1 : x + a ∈ ball (0 : ℂ) R := hR hx
    have h2 : ‖x + a‖ < R := by simpa using h1
    show x ∈ ball (-a) (R + 1)
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
    linarith
  set ζ' : TestOn V :=
    { toFun := fun x => ζ (x + a)
      contDiff' := ζ.contDiff.comp (contDiff_id.add contDiff_const)
      hasCompactSupport' := ζ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a)
      tsupport_subset' := hsupp } with hζ'
  have hadm : ZBAdmissible V := zbAdmissible_of_isBounded hVb
  have hfin : ∀ᵐ o ∂P, negSobolevSq ε (restrictTo V (hz o)) ζ' < ⊤ :=
    ae_lt_top ((measurable_negSobolevSq ε ζ').comp hzb.measurable)
      (lintegral_negSobolevSq_lt_top hadm hzb hε ζ').ne
  filter_upwards [hharm, hfin] with o ⟨g, hg, hgrep⟩ ho
  set c : ℝ := circleAvg (h o) 1 a with hc
  set S : DistC := affineComp 1 a (h o) with hS
  -- the harmonic part, restored by the constant
  have hu : ContDiffOn ℝ ∞ (fun x => g x + c) (V : Set ℂ) := fun x hx =>
    ((HarmonicAt.analyticAt (hg x hx)).contDiffAt.add
      contDiffAt_const).contDiffWithinAt
  have hli : LocallyIntegrableOn (fun x => g x + c) (V : Set ℂ) volume :=
    hu.continuousOn.locallyIntegrableOn V.isOpen.measurableSet
  have hgli : LocallyIntegrableOn g (V : Set ℂ) volume := by
    have : ContinuousOn g (V : Set ℂ) := fun x hx =>
      (HarmonicAt.analyticAt (hg x hx)).continuousAt.continuousWithinAt
    exact this.locallyIntegrableOn V.isOpen.measurableSet
  have hdec : restrictTo V S =
      Distribution.ofFun V (fun x => g x + c) volume ⊤ + restrictTo V (hz o) := by
    refine ContinuousLinearMap.ext fun φ => ?_
    set φ₁ : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := ⊤) φ with hφ₁
    have hcoe : (φ₁ : ℂ → ℝ) = φ := by
      funext x
      simp [hφ₁, TestFunction.monoCLM_apply]
    have e1 : h' o φ₁ = S φ₁ + (∫ x, φ₁ x) * (-c) := by
      simp only [hh'def, GFFInv.addConst_apply, hS, hc]
    have e2 : h' o φ₁ = hm o φ₁ + hz o φ₁ := by rw [hsum o]; rfl
    have e3 : hm o φ₁ = ∫ x, g x * φ x := hgrep φ
    have e4 : (∫ x, φ₁ x) = ∫ x, φ x := by rw [hcoe]
    have hφg : Integrable (fun x => g x * φ x) volume := by
      have := TestFunction.integrable_smul (μ := volume) φ hgli
      simpa [smul_eq_mul, mul_comm] using this
    have hφc : Integrable (fun x => c * φ x) volume :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    have e5 : Distribution.ofFun V (fun x => g x + c) volume ⊤ φ =
        (∫ x, g x * φ x) + c * ∫ x, φ x := by
      rw [Distribution.ofFun_apply hli, ← integral_const_mul, ← integral_add hφg hφc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    show S φ₁ = Distribution.ofFun V (fun x => g x + c) volume ⊤ φ + hz o φ₁
    rw [e5]
    rw [e2, e3, e4] at e1
    linarith
  have hSfin : negSobolevSq ε (restrictTo V S) ζ' < ⊤ := by
    rw [hdec]
    refine lt_of_le_of_lt (negSobolevSq_add_le ε _ _ ζ') (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top (by norm_num) (isLocNegSobolev_ofFun hu hε ζ')
    · exact ENNReal.mul_lt_top (by norm_num) ho
  have hkey : ∀ ξ : ℂ, fourierSq (U := ⊤) (h o) ζ ξ = fourierSq (restrictTo V S) ζ' ξ := by
    intro ξ
    set C₁ : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := ⊤)
      (cosTest ζ' ξ) with hC₁
    set S₁ : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := ⊤)
      (sinTest ζ' ξ) with hS₁
    set β : ℝ := 2 * Real.pi * inner ℝ a ξ with hβ
    have hC : ∀ x, C₁ x = ζ (x + a) * Real.cos (2 * Real.pi * inner ℝ x ξ) := by
      intro x
      simp [hC₁, TestFunction.monoCLM_apply, hζ']
      exact Or.inl rfl
    have hSi : ∀ x, S₁ x = ζ (x + a) * Real.sin (2 * Real.pi * inner ℝ x ξ) := by
      intro x
      simp [hS₁, TestFunction.monoCLM_apply, hζ']
      exact Or.inl rfl
    have hang : ∀ x : ℂ, 2 * Real.pi * inner ℝ x ξ =
        2 * Real.pi * inner ℝ (x - a) ξ + β := by
      intro x
      rw [hβ, inner_sub_left]
      ring
    have hback : ∀ (ψ χ : TestC), (∀ x, χ x = ψ (x - a)) → S ψ = h o χ := by
      intro ψ χ hψ
      have hco : testAffinePull 1 a ψ = χ := by
        refine DFunLike.ext _ _ fun x => ?_
        rw [testAffinePull_apply 1 a one_ne_zero, hψ x]
        simp
      rw [hS, GFFInv.affineComp_apply, hco]
      norm_num
    have hc1 : h o (cosTest (U := ⊤) ζ ξ) =
        Real.cos β * S C₁ - Real.sin β * S S₁ := by
      have := hback (Real.cos β • C₁ - Real.sin β • S₁) (cosTest (U := ⊤) ζ ξ) (fun x => by
        show ζ x * Real.cos (2 * Real.pi * inner ℝ x ξ) =
          Real.cos β * C₁ (x - a) - Real.sin β * S₁ (x - a)
        rw [hC, hSi, sub_add_cancel, hang x, Real.cos_add]
        ring)
      rw [← this, map_sub, map_smul, map_smul]
      rfl
    have hs1 : h o (sinTest (U := ⊤) ζ ξ) =
        Real.sin β * S C₁ + Real.cos β * S S₁ := by
      have := hback (Real.sin β • C₁ + Real.cos β • S₁) (sinTest (U := ⊤) ζ ξ) (fun x => by
        show ζ x * Real.sin (2 * Real.pi * inner ℝ x ξ) =
          Real.sin β * C₁ (x - a) + Real.cos β * S₁ (x - a)
        rw [hC, hSi, sub_add_cancel, hang x, Real.sin_add]
        ring)
      rw [← this, map_add, map_smul, map_smul]
      rfl
    show (h o (cosTest (U := ⊤) ζ ξ)) ^ 2 + (h o (sinTest (U := ⊤) ζ ξ)) ^ 2 =
      (S C₁) ^ 2 + (S S₁) ^ 2
    rw [hc1, hs1]
    linear_combination ((S C₁) ^ 2 + (S S₁) ^ 2) * Real.sin_sq_add_cos_sq β
  have heq : negSobolevSq ε (U := ⊤) (h o) ζ = negSobolevSq ε (restrictTo V S) ζ' := by
    unfold negSobolevSq
    simp only [hkey]
  rw [heq]
  exact hSfin

/-- The whole plane field modulo constants: every representative is locally `H^{-1/8}`. -/
theorem WholeRegular (p : Seed) (hp : p.good) :
    ∀ᵐ h ∂wpField p.r, NegSobolev (1/8) h.rep := by
  have hr0 : 0 < p.r := Lib.N21_2.seed_r_pos hp
  have hs : (0 : ℝ) < 1/8 := by norm_num
  obtain ⟨Ω, _, P, hP, h, hh⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  obtain ⟨ζ, hζ⟩ := Lib.N4_7Reg.exists_cutoffs (⊤ : Window)
  set G : Set (Fld (⊤ : Window)) := {T | ∀ n, negSobolevSq (1/8) T (ζ n) < ⊤} with hG
  have hGm : MeasurableSet G := by
    rw [hG, setOf_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_lt (measurable_negSobolevSq (1/8) (ζ n)) measurable_const
  -- the event is stable under constants
  have hadd : ∀ (T : DistC) (c : ℝ), T ∈ G → LQGMetric.addConst T c ∈ G := by
    intro T c hT n
    have hsplit : (LQGMetric.addConst T c : Fld (⊤ : Window)) =
        (T : Fld (⊤ : Window)) +
          Distribution.ofFun (⊤ : TopologicalSpace.Opens ℂ) (fun _ : ℂ => c) volume ⊤ := rfl
    rw [hsplit]
    refine lt_of_le_of_lt (negSobolevSq_add_le (1/8) _ _ (ζ n))
      (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top (by norm_num) (hT n)
    · exact ENNReal.mul_lt_top (by norm_num)
        (isLocNegSobolev_ofFun (u := fun _ : ℂ => c) contDiffOn_const hs (ζ n))
  have hfield : ∀ᵐ o ∂P, (h o : Fld (⊤ : Window)) ∈ G :=
    ae_all_iff.2 fun n => ae_negSobolevSq_wholePlane_lt_top hh hs (ζ n)
  haveI := Lib.N25_2.isProb_unif
  have hR : Measurable (reduceField p.r ∘ Lib.N25_2.model p.r h) :=
    (Lib.N21_2.measurable_reduce p.r).comp (Lib.N25_2.measurable_model p.r hh.1.measurable)
  have hshift : ∀ (T : DistC) (c : ℝ),
      (shift (T : Fld (⊤ : Window)) c : Fld (⊤ : Window)) = LQGMetric.addConst T c := by
    intro T c
    refine ContinuousLinearMap.ext fun φ => ?_
    refine (Lib.N21_2.shift_apply (T : Fld (⊤ : Window)) c φ).trans ?_
    show T φ + c * mass φ = LQGMetric.addConst T c φ
    rw [GFFInv.addConst_apply, mul_comm]
    rfl
  have hrep : Measurable (fun y : WPField p.r => y.rep) :=
    Lib.N29_1.measurable_rep_window (U := (⊤ : Window)) ⟨0, trivial⟩ hr0
  have key : ∀ᵐ y ∂wpField p.r, (y.rep : Fld (⊤ : Window)) ∈ G := by
    rw [Lib.N25_2.wpField_eq_model hh.1 hr0]
    refine (ae_map_iff hR.aemeasurable (hrep hGm)).2 ?_
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := P)
      (ν := volume.restrict (Icc (0 : ℝ) 1))).ae hfield
    filter_upwards [hfst] with x hx
    have h1 : LQGMetric.addConst (h x.1) (p.r * x.2) ∈ G := hadd _ _ hx
    have h2 : reduceField p.r (reduceField p.r (Lib.N25_2.model p.r h x)).rep =
        reduceField p.r (Lib.N25_2.model p.r h x) := Lib.N21_2.reduce_rep hr0 _
    have h3 : (reduceField p.r (Lib.N25_2.model p.r h x)).rep =
        Lib.N21_2.canon p.r (Lib.N25_2.model p.r h x) := Lib.N21_2.rep_reduce hr0 _
    show (reduceField p.r (Lib.N25_2.model p.r h x)).rep ∈ G
    rw [h3, Lib.N21_2.canon, hshift]
    exact hadd _ _ h1
  filter_upwards [key] with y hy
  exact Lib.N4_7Reg.negSob_of_cutoffs hs hζ hy

end IGBlueprint.Lib.N34_2
