import IGBlueprint.Lib.N26_1ModeRecovery
import IGBlueprint.Lib.N26_3_ProperSample
import IGBlueprint.Lib.N26_3_ExitEscape
import IGBlueprint.Lib.N26_3_Thick
import IGBlueprint.Lib.N27_5PlainLight
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N9_8U
import IGBlueprint.Lib.SphereRiemann

/-! Node 35.1, towards `marked351` (IG.tex lines 16143-16160): under the maximal law of one good seed
with positive period, a test supported in an exit trace is a measurable function of the exit paths. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib

/-- A test which vanishes on an open set has no variance there. -/
theorem cov_zero351 (A : Set ℂ) {φ : ℂ → ℝ} (hφ : Measurable φ) (h : ∀ z ∈ A, φ z = 0) :
    greenCov A φ φ = 0 := by
  have key : ∀ μ : Measure ℂ, (∀ f ∈ QuantumZipper.zeroSpace A, f =ᵐ[μ] 0) →
      QuantumZipper.dualNormSq A (QuantumZipper.zeroSpace A) μ = 0 := by
    intro μ hμ
    unfold QuantumZipper.dualNormSq
    refine ENNReal.iSup_eq_zero.2 fun f => ENNReal.iSup_eq_zero.2 fun hf => ?_
    rw [integral_eq_zero_of_ae (hμ f hf.1)]
    simp
  have vanish : ∀ g : ℂ → ℝ, Measurable g → (∀ z ∈ A, g z = 0) → ∀ f ∈ QuantumZipper.zeroSpace A,
      f =ᵐ[volume.withDensity fun z => ENNReal.ofReal (g z)] 0 := by
    intro g hg h0 f hf
    rw [Filter.EventuallyEq, ae_withDensity_iff hg.ennreal_ofReal]
    refine ae_of_all _ fun z hz => ?_
    by_contra hne
    exact hz (by rw [h0 z (hf.2.2 (subset_tsupport _ hne)), ENNReal.ofReal_zero])
  have hp := vanish φ hφ h
  have hn := vanish (fun z => -φ z) hφ.neg (fun z hz => by rw [h z hz, neg_zero])
  have add : ∀ μ ν : Measure ℂ, (∀ f ∈ QuantumZipper.zeroSpace A, f =ᵐ[μ] 0) →
      (∀ f ∈ QuantumZipper.zeroSpace A, f =ᵐ[ν] 0) →
      ∀ f ∈ QuantumZipper.zeroSpace A, f =ᵐ[μ + ν] 0 := fun μ ν h1 h2 f hf =>
    ae_add_measure_iff.2 ⟨h1 f hf, h2 f hf⟩
  unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov QuantumZipper.testMeasPos
    QuantumZipper.testMeasNeg
  rw [key _ (add _ _ hp hp), key _ (add _ _ hp hn), key _ (add _ _ hn hp), key _ (add _ _ hn hn),
    key _ hp, key _ hn]
  simp

theorem properData_const351 (c : ℝ) : properData dWin (fun _ => c) :=
  ⟨N27_5.properData_dWin.1, N27_5.properData_dWin.2.1, N27_5.properData_dWin.2.2.1,
    N27_5.properData_dWin.2.2.2.1, fun x _ => InnerProductSpace.harmonicAt_const c⟩

theorem thick_dWin351 : thickBoundary dWin := by
  refine N26_3.sc_thick N27_5.properData_dWin.2.2.2.1 ⟨id, ?_⟩
  have e : onSphere dWin = disc := by
    unfold onSphere disc D
    rw [show points dWin = Metric.ball (0 : ℂ) 1 from N27_5.points_win_ball 0 1]
  rw [e]
  refine ⟨SphereRiemann.isRegion_disc, SphereRiemann.isRegion_disc, bijOn_id _, continuousOn_id,
    fun z _ _ => ?_⟩
  have h : localCoord id = id := rfl
  rw [h]
  exact differentiableAt_id

/-- The exit capacities diverge in the disk. -/
theorem exit_divergent351 (p : Seed) (hp : p.good) (m : ℂ → ℝ) (hm : properData dWin m)
    {J : Measure (MaxPair dWin)} (hJ : Maximal p dWin m (exhauster dWin) J) :
    ∀ᵐ y ∂J, divergent dWin (fun n => (y.1 n).exitPath (exhauster dWin n)) := by
  have h22 := n22_1 p dWin m hp hm
  have hE : Exhausts dWin (exhauster dWin) := Classical.epsilon_spec h22.2.1
  have hlevel : ∀ n, ∀ᵐ y ∂J, (y.1 n).stoppedAt (exhauster dWin n) ∧
      (y.1 n).geometricTo (Ray.endTime dWin y.1 n) := by
    intro n
    have hX : ExitPrescription p m (exhauster dWin n) (exitJoint p m (exhauster dWin n) dWin) :=
      Classical.epsilon_spec (h22.1 _ (hE.1 n).1).1.exists
    have h2 : ∀ᵐ x ∂exitJoint p m (exhauster dWin n) dWin,
        x.1.stoppedAt (exhauster dWin n) ∧ x.1.geometricTo (x.1.exitTime (exhauster dWin n)) := by
      filter_upwards [hX.2.1] with x hx
      exact ⟨hx.1, hx.2.1.1⟩
    have hlaw := hJ.2.2 n
    rw [← hlaw.2] at h2
    exact ae_of_ae_map hlaw.1 h2
  filter_upwards [ae_all_iff.2 hlevel] with y hy
  have h0 : around dWin 0 = dWin := N27_5.around_zero dWin
  have hdiv : divergent dWin (Ray.geometry dWin 0 y.1) := by
    refine N26_3.exit_escape N27_5.properData_dWin.2.2.2.1 N27_5.properData_dWin.2.2.1 thick_dWin351
      (by rw [h0]; exact hE) (fun n => ?_)
    rw [h0]; exact hy n
  have e : (fun n => capacity dWin (Ray.geometry dWin 0 y.1 n).finiteTrace) =
      fun n => capacity dWin ((y.1 n).exitPath (exhauster dWin n)).finiteTrace := by
    funext n
    have hg : (y.1 n).geometricTo (Ray.endTime (around dWin 0) y.1 n) := by
      rw [h0]; exact (hy n).2
    have h1 : (Ray.geometry dWin 0 y.1 n).finiteTrace =
        (fun w : ℂ => w + 0) '' (y.1 n).trace (Ray.endTime (around dWin 0) y.1 n) :=
      (N26_3.move_trace hg 0).1
    have h2 : ((y.1 n).exitPath (exhauster dWin n)).finiteTrace =
        (y.1 n).trace (Ray.endTime dWin y.1 n) := N26_1.prefixTo_finiteTrace_eq (hy n).2
    rw [h1, h2, h0]
    simp
  unfold divergent at hdiv ⊢
  rwa [e] at hdiv

theorem measurableSet_subset_trace351 (K : Set ℂ) :
    MeasurableSet {c : Curve | K ⊆ c.finiteTrace} := by
  obtain ⟨T, hTK, hTc, hKT⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have hcl : ∀ c : Curve, IsClosed c.finiteTrace := N9_8.isClosed_finiteTrace
  have e : {c : Curve | K ⊆ c.finiteTrace} = ⋂ z ∈ T, {c : Curve | z ∈ c.finiteTrace} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h z hz => h (hTK hz), fun h =>
      hKT.trans (closure_minimal (fun z hz => h z hz) (hcl c))⟩
  rw [e]
  refine MeasurableSet.biInter hTc fun z _ => ?_
  have e2 : {c : Curve | z ∈ c.finiteTrace} = {c : Curve | Disjoint c.finiteTrace {z}}ᶜ := by
    ext c
    simp
  rw [e2]
  exact (N4_1.measurableSet_disjoint_finiteTrace isClosed_singleton).compl

/-- The value of a field on a test with zero conditional variance on an event of the record is a
function of the record there, modulo a full turn. -/
theorem cis_eq_mean351 {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Ω → H) (hF : AEMeasurable F P) (S : Set H) (hS : MeasurableSet S)
    (u v : Ω → ℝ) (hu : AEMeasurable u P) (mf : H → ℝ) (hmf : Measurable mf)
    (var : Ω → ℝ) (hvar : ∀ᵐ x ∂P, F x ∈ S → var x = 0)
    (hv : v =ᵐ[P] mf ∘ F)
    (hce : condExp (readSigma P F) P (fun x => cis (u x)) =ᵐ[P]
      fun x => charGaussian (v x) (var x)) :
    ∀ᵐ x ∂P, F x ∈ S → cis (u x) = cis (v x) := by
  have hle : readSigma P F ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hFm : Measurable (hF.mk F) := hF.measurable_mk
  have hFG : Measurable[readSigma P F] (hF.mk F) := by
    intro B hB
    refine MeasurableSpace.measurableSet_generateFrom ⟨hFm hB, F ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
    filter_upwards [hF.ae_eq_mk] with x hx
    show hF.mk F x ∈ B ↔ F x ∈ B
    rw [hx]
  obtain ⟨D, hDe⟩ : ∃ D : Set Ω, D = hF.mk F ⁻¹' S := ⟨_, rfl⟩
  have hDG : MeasurableSet[readSigma P F] D := hDe ▸ hFG hS
  have hD : MeasurableSet D := hle _ hDG
  obtain ⟨g, hge⟩ : ∃ g : Ω → ℂ, g = fun x => cis (mf (hF.mk F x)) := ⟨_, rfl⟩
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hgG : StronglyMeasurable[readSigma P F] g := by
    rw [hge]
    exact (hcis.measurable.comp (hmf.comp hFG)).stronglyMeasurable
  have hgm : AEStronglyMeasurable g P := (hgG.mono hle).aestronglyMeasurable
  have hfm : AEStronglyMeasurable (fun x => cis (u x)) P :=
    (hcis.measurable.comp_aemeasurable hu).aestronglyMeasurable
  have hn : ∀ t : ℝ, ‖cis t‖ = 1 := fun t => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I t
  have hfi : Integrable (fun x => cis (u x)) P :=
    Integrable.mono' (integrable_const 1) hfm (ae_of_all _ fun x => (hn _).le)
  have hgv : ∀ᵐ x ∂P, x ∈ D → g x = cis (v x) ∧ var x = 0 := by
    filter_upwards [hvar, hv, hF.ae_eq_mk] with x h1 h2 h3 hx
    rw [hDe] at hx
    have hx' : F x ∈ S := h3 ▸ hx
    refine ⟨?_, h1 hx'⟩
    rw [hge, h2]
    show cis (mf (hF.mk F x)) = cis (mf (F x))
    rw [h3]
  obtain ⟨k, hke⟩ : ∃ k : Ω → ℂ, k = D.indicator (fun x => star (g x)) := ⟨_, rfl⟩
  have hkG : StronglyMeasurable[readSigma P F] k := by
    rw [hke]
    exact (continuous_star.comp_stronglyMeasurable hgG).indicator hDG
  have hkb : ∀ x, ‖k x‖ ≤ 1 := by
    intro x
    rw [hke]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_star, hge]
    exact (hn _).le
  have hkf : Integrable (fun x => k x * cis (u x)) P :=
    hfi.bdd_mul (c := 1) (hkG.mono hle).aestronglyMeasurable (ae_of_all _ hkb)
  have h1 : ∫ x, k x * cis (u x) ∂P = ∫ x, D.indicator (fun _ => (1:ℂ)) x ∂P := by
    calc ∫ x, k x * cis (u x) ∂P
        = ∫ x, (P[fun x => k x * cis (u x) | readSigma P F]) x ∂P := (integral_condExp hle).symm
      _ = ∫ x, D.indicator (fun _ => (1:ℂ)) x ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
          hkG.aestronglyMeasurable hkf hfi, hce, hgv] with x a b c
        simp only [ContinuousLinearMap.mul_apply'] at a
        rw [a, b]
        by_cases hx : x ∈ D
        · obtain ⟨c1, c2⟩ := c hx
          have : charGaussian (v x) (var x) = g x := by
            rw [c1, c2]
            unfold charGaussian cis
            rw [mul_comm]; simp
          rw [this, hke, indicator_of_mem hx, indicator_of_mem hx]
          have : ‖g x‖ = 1 := by rw [hge]; exact hn _
          rw [Complex.star_def, Complex.conj_mul', this]
          simp
        · rw [hke, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have h2 : ∫ x, (D.indicator (fun _ => (1:ℝ)) x - (k x * cis (u x)).re) ∂P = 0 := by
    have hD1 : Integrable (D.indicator fun _ => (1:ℝ)) P := (integrable_const 1).indicator hD
    have hre : ∫ x, (k x * cis (u x)).re ∂P = (∫ x, k x * cis (u x) ∂P).re := integral_re hkf
    have hDc : ∫ x, D.indicator (fun _ => (1:ℂ)) x ∂P = ((∫ x, D.indicator (fun _ => (1:ℝ)) x ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ D <;> simp [hx]
    have hkr : Integrable (fun x => (k x * cis (u x)).re) P := hkf.re
    rw [integral_sub hD1 hkr, hre, h1, hDc, Complex.ofReal_re, sub_self]
  have hpos : ∀ x, 0 ≤ D.indicator (fun _ => (1:ℝ)) x - (k x * cis (u x)).re := by
    intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      have := (Complex.re_le_norm (k x * cis (u x)))
      rw [norm_mul, hn, mul_one] at this
      linarith [hkb x]
    · rw [indicator_of_notMem hx, hke, indicator_of_notMem hx, zero_mul]
      simp
  have hint : Integrable (fun x => D.indicator (fun _ => (1:ℝ)) x - (k x * cis (u x)).re) P :=
    ((integrable_const 1).indicator hD).sub hkf.re
  have h3 := (integral_eq_zero_iff_of_nonneg hpos hint).1 h2
  filter_upwards [h3, hgv, hF.ae_eq_mk] with x hx hg hFx hFS
  have hxD : x ∈ D := by rw [hDe]; show hF.mk F x ∈ S; rw [← hFx]; exact hFS
  rw [← (hg hxD).1]
  have hre : (star (g x) * cis (u x)).re = 1 := by
    rw [hke] at hx
    simp only [indicator_of_mem hxD, Pi.zero_apply] at hx
    linarith
  have hgn : ‖g x‖ = 1 := by rw [hge]; exact hn _
  have hsq : ‖cis (u x) - g x‖ ^ 2 = 0 := by
    have a1 : (cis (u x)).re ^ 2 + (cis (u x)).im ^ 2 = 1 := by
      have := Complex.sq_norm (cis (u x))
      rw [hn, Complex.normSq_apply] at this
      nlinarith
    have a2 : (g x).re ^ 2 + (g x).im ^ 2 = 1 := by
      have := Complex.sq_norm (g x)
      rw [hgn, Complex.normSq_apply] at this
      nlinarith
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))

/-- Two reals which give the same phase, also after multiplication by `√2`, are equal. -/
theorem eq_of_cis351 {a b : ℝ} (h1 : cis a = cis b) (h2 : cis (√2 * a) = cis (√2 * b)) : a = b := by
  have key : ∀ x y : ℝ, cis x = cis y → ∃ n : ℤ, x = y + n * (2 * π) := by
    intro x y h
    unfold cis at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  obtain ⟨n, hn⟩ := key _ _ h1
  obtain ⟨k, hk⟩ := key _ _ h2
  have h3 : √2 * (n:ℝ) = k := by
    have : (√2 * (n:ℝ)) * (2 * π) = (k:ℝ) * (2 * π) := by
      rw [hn] at hk
      linear_combination hk
    exact mul_right_cancel₀ (by positivity) this
  by_cases hn0 : n = 0
  · rw [hn, hn0]; simp
  refine absurd irrational_sqrt_two (fun hirr => hirr ⟨(k:ℚ)/n, ?_⟩)
  have : (n:ℝ) ≠ 0 := Int.cast_ne_zero.2 hn0
  push_cast
  field_simp
  linarith

/-- IG.tex lines 16146-16156: a test supported in an exit trace is read from the exit paths. -/
theorem swept_read351 (p : Seed) (hp : p.good) (hr : 0 < p.r) (U : Window) (m : ℂ → ℝ)
    (hm : properData U m) {V : ℕ → Window} (hV : Exhausts U V)
    {J : Measure (MaxPair U)} (hJ : Maximal p U m V J)
    (hdiv : ∀ᵐ y ∂J, divergent U (fun i => (y.1 i).exitPath (V i)))
    (n : ℕ) (φ : Test U) :
    ∃ G : OpenPath → ℝ, Measurable G ∧ ∀ᵐ y ∂J,
      tsupport φ ⊆ ((y.1 n).exitPath (V n)).finiteTrace →
        y.2 φ = G (fun i => (y.1 i).exitPath (V i)) := by
  haveI := hJ.1
  have hUniq : N26_1.ExitUniquePremise p U m := fun W hW => ((n22_1 p U m hp hm).1 W hW).1
  have hidx := N26_1.recovers_indices_of_seed hp hr hm hUniq hV hJ
  dsimp only at hidx
  rw [Measure.restrict_eq_self_of_ae_mem (s := {y : MaxPair U |
    divergent U (fun i => (y.1 i).exitPath (V i))}) hdiv] at hidx
  obtain ⟨_, idx, hidxm, hidxae⟩ := hidx
  have hX := N26_1.exitJoint_spec_of_premise (m := m) hUniq (hV.1 n).1
  haveI := hX.1.1
  have hPass := N26_1.exitJoint_passive_ae hp hm (hV.1 n).1 (hV.1 (n+1)).1 (hV.1 n).2 hUniq
  have hτ := N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hX)
  obtain ⟨M₀, _, hgg⟩ := hX.2.2 _ hτ
  rw [← N26_1.readSigma_prefix_index_eq hX hPass hτ] at hgg
  obtain ⟨hZm, _⟩ := N26_1.recovers_noLift_of_prefix hX hPass hτ
  have hcX := N22_1.exit_continuous hX
  have hNm := N22_1.aemeasurable_index (P := exitJoint p m (V n) U) measurable_fst hcX
    (hτ.1.1.comp_measurable measurable_fst)
  have hZNm := hZm.prodMk hNm
  obtain ⟨mfn, hmfn, hMeq⟩ := N22_1.factor_known hZNm hgg.1 hgg.2.1
  have htr : ∀ᵐ x ∂exitJoint p m (V n) U,
      (x.1.exitPath (V n)).finiteTrace = x.1.trace (x.1.exitTime (V n)) := by
    filter_upwards [hX.2.1] with x hx
    exact N26_1.prefixTo_finiteTrace_eq hx.2.1.1
  have main : ∀ ψ : Test U, tsupport ψ ⊆ tsupport φ →
      ∀ᵐ x ∂exitJoint p m (V n) U, tsupport φ ⊆ (x.1.exitPath (V n)).finiteTrace →
        cis (x.2 ψ) = cis (mfn (x.1.exitPath (V n), x.1.index (x.1.exitTime (V n))) ψ) := by
    intro ψ hψ
    have hu : AEMeasurable (fun x : ExitPair U => x.2 ψ) (exitJoint p m (V n) U) :=
      ((LQGMetric.measurable_distOn_apply ψ).comp measurable_snd).aemeasurable
    have h := cis_eq_mean351 (P := exitJoint p m (V n) U)
      (fun x => (x.1.exitPath (V n), x.1.index (x.1.exitTime (V n)))) hZNm
      ({c : Curve | tsupport φ ⊆ c.finiteTrace} ×ˢ univ)
      ((measurableSet_subset_trace351 _).prod MeasurableSet.univ)
      (fun x => x.2 ψ) (fun x => M₀ x ψ) hu (fun c => mfn c ψ)
      ((LQGMetric.measurable_distOn_apply ψ).comp hmfn)
      (fun x => greenCov (points U \ x.1.trace (x.1.exitTime (V n))) ψ ψ)
      (by
        filter_upwards [htr] with x hx hS
        refine cov_zero351 _ ψ.continuous.measurable fun z hz => ?_
        refine image_eq_zero_of_notMem_tsupport fun hzψ => hz.2 ?_
        rw [← hx]
        exact (mem_prod.1 hS).1 (hψ hzψ))
      (by
        filter_upwards [hMeq] with x hx
        show M₀ x ψ = mfn (x.1.exitPath (V n), x.1.index (x.1.exitTime (V n))) ψ
        rw [hx]; rfl)
      (hgg.2.2 ψ)
    filter_upwards [h, hMeq] with x hx hM hsub
    rw [hx ⟨hsub, mem_univ _⟩, hM]
    rfl
  have hsmul : tsupport ((√2 • φ : Test U) : ℂ → ℝ) ⊆ tsupport φ := by
    have e : ((√2 • φ : Test U) : ℂ → ℝ) = fun z => √2 * φ z := rfl
    rw [e]
    exact tsupport_mul_subset_right
  have hboth : ∀ᵐ x ∂exitJoint p m (V n) U, tsupport φ ⊆ (x.1.exitPath (V n)).finiteTrace →
      x.2 φ = mfn (x.1.exitPath (V n), x.1.index (x.1.exitTime (V n))) φ := by
    filter_upwards [main φ Subset.rfl, main (√2 • φ) hsmul] with x h1 h2 hsub
    refine eq_of_cis351 (h1 hsub) ?_
    have := h2 hsub
    rwa [map_smul, map_smul] at this
  refine ⟨fun c => mfn (c n, idx c n) φ,
    (LQGMetric.measurable_distOn_apply φ).comp (hmfn.comp ((measurable_pi_apply n).prodMk
      ((measurable_pi_apply n).comp hidxm))), ?_⟩
  have hlaw := hJ.2.2 n
  rw [← hlaw.2] at hboth
  filter_upwards [ae_of_ae_map hlaw.1 hboth, hidxae] with y hy hi hsub
  rw [hy hsub]
  have := congrFun hi n
  rw [this]

end IGBlueprint.Lib.N35_1
