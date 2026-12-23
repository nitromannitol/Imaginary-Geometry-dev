import IGBlueprint.Lib.N21_2FinReflB
import IGBlueprint.Lib.N21_2FinGreenLim
import IGBlueprint.Lib.N21_2FinCondC
import IGBlueprint.Lib.N21_2FinGlueJ

/-! # Node 21.2: the conditional mean at a stopping time bounded from below -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 QuantumZipper

theorem greenCov_neg (U : Set ℂ) (f : ℂ → ℝ) : greenCov U (-f) (-f) = greenCov U f f := by
  have h1 : testMeasPos (-f) = testMeasNeg f := rfl
  have h2 : testMeasNeg (-f) = testMeasPos f := by
    unfold testMeasPos testMeasNeg; simp only [Pi.neg_apply, neg_neg]
  show zeroGFFTestCov U (-f) (-f) = zeroGFFTestCov U f f
  unfold zeroGFFTestCov
  rw [h1, h2]
  unfold dualCov
  rw [add_comm (testMeasNeg f) (testMeasPos f)]
  ring

theorem greenCov_nonneg {U : Set ℂ} (hU : Crossed U) {f : ℂ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    0 ≤ greenCov U f f := by
  have h := N24_4.signed_pair (grounded_all hU hf hk) (grounded_all hU hf hk)
  rw [show greenCov U f f = _ from h]
  exact real_inner_self_nonneg

/-- It is enough to look at rational radii. -/
theorem measurableSet_crossed : MeasurableSet {z : PlaneRecord | Crossed (outR z)} := by
  have h1 : {z : PlaneRecord | Crossed (outR z)} = ⋃ q : {q : ℚ // 0 < q}, ⋂ r : {r : ℚ // 0 < r ∧ r ≤ q.1},
      {z | sphere (0 : ℂ) ((r.1 : ℚ) : ℝ) ⊆ outR z}ᶜ := by
    ext z
    simp only [mem_iUnion, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨q, hq0, hqb⟩ := exists_rat_btwn hb
      refine ⟨⟨q, by exact_mod_cast hq0⟩, fun r hs => ?_⟩
      obtain ⟨w, hw, hn⟩ := h ((r.1 : ℚ) : ℝ) ⟨by exact_mod_cast r.2.1, (show ((r.1 : ℚ) : ℝ) ≤ q by exact_mod_cast r.2.2).trans hqb.le⟩
      exact hn (hs (by simpa using hw))
    · rintro ⟨q, h⟩
      have hq : (0 : ℝ) < (q.1 : ℚ) := by exact_mod_cast q.2
      refine ⟨(q.1 : ℚ), hq, fun r hr => ?_⟩
      -- the radii which meet the closed complement form a closed set
      have hK : IsCompact ((outR z)ᶜ ∩ closedBall 0 ((q.1 : ℚ) : ℝ)) :=
        (isCompact_closedBall _ _).inter_left (isOpen_outR z).isClosed_compl
      have hI : IsClosed ((fun w : ℂ => ‖w‖) '' ((outR z)ᶜ ∩ closedBall 0 ((q.1 : ℚ) : ℝ))) :=
        (hK.image continuous_norm).isClosed
      have h2 : r ∈ closure {t : ℝ | ∃ a : ℚ, (a : ℝ) = t ∧ 0 < a ∧ a ≤ q.1} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show max (r - ε) 0 < r from max_lt (by linarith) hr.1)
        have h3 := (le_max_left (r - ε) 0).trans_lt ha1
        have h4 := (le_max_right (r - ε) 0).trans_lt ha1
        refine ⟨a, ⟨a, rfl, by exact_mod_cast h4, by exact_mod_cast ha2.le.trans hr.2⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have h5 := closure_minimal (t := (fun w : ℂ => ‖w‖) '' ((outR z)ᶜ ∩ closedBall 0 ((q.1 : ℚ) : ℝ))) ?_ hI h2
      · obtain ⟨w, hw, hwr⟩ := h5
        exact ⟨w, hwr, hw.1⟩
      · rintro t ⟨a, rfl, ha0, haq⟩
        have h6 := h ⟨a, ha0, haq⟩
        rw [not_subset] at h6
        obtain ⟨w, hw, hn⟩ := h6
        have hw' : ‖w‖ = (a : ℝ) := by simpa using hw
        refine ⟨w, ⟨hn, ?_⟩, hw'⟩
        rw [mem_closedBall_zero_iff, hw']; exact_mod_cast haq
  rw [h1]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iInter fun r => ?_
  exact (measurableSet_subset_outR (isCompact_sphere _ _)).compl

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]
variable {τ : PlaneRay → ℝ} {J : Measure (PlaneRay × WPField p.r)}

/-- The reading of the mean along almost every record at `s`. -/
def ReadS (p : Seed) [Fact p.good] (L : CircleWord → Measure DiskPair) (K : Kernel CircleWord DiskPair)
    (τ : PlaneRay → ℝ) (s : ℝ) (W : Window) (μ : PlaneRecord → Fld W) : Prop :=
  ∀ S : Set (PlaneRay × Fld W), MeasurableSet S →
    (∀ᵐ e₀ ∂p.rayLaw, ∀ M, PathData p.q p.b p.C L (e₀.initial p.ρ s) M → ∀ᵐ x ∂K (e₀.initial p.ρ s),
      (glueRay s (e₀.record p.ρ s, x.1), planeField W (glueRay s (e₀.record p.ρ s, x.1)) p s
        (M x.1 (τ (glueRay s (e₀.record p.ρ s, x.1)) - s).toNNReal)) ∈ S) →
    ∀ᵐ e ∂p.rayLaw, (e, μ (e.record p.ρ (τ e))) ∈ S

/-- The record and the lifted field. -/
def recField (p : Seed) (τ : PlaneRay → ℝ) (x : PlaneRay × WPField p.r) : PlaneRecord × PlaneField :=
  (x.1.record p.ρ (τ x.1), x.2.rep)

theorem IsGlue.aem_ray (hJ : IsGlue K p J) {Y : Type} [MeasurableSpace Y] {f : PlaneRay → Y}
    (hf : AEMeasurable f p.rayLaw) : AEMeasurable (fun x => f x.1) J := by
  rw [← hJ.fst] at hf
  exact hf.comp_aemeasurable measurable_fst.aemeasurable

theorem IsGlue.ae_ray (hJ : IsGlue K p J) {q : PlaneRay → Prop} (h : ∀ᵐ e ∂p.rayLaw, q e) : ∀ᵐ x ∂J, q x.1 := by
  rw [← hJ.fst] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem aem_recField (hJ : IsGlue K p J) (hτ : AEMeasurable τ p.rayLaw) : AEMeasurable (recField p τ) J :=
  (hJ.aem_ray K (aem_record hg.out hτ)).prodMk ((measurable_rep r_pos).comp measurable_snd).aemeasurable

theorem integral_record {n : ℕ} (hJ : IsGlue K p J) (hτ : AEMeasurable τ p.rayLaw) {A : Set PlaneRecord}
    (hA : MeasurableSet A) {F : PlaneRecord × Fld (farWin n) → ℂ} (hF : Measurable F) :
    ∫ x in {x | x.1.record p.ρ (τ x.1) ∈ A}, F (x.1.record p.ρ (τ x.1), winRestr p n x.2.rep) ∂J =
      ∫ x in {x | x.1.record p.ρ (τ x.1) ∈ A}, F (x.1.record p.ρ (τ x.1), winField p n x) ∂jt K p (-(n : ℝ)) := by
  have hm := aem_record hg.out hτ
  set m := hm.mk _ with hmd
  have hmm : Measurable m := hm.measurable_mk
  have key : ∀ {Y : Type} [MeasurableSpace Y] (P : Measure (PlaneRay × Y)) (f : PlaneRay × Y → Fld (farWin n))
      (hf : AEMeasurable f P) (he : ∀ᵐ x ∂P, x.1.record p.ρ (τ x.1) = m x.1),
      ∫ x in {x | x.1.record p.ρ (τ x.1) ∈ A}, F (x.1.record p.ρ (τ x.1), f x) ∂P =
        ∫ y in {y : PlaneRay × Fld (farWin n) | m y.1 ∈ A}, F (m y.1, y.2) ∂P.map fun x => (x.1, f x) := by
    intro Y _ P f hf he
    have hFm : Measurable fun y : PlaneRay × Fld (farWin n) => F (m y.1, y.2) :=
      hF.comp ((hmm.comp measurable_fst).prodMk measurable_snd)
    have hS : MeasurableSet {y : PlaneRay × Fld (farWin n) | m y.1 ∈ A} := (hmm.comp measurable_fst) hA
    rw [setIntegral_map hS hFm.aestronglyMeasurable (measurable_fst.aemeasurable.prodMk hf)]
    have hs : {x : PlaneRay × Y | x.1.record p.ρ (τ x.1) ∈ A} =ᵐ[P] {x : PlaneRay × Y | m x.1 ∈ A} :=
      he.mono fun x hx => propext (by
        show x.1.record p.ρ (τ x.1) ∈ A ↔ m x.1 ∈ A
        rw [hx])
    rw [setIntegral_congr_set hs]
    refine integral_congr_ae (ae_restrict_of_ae (he.mono fun x hx => ?_))
    show F (x.1.record p.ρ (τ x.1), f x) = F (m x.1, f x)
    rw [hx]
  rw [key J (fun x => winRestr p n x.2.rep) ((measurable_winRestr n).comp ((measurable_rep r_pos).comp measurable_snd)).aemeasurable
      (hJ.ae_ray K hm.ae_eq_mk), key (jt K p (-(n : ℝ))) (winField p n) (aem_winField K n) (ae_jt K _ hm.ae_eq_mk), hJ.win n]

/-- The conditional means on the windows satisfy the assumptions of the reflection argument. -/
theorem meanData (hJ : IsGlue K p J) (hτ : AEMeasurable τ p.rayLaw) (n₀ : ℕ)
    {μ : ∀ n, PlaneRecord → Fld (farWin (n₀ + n))} (hμ : ∀ n, Measurable (μ n))
    (hCE : ∀ n (φ : Test (farWin (n₀ + n))), CE (jt K p (-((n₀ + n : ℕ) : ℝ))) (fun x => x.1.record p.ρ (τ x.1))
      (fun x => cis (planeField (farWin (n₀ + n)) x.1 p (-((n₀ + n : ℕ) : ℝ)) x.2 φ))
      fun z => charGaussian (μ n z φ) (greenCov (outR z) φ φ)) :
    MeanData p.r (J.map (recField p τ)) (fun n => farWin (n₀ + n)) μ fun z f => greenCov (outR z) f f := by
  have := hJ.prob
  have haem := aem_recField K hJ hτ
  have hcr : ∀ᵐ x ∂J.map (recField p τ), Crossed (outR x.1) := by
    refine (ae_map_iff haem (measurable_fst measurableSet_crossed)).2 ?_
    filter_upwards [hJ.ae_ray K (ae_fine hg.out)] with x hx
    show Crossed (outR (x.1.record p.ρ (τ x.1)))
    rw [outR_record hx.1]
    exact crossed_outside hx.1 _
  refine ⟨(Measure.isProbabilityMeasure_map_iff haem).2 inferInstance, fun m n h => farWin_mono (by omega),
    fun n => tsupport_refTest.trans (show points (farWin 0) ⊆ points (farWin (n₀ + n)) from farWin_mono (Nat.zero_le _)),
    fun φ k => ?_, fun φ hφ => ?_, hμ, fun f => measurable_greenCov_outR f f, fun z f => greenCov_neg _ f,
    hcr.mono fun x hx φ => greenCov_nonneg hx φ.continuous φ.hasCompactSupport, fun n ψ h hψ A hA => ?_,
    hcr.mono fun x hx φ => ?_⟩
  · obtain ⟨n, hn⟩ := cut_rest φ k
    exact ⟨n, hn _ (Nat.le_add_left n n₀)⟩
  · have hψ : resonant p.r φ := resonant_of_mass hφ
    rw [integral_map haem (measurable_cis_pair' φ).aestronglyMeasurable]
    have h1 : ∫ x, cis ((recField p τ x).2 φ) ∂J = ∫ h, h.character φ ∂wpField p.r := by
      rw [← hJ.snd, integral_map measurable_snd.aemeasurable (measurable_character r_pos hψ).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show cis (x.2.rep φ) = x.2.character φ
      rw [← character_reduce r_pos hψ, reduce_rep r_pos]
    rw [h1, (wpField_spec (p := p)).2 φ hψ, ite_eq_left hφ]
  · have hψ' : resonant p.r (toWin (V := farWin (n₀ + n)) ψ h) := hψ
    have hγ : Measurable fun z => charGaussian (μ n z (toWin ψ h)) (greenCov (outR z) ψ ψ) :=
      N21_2FinK.continuous_charGaussian.measurable.comp
        (((LQGMetric.measurable_distOn_apply _).comp (hμ n)).prodMk (measurable_greenCov_outR ψ ψ))
    have hγ' : Measurable fun x : PlaneRecord × PlaneField =>
        (fun z => charGaussian (μ n z (toWin ψ h)) (greenCov (outR z) ψ ψ)) x.1 := hγ.comp measurable_fst
    rw [setIntegral_map (measurable_fst hA) (measurable_cis_pair' ψ).aestronglyMeasurable haem,
      setIntegral_map (measurable_fst hA) hγ'.aestronglyMeasurable haem]
    have hF1 : Measurable fun y : PlaneRecord × Fld (farWin (n₀ + n)) => cis (y.2 (toWin ψ h)) :=
      N21_2FinK.measurable_test measurable_snd _
    have hF2 : Measurable fun y : PlaneRecord × Fld (farWin (n₀ + n)) =>
        charGaussian (μ n y.1 (toWin ψ h)) (greenCov (outR y.1) ψ ψ) := hγ.comp measurable_fst
    have e1 := integral_record K hJ hτ hA hF1
    have e2 := integral_record K hJ hτ hA hF2
    have e3 := hCE n (toWin ψ h) A hA
    have e4 : ∀ x : PlaneRay × WPField p.r, cis (winRestr p (n₀ + n) x.2.rep (toWin ψ h)) = cis (x.2.rep ψ) := fun x => by
      show cis (canon p.r (restrictField _ x.2.rep) _) = _
      rw [cis_canon hψ', restrict_eval (show farWin (n₀ + n) ≤ ⊤ from le_top) _ _ ψ rfl]
    have e5 : ∀ x : PlaneRay × DiskField, cis (winField p (n₀ + n) x (toWin ψ h)) =
        cis (planeField (farWin (n₀ + n)) x.1 p (-((n₀ + n : ℕ) : ℝ)) x.2 (toWin ψ h)) := fun x => by
      show cis (canon p.r _ _) = _
      rw [cis_canon hψ']
    simp only [e4, e5] at e1
    show ∫ x in {x | x.1.record p.ρ (τ x.1) ∈ A}, cis (x.2.rep ψ) ∂J =
      ∫ x in {x | x.1.record p.ρ (τ x.1) ∈ A}, charGaussian (μ n (x.1.record p.ρ (τ x.1)) (toWin ψ h)) (greenCov (outR (x.1.record p.ρ (τ x.1))) ψ ψ) ∂J
    exact e1.trans (e3.trans e2.symm)
  · obtain ⟨R, hR⟩ := cut_support φ
    exact green_tendsto hx φ.continuous φ.hasCompactSupport (fun k => (cutPart φ k).continuous)
      (fun k => (cutPart φ k).hasCompactSupport) hR (cut_l2 φ)

/-- **The conditional mean on the plane at a stopping time bounded from below.** -/
theorem exists_level (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (hJ : IsGlue K p J) (hτ : RecordStop p.rayLaw PlaneRay.past τ) (n₀ : ℕ) (hs : ∀ᵐ e ∂p.rayLaw, -(n₀ : ℝ) ≤ τ e) :
    ∃ (μ : ∀ n : ℕ, PlaneRecord → Fld (farWin (n₀ + n))) (M : PlaneRecord → PlaneField), Measurable M ∧
      (∀ n, ReadS p L K τ (-((n₀ + n : ℕ) : ℝ)) (farWin (n₀ + n)) (μ n)) ∧
      (∀ φ : PlaneTest, resonant p.r φ → CE J (fun x => x.1.record p.ρ (τ x.1)) (fun x => x.2.character φ)
        fun z => charGaussian (M z φ) (greenCov (outR z) φ φ)) ∧
      ∀ᵐ x ∂J, ∀ n : ℕ, ∃ k : ℤ, ∀ (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (farWin (n₀ + n))),
        M (x.1.record p.ρ (τ x.1)) ψ = μ n (x.1.record p.ρ (τ x.1)) (toWin ψ h) + k * p.r * mass ψ := by
  have hs' : ∀ n : ℕ, ∀ᵐ e ∂p.rayLaw, -((n₀ + n : ℕ) : ℝ) ≤ τ e := fun n => hs.mono fun e he =>
    le_trans (neg_le_neg (by exact_mod_cast Nat.le_add_right n₀ n)) he
  choose μ hμ hμC hμS using fun n : ℕ => exists_mean K hL hK (s := -((n₀ + n : ℕ) : ℝ)) (W := farWin (n₀ + n))
    (fun e he => farWin_subset _ e he) hτ (hs' n)
  have D := meanData K hJ hτ.1 n₀ hμ hμC
  obtain ⟨M, hM, hMC, hMμ⟩ := D.exists_total r_pos
  have haem := aem_recField K hJ hτ.1
  refine ⟨μ, M, hM, hμS, fun φ hφ => ?_, ae_of_ae_map haem hMμ⟩
  have hγ : Measurable fun z => charGaussian (M z φ) (greenCov (outR z) φ φ) :=
    N21_2FinK.continuous_charGaussian.measurable.comp
      (((LQGMetric.measurable_distOn_apply _).comp hM).prodMk (measurable_greenCov_outR φ φ))
  have h1 := CE.of_map haem measurable_fst (measurable_cis_pair' φ) hγ (hMC φ hφ)
  refine h1.congr (Eventually.of_forall fun x => rfl) (Eventually.of_forall fun x => ?_)
  show cis (x.2.rep φ) = x.2.character φ
  rw [← character_reduce r_pos hφ, reduce_rep r_pos]

end IGBlueprint.Lib.N21_2Fin
