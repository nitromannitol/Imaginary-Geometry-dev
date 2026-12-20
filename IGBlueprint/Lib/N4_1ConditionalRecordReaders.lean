import IGBlueprint.Lib.N4_1LaunchRecordRead
import IGBlueprint.Lib.N4_1RecordPoisson
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1ConditionalClosed

/-! The actual Borel stopped physical record supplies every coefficient
and Brownian innovation read needed by the terminal conditional law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt N2_2Integrand InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

theorem continuous_record_innovation {nL nR : ℕ} (q : ℝ) (xL ρL : Fin nL → ℝ)
    (xR ρR : Fin nR → ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) :
    Continuous (recordInnovation q xL ρL xR ρR W) := by
  have hL (i : Fin nL) : Continuous fun t : ℝ≥0 => -MartChar.RealFlow.rightImg
      (fun s => -Ito.rpath W s) (-xL i) t :=
    (MartChar.isForcePath_rightImg (hW.comp continuous_real_toNNReal).neg (-xL i)).1.neg
  have hR (i : Fin nR) : Continuous fun t : ℝ≥0 => MartChar.RealFlow.rightImg
      (Ito.rpath W) (xR i) t :=
    (MartChar.isForcePath_rightImg (hW.comp continuous_real_toNNReal) (xR i)).1
  unfold recordInnovation
  fun_prop

set_option maxHeartbeats 1000000 in
theorem exists_launch_closed_readers (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h)
    {σ : Ω → ℝ≥0∞} {Z : Ω → Curve}
    (hgeom : ∀ᵐ ω ∂P, (X ω).generated ∧ Continuous (X ω).W ∧
      (∀ i, Continuous (drvL A.word X i · ω)) ∧
      (∀ i, Continuous (drvR A.word X i · ω)) ∧ Continuous (B · ω) ∧
      0 < σ ω ∧ σ ω ≠ ⊤ ∧ σ ω ≤ (X ω).life ∧
      Z ω = A.segment N (X ω).path ∧
      (∀ t < (σ ω).toNNReal, pt ((X ω).η t) ∉ A.embed '' N.inner.edge.trace) ∧
      (σ ω = (X ω).life ∨ pt ((X ω).η (σ ω).toNNReal) ∈ A.embed '' N.inner.edge.trace)) :
    ∃ (T : Curve → ℝ≥0) (a : HTest → Curve → ℝ → ℝ) (b : Curve → ℝ≥0 → ℝ),
      Measurable T ∧ (∀ᵐ ω ∂P, (T (Z ω):ℝ) = (σ ω).toReal) ∧
      (∀ φ, Measurable fun p : Curve × ℝ => a φ p.1 p.2) ∧
      (∀ φ, ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioc 0 (σ ω).toReal)),
        a φ (Z ω) u = against (chordPoisson (X ω).toDrive u.toNNReal) φ) ∧
      (∀ t, Measurable fun c => b c t) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, b (Z ω) t = B (min (σ ω) (t:ℝ≥0∞)).toNNReal ω) := by
  obtain ⟨R,hRm,hRc,hR⟩ := exists_launch_record_read hN hA
  let T (c : Curve) := (R c).1.toNNReal
  let W (u : ℝ≥0) (c : Curve) := (R c).2 u
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hRm.fst
  have hW (u : ℝ≥0) : Measurable (W u) := (measurable_pi_apply u).comp hRm.snd
  let a (φ : HTest) (c : Curve) (u : ℝ) := -testPk W (fun c => (R c).1) univ φ c u
  let b (c : Curve) (t : ℝ≥0) :=
    recordInnovation q A.word.xL A.word.ρL A.word.xR A.word.ρR (W · c) (min (T c) t)
  have hBjoint : Measurable (fun p : ℝ≥0 × Curve =>
      recordInnovation q A.word.xL A.word.ρL A.word.xR A.word.ρR (W · p.2) p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun c => continuous_record_innovation q A.word.xL A.word.ρL A.word.xR A.word.ρR (hRc c))
      (fun t => measurable_record_innovation hW hRc q A.word.xL A.word.ρL A.word.xR A.word.ρR t)
  have hRread : ∀ᵐ ω ∂P, R (Z ω) = (σ ω, fun t => (X ω).W (min (σ ω).toNNReal t)) := by
    filter_upwards [hgeom,(evol hC).2.2.2.2] with ω hg hp
    obtain ⟨hg,hWc,hLc,hRcc,hBc,hpos,hfin,hstop,hZ,hbefore,hterminal⟩ := hg
    have hs : ((σ ω).toNNReal:ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal hfin
    have h := hR (X ω) (σ ω).toNNReal hg hWc hp.1
      (ENNReal.toNNReal_pos hpos.ne' hfin) (show ((σ ω).toNNReal:ℝ≥0∞) ≤ (X ω).life from hs.symm ▸ hstop) hbefore
      (by rw [hs]; exact hterminal)
    rw [← hZ,hs] at h
    exact h
  refine ⟨T,a,b,hT,?_,fun φ => measurable_record_poisson hW hRc hRm.fst φ.continuous.measurable,?_,?_,?_⟩
  · filter_upwards [hRread] with ω hω
    simp only [T,hω]
    rfl
  · intro φ
    filter_upwards [hRread,hgeom] with ω hread hg
    obtain ⟨-,hWc,-,-,-,-,hfin,hstop,-,-,-⟩ := hg
    have he : EqOn (W · (Z ω)) (X ω).W (Icc 0 (σ ω).toNNReal) := by
      intro t ht
      simp [W,hread,min_eq_right ht.2]
    have hs : ((σ ω).toNNReal:ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal hfin
    have hmem : ∀ᵐ u ∂(volume.restrict (Ioc 0 (σ ω).toReal)), u ∈ Ioo 0 (σ ω).toReal := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with u hu
    have h := record_poisson_eq (show ((σ ω).toNNReal:ℝ≥0∞) ≤ (X ω).life from hs.symm ▸ hstop) he (show u∈Ico 0 ((σ ω).toNNReal:ℝ) from
      ⟨hu.1.le,by exact hu.2⟩) φ
    rw [h]
    have hRfst : (R (Z ω)).1 = σ ω := congrArg Prod.fst hread
    unfold a testPk
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [pkW,W,hread,Prod.fst,Prod.snd]
    have hlt : ENNReal.ofReal u < σ ω := (ENNReal.ofReal_lt_iff_lt_toReal hu.1.le hfin).2 hu.2
    by_cases hz : z ∈ H
    · rw [if_pos ⟨mem_univ _,hRfst.symm ▸ hlt,hz⟩,if_pos ⟨mem_univ _,hs.symm ▸ hlt,hz⟩]
    · rw [if_neg (fun hh => hz hh.2.2),if_neg (fun hh => hz hh.2.2)]
  · intro t
    exact hBjoint.comp ((hT.min measurable_const).prodMk measurable_id)
  · intro t
    filter_upwards [hRread,hgeom,(evol hC).2.2.2.2] with ω hread hg hp
    obtain ⟨-,hWc,hLc,hRcc,hBc,hpos,hfin,hstop,-,-,-⟩ := hg
    have he : EqOn (W · (Z ω)) (X ω).W (Icc 0 (σ ω).toNNReal) := by
      intro u hu
      simp [W,hread,min_eq_right hu.2]
    have hs : ((σ ω).toNNReal:ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal hfin
    have hb := record_innovation_of_stopped_driver hq hp hWc hBc hLc hRcc
      (ENNReal.toNNReal_pos hpos.ne' hfin) (show ((σ ω).toNNReal:ℝ≥0∞) ≤ (X ω).life from hs.symm ▸ hstop) (hRc (Z ω)) he
    unfold b T
    rw [hread]
    have hval := hb (show min (σ ω).toNNReal t ∈ Icc 0 (σ ω).toNNReal from
      ⟨bot_le,min_le_left _ _⟩)
    change recordInnovation q A.word.xL A.word.ρL A.word.xR A.word.ρR (W · (Z ω))
      (min (σ ω).toNNReal t) = _
    rw [hval]
    congr 1
    calc
      min (σ ω).toNNReal t = ((min (σ ω).toNNReal t : ℝ≥0) : ℝ≥0∞).toNNReal := rfl
      _ = (min (σ ω) (t:ℝ≥0∞)).toNNReal := by rw [ENNReal.coe_min,hs]

end IGBlueprint.Lib.N4_1
