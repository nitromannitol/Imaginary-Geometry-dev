import IGBlueprint.Lib.N21_3FinQuad
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

/-! # Node 21.3: the covariance outside the trace is a measurable function of the ray

The dual norm of an open set is the supremum, over the finite unions of rational closed balls
inside it, of a deterministic constant of the union. Whether a closed ball misses the trace is a
measurable event. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper InteractingSLE.LocalSets

/-- The ray is continuous and starts at the origin. -/
def trOk (e : PlaneRay) : Prop := Tendsto e.η atBot (𝓝 0) ∧ ∀ t, ContinuousOn e.η (Iic t)

theorem trOk_of {e : PlaneRay} (he : e.generated) : trOk e := ⟨(he 0).1, fun t => (he t).2.2.1⟩

theorem trOk_closed {e : PlaneRay} (he : trOk e) (t : ℝ) : IsClosed (e.trace t) :=
  isClosed_trace e t he.1 (he.2 t)

/-- A rational centre. -/
def rCen (x : ℚ × ℚ × ℚ) : ℂ := ⟨(x.1 : ℝ), (x.2.1 : ℝ)⟩

/-- The union of finitely many closed rational balls. -/
def rBalls (F : Finset (ℚ × ℚ × ℚ)) : Set ℂ := ⋃ x ∈ F, closedBall (rCen x) (x.2.2 : ℝ)

/-- The test functions carried by a set. -/
def carried (μ : Measure ℂ) (K : Set ℂ) : ℝ≥0∞ :=
  ⨆ f ∈ {f : ℂ → ℝ | (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ K) ∧
    0 < energyC f}, ENNReal.ofReal ((∫ z, f z ∂μ) ^ 2 / energyC f)

theorem exists_rBall {V : Set ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) :
    ∃ x : ℚ × ℚ × ℚ, z ∈ ball (rCen x) (x.2.2 : ℝ) ∧ closedBall (rCen x) (x.2.2 : ℝ) ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV z hz
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
  obtain ⟨a, ha0, ha⟩ := exists_rat_btwn (show z.re - (r : ℝ) / 2 < z.re by linarith)
  obtain ⟨b, hb0, hb⟩ := exists_rat_btwn (show z.im - (r : ℝ) / 2 < z.im by linarith)
  have hd : dist z (rCen (a, b, r)) < r := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (z - rCen (a, b, r)).re = z.re - a := by simp [rCen]
    have e2 : (z - rCen (a, b, r)).im = z.im - b := by simp [rCen]
    rw [e1, e2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  refine ⟨(a, b, r), hd, fun w hw => hball ?_⟩
  have h1 : dist w (rCen (a, b, r)) ≤ r := hw
  have h2 := dist_triangle_right w z (rCen (a, b, r))
  show dist w z < δ
  linarith

theorem exists_rBalls {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ F, K ⊆ rBalls F ∧ rBalls F ⊆ V := by
  classical
  let U : ℚ × ℚ × ℚ → Set ℂ := fun x =>
    if closedBall (rCen x) (x.2.2 : ℝ) ⊆ V then ball (rCen x) (x.2.2 : ℝ) else ∅
  have hUo : ∀ x, IsOpen (U x) := fun x => by
    simp only [U]; split_ifs
    · exact isOpen_ball
    · exact isOpen_empty
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hUo fun z hz => by
    obtain ⟨x, hx, hxV⟩ := exists_rBall hV (hKV hz)
    exact mem_iUnion.2 ⟨x, by simp only [U, ite_eq_left hxV]; exact hx⟩
  refine ⟨F.filter fun x => closedBall (rCen x) (x.2.2 : ℝ) ⊆ V, fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hF hz)
    by_cases hxV : closedBall (rCen x) (x.2.2 : ℝ) ⊆ V
    · simp only [U, ite_eq_left hxV] at hzx
      exact mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨hx, hxV⟩, ball_subset_closedBall hzx⟩
    · simp only [U, ite_eq_right hxV] at hzx
      exact absurd hzx (notMem_empty z)
  · exact iUnion₂_subset fun x hx => (Finset.mem_filter.1 hx).2

theorem dualNormSq_eq_iSup_rBalls {V : Set ℂ} (hV : IsOpen V) (μ : Measure ℂ) :
    dualNormSq V (zeroSpace V) μ = ⨆ F, ⨆ (_ : rBalls F ⊆ V), carried μ (rBalls F) := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun F hF => iSup₂_le fun f hf => ?_)
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hf
    obtain ⟨F, hF1, hF2⟩ := exists_rBalls h2.isCompact hV h3
    rw [dirichletEnergyOn_eq_energyC h3] at h4 ⊢
    exact (le_iSup₂ (f := fun (f : ℂ → ℝ) (_ : f ∈ {f : ℂ → ℝ | (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      HasCompactSupport f ∧ tsupport f ⊆ rBalls F) ∧ 0 < energyC f}) =>
        ENNReal.ofReal ((∫ z, f z ∂μ) ^ 2 / energyC f)) f ⟨⟨h1, h2, hF1⟩, h4⟩).trans
      (le_iSup₂ (f := fun F (_ : rBalls F ⊆ V) => carried μ (rBalls F)) F hF2)
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hf
    have h5 := h3.trans hF
    rw [← dirichletEnergyOn_eq_energyC h5] at h4 ⊢
    exact le_iSup₂ (f := fun (f : ℂ → ℝ) (_ : f ∈ {f ∈ zeroSpace V | 0 < dirichletEnergyOn V f}) =>
      ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / dirichletEnergyOn V f)) f ⟨⟨h1, h2, h5⟩, h4⟩

/-- The event that the balls stay away from the trace, read from rational times. -/
def missE (t : ℝ) (F : Finset (ℚ × ℚ × ℚ)) : Set PlaneRay :=
  {e | (∀ x ∈ F, (x.2.2 : ℝ) < ‖rCen x‖) ∧
    ∃ n : ℕ, ∀ q : ℚ, ∀ x ∈ F, (x.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ ‖e.η (min q t) - rCen x‖}

theorem measurableSet_missE (t : ℝ) (F : Finset (ℚ × ℚ × ℚ)) : MeasurableSet (missE t F) := by
  have h : ∀ (q : ℚ) (x : ℚ × ℚ × ℚ), Measurable fun e : PlaneRay => ‖e.η (min (q : ℝ) t) - rCen x‖ :=
    fun q x => (((measurable_pi_apply _).comp measurable_planeη).sub_const _).norm
  refine (MeasurableSet.const _).inter ?_
  have e : {e : PlaneRay | ∃ n : ℕ, ∀ q : ℚ, ∀ x ∈ F,
      (x.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ ‖e.η (min (q : ℝ) t) - rCen x‖} =
      ⋃ n : ℕ, ⋂ q : ℚ, ⋂ x ∈ F,
        {e | (x.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ ‖e.η (min (q : ℝ) t) - rCen x‖} := by
    ext e; simp
  show MeasurableSet {e : PlaneRay | _}
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
    Finset.measurableSet_biInter _ fun x _ => measurableSet_le measurable_const (h q x)

theorem mem_missE {e : PlaneRay} (he : trOk e) (t : ℝ) (F : Finset (ℚ × ℚ × ℚ)) :
    e ∈ missE t F ↔ rBalls F ⊆ e.outside t := by
  have hη : Continuous fun u : ℝ => e.η (min u t) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have h1 : ContinuousOn e.η (Iic t) := he.2 t
    exact h1.comp_continuous (continuous_id.min continuous_const) (fun u => mem_Iic.2 (min_le_right _ _))
      |>.continuousAt
  constructor
  · rintro ⟨h0, n, hn⟩ z hz hzt
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    have hzx' : ‖z - rCen x‖ ≤ x.2.2 := by rwa [← dist_eq_norm]
    rcases hzt with rfl | ⟨u, hu, rfl⟩
    · have := h0 x hx
      rw [zero_sub, norm_neg] at hzx'
      linarith
    · have hcl : ∀ v : ℝ, (x.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ ‖e.η (min v t) - rCen x‖ := by
        have hc : IsClosed {v : ℝ | (x.2.2 : ℝ) + 1 / ((n : ℝ) + 1) ≤ ‖e.η (min v t) - rCen x‖} :=
          isClosed_le continuous_const (hη.sub continuous_const).norm
        have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
        have := hd.closure_eq ▸ closure_minimal (s := range ((↑) : ℚ → ℝ))
          (by rintro _ ⟨q, rfl⟩; exact hn q x hx) hc
        exact fun v => this (mem_univ v)
      have h1 := hcl u
      rw [min_eq_left hu] at h1
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  · intro h
    have hcl : IsClosed (e.trace t) := trOk_closed he t
    have h0 : (0 : ℂ) ∈ e.trace t := mem_insert _ _
    have hdist : ∀ x ∈ F, (x.2.2 : ℝ) < infDist (rCen x) (e.trace t) := fun x hx => by
      obtain ⟨y, hy, hyd⟩ := hcl.exists_infDist_eq_dist ⟨0, h0⟩ (rCen x)
      rw [hyd]
      by_contra hc
      refine h (mem_iUnion₂.2 ⟨x, hx, ?_⟩) hy
      rw [mem_closedBall, dist_comm]; exact not_lt.1 hc
    have hn : ∀ x ∈ F, ∃ n : ℕ, 1 / ((n : ℝ) + 1) < infDist (rCen x) (e.trace t) - x.2.2 :=
      fun x hx => exists_nat_one_div_lt (sub_pos.2 (hdist x hx))
    choose! n hn using hn
    refine ⟨fun x hx => (hdist x hx).trans_le ?_, F.sup n, fun q x hx => ?_⟩
    · have := infDist_le_dist_of_mem (x := rCen x) h0
      rwa [dist_zero_right] at this
    · have h1 : e.η (min q t) ∈ e.trace t := Or.inr ⟨_, mem_Iic.2 (min_le_right _ _), rfl⟩
      have h2 := infDist_le_dist_of_mem (x := rCen x) h1
      rw [dist_comm, dist_eq_norm] at h2
      have h3 : 1 / (((F.sup n : ℕ) : ℝ) + 1) ≤ 1 / ((n x : ℝ) + 1) := by
        have : (n x : ℝ) ≤ (F.sup n : ℕ) := by exact_mod_cast Finset.le_sup (f := n) hx
        gcongr
      linarith [hn x hx]

/-- A measurable version of the dual norm of the complement of the trace. -/
theorem exists_meas_dualNormSq (t : ℝ) (μ : Measure ℂ) : ∃ G : PlaneRay → ℝ≥0∞, Measurable G ∧
    ∀ e : PlaneRay, trOk e → G e = dualNormSq (e.outside t) (zeroSpace (e.outside t)) μ := by
  classical
  refine ⟨fun e => ⨆ F, (missE t F).indicator (fun _ => carried μ (rBalls F)) e,
    Measurable.iSup fun F => measurable_const.indicator (measurableSet_missE t F), fun e he => ?_⟩
  have hV : IsOpen (e.outside t) := (trOk_closed he t).isOpen_compl
  rw [dualNormSq_eq_iSup_rBalls hV]
  refine iSup_congr fun F => ?_
  by_cases h : e ∈ missE t F
  · rw [indicator_of_mem h, iSup_pos ((mem_missE he t F).1 h)]
  · rw [indicator_of_notMem h, iSup_neg fun h' => h ((mem_missE he t F).2 h')]
    rfl

/-- **A measurable version of the covariance of the complement of the trace.** -/
theorem exists_meas_gq (t : ℝ) (f : ℂ → ℝ) : ∃ G : PlaneRay → ℝ, Measurable G ∧
    ∀ e : PlaneRay, trOk e → G e = gq e t f := by
  have hdc : ∀ μ ν : Measure ℂ, ∃ G : PlaneRay → ℝ, Measurable G ∧ ∀ e : PlaneRay, trOk e →
      G e = dualCov (e.outside t) (zeroSpace (e.outside t)) μ ν := fun μ ν => by
    obtain ⟨G₁, m₁, h₁⟩ := exists_meas_dualNormSq t (μ + ν)
    obtain ⟨G₂, m₂, h₂⟩ := exists_meas_dualNormSq t μ
    obtain ⟨G₃, m₃, h₃⟩ := exists_meas_dualNormSq t ν
    refine ⟨fun e => ((G₁ e).toReal - (G₂ e).toReal - (G₃ e).toReal) / 2,
      ((m₁.ennreal_toReal.sub m₂.ennreal_toReal).sub m₃.ennreal_toReal).div_const 2,
      fun e he => ?_⟩
    simp only [h₁ e he, h₂ e he, h₃ e he]; rfl
  obtain ⟨A, mA, hA⟩ := hdc (testMeasPos f) (testMeasPos f)
  obtain ⟨B, mB, hB⟩ := hdc (testMeasPos f) (testMeasNeg f)
  obtain ⟨C, mC, hC⟩ := hdc (testMeasNeg f) (testMeasPos f)
  obtain ⟨E, mE, hE⟩ := hdc (testMeasNeg f) (testMeasNeg f)
  refine ⟨fun e => A e - B e - C e + E e, ((mA.sub mB).sub mC).add mE, fun e he => ?_⟩
  simp only [hA e he, hB e he, hC e he, hE e he]; rfl

theorem exists_meas_hq (t : ℝ) (f g : ℂ → ℝ) : ∃ G : PlaneRay → ℝ, Measurable G ∧
    ∀ e : PlaneRay, trOk e → G e = hq e t f g := by
  obtain ⟨A, mA, hA⟩ := exists_meas_gq t (f + g)
  obtain ⟨B, mB, hB⟩ := exists_meas_gq t (f - g)
  exact ⟨fun e => (A e - B e) / 4, (mA.sub mB).div_const 4, fun e he => by
    simp only [hA e he, hB e he]; rfl⟩

end IGBlueprint.Lib.N21_3Fin
