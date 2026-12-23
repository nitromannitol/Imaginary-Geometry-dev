import IGBlueprint.Lib.N29_8FibLaw
import IGBlueprint.Lib.N29_8FinTurn
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N26_1FinIndex

/-!
# Node 29.8, one fibre: the pulled mean is harmonic

`corr_harm`: the correction of a lens is harmonic. `mean_rep`: off the past of the path the pulled mean is the
harmonic function `lmean l p φ (hvalue T)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Geo
  IGBlueprint.Lib.N21_2Fin

variable {p : Seed} {θ φ : ℝ} {l : Lens} {a e : PlaneRay} {t : ℝ}

theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- The derivative argument of a lens is a continuous lift. -/
theorem arg_lift (hf : Fine a) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) :
    DifferentiableOn ℂ l.liftMap H ∧ IGBlueprint.Lift H l.liftMap l.argument := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap hf p θ hl
  obtain ⟨Θ, hΘ⟩ := C.exists_diag
  refine ⟨hL.diff, ?_, fun z hz => ?_⟩
  · have h3 : ContinuousOn (fun z => Θ (z, z)) H :=
      hΘ.cont.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩
    exact h3.congr fun z hz => argument_eq rfl hΘ hz
  · rw [argument_eq rfl hΘ hz]
    have := hΘ.arg (z, z) ⟨hz, hz⟩
    simpa only [dslope_same] using this

/-- **The correction of a lens is harmonic.** -/
theorem corr_harm (hf : Fine a) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (θ' : ℝ) :
    InnerProductSpace.HarmonicOnNhd (corr p l θ') H := by
  obtain ⟨hd, hL⟩ := arg_lift hf hl
  intro z hz
  have h1 : AnalyticAt ℂ l.liftMap z := hd.analyticAt (isOpen_H'.mem_nhds hz)
  exact (((InnerProductSpace.harmonicAt_const (θ' * p.σ)).sub ((h1.harmonicAt_im).const_smul (c := p.A + p.σ))).sub
    ((h1.harmonicAt_re).const_smul (c := p.b))).sub ((N4_1.harmonicOnNhd_lift isOpen_H' hd hL z hz).const_smul (c := p.σ))

/-- **The pulled mean**, on an open set which projects off the pasts. -/
theorem mean_rep_on (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hf : Fine e) {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) (hm : ∀ z ∈ A, l.project z ∈ off a e t) {T : PlaneField}
    (hT : HarmonicDist T (off a e t)) (φ : ℝ) :
    Harmonic A (lmean l p φ (hvalue T)) ∧ Represents (l.field p φ T) A (lmean l p φ (hvalue T)) := by
  obtain ⟨hd, hbj, hsub, ho⟩ := ha.chart hb
  obtain ⟨g, hg, hgr⟩ := hT
  have hSo : IsOpen (slit a) := (slit_compl_closed ha.nice ha.fine).isOpen_compl
  have hO : IsOpen (off a e t) := hSo.sdiff (trace_closed hf t)
  have hJ : ∀ y ∈ off a e t, hvalue T y = g y := fun y hy =>
    N26_2.hvalue_eq hO (fun _ _ => by rw [N29_1.points_top]; trivial) hg hgr hy
  have hc := corr_harm (p := p) ha.fine hb φ
  have h1 : Harmonic A fun z => g (l.project z) + corr p l φ z := fun z hz => by
    have h2 : AnalyticAt ℂ l.project z := hd.analyticAt (isOpen_H'.mem_nhds (hAH hz))
    exact (N4_1.harmonicAt_comp (hg _ (hm z hz)) h2).add (hc z (hAH hz))
  have he : ∀ z ∈ A, lmean l p φ (hvalue T) z = g (l.project z) + corr p l φ z :=
    fun z hz => by
      show hvalue T (l.project z) + corr p l φ z = _
      rw [hJ _ (hm z hz)]
  refine ⟨fun z hz => (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h1 z hz), fun ψ hψ => ?_⟩
  · filter_upwards [hA.mem_nhds hz] with w hw using he w hw
  obtain ⟨P, h3, h4, h5, h6⟩ := ha.rule hb φ
  have hPs : tsupport (P ψ : ℂ → ℝ) ⊆ off a e t := by
    obtain ⟨χ, hχ, hχs⟩ := exists_push (U := ⊤) (V := hWin) hd hbj.injOn (fun _ _ => by rw [N29_1.points_top]; trivial) ψ
    have h7 : (P ψ : ℂ → ℝ) = χ := (h3 ψ).unique hd hbj.injOn hχ
    rw [h7]
    refine hχs.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hm z (hψ hz)
  rw [h5, hgr _ hPs, h6, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : ψ z = 0
    · simp only [hz, mul_zero, add_zero]
    · beta_reduce
      rw [he z (hψ (subset_closure hz))]; ring
  · refine N26_1Fin.integrable_mul_test ψ fun z hz => ?_
    have h2 : AnalyticAt ℂ l.project z := hd.analyticAt (isOpen_H'.mem_nhds (hAH (hψ hz)))
    exact (N4_1.harmonicAt_comp (hg _ (hm z (hψ hz))) h2).1.continuousAt
  · exact N26_1Fin.integrable_mul_test ψ fun z hz => (hc z (hAH (hψ hz))).1.continuousAt

/-- **The pulled mean** off the past of the path. -/
theorem mean_rep (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e) {T : PlaneField}
    (hT : HarmonicDist T (off a e t)) :
    Harmonic (H \ (hp l e).track (cks l e t)) (lmean l p φ (hvalue T)) ∧
      Represents (l.field p φ T) (H \ (hp l e).track (cks l e t)) (lmean l p φ (hvalue T)) :=
  mean_rep_on ha hb hR.cross.fine (isOpen_H'.sdiff (track_closed hR _)) (fun _ hz => hz.1)
    (fun _ hz => (region_off ha hb hR ht hz.1).2 hz.2) hT φ

end IGBlueprint.Lib.N29_8Fib
