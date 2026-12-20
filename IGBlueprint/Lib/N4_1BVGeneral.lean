import IGBlueprint.Lib.N4_1BVLocal
import IGBlueprint.Lib.N4_1BVPoint
import Mathlib.Topology.Compactness.Lindelof

/-! General conditional-domain boundary vanishing in the buffered corridor of 4.1. The
local spherical normalization and the dominated harmonic moment bound apply on a
countable cover of the observed real contacts. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N4_1BVGeneral

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1BVLocal IGBlueprint.Lib.N4_1BVCov IGBlueprint.Lib.N4_1BVPoint
open LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal

/-- Harmonic representatives compose with a conformal inverse exactly as distributions do. -/
theorem harmRep_pull {W U : Window} {F : ℂ → ℂ} (hF : IsConformalBijection F U W)
    {T : Fld W} {g : ℂ → ℝ} (hg : IsHarmRep W T g) :
    IsHarmRep U (restrictDist U (distPullback hF T)) (fun z => g (F z)) := by
  refine ⟨fun z hz => harmonicAt_comp (hg.1 (F z) (hF.2.mapsTo hz))
    (hF.1.analyticAt (U.isOpen.mem_nhds hz)),?_⟩
  intro φ
  rw [restrictDist_apply,distPullback_apply,hg.2,integral_mul_confPushTest,coe_testIncl le_rfl]

/-- Boundary vanishing along all real points in one normalized source interval, for every
harmonic representative of the physical Markov decomposition. -/
theorem local_boundary_vanishing {C : Corridor} {V W : Window} {x : ℝ}
    (N : LocalNormalization C V W x) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h hW : Ω → Fld V} (hh : IsZeroBoundaryGFF V h P) (hd : IsMarkovDecomposition W V h hW P) :
    ∀ᵐ ω ∂P, ∀ g, IsHarmRep W (restrictDist W (h ω-hW ω)) g →
      ∀ t ∈ Ioo (x-N.sourceRadius) (x+N.sourceRadius),
        Tendsto (fun z => g (C.f z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  let Y : Ω → Fld N.observed := fun ω => distPullback N.chart_observed (restrictDist W (h ω-hW ω))
  have hsubm : Measurable (fun ω => h ω-hW ω) := LQGMetric.measurable_distOn_iff.2 fun φ =>
    ((LQGMetric.measurable_distOn_apply φ).comp hh.measurable).sub
      ((LQGMetric.measurable_distOn_apply φ).comp hd.isZBGFFExtOn.measurable)
  have hYm : Measurable Y := (measurable_distPullback N.chart_observed).comp
    ((measurable_restrictDist W).comp hsubm)
  have hYrep : ∀ᵐ ω ∂P, ∃ g, IsHarmRep N.observed (restrictDist N.observed (Y ω)) g := by
    filter_upwards [hd.ae_harmonic] with ω ⟨g,hg,hgr⟩
    exact ⟨fun z => g (N.inverse z),harmRep_pull N.chart_observed ⟨hg,hgr⟩⟩
  have hUH : N.observed ≤ hWin := N.observed_le.trans N.halfPlane
  have hmgf := pulled_residual_mgf N.physical_le N.clopen N.observed_physical N.observed_le N.halfPlane
    N.chart N.chart_observed hh hd
  have hvanish := ae_tendsto_of_pulled_mgf (Y := Y) hUH hYm hYrep hmgf N.radius_pos N.patch
  filter_upwards [hvanish] with ω hω g hg t ht
  have hg' : IsHarmRep N.observed (restrictDist N.observed (Y ω)) (fun z => g (N.inverse z)) :=
    harmRep_pull N.chart_observed hg
  obtain ⟨a,ha,hlim⟩ := N.limits t ht
  have hdist : dist (a : ℂ) 0 < N.radius := by simpa [Complex.norm_real,Real.norm_eq_abs] using ha
  have htB : (t : ℂ) ∈ ball (x : ℂ) N.sourceRadius := by
    rw [mem_ball,Complex.dist_eq,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hOuter : ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ points C.outer := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds htB),self_mem_nhdsWithin] with z hz hH
    exact N.sourceBuffer ⟨hz,hH⟩
  have hlim' : Tendsto (fun z => N.forward (C.f z)) (𝓝[H] (t : ℂ)) (𝓝[points N.observed] (a : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim,hOuter.mono fun z hz => (N.read z hz).1⟩
  have h0 := (hω (fun z => g (N.inverse z)) hg' (a : ℂ) (mem_frontier_H a) hdist).comp hlim'
  refine h0.congr' ?_
  filter_upwards [hOuter] with z hz
  exact congrArg g (N.read z hz).2

/-- The compact contacts of an arbitrary Greenian corridor admit the boundary vanishing
property required by the conditional-domain side of 4.1. -/
theorem corridor_BV (C : Corridor) (V : Window) (hfit : C.fits V)
    (hd : DifferentiableOn ℂ C.f (points C.outer)) (hi : InjOn C.f (points C.outer)) :
    BV V (imgWin C.outer C.f hd hi) C.f C.obs := by
  classical
  let W := imgWin C.outer C.f hd hi
  let N : (x : C.contacts) → LocalNormalization C V W (x : ℝ) := fun x => Classical.choice (exists_local_normalization hfit x.2 (hd := hd) (hi := hi))
  let I := fun x : C.contacts => Ioo ((x : ℝ)-(N x).sourceRadius) ((x : ℝ)+(N x).sourceRadius)
  have hI : ∀ x : C.contacts, IsOpen (I x) := fun _ => isOpen_Ioo
  have hcover : C.contacts ⊆ ⋃ x, I x := fun x hx => mem_iUnion.2
    ⟨⟨x,hx⟩,⟨by have h := (N ⟨x,hx⟩).sourceRadius_pos; linarith,
      by have h := (N ⟨x,hx⟩).sourceRadius_pos; linarith⟩⟩
  obtain ⟨J,hJ,hJcover⟩ := (HereditarilyLindelofSpace.isLindelof C.contacts).elim_countable_subcover I hI hcover
  have : Countable ↥J := hJ.to_subtype
  intro Ω _ P _ h hW hh hdW
  have hav := ae_all_iff.2 fun j : J => local_boundary_vanishing (N (j : C.contacts)) hh hdW
  filter_upwards [hav] with ω hω g hg hgr x hx
  obtain ⟨i,hi⟩ := mem_iUnion.1 (hJcover hx)
  obtain ⟨hiJ,hxi⟩ := mem_iUnion.1 hi
  have ht : x ∈ Ioo ((i : ℝ)-(N i).sourceRadius) ((i : ℝ)+(N i).sourceRadius) := hxi
  let δ := min (x-((i : ℝ)-(N i).sourceRadius)) (((i : ℝ)+(N i).sourceRadius)-x) / 2
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)) (by norm_num)
  have hδl : δ < x-((i : ℝ)-(N i).sourceRadius) := by
    dsimp [δ]
    have := min_le_left (x-((i : ℝ)-(N i).sourceRadius)) (((i : ℝ)+(N i).sourceRadius)-x)
    linarith [ht.1]
  have hδr : δ < ((i : ℝ)+(N i).sourceRadius)-x := by
    dsimp [δ]
    have := min_le_right (x-((i : ℝ)-(N i).sourceRadius)) (((i : ℝ)+(N i).sourceRadius)-x)
    linarith [ht.2]
  refine ⟨δ,hδ,?_⟩
  intro t ht'
  exact hω ⟨i,hiJ⟩ g ⟨hg,hgr⟩ t ⟨by linarith [ht'.1],by linarith [ht'.2]⟩

end IGBlueprint.Lib.N4_1BVGeneral
