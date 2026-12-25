import MoT.S11C3I
import MoT.S11C3H
import MoT.S13C1

/-!
# 11.C3, part J: the good curves, and the event on which the charts are read in the limit

`exists_good`: a Borel set of full measure of curves with one piece on each side. `ev_full`: for each `ρ` the event `Ev ρ R` has nearly full
probability in the limit law when `R` is large.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical NNReal ENNReal

namespace MoT.S11C3

open Anc Sk11 S11ZA2 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ w : ℝ}

/-- What is used of a set of curves. -/
structure GoodSet (γ w : ℝ) (𝒢 : Set Curve) : Prop where
  meas : MeasurableSet 𝒢
  full : ∀ᵐ c ∂adjLaw (γ ^ 2) (w - 2) 0, c ∈ 𝒢
  par : ∀ c ∈ 𝒢, ∃ η, IsSimpleChord η ∧ Par η c
  walls : ∀ c ∈ 𝒢, ∀ s, S13C0.GoodWalls (wl s c)
  piece : ∀ c ∈ 𝒢, ∀ s, ∃ p, IsPiece half (wl s c) p

theorem exists_good (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : ∃ 𝒢, GoodSet γ w 𝒢 := by
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h : ∀ᵐ c ∂adjLaw (γ ^ 2) (w - 2) 0, (∃ η, IsSimpleChord η ∧ Par η c) ∧ (∀ s, S13C0.GoodWalls (wl s c)) ∧ ∀ s, ∃ p, IsPiece half (wl s c) p := by
    filter_upwards [ae_par hγ hw, (S12G.chord_geometry (k := γ ^ 2) (l := w - 2) (r := 0) ⟨hk0, hk4⟩ (by linarith) (by norm_num)).1] with c hc hg
    have hG : Lib.N5_3Fin.Good c := ⟨hg.simple, hg.chord⟩
    refine ⟨hc, fun s => S13C0.goodWalls_chord (c := fun _ => c) hg.simple (S13C1.outwards hG) (sideOf s), fun s => ?_⟩
    have hs : avoid (γ ^ 2) ≤ s.select (w - 2) 0 := by unfold avoid; cases s; exacts [show _ ≤ w - 2 by linarith, show _ ≤ (0 : ℝ) by linarith]
    obtain ⟨-, ⟨A, ⟨q, hq, rfl, hA⟩, hu⟩, -⟩ := hg.one s hs
    obtain ⟨p, hp, -⟩ := S13C1.pocket_piece_times hG hq
    exact ⟨p, hp⟩
  let B : Set Curve := {c | ¬ ((∃ η, IsSimpleChord η ∧ Par η c) ∧ (∀ s, S13C0.GoodWalls (wl s c)) ∧ ∀ s, ∃ p, IsPiece half (wl s c) p)}
  refine ⟨(toMeasurable (adjLaw (γ ^ 2) (w - 2) 0) B)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_, ?_, ?_⟩
  · refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]; exact ae_iff.1 h
  · exact fun c hc => (not_not.1 fun h1 => hc (subset_toMeasurable _ _ h1)).1
  · exact fun c hc => (not_not.1 fun h1 => hc (subset_toMeasurable _ _ h1)).2.1
  · exact fun c hc => (not_not.1 fun h1 => hc (subset_toMeasurable _ _ h1)).2.2

/-! ## The fields in the limit -/

/-- Almost every wedge in its unit chart is good. -/
theorem ae_unit (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) (s : Side) : ∀ᵐ h ∂unitWedge γ W (.len s), S11ZA2.Good γ h := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine ExtMillerWu.ae_map_of_ae (measurable_unit γ s) ((ae_thick hγ hW).mono fun h H => ?_)
  obtain ⟨c, h0, -, hc⟩ := H.level s one_ne_zero ENNReal.one_ne_top
  rw [unit_eq h0 hc]
  exact (H.dil hγ h0).shift 0

/-- The normalizations in the limit. -/
def nrmI (γ : ℝ) (g : HField) (s : Side) : ℝ := s.select 1 (scaleOf ((Gauge.len .right).size γ univ g) ⊤ 1)

theorem measurable_nrmI (γ : ℝ) (s : Side) : Measurable fun g => nrmI γ g s := by
  cases s
  · simp only [nrmI, Side.select, ite_true]; exact measurable_const
  · have e : (fun g => nrmI γ g .right) = fun g : HField => scaleOf (fun a => edgeLen γ (Jw univ) g (bk .right a)) ⊤ 1 := by
      funext g
      rw [show (fun a => edgeLen γ (Jw univ) g (bk .right a)) = (Gauge.len .right).size γ univ g from (funext fun a => (size_eq _ g a).symm)]
      simp [nrmI, Side.select]
    rw [e]
    exact measurable_scaleOf (measurable_edgeLen γ isOpen_univ) (siz fun _ _ => trivial) one_ne_zero ENNReal.one_ne_top

theorem len_strict {g : HField} (H : S11ZA2.Good γ g) (s : Side) : StrictMonoOn (len γ s g) (Ici 0) := by
  intro x hx x' hx' hxx
  have hx' : 0 < x' := lt_of_le_of_lt (show 0 ≤ x from hx) hxx
  rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | h0
  · rw [show len γ s g 0 = 0 by unfold len; rw [bk_zero, measure_empty]]
    obtain ⟨y, hy, hy0⟩ := exists_between hx'
    exact zero_le.trans_lt ((H.grow s).mono hy hx' hy0)
  · exact (H.grow s).mono h0 hx' hxx

theorem nrm_eq {g : HField} (H : S11ZA2.Good γ g) {R : ℝ} (hR : 0 < R) (hs : 1 < (Gauge.len .right).size γ (Metric.ball 0 R) g (R / 2)) :
    nrm γ R g = nrmI γ g := by
  funext s
  cases s
  · rw [nrm_left]; simp [nrmI, Side.select]
  · obtain ⟨c, h0, h1, hc⟩ := H.level .right one_ne_zero ENNReal.one_ne_top
    rw [nrm_exact H.edge.lim (len_strict H .right) h0 h1 hR hs]
    have : nrmI γ g .right = scaleOf ((Gauge.len .right).size γ univ g) ⊤ 1 := by simp [nrmI, Side.select]
    rw [this, scaleOf_single h0 ENNReal.ofReal_lt_top fun a ha _ => by rw [size_univ]; exact hc a ha]

variable {𝒢 : Set Curve} (K : Pick γ 𝒢)

/-- For a good field and a good curve the event holds for all large `R`. -/
theorem ev_large {g : HField} (Hg : S11ZA2.Good γ g) {c : Curve} (hc : c ∈ 𝒢) {η : ℝ → ℂ} (hη : IsSimpleChord η) (h : Par η c) (ρ : ℝ) :
    ∀ᶠ R in atTop, (g, c) ∈ K.Ev ρ R := by
  have hh : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have h1 : ∀ᶠ R : ℝ in atTop, 1 < (Gauge.len .right).size γ (Metric.ball 0 R) g (R / 2) := by
    filter_upwards [hh.eventually ((Hg.grow .right).top.eventually (lt_mem_nhds ENNReal.one_lt_top)), eventually_gt_atTop 0] with R h2 h3
    rw [size_ball Hg.edge.lim (by linarith)]; exact h2
  have hp : ∀ s, 0 < nrmI γ g s := by
    obtain ⟨R, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    intro s; rw [← nrm_eq Hg h3 h2]; exact nrm_pos γ R g s
  have hb : ∀ s, ∃ C, ∀ z ∈ H, ‖z‖ < ρ → ‖K.cht s (nrmI γ g s) c z‖ ≤ C := fun s => by
    have h2 := (K.spec hc hη h s (hp s)).1
    have h3 := (S11J.two_charts hη s (hp s) h2)
    have hK : IsCompact (QuantumZipper.Hbar ∩ Metric.closedBall (0 : ℂ) ρ) :=
      (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h3.1.mono inter_subset_left)
    refine ⟨C, fun z hz hzρ => ?_⟩
    have e : extendFrom QuantumZipper.H (K.cht s (nrmI γ g s) c) z = K.cht s (nrmI γ g s) c z := h3.2.2.1 (show z ∈ QuantumZipper.H from hz)
    rw [← e]
    exact hC z ⟨H_hbar hz, mem_closedBall_zero_iff.2 hzρ.le⟩
  choose C hC using hb
  filter_upwards [h1, eventually_gt_atTop 0, hh.eventually_ge_atTop (C .left), hh.eventually_ge_atTop (C .right)] with R h2 h3 h4 h5
  refine ⟨hc, h2, fun s j hj hjρ => ?_⟩
  show ‖K.cht s (nrm γ R g s) c _‖ ≤ R / 2
  rw [nrm_eq Hg h3 h2]
  refine (hC s _ hj hjρ).trans ?_
  cases s
  exacts [h4, h5]

instance prob_lim [Fact (γ ∈ Ioo 0 2 ∧ γ ^ 2 / 2 < w)] : IsProbabilityMeasure (limLaw γ w) := by
  have h := Fact.out (p := γ ∈ Ioo 0 2 ∧ γ ^ 2 / 2 < w)
  have := prob_adj h.1 h.2
  unfold limLaw; infer_instance

/-- Almost every pair of the limit law is good. -/
theorem ae_lim (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (h𝒢 : GoodSet γ w 𝒢) :
    ∀ᵐ x ∂limLaw γ w, S11ZA2.Good γ x.1 ∧ x.2 ∈ 𝒢 := by
  have := prob_adj hγ hw
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_unit hγ (by linarith) .left)).and (Measure.quasiMeasurePreserving_snd.ae h𝒢.full)

theorem ev_full (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (h𝒢 : GoodSet γ w 𝒢) (ρ : ℝ) :
    Tendsto (fun R : ℝ => limLaw γ w (K.Ev ρ R)ᶜ) atTop (𝓝 0) := by
  have := Fact.mk (And.intro hγ hw)
  rw [← measure_empty (μ := limLaw γ w)]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty (fun R => (K.measurable_Ev h𝒢.meas ρ R).compl) ?_
  filter_upwards [ae_lim hγ hw h𝒢] with x hx
  obtain ⟨η, hη, h⟩ := h𝒢.par _ hx.2
  filter_upwards [ev_large K hx.1 hx.2 hη h ρ] with R hR
  exact iff_of_false (fun h => h hR) (notMem_empty x)

end MoT.S11C3
