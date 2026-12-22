import IGBlueprint.Lib.N47_2FinTipCha
import InteractingSLE.Spec.Supplement.CounterflowRange
import QuantumZipper.Proofs.Thm18.G1PkgTrace

/-!
# Node 47.2, the points of one piece

A piece of the first paper is launched in the chart `ch` of the state `c` and stopped at `min q ζ`; its driver agrees
with the strand of the state. `tip_mem`: the tip of the next state is a point of the piece. `mem_tips`: the points
of the piece are limits of tips after earlier rational times.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Exist.StagedLaw (stopDrv stopTime)
open IGBlueprint.Lib.N42_1Fin (Conf Reg)
open IGBlueprint.Lib.N40_1Fin (cut tip Inc)
open IGBlueprint.Lib.N42_3Fin (ratT)
open QuantumZipper (fwdMapInv)

variable {k : ℝ} {c : SwitchState} {ch : Chart} {f : HField} {e : (ℝ≥0 → ℝ) × ℝ≥0∞} {w : Word} {q : ℝ≥0} {θ : ℝ}
  {a : Stage}

/-- The stop of a piece. -/
def stp (q : ℝ≥0) (e : (ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ≥0∞ := min (q : ℝ≥0∞) e.2

/-- The points of a piece in the chart `ch`. -/
def pts (ch : Chart) (q : ℝ≥0) (e : (ℝ≥0 → ℝ) × ℝ≥0∞) : Set ℂ :=
  ch.tipSet (fun r : ℝ≥0 => e.1 (min (r : ℝ≥0∞) (min (q : ℝ≥0∞) e.2)).toNNReal) (min (q : ℝ≥0∞) e.2)

theorem mem_pts {z : ℂ} : z ∈ pts ch q e ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ min (q : ℝ≥0∞) e.2 ∧
    Tendsto (fun y : ℝ => ch.2.1 (fwdMapInv (stopDrv q e) t (y * Complex.I))) (𝓝[>] 0) (𝓝 z) := Iff.rfl

theorem le_stopTime {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ min (q : ℝ≥0∞) e.2) : (t : ℝ) ≤ stopTime q e := by
  have hne : min (q : ℝ≥0∞) e.2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have h1 : t ≤ (min (q : ℝ≥0∞) e.2).toNNReal := by rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
  exact_mod_cast h1

/-- The radial limits are the points of the strand. -/
theorem radial (hr : Reg w a) (hd : Drv e a (min (q : ℝ≥0∞) e.2))
    (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ min (q : ℝ≥0∞) e.2) :
    Tendsto (fun y : ℝ => fwdMapInv (stopDrv q e) t (y * Complex.I)) (𝓝[>] 0) (𝓝 (a.η t)) := by
  rw [hd.unzip hr hp (le_stopTime ht)]
  exact Theorem14.CounterflowRange.tendsto_radial_of_le hr.gen.1 hr.fr.1 hr.zero
    (ht.trans ((min_le_right _ _).trans hd.life.le))

theorem radial_H (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) (t : ℝ≥0) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, fwdMapInv (stopDrv q e) t (y * Complex.I) ∈ IGBlueprint.H := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine QuantumZipper.RS.fwdMapInv_mem_H hp.continuous_stoppedReal.1 hp.continuous_stoppedReal.2 t.coe_nonneg ?_
  show 0 < ((y : ℂ) * Complex.I).im
  simpa using hy

theorem eta_half (hr : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) : pt (a.η t) ∈ closure half :=
  N40_1Fin.pt_half hr ht

/-- **The tip of the next state is a point of the piece.** -/
theorem tip_mem (h : Cht k c ch f) (hr : Reg w (c.strand k θ)) (hq : 0 < q) (hl : (q : ℝ≥0∞) < e.2)
    (hH : (c.strand k θ).η q ∈ IGBlueprint.H) (hd : Drv e (c.strand k θ) (min (q : ℝ≥0∞) e.2))
    (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) :
    tip (cut c k (θ, fun _ _ => (q : ℝ≥0∞))) ∈ pt '' pts ch q e := by
  have h1 : ((q : ℝ≥0) : ℝ≥0∞) < (c.strand k θ).life := by rw [← hd.life]; exact hl
  refine ⟨ch.2.1 ((c.strand k θ).η q), mem_pts.2 ⟨q, by rw [min_eq_left hl.le], ?_⟩, ?_⟩
  · exact ((h.conf.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hH)).tendsto).comp
      (radial hr hd hp (by rw [min_eq_left hl.le]))
  · show _ = c.chart ((c.strand k θ).zipChart q (pt 0))
    rw [(N4_6PostPhys.zipChart_geom hr.gen hr.fr.1 hr.zero hq h1).2.2.2, h.map _ hH]

/-- The points of the piece are images of the points of the strand. -/
theorem of_pts (h : Cht k c ch f) (hi : Inc c) (hr : Reg w (c.strand k θ))
    (hd : Drv e (c.strand k θ) (min (q : ℝ≥0∞) e.2))
    (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) {z : ℂ} (hz : z ∈ pts ch q e) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ min (q : ℝ≥0∞) e.2 ∧ pt z = c.chart (pt ((c.strand k θ).η t)) := by
  obtain ⟨t, ht, hlim⟩ := mem_pts.1 hz
  refine ⟨t, ht, ?_⟩
  have hl : (t : ℝ≥0∞) ≤ (c.strand k θ).life := ht.trans ((min_le_right _ _).trans hd.life.le)
  have h1 : Tendsto (fun y : ℝ => pt (fwdMapInv (stopDrv q e) t (y * Complex.I))) (𝓝[>] 0)
      (𝓝[closure half] (pt ((c.strand k θ).η t))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp (radial hr hd hp ht), ?_⟩
    filter_upwards [radial_H hp t] with y hy
    exact subset_closure ⟨_, hy, rfl⟩
  have h2 := (hi.cont _ (eta_half hr hl)).tendsto.comp h1
  refine tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto z).comp hlim) (h2.congr' ?_)
  filter_upwards [radial_H hp t] with y hy
  exact h.map _ hy

/-- A piece which dies at once has only the current tip. -/
theorem of_pts_zero (h : Cht k c ch f) (hi : Inc c) (h0 : min (q : ℝ≥0∞) e.2 = 0)
    (hp : Theorem14.GW1P.PieceRegular e.1 (min (q : ℝ≥0∞) e.2)) {z : ℂ} (hz : z ∈ pts ch q e) : pt z = tip c := by
  obtain ⟨t, ht, hlim⟩ := mem_pts.1 hz
  have ht0 : t = 0 := by rw [h0] at ht; simpa using ht
  subst ht0
  have h3 : ∀ᶠ y : ℝ in 𝓝[>] 0, fwdMapInv (stopDrv q e) (0 : ℝ≥0) (y * Complex.I) = y * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h4 := QuantumZipper.Thm18Asm.G1Pkg.fwdMapInv_zero_time (W := stopDrv q e) hp.continuous_stoppedReal.1
      (w := y * Complex.I) (by simpa using hy)
    rw [NNReal.coe_zero, h4, show stopDrv q e 0 = 0 from hp.continuous_stoppedReal.2]
    simp
  have h5 : Tendsto (fun y : ℝ => ((y : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun y : ℝ => ((y : ℂ) * Complex.I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun y : ℝ => pt (fwdMapInv (stopDrv q e) (0 : ℝ≥0) (y * Complex.I))) (𝓝[>] 0)
      (𝓝[closure half] (pt 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp (h5.congr' ?_), ?_⟩
    · filter_upwards [h3] with y hy
      exact hy.symm
    · filter_upwards [radial_H hp 0] with y hy
      exact subset_closure ⟨_, hy, rfl⟩
  have h2 := (hi.cont (pt 0) (N14_1.mem_closure_half_of_im (by simp))).tendsto.comp h1
  refine tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto z).comp hlim) (h2.congr' ?_)
  filter_upwards [radial_H hp 0] with y hy
  exact h.map _ hy

theorem dense_ratT : Dense ratT := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  have hU' : IsOpen (Real.toNNReal ⁻¹' U) := hU.preimage continuous_real_toNNReal
  have h1 : ∃ y ∈ Real.toNNReal ⁻¹' U, 0 < y := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU' (x : ℝ) (by simpa using hx)
    refine ⟨x + ε / 2, hb ?_, by positivity⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  obtain ⟨y, hy, hy0⟩ := h1
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open (hU'.inter isOpen_Ioi) ⟨y, hy, hy0⟩
  exact ⟨(r : ℝ).toNNReal, hr.1, Real.toNNReal_pos.2 hr.2, r, Real.coe_toNNReal _ (le_of_lt hr.2)⟩

/-- **The points of the piece are limits of tips after earlier rational times.** -/
theorem mem_tips (hi : Inc c) (hu : c.runs k θ) (hr : Reg w (c.strand k θ)) {t : ℝ≥0} (ht : t ≤ q)
    (hl : (t : ℝ≥0∞) ≤ (c.strand k θ).life) :
    c.chart (pt ((c.strand k θ).η t)) ∈ closure (insert (tip c)
      {z | ∃ s ∈ ratT, s < q ∧ c.available k (θ, fun _ _ => (s : ℝ≥0∞)) ∧
        z = tip (cut c k (θ, fun _ _ => (s : ℝ≥0∞)))}) := by
  set a := c.strand k θ with ha
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with h0 | h0
  · refine subset_closure (Or.inl ?_)
    rw [← h0, hr.gen.1.1]
    rfl
  have hcl : ContinuousOn (fun s : ℝ≥0 => c.chart (pt (a.η s))) {s | (s : ℝ≥0∞) ≤ a.life} :=
    hi.cont.comp ((OnePoint.continuous_coe.comp hr.cont).continuousOn) fun s hs => eta_half hr hs
  set O : Set ℝ≥0 := {s | a.η s ∈ IGBlueprint.H ∧ (s : ℝ≥0∞) < a.life} ∩ Iio t with hO
  have hOo : IsOpen O := ((QuantumZipper.isOpen_H.preimage hr.cont).inter
    (isOpen_Iio.preimage ENNReal.continuous_coe)).inter isOpen_Iio
  have h1 : Iio t ⊆ closure O := by
    intro s hs
    have hs' : (s : ℝ≥0∞) < a.life := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) hl
    have h2 := N4_6LiftDense.mem_closure_interior_times hr.gen hr.fr.1 hr.zero hs'
    exact closure_mono (by rw [inter_comm]) (isOpen_Iio.inter_closure ⟨hs, h2⟩)
  have h2 : t ∈ closure (O ∩ ratT) := by
    have h3 : t ∈ closure (Iio t) := by rw [closure_Iio' (a := t) ⟨0, h0⟩]; exact self_mem_Iic
    have h4 := closure_minimal h1 isClosed_closure h3
    exact closure_minimal (dense_ratT.open_subset_closure_inter hOo) isClosed_closure h4
  have hsub : O ∩ ratT ⊆ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life} := fun s hs => hs.1.1.2.le
  have h5 := ((hcl t hl).mono hsub).mem_closure_image h2
  refine closure_mono ?_ h5
  rintro _ ⟨s, ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, rfl⟩
  refine Or.inr ⟨s, s4, lt_of_lt_of_le s3 ht, ⟨hu, ENNReal.coe_pos.2 s4.1, s2, by simpa using s1⟩, ?_⟩
  show _ = c.chart (a.zipChart s (pt 0))
  rw [(N4_6PostPhys.zipChart_geom hr.gen hr.fr.1 hr.zero s4.1 s2).2.2.2]

end IGBlueprint.Lib.N47_2FinTip
