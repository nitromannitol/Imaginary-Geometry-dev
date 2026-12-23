import IGBlueprint.Lib.N79_1RulGroInj
import IGBlueprint.Lib.N79_1RulGroLog
import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N79_1RulLevTrn
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N49_1FinTot

/-!
# Node 79.1, `GrowStep`: the field of the cut read on the ring

`ringField`: the field of the cut, without its mean, read on the round ring by the map of the cut. It is a free field with zero mean. The field
which is read in a disk of the held line is the ring field in the chart `zeta`, plus `corr` (`read_disk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Gro

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (E)
open IGBlueprint.Lib.N79_2 (ringSet isOpen_ringSet plane_chart)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {a : ℂ → ℝ}

/-- The round ring. -/
def ringW (I : AnnularCut) : Window := ⟨ringSet I.modulus, isOpen_ringSet _⟩

theorem ringW_sub (I : AnnularCut) : points (ringW I) ⊆ ball 0 1 := fun _ hz => mem_ball_zero_iff.2 hz.2

theorem ring_green (hI : I.marked) : Greenian (ringW I) := by
  refine ⟨?_, LQGMetric.zbAdmissible_of_isBounded (isBounded_ball.subset (ringW_sub I))⟩
  have hm := hI.2.2.2.1
  refine ⟨((Real.exp (-I.modulus / 2) : ℝ) : ℂ), ?_⟩
  have e : ‖((Real.exp (-I.modulus / 2) : ℝ) : ℂ)‖ = Real.exp (-I.modulus / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  show Real.exp (-I.modulus) < ‖_‖ ∧ ‖_‖ < 1
  rw [e]
  exact ⟨Real.exp_lt_exp.2 (by linarith), by simpa using Real.exp_lt_exp.2 (show -I.modulus / 2 < 0 by linarith)⟩

theorem ring_map (hI : I.marked) : IsConformalBijection (localCoord I.map) (points (ringW I)) (points I.window) := by
  have hp : pole ∉ I.region := fun h => N78_Member.pole_notMem_region I hI h.1
  have hF := hI.2.2.2.2.1
  obtain ⟨-, h2, h3, h4⟩ := plane_chart (isOpen_ringSet I.modulus) hF hp
  have hw : points I.window = pt ⁻¹' I.region := by
    rw [N79_1PosSta.points_window hI, (N79_1PosSta.map_facts hI).2.2]
  refine ⟨h3, fun z hz => ?_, h4, fun y hy => ?_⟩
  · rw [hw]
    show pt (localCoord I.map z) ∈ I.region
    rw [h2 z hz]
    exact hF.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  · rw [hw] at hy
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hF.1.2.2.1.surjOn hy
    refine ⟨z, hz, OnePoint.coe_injective ?_⟩
    show pt (localCoord I.map z) = pt y
    rw [h2 z hz, he]

/-- The field of the cut without its mean, on the ring. -/
def ringField (p : PairParameters) (I : AnnularCut) : Fld I.window → Fld (ringW I) :=
  pullAdd (ringW I) (localCoord I.map) fun z => -I.physicalMean p (localCoord I.map z)

theorem mean_cont (p : PairParameters) (hI : I.marked) : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
  ((N79_1PosSta.harmonic_mean p hI) z hz).1.continuousAt.continuousWithinAt

theorem ring_cont (p : PairParameters) (hI : I.marked) : ContinuousOn (fun z => -I.physicalMean p (localCoord I.map z)) (points (ringW I)) :=
  ((mean_cont p hI).comp (ring_map hI).1.continuousOn (ring_map hI).2.mapsTo).neg

theorem ring_meas (p : PairParameters) (hI : I.marked) : Measurable (ringField p I) := N9_5Fin.meas_pull (ring_map hI) (ring_cont p hI)

theorem ring_law (p : PairParameters) (hI : I.marked) : (I.gaussian p).map (ringField p I) = gffLaw (ringW I) fun _ => 0 := by
  refine (N9_5Fin.pull_law (N79_1PosSta.greenian_window hI).2 (ring_green hI).2 (ring_map hI) (mean_cont p hI) (ring_cont p hI)).trans ?_
  congr 1
  funext z
  exact add_neg_cancel _

/-! ### The chart of a disk -/

/-- The chart of the disk, followed by the exponential. -/
def zeta (I : AnnularCut) (D : Chamber) (z : ℂ) : ℂ := Complex.exp (localCoord D.chart z - (I.modulus : ℂ))

/-- What is added to the ring field. -/
def corr (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (a : ℂ → ℝ) (z : ℂ) : ℝ :=
  I.regularMean p (localCoord D.chart z) + -(γ p) * (localCoord D.chart z).im + -(chi p.q) * a z + lift p second

theorem zeta_diff (hD : D ∈ I.disks A second) : DifferentiableOn ℂ (zeta I D) H := ((disk_map hD).1.sub_const _).cexp

theorem zeta_maps (hD : D ∈ I.disks A second) : MapsTo (zeta I D) H (points (ringW I)) := fun _ hz =>
  N79_2.exp_mem_ringSet ((disk_map hD).2 hz)

theorem disk_inj (hD : D ∈ I.disks A second) : InjOn (localCoord D.chart) H := by
  intro z hz w hw h
  have hc := (chart_strip hD.2.1).1.1.1
  have hv : ∀ u ∈ H, pt (localCoord D.chart u) = D.chart (pt u) := fun u hu => by
    have h1 : D.chart (pt u) ∈ D.U := hc.2.2.1.mapsTo ⟨u, hu, rfl⟩
    obtain ⟨y, -, h2⟩ := hD.1
    rw [h2] at h1
    obtain ⟨v, -, h3⟩ := (connectedComponentIn_subset _ _ h1).1
    show pt (value (D.chart (pt u))) = _
    rw [← h3]; rfl
  exact OnePoint.coe_injective (hc.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ((hv z hz).symm.trans ((congrArg pt h).trans (hv w hw))))

theorem corr_harm (hI : I.marked) (hD : D ∈ I.disks A second) (ha : Lift H (localCoord D.chart) a) : Harmonic H (corr p I second D a) := by
  have hF := (disk_map hD).1
  have h1 : Harmonic H fun z => I.regularMean p (localCoord D.chart z) := fun z hz =>
    N4_1.harmonicAt_comp ((N79_1PosSta.mean_spec p hI).1 _ ((disk_map hD).2 hz)) (hF.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
  have h2 : Harmonic H fun z => (localCoord D.chart z).im := fun z hz => (hF.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)).harmonicAt_im
  have h3 : Harmonic H a := N43_3Fin.Rst.lift_harm hF ha
  exact ((h1.add (InteractingSLE.Impl.harmonicOnNhd_const_mul _ h2)).add (InteractingSLE.Impl.harmonicOnNhd_const_mul _ h3)).add
    fun z _ => InnerProductSpace.harmonicAt_const _

theorem corr_cont (hI : I.marked) (hD : D ∈ I.disks A second) (ha : Lift H (localCoord D.chart) a) :
    ContinuousOn (corr p I second D a) H := fun z hz => (corr_harm hI hD ha z hz).1.continuousAt.continuousWithinAt

theorem zeta_inj (hi : InjOn (fun z => localCoord (I.logPoint ∘ value) (localCoord D.chart z)) H) : InjOn (zeta I D) H :=
  fun _ hz _ hw h => hi hz hw (congrArg (localCoord I.map) h)

/-- **The field read in a disk is the ring field in the chart `zeta`, plus `corr`.** -/
theorem read_disk (hI : I.marked) (hD : D ∈ I.disks A second) (ha : Lift H (localCoord D.chart) a) (hi : InjOn (zeta I D) H)
    (h : Fld I.window) : pullAdd hWin (zeta I D) (corr p I second D a) (ringField p I h) = readDisk p I second D a h := by
  have hc := ring_map hI
  refine (N4_6FieldCompose.pullAdd_comp (W := hWin) hc.1 hc.2.injOn hc.2.mapsTo (ring_cont p hI) (zeta_diff hD) hi (zeta_maps hD)
    (corr_cont hI hD ha) h).trans ?_
  refine N79_1PosSta.pull_congr (fun z _ => rfl) (fun z hz => ?_) h
  have h1 := N79_1PosSta.read_mean p hI ((disk_map hD).2 hz)
  have h2 : localCoord I.map (zeta I D z) = localCoord (I.logPoint ∘ value) (localCoord D.chart z) := rfl
  show -I.physicalMean p (localCoord I.map (zeta I D z)) + corr p I second D a z = _
  unfold corr lift
  rw [h2]
  linarith

end IGBlueprint.Lib.N79_1Rul.Gro
