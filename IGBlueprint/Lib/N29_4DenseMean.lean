import IGBlueprint.Lib.N29_4ExteriorMoments
import IGBlueprint.Lib.N29_4DriverRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A continuous equality on dense cuts extends to an open time window. -/
theorem dense_eq_on_open {D S : Set ℝ≥0} (hD : IsOpen D) (hS : Dense S) {f g : ℝ≥0 → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D) (he : EqOn f g (D ∩ S)) : EqOn f g D := by
  intro t ht
  have hcl := hS.open_subset_closure_inter hD ht
  haveI : (𝓝[D ∩ S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto f (𝓝[D ∩ S] t) (𝓝 (f t)) := ((hf t ht).mono inter_subset_left).tendsto
  have h2 : Tendsto g (𝓝[D ∩ S] t) (𝓝 (g t)) := ((hg t ht).mono inter_subset_left).tendsto
  exact tendsto_nhds_unique h1 (h2.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv; exact (he hv).symm))

/-- Continuity of the dense-cut driver keeps it in the interval between
the two support edges at every cut. -/
theorem continuous_driver_between_edges {a : HalfPath} (ha : a.valid) {S : Set ℝ≥0} (hS : Dense S)
    {V : ℝ≥0 → ℝ} (hV : Continuous V) (h : ∀ t ∈ S, V t ∈ Icc (a.edge .left t) (a.edge .right t)) :
    ∀ t, V t ∈ Icc (a.edge .left t) (a.edge .right t) := by
  have h1 : IsClosed {t | a.edge .left t ≤ V t} := isClosed_le (edge_continuous ha .left) hV
  have h2 : IsClosed {t | V t ≤ a.edge .right t} := isClosed_le hV (edge_continuous ha .right)
  have hs : S ⊆ {t | a.edge .left t ≤ V t} ∩ {t | V t ≤ a.edge .right t} := h
  have he := closure_minimal hs (h1.inter h2)
  rw [hS.closure_eq] at he
  exact fun t => he (mem_univ t)

/-- On any bounded cut with a radius margin, the continuous surviving
high test equals the actual harmonic read of the continuous dense driver. -/
theorem dense_high_mean {a : HalfPath} (ha : a.valid) {q : ℝ} {w : Word} (hw : w.legal)
    (b e : ℝ) {S : Set ℝ≥0} (hS : Dense S) {V : ℝ≥0 → ℝ} (hV : Continuous V)
    {M : ℝ≥0 → HTest → ℝ}
    (hf : ∀ t ∈ S, a.formula q w b t (V t) e (M t))
    {R r : ℝ} (hR : 0 < R) (hr : 8*R+2 < r) {t : ℝ≥0}
    (ht : a.track t ⊆ ball 0 R)
    (hc : ContinuousOn (fun u => M u (highBump r (by linarith)))
      {u | (u : WithTop ℝ≥0) < a.lifetime (highBump r (by linarith)) (highBump r (by linarith))}) :
    M t (highBump r (by linarith)) = a.forceMean q w b t (V t) e (r*I)*GFF.bumpMass := by
  let φ := highBump r (by linarith)
  obtain ⟨T,htT,hT⟩ := prefix_in_ball_later ha ht
  have hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R :=
    fillH_subset_closedBall_zero (closure_minimal (hT.trans ball_subset_closedBall) isClosed_closedBall)
  have hsurv := (GFF.tsupport_bumpFun_subset zero_lt_one).trans
    (highBump_survives ha hR hK hr (t := T) le_rfl)
  have hl := (survives_iff_lifetime ha φ φ T).1 ⟨hsurv,hsurv⟩
  have hmc : ContinuousOn (fun u => M u φ) (Iio T) :=
    hc.mono fun u hu => (WithTop.coe_le_coe.2 (show u ≤ T from hu.le)).trans_lt hl
  have hfc := ((high_force_time_continuous ha q hw b e hV hR hK (show 8*R < r by linarith)).mul
    (continuousOn_const (c := GFF.bumpMass))).mono Iio_subset_Iic_self
  have he : EqOn (fun u => M u φ) (fun u => a.forceMean q w b u (V u) e (r*I)*GFF.bumpMass) (Iio T ∩ S) := by
    intro u hu
    have hB := highBump_survives ha hR hK hr hu.1.le
    simpa [φ,highBump] using formula_bump_read ha (hf u hu.2) zero_lt_one hB
  exact dense_eq_on_open isOpen_Iio hS hmc hfc he htT

end IGBlueprint.Lib.N29_4
