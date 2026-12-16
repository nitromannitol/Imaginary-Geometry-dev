import IGBlueprint.Lib.N9_8D

/-!
# Node 9.8: the incident domain does not depend on the witness; null measurable assignment events

* `dom_unique`: two witnesses of `ispec c x` have the same domain. The point `x` is off the trace,
  so a half-disk `ball x r ∩ H` avoids the trace; it is preconnected and lies in the closure side
  of both domains, hence in both components (`halfDisk_sub_dom`).
* `same_of_const_ae`, `part2'`: the second part of 9.8 needs the assignment event only up to a
  null set (`NullMeasurableSet`), not its measurability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_8

open IGBlueprint IGBlueprint.Lib.N9_5

/-! ### The incident domain is determined by `c` and `x` -/

theorem mem_closure_dom_of {c : Curve} {x : ℝ} {p : Pocket} (hp : ispec c x p) :
    realPt x ∈ closure (onSphere p.dom) := by
  obtain ⟨r, ⟨u, -, rfl⟩, hr⟩ := hp.2.1
  rw [← image_half hp.1, ← hr]
  exact hp.1.2.2.2.2.1.1.1.2.image_closure
    (mem_image_of_mem _ (realPt_mem_closure_half u))

theorem mem_closure_points {c : Curve} {x : ℝ} {p : Pocket} (hp : ispec c x p) :
    (x : ℂ) ∈ closure (points p.dom) := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  rw [hind.closure_eq_preimage_closure_image]
  exact mem_closure_dom_of hp

theorem isClosed_finiteTrace (c : Curve) : IsClosed c.finiteTrace :=
  (isClosed_trace c).preimage OnePoint.continuous_coe

theorem not_mem_finiteTrace {c : Curve} {x : ℝ} {p : Pocket} (hp : ispec c x p) :
    (x : ℂ) ∉ c.finiteTrace := fun h =>
  Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 hp.2.1 h

theorem exists_ball {c : Curve} {x : ℝ} {p : Pocket} (hp : ispec c x p) :
    ∃ r > 0, Metric.ball (x : ℂ) r ⊆ c.finiteTraceᶜ :=
  Metric.isOpen_iff.1 (isClosed_finiteTrace c).isOpen_compl _ (not_mem_finiteTrace hp)

theorem isPreconnected_halfDisk (z : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball z r ∩ IGBlueprint.H) :=
  ((convex_ball z r).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- A half-disk at `x` off the trace lies in every incident domain at `x`. -/
theorem halfDisk_sub_dom {c : Curve} {x : ℝ} {p : Pocket} (hp : ispec c x p) {r : ℝ}
    (hr0 : 0 < r) (hr : Metric.ball (x : ℂ) r ⊆ c.finiteTraceᶜ) :
    Metric.ball (x : ℂ) r ∩ IGBlueprint.H ⊆ points p.dom := by
  obtain ⟨z0, -, hz0⟩ := hp.1.2.2.2.1
  obtain ⟨u, hu, hux⟩ := Metric.mem_closure_iff.1 (mem_closure_points hp) r hr0
  have huA := dom_subset hp.1 hu
  have huS : u ∈ Metric.ball (x : ℂ) r ∩ IGBlueprint.H := by
    refine ⟨?_, huA.1⟩
    rw [Metric.mem_ball, dist_comm]
    exact hux
  have hSA : Metric.ball (x : ℂ) r ∩ IGBlueprint.H ⊆ IGBlueprint.H \ c.finiteTrace :=
    fun w hw => ⟨hw.2, hr hw.1⟩
  have h1 := (isPreconnected_halfDisk (x : ℂ) r).subset_connectedComponentIn huS hSA
  rw [hz0] at hu ⊢
  rwa [connectedComponentIn_eq hu]

/-- **The incident domain does not depend on the witness.** -/
theorem dom_unique {c : Curve} {x : ℝ} {p q : Pocket} (hp : ispec c x p) (hq : ispec c x q) :
    points p.dom = points q.dom := by
  obtain ⟨r, hr0, hr⟩ := exists_ball hp
  have hw : (x : ℂ) + (r / 2 : ℝ) * Complex.I ∈ Metric.ball (x : ℂ) r ∩ IGBlueprint.H := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      exact half_lt_self hr0
    · show (0 : ℝ) < ((x : ℂ) + (r / 2 : ℝ) * Complex.I).im
      simp [half_pos hr0, hr0]
  have hwp := halfDisk_sub_dom hp hr0 hr hw
  have hwq := halfDisk_sub_dom hq hr0 hr hw
  obtain ⟨a, -, ha⟩ := hp.1.2.2.2.1
  obtain ⟨b, -, hb⟩ := hq.1.2.2.2.1
  rw [ha] at hwp ⊢
  rw [hb] at hwq ⊢
  rw [connectedComponentIn_eq hwp, connectedComponentIn_eq hwq]

/-- The incident domain at `x` equals the domain of any witness. -/
theorem incident_dom {c : Curve} {x : ℝ} {p : Pocket} (hp : ispec c x p) :
    points (incident c x).dom = points p.dom :=
  dom_unique (incident_spec ⟨p, hp⟩) hp

/-! ### Null measurable assignment events -/

theorem same_of_const_ae {X : Type} [MeasurableSpace X] {μ ν : Measure X} {r : X → ℝ}
    {A : Set X} (hA : NullMeasurableSet A ν) {C : ℝ} (hC : 0 < C)
    (hr : ∀ᵐ c ∂ν, c ∈ A → r c = C) (hμ : μ = weight ν r) :
    (0 < μ A ↔ 0 < ν A) ∧ (0 < μ A → normalize (μ.restrict A) = normalize (ν.restrict A)) := by
  set B := toMeasurable ν A with hBdef
  have hAB : A =ᵐ[ν] B := hA.toMeasurable_ae_eq.symm
  have hB' := same_of_const (measurableSet_toMeasurable ν A) hC
    (by
      filter_upwards [hr, hAB.mem_iff] with c h1 h2 hcB
      exact h1 (h2.2 hcB)) hμ
  have hac : μ ≪ ν := by
    rw [hμ]
    exact withDensity_absolutelyContinuous _ _
  have hAB' : A =ᵐ[μ] B := hac.ae_eq hAB
  rw [measure_congr hAB', measure_congr hAB, Measure.restrict_congr_set hAB',
    Measure.restrict_congr_set hAB]
  exact hB'

/-- **Second part of 9.8** with a null measurable assignment event. -/
theorem part2' {k : ℝ} (hk : flowing k) {n : ℕ} (f : Fin n → Test strip) (s : Fin n → Side)
    {μ ν : Measure Curve}
    (hμ : μ = weight ν (fun c => Real.exp (against
      (fun z => fd k (lp k) (lp k) c z - 2 * vMean (lp k) (lp k) z) ⇑(∑ i, f i : Test strip))))
    (hA : NullMeasurableSet (asg f s) ν)
    (hd : ∀ᵐ c ∂ν, Disjoint (sSide c .left) (sSide c .right)) :
    (0 < μ (asg f s) ↔ 0 < ν (asg f s)) ∧
      (0 < μ (asg f s) → normalize (μ.restrict (asg f s)) = normalize (ν.restrict (asg f s))) := by
  refine same_of_const_ae hA (Real.exp_pos ((∑ i, 2 * (s i).sign * lp k * ∫ z, f i z) -
    ∫ z, 2 * vMean (lp k) (lp k) z * (∑ i, f i) z)) ?_ hμ
  filter_upwards [hd] with c hc hcA
  have h1 := against_fd_asg (k := k) f s hcA hc
  unfold against at h1
  have e : against (fun z => fd k (lp k) (lp k) c z - 2 * vMean (lp k) (lp k) z)
      ⇑(∑ i, f i : Test strip) =
      (∑ i, 2 * (s i).sign * lp k * ∫ z, f i z) -
        ∫ z, 2 * vMean (lp k) (lp k) z * (∑ i, f i) z := by
    unfold against
    rw [← h1, ← integral_sub (integrable_fd hk c _) (integrable_vm _ _)]
    congr 1
    funext z
    ring
  show Real.exp _ = _
  rw [e]

end IGBlueprint.Lib.N9_8
