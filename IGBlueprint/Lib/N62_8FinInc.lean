import IGBlueprint.Lib.N62_8FinArc
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Window

/-!
# Node 62.8: common incoming and outgoing pieces as changes of time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

variable {d : Receiver} {a b : Passage} {X : Curve} {U : Window} {s t u v : ℝ}

/-- The rim is a neighborhood, in the closed half-plane, of the points of its base. -/
theorem rim_nhds (h0 : 0 < d.radius) {x : ℝ} (hx : x ∈ d.base) :
    ∀ᶠ p in 𝓝 (realPt x), p ∈ closure half → p ∈ d.rim := by
  have h1 : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), ‖z - d.center‖ ≤ d.radius := by
    have hc : ContinuousAt (fun z : ℂ => ‖z - d.center‖) x := by fun_prop
    have hl : ‖(x : ℂ) - d.center‖ < d.radius := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact (hc.eventually (gt_mem_nhds hl)).mono fun _ h => h.le
  rw [realPt, pt, OnePoint.nhds_coe_eq, eventually_map]
  filter_upwards [h1] with z hz hzc
  refine mem_rim h0 ?_ hz
  have h2 : closure half ⊆ {p : Sph | p = pole ∨ ∃ w : ℂ, p = pt w ∧ 0 ≤ w.im} := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact Or.inr ⟨w, rfl, le_of_lt hw⟩
    · have : {p : Sph | p = pole ∨ ∃ w : ℂ, p = pt w ∧ 0 ≤ w.im}ᶜ = pt '' {w : ℂ | w.im < 0} := by
        ext p
        induction p using OnePoint.rec with
        | infty => simp [pole, pt]
        | coe w =>
          constructor
          · intro h
            refine ⟨w, lt_of_not_ge fun h' => h (Or.inr ⟨w, rfl, h'⟩), rfl⟩
          · rintro ⟨w', hw', he⟩ (h | ⟨w'', h, h'⟩)
            · exact OnePoint.coe_ne_infty _ h
            · have e1 := pt_inj he
              have e2 := pt_inj h
              subst e1; subst e2
              exact absurd hw' (not_lt.2 h')
      rw [← isOpen_compl_iff, this]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  rcases h2 hzc with h | ⟨w, h, h'⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · have e := pt_inj h
    subst e; exact h'

/-- Near a visit of the base a curve in the closed half-plane stays in the rim. -/
theorem near_rim (h0 : 0 < d.radius) (hX : X.trace ⊆ closure half) (ht : t ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ d.base) (he : X.run t = realPt x) : ∀ᶠ r in 𝓝 t, X.run r ∈ d.rim := by
  have h1 := (N17_2Window.continuous_run X).continuousAt (x := t)
  rw [ContinuousAt, he] at h1
  filter_upwards [h1.eventually (rim_nhds h0 hx), Ioo_mem_nhds ht.1 ht.2] with r hr hr'
  exact hr (hX ⟨r, ⟨hr'.1.le, hr'.2.le⟩, rfl⟩)

/-- The physical position of the curve. -/
def seen (d : Receiver) (X : Curve) (r : ℝ) : ℂ := value (d.F (X.run r))

theorem locArc_seen (h0 : 0 < d.radius) (hF : ContinuousOn d.F d.rim) (hi : InjOn d.F d.rim)
    (hm : MapsTo d.F d.rim (onSphere U)) (hX : X.trace ⊆ closure half) (hXi : InjOn X.run (Ico 0 1))
    (ht : t ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ d.base) (he : X.run t = realPt x) :
    LocArc (seen d X) t := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1
    ((near_rim h0 hX ht hx he).and (Ioo_mem_nhds ht.1 ht.2))
  have h2 : ∀ r ∈ Icc (t - ε / 2) (t + ε / 2), X.run r ∈ d.rim ∧ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  refine ⟨ε / 2, half_pos hε, value_cont hm hF (N17_2Window.continuous_run X).continuousOn
    fun r hr => (h2 r hr).1, fun p hp q hq hpq => ?_⟩
  have h3 : d.F (X.run p) = d.F (X.run q) := by
    rw [F_eq hm (h2 p hp).1, F_eq hm (h2 q hq).1]; exact congrArg pt hpq
  exact hXi (Ioo_subset_Ico_self (h2 p hp).2) (Ioo_subset_Ico_self (h2 q hq).2)
    (hi (h2 p hp).1 (h2 q hq).1 h3)

theorem map_part (hF : ContinuousOn d.F d.rim) (hm : MapsTo d.F d.rim (onSphere U))
    (hst : s ≤ t) (hr : ∀ r ∈ Icc s t, X.run r ∈ d.rim) : (X.part s t).map d.F = arc (seen d X) s t := by
  have h1 : ∀ q ∈ unitInterval, s + (t - s) * q ∈ Icc s t := fun q hq =>
    ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
  have h2 : Continuous fun q => X.run (s + (t - s) * q) := (N17_2Window.continuous_run X).comp (by fun_prop)
  exact map_arc hm hF h2.continuousOn fun q hq => hr _ (h1 q hq)

/-- **A common incoming piece as a change of time.** -/
theorem exists_incoming (h0 : 0 < d.radius) (hF : ContinuousOn d.F d.rim) (hi : InjOn d.F d.rim)
    (hm : MapsTo d.F d.rim (onSphere U)) (hX : X.trace ⊆ closure half) (hXi : InjOn X.run (Ico 0 1))
    (ht : t ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ d.base) (he : X.run t = realPt x) (hb : IsPath b)
    (hu : u ∈ b.I) (hv : v ∈ b.I) (hvu : v < u) (hs : s ∈ Ico 0 t) (hr : (X.part s t).trace ⊆ d.rim)
    (hc : (X.part s t).map d.F = b.piece v u) :
    ∃ s' ∈ Ico 0 t, ∃ σ, σ t = u ∧ Carried d X b s' t σ := by
  have h1 : ∀ r ∈ Icc s t, X.run r ∈ d.rim := fun r h => hr (by
    rw [N15_1.trace_part X hs.1 hs.2.le ht.2.le]; exact ⟨r, h, rfl⟩)
  have hI : Icc v u ⊆ b.I := hb.ord.out hv hu
  have ca : ContinuousOn (seen d X) (Icc s t) :=
    value_cont hm hF (N17_2Window.continuous_run X).continuousOn h1
  have cb := hb.cont.mono hI
  rw [map_part hF hm hs.2.le h1] at hc
  have e1 := arc_neg hs.2.le hvu.le ca cb hc
  have e0 : seen d X t = b.pos u := arc_finish hs.2.le hvu.le ca cb hc
  obtain ⟨u', hu', σ, s1, s2, s3⟩ := fol_of_arc (locArc_seen h0 hF hi hm hX hXi ht hx he).neg
    (locArc_of (hb.arc u hu)).neg (by simpa [neg] using e0) (neg_lt_neg hs.2) (neg_lt_neg hvu)
    (contOn_neg ca) (contOn_neg cb) e1
  have h2 : Fol (neg (seen d X)) (neg b.pos) (-t) (-(-u')) σ := by rw [neg_neg]; exact s3
  have h3 := fol_of_neg h2
  have h4 : -u' < t := by linarith [hu'.1]
  have h5 : s ≤ -u' := by linarith [hu'.2]
  refine ⟨-u', ⟨hs.1.trans h5, h4⟩, _, by simp [s1], h3.cont, h3.mono, fun r h => ?_⟩
  have h6 := h1 r ⟨h5.trans h.1, h.2⟩
  have h7 := h3.maps h
  refine ⟨h6, hI ⟨?_, ?_⟩, ?_⟩
  · refine le_trans ?_ h7.1
    simp only [neg_neg]; linarith
  · refine h7.2.trans ?_
    simp [s1]
  · rw [h3.pos r h]; exact F_eq hm h6

/-- **The frozen conclusion from a change of time after the visit.** -/
theorem out_of_carried (hF : ContinuousOn d.F d.rim) (hm : MapsTo d.F d.rim (onSphere U)) (hb : IsPath b)
    (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Ioo t 1) {σ : ℝ → ℝ} (h : Carried d X b t r σ) :
    σ r ∈ b.I ∧ σ t < σ r ∧ (X.part t r).trace ⊆ d.rim ∧ (X.part t r).map d.F = b.piece (σ t) (σ r) := by
  have h1 : ∀ q ∈ Icc t r, X.run q ∈ d.rim := fun q hq => (h.mem q hq).1
  have h2 := h.mem t ⟨le_rfl, hr.1.le⟩
  have h3 := h.mem r ⟨hr.1.le, le_rfl⟩
  refine ⟨h3.2.1, h.mono ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1, ?_, ?_⟩
  · rw [N15_1.trace_part X ht hr.1.le hr.2.le]
    rintro _ ⟨q, hq, rfl⟩; exact h1 q hq
  · rw [map_part hF hm hr.1.le h1]
    refine arc_of_fol hr.1 (value_cont hm hF (N17_2Window.continuous_run X).continuousOn h1)
      (hb.cont.mono (hb.ord.out h2.2.1 h3.2.1)) ⟨h.cont, h.mono, fun q hq => ?_⟩
    exact (congrArg value (h.mem q hq).2.2).symm

end IGBlueprint.Lib.N62_8Fin
