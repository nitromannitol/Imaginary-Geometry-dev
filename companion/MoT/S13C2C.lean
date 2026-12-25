import MoT.S13C2A
import MoT.S13C0A

/-!
# 13.C2: codes and pieces

`isPiece`: a code gives a piece. `exists_code`: a piece whose domain contains `z` has a code.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib.CurveBorel
open MoT.S05M2 (cpt Disky rmap)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S13C2

attribute [local instance] sphMetric sph_secondCountable

variable {V : Window} {A : Side → Curve} {z : ℂ} {q : Code}

/-! ### Times on the ray -/

/-- The time at the distance `x`. -/
def tm (x : ℝ) : unitInterval := projIcc 0 1 zero_le_one (x / (1 + x))

theorem tm_val {x : ℝ} (hx : 0 < x) : (tm x : ℝ) = x / (1 + x) ∧ 0 < (tm x : ℝ) ∧ (tm x : ℝ) < 1 := by
  have h1 : 0 < x / (1 + x) := by positivity
  have h2 : x / (1 + x) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have e : (tm x : ℝ) = x / (1 + x) := by rw [tm, projIcc_of_mem zero_le_one ⟨h1.le, h2.le⟩]
  exact ⟨e, e ▸ h1, e ▸ h2⟩

theorem tm_mono : StrictMonoOn tm (Ioi 0) := fun x hx y hy h => by
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  show (tm x : ℝ) < tm y
  rw [(tm_val hx).1, (tm_val hy).1, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem tm_cont : ContinuousOn tm (Ioi 0) :=
  continuous_projIcc.comp_continuousOn (continuousOn_id.div (by fun_prop) fun x hx => by
    have : 0 < x := hx
    show 1 + x ≠ 0
    positivity)

/-- The distance at a time. -/
theorem tm_surj {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    0 < (t : ℝ) / (1 - t) ∧ tm (t / (1 - t)) = t := by
  have h2 : 0 < 1 - (t : ℝ) := by linarith
  have h3 : 0 < (t : ℝ) / (1 - t) := div_pos h0 h2
  refine ⟨h3, Subtype.ext ?_⟩
  rw [(tm_val h3).1]
  field_simp
  ring

theorem rayPt_tm (s : Side) {x : ℝ} (hx : 0 < x) : rayPt s (tm x) = realPt (s.sign * x) := by
  obtain ⟨e, -, h⟩ := tm_val hx
  rw [rayPt, ite_eq_left h, e]
  congr 2
  field_simp
  ring

theorem rayPt_zero (s : Side) : rayPt s 0 = pt 0 := by simp [rayPt, realPt]

theorem rayPt_one (s : Side) : rayPt s 1 = pole := by simp [rayPt]

/-! ### From a code to a piece -/

theorem rep_run (c : Curve) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c.rep (projIcc 0 1 zero_le_one t) = c.run t := by
  rw [projIcc_of_mem zero_le_one ht]; exact (Lib.N17_2Chart.run_coe c ⟨t, ht⟩).symm

theorem IsCode.mem (h : IsCode V A z q) (s : Side) (t : unitInterval) : q.2.2.2 s t ∈ Icc (0 : ℝ) 1 :=
  ⟨(h.low s).trans ((h.mono s).monotone t.2.1), ((h.mono s).monotone t.2.2).trans (h.high s)⟩

theorem IsCode.map_ray (h : IsCode V A z q) (s : Side) (t : unitInterval) :
    q.map (rayPt s t) = (A s).run (q.2.2.2 s t) := by
  rw [q.map_eq (rayPt_mem s t), h.wall, rep_run _ (h.mem s t)]

theorem IsCode.map_pt (h : IsCode V A z q) {v : ℂ} (hv : v ∈ H) :
    q.map (pt v) = pt (rmap (gap V A) z (q.2.1 * mob q.1 v)) := by
  rw [q.map_eq (pt_mem_cl hv), h.chart v hv]

theorem IsCode.cont (_ : IsCode V A z q) : ContinuousOn q.map (closure half) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact q.2.2.1.continuous.congr fun x => (q.map_eq x.2).symm

/-- The chart in finite coordinates. -/
theorem IsCode.local_eq (h : IsCode V A z q) {v : ℂ} (hv : v ∈ H) :
    localCoord q.map v = rmap (gap V A) z (q.2.1 * mob q.1 v) := by
  show value (q.map (pt v)) = _
  rw [h.map_pt hv]; rfl

/-- The chart is a conformal map of the half-plane onto the component of `z`. -/
theorem IsCode.conf (h : IsCode V A z q) :
    IsConformalBijection (localCoord q.map) H (points (cpt (gap V A) z)) := by
  have hc := chart_conf h.disky h.base h.rot
  exact ⟨hc.1.congr fun v hv => h.local_eq hv, hc.2.congr fun v hv => (h.local_eq hv).symm⟩

/-- **A code gives a piece.** -/
theorem IsCode.isPiece (h : IsCode V A z q) : IsPiece (onSphere V) A (q.piece V A z) := by
  have hz := h.disky.1
  have hc := h.conf
  have hloc : ∀ v ∈ H, q.map (pt v) = pt (localCoord q.map v) := fun v hv => by rw [h.map_pt hv, h.local_eq hv]
  have hH : IsConnected H := (Convex.isConnected (convex_halfSpace_im_gt 0) ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; norm_num⟩)
  refine ⟨⟨pt z, ⟨⟨z, hz.1, rfl⟩, hz.2⟩, comp_sphere V A z⟩, fun s => ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, h.cont⟩, ?_, ?_⟩, ?_⟩⟩
  · exact ⟨Lib.N34_4.OfChordMeas.isOpen_half, hH.image _ OnePoint.continuous_coe.continuousOn⟩
  · exact ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (cpt (gap V A) z).isOpen,
      h.disky.conn.image _ OnePoint.continuous_coe.continuousOn⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hc.2.mapsTo hv, (hloc v hv).symm⟩
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ e
      have e' : pt (localCoord q.map v) = pt (localCoord q.map v') := (hloc v hv).symm.trans (e.trans (hloc v' hv'))
      exact congrArg pt (hc.2.injOn hv hv' (OnePoint.coe_injective e'))
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hc.2.surjOn hy
      exact ⟨pt v, ⟨v, hv, rfl⟩, hloc v hv⟩
  · exact h.cont.mono subset_closure
  · intro v hv _
    exact hc.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (S13C0.pt_mem.1 hv))
  · exact (congrArg q.map (rayPt_zero s)).symm.trans (h.map_ray s 0)
  · exact (congrArg q.map (rayPt_one s)).symm.trans (h.map_ray s 1)
  · refine ⟨h.low s, h.mono s (by simp), h.high s, (q.2.2.2 s).continuous.comp_continuousOn tm_cont,
      fun x hx y hy hxy => h.mono s (tm_mono hx hy hxy), ?_, fun x hx => ?_⟩
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨-, h1, h2⟩ := tm_val hx
        exact ⟨h.mono s h1, h.mono s h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨t, ht⟩ : y ∈ range (q.2.2.2 s) :=
          mem_range_of_exists_le_of_exists_ge (q.2.2.2 s).continuous ⟨0, h1.le⟩ ⟨1, h2.le⟩
        subst ht
        obtain ⟨h3, h4⟩ := tm_surj (t := t) ((h.mono s).lt_iff_lt.1 h1) ((h.mono s).lt_iff_lt.1 h2)
        exact ⟨_, h3, congrArg (q.2.2.2 s) h4⟩
    · rw [← rayPt_tm s hx]; exact h.map_ray s (tm x)

end MoT.S13C2
