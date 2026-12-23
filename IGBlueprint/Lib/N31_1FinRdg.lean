import IGBlueprint.Lib.N31_1FinRec
import IGBlueprint.Lib.N31_1FinN2Stm
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N29_1MoveField
import IGBlueprint.Lib.N26_1FinMain

/-!
# Node 31.1: the reading of the lifted field in a window

`wrd e y`: the reading of a field outside the past in the window at the point `y` of the cover, `y₀ = Re y`, `a = Im y`.
`wrd_disc`: for the field of a disc field `D` it is the reading of `D` in the chart `wch y` with the correction `wL e y`.
`wrd_lft`: for the lifted field it is the reading of the plane field with the argument moved by `2 π n - θ`.
`wrd_ac`: its law is absolutely continuous with respect to the half-plane field with the constant boundary value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd good)
open IGBlueprint.Lib.N21_2Fin (planeField jd ji jm contOn_chartTerm)

/-- The outside of the past. -/
def ow (e : PlaneRay) : Window := win (e.exterior 0)

/-- The reading of a field outside the past. -/
def wrd (k : ℝ) (e : PlaneRay) (y : ℂ) {U : Window} (g : Fld U) : Fld (hCap 2) :=
  coordField (hCap 2) (wf e y.re y.im) (wa e y.re y.im) (chi k) g

/-- The correction of the reading of a disc field. -/
def wL (k : ℝ) (e : PlaneRay) (y v : ℂ) : ℝ :=
  e.chartTerm (sd k) 0 (wf e y.re y.im v) - chi k * wa e y.re y.im v

/-- The harmonic mean of the disc field. -/
def wM (k : ℝ) (e : PlaneRay) : ℂ → ℝ := (e.lifted (sd k).ρ 0).harmonic (sd k).q (sd k).C

variable {k Λ : ℝ} {d : Side} {e : PlaneRay} {y : ℂ}

theorem hd24 : halfDisk 2 ⊆ halfDisk 4 := fun _ hv => ⟨hv.1, ball_subset_ball (by norm_num) hv.2⟩

theorem points_ow (hg : e.generated) : points (ow e) = e.exterior 0 := (N21_2Fin.isOpen_exterior hg 0).interior_eq

theorem coord_wch (h : Win0 Λ d e y.re y.im) {v : ℂ} (hv : v ∈ halfDisk 4) :
    e.jCoord 0 (wf e y.re y.im v) = wch y v := (h.ext hv).2

theorem wL_cont (h : Win0 Λ d e y.re y.im) : ContinuousOn (wL k e y) (halfDisk 4) := by
  have h1 := contOn_chartTerm h.fine.gen (sd k) (s := 0) (W := ow e) (points_ow h.fine.gen).subset
  rw [points_ow h.fine.gen] at h1
  exact (h1.comp h.diff.continuousOn fun v hv => (h.ext hv).1).sub (continuousOn_const.mul h.lift.1)

/-- The total mean in the window. -/
theorem wL_mean (h : Win0 Λ d e y.re y.im) {v : ℂ} (hv : v ∈ halfDisk 4) :
    wM k e (wch y v) + wL k e y v = e.extMean (sd k) 0 (wf e y.re y.im v) - chi k * wa e y.re y.im v := by
  rw [← coord_wch h hv]
  unfold wM wL PlaneRay.extMean
  ring

/-- **The reading of the field of a disc field.** -/
theorem wrd_disc (h : Win0 Λ d e y.re y.im) {W : Window} (hW : points W ⊆ e.exterior 0)
    (hm : MapsTo (wf e y.re y.im) (halfDisk 4) (points W)) (D : DiskField) :
    wrd k e y (planeField W e (sd k) 0 D) = pullAdd (hCap 2) (wch y) (wL k e y) D := by
  have hg := h.fine.gen
  have hc : points (hCap 2) ⊆ halfDisk 4 := (N27_1Q3.points_hCap 2).subset.trans hd24
  refine (N4_6FieldCompose.pullAdd_comp (jd hg hW) (ji hg hW) (jm hg hW) (contOn_chartTerm hg (sd k) hW)
    (h.diff.mono hc) (h.inj.mono hc) (hm.mono_left hc) (continuousOn_const.mul (h.lift.1.mono hc)) D).trans ?_
  refine N14_1.pullAdd_congrOn (fun v hv => coord_wch h (hc hv)) (fun v hv => ?_) D
  show e.chartTerm (sd k) 0 (wf e y.re y.im v) + -chi k * wa e y.re y.im v = wL k e y v
  unfold wL; ring

/-- **The reading of the lifted field.** -/
theorem wrd_lft (hk : flowing k) (h : Win0 Λ d e y.re y.im) (θ : ℝ) (n : ℤ) (H : PlaneField) :
    wrd k e y (restrictField (ow e) (lft k θ n H)) =
      coordField (hCap 2) (wf e y.re y.im) (fun v => (wa e y.re y.im v + n * (2 * π)) - θ) (chi k) H := by
  have hc : points (hCap 2) ⊆ halfDisk 4 := (N27_1Q3.points_hCap 2).subset.trans hd24
  have hb := h.lift.1.mono hc
  have hm : MapsTo (wf e y.re y.im) (points (hCap 2)) (points (ow e)) := fun v hv => by
    rw [points_ow h.fine.gen]; exact (h.ext (hc hv)).1
  unfold wrd
  rw [N27_1Fin.coord_cut le_top (chi k) (h.diff.mono hc) (h.inj.mono hc) hm hb]
  unfold lft
  rw [N29_1.moveField_plane_zero, N21_2Fin.shift_shift]
  have hr : (sd k).r = 2 * π * chi k := N26_1Fin.flow_r k hk
  have hs : (sd k).σ = chi k := rfl
  refine (N21_2Fin.pullAdd_shift (U := ⊤) (h.diff.mono hc) (h.inj.mono hc) (fun _ _ => trivial)
    (g := fun v => -chi k * ((wa e y.re y.im v + n * (2 * π)) - θ)) (g' := fun v => -chi k * wa e y.re y.im v)
    (continuousOn_const.mul ((hb.add continuousOn_const).sub continuousOn_const)) _
    (θ * (sd k).σ + -(n : ℝ) * (sd k).r) (fun v _ => ?_) H).trans ?_
  · rw [hr, hs]; ring
  · rw [sub_self, N21_2Fin.shift_zero]
    rfl

theorem measurable_wrd (h : Win0 Λ d e y.re y.im) {W : Window} (hm : MapsTo (wf e y.re y.im) (halfDisk 4) (points W)) :
    Measurable (wrd k e y : Fld W → Fld (hCap 2)) := by
  have hc : points (hCap 2) ⊆ halfDisk 4 := (N27_1Q3.points_hCap 2).subset.trans hd24
  exact N27_1Fin.coord_meas (chi k) (h.diff.mono hc) (h.inj.mono hc) (hm.mono_left hc) (h.lift.1.mono hc)

/-- **The law of the reading of the disc field.** The hypothesis `hfl` is the law of the field outside the past. -/
theorem wrd_ac (h : Win0 Λ d e y.re y.im) {c : ℝ} (hadm : LQGMetric.ZBAdmissible (ow e))
    (hfl : (gffLaw dWin (wM k e)).map (planeField (ow e) e (sd k) 0) = gffLaw (ow e) (e.extMean (sd k) 0))
    (hc : ∀ v ∈ halfDisk 4, |e.extMean (sd k) 0 (wf e y.re y.im v) - chi k * wa e y.re y.im v - c| ≤ v.im) :
    (gffLaw dWin (wM k e)).map (pullAdd (hCap 2) (wch y) (wL k e y)) ≪
      (gffLaw hWin fun _ => c).map (restrictField (hCap 2)) := by
  have hg := h.fine.gen
  have hWe : points (ow e) ⊆ e.exterior 0 := (points_ow hg).subset
  have hm : MapsTo (wf e y.re y.im) (halfDisk 4) (points (ow e)) := fun v hv => by
    rw [points_ow hg]; exact (h.ext hv).1
  have hhar : Harmonic (points (ow e)) (e.extMean (sd k) 0) := fun z hz =>
    N21_2Fin.extMean_harmonic hg (sd k) 0 z (hWe hz)
  have h1 := N27_1Q3.bank_ac hadm hhar (h.chart hWe hm) h.lift (σ := chi k) (c := c) (fun x _ => ?_)
    (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 4 by norm_num)
  · rw [← hfl] at h1
    have hmp : Measurable (planeField (ow e) e (sd k) 0 : DiskField → Fld (ow e)) :=
      N27_1Q8.meas_pull (jd hg hWe) (ji hg hWe) (jm hg hWe) (contOn_chartTerm hg (sd k) hWe)
    have h2 := Measure.map_map (μ := gffLaw dWin (wM k e)) (measurable_wrd (k := k) h hm) hmp
    have h3 : (wrd k e y : Fld (ow e) → Fld (hCap 2)) ∘ planeField (ow e) e (sd k) 0 =
        pullAdd (hCap 2) (wch y) (wL k e y) := funext fun D => wrd_disc h hWe hm D
    rw [h3] at h2
    rw [← h2]
    exact h1
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (g := fun v : ℂ => v.im) ?_)
    · filter_upwards [self_mem_nhdsWithin] with v hv using hc v hv
    · have := (Complex.continuous_im.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := halfDisk 4))
      rwa [Complex.ofReal_im] at this

end IGBlueprint.Lib.N31_1Fin
