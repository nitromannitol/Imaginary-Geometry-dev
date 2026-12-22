import IGBlueprint.Lib.N40_2RepWord
import IGBlueprint.Lib.N29_1CutExteriorStep
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N27_5FinHRTip
import IGBlueprint.Lib.N29_12FinLoc
import IGBlueprint.Lib.N22_1FinCongr

/-!
# Node 40.2, repaired form: the field in the exterior chart along a continued ray

`cut_rechart`: if the plane field in the chart at the time `s` is a disk field `b` away from the centre, then the plane
field in the chart at the time `s+t` is the rechart of `b` by the radial path after `s`. `Fills g`: the cutoffs at the
centre converge to `g`; then `fillPoint` returns `g`. `inDisk_eq`: the field `inDisk` of the author at a later time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N29_1 (cutExteriorField cutCorrection)

variable {e : PlaneRay} {p : Seed} {s : ℝ}

theorem punctured_le : punctured ≤ dWin := interior_mono sdiff_subset

theorem cut_rechart (he : e.generated) (p : Seed) (s : ℝ) (t : ℝ≥0) (H : PlaneField) {b : DiskField}
    (hb : cutExteriorField p e s H = restrictField punctured b) {d : Radial}
    (hd : ∀ u, cis (d.W u) = cis ((e.inward s).W u)) :
    cutExteriorField p e (s + t) H = restrictField punctured (d.rechart p.a p.σ p.b t b) := by
  have hg := N20_0.radial_geometry_of_cis hd
  have hinv : d.inv t = (e.inward s).inv t := congrFun hg.2.2.1 t
  have hWs := N21_2Fin.contOn_inward he s t
  have hD : points dWin = D := N21_1Pair.points_diskWin
  obtain ⟨hGd, hGi, hGm⟩ := N29_1.radialInv_punctured hWs
  have hc := N21_2Fin.contOn_corr he p s t
  have hP : points punctured ⊆ D := by rw [PlaneTurn.points_punctured]; exact sdiff_subset
  have h1 := N29_1.cutExteriorField_step he p s t H
  simp only at h1
  rw [h1, hb]
  have h2 : d.rechart p.a p.σ p.b t b = pullAdd dWin ((e.inward s).inv t) (N21_2Fin.corr p (e.inward s) t) b := by
    unfold Radial.rechart N21_2Fin.corr
    rw [hinv]
  rw [h2, N27_5FinHR.restrict_pull punctured_le (by rw [hD]; exact radialInv_differentiableOn hWs)
    (by rw [hD]; exact RadGen.injOn_radialInv hWs)
    (by rw [hD]; exact fun w hw => IGBlueprint.Lib.RadSew.radialDomain_subset_D ((RadGen.bijOn_radialInv hWs).mapsTo hw))
    (by rw [hD]; exact hc)]
  have hk : EqOn (fun z => cutCorrection p e (s + t) z - cutCorrection p e s (radialInv (e.inward s).W t z))
      (N21_2Fin.corr p (e.inward s) t) (points punctured) := by
    intro w hw
    rw [PlaneTurn.points_punctured] at hw
    have hf := N21_2Fin.rd he (s + t)
    have hz : localCoord (e.inv (s + t)) w ∈ e.exterior (s + t) := by
      rw [← N21_3.exterior_eq hf]; exact ⟨w, hw, rfl⟩
    have h3 := N21_2Fin.chartTerm_step he p s t hz
    have h4 : e.jCoord (s + t) (localCoord (e.inv (s + t)) w) = w := N21_3.jCoord_chart hf hw
    have h5 : localCoord (e.inv (s + t)) w = localCoord (e.inv s) ((e.inward s).inv t w) :=
      N21_2Fin.chart_step he s t hw
    rw [h4] at h3
    show -e.chartTerm p (s + t) (localCoord (e.inv (s + t)) w) -
      -e.chartTerm p s (localCoord (e.inv s) ((e.inward s).inv t w)) = _
    rw [← h5]; linarith
  rw [N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) hk]
  exact N25_6Fin.pullAdd_restr hGd hGi hGm punctured_le (hc.mono hP) b

/-- The field in the chart depends on the past of the ray only. -/
theorem cut_congr {a b : PlaneRay} (h : N22_1Fin.SamePast a b s) (p : Seed) (H : PlaneField) :
    cutExteriorField p a s H = cutExteriorField p b s H := by
  unfold cutExteriorField PlaneRay.chartTerm
  rw [h.inv le_rfl, h.jCoord le_rfl, h.extLog le_rfl, h.extLog le_rfl]

theorem cut_shift (he : e.generated) (p : Seed) (s : ℝ) (H : PlaneField) (c : ℝ) :
    cutExteriorField p e s (shift H c) = shift (cutExteriorField p e s H) c := by
  obtain ⟨hd, hi, -⟩ := N21_2Fin.chart_conf he s
  have h := N21_2Fin.pullAdd_shift (V := punctured) (U := ⊤) hd hi (fun _ _ => trivial)
    (N21_2Fin.contOn_chart_back he p s) c 0 (g' := fun z => -e.chartTerm p s (localCoord (e.inv s) z))
    (fun z _ => (sub_zero _).symm) H
  rw [sub_zero] at h
  exact h

theorem restrict_shift' (g : DiskField) (c : ℝ) :
    restrictField punctured (shift g c) = shift (restrictField punctured g) c :=
  N29_12Fin.restrict_shift punctured_le g c

/-! ### The extension over the centre -/

/-- The cutoff in the definition of `fillPoint`. -/
def fillCut : ℂ → ℝ := Classical.epsilon fun f : ℂ → ℝ => smooth f ∧
  EqOn f 0 (Metric.ball 0 1) ∧ EqOn f 1 (Metric.ball 0 2)ᶜ ∧ ∀ z, f z ∈ Icc 0 1

theorem fillCut_spec : smooth fillCut ∧ EqOn fillCut 0 (Metric.ball 0 1) ∧
    EqOn fillCut 1 (Metric.ball 0 2)ᶜ ∧ ∀ z, fillCut z ∈ Icc 0 1 := by
  refine Classical.epsilon_spec (p := fun f : ℂ → ℝ => smooth f ∧
    EqOn f 0 (Metric.ball 0 1) ∧ EqOn f 1 (Metric.ball 0 2)ᶜ ∧ ∀ z, f z ∈ Icc 0 1) ?_
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun z => 1 - b z, contDiff_const.sub b.contDiff, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · have : b z = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [this]
  · have : b z = 0 := b.zero_of_le_dist (not_lt.1 hz)
    simp [this]
  · exact ⟨by linarith [b.le_one (x := z)], by linarith [b.nonneg (x := z)]⟩

/-- The cutoffs at the centre converge to the field. -/
def Fills (g : DiskField) : Prop := ∀ φ : DiskTest,
  Tendsto (fun n : ℕ => restrictField punctured g (asTest punctured fun z => φ z * fillCut ((2:ℂ)^n*z)))
    atTop (𝓝 (g φ))

theorem fill_eq {g : DiskField} (h : Fills g) : fillPoint (restrictField punctured g) = g := by
  have h1 : ∀ φ : DiskTest, Tendsto (fun n : ℕ => restrictField punctured g
      (asTest punctured fun z => φ z * fillCut ((2:ℂ)^n*z))) atTop
      (𝓝 (fillPoint (restrictField punctured g) φ)) :=
    Classical.epsilon_spec (p := fun h : DiskField => ∀ φ : DiskTest,
      Tendsto (fun n : ℕ => restrictField punctured g (asTest punctured fun z => φ z * fillCut ((2:ℂ)^n*z)))
      atTop (𝓝 (h φ))) ⟨g, h⟩
  exact N25_2Pin.fld_ext fun φ => tendsto_nhds_unique (h1 φ) (h φ)

theorem inDisk_eq {H : PlaneField} {g : DiskField} (h : Fills g)
    (hg : cutExteriorField p e s H = restrictField punctured g) : e.inDisk p s H = g := by
  rw [← fill_eq h, ← hg]; rfl

end IGBlueprint.Lib.N40_2Rep
