import IGBlueprint.Lib.N21_2ExteriorRechart
import IGBlueprint.Lib.N21_2NormalizeRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem physicalExterior_antitone {e : PlaneRay} (he : e.generated) : Antitone (physicalExterior e) := by
  intro s t hst
  change points (physicalExterior e t)⊆points (physicalExterior e s)
  rw [points_physicalExterior he,points_physicalExterior he]
  exact plane_exterior_antitone e hst

/-- The physical quotient at an arbitrary later time equals the
punctured restriction of its normalized radial rechart. -/
theorem assembly_rechart_step (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (T : ℝ≥0) (g : PlaneField) (h : DiskField)
    (hExt : reduceField p.r (restrictField (physicalExterior e s) g)=
      reduceField p.r (pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) h)) :
    e.rechart p (s+T) (reduceField p.r g)=reduceField p.r
      (restrictField punctured (shift ((e.inward s).rechart p.a p.σ p.b T h)
        (normalHeight p ((e.inward s).W T)))) := by
  let V := physicalExterior e (s+T)
  have hV : points V=e.exterior (s+T) := points_physicalExterior he _
  have hle : V≤physicalExterior e s := physicalExterior_antitone he (by linarith [T.2])
  obtain ⟨j,hj⟩ := reduce_eq_iff_window.mp hExt
  have hEq := congrArg (restrictField V) hj
  rw [restrict_shift hle,restrictField_trans hle le_top,exterior_pull_restrict he p s hle (le_of_eq (points_physicalExterior he s))] at hEq
  have hPull := exterior_pull_step he p s T V (le_of_eq hV) h
  have hRed : reduceField p.r (restrictField V g)=reduceField p.r
      (pullAdd V (e.jCoord (s+T)) (e.chartTerm p (s+T)) ((e.inward s).rechart p.a p.σ p.b T h)) := by
    rw [hPull]
    exact Quot.sound ⟨j,hEq⟩
  rw [exterior_rechart_eq p hp he (s+T) g _ hRed]
  obtain ⟨k,hk⟩ := normalTurn_int ((e.inward s).W T)
  have hheight : normalHeight p ((e.inward s).W T)=-(k:ℝ)*p.r := by
    unfold normalHeight;rw [hk];field_simp [Real.pi_ne_zero]
  rw [hheight,restrict_shift (by
    change points punctured⊆points dWin
    rw [points_punctured_disk,N21_1Pair.points_diskWin]
    exact fun _ hz=>hz.1)]
  exact Quot.sound ⟨-k,by simp⟩

end IGBlueprint.Lib.N21_2
