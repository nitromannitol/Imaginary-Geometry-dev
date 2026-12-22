import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_5ExitShift
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N27_5ExitMarginal
import IGBlueprint.Lib.N27_5ExitTravel

/-! # Node 27.5, exit light: from a small disk to the whole disk of the sheet

The field of the statement lives on the disk of the sheet. A recorded arc for its restriction to
a smaller disk is a recorded arc for the field itself. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology Complex Metric

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib
open LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem exit_disk_admissible (a : ℂ) (r : ℝ) :
    ZBAdmissible (⟨Metric.ball a r, Metric.isOpen_ball⟩ : Window) := by
  refine N22_1.zbAdmissible_of_disjoint_ball (c := a + ((|r| + 2 : ℝ) : ℂ)) (R := 1) one_pos ?_
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm, show a - (a + ((|r| + 2 : ℝ) : ℂ)) = -((|r| + 2 : ℝ) : ℂ) by ring, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self r]

theorem exit_atInfinity_id (c : Curve) : c.map (atInfinity (id : ℂ → ℂ)) = c := by
  have h : atInfinity (id : ℂ → ℂ) = (id : Sph → Sph) := OnePoint.map_id
  rw [h]
  exact Lib.N1_1.map_id c

theorem exit_restrict_coord {U V : Window} (hVU : V ≤ U) (χ : ℝ) (h : Fld U) :
    coordField V id (fun _ => 0) χ h = restrictField V h := by
  have h0 : (fun _ : ℂ => -χ * (0 : ℝ)) = fun _ => 0 := funext fun _ => mul_zero _
  unfold coordField
  rw [h0]
  exact N21_2.pullAdd_id_restrict hVU h

theorem exit_lift_id (W : Set ℂ) (hW : IsOpen W) : Lift W id (fun _ => 0) := by
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  rw [deriv_id]
  exact ⟨one_ne_zero, by simp [cis]⟩

/-- The target field of exit light on the disk of the sheet. -/
def exitTarget (p : Seed) (l : Sheet) (D : Window) {U : Window} (j : ℤ) (h : Fld U) : Fld D :=
  shift (moveField D (-l.z) 0 h + regular D (l.insertion p)) ((j : ℝ) * p.r)

/-- A recorded arc for the restriction of the target field to a small disk is, with all its
sub-arcs, a recorded arc for the target field. -/
theorem exit_local {k : ℝ} {R : Test} (htr : Travel k R) {U V D : Window} (hVU : V ≤ U)
    (hUadm : ZBAdmissible U) {μ : ℂ → ℝ} (hμ : Harmonic (points U) μ) (p : Seed) {l : Sheet}
    (hD : Disk D) (hDV : insideCompactly (around D l.z) V) (hover : l.«over» D)
    (hz : l.z ∉ closure (points D)) :
    ∀ᵐ h ∂gffLaw U μ, ∀ (j : ℤ) (qa qb : ℚ × ℚ × ℚ), 0 < qa.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) → insideCompactly (exitBall qb) D →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa) (exitTarget p l D j h)) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → AreaHit R (exitTarget p l D j h) (K.part u v) := by
  obtain ⟨w0, r, hr, hDr⟩ := hD
  have har : points (around D l.z) = ball (w0 - l.z) r := by
    have hne : D ≠ ⊤ := by
      intro h
      have h1 : l.z ∈ points D := by rw [h]; trivial
      exact hz (subset_closure h1)
    have hs : {w : ℂ | w + l.z ∈ points D} = ball (w0 - l.z) r := by
      ext w
      rw [Set.mem_setOf_eq, hDr, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
        show w - (w0 - l.z) = w + l.z - w0 by ring]
    unfold around
    rw [if_neg hne]
    change interior {w : ℂ | w + l.z ∈ points D} = _
    rw [hs, isOpen_ball.interior_eq]
  have hfar : r < ‖l.z - w0‖ := by
    have h := hz
    rw [hDr, closure_ball _ hr.ne', mem_closedBall, not_le, dist_eq_norm] at h
    exact h
  have hsub : closedBall (w0 - l.z) r ⊆ points V := by
    have := hDV.2
    rwa [har, closure_ball _ hr.ne'] at this
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (w0 - l.z) r).exists_cthickening_subset_open
    V.isOpen hsub
  rw [cthickening_closedBall hδ.le hr.le] at hδV
  set e : ℝ := min δ (‖l.z - w0‖ - r) / 2 with hedef
  have he : 0 < e := by
    have : 0 < min δ (‖l.z - w0‖ - r) := lt_min hδ (by linarith)
    positivity
  have heδ : e * 2 ≤ δ := by
    have := min_le_left δ (‖l.z - w0‖ - r)
    rw [hedef]
    linarith
  have hez : e * 2 ≤ ‖l.z - w0‖ - r := by
    have := min_le_right δ (‖l.z - w0‖ - r)
    rw [hedef]
    linarith
  set Dm : Window := ⟨ball w0 (r + e / 2), isOpen_ball⟩ with hDm
  set Dp : Window := ⟨ball w0 (r + e), isOpen_ball⟩ with hDp
  have hDmP : points Dm = ball w0 (r + e / 2) := rfl
  have hDpP : points Dp = ball w0 (r + e) := rfl
  have h1 : insideCompactly D Dm := by
    refine ⟨?_, ?_⟩
    · rw [hDr, closure_ball _ hr.ne']
      exact isCompact_closedBall _ _
    · rw [hDr, closure_ball _ hr.ne', hDmP]
      exact closedBall_subset_ball (by linarith)
  have h2 : insideCompactly Dm Dp := by
    have hrm : r + e / 2 ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · rw [hDmP, closure_ball _ hrm]
      exact isCompact_closedBall _ _
    · rw [hDmP, closure_ball _ hrm, hDpP]
      exact closedBall_subset_ball (by linarith)
  have hDDp : insideCompactly D Dp :=
    ⟨h1.1, h1.2.trans (subset_closure.trans h2.2)⟩
  have hmap : MapsTo (fun w => w - l.z) (points Dp) (points U) := by
    intro w hw
    refine hVU (hδV ?_)
    rw [hDpP, mem_ball, dist_eq_norm] at hw
    rw [mem_closedBall, dist_eq_norm, show w - l.z - (w0 - l.z) = w - w0 by ring]
    linarith
  have hgd : DifferentiableOn ℂ (fun w : ℂ => w - l.z) (points Dp) :=
    differentiableOn_id.sub_const l.z
  have hgi : InjOn (fun w : ℂ => w - l.z) (points Dp) := fun a _ b _ h => sub_left_inj.1 h
  have hfar' : r + e < ‖l.z - w0‖ := by linarith
  have hins : ∀ j : ℤ, ∀ᵐ h ∂gffLaw U μ, ∀ qa qb : ℚ × ℚ × ℚ, 0 < qa.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) → insideCompactly (exitBall qb) D →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa) (exitTarget p l D j h)) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → AreaHit R (exitTarget p l D j h) (K.part u v) := by
    intro j
    obtain ⟨β, hβ, hβe⟩ := exit_insertion_harmonic (D := D) (D' := Dp) (w0 := w0) (r := r)
      (r' := r + e) (c := (j : ℝ) * p.r) hr (by linarith) hDr hDpP l hfar' hover p
    have hβc : ContinuousOn β (points D) := by
      have : D ≤ Dp := fun z hz => hDDp.2 (subset_closure hz)
      exact fun w hw => (hβ w (this hw)).1.continuousAt.continuousWithinAt
    have htar : ∀ h : Fld U, exitTarget p l D j h =
        pullAdd (U := U) D (fun w => w - l.z) β h := fun h =>
      exit_shift_pull l.z (fun w hw => hmap (hDDp.2 (subset_closure hw))) _ β _ hβc hβe h
    have hac := exit_pull_ac (N := U) (E := D) (E'' := Dm) (E' := Dp) hUadm hμ
      ⟨w0, mem_ball_self (by positivity)⟩ h1 h2 (exit_disk_admissible _ _) hgd hgi hmap hβ
    have hP := exit_pull_measurable (N := U) h1 h2 hgd hgi hmap hβ
    have hrat : ∀ qa qb : ℚ × ℚ × ℚ, ∀ᵐ h ∂gffLaw U μ, 0 < qa.2.2 →
        insideCompactly (exitBall qa) (exitBall qb) → insideCompactly (exitBall qb) D →
        ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
          AreaHit R (restrictField (exitBall qa) (exitTarget p l D j h)) K →
          ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
            AreaHit R (exitTarget p l D j h) (K.part u v) := by
      intro qa qb
      by_cases hc : 0 < qa.2.2 ∧ insideCompactly (exitBall qa) (exitBall qb) ∧
          insideCompactly (exitBall qb) D
      swap
      · exact ae_of_all _ fun h h1' h2' h3' => absurd ⟨h1', h2', h3'⟩ hc
      obtain ⟨ha, hab, hbD⟩ := hc
      have hBD : points (exitBall qb) ⊆ points D := subset_closure.trans hbD.2
      have htrav := exit_ac_travel htr (A := exitBall qa) (D := D) (D' := Dp) (B := exitBall qb)
        (exit_ball_disk ha) ⟨w0, r, hr, hDr⟩ ⟨w0, r + e, by positivity, rfl⟩ hDDp
        (exit_disk_admissible _ _) hab (f := id) (α := fun _ => 0) differentiableOn_id
        (injOn_id _) hBD (exit_lift_id _ (exitBall qb).isOpen) hac
      have h3 := ae_of_ae_map hP.aemeasurable htrav
      filter_upwards [h3] with h hh _ _ _ K hK hKn hKt hA u v hu huv hv
      have hAD : exitBall qa ≤ D := fun z hz => hBD (hab.2 (subset_closure hz))
      rw [htar] at hA ⊢
      have := hh K hK hKn hKt (by rwa [exit_restrict_coord hAD]) u v hu huv hv
      rwa [exit_atInfinity_id] at this
    have h' := ae_all_iff.2 fun qa => ae_all_iff.2 fun qb => hrat qa qb
    exact h'
  filter_upwards [ae_all_iff.2 hins] with h hh j
  exact hh j

end IGBlueprint.Lib.N27_5
