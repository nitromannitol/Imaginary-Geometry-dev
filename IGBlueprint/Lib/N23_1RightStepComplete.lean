import IGBlueprint.Lib.N23_1RightStepSeparate

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The precisely oriented local route needed for propagating the periodic
frontier. In a right-contact window `a` is the last real contact; in a
contact-free window `a` is the old force coordinate. -/
structure RightStepData (W g : Angle) (s t : ℝ≥0) (a : ℝ) : Prop where
  local_inj : InjOn (radialCoverTip (RadSew.shiftW W s)) (Icc 0 t)
  cap : ∀ r ≤ t, |(radialCoverTip (RadSew.shiftW W s) r).re-W s| < π/4
  access : RightAccess W g s t
  last_ge_force : W s+g s ≤ a
  last_lt_next : a < W s+2*π
  last_bound : ∀ r ∈ Ioc 0 t, (radialCoverTip (RadSew.shiftW W s) r).im = 0 →
    (radialCoverTip (RadSew.shiftW W s) r).re ≤ a
  interval_inj : ∀ j : ℤ, InjOn (fun r : ℝ => radialCoverInv (RadSew.shiftW W s) t r)
    (Icc (liftedDriver W (s+t) j) (liftedDriver W (s+t) (j+1)))
  interval_image : ∀ j : ℤ, MapsTo (fun r : ℝ => radialCoverInv (RadSew.shiftW W s) t r)
    (Icc (liftedDriver W (s+t) j) (liftedDriver W (s+t) (j+1))) (rightTransitionRoute W s t j)
  before_force : ∀ j : ℤ, MapsTo (fun r : ℝ => radialCoverInv (RadSew.shiftW W s) t r)
    (Ico (liftedDriver W (s+t) j) (liftedForce W g (s+t) j))
    ((liftedStrand (RadSew.shiftW W s) t j ∩ {z : ℂ | 0 < z.im}) ∪
      Complex.ofReal '' Ico (liftedDriver W s j) (liftedForce W g s j))
  after_force : ∀ j : ℤ, MapsTo (fun r : ℝ => radialCoverInv (RadSew.shiftW W s) t r)
    (Ioc (liftedForce W g (s+t) j) (liftedDriver W (s+t) (j+1)))
    (liftedStrand (RadSew.shiftW W s) t (j+1) ∪
      Complex.ofReal '' Ioc (a+2*π*(j : ℝ)) (liftedDriver W s (j+1)))

/-- A local rightward or contact-free route preserves the full periodic
frontier invariant at its next separated cut. -/
theorem PeriodicFrontier.right_step {W g : Angle} {s t : ℝ≥0} {a : ℝ}
    (h : PeriodicFrontier W g s) (hW : Continuous W)
    (hg : ∀ r ≤ s+t, diskGenerated W r) (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r)
    (hgap : g s ∈ Icc (0 : ℝ) (2*π)) (hdata : RightStepData W g s t a) :
    PeriodicFrontier W g (s+t) := by
  let U := RadSew.shiftW W s
  let F := radialCoverInv W s
  let G := radialCoverInv U t
  have hs := hg s (le_add_right le_rfl)
  have hcomp (r : ℝ) : radialCoverInv W (s+t) r = F (G r) :=
    radialCoverInv_add hW hs (hgs t le_rfl) (hg (s+t) le_rfl) (by simp)
  have hpair := liftedStrand_pairwise_of_cap (W := U) (t := t) (by simpa [U,RadSew.shiftW] using hdata.cap)
  constructor
  · exact h.right_lift_extension hW hg hgs hgap.1 hdata.access hdata.local_inj
  · intro j r hr v hv he
    change radialCoverInv W (s+t) r = radialCoverInv W (s+t) v at he
    rw [hcomp,hcomp] at he
    apply hdata.interval_inj j hr hv
    exact h.rightTransitionRoute_inj hW hs hgs hgap.1 hdata.access j (hdata.interval_image j hr) (hdata.interval_image j hv) he
  · intro j r hr
    change radialCoverInv W (s+t) r ∈ _
    rw [hcomp]
    exact h.rightTransitionRoute_image hW hg hgs j (hdata.interval_image j hr)
  · intro j r hr
    rw [hcomp]
    rcases hdata.before_force j hr with ⟨hK,him⟩ | ⟨v,hv,he⟩
    · exact rightStep_interior_off_right hW hg hgs hpair (show j < j+1 by omega) hK him
    · change (v : ℂ) = G r at he
      rw [←he]
      exact h.rightStep_real_before_force hW hg hgs hgap hdata.access j hv
  · intro j r hr
    rw [hcomp]
    rcases hdata.after_force j hr with hK | ⟨v,hv,he⟩
    · have him := liftedStrand_im_nonneg (RadSew.continuous_shiftW hW s) hgs (j+1) hK
      rcases him.eq_or_lt with him | him
      · obtain ⟨q,hq,he⟩ := hK
        change radialCoverTip U q+(2*π*((j+1 : ℤ) : ℝ) : ℝ) = G r at he
        rw [←he]
        rcases eq_or_lt_of_le hq.1 with hq0 | hq0
        · subst q
          rw [radialCoverTip_zero (RadSew.continuous_shiftW hW s) (hgs 0 zero_le)]
          rw [show RadSew.shiftW W s 0 = W s by simp [RadSew.shiftW]]
          change F ((W s : ℂ)+(2*π*((j+1 : ℤ) : ℝ) : ℝ)) ∉ _
          have heq : (W s : ℂ)+(2*π*((j+1 : ℤ) : ℝ) : ℝ) = (liftedDriver W s (j+1) : ℂ) := by
            simp [liftedDriver]
          rw [heq]
          apply h.rightStep_real_after_last hW hg hgs hgap.1 hdata.access hdata.last_ge_force hdata.last_bound j
          refine ⟨?_,le_rfl⟩
          dsimp [liftedDriver]
          push_cast
          linarith [hdata.last_lt_next]
        · have hreal : (radialCoverTip U q).im = 0 := by
            change 0 = (G r).im at him
            rw [←he] at him
            simpa using him.symm
          exact h.rightStep_next_landing_off_left hW hg hgs hgap.1 hdata.access j ⟨hq0,hq.2⟩ hreal
      · exact rightStep_interior_off_left hW hg hgs hpair (show j < j+1 by omega) hK him
    · change (v : ℂ) = G r at he
      rw [←he]
      exact h.rightStep_real_after_last hW hg hgs hgap.1 hdata.access hdata.last_ge_force hdata.last_bound j hv

end IGBlueprint.Lib.N23_1
