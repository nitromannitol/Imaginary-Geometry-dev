import IGBlueprint.Lib.N23_1RightStep

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The old real access interval together with the part of the next
interval strictly beyond its own separator. -/
def rightTransitionAccess (W g : Angle) (s : ℝ≥0) (j : ℤ) : Set ℝ :=
  Icc (liftedDriver W s j) (liftedDriver W s (j+1)) ∪
    Ioc (liftedForce W g s (j+1)) (liftedDriver W s (j+1+1))

/-- The old inverse is injective across this particular pair of adjacent
access intervals. The second branch avoids the left union containing the
entire first branch. -/
theorem PeriodicFrontier.rightTransitionAccess_inj {W g : Angle} {s : ℝ≥0}
    (h : PeriodicFrontier W g s) (hgap : 0 ≤ g s) (j : ℤ) :
    InjOn (fun r : ℝ => radialCoverInv W s r) (rightTransitionAccess W g s j) := by
  have hleft : liftedDriver W s (j+1) ≤ liftedForce W g s (j+1) := by
    dsimp [liftedForce]; linarith
  have hd (r v : ℝ) (hr : r ∈ Icc (liftedDriver W s j) (liftedDriver W s (j+1)))
      (hv : v ∈ Ioc (liftedForce W g s (j+1)) (liftedDriver W s (j+1+1))) :
      radialCoverInv W s r ≠ radialCoverInv W s v := fun he =>
    h.after_force (j+1) v hv (he ▸ h.interval_left j hr)
  intro r hr v hv he
  rcases hr with hr | hr <;> rcases hv with hv | hv
  · exact h.interval_inj j hr hv he
  · exact (hd r v hr hv he).elim
  · exact (hd v r hv hr he.symm).elim
  · exact h.interval_inj (j+1) ⟨hleft.trans hr.1.le,hr.2⟩ ⟨hleft.trans hv.1.le,hv.2⟩ he

/-- The local image of an adjacent frontier interval, before using the
strict force separation. -/
def rightTransitionRoute (W : Angle) (s t : ℝ≥0) (j : ℤ) : Set ℂ :=
  liftedStrand (RadSew.shiftW W s) t j ∪
    Complex.ofReal '' Icc (liftedDriver W s j) (liftedDriver W s (j+1)) ∪
      liftedStrand (RadSew.shiftW W s) t (j+1)

/-- Every real point of the transition route is in an old access region
where the old cover inverse is injective. -/
theorem rightTransitionRoute_real {W g : Angle} {s t : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated (RadSew.shiftW W s) 0) (hgap : 0 ≤ g s)
    (haccess : RightAccess W g s t) (j : ℤ) {z : ℂ}
    (hz : z ∈ rightTransitionRoute W s t j) (hr : z.im = 0) :
    z.re ∈ rightTransitionAccess W g s j := by
  rcases hz with (⟨r,hr',rfl⟩ | ⟨u,hu,rfl⟩) | ⟨r,hr',rfl⟩
  · apply Or.inl
    apply haccess.real_interval hW hg hgap j hr'
    simpa using hr
  · exact Or.inl (by simpa using hu)
  · rcases eq_or_lt_of_le hr'.1 with h0 | h0
    · subst r
      change (radialCoverTip (RadSew.shiftW W s) 0+(2*π*((j+1 : ℤ) : ℝ) : ℝ)).re ∈ _
      rw [radialCoverTip_zero (RadSew.continuous_shiftW hW s) hg]
      simp only [RadSew.shiftW,add_zero,Complex.add_re,Complex.ofReal_re,liftedDriver]
      exact Or.inl ⟨by change W s+2*π*(j : ℝ) ≤ W s+2*π*((j+1 : ℤ) : ℝ); push_cast; linarith [Real.pi_pos],le_rfl⟩
    · apply Or.inr
      exact (Ioo_subset_Ioc_self) (haccess.real_after_force (j+1) ⟨h0,hr'.2⟩ (by simpa using hr))

/-- The old lifted inverse is injective on the whole local route, including
its interior pieces. -/
theorem PeriodicFrontier.rightTransitionRoute_inj {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : diskGenerated W s)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (hgap : 0 ≤ g s)
    (haccess : RightAccess W g s t) (j : ℤ) :
    InjOn (radialCoverInv W s) (rightTransitionRoute W s t j) := by
  let U := RadSew.shiftW W s
  have hU := RadSew.continuous_shiftW hW s
  have him (r : ℝ≥0) (hr : r ≤ t) : 0 ≤ (radialCoverTip U r).im :=
    (radialCoverInv_spec hU (hgs r hr)).2.2.1 (by simp)
  apply radialCoverInv_injOn_of_boundary hW hg
  · rintro z ((⟨r,hr,rfl⟩ | ⟨u,hu,rfl⟩) | ⟨r,hr,rfl⟩)
    · simpa using him r hr.2
    · simp
    · simpa using him r hr.2
  · intro z hz v hv he
    have hzreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz.2)
    have hvreal : v = (v.re : ℂ) := Complex.ext (by simp) (by simpa using hv.2)
    have hzI := rightTransitionRoute_real hW (hgs 0 zero_le) hgap haccess j hz.1 hz.2
    have hvI := rightTransitionRoute_real hW (hgs 0 zero_le) hgap haccess j hv.1 hv.2
    rw [hzreal,hvreal] at he
    have hEq := h.rightTransitionAccess_inj hgap j hzI hvI he
    rw [hzreal,hvreal,hEq]

/-- Composing the local transition route with the old inverse puts its
entire image in the enlarged adjacent strands and the original base. -/
theorem PeriodicFrontier.rightTransitionRoute_image {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : ∀ r ≤ s+t, diskGenerated W r)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (j : ℤ) :
    MapsTo (radialCoverInv W s) (rightTransitionRoute W s t j)
      (liftedStrand W (s+t) j ∪ liftedBase W j ∪ liftedStrand W (s+t) (j+1)) := by
  intro z hz
  rw [liftedStrand_add hW hg hgs j,liftedStrand_add hW hg hgs (j+1)]
  rcases hz with (hz | ⟨u,hu,rfl⟩) | hz
  · exact Or.inl (Or.inl (Or.inr ⟨z,hz,rfl⟩))
  · rcases h.interval_image j hu with (hK | hB) | hK'
    · exact Or.inl (Or.inl (Or.inl hK))
    · exact Or.inl (Or.inr hB)
    · exact Or.inr (Or.inl hK')
  · exact Or.inr (Or.inr ⟨z,hz,rfl⟩)

end IGBlueprint.Lib.N23_1
