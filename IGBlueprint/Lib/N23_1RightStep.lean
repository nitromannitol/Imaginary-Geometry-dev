import IGBlueprint.Lib.N23_1FrontierInduction

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The image of the open lifted half-plane misses every old left and
right shore. -/
theorem radialCoverInv_interior_not_left {W : Angle} (hW : Continuous W) {s : ℝ≥0}
    (hg : ∀ t ≤ s, diskGenerated W t) {z : ℂ} (hz : 0 < z.im) (j : ℤ) :
    radialCoverInv W s z ∉ liftedLeft W s j := by
  rintro (⟨r,hr,he⟩ | he)
  · exact radialCoverInv_interior_not_real hW (hg s le_rfl) hz ⟨r,he⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.1 he
    exact radialCoverInv_interior_not_strand hW hg hz i.1 hi

theorem radialCoverInv_interior_not_right {W : Angle} (hW : Continuous W) {s : ℝ≥0}
    (hg : ∀ t ≤ s, diskGenerated W t) {z : ℂ} (hz : 0 < z.im) (j : ℤ) :
    radialCoverInv W s z ∉ liftedRight W s j := by
  rintro (⟨r,hr,he⟩ | he)
  · exact radialCoverInv_interior_not_real hW (hg s le_rfl) hz ⟨r,he⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.1 he
    exact radialCoverInv_interior_not_strand hW hg hz i.1 hi

/-- Positive-time real contacts in a rightward short window lie past
the old force and before the next old driver. -/
def RightAccess (W g : Angle) (s t : ℝ≥0) : Prop :=
  ∀ r ∈ Ioc 0 t, (radialCoverTip (RadSew.shiftW W s) r).im = 0 →
    W s+g s < (radialCoverTip (RadSew.shiftW W s) r).re ∧
      (radialCoverTip (RadSew.shiftW W s) r).re < W s+2*π

/-- Every real access in the restarted strand belongs to its own old
frontier interval. A positive-time access belongs strictly beyond the
old force. -/
theorem RightAccess.real_interval {W g : Angle} {s t : ℝ≥0} (h : RightAccess W g s t)
    (hW : Continuous W) (hgen : diskGenerated (RadSew.shiftW W s) 0) (hgap : 0 ≤ g s)
    (j : ℤ) {r : ℝ≥0} (hr : r ∈ Icc 0 t)
    (hreal : (radialCoverTip (RadSew.shiftW W s) r).im = 0) :
    (radialCoverTip (RadSew.shiftW W s) r+(2*π*(j : ℝ) : ℝ)).re ∈
      Icc (liftedDriver W s j) (liftedDriver W s (j+1)) := by
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · subst r
    rw [radialCoverTip_zero (RadSew.continuous_shiftW hW s) hgen]
    simp only [RadSew.shiftW,add_zero,Complex.add_re,Complex.ofReal_re,liftedDriver]
    exact ⟨le_rfl,by push_cast; linarith [Real.pi_pos]⟩
  · obtain ⟨hl,hu⟩ := h r ⟨h0,hr.2⟩ hreal
    simp only [Complex.add_re,Complex.ofReal_re,liftedDriver]
    push_cast
    exact ⟨by linarith,by linarith⟩

theorem RightAccess.real_after_force {W g : Angle} {s t : ℝ≥0} (h : RightAccess W g s t)
    (j : ℤ) {r : ℝ≥0} (hr : r ∈ Ioc 0 t)
    (hreal : (radialCoverTip (RadSew.shiftW W s) r).im = 0) :
    (radialCoverTip (RadSew.shiftW W s) r+(2*π*(j : ℝ) : ℝ)).re ∈
      Ioo (liftedForce W g s j) (liftedDriver W s (j+1)) := by
  obtain ⟨hl,hu⟩ := h r hr hreal
  simp only [Complex.add_re,Complex.ofReal_re,liftedDriver,liftedForce]
  push_cast
  exact ⟨by linarith,by linarith⟩

/-- At any old separated cut satisfying the invariant, the old inverse
chart reads a whole rightward local strand injectively. -/
theorem PeriodicFrontier.right_strand_inj {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : diskGenerated W s)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (hgap : 0 ≤ g s)
    (haccess : RightAccess W g s t) (j : ℤ) :
    InjOn (radialCoverInv W s) (liftedStrand (RadSew.shiftW W s) t j) := by
  let U := RadSew.shiftW W s
  have hUc := RadSew.continuous_shiftW hW s
  have him (r : ℝ≥0) (hr : r ≤ t) : 0 ≤ (radialCoverTip U r).im :=
    (radialCoverInv_spec hUc (hgs r hr)).2.2.1 (by simp)
  apply radialCoverInv_injOn_of_boundary hW hg
  · rintro z ⟨r,hr,rfl⟩
    simpa using him r hr.2
  · intro z hz v hv he
    rcases hz with ⟨⟨r,hr,rfl⟩,hrreal⟩
    rcases hv with ⟨⟨q,hq,rfl⟩,hqreal⟩
    change (radialCoverTip U r+(2*π*(j : ℝ) : ℝ)).im = 0 at hrreal
    change (radialCoverTip U q+(2*π*(j : ℝ) : ℝ)).im = 0 at hqreal
    simp only [Complex.add_im,Complex.ofReal_im,add_zero] at hrreal hqreal
    let x := radialCoverTip U r+(2*π*(j : ℝ) : ℝ)
    let y := radialCoverTip U q+(2*π*(j : ℝ) : ℝ)
    have hx : x = (x.re : ℂ) := Complex.ext (by simp) (by simpa [x,hrreal])
    have hy : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa [y,hqreal])
    change radialCoverInv W s x = radialCoverInv W s y at he
    rw [hx,hy] at he
    have hrI := haccess.real_interval hW (hgs 0 zero_le) hgap j hr hrreal
    have hqI := haccess.real_interval hW (hgs 0 zero_le) hgap j hq hqreal
    have hEq := h.interval_inj j hrI hqI he
    change x = y
    rw [hx,hy,hEq]

/-- Every positive-time point of a rightward local strand is carried
off the entire old left union of its own index. -/
theorem PeriodicFrontier.right_strand_off_old_left {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : ∀ r ≤ s, diskGenerated W r)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (haccess : RightAccess W g s t) (j : ℤ)
    {r : ℝ≥0} (hr : r ∈ Ioc 0 t) :
    radialCoverInv W s (radialCoverTip (RadSew.shiftW W s) r+(2*π*(j : ℝ) : ℝ)) ∉ liftedLeft W s j := by
  let U := RadSew.shiftW W s
  let z := radialCoverTip U r+(2*π*(j : ℝ) : ℝ)
  have him : 0 ≤ z.im := by
    have h0 := (radialCoverInv_spec (RadSew.continuous_shiftW hW s) (hgs r hr.2)).2.2.1
      (show (0 : ℝ) ≤ (U r : ℂ).im by simp)
    simpa [z,radialCoverTip] using h0
  rcases him.eq_or_lt with h0 | hp
  · have hrreal : (radialCoverTip U r).im = 0 := by simpa [z] using h0.symm
    have hzi : z.re ∈ Ioo (liftedForce W g s j) (liftedDriver W s (j+1)) := haccess.real_after_force j hr hrreal
    have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa [h0.symm])
    change radialCoverInv W s z ∉ _
    rw [he]
    exact h.after_force j _ ⟨hzi.1,hzi.2.le⟩
  · exact radialCoverInv_interior_not_left hW hg hp j

/-- The original strand stays simple through a rightward or contact-free
window. The first previous point can only be met again on the old left
shore, which the strict force separator excludes. -/
theorem PeriodicFrontier.right_lift_extension {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : ∀ r ≤ s+t, diskGenerated W r)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (hgap : 0 ≤ g s)
    (haccess : RightAccess W g s t) (hlocal : InjOn (radialCoverTip (RadSew.shiftW W s)) (Icc 0 t)) :
    InjOn (radialCoverTip W) (Icc 0 (s+t)) := by
  let L := radialCoverTip W
  let U := RadSew.shiftW W s
  have hprev (r : ℝ≥0) (hr : r ≤ s) : L r ∈ liftedLeft W s 0 := by
    apply liftedStrand_subset_left (i := 0) le_rfl
    refine ⟨r,⟨zero_le,hr⟩,?_⟩
    simp [L]
  have hsew (r : ℝ≥0) (hr : r ≤ t) : L (s+r) = radialCoverInv W s (radialCoverTip U r) :=
    radialCoverTip_add hW (hg s (le_add_right le_rfl)) (hgs r hr) (hg (s+r) (add_le_add_right hr s))
  have hnewInj := h.right_strand_inj hW (hg s (le_add_right le_rfl)) hgs hgap haccess 0
  have hlocalmem (r : ℝ≥0) (hr : r ≤ t) : radialCoverTip U r ∈ liftedStrand U t 0 := by
    exact ⟨r,⟨zero_le,hr⟩,by simp⟩
  have hnew (r : ℝ≥0) (hr : r ∈ Ioc 0 t) : L (s+r) ∉ liftedLeft W s 0 := by
    rw [hsew r hr.2]
    simpa using h.right_strand_off_old_left hW (fun a ha => hg a (ha.trans (le_add_right le_rfl))) hgs haccess 0 hr
  intro a ha b hb heq
  change L a = L b at heq
  rcases le_or_gt a s with ha' | ha' <;> rcases le_or_gt b s with hb' | hb'
  · exact h.lift_inj ⟨zero_le,ha'⟩ ⟨zero_le,hb'⟩ heq
  · have hbsub : b-s ≤ t := tsub_le_iff_right.2 (by simpa [add_comm] using hb.2)
    have hbpos : 0 < b-s := tsub_pos_of_lt hb'
    have hbe : s+(b-s) = b := add_tsub_cancel_of_le hb'.le
    have hh := hnew (b-s) ⟨hbpos,hbsub⟩
    rw [hbe] at hh
    exact (hh (heq ▸ hprev a ha')).elim
  · have hasub : a-s ≤ t := tsub_le_iff_right.2 (by simpa [add_comm] using ha.2)
    have hapos : 0 < a-s := tsub_pos_of_lt ha'
    have hae : s+(a-s) = a := add_tsub_cancel_of_le ha'.le
    have hh := hnew (a-s) ⟨hapos,hasub⟩
    rw [hae] at hh
    exact (hh (heq.symm ▸ hprev b hb')).elim
  · have hasub : a-s ≤ t := tsub_le_iff_right.2 (by simpa [add_comm] using ha.2)
    have hbsub : b-s ≤ t := tsub_le_iff_right.2 (by simpa [add_comm] using hb.2)
    have hae : s+(a-s) = a := add_tsub_cancel_of_le ha'.le
    have hbe : s+(b-s) = b := add_tsub_cancel_of_le hb'.le
    have h' : radialCoverInv W s (radialCoverTip U (a-s)) = radialCoverInv W s (radialCoverTip U (b-s)) := by
      rw [← hsew _ hasub,← hsew _ hbsub,hae,hbe]
      exact heq
    have hh := hlocal ⟨zero_le,hasub⟩ ⟨zero_le,hbsub⟩
      (hnewInj (hlocalmem _ hasub) (hlocalmem _ hbsub) h')
    rw [← hae,← hbe,hh]

end IGBlueprint.Lib.N23_1
