import IGBlueprint.Lib.N23_1RightStepRoute

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- Each new strand lies in the closed covering half-plane. -/
theorem liftedStrand_im_nonneg {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : ∀ r ≤ t, diskGenerated W r) (j : ℤ) {z : ℂ} (hz : z ∈ liftedStrand W t j) :
    0 ≤ z.im := by
  obtain ⟨r,hr,rfl⟩ := hz
  have h := (radialCoverInv_spec hW (hg r hr.2)).2.2.1 (show 0 ≤ (W r : ℂ).im by simp)
  simpa [radialCoverTip] using h

/-- Small disjoint real caps imply that all local deck strands are disjoint. -/
theorem liftedStrand_pairwise_of_cap {W : Angle} {t : ℝ≥0}
    (hcap : ∀ r ≤ t, |(radialCoverTip W r).re-W 0| < π/4) :
    Pairwise (fun j k : ℤ => Disjoint (liftedStrand W t j) (liftedStrand W t k)) := by
  intro j k hjk
  rw [disjoint_left]
  rintro _ ⟨r,hr,rfl⟩ ⟨q,hq,he⟩
  have hre := congrArg Complex.re he
  change (radialCoverTip W q+(2*π*(k : ℝ) : ℝ)).re = (radialCoverTip W r+(2*π*(j : ℝ) : ℝ)).re at hre
  simp only [Complex.add_re,Complex.ofReal_re] at hre
  rcases lt_or_gt_of_ne hjk with h | h
  · have h' : (j : ℝ)+1 ≤ k := by exact_mod_cast h
    have hsep : 2*π*(j : ℝ)+2*π ≤ 2*π*(k : ℝ) := by
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h')]
    linarith [(abs_lt.1 (hcap r hr.2)).2,(abs_lt.1 (hcap q hq.2)).1,Real.pi_pos]
  · have h' : (k : ℝ)+1 ≤ j := by exact_mod_cast h
    have hsep : 2*π*(k : ℝ)+2*π ≤ 2*π*(j : ℝ) := by
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h')]
    linarith [(abs_lt.1 (hcap r hr.2)).1,(abs_lt.1 (hcap q hq.2)).2,Real.pi_pos]

/-- A point of the old boundary image cannot also be read from the
open covering half-plane. -/
theorem radialCoverInv_eq_of_real_im {W : Angle} (hW : Continuous W) {s : ℝ≥0} (hg : diskGenerated W s)
    {z v : ℂ} (hz : z.im = 0) (hv : 0 ≤ v.im)
    (he : radialCoverInv W s z = radialCoverInv W s v) : v.im = 0 := by
  rcases hv.eq_or_lt with h | h
  · exact h.symm
  · exact (radialCoverInv_boundary_ne_interior hW hg h hz he.symm).elim

/-- If a restarted point is interior to its own cap, its image misses
all new left strands of smaller index. -/
theorem rightStep_interior_off_left {W : Angle} (hW : Continuous W) {s t : ℝ≥0}
    (hg : ∀ r ≤ s+t, diskGenerated W r) (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r)
    (hpair : Pairwise fun i j : ℤ => Disjoint (liftedStrand (RadSew.shiftW W s) t i)
      (liftedStrand (RadSew.shiftW W s) t j)) {j k : ℤ} (hjk : j < k)
    {z : ℂ} (hz : z ∈ liftedStrand (RadSew.shiftW W s) t k) (him : 0 < z.im) :
    radialCoverInv W s z ∉ liftedLeft W (s+t) j := by
  let U := RadSew.shiftW W s
  have hs := hg s (le_add_right le_rfl)
  rintro (⟨r,hr,he⟩ | he)
  · exact radialCoverInv_interior_not_real hW hs him ⟨r,he⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.1 he
    rw [liftedStrand_add hW hg hgs i.1] at hi
    rcases hi with hi | ⟨v,hv,he⟩
    · exact radialCoverInv_interior_not_strand hW (fun r hr => hg r (hr.trans (le_add_right le_rfl))) him i.1 hi
    have hvpos : 0 < v.im := by
      rcases (liftedStrand_im_nonneg (RadSew.continuous_shiftW hW s) hgs i.1 hv).eq_or_lt with h | h
      · exact (radialCoverInv_boundary_ne_interior hW hs him h.symm he.symm).elim
      · exact h
    have hEq := (radialCoverInv_spec hW hs).2.2.2.2.1 hvpos him he
    rw [hEq] at hv
    exact Set.disjoint_left.1 (hpair (i.2.trans_lt hjk).ne) hv hz

/-- Interior points of a restarted strand miss all new right strands of
larger index. -/
theorem rightStep_interior_off_right {W : Angle} (hW : Continuous W) {s t : ℝ≥0}
    (hg : ∀ r ≤ s+t, diskGenerated W r) (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r)
    (hpair : Pairwise fun i j : ℤ => Disjoint (liftedStrand (RadSew.shiftW W s) t i)
      (liftedStrand (RadSew.shiftW W s) t j)) {j k : ℤ} (hkj : k < j)
    {z : ℂ} (hz : z ∈ liftedStrand (RadSew.shiftW W s) t k) (him : 0 < z.im) :
    radialCoverInv W s z ∉ liftedRight W (s+t) j := by
  have hs := hg s (le_add_right le_rfl)
  rintro (⟨r,hr,he⟩ | he)
  · exact radialCoverInv_interior_not_real hW hs him ⟨r,he⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.1 he
    rw [liftedStrand_add hW hg hgs i.1] at hi
    rcases hi with hi | ⟨v,hv,he⟩
    · exact radialCoverInv_interior_not_strand hW (fun r hr => hg r (hr.trans (le_add_right le_rfl))) him i.1 hi
    have hvpos : 0 < v.im := by
      rcases (liftedStrand_im_nonneg (RadSew.continuous_shiftW hW s) hgs i.1 hv).eq_or_lt with h | h
      · exact (radialCoverInv_boundary_ne_interior hW hs him h.symm he.symm).elim
      · exact h
    have hEq := (radialCoverInv_spec hW hs).2.2.2.2.1 hvpos him he
    rw [hEq] at hv
    exact Set.disjoint_left.1 (hpair (hkj.trans_le i.2).ne.symm) hv hz

/-- An old real access before its force is still off the new right
shore in a rightward window. The new real landings of every larger
index are either its old tip or strictly beyond its own force. -/
theorem PeriodicFrontier.rightStep_real_before_force {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : ∀ r ≤ s+t, diskGenerated W r)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (hgap : g s ∈ Icc (0 : ℝ) (2*π))
    (haccess : RightAccess W g s t) (j : ℤ) {r : ℝ}
    (hr : r ∈ Ico (liftedDriver W s j) (liftedForce W g s j)) :
    radialCoverInv W s r ∉ liftedRight W (s+t) (j+1) := by
  have hs := hg s (le_add_right le_rfl)
  have hrR := h.before_force j r hr
  have hforce : liftedForce W g s j ≤ liftedDriver W s (j+1) := by
    dsimp [liftedForce,liftedDriver]; push_cast; linarith [hgap.2]
  have hrL := h.interval_left j ⟨hr.1,hr.2.le.trans hforce⟩
  rintro (hreal | hi)
  · exact hrR (Or.inl hreal)
  · obtain ⟨i,hi⟩ := mem_iUnion.1 hi
    rw [liftedStrand_add hW hg hgs i.1] at hi
    rcases hi with hi | ⟨v,⟨q,hq,rfl⟩,he⟩
    · exact hrR (liftedStrand_subset_right i.2 hi)
    let z := radialCoverTip (RadSew.shiftW W s) q+(2*π*(i.1 : ℝ) : ℝ)
    have hz : z.im = 0 := radialCoverInv_eq_of_real_im hW hs (by simp)
      (liftedStrand_im_nonneg (RadSew.continuous_shiftW hW s) hgs i.1 ⟨q,hq,rfl⟩) he.symm
    change radialCoverInv W s z = radialCoverInv W s r at he
    rcases eq_or_lt_of_le hq.1 with h0 | hqpos
    · have hread : radialCoverInv W s z = radialCoverTip W s+(2*π*(i.1 : ℝ) : ℝ) := by
        dsimp [z]
        rw [← h0]
        rw [radialCoverTip_zero (RadSew.continuous_shiftW hW s) (hgs 0 zero_le)]
        rw [show RadSew.shiftW W s 0 = W s by simp [RadSew.shiftW]]
        change radialCoverInv W s ((W s : ℂ)+(2*π*(i.1 : ℝ) : ℝ)) = _
        have hh := (radialCoverInv_spec hW hs).2.2.2.2.2.2 (W s : ℂ) i.1
        push_cast
        exact hh
      rw [hread] at he
      exact hrR (liftedStrand_subset_right i.2 ⟨s,⟨zero_le,le_rfl⟩,he⟩)
    · have hzreal : (radialCoverTip (RadSew.shiftW W s) q).im = 0 := by simpa [z] using hz
      have hzi := haccess.real_after_force i.1 ⟨hqpos,hq.2⟩ hzreal
      have hne := h.after_force i.1 z.re ⟨hzi.1,hzi.2.le⟩
      have hzR : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa [hz])
      rw [hzR] at he
      exact hne (he.symm ▸ liftedLeft_mono i.2 hrL)

/-- The last real access bound in the original short window gives the
same bound for each translated strand, including launch. -/
theorem rightStep_real_bound {W : Angle} {t : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W 0) {a : ℝ} (ha : W 0 ≤ a)
    (hbound : ∀ r ∈ Ioc 0 t, (radialCoverTip W r).im = 0 → (radialCoverTip W r).re ≤ a)
    (j : ℤ) {z : ℂ} (hz : z ∈ liftedStrand W t j) (him : z.im = 0) :
    z.re ≤ a+2*π*(j : ℝ) := by
  obtain ⟨r,hr,rfl⟩ := hz
  change (radialCoverTip W r+(2*π*(j : ℝ) : ℝ)).im = 0 at him
  simp only [Complex.add_im,Complex.ofReal_im,add_zero] at him
  change (radialCoverTip W r+(2*π*(j : ℝ) : ℝ)).re ≤ _
  simp only [Complex.add_re,Complex.ofReal_re]
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · subst r
    rw [radialCoverTip_zero hW hg,Complex.ofReal_re]
    linarith
  · linarith [hbound r ⟨h0,hr.2⟩ him]

/-- An untouched real part strictly beyond the last possible landing of
index j is disjoint from the enlarged left union. -/
theorem PeriodicFrontier.rightStep_real_after_last {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : ∀ r ≤ s+t, diskGenerated W r)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (hgap : 0 ≤ g s)
    (haccess : RightAccess W g s t) {a : ℝ} (ha : W s+g s ≤ a)
    (hbound : ∀ q ∈ Ioc 0 t, (radialCoverTip (RadSew.shiftW W s) q).im = 0 →
      (radialCoverTip (RadSew.shiftW W s) q).re ≤ a)
    (j : ℤ) {r : ℝ} (hr : r ∈ Ioc (a+2*π*(j : ℝ)) (liftedDriver W s (j+1))) :
    radialCoverInv W s r ∉ liftedLeft W (s+t) j := by
  have hs := hg s (le_add_right le_rfl)
  have hforce : liftedForce W g s j ≤ a+2*π*(j : ℝ) := by dsimp [liftedForce,liftedDriver]; linarith
  have hrF : r ∈ Ioc (liftedForce W g s j) (liftedDriver W s (j+1)) := ⟨hforce.trans_lt hr.1,hr.2⟩
  have hrL := h.after_force j r hrF
  have hrI : r ∈ Icc (liftedDriver W s j) (liftedDriver W s (j+1)) :=
    ⟨(show liftedDriver W s j ≤ liftedForce W g s j by dsimp [liftedForce]; linarith).trans hrF.1.le,hrF.2⟩
  rintro (hreal | he)
  · exact hrL (Or.inl hreal)
  · obtain ⟨i,hi⟩ := mem_iUnion.1 he
    rw [liftedStrand_add hW hg hgs i.1] at hi
    rcases hi with hi | ⟨z,hz,he⟩
    · exact hrL (liftedStrand_subset_left i.2 hi)
    have him : z.im = 0 := radialCoverInv_eq_of_real_im hW hs (by simp)
      (liftedStrand_im_nonneg (RadSew.continuous_shiftW hW s) hgs i.1 hz) he.symm
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa [him])
    obtain ⟨q,hq,hqe⟩ := hz
    have hqreal : (radialCoverTip (RadSew.shiftW W s) q).im = 0 := by
      rw [←hqe] at him; simpa using him
    have hzI : z.re ∈ Icc (liftedDriver W s i.1) (liftedDriver W s (i.1+1)) := by
      rw [←hqe]; exact haccess.real_interval hW (hgs 0 zero_le) hgap i.1 hq hqreal
    rw [hzr] at he
    by_cases hij : i.1 = j
    · have hb := rightStep_real_bound (RadSew.continuous_shiftW hW s) (hgs 0 zero_le)
        (show RadSew.shiftW W s 0 ≤ a by simp [RadSew.shiftW]; linarith) hbound i.1 ⟨q,hq,hqe⟩ him
      rw [hij] at hzI hb
      have hEq := h.interval_inj j hzI hrI he
      linarith [hr.1]
    · have hle : i.1+1 ≤ j := by have := i.2; omega
      exact hrL (he ▸ liftedLeft_mono hle (h.interval_left i.1 hzI))

/-- A positive real landing from the next index lies beyond its own old
separator, and therefore off the entire enlarged prefix of lower indices. -/
theorem PeriodicFrontier.rightStep_next_landing_off_left {W g : Angle} {s t : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W) (hg : ∀ r ≤ s+t, diskGenerated W r)
    (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r) (hgap : 0 ≤ g s)
    (haccess : RightAccess W g s t) (j : ℤ) {r : ℝ≥0} (hr : r ∈ Ioc 0 t)
    (hreal : (radialCoverTip (RadSew.shiftW W s) r).im = 0) :
    radialCoverInv W s (radialCoverTip (RadSew.shiftW W s) r+(2*π*((j+1 : ℤ) : ℝ) : ℝ)) ∉
      liftedLeft W (s+t) j := by
  let z := radialCoverTip (RadSew.shiftW W s) r+(2*π*((j+1 : ℤ) : ℝ) : ℝ)
  have hzreal : z.im = 0 := by simp [z,hreal]
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa [hzreal])
  have hs := hg s (le_add_right le_rfl)
  have hzI := haccess.real_after_force (j+1) hr hreal
  have hzL := h.after_force (j+1) z.re ⟨hzI.1,hzI.2.le⟩
  change radialCoverInv W s z ∉ _
  rw [hzr]
  rintro (hshore | hi)
  · exact hzL (liftedLeft_mono (show j ≤ j+1 by omega) (Or.inl hshore))
  · obtain ⟨i,hi⟩ := mem_iUnion.1 hi
    rw [liftedStrand_add hW hg hgs i.1] at hi
    rcases hi with hi | ⟨v,hv,he⟩
    · exact hzL (liftedStrand_subset_left (i.2.trans (by omega : j ≤ j+1)) hi)
    have hvreal : v.im = 0 := radialCoverInv_eq_of_real_im hW hs (by simp)
      (liftedStrand_im_nonneg (RadSew.continuous_shiftW hW s) hgs i.1 hv) he.symm
    have hvr : v = (v.re : ℂ) := Complex.ext (by simp) (by simpa using hvreal)
    obtain ⟨q,hq,hqe⟩ := hv
    have hqreal : (radialCoverTip (RadSew.shiftW W s) q).im = 0 := by rw [←hqe] at hvreal; simpa using hvreal
    have hvI : v.re ∈ Icc (liftedDriver W s i.1) (liftedDriver W s (i.1+1)) := by
      rw [←hqe]; exact haccess.real_interval hW (hgs 0 zero_le) hgap i.1 hq hqreal
    rw [hvr] at he
    have hle : i.1+1 ≤ j+1 := by have := i.2; omega
    exact hzL (he ▸ liftedLeft_mono hle (h.interval_left i.1 hvI))

end IGBlueprint.Lib.N23_1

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

#print axioms IGBlueprint.Lib.N23_1.PeriodicFrontier.right_step
