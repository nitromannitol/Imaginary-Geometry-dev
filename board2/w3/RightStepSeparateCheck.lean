import IGBlueprint.Lib.N23_1CoverSew
import IGBlueprint.Lib.N23_1CoverBoundary
import IGBlueprint.Lib.N23_1CoverDomain
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.N20_2Acc

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- A single deck translate of the lifted prefix. -/
def liftedStrand (W : Angle) (t : ℝ≥0) (j : ℤ) : Set ℂ :=
  (fun r : ℝ≥0 => radialCoverTip W r+(2*π*(j : ℝ) : ℝ)) '' Icc 0 t

/-- The increasing collection of left strands together with their real
initial shore. -/
def liftedLeft (W : Angle) (t : ℝ≥0) (j : ℤ) : Set ℂ :=
  Complex.ofReal '' Iic (W 0+2*π*(j : ℝ)) ∪ ⋃ i : {i : ℤ // i ≤ j}, liftedStrand W t i.1

/-- The decreasing collection of right strands with the real initial shore. -/
def liftedRight (W : Angle) (t : ℝ≥0) (j : ℤ) : Set ℂ :=
  Complex.ofReal '' Ici (W 0+2*π*(j : ℝ)) ∪ ⋃ i : {i : ℤ // j ≤ i}, liftedStrand W t i.1

/-- Every strand is contained in the corresponding left and right unions. -/
theorem liftedStrand_subset_left {W : Angle} {t : ℝ≥0} {i j : ℤ} (h : i ≤ j) :
    liftedStrand W t i ⊆ liftedLeft W t j := fun _ hx => Or.inr (mem_iUnion.2 ⟨⟨i,h⟩,hx⟩)

theorem liftedStrand_subset_right {W : Angle} {t : ℝ≥0} {i j : ℤ} (h : j ≤ i) :
    liftedStrand W t i ⊆ liftedRight W t j := fun _ hx => Or.inr (mem_iUnion.2 ⟨⟨i,h⟩,hx⟩)

/-- The trace union for a larger left index contains the earlier left union. -/
theorem liftedLeft_mono {W : Angle} {t : ℝ≥0} {i j : ℤ} (h : i ≤ j) :
    liftedLeft W t i ⊆ liftedLeft W t j := by
  rintro z (⟨r,hr,rfl⟩ | hz)
  · have h' : (i : ℝ) ≤ j := by exact_mod_cast h
    have he : W 0+2*π*(i : ℝ) ≤ W 0+2*π*(j : ℝ) := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h')]
    exact Or.inl ⟨r,hr.trans he,rfl⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
    exact liftedStrand_subset_left (k.2.trans h) hk

theorem liftedRight_antitone {W : Angle} {t : ℝ≥0} {i j : ℤ} (h : i ≤ j) :
    liftedRight W t j ⊆ liftedRight W t i := by
  rintro z (⟨r,hr,rfl⟩ | hz)
  · have h' : (i : ℝ) ≤ j := by exact_mod_cast h
    have he : W 0+2*π*(i : ℝ) ≤ W 0+2*π*(j : ℝ) := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h')]
    exact Or.inl ⟨r,he.trans hr,rfl⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
    exact liftedStrand_subset_right (h.trans k.2) hk

/-- The normalized inverse carries a restarted lifted tip to the original
lifted tip at the summed capacity. -/
theorem radialCoverTip_add {W : Angle} (hW : Continuous W) {s t : ℝ≥0}
    (hs : diskGenerated W s) (ht : diskGenerated (RadSew.shiftW W s) t)
    (hst : diskGenerated W (s+t)) :
    radialCoverTip W (s+t) = radialCoverInv W s (radialCoverTip (RadSew.shiftW W s) t) := by
  unfold radialCoverTip
  exact radialCoverInv_add hW hs ht hst (by simp)

/-- The lifted old strand cannot meet the interior image of the old chart.
Projection sends that interior image into the old radial domain and
sends the old strand to an already traced tip. -/
theorem radialCoverInv_interior_not_strand {W : Angle} (hW : Continuous W) {s : ℝ≥0}
    (hg : ∀ t ≤ s, diskGenerated W t) {z : ℂ} (hz : 0 < z.im) (j : ℤ) :
    radialCoverInv W s z ∉ liftedStrand W s j := by
  let E := fun z : ℂ => Complex.exp (Complex.I*z)
  have hED : E z ∈ D := by
    rw [D,mem_ball_zero_iff]
    dsimp [E]
    rw [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Real.exp_lt_one_iff]
    exact neg_neg_of_pos hz
  have him := (radialCoverInv_spec hW (hg s le_rfl)).2.2.2.2.2.1 z hz.le
  intro he
  obtain ⟨r,hr,he⟩ := he
  have hproj := congrArg E he
  change E (radialCoverTip W r+(2*π*(j : ℝ) : ℝ)) = E (radialCoverInv W s z) at hproj
  rw [show E (radialCoverTip W r+(2*π*(j : ℝ) : ℝ)) = E (radialCoverTip W r) by
    dsimp [E]; rw [mul_add,Complex.exp_add,show Complex.I*(2*π*(j : ℝ) : ℝ) = (j : ℂ)*(2*π*Complex.I) by push_cast; ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]] at hproj
  change Complex.exp (Complex.I*radialCoverTip W r) = Complex.exp (Complex.I*radialCoverInv W s z) at hproj
  rw [radialCoverTip_exp hW (hg r hr.2),him] at hproj
  have hdom := (hg s le_rfl).2.2.1.mapsTo hED
  rw [← hproj,(hg s le_rfl).2.2.2.2.2] at hdom
  exact (connectedComponentIn_subset _ _ hdom).2 ⟨r,hr,rfl⟩

/-- The interior image also avoids the entire real line. -/
theorem radialCoverInv_interior_not_real {W : Angle} (hW : Continuous W) {s : ℝ≥0}
    (hg : diskGenerated W s) {z : ℂ} (hz : 0 < z.im) :
    radialCoverInv W s z ∉ range (Complex.ofReal : ℝ → ℂ) := by
  have him := (radialCoverInv_spec hW hg).2.2.2.1 hz
  rintro ⟨r,hr⟩
  rw [←hr] at him
  change 0 < (r : ℂ).im at him
  simpa using him

/-- Sewing extends the old strands by the actual image of the local strands. -/
theorem liftedStrand_add {W : Angle} (hW : Continuous W) {s t : ℝ≥0}
    (hg : ∀ r ≤ s+t, diskGenerated W r) (hgs : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r)
    (j : ℤ) : liftedStrand W (s+t) j = liftedStrand W s j ∪
      radialCoverInv W s '' liftedStrand (RadSew.shiftW W s) t j := by
  have hsew (r : ℝ≥0) (hr : r ≤ t) :
      radialCoverTip W (s+r)+(2*π*(j : ℝ) : ℝ) =
      radialCoverInv W s (radialCoverTip (RadSew.shiftW W s) r+(2*π*(j : ℝ) : ℝ)) := by
    rw [radialCoverTip_add hW (hg s (le_add_right le_rfl)) (hgs r hr) (hg (s+r) (add_le_add_right hr s))]
    have h := (radialCoverInv_spec hW (hg s (le_add_right le_rfl))).2.2.2.2.2.2
      (radialCoverTip (RadSew.shiftW W s) r) j
    push_cast
    exact h.symm
  ext z
  constructor
  · rintro ⟨r,hr,rfl⟩
    by_cases hrs : r ≤ s
    · exact Or.inl ⟨r,⟨zero_le,hrs⟩,rfl⟩
    · have hrt : r-s ≤ t := tsub_le_iff_right.2 (by simpa [add_comm] using hr.2)
      have he : s+(r-s) = r := add_tsub_cancel_of_le (le_of_not_ge hrs)
      change radialCoverTip W r+(2*π*(j : ℝ) : ℝ) ∈ _
      rw [← he,hsew _ hrt]
      exact Or.inr ⟨_,⟨r-s,⟨zero_le,hrt⟩,rfl⟩,rfl⟩
  · rintro (⟨r,hr,rfl⟩ | ⟨z,⟨r,hr,rfl⟩,rfl⟩)
    · exact ⟨r,⟨zero_le,hr.2.trans (le_add_right le_rfl)⟩,rfl⟩
    · exact ⟨s+r,⟨zero_le,add_le_add_right hr.2 s⟩,hsew r hr.2⟩

/-- The real coordinate of the indexed current driver. -/
def liftedDriver (W : Angle) (t : ℝ≥0) (j : ℤ) : ℝ := W t+2*π*(j : ℝ)

/-- The force immediately to the right of the indexed driver. -/
def liftedForce (W g : Angle) (t : ℝ≥0) (j : ℤ) : ℝ := liftedDriver W t j+g t

/-- The real interval connecting two original seeds. -/
def liftedBase (W : Angle) (j : ℤ) : Set ℂ :=
  Complex.ofReal '' Icc (liftedDriver W 0 j) (liftedDriver W 0 (j+1))

/-- The lifted frontier invariant at a separated cut. The two exclusions
are strict at the intervening force and permit contacts with the opposite
indexed strand. -/
structure PeriodicFrontier (W g : Angle) (t : ℝ≥0) : Prop where
  lift_inj : InjOn (radialCoverTip W) (Icc 0 t)
  interval_inj : ∀ j : ℤ, InjOn (fun r : ℝ => radialCoverInv W t r)
    (Icc (liftedDriver W t j) (liftedDriver W t (j+1)))
  interval_image : ∀ j : ℤ, MapsTo (fun r : ℝ => radialCoverInv W t r)
    (Icc (liftedDriver W t j) (liftedDriver W t (j+1)))
    (liftedStrand W t j ∪ liftedBase W j ∪ liftedStrand W t (j+1))
  before_force : ∀ j : ℤ, ∀ r ∈ Ico (liftedDriver W t j) (liftedForce W g t j),
    radialCoverInv W t r ∉ liftedRight W t (j+1)
  after_force : ∀ j : ℤ, ∀ r ∈ Ioc (liftedForce W g t j) (liftedDriver W t (j+1)),
    radialCoverInv W t r ∉ liftedLeft W t j

/-- The old interval has image in both adjacent side unions. -/
theorem PeriodicFrontier.interval_left {W g : Angle} {t : ℝ≥0} (h : PeriodicFrontier W g t)
    (j : ℤ) {r : ℝ} (hr : r ∈ Icc (liftedDriver W t j) (liftedDriver W t (j+1))) :
    radialCoverInv W t r ∈ liftedLeft W t (j+1) := by
  rcases h.interval_image j hr with (hK | ⟨v,hv,he⟩) | hK'
  · exact liftedStrand_subset_left (by omega) hK
  · exact Or.inl ⟨v,hv.2,he⟩
  · exact liftedStrand_subset_left le_rfl hK'

theorem PeriodicFrontier.interval_right {W g : Angle} {t : ℝ≥0} (h : PeriodicFrontier W g t)
    (j : ℤ) {r : ℝ} (hr : r ∈ Icc (liftedDriver W t j) (liftedDriver W t (j+1))) :
    radialCoverInv W t r ∈ liftedRight W t j := by
  rcases h.interval_image j hr with (hK | ⟨v,hv,he⟩) | hK'
  · exact liftedStrand_subset_right le_rfl hK
  · exact Or.inl ⟨v,hv.1,he⟩
  · exact liftedStrand_subset_right (by omega) hK'

/-- Two adjacent old intervals are jointly injective on the last part of
one and the part of the next beyond its intervening force. -/
theorem PeriodicFrontier.injOn_adjacent_right {W g : Angle} {t : ℝ≥0} (h : PeriodicFrontier W g t)
    {j : ℤ} {a b : ℝ} (ha : liftedDriver W t j ≤ a) (ha' : a ≤ liftedDriver W t (j+1))
    (hb : liftedForce W g t (j+1) < b) (hb' : b ≤ liftedDriver W t (j+2))
    (hgap : 0 ≤ g t) :
    InjOn (fun r : ℝ => radialCoverInv W t r)
      (Icc a (liftedDriver W t (j+1)) ∪ Icc b (liftedDriver W t (j+2))) := by
  have hforce : b ≥ liftedDriver W t (j+1) := le_trans (by dsimp [liftedForce]; linarith) hb.le
  have hsucc : j+1+1 = j+2 := by ring
  have hd (r v : ℝ) (hr : r ∈ Icc a (liftedDriver W t (j+1)))
      (hv : v ∈ Icc b (liftedDriver W t (j+2))) : radialCoverInv W t r ≠ radialCoverInv W t v := by
    have hrL := h.interval_left j ⟨ha.trans hr.1,hr.2⟩
    have hvL := h.after_force (j+1) v ⟨hb.trans_le hv.1,by rw [hsucc]; exact hv.2⟩
    exact fun he => hvL (he ▸ hrL)
  intro r hr v hv he
  rcases hr with hr | hr <;> rcases hv with hv | hv
  · exact h.interval_inj j ⟨ha.trans hr.1,hr.2⟩ ⟨ha.trans hv.1,hv.2⟩ he
  · exact (hd r v hr hv he).elim
  · exact (hd v r hv hr he.symm).elim
  · apply h.interval_inj (j+1) _ _ he
    · exact ⟨hforce.trans hr.1,by rw [hsucc]; exact hr.2⟩
    · exact ⟨hforce.trans hv.1,by rw [hsucc]; exact hv.2⟩

/-- The exact normalized inverse at capacity zero is the identity on the
closed lifted half-plane. -/
theorem radialCoverInv_zero {W : Angle} (hW : Continuous W) (hg : diskGenerated W 0)
    {z : ℂ} (hz : 0 ≤ z.im) : radialCoverInv W 0 z = z := by
  have h := radialCoverInv_norm_sub_le hW hg (ε := 0) (by norm_num)
    (fun w hw => by rw [N20_2.radialInv_time_zero hg (subset_closure hw),sub_self,norm_zero]) hz
  have hh : ‖radialCoverInv W 0 z-z‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hh)

/-- A deck strand before any growth is precisely its initial driver. -/
theorem liftedStrand_zero {W : Angle} (hW : Continuous W) (hg : diskGenerated W 0) (j : ℤ) :
    liftedStrand W 0 j = {(liftedDriver W 0 j : ℂ)} := by
  unfold liftedStrand
  rw [Icc_self,image_singleton,radialCoverTip_zero hW hg]
  simp [liftedDriver]

/-- The initial left collection adds no points to its real shore. -/
theorem liftedLeft_zero {W : Angle} (hW : Continuous W) (hg : diskGenerated W 0) (j : ℤ) :
    liftedLeft W 0 j = Complex.ofReal '' Iic (liftedDriver W 0 j) := by
  apply Subset.antisymm
  · rintro z (hz | hz)
    · exact hz
    · obtain ⟨i,hi⟩ := mem_iUnion.1 hz
      rw [liftedStrand_zero hW hg] at hi
      refine ⟨liftedDriver W 0 i.1,?_,hi.symm⟩
      have he : (i.1 : ℝ) ≤ j := by exact_mod_cast i.2
      change liftedDriver W 0 i.1 ≤ liftedDriver W 0 j
      dsimp [liftedDriver]
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 he)]
  · exact subset_union_left

theorem liftedRight_zero {W : Angle} (hW : Continuous W) (hg : diskGenerated W 0) (j : ℤ) :
    liftedRight W 0 j = Complex.ofReal '' Ici (liftedDriver W 0 j) := by
  apply Subset.antisymm
  · rintro z (hz | hz)
    · exact hz
    · obtain ⟨i,hi⟩ := mem_iUnion.1 hz
      rw [liftedStrand_zero hW hg] at hi
      refine ⟨liftedDriver W 0 i.1,?_,hi.symm⟩
      have he : (j : ℝ) ≤ i.1 := by exact_mod_cast i.2
      change liftedDriver W 0 j ≤ liftedDriver W 0 i.1
      dsimp [liftedDriver]
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 he)]
  · exact subset_union_left

/-- The periodic frontier invariant starts from the identity. -/
theorem periodicFrontier_zero {W g : Angle} (hW : Continuous W) (hg : diskGenerated W 0)
    (hgap : g 0 ∈ Icc (0 : ℝ) (2*π)) : PeriodicFrontier W g 0 := by
  have hread (r : ℝ) : radialCoverInv W 0 r = (r : ℂ) := radialCoverInv_zero hW hg (by simp)
  constructor
  · rw [Icc_self]; exact injOn_singleton _ _
  · intro j r hr v hv he
    simp only [hread] at he
    exact_mod_cast he
  · intro j r hr
    change radialCoverInv W 0 r ∈ _
    rw [hread]
    exact Or.inl (Or.inr ⟨r,hr,rfl⟩)
  · intro j r hr
    rw [hread,liftedRight_zero hW hg]
    rintro ⟨v,hv,he⟩
    have he' : v = r := by exact_mod_cast he
    rw [he'] at hv
    have h : liftedForce W g 0 j ≤ liftedDriver W 0 (j+1) := by
      dsimp [liftedForce,liftedDriver]
      push_cast
      linarith [hgap.2]
    exact (not_le_of_gt (hr.2.trans_le h)) hv
  · intro j r hr
    rw [hread,liftedLeft_zero hW hg]
    rintro ⟨v,hv,he⟩
    have he' : v = r := by exact_mod_cast he
    rw [he'] at hv
    have h : liftedDriver W 0 j ≤ liftedForce W g 0 j := by dsimp [liftedForce]; linarith [hgap.1]
    exact (not_le_of_gt (h.trans_lt hr.1)) hv

end IGBlueprint.Lib.N23_1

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
