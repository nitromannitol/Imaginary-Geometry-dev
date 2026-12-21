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
#print axioms IGBlueprint.Lib.N23_1.liftedStrand_subset_left
#print axioms IGBlueprint.Lib.N23_1.liftedStrand_subset_right
#print axioms IGBlueprint.Lib.N23_1.liftedLeft_mono
#print axioms IGBlueprint.Lib.N23_1.liftedRight_antitone
#print axioms IGBlueprint.Lib.N23_1.radialCoverTip_add
#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_interior_not_strand
#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_interior_not_real
#print axioms IGBlueprint.Lib.N23_1.liftedStrand_add
#print axioms IGBlueprint.Lib.N23_1.PeriodicFrontier.interval_left
#print axioms IGBlueprint.Lib.N23_1.PeriodicFrontier.interval_right
#print axioms IGBlueprint.Lib.N23_1.PeriodicFrontier.injOn_adjacent_right
#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_zero
#print axioms IGBlueprint.Lib.N23_1.liftedStrand_zero
#print axioms IGBlueprint.Lib.N23_1.liftedLeft_zero
#print axioms IGBlueprint.Lib.N23_1.liftedRight_zero
#print axioms IGBlueprint.Lib.N23_1.periodicFrontier_zero
