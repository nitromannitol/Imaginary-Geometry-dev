import IGBlueprint.Lib.N77_4Arc
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N15_1Screen
import IGBlueprint.Lib.N1_1LiftChart

/-! Node 77.4: the ribbons. The band between two crossing arcs of the strip `0 < re < m` is a Jordan
domain; with a smaller band inside and a model arc in it, this gives every field asked of a ribbon. -/

set_option autoImplicit false
open Set Metric Filter Topology InteractingSLE InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N77_4Band

open IGBlueprint.Lib.N29_1

/-- A simple arc crossing the strip from height `y0` to height `y1`. -/
structure Cross (m y0 y1 : ℝ) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt ((y0 : ℂ) * Complex.I)
  finish : c.finish = pt ((m : ℂ) + (y1 : ℂ) * Complex.I)
  inside : c.openTrace ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m}

/-- The arc with the two horizontal rays. -/
def extSet (m y0 y1 : ℝ) (c : Curve) : Set ℂ :=
  {z : ℂ | z.re ≤ 0 ∧ z.im = y0} ∪ pt ⁻¹' c.trace ∪ {z : ℂ | m ≤ z.re ∧ z.im = y1}

/-- `f` is a proper line with the arc and the two rays as its range. -/
structure Line (m y0 y1 : ℝ) (c : Curve) (f : ℝ → ℂ) : Prop where
  cross : Cross m y0 y1 c
  proper : ProperLine f
  range_eq : range f = extSet m y0 y1 c

/-- The part of the strip between two lines. -/
def Band (m : ℝ) (f f' : ℝ → ℂ) : Set ℂ := upSet f ∩ downSet f' ∩ {z : ℂ | z.re ∈ Ioo 0 m}

/-- The two boundary lines of the strip. -/
def walls (m : ℝ) : Set Sph := pt '' {z : ℂ | z.re = 0} ∪ pt '' {z : ℂ | z.re = m}

/-- The open segments of the walls between two heights on each side. -/
def flanks (m y0 y0' y1 y1' : ℝ) : Set ℂ :=
  {z : ℂ | z.re = 0 ∧ z.im ∈ Ioo y0 y0'} ∪ {z : ℂ | z.re = m ∧ z.im ∈ Ioo y1 y1'}

private theorem wall0_re (y : ℝ) : ((y : ℂ) * Complex.I).re = 0 := by simp
private theorem wall0_im (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp
private theorem wall1_re (m y : ℝ) : ((m : ℂ) + (y : ℂ) * Complex.I).re = m := by simp
private theorem wall1_im (m y : ℝ) : ((m : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

private theorem eq_wall0 {z : ℂ} (h : z.re = 0) : z = (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [h]

private theorem eq_wall1 {m : ℝ} {z : ℂ} (h : z.re = m) : z = (m : ℂ) + (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [h]

private theorem run_eq_iccExtend (c : Curve) : c.run = IccExtend (zero_le_one' ℝ) c.rep := by
  funext t
  unfold Curve.run
  by_cases h : t ∈ unitInterval
  · rw [dif_pos h, IccExtend_of_mem _ _ h]
  · rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, IccExtend_of_le_left _ _ h0.le]; rfl
    · have h1 : 1 ≤ t := le_of_lt (lt_of_not_ge fun h1 => h ⟨le_of_not_gt h0, h1⟩)
      rw [if_neg h0, IccExtend_of_right_le _ _ h1]; rfl

private theorem continuous_run (c : Curve) : Continuous c.run := by
  rw [run_eq_iccExtend]; exact c.rep.continuous.Icc_extend'

section cross
variable {m y0 y1 : ℝ} {c : Curve}

/-- Every point of the arc is an end or lies in the open strip. -/
theorem Cross.mem (h : Cross m y0 y1 c) {x : Sph} (hx : x ∈ c.trace) :
    x = pt ((y0 : ℂ) * Complex.I) ∨ x = pt ((m : ℂ) + (y1 : ℂ) * Complex.I) ∨
      x ∈ pt '' {z : ℂ | z.re ∈ Ioo 0 m} := by
  obtain ⟨t, ht, rfl⟩ := hx
  rcases eq_or_lt_of_le ht.1 with e | h0
  · exact Or.inl (by rw [← e]; exact h.start)
  rcases eq_or_lt_of_le ht.2 with e | h1
  · exact Or.inr (Or.inl (by rw [e]; exact h.finish))
  exact Or.inr (Or.inr (h.inside ⟨t, ⟨h0, h1⟩, rfl⟩))

theorem Cross.mem_pt (h : Cross m y0 y1 c) {z : ℂ} (hz : pt z ∈ c.trace) :
    z = (y0 : ℂ) * Complex.I ∨ z = (m : ℂ) + (y1 : ℂ) * Complex.I ∨ z.re ∈ Ioo 0 m := by
  rcases h.mem hz with e | e | ⟨w, hw, e⟩
  · exact Or.inl (OnePoint.coe_injective e)
  · exact Or.inr (Or.inl (OnePoint.coe_injective e))
  · exact Or.inr (Or.inr (by rw [← OnePoint.coe_injective e]; exact hw))

theorem Cross.re_mem (h : Cross m y0 y1 c) (hm : 0 < m) {z : ℂ} (hz : pt z ∈ c.trace) :
    z.re ∈ Icc 0 m := by
  rcases h.mem_pt hz with rfl | rfl | h'
  · rw [wall0_re]; exact ⟨le_rfl, hm.le⟩
  · rw [wall1_re]; exact ⟨hm.le, le_rfl⟩
  · exact Ioo_subset_Icc_self h'

/-- The arc in plane coordinates. -/
noncomputable def path (c : Curve) (t : ℝ) : ℂ := value (c.run t)

theorem Cross.pt_path (h : Cross m y0 y1 c) {t : ℝ} (ht : t ∈ unitInterval) :
    pt (path c t) = c.run t := by
  have : ∃ z : ℂ, c.run t = pt z := by
    rcases h.mem (mem_image_of_mem c.run ht) with e | e | ⟨w, -, e⟩
    exacts [⟨_, e⟩, ⟨_, e⟩, ⟨w, e.symm⟩]
  obtain ⟨z, hz⟩ := this
  unfold path
  rw [hz]; rfl

theorem Cross.isArc (h : Cross m y0 y1 c) (hm : 0 < m) :
    IsArcFrom (path c) ((y0 : ℂ) * Complex.I) ((m : ℂ) + (y1 : ℂ) * Complex.I) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    exact (continuous_run c).continuousOn.congr fun t ht => h.pt_path ht
  · intro a ha b hb e
    exact h.simple ha hb (by rw [← h.pt_path ha, ← h.pt_path hb, e])
  · unfold path
    rw [show c.run 0 = _ from h.start]; rfl
  · unfold path
    rw [show c.run 1 = _ from h.finish]; rfl

theorem Cross.image_path (h : Cross m y0 y1 c) : arc (path c) = pt ⁻¹' c.trace := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    show pt (path c t) ∈ c.trace
    rw [h.pt_path ht]; exact mem_image_of_mem _ ht
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ht, ?_⟩
    have := h.pt_path ht
    rw [e] at this
    exact OnePoint.coe_injective this

end cross

section line
variable {m y0 y1 : ℝ} {c : Curve} {f : ℝ → ℂ}

theorem Line.trace_mem (h : Line m y0 y1 c f) {z : ℂ} (hz : pt z ∈ c.trace) : z ∈ range f := by
  rw [h.range_eq]; exact Or.inl (Or.inr hz)

/-- On the closed strip the line is the arc. -/
theorem Line.mem_trace (h : Line m y0 y1 c f) {z : ℂ} (hz : z ∈ range f) (h0 : 0 ≤ z.re)
    (h1 : z.re ≤ m) : pt z ∈ c.trace := by
  rw [h.range_eq] at hz
  rcases hz with (⟨a, b⟩ | hz) | ⟨a, b⟩
  · have e : z = (y0 : ℂ) * Complex.I := by rw [eq_wall0 (le_antisymm a h0), b]
    rw [e, ← h.cross.start]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
  · exact hz
  · have e : z = (m : ℂ) + (y1 : ℂ) * Complex.I := by rw [eq_wall1 (le_antisymm h1 a), b]
    rw [e, ← h.cross.finish]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩

/-- The points of the walls on the line are its two ends. -/
theorem Line.wall0 (h : Line m y0 y1 c f) (hm : 0 < m) {y : ℝ} (hy : (y : ℂ) * Complex.I ∈ range f) :
    y = y0 := by
  have h' := h.mem_trace hy (by rw [wall0_re]) (by rw [wall0_re]; exact hm.le)
  rcases h.cross.mem_pt h' with e | e | e
  · simpa using congrArg Complex.im e
  · have := congrArg Complex.re e
    rw [wall0_re, wall1_re] at this
    linarith
  · rw [wall0_re] at e
    exact absurd e.1 (lt_irrefl _)

theorem Line.wall1 (h : Line m y0 y1 c f) (hm : 0 < m) {y : ℝ}
    (hy : (m : ℂ) + (y : ℂ) * Complex.I ∈ range f) : y = y1 := by
  have h' := h.mem_trace hy (by rw [wall1_re]; exact hm.le) (by rw [wall1_re])
  rcases h.cross.mem_pt h' with e | e | e
  · have := congrArg Complex.re e
    rw [wall1_re, wall0_re] at this
    linarith
  · simpa using congrArg Complex.im e
  · rw [wall1_re] at e
    exact absurd e.2 (lt_irrefl _)

theorem Line.up0 (h : Line m y0 y1 c f) (hm : 0 < m) {y : ℝ} (hy : y0 < y) :
    (y : ℂ) * Complex.I ∈ upSet f := by
  refine h.proper.mem_upSet_of_ray fun t ht hc => ?_
  have e : (y : ℂ) * Complex.I + (t : ℂ) * Complex.I = ((y + t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e] at hc
  linarith [h.wall0 hm hc]

theorem Line.down0 (h : Line m y0 y1 c f) (hm : 0 < m) {y : ℝ} (hy : y < y0) :
    (y : ℂ) * Complex.I ∈ downSet f := by
  refine h.proper.mem_downSet_of_ray fun t ht hc => ?_
  have e : (y : ℂ) * Complex.I - (t : ℂ) * Complex.I = ((y - t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e] at hc
  linarith [h.wall0 hm hc]

theorem Line.up1 (h : Line m y0 y1 c f) (hm : 0 < m) {y : ℝ} (hy : y1 < y) :
    (m : ℂ) + (y : ℂ) * Complex.I ∈ upSet f := by
  refine h.proper.mem_upSet_of_ray fun t ht hc => ?_
  have e : (m : ℂ) + (y : ℂ) * Complex.I + (t : ℂ) * Complex.I =
      (m : ℂ) + ((y + t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e] at hc
  linarith [h.wall1 hm hc]

theorem Line.down1 (h : Line m y0 y1 c f) (hm : 0 < m) {y : ℝ} (hy : y < y1) :
    (m : ℂ) + (y : ℂ) * Complex.I ∈ downSet f := by
  refine h.proper.mem_downSet_of_ray fun t ht hc => ?_
  have e : (m : ℂ) + (y : ℂ) * Complex.I - (t : ℂ) * Complex.I =
      (m : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e] at hc
  linarith [h.wall1 hm hc]

theorem Line.open_up (h : Line m y0 y1 c f) : IsOpen (upSet f) := by
  obtain ⟨hU, -⟩ := h.proper.sides
  exact hU

theorem Line.open_down (h : Line m y0 y1 c f) : IsOpen (downSet f) := by
  obtain ⟨-, hD, -⟩ := h.proper.sides
  exact hD

theorem Line.disj (h : Line m y0 y1 c f) : Disjoint (upSet f) (downSet f) := by
  obtain ⟨-, -, hd, -⟩ := h.proper.sides
  exact hd

theorem Line.cover (h : Line m y0 y1 c f) : upSet f ∪ downSet f = (range f)ᶜ := by
  obtain ⟨-, -, -, hc, -⟩ := h.proper.sides
  exact hc

theorem Line.pre_up (h : Line m y0 y1 c f) : IsPreconnected (upSet f) := by
  obtain ⟨-, -, -, -, hp, -⟩ := h.proper.sides
  exact (show IsPreconnected (upSet f) from by first | exact hp | exact hp.isPreconnected)

theorem Line.pre_down (h : Line m y0 y1 c f) : IsPreconnected (downSet f) := by
  obtain ⟨-, -, -, -, -, hp, -⟩ := h.proper.sides
  exact (show IsPreconnected (downSet f) from by first | exact hp | exact hp.isPreconnected)

theorem Line.not_range_of_up (h : Line m y0 y1 c f) {z : ℂ} (hz : z ∈ upSet f) : z ∉ range f := by
  have : z ∈ (range f)ᶜ := by rw [← h.cover]; exact Or.inl hz
  exact this

theorem Line.not_range_of_down (h : Line m y0 y1 c f) {z : ℂ} (hz : z ∈ downSet f) : z ∉ range f := by
  have : z ∈ (range f)ᶜ := by rw [← h.cover]; exact Or.inr hz
  exact this

theorem Line.closure_up (h : Line m y0 y1 c f) : closure (upSet f) ⊆ upSet f ∪ range f := by
  intro z hz
  have h1 : z ∉ downSet f := fun hd => by
    obtain ⟨w, hwd, hwu⟩ := mem_closure_iff.1 hz _ h.open_down hd
    exact h.disj.le_bot ⟨hwu, hwd⟩
  by_cases h2 : z ∈ range f
  · exact Or.inr h2
  have : z ∈ upSet f ∪ downSet f := by rw [h.cover]; exact h2
  exact Or.inl (this.resolve_right h1)

theorem Line.closure_down (h : Line m y0 y1 c f) : closure (downSet f) ⊆ downSet f ∪ range f := by
  intro z hz
  have h1 : z ∉ upSet f := fun hu => by
    obtain ⟨w, hwu, hwd⟩ := mem_closure_iff.1 hz _ h.open_up hu
    exact h.disj.le_bot ⟨hwu, hwd⟩
  by_cases h2 : z ∈ range f
  · exact Or.inr h2
  have : z ∈ upSet f ∪ downSet f := by rw [h.cover]; exact h2
  exact Or.inl (this.resolve_left h1)

end line

/-- Two disjoint lines, the first starting and ending lower. -/
structure Below (m y0 y1 y0' y1' : ℝ) (c c' : Curve) (f f' : ℝ → ℂ) : Prop where
  lo : Line m y0 y1 c f
  hi : Line m y0' y1' c' f'
  h0 : y0 < y0'
  h1 : y1 < y1'
  disj : Disjoint (range f) (range f')

section below
variable {m y0 y1 y0' y1' : ℝ} {c c' : Curve} {f f' : ℝ → ℂ}

theorem Below.range_lo (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) : range f ⊆ downSet f' := by
  have hsub : range f ⊆ downSet f' ∪ upSet f' := by
    rw [union_comm, h.hi.cover]
    exact disjoint_left.1 h.disj
  refine (isPreconnected_range h.lo.proper.cont).subset_left_of_subset_union h.hi.open_down
    h.hi.open_up h.hi.disj.symm hsub ?_
  refine ⟨(y0 : ℂ) * Complex.I, ?_, h.hi.down0 hm h.h0⟩
  rw [h.lo.range_eq]
  exact Or.inl (Or.inl ⟨by rw [wall0_re], wall0_im _⟩)

theorem Below.range_hi (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) : range f' ⊆ upSet f := by
  have hsub : range f' ⊆ upSet f ∪ downSet f := by
    rw [h.lo.cover]
    exact disjoint_right.1 h.disj
  refine (isPreconnected_range h.hi.proper.cont).subset_left_of_subset_union h.lo.open_up
    h.lo.open_down h.lo.disj hsub ?_
  refine ⟨(y0' : ℂ) * Complex.I, ?_, h.lo.up0 hm h.h0⟩
  rw [h.hi.range_eq]
  exact Or.inl (Or.inl ⟨by rw [wall0_re], wall0_im _⟩)

theorem Below.up_mono (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) : upSet f' ⊆ upSet f := by
  have hsub : upSet f' ⊆ upSet f ∪ downSet f := by
    rw [h.lo.cover]
    intro z hz hr
    exact h.hi.disj.le_bot ⟨hz, h.range_lo hm hr⟩
  refine h.hi.pre_up.subset_left_of_subset_union h.lo.open_up h.lo.open_down h.lo.disj hsub ?_
  refine ⟨((max y0' y0 + 1 : ℝ) : ℂ) * Complex.I, h.hi.up0 hm ?_, h.lo.up0 hm ?_⟩
  · linarith [le_max_left y0' y0]
  · linarith [le_max_right y0' y0]

theorem Below.down_mono (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) :
    downSet f ⊆ downSet f' := by
  have hsub : downSet f ⊆ downSet f' ∪ upSet f' := by
    rw [union_comm, h.hi.cover]
    intro z hz hr
    exact h.lo.disj.le_bot ⟨h.range_hi hm hr, hz⟩
  refine h.lo.pre_down.subset_left_of_subset_union h.hi.open_down h.hi.open_up h.hi.disj.symm
    hsub ?_
  refine ⟨((min y0 y0' - 1 : ℝ) : ℂ) * Complex.I, h.lo.down0 hm ?_, h.hi.down0 hm ?_⟩
  · linarith [min_le_left y0 y0']
  · linarith [min_le_right y0 y0']

theorem Below.isOpen_band (h : Below m y0 y1 y0' y1' c c' f f') : IsOpen (Band m f f') :=
  (h.lo.open_up.inter h.hi.open_down).inter (isOpen_Ioo.preimage Complex.continuous_re)

theorem Below.near0 (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioo y0 y0') :
    ∃ ρ > 0, ρ < m ∧ ∀ z ∈ ball ((y : ℂ) * Complex.I) ρ, 0 < z.re → z ∈ Band m f f' := by
  have ho : IsOpen (upSet f ∩ downSet f') := h.lo.open_up.inter h.hi.open_down
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho _ ⟨h.lo.up0 hm hy.1, h.hi.down0 hm hy.2⟩
  refine ⟨min r (m / 2), lt_min hr (by positivity), (min_le_right _ _).trans_lt (by linarith),
    fun z hz h0 => ⟨hsub (ball_subset_ball (min_le_left _ _) hz), h0, ?_⟩⟩
  have h1 := (Complex.abs_re_le_norm (z - (y : ℂ) * Complex.I)).trans_lt
    (show ‖z - (y : ℂ) * Complex.I‖ < min r (m / 2) by rwa [← dist_eq_norm, ← mem_ball])
  rw [Complex.sub_re, wall0_re, sub_zero] at h1
  linarith [le_abs_self z.re, min_le_right r (m / 2)]

theorem Below.near1 (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioo y1 y1') :
    ∃ ρ > 0, ρ < m ∧ ∀ z ∈ ball ((m : ℂ) + (y : ℂ) * Complex.I) ρ, z.re < m → z ∈ Band m f f' := by
  have ho : IsOpen (upSet f ∩ downSet f') := h.lo.open_up.inter h.hi.open_down
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho _ ⟨h.lo.up1 hm hy.1, h.hi.down1 hm hy.2⟩
  refine ⟨min r (m / 2), lt_min hr (by positivity), (min_le_right _ _).trans_lt (by linarith),
    fun z hz h0 => ⟨hsub (ball_subset_ball (min_le_left _ _) hz), ?_, h0⟩⟩
  have h1 := (Complex.abs_re_le_norm (z - ((m : ℂ) + (y : ℂ) * Complex.I))).trans_lt
    (show ‖z - ((m : ℂ) + (y : ℂ) * Complex.I)‖ < min r (m / 2) by rwa [← dist_eq_norm, ← mem_ball])
  rw [Complex.sub_re, wall1_re] at h1
  linarith [neg_abs_le (z.re - m), min_le_right r (m / 2)]

theorem Below.band_nonempty (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) :
    (Band m f f').Nonempty := by
  obtain ⟨y, hy⟩ := exists_between h.h0
  obtain ⟨ρ, hρ, -, hb⟩ := h.near0 hm hy
  refine ⟨(y : ℂ) * Complex.I + ((ρ / 2 : ℝ) : ℂ), hb _ ?_ (by simp; linarith)⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith

theorem Below.band_bounded (h : Below m y0 y1 y0' y1' c c' f f') : Bornology.IsBounded (Band m f f') := by
  obtain ⟨H, hH⟩ := h.lo.proper.exists_im_bound 0 m
  obtain ⟨H', hH'⟩ := h.hi.proper.exists_im_bound 0 m
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |m| + max H H')).subset fun z hz => ?_
  have hre : z.re ∈ Ioo 0 m := hz.2
  have him : |z.im| ≤ max H H' := by
    rw [abs_le]
    constructor
    · by_contra hc
      have : z ∈ downSet f := by
        refine h.lo.proper.mem_downSet_of_ray fun t ht ⟨s, hs⟩ => ?_
        have hsre : (f s).re = z.re := by rw [hs]; simp
        have hsim : (f s).im = z.im - t := by rw [hs]; simp
        have h1 := hH s (show (f s).re ∈ Icc 0 m by rw [hsre]; exact Ioo_subset_Icc_self hre)
        rw [hsim] at h1
        linarith [neg_abs_le (z.im - t), le_max_left H H']
      exact h.lo.disj.le_bot ⟨hz.1.1, this⟩
    · by_contra hc
      have : z ∈ upSet f' := by
        refine h.hi.proper.mem_upSet_of_ray fun t ht ⟨s, hs⟩ => ?_
        have hsre : (f' s).re = z.re := by rw [hs]; simp
        have hsim : (f' s).im = z.im + t := by rw [hs]; simp
        have h1 := hH' s (show (f' s).re ∈ Icc 0 m by rw [hsre]; exact Ioo_subset_Icc_self hre)
        rw [hsim] at h1
        linarith [le_abs_self (z.im + t), le_max_right H H']
      exact h.hi.disj.le_bot ⟨this, hz.1.2⟩
  rw [mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ him)
  rw [abs_of_pos hre.1]
  exact hre.2.le.trans (le_abs_self m)

/-- A point of the closure of the band is in the band, on one of the arcs, or on a flank. -/
theorem Below.closure_band (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) {z : ℂ}
    (hz : z ∈ closure (Band m f f')) :
    z ∈ Band m f f' ∨ pt z ∈ c.trace ∨ pt z ∈ c'.trace ∨ z ∈ flanks m y0 y0' y1 y1' := by
  have hre : z.re ∈ Icc 0 m := by
    have : closure (Band m f f') ⊆ Complex.re ⁻¹' Icc 0 m :=
      closure_minimal (fun w hw => Ioo_subset_Icc_self hw.2) (isClosed_Icc.preimage Complex.continuous_re)
    exact this hz
  have hu := h.lo.closure_up (closure_mono (fun w hw => hw.1.1) hz)
  have hd := h.hi.closure_down (closure_mono (fun w hw => hw.1.2) hz)
  by_cases a : z ∈ range f
  · exact Or.inr (Or.inl (h.lo.mem_trace a hre.1 hre.2))
  by_cases b : z ∈ range f'
  · exact Or.inr (Or.inr (Or.inl (h.hi.mem_trace b hre.1 hre.2)))
  have hu' := hu.resolve_right a
  have hd' := hd.resolve_right b
  rcases eq_or_lt_of_le hre.1 with e0 | e0
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e0.symm, ?_, ?_⟩)))
    · rcases lt_trichotomy z.im y0 with l | l | l
      · have := h.lo.down0 hm l
        rw [← eq_wall0 e0.symm] at this
        exact absurd (h.lo.disj.le_bot ⟨hu', this⟩) id
      · refine absurd ?_ a
        rw [eq_wall0 e0.symm, l, h.lo.range_eq]
        exact Or.inl (Or.inl ⟨by rw [wall0_re], wall0_im _⟩)
      · exact l
    · rcases lt_trichotomy z.im y0' with l | l | l
      · exact l
      · refine absurd ?_ b
        rw [eq_wall0 e0.symm, l, h.hi.range_eq]
        exact Or.inl (Or.inl ⟨by rw [wall0_re], wall0_im _⟩)
      · have := h.hi.up0 hm l
        rw [← eq_wall0 e0.symm] at this
        exact absurd (h.hi.disj.le_bot ⟨this, hd'⟩) id
  rcases eq_or_lt_of_le hre.2 with e1 | e1
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, ?_, ?_⟩)))
    · rcases lt_trichotomy z.im y1 with l | l | l
      · have := h.lo.down1 hm l
        rw [← eq_wall1 e1] at this
        exact absurd (h.lo.disj.le_bot ⟨hu', this⟩) id
      · refine absurd ?_ a
        rw [eq_wall1 e1, l, h.lo.range_eq]
        exact Or.inr ⟨by rw [wall1_re], wall1_im _ _⟩
      · exact l
    · rcases lt_trichotomy z.im y1' with l | l | l
      · exact l
      · refine absurd ?_ b
        rw [eq_wall1 e1, l, h.hi.range_eq]
        exact Or.inr ⟨by rw [wall1_re], wall1_im _ _⟩
      · have := h.hi.up1 hm l
        rw [← eq_wall1 e1] at this
        exact absurd (h.hi.disj.le_bot ⟨this, hd'⟩) id
  exact Or.inl ⟨⟨hu', hd'⟩, e0, e1⟩

theorem Below.flanks_closure (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) {z : ℂ}
    (hz : z ∈ flanks m y0 y0' y1 y1') : z ∈ closure (Band m f f') ∧ z ∉ Band m f f' := by
  rcases hz with ⟨e, hy⟩ | ⟨e, hy⟩
  · refine ⟨?_, fun hb => ?_⟩
    swap
    · have := hb.2.1
      rw [e] at this
      exact lt_irrefl _ this
    obtain ⟨ρ, hρ, -, hb⟩ := h.near0 hm hy
    rw [← eq_wall0 e] at hb
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set t := min ε ρ / 2 with ht
    have htpos : 0 < t := by have := lt_min hε hρ; positivity
    have htlt : t < min ε ρ := half_lt_self (lt_min hε hρ)
    have hd : dist (z + (t : ℂ)) z = t := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
    refine ⟨z + t, hb _ ?_ (by simp [e, htpos]), ?_⟩
    · rw [mem_ball, hd]; exact htlt.trans_le (min_le_right _ _)
    · rw [dist_comm, hd]; exact htlt.trans_le (min_le_left _ _)
  · refine ⟨?_, fun hb => ?_⟩
    swap
    · have := hb.2.2
      rw [e] at this
      exact lt_irrefl _ this
    obtain ⟨ρ, hρ, -, hb⟩ := h.near1 hm hy
    rw [← eq_wall1 e] at hb
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set t := min ε ρ / 2 with ht
    have htpos : 0 < t := by have := lt_min hε hρ; positivity
    have htlt : t < min ε ρ := half_lt_self (lt_min hε hρ)
    have hd : dist (z - (t : ℂ)) z = t := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos htpos]
    refine ⟨z - t, hb _ ?_ (by simp [e, htpos]), ?_⟩
    · rw [mem_ball, hd]; exact htlt.trans_le (min_le_right _ _)
    · rw [dist_comm, hd]; exact htlt.trans_le (min_le_left _ _)

/-- The band is the inside of a Jordan curve. -/
theorem Below.jordan (h : Below m y0 y1 y0' y1' c c' f f') (hm : 0 < m) :
    ∃ Γ : Set ℂ, LQGMetric.JordanMap.IsJordanCurve Γ ∧ WangWu.jordanIn Γ = Band m f f' ∧
      (∀ y ∈ Ioo y0 y0', (y : ℂ) * Complex.I ∈ Γ) ∧
      (∀ y ∈ Ioo y1 y1', (m : ℂ) + (y : ℂ) * Complex.I ∈ Γ) := by
  set A := (y0 : ℂ) * Complex.I with hA
  set B := (m : ℂ) + (y1 : ℂ) * Complex.I with hB
  set u := path c with hu
  set w := path c' with hw
  have iu : IsArcFrom u A B := h.lo.cross.isArc hm
  have iw : IsArcFrom w ((y0' : ℂ) * Complex.I) ((m : ℂ) + (y1' : ℂ) * Complex.I) :=
    h.hi.cross.isArc hm
  obtain ⟨wc, wi, w0, w1⟩ := iw
  set g1 : ℝ → ℂ := fun t => ((y0 + 3 * t * (y0' - y0) : ℝ) : ℂ) * Complex.I with hg1
  set g2 : ℝ → ℂ := fun t => w (3 * t - 1) with hg2
  set g3 : ℝ → ℂ := fun t => (m : ℂ) + ((y1' + (3 * t - 2) * (y1 - y1') : ℝ) : ℂ) * Complex.I with hg3
  set v : ℝ → ℂ := fun t => if t ≤ 1 / 3 then g1 t else if t ≤ 2 / 3 then g2 t else g3 t with hv
  have f1 : ∀ t, t ≤ 1 / 3 → v t = g1 t := fun t a => by simp only [hv, if_pos a]
  have f2 : ∀ t, 1 / 3 < t → t ≤ 2 / 3 → v t = g2 t := fun t a b => by
    simp only [hv, if_neg (not_le.2 a), if_pos b]
  have f3 : ∀ t, 2 / 3 < t → v t = g3 t := fun t a => by
    have a' : ¬t ≤ 1 / 3 := not_le.2 (lt_trans (by norm_num) a)
    simp only [hv, if_neg a', if_neg (not_le.2 a)]
  have h12 : g1 (1 / 3) = g2 (1 / 3) := by
    have e : 3 * (1 / 3 : ℝ) - 1 = 0 := by norm_num
    have e' : y0 + 3 * (1 / 3 : ℝ) * (y0' - y0) = y0' := by ring
    simp only [hg1, hg2, e, e', w0]
  have h23 : g2 (2 / 3) = g3 (2 / 3) := by
    have e : 3 * (2 / 3 : ℝ) - 1 = 1 := by norm_num
    have e' : y1' + (3 * (2 / 3 : ℝ) - 2) * (y1 - y1') = y1' := by ring
    simp only [hg2, hg3, e, e', w1]
  have c1 : Continuous g1 := by fun_prop
  have c3 : Continuous g3 := by fun_prop
  have hc1 : ContinuousOn v (Icc 0 (1 / 3)) := c1.continuousOn.congr fun t ht => f1 t ht.2
  have hc2 : ContinuousOn v (Icc (1 / 3) (2 / 3)) := by
    have : ContinuousOn g2 (Icc (1 / 3) (2 / 3)) :=
      wc.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine this.congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with e | l
    · rw [← e, f1 _ le_rfl, h12]
    · exact f2 t l ht.2
  have hc3 : ContinuousOn v (Icc (2 / 3) 1) := by
    refine c3.continuousOn.congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with e | l
    · rw [← e, f2 _ (by norm_num) le_rfl, h23]
    · exact f3 t l
  have hvc : ContinuousOn v (Icc 0 1) := by
    have k := (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).union_of_isClosed hc3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at k
  have d0 : y0' - y0 ≠ 0 := (sub_pos.2 h.h0).ne'
  have d1 : y1 - y1' ≠ 0 := (sub_neg.2 h.h1).ne
  have mid : ∀ t, 1 / 3 < t → t ≤ 2 / 3 → 3 * t - 1 ∈ Ioc (0 : ℝ) 1 ∧ v t = w (3 * t - 1) :=
    fun t a b => ⟨⟨by linarith, by linarith⟩, f2 t a b⟩
  have icc : ∀ {s : ℝ}, s ∈ Ioc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 := fun hs => Ioc_subset_Icc_self hs
  -- the middle piece leaves the first wall and reaches the second only at its end
  have wre : ∀ s ∈ Ioc (0 : ℝ) 1, (w s).re ≠ 0 := by
    intro s hs e
    have ht : pt (w s) ∈ c'.trace := by
      rw [hw, h.hi.cross.pt_path (icc hs)]; exact mem_image_of_mem _ (icc hs)
    have hr := h.hi.trace_mem ht
    rw [eq_wall0 e] at hr
    have := h.hi.wall0 hm hr
    have e' : w s = w 0 := by rw [w0, eq_wall0 e, this]
    exact hs.1.ne' (wi (icc hs) ⟨le_rfl, zero_le_one⟩ e')
  have wfin : ∀ s ∈ Icc (0 : ℝ) 1, (w s).re = m → s = 1 := by
    intro s hs e
    have ht : pt (w s) ∈ c'.trace := by
      rw [hw, h.hi.cross.pt_path hs]; exact mem_image_of_mem _ hs
    have hr := h.hi.trace_mem ht
    rw [eq_wall1 e] at hr
    have := h.hi.wall1 hm hr
    have e' : w s = w 1 := by rw [w1, eq_wall1 e, this]
    exact wi hs ⟨zero_le_one, le_rfl⟩ e'
  have x12 : ∀ s t, s ≤ 1 / 3 → 1 / 3 < t → t ≤ 2 / 3 → v s ≠ v t := by
    intro s t a b b' e
    obtain ⟨p, q⟩ := mid t b b'
    rw [f1 s a, q] at e
    exact wre _ p (by rw [← e]; exact wall0_re _)
  have x13 : ∀ s t, s ≤ 1 / 3 → 2 / 3 < t → v s ≠ v t := by
    intro s t a b e
    rw [f1 s a, f3 t b] at e
    have := congrArg Complex.re e
    simp only [hg1, hg3, wall0_re, wall1_re] at this
    linarith
  have x23 : ∀ s t, 1 / 3 < s → s ≤ 2 / 3 → 2 / 3 < t → t ≤ 1 → v s ≠ v t := by
    intro s t a a' b b' e
    obtain ⟨p, q⟩ := mid s a a'
    rw [q, f3 t b] at e
    have h1 : 3 * s - 1 = 1 := wfin _ (icc p) (by rw [e]; exact wall1_re _ _)
    rw [h1, w1] at e
    have h2 := congrArg Complex.im e
    simp only [hg3, wall1_im] at h2
    have : (3 * t - 2) * (y1 - y1') < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (sub_neg.2 h.h1)
    linarith
  have hvi : InjOn v (Icc 0 1) := by
    intro s hs t ht e
    rcases le_or_gt s (1 / 3) with a | a
    · rcases le_or_gt t (1 / 3) with b | b
      · rw [f1 s a, f1 t b] at e
        have k := congrArg Complex.im e
        simp only [hg1, wall0_im] at k
        have := mul_right_cancel₀ d0 (add_left_cancel k)
        linarith
      · rcases le_or_gt t (2 / 3) with b' | b'
        · exact absurd e (x12 s t a b b')
        · exact absurd e (x13 s t a b')
    · rcases le_or_gt s (2 / 3) with a' | a'
      · rcases le_or_gt t (1 / 3) with b | b
        · exact absurd e.symm (x12 t s b a a')
        · rcases le_or_gt t (2 / 3) with b' | b'
          · obtain ⟨p, q⟩ := mid s a a'
            obtain ⟨p', q'⟩ := mid t b b'
            rw [q, q'] at e
            have := wi (icc p) (icc p') e
            linarith
          · exact absurd e (x23 s t a a' b' ht.2)
      · rcases le_or_gt t (1 / 3) with b | b
        · exact absurd e.symm (x13 t s b a')
        · rcases le_or_gt t (2 / 3) with b' | b'
          · exact absurd e.symm (x23 t s b b' a' hs.2)
          · rw [f3 s a', f3 t b'] at e
            have k := congrArg Complex.im e
            simp only [hg3, wall1_im] at k
            have := mul_right_cancel₀ d1 (add_left_cancel k)
            linarith
  have v0 : v 0 = A := by
    rw [f1 0 (by norm_num)]
    simp only [hg1, hA, mul_zero, zero_mul, add_zero]
  have v1 : v 1 = B := by
    have e : y1' + (3 * (1 : ℝ) - 2) * (y1 - y1') = y1 := by ring
    rw [f3 1 (by norm_num)]
    simp only [hg3, e, hB]
  have iv : IsArcFrom v A B := ⟨hvc, hvi, v0, v1⟩
  -- the common points of the two arcs are their ends
  have inter : arc u ∩ arc v ⊆ {A, B} := by
    rintro z ⟨⟨s, hs, rfl⟩, t, ht, e⟩
    have hz : pt (u s) ∈ c.trace := by
      rw [hu, h.lo.cross.pt_path hs]; exact mem_image_of_mem _ hs
    have hr := h.lo.trace_mem hz
    rcases le_or_gt t (1 / 3) with a | a
    · have e' : (u s).re = 0 := by rw [← e, f1 t a]; exact wall0_re _
      rw [eq_wall0 e'] at hr
      exact Or.inl (by rw [eq_wall0 e', h.lo.wall0 hm hr])
    rcases le_or_gt t (2 / 3) with a' | a'
    · obtain ⟨p, q⟩ := mid t a a'
      have hz' : pt (u s) ∈ c'.trace := by
        rw [← e, q, hw, h.hi.cross.pt_path (icc p)]; exact mem_image_of_mem _ (icc p)
      exact absurd (h.disj.le_bot ⟨hr, h.hi.trace_mem hz'⟩) id
    · have e' : (u s).re = m := by rw [← e, f3 t a']; exact wall1_re _ _
      rw [eq_wall1 e'] at hr
      exact Or.inr (mem_singleton_iff.2 (by rw [eq_wall1 e', h.lo.wall1 hm hr]))
  set Γ := arc u ∪ arc v with hΓ
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ := isJordanCurve_arc_union iu iv inter
  have seg0 : ∀ y ∈ Icc y0 y0', (y : ℂ) * Complex.I ∈ arc v := by
    intro y hy
    set t := (y - y0) / (y0' - y0) / 3 with ht
    have p : 0 ≤ (y - y0) / (y0' - y0) := div_nonneg (by linarith [hy.1]) (sub_pos.2 h.h0).le
    have q : (y - y0) / (y0' - y0) ≤ 1 := (div_le_one (sub_pos.2 h.h0)).2 (by linarith [hy.2])
    have a : t ≤ 1 / 3 := by rw [ht]; linarith
    refine ⟨t, ⟨by rw [ht]; linarith, a.trans (by norm_num)⟩, ?_⟩
    have e : y0 + 3 * t * (y0' - y0) = y := by rw [ht]; field_simp; ring
    rw [f1 t a]
    simp only [hg1, e]
  have seg1 : ∀ y ∈ Icc y1 y1', (m : ℂ) + (y : ℂ) * Complex.I ∈ arc v := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with k | k
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [v1, hB, k]
    set t := ((y1' - y) / (y1' - y1) + 2) / 3 with ht
    have hd : 0 < y1' - y1 := sub_pos.2 h.h1
    have p : 0 ≤ (y1' - y) / (y1' - y1) := div_nonneg (by linarith [hy.2]) hd.le
    have q : (y1' - y) / (y1' - y1) < 1 := (div_lt_one hd).2 (by linarith)
    have e : y1' + (3 * t - 2) * (y1 - y1') = y := by rw [ht]; field_simp; ring
    refine ⟨t, ⟨by rw [ht]; linarith, by rw [ht]; linarith⟩, ?_⟩
    rcases eq_or_lt_of_le p with k0 | k0
    · have t23 : t = 2 / 3 := by rw [ht, ← k0]; norm_num
      rw [t23, f2 _ (by norm_num) le_rfl, h23]
      rw [t23] at e
      simp only [hg3, e]
    · rw [f3 t (by rw [ht]; linarith)]
      simp only [hg3, e]
  -- the band is off the curve and its frontier is on it
  have off : Disjoint (Band m f f') Γ := by
    refine disjoint_left.2 fun z hz hΓz => ?_
    rcases hΓz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩
    · have hz' : pt (u s) ∈ c.trace := by
        rw [hu, h.lo.cross.pt_path hs]; exact mem_image_of_mem _ hs
      exact h.lo.not_range_of_up hz.1.1 (h.lo.trace_mem hz')
    rcases le_or_gt t (1 / 3) with a | a
    · have := hz.2.1
      rw [f1 t a, show (g1 t).re = 0 from wall0_re _] at this
      exact lt_irrefl _ this
    rcases le_or_gt t (2 / 3) with a' | a'
    · obtain ⟨p, q⟩ := mid t a a'
      have hz' : pt (v t) ∈ c'.trace := by
        rw [q, hw, h.hi.cross.pt_path (icc p)]; exact mem_image_of_mem _ (icc p)
      exact h.hi.not_range_of_down hz.1.2 (h.hi.trace_mem hz')
    · have := hz.2.2
      rw [f3 t a', show (g3 t).re = m from wall1_re _ _] at this
      exact lt_irrefl _ this
  have front : closure (Band m f f') ⊆ Band m f f' ∪ Γ := by
    intro z hz
    rcases h.closure_band hm hz with a | a | a | (⟨e, hy⟩ | ⟨e, hy⟩)
    · exact Or.inl a
    · refine Or.inr (Or.inl ?_)
      rw [hu, h.lo.cross.image_path]; exact a
    · have : z ∈ arc w := by rw [hw, h.hi.cross.image_path]; exact a
      obtain ⟨s, hs, e⟩ := this
      refine Or.inr (Or.inr ⟨(s + 1) / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩)
      have es : 3 * ((s + 1) / 3) - 1 = s := by ring
      rcases eq_or_lt_of_le hs.1 with k | k
      · rw [← k, show ((0 : ℝ) + 1) / 3 = 1 / 3 by norm_num, f1 _ le_rfl, h12]
        simp only [hg2, show 3 * (1 / 3 : ℝ) - 1 = 0 by norm_num]
        rw [k, e]
      · rw [f2 _ (by linarith) (by linarith [hs.2])]
        simp only [hg2, es, e]
    · exact Or.inr (Or.inr (by rw [eq_wall0 e]; exact seg0 _ (Ioo_subset_Icc_self hy)))
    · exact Or.inr (Or.inr (by rw [eq_wall1 e]; exact seg1 _ (Ioo_subset_Icc_self hy)))
  have key : ∀ x ∈ Band m f f', x ∈ WangWu.jordanIn Γ ∧ WangWu.jordanIn Γ ⊆ Band m f f' := by
    intro x hx
    have hxΓ : x ∈ Γᶜ := disjoint_left.1 off hx
    have sub : connectedComponentIn Γᶜ x ⊆ Band m f f' := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union h.isOpen_band
        (isClosed_closure (s := Band m f f')).isOpen_compl
        (disjoint_compl_right_iff_subset.2 subset_closure) (fun z hz => ?_)
        ⟨x, mem_connectedComponentIn hxΓ, hx⟩
      by_cases k : z ∈ closure (Band m f f')
      · exact Or.inl ((front k).resolve_right (connectedComponentIn_subset _ _ hz))
      · exact Or.inr k
    have hbd : Bornology.IsBounded (connectedComponentIn Γᶜ x) := h.band_bounded.subset sub
    exact ⟨⟨hxΓ, hbd⟩, WangWu.connectedComponentIn_eq_jordanIn hJ hxΓ hbd ▸ sub⟩
  obtain ⟨x0, hx0⟩ := h.band_nonempty hm
  have eq : WangWu.jordanIn Γ = Band m f f' :=
    Subset.antisymm (key x0 hx0).2 fun z hz => (key z hz).1
  refine ⟨Γ, hJ, eq, fun y hy => Or.inr (seg0 y (Ioo_subset_Icc_self hy)),
    fun y hy => Or.inr (seg1 y (Ioo_subset_Icc_self hy))⟩

end below

/-- A preconnected set of the sphere in a small spherical ball about a wall point, off the walls,
stays on the side of the wall of each of its points. -/
private theorem side_component {m δ ρ s : ℝ} {p : ℂ} (hp : p.re = s) (hρ : ρ < m)
    (hs : s = 0 ∨ s = m) (hδ : sBall (pt p) δ ⊆ pt '' ball p ρ) {W : Set ℂ} (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hW : ∀ z ∈ ball p ρ, 0 < σ * (z.re - s) → z ∈ W) {z : ℂ} (hz : 0 < σ * (z.re - s)) :
    connectedComponentIn (sBall (pt p) δ \ walls m) (pt z) ⊆ pt '' W := by
  set C := connectedComponentIn (sBall (pt p) δ \ walls m) (pt z) with hC
  intro x hx
  have hzm : pt z ∈ sBall (pt p) δ \ walls m := by
    by_contra k
    rw [hC, connectedComponentIn_eq_empty k] at hx
    exact hx
  have hCsub : C ⊆ sBall (pt p) δ \ walls m := connectedComponentIn_subset _ _
  have hCr : C ⊆ range pt := fun y hy => by
    obtain ⟨w, -, e⟩ := hδ (hCsub hy).1
    exact ⟨w, e⟩
  have hpre : IsPreconnected (pt ⁻¹' C) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
    rw [show ((↑) : ℂ → Sph) '' (pt ⁻¹' C) = C from image_preimage_eq_of_subset hCr]
    exact isPreconnected_connectedComponentIn
  obtain ⟨w, rfl⟩ := hCr hx
  have hz' : z ∈ pt ⁻¹' C := mem_connectedComponentIn hzm
  have off : ∀ y ∈ pt ⁻¹' C, y ∈ ball p ρ ∧ y.re - s ≠ 0 := by
    intro y hy
    have h1 := (hCsub hy).1
    obtain ⟨y', hy', e⟩ := hδ h1
    have hyb : y ∈ ball p ρ := by rwa [← OnePoint.coe_injective e]
    refine ⟨hyb, fun k => (hCsub hy).2 ?_⟩
    have k' : y.re = s := by linarith
    rcases hs with rfl | rfl
    · exact Or.inl ⟨y, k', rfl⟩
    · exact Or.inr ⟨y, k', rfl⟩
  refine ⟨w, hW w (off w hx).1 ?_, rfl⟩
  by_contra k
  have hc : ContinuousOn (fun y : ℂ => σ * (y.re - s)) (pt ⁻¹' C) :=
    (continuous_const.mul (Complex.continuous_re.sub continuous_const)).continuousOn
  obtain ⟨y, hy, e⟩ := hpre.intermediate_value hx hz' hc ⟨le_of_not_gt k, hz.le⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  exact (off y hy).2 ((mul_eq_zero.1 e).resolve_left hσ0)

/-- A small spherical ball about a point lies in any neighbourhood of it. -/
private theorem exists_sBall_subset {x : Sph} {N : Set Sph} (hN : N ∈ 𝓝 x) :
    ∃ δ > 0, sBall x δ ⊆ N := by
  obtain ⟨V, hVN, hVo, hxV⟩ := mem_nhds_iff.1 hN
  have hK : IsCompact Vᶜ := hVo.isClosed_compl.isCompact
  rcases Vᶜ.eq_empty_or_nonempty with e | e
  · refine ⟨1, one_pos, fun y _ => hVN ?_⟩
    rw [compl_empty_iff] at e
    rw [e]; trivial
  obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn e (N15_1.continuous_sdist x).continuousOn
  have hne : x ≠ y0 := fun k => hy0 (k ▸ hxV)
  refine ⟨sdist x y0, N15_1.sdist_pos hne, fun y hy => hVN ?_⟩
  by_contra k
  exact absurd (show sdist x y < sdist x y0 from hy) (not_lt.2 (hmin k))

/-- Everything asked of a ribbon with model arc `a`, chart `F`, inner part `V`, outer part `U` and end
flanks `E` on the two walls. -/
structure Tube (m : ℝ) (a : Curve) (F : SphereMap) (V U E : Set Sph) : Prop where
  ext : Extended F half U
  zero : F (pt 0) = a.start
  inf : F pole = a.finish
  sub : V ⊆ U
  cl : closure V \ E ⊆ U
  front : E ⊆ frontier U
  model : a.openTrace ⊆ V
  isOpen : IsOpen V
  ends : ∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, F u ∈ V
  chord : ∃ c : Curve, c.Simple ∧ IsChord half (pt 0) pole c ∧ c.map F = a
  onWalls : E ⊆ walls m
  sector : ∃ ε > 0,
    (∀ᶠ r in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall a.start ε \ walls m) (a.run r) ⊆ V) ∧
    (∀ᶠ r in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall a.finish ε \ walls m) (a.run r) ⊆ V)
  flank : ∀ u ∈ closure half \ half, F u ∈ E → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
    connectedComponentIn (sBall (F u) δ \ walls m) (F x) ⊆ U

/-- The ribbon between the arcs `c1`, `c2`, with the smaller band between `d1`, `d2` as its inner
part and the arc `a` as its model. -/
theorem ribbon {m : ℝ} (hm : 0 < m) {y0 z0 y1 z1 : ℝ} {c1 c2 : Curve} {f1 f2 : ℝ → ℂ}
    {v0 w0 v1 w1 : ℝ} {d1 d2 : Curve} {g1 g2 : ℝ → ℂ} {s t : ℝ} {a : Curve} {fa : ℝ → ℂ}
    (h1 : Below m y0 y1 v0 v1 c1 d1 f1 g1) (h2 : Below m v0 v1 s t d1 a g1 fa)
    (h3 : Below m s t w0 w1 a d2 fa g2) (h4 : Below m w0 w1 z0 z1 d2 c2 g2 f2)
    (h : Below m y0 y1 z0 z1 c1 c2 f1 f2) :
    ∃ F : SphereMap, Tube m a F (pt '' Band m g1 g2) (pt '' Band m f1 f2)
      (pt '' flanks m y0 z0 y1 z1) := by
  have hg : Below m v0 v1 w0 w1 d1 d2 g1 g2 :=
    ⟨h1.hi, h4.lo, h2.h0.trans h3.h0, h2.h1.trans h3.h1,
      disjoint_left.2 fun z hz hz' =>
        h2.hi.disj.le_bot ⟨h3.range_hi hm hz', h2.range_lo hm hz⟩⟩
  have alo : Line m s t a fa := h2.hi
  have a_in : range fa ⊆ upSet g1 ∩ downSet g2 :=
    subset_inter (h2.range_hi hm) (h3.range_lo hm)
  have d_in : range g1 ∪ range g2 ⊆ upSet f1 ∩ downSet f2 := by
    refine union_subset (subset_inter (h1.range_hi hm) ?_) (subset_inter ?_ (h4.range_lo hm))
    · exact (h2.range_lo hm).trans ((h3.down_mono hm).trans
        ((show downSet g2 ⊆ downSet f2 from h4.down_mono hm)))
    · exact (h3.range_hi hm).trans ((h2.up_mono hm).trans (h1.up_mono hm))
  have sub : Band m g1 g2 ⊆ Band m f1 f2 := fun z hz =>
    ⟨⟨h1.up_mono hm hz.1.1, h4.down_mono hm hz.1.2⟩, hz.2⟩
  have av0 : s ∈ Ioo v0 w0 := ⟨h2.h0, h3.h0⟩
  have av1 : t ∈ Ioo v1 w1 := ⟨h2.h1, h3.h1⟩
  have ay0 : s ∈ Ioo y0 z0 := ⟨h1.h0.trans h2.h0, h3.h0.trans h4.h0⟩
  have ay1 : t ∈ Ioo y1 z1 := ⟨h1.h1.trans h2.h1, h3.h1.trans h4.h1⟩
  have v0y : Ioo v0 w0 ⊆ Ioo y0 z0 := Ioo_subset_Ioo h1.h0.le h4.h0.le
  have v1y : Ioo v1 w1 ⊆ Ioo y1 z1 := Ioo_subset_Ioo h1.h1.le h4.h1.le
  obtain ⟨Γ, hΓ, hin, hΓ0, hΓ1⟩ := h.jordan hm
  set p : ℂ := (s : ℂ) * Complex.I with hp
  set q : ℂ := (m : ℂ) + (t : ℂ) * Complex.I with hq
  have hpq : p ≠ q := fun e => by
    have := congrArg Complex.re e
    rw [wall0_re, wall1_re] at this
    linarith
  obtain ⟨F, Fc, Fi, Fim, F0, F1, Fconf⟩ :=
    N25_6.exists_two_ended_jordan_chart hΓ (hΓ0 s ay0) (hΓ1 t ay1) hpq
  rw [show WangWu.jordanIn Γ = Band m f1 f2 from hin] at Fim Fconf
  set U := Band m f1 f2 with hU
  have Ucpt : IsCompact (closure U) := h.band_bounded.isCompact_closure
  have clU : ∀ W : Set ℂ, IsCompact (closure W) → closure (pt '' W) = pt '' closure W := by
    intro W hW
    refine Subset.antisymm ?_ (image_closure_subset_closure_image OnePoint.continuous_coe)
    exact closure_minimal (image_mono subset_closure) (hW.image OnePoint.continuous_coe).isClosed
  have Hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hhalf : half ⊆ closure half := subset_closure
  have Fpt : ∀ z ∈ H, F (pt z) = pt (localCoord F z) := by
    intro z hz
    have : F (pt z) ∈ pt '' closure U := by
      rw [← Fim]; exact mem_image_of_mem F (hhalf (mem_image_of_mem pt hz))
    obtain ⟨w, -, e⟩ := this
    have e' : localCoord F z = w := by
      show value (F (pt z)) = w
      rw [← e]; rfl
    rw [e', e]
  have Fbij : BijOn F half (pt '' U) := by
    refine ⟨?_, Fi.mono hhalf, ?_⟩
    · rintro x ⟨z, hz, rfl⟩
      rw [Fpt z hz]; exact mem_image_of_mem pt (Fconf.2.mapsTo hz)
    · rintro y ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := Fconf.2.surjOn hw
      exact ⟨pt z, mem_image_of_mem pt hz, by rw [Fpt z hz, e]⟩
  have Hpre : IsConnected H :=
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp [H, QuantumZipper.H]⟩
  have Uconn : IsConnected U := by
    refine ⟨h.band_nonempty hm, ?_⟩
    rw [← Fconf.2.image_eq]
    exact Hpre.isPreconnected.image _ Fconf.1.continuousOn
  have rhalf : IsRegion half :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ Hopen,
      Hpre.image _ OnePoint.continuous_coe.continuousOn⟩
  have rU : IsRegion (pt '' U) :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ h.isOpen_band,
      Uconn.image _ OnePoint.continuous_coe.continuousOn⟩
  have ext : Extended F half (pt '' U) := by
    refine ⟨⟨rhalf, rU, Fbij, Fc.mono hhalf, fun z hz _ => ?_⟩, Fc⟩
    obtain ⟨z', hz', e⟩ := hz
    have : z ∈ H := by rwa [← OnePoint.coe_injective e]
    exact (Fconf.1 z this).differentiableAt (Hopen.mem_nhds this)
  have F0a : F (pt 0) = a.start := by rw [F0, alo.cross.start]
  have F1a : F pole = a.finish := by rw [F1, alo.cross.finish]
  -- the flanks
  have flank_front : pt '' flanks m y0 z0 y1 z1 ⊆ frontier (pt '' U) := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨c, n⟩ := h.flanks_closure hm hz
    rw [frontier, rU.1.interior_eq, clU U Ucpt]
    refine ⟨mem_image_of_mem pt c, fun ⟨w, hw, e⟩ => n ?_⟩
    rwa [← OnePoint.coe_injective e]
  have flank_walls : pt '' flanks m y0 z0 y1 z1 ⊆ walls m := by
    rintro x ⟨z, (⟨e, -⟩ | ⟨e, -⟩), rfl⟩
    exacts [Or.inl ⟨z, e, rfl⟩, Or.inr ⟨z, e, rfl⟩]
  have inner_cl : closure (pt '' Band m g1 g2) \ pt '' flanks m y0 z0 y1 z1 ⊆ pt '' U := by
    rintro x ⟨hx, hn⟩
    rw [clU _ hg.band_bounded.isCompact_closure] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine mem_image_of_mem pt ?_
    have nf : z ∉ flanks m y0 z0 y1 z1 := fun k => hn (mem_image_of_mem pt k)
    have arcIn : ∀ {c : Curve} {e0 e1 : ℝ}, Cross m e0 e1 c → e0 ∈ Ioo y0 z0 → e1 ∈ Ioo y1 z1 →
        (∀ w, pt w ∈ c.trace → w ∈ upSet f1 ∩ downSet f2) → pt z ∈ c.trace → z ∈ U := by
      intro c e0 e1 hc he0 he1 hsub hz
      rcases hc.mem_pt hz with e | e | e
      · exact absurd (Or.inl ⟨by rw [e]; exact wall0_re _, by rw [e, wall0_im]; exact he0⟩) nf
      · exact absurd (Or.inr ⟨by rw [e]; exact wall1_re _ _, by rw [e, wall1_im]; exact he1⟩) nf
      · exact ⟨hsub z hz, e⟩
    rcases hg.closure_band hm hz with a' | a' | a' | a'
    · exact sub a'
    · exact arcIn h1.hi.cross ⟨h1.h0, h2.h0.trans (h3.h0.trans h4.h0)⟩
        ⟨h1.h1, h2.h1.trans (h3.h1.trans h4.h1)⟩
        (fun w hw => d_in (Or.inl (h1.hi.trace_mem hw))) a'
    · exact arcIn h4.lo.cross ⟨h1.h0.trans (h2.h0.trans h3.h0), h4.h0⟩
        ⟨h1.h1.trans (h2.h1.trans h3.h1), h4.h1⟩
        (fun w hw => d_in (Or.inr (h4.lo.trace_mem hw))) a'
    · refine absurd ?_ nf
      rcases a' with ⟨e, k⟩ | ⟨e, k⟩
      exacts [Or.inl ⟨e, v0y k⟩, Or.inr ⟨e, v1y k⟩]
  -- the model
  have a_open : a.openTrace ⊆ pt '' Band m g1 g2 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := alo.cross.inside hx
    have : pt z ∈ a.trace := image_mono Ioo_subset_Icc_self hx
    exact mem_image_of_mem pt ⟨a_in (alo.trace_mem this), hz⟩
  have Vopen : IsOpen (pt '' Band m g1 g2) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ hg.isOpen_band
  obtain ⟨ρp, hρp, hρpm, hbp⟩ := hg.near0 hm av0
  obtain ⟨ρq, hρq, hρqm, hbq⟩ := hg.near1 hm av1
  have nb : ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → pt '' ball c ρ ∈ 𝓝 (pt c) := fun c ρ hρ =>
    OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds c hρ)
  have zero_cl : pt 0 ∈ closure half := by
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
    show (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    exact le_of_eq Complex.zero_im.symm
  have pole_cl : pole ∈ closure half := N1_1.pole_mem_closure_half
  have ev : ∀ (e : Sph) (c : ℂ) (ρ : ℝ), e ∈ closure half → F e = pt c → 0 < ρ →
      (∀ z ∈ ball c ρ, z ∈ U → z ∈ Band m g1 g2) → ∀ᶠ u in 𝓝[half] e, F u ∈ pt '' Band m g1 g2 := by
    intro e c ρ he hF hρ hb
    have ht : Tendsto F (𝓝[half] e) (𝓝 (pt c)) := by
      rw [← hF]
      exact (Fc e he).mono hhalf
    filter_upwards [ht (nb c ρ hρ), self_mem_nhdsWithin] with u hu hu'
    obtain ⟨z, hz, e1⟩ := hu
    obtain ⟨w, hw, e2⟩ := Fbij.mapsTo hu'
    have : w = z := OnePoint.coe_injective (e2.trans e1.symm)
    subst this
    rw [← e2]
    exact mem_image_of_mem pt (hb w hz hw)
  have ends : ∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, F u ∈ pt '' Band m g1 g2 := by
    rw [eventually_sup]
    refine ⟨ev _ p ρp zero_cl F0 hρp fun z hz hu => hbp z hz hu.2.1,
      ev _ q ρq pole_cl F1 hρq fun z hz hu => hbq z hz hu.2.2⟩
  -- the chord
  have chord : ∃ c : Curve, c.Simple ∧ IsChord half (pt 0) pole c ∧ c.map F = a := by
    have Kc : IsCompact (closure half) := isClosed_closure.isCompact
    have inim : ∀ r ∈ unitInterval, a.run r ∈ F '' closure half := by
      intro r hr
      rw [Fim]
      have : a.run r ∈ a.trace := mem_image_of_mem _ hr
      rcases alo.cross.mem this with e | e | e
      · rw [e]
        refine mem_image_of_mem pt (h.flanks_closure hm (Or.inl ⟨wall0_re _, ?_⟩)).1
        rw [wall0_im]; exact ay0
      · rw [e]
        refine mem_image_of_mem pt (h.flanks_closure hm (Or.inr ⟨wall1_re _ _, ?_⟩)).1
        rw [wall1_im]; exact ay1
      · obtain ⟨z, hz, e'⟩ := e
        rw [← e']
        have hz' : pt z ∈ a.trace := by rw [e']; exact this
        have k := a_in (alo.trace_mem hz')
        exact mem_image_of_mem pt (subset_closure (sub ⟨k, hz⟩))
    set G : ℝ → Sph := fun r => Function.invFunOn F (closure half) (a.run r) with hG
    have Gm : ∀ r ∈ unitInterval, G r ∈ closure half := fun r hr =>
      Function.invFunOn_mem (inim r hr)
    have FG : ∀ r ∈ unitInterval, F (G r) = a.run r := fun r hr =>
      Function.invFunOn_eq (inim r hr)
    have Gc : ContinuousOn G unitInterval := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 Kc
      have emb : Topology.IsClosedEmbedding ((closure half).domRestrict F) :=
        (continuousOn_iff_continuous_domRestrict.1 Fc).isClosedEmbedding fun x y e =>
          Subtype.ext (Fi x.2 y.2 e)
      set G' : unitInterval → closure half := fun r => ⟨G r, Gm r r.2⟩ with hG'
      have : Continuous G' := by
        refine emb.isInducing.continuous_iff.2 ?_
        have e : (closure half).domRestrict F ∘ G' = fun r : unitInterval => a.run r :=
          funext fun r => FG r r.2
        rw [e]
        exact (continuous_run a).comp continuous_subtype_val
      exact continuous_subtype_val.comp this
    have Gi : InjOn G unitInterval := fun x hx y hy e =>
      alo.cross.simple hx hy (by rw [← FG x hx, ← FG y hy, e])
    have G0 : G 0 = pt 0 := by
      refine Fi (Gm 0 ⟨le_rfl, zero_le_one⟩) zero_cl ?_
      rw [FG 0 ⟨le_rfl, zero_le_one⟩, F0a]; rfl
    have G1 : G 1 = pole := by
      refine Fi (Gm 1 ⟨zero_le_one, le_rfl⟩) pole_cl ?_
      rw [FG 1 ⟨zero_le_one, le_rfl⟩, F1a]; rfl
    refine ⟨Curve.ofFun G, N77_4Narrow.simple_ofFun Gc Gi, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [N4_3Rep.start_ofFun Gc, G0]
    · rw [N77_4Narrow.finish_ofFun Gc, G1]
    · rw [N30_2Trace.trace_ofFun Gc]
      rintro x ⟨r, hr, rfl⟩
      exact Gm r hr
    · rw [N77_4Narrow.map_ofFun Gc (Fc.mono (image_subset_iff.2 fun r hr => Gm r hr))]
      rw [← N77_4Narrow.ofFun_run_eq a]
      exact N77_4Narrow.ofFun_congr fun r hr => FG r hr
  -- the ends and the flanks
  have sector : ∃ ε > 0,
      (∀ᶠ r in 𝓝[>] (0 : ℝ),
        connectedComponentIn (sBall a.start ε \ walls m) (a.run r) ⊆ pt '' Band m g1 g2) ∧
      (∀ᶠ r in 𝓝[<] (1 : ℝ),
        connectedComponentIn (sBall a.finish ε \ walls m) (a.run r) ⊆ pt '' Band m g1 g2) := by
    obtain ⟨δp, hδp, sp⟩ := exists_sBall_subset (nb p ρp hρp)
    obtain ⟨δq, hδq, sq⟩ := exists_sBall_subset (nb q ρq hρq)
    refine ⟨min δp δq, lt_min hδp hδq, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      obtain ⟨z, hz, e⟩ := alo.cross.inside (mem_image_of_mem a.run hr)
      rw [← e, alo.cross.start]
      refine side_component (s := 0) (p := p) (ρ := ρp) (wall0_re _) hρpm (Or.inl rfl)
        ((fun y hy => sp (show sdist _ y < δp from lt_of_lt_of_le hy (min_le_left _ _)))) 1
        (Or.inl rfl) (fun w hw k => hbp w hw (by simpa using k)) (by simpa using hz.1)
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      obtain ⟨z, hz, e⟩ := alo.cross.inside (mem_image_of_mem a.run hr)
      rw [← e, alo.cross.finish]
      refine side_component (s := m) (p := q) (ρ := ρq) (wall1_re _ _) hρqm (Or.inr rfl)
        ((fun y hy => sq (show sdist _ y < δq from lt_of_lt_of_le hy (min_le_right _ _)))) (-1)
        (Or.inr rfl) (fun w hw k => hbq w hw (by linarith)) (by linarith [hz.2])
  have flankF : ∀ u ∈ closure half \ half, F u ∈ pt '' flanks m y0 z0 y1 z1 → ∃ δ > 0,
      ∀ᶠ x in 𝓝[half] u, connectedComponentIn (sBall (F u) δ \ walls m) (F x) ⊆ pt '' U := by
    intro u hu ⟨c, hc, e⟩
    have ht : Tendsto F (𝓝[half] u) (𝓝 (pt c)) := by
      rw [e]; exact (Fc u hu.1).mono hhalf
    have side : ∀ (σ sw : ℝ) (ρ : ℝ), c.re = sw → 0 < ρ → ρ < m → (sw = 0 ∨ sw = m) →
        (σ = 1 ∨ σ = -1) → (∀ z ∈ ball c ρ, 0 < σ * (z.re - sw) → z ∈ U) →
        (∀ z ∈ U, 0 < σ * (z.re - sw)) → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
          connectedComponentIn (sBall (F u) δ \ walls m) (F x) ⊆ pt '' U := by
      intro σ sw ρ hcs hρ hρm hsw hσ hb hin'
      obtain ⟨δ, hδ, sd⟩ := exists_sBall_subset (nb c ρ hρ)
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨w, hw, e'⟩ := Fbij.mapsTo hx
      rw [← e', ← e]
      exact side_component hcs hρm hsw sd σ hσ hb (hin' w hw)
    rcases hc with ⟨k, hy⟩ | ⟨k, hy⟩
    · obtain ⟨ρ, hρ, hρm, hb⟩ := h.near0 hm hy
      rw [← eq_wall0 k] at hb
      exact side 1 0 ρ k hρ hρm (Or.inl rfl) (Or.inl rfl) (fun z hz k' => hb z hz (by simpa using k'))
        (fun z hz => by simpa using hz.2.1)
    · obtain ⟨ρ, hρ, hρm, hb⟩ := h.near1 hm hy
      rw [← eq_wall1 k] at hb
      exact side (-1) m ρ k hρ hρm (Or.inr rfl) (Or.inr rfl) (fun z hz k' => hb z hz (by linarith))
        (fun z hz => by linarith [hz.2.2])
  exact ⟨F, ⟨ext, F0a, F1a, image_mono sub, inner_cl, flank_front, a_open, Vopen, ends, chord,
    flank_walls, sector, flankF⟩⟩

/-! ### Lines with horizontal ends, between-arcs and the two ribbons -/

/-- A proper line which is horizontal at height `y0` left of the strip and at height `y1` right of it. -/
structure Wall (m y0 y1 : ℝ) (f : ℝ → ℂ) : Prop where
  proper : ProperLine f
  left : ∀ z : ℂ, z.re ≤ 0 → (z ∈ range f ↔ z.im = y0)
  right : ∀ z : ℂ, m ≤ z.re → (z ∈ range f ↔ z.im = y1)

namespace Wall
variable {m y0 y1 : ℝ} {f : ℝ → ℂ}

theorem open_up (h : Wall m y0 y1 f) : IsOpen (upSet f) := by
  obtain ⟨hU, -⟩ := h.proper.sides
  exact hU

theorem open_down (h : Wall m y0 y1 f) : IsOpen (downSet f) := by
  obtain ⟨-, hD, -⟩ := h.proper.sides
  exact hD

theorem disj (h : Wall m y0 y1 f) : Disjoint (upSet f) (downSet f) := by
  obtain ⟨-, -, hd, -⟩ := h.proper.sides
  exact hd

theorem cover (h : Wall m y0 y1 f) : upSet f ∪ downSet f = (range f)ᶜ := by
  obtain ⟨-, -, -, hc, -⟩ := h.proper.sides
  exact hc

theorem pre_up (h : Wall m y0 y1 f) : IsPreconnected (upSet f) := by
  obtain ⟨-, -, -, -, hp, -⟩ := h.proper.sides
  exact (show IsPreconnected (upSet f) from by first | exact hp | exact hp.isPreconnected)

theorem pre_down (h : Wall m y0 y1 f) : IsPreconnected (downSet f) := by
  obtain ⟨-, -, -, -, -, hp, -⟩ := h.proper.sides
  exact (show IsPreconnected (downSet f) from by first | exact hp | exact hp.isPreconnected)

theorem not_range_of_up (h : Wall m y0 y1 f) {z : ℂ} (hz : z ∈ upSet f) : z ∉ range f := by
  have : z ∈ (range f)ᶜ := by rw [← h.cover]; exact Or.inl hz
  exact this

theorem not_range_of_down (h : Wall m y0 y1 f) {z : ℂ} (hz : z ∈ downSet f) : z ∉ range f := by
  have : z ∈ (range f)ᶜ := by rw [← h.cover]; exact Or.inr hz
  exact this

theorem up_left (h : Wall m y0 y1 f) {z : ℂ} (hz : z.re ≤ 0) (hy : y0 < z.im) : z ∈ upSet f := by
  refine h.proper.mem_upSet_of_ray fun t ht hc => ?_
  have := (h.left _ (by simpa using hz)).1 hc
  simp at this
  linarith

theorem down_left (h : Wall m y0 y1 f) {z : ℂ} (hz : z.re ≤ 0) (hy : z.im < y0) : z ∈ downSet f := by
  refine h.proper.mem_downSet_of_ray fun t ht hc => ?_
  have := (h.left _ (by simpa using hz)).1 hc
  simp at this
  linarith

theorem up_right (h : Wall m y0 y1 f) {z : ℂ} (hz : m ≤ z.re) (hy : y1 < z.im) : z ∈ upSet f := by
  refine h.proper.mem_upSet_of_ray fun t ht hc => ?_
  have := (h.right _ (by simpa using hz)).1 hc
  simp at this
  linarith

/-- The line moved up by `w`. -/
theorem shift (h : Wall m y0 y1 f) (w : ℝ) :
    Wall m (y0 + w) (y1 + w) (fun t => f t + (w : ℂ) * Complex.I) := by
  have hr : ∀ z : ℂ, z ∈ range (fun t => f t + (w : ℂ) * Complex.I) ↔
      z - (w : ℂ) * Complex.I ∈ range f := by
    intro z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by ring⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by show f t + _ = z; rw [ht]; ring⟩
  refine ⟨⟨h.proper.cont.add continuous_const, fun a b e => h.proper.inj (add_right_cancel e),
    ?_, ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have e : (Complex.re ∘ fun t => f t + (w : ℂ) * Complex.I) = Complex.re ∘ f := by
      funext t; simp
    rw [e]; exact h.proper.lo
  · have e : (Complex.re ∘ fun t => f t + (w : ℂ) * Complex.I) = Complex.re ∘ f := by
      funext t; simp
    rw [e]; exact h.proper.hi
  · rw [hr, h.left _ (by simpa using hz)]
    simp [sub_eq_iff_eq_add]
  · rw [hr, h.right _ (by simpa using hz)]
    simp [sub_eq_iff_eq_add]

theorem shift_sides (h : Wall m y0 y1 f) (w : ℝ) (z : ℂ) :
    (z + (w : ℂ) * Complex.I ∈ upSet (fun t => f t + (w : ℂ) * Complex.I) ↔ z ∈ upSet f) ∧
      (z + (w : ℂ) * Complex.I ∈ downSet (fun t => f t + (w : ℂ) * Complex.I) ↔ z ∈ downSet f) :=
  N29_1.sides_translate h.proper (h.shift w).proper (range_comp (fun z => z + (w : ℂ) * Complex.I) f) z

end Wall

/-- Two disjoint such lines, the first lower at both ends. -/
structure Lt (m a0 a1 b0 b1 : ℝ) (f g : ℝ → ℂ) : Prop where
  lo : Wall m a0 a1 f
  hi : Wall m b0 b1 g
  h0 : a0 < b0
  h1 : a1 < b1
  disj : Disjoint (range f) (range g)

namespace Lt
variable {m a0 a1 b0 b1 c0 c1 : ℝ} {f g k : ℝ → ℂ}

theorem range_lo (h : Lt m a0 a1 b0 b1 f g) (hm : 0 < m) : range f ⊆ downSet g := by
  have hsub : range f ⊆ downSet g ∪ upSet g := by
    rw [union_comm, h.hi.cover]
    exact disjoint_left.1 h.disj
  refine (isPreconnected_range h.lo.proper.cont).subset_left_of_subset_union h.hi.open_down
    h.hi.open_up h.hi.disj.symm hsub ?_
  refine ⟨(a0 : ℂ) * Complex.I, (h.lo.left _ (by simp)).2 (by simp),
    h.hi.down_left (by simp) (by simpa using h.h0)⟩

theorem range_hi (h : Lt m a0 a1 b0 b1 f g) (hm : 0 < m) : range g ⊆ upSet f := by
  have hsub : range g ⊆ upSet f ∪ downSet f := by
    rw [h.lo.cover]
    exact disjoint_right.1 h.disj
  refine (isPreconnected_range h.hi.proper.cont).subset_left_of_subset_union h.lo.open_up
    h.lo.open_down h.lo.disj hsub ?_
  refine ⟨(b0 : ℂ) * Complex.I, (h.hi.left _ (by simp)).2 (by simp),
    h.lo.up_left (by simp) (by simpa using h.h0)⟩

theorem up_mono (h : Lt m a0 a1 b0 b1 f g) (hm : 0 < m) : upSet g ⊆ upSet f := by
  have hsub : upSet g ⊆ upSet f ∪ downSet f := by
    rw [h.lo.cover]
    intro z hz hr
    exact h.hi.disj.le_bot ⟨hz, h.range_lo hm hr⟩
  refine h.hi.pre_up.subset_left_of_subset_union h.lo.open_up h.lo.open_down h.lo.disj hsub ?_
  refine ⟨((max b0 a0 + 1 : ℝ) : ℂ) * Complex.I,
    h.hi.up_left (by simp) ?_, h.lo.up_left (by simp) ?_⟩
  · rw [wall0_im]; linarith [le_max_left b0 a0]
  · rw [wall0_im]; linarith [le_max_right b0 a0]

theorem down_mono (h : Lt m a0 a1 b0 b1 f g) (hm : 0 < m) : downSet f ⊆ downSet g := by
  have hsub : downSet f ⊆ downSet g ∪ upSet g := by
    rw [union_comm, h.hi.cover]
    intro z hz hr
    exact h.lo.disj.le_bot ⟨h.range_hi hm hr, hz⟩
  refine h.lo.pre_down.subset_left_of_subset_union h.hi.open_down h.hi.open_up h.hi.disj.symm
    hsub ?_
  refine ⟨((min a0 b0 - 1 : ℝ) : ℂ) * Complex.I,
    h.lo.down_left (by simp) ?_, h.hi.down_left (by simp) ?_⟩
  · rw [wall0_im]; linarith [min_le_left a0 b0]
  · rw [wall0_im]; linarith [min_le_right a0 b0]

theorem trans (h : Lt m a0 a1 b0 b1 f g) (h' : Lt m b0 b1 c0 c1 g k) (hm : 0 < m) :
    Lt m a0 a1 c0 c1 f k :=
  ⟨h.lo, h'.hi, h.h0.trans h'.h0, h.h1.trans h'.h1,
    disjoint_left.2 fun _ hz hz' =>
      h'.hi.not_range_of_down (h'.down_mono hm (h.range_lo hm hz)) hz'⟩

theorem shift (h : Lt m a0 a1 b0 b1 f g) (w : ℝ) :
    Lt m (a0 + w) (a1 + w) (b0 + w) (b1 + w) (fun t => f t + (w : ℂ) * Complex.I)
      (fun t => g t + (w : ℂ) * Complex.I) := by
  refine ⟨h.lo.shift w, h.hi.shift w, by linarith [h.h0], by linarith [h.h1], ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact disjoint_left.1 h.disj (mem_range_self s) ⟨t, add_right_cancel ht⟩

end Lt

/-- The arc of a crossing, continued horizontally at both ends. -/
noncomputable def lineOf (c : Curve) (t : ℝ) : ℂ :=
  if t < 0 then value c.start + t else if t ≤ 1 then value (c.run t)
    else value c.finish + (t - 1 : ℝ)

theorem line_of {m y0 y1 : ℝ} {c : Curve} (hm : 0 < m) (hc : Cross m y0 y1 c) :
    Line m y0 y1 c (lineOf c) := by
  set A := (y0 : ℂ) * Complex.I with hA
  set B := (m : ℂ) + (y1 : ℂ) * Complex.I with hB
  have vs : value c.start = A := by rw [hc.start]; rfl
  have vf : value c.finish = B := by rw [hc.finish]; rfl
  have r0 : ∀ t : ℝ, t ≤ 0 → path c t = A := by
    intro t ht
    have e : c.run t = c.start := by
      show c.run t = c.run 0
      rw [run_eq_iccExtend, IccExtend_of_le_left _ _ ht, IccExtend_of_mem _ _ ⟨le_rfl, zero_le_one⟩]
    unfold path
    rw [e, vs]
  have r1 : ∀ t : ℝ, 1 ≤ t → path c t = B := by
    intro t ht
    have e : c.run t = c.finish := by
      show c.run t = c.run 1
      rw [run_eq_iccExtend, IccExtend_of_right_le _ _ ht, IccExtend_of_mem _ _ ⟨zero_le_one, le_rfl⟩]
    unfold path
    rw [e, vf]
  have rin : ∀ t : ℝ, pt (path c t) = c.run t := by
    intro t
    rcases le_total t 0 with h | h
    · rw [r0 t h]
      rw [run_eq_iccExtend, IccExtend_of_le_left _ _ h]
      exact hc.start.symm ▸ by
        have : c.start = c.run 0 := rfl
        rw [run_eq_iccExtend, IccExtend_of_mem _ _ ⟨le_rfl, zero_le_one⟩] at this
        exact this
    rcases le_total 1 t with h' | h'
    · rw [r1 t h']
      rw [run_eq_iccExtend, IccExtend_of_right_le _ _ h']
      have : c.finish = c.run 1 := rfl
      rw [run_eq_iccExtend, IccExtend_of_mem _ _ ⟨zero_le_one, le_rfl⟩, hc.finish] at this
      exact this
    exact hc.pt_path ⟨h, h'⟩
  have pc : Continuous (path c) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
    have e : ((↑) : ℂ → Sph) ∘ path c = c.run := funext rin
    rw [e]; exact continuous_run c
  have ef : ∀ t, lineOf c t = path c t + ((min t 0 : ℝ) : ℂ) + ((max (t - 1) 0 : ℝ) : ℂ) := by
    intro t
    unfold lineOf
    by_cases h0 : t < 0
    · rw [if_pos h0, vs, r0 t h0.le, min_eq_left h0.le, max_eq_right (by linarith)]
      simp
    rw [if_neg h0]
    rw [min_eq_right (not_lt.1 h0)]
    by_cases h1 : t ≤ 1
    · rw [if_pos h1, max_eq_right (by linarith)]
      simp [path]
    rw [if_neg h1, vf, r1 t (le_of_not_ge h1), max_eq_left (by linarith [not_le.1 h1])]
    simp
  have eneg : ∀ t : ℝ, t ≤ 0 → lineOf c t = A + t := by
    intro t ht
    rw [ef, r0 t ht, min_eq_left ht, max_eq_right (by linarith)]
    simp
  have epos : ∀ t : ℝ, 1 ≤ t → lineOf c t = B + ((t - 1 : ℝ) : ℂ) := by
    intro t ht
    rw [ef, r1 t ht, min_eq_right (by linarith), max_eq_left (by linarith)]
    simp
  have emid : ∀ t ∈ unitInterval, lineOf c t = path c t := by
    intro t ht
    rw [ef, min_eq_right ht.1, max_eq_right (by linarith [ht.2])]
    simp
  have reneg : ∀ t : ℝ, t < 0 → (lineOf c t).re < 0 := by
    intro t ht
    rw [eneg t ht.le]
    simpa [hA] using ht
  have repos : ∀ t : ℝ, 1 < t → m < (lineOf c t).re := by
    intro t ht
    rw [epos t ht.le]
    simp [hB]
    linarith
  have remid : ∀ t ∈ unitInterval, (lineOf c t).re ∈ Icc 0 m := by
    intro t ht
    rw [emid t ht]
    refine hc.re_mem hm ?_
    rw [rin]; exact mem_image_of_mem _ ht
  have tri : ∀ t : ℝ, t < 0 ∨ t ∈ unitInterval ∨ 1 < t := by
    intro t
    rcases lt_or_ge t 0 with h | h
    · exact Or.inl h
    rcases le_or_gt t 1 with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    exact Or.inr (Or.inr h')
  have inj : Function.Injective (lineOf c) := by
    intro s t e
    have er := congrArg Complex.re e
    rcases tri s with a | a | a <;> rcases tri t with b | b | b
    · rw [eneg s a.le, eneg t b.le] at e
      exact_mod_cast add_left_cancel e
    · linarith [reneg s a, (remid t b).1]
    · linarith [reneg s a, repos t b]
    · linarith [(remid s a).1, reneg t b]
    · rw [emid s a, emid t b] at e
      exact hc.simple a b (by rw [← rin s, ← rin t, e])
    · linarith [(remid s a).2, repos t b]
    · linarith [repos s a, reneg t b]
    · linarith [repos s a, (remid t b).2]
    · rw [epos s a.le, epos t b.le] at e
      have : s - 1 = t - 1 := by exact_mod_cast add_left_cancel e
      linarith
  have proper : ProperLine (lineOf c) := by
    refine ⟨?_, inj, ?_, ?_⟩
    · rw [funext ef]
      exact (pc.add (Complex.continuous_ofReal.comp (continuous_id.min continuous_const))).add
        (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).max continuous_const))
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      show t = (lineOf c t).re
      rw [eneg t ht]
      simp [hA]
    · have : Tendsto (fun t : ℝ => t + (m - 1)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      show t + (m - 1) = (lineOf c t).re
      rw [epos t ht]
      simp [hB]
      ring
  have range_eq : range (lineOf c) = extSet m y0 y1 c := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rcases tri t with a | a | a
      · refine Or.inl (Or.inl ⟨(reneg t a).le, ?_⟩)
        rw [eneg t a.le]
        simp [hA]
      · refine Or.inl (Or.inr ?_)
        show pt (lineOf c t) ∈ c.trace
        rw [emid t a, rin]; exact mem_image_of_mem _ a
      · refine Or.inr ⟨(repos t a).le, ?_⟩
        rw [epos t a.le]
        simp [hB]
    · rintro z ((⟨h1, h2⟩ | h) | ⟨h1, h2⟩)
      · refine ⟨z.re, ?_⟩
        rw [eneg _ h1]
        apply Complex.ext <;> simp [hA, h2]
      · obtain ⟨t, ht, e⟩ := (show pt z ∈ c.trace from h)
        refine ⟨t, ?_⟩
        rw [emid t ht]
        exact OnePoint.coe_injective (by rw [show ((path c t : ℂ) : Sph) = pt (path c t) from rfl, rin, e]; rfl)
      · refine ⟨z.re - m + 1, ?_⟩
        rw [epos _ (by linarith)]
        apply Complex.ext <;> simp [hB, h2]
  exact ⟨hc, proper, range_eq⟩

theorem Line.wall {m y0 y1 : ℝ} {c : Curve} {f : ℝ → ℂ} (h : Line m y0 y1 c f) (hm : 0 < m) :
    Wall m y0 y1 f := by
  refine ⟨h.proper, fun z hz => ?_, fun z hz => ?_⟩
  · rw [h.range_eq]
    constructor
    · rintro ((⟨-, e⟩ | hc) | ⟨e, -⟩)
      · exact e
      · rcases h.cross.mem_pt hc with e | e | e
        · rw [e, wall0_im]
        · rw [e, wall1_re] at hz
          linarith
        · exact absurd e.1 (not_lt.2 hz)
      · linarith
    · exact fun e => Or.inl (Or.inl ⟨hz, e⟩)
  · rw [h.range_eq]
    constructor
    · rintro ((⟨e, -⟩ | hc) | ⟨-, e⟩)
      · linarith
      · rcases h.cross.mem_pt hc with e | e | e
        · rw [e, wall0_re] at hz
          linarith
        · rw [e, wall1_im]
        · exact absurd e.2 (not_lt.2 hz)
      · exact e
    · exact fun e => Or.inr ⟨hz, e⟩

/-- Between two disjoint lines there is a crossing arc at any intermediate end heights. -/
theorem between {m a0 a1 c0 c1 : ℝ} {f g : ℝ → ℂ} (hm : 0 < m) (h : Lt m a0 a1 c0 c1 f g)
    {y0 y1 : ℝ} (hy0 : y0 ∈ Ioo a0 c0) (hy1 : y1 ∈ Ioo a1 c1) :
    ∃ s : Curve, Line m y0 y1 s (lineOf s) ∧ Lt m a0 a1 y0 y1 f (lineOf s) ∧
      Lt m y0 y1 c0 c1 (lineOf s) g := by
  set F := (upSet f)ᶜ with hF
  set G := (downSet g)ᶜ with hG
  have Fc : IsClosed F := h.lo.open_up.isClosed_compl
  have Gc : IsClosed G := h.hi.open_down.isClosed_compl
  have FG : Disjoint F G := by
    refine disjoint_left.2 fun z hz hz' => hz' ?_
    by_cases k : z ∈ range f
    · exact h.range_lo hm k
    have : z ∈ upSet f ∪ downSet f := by rw [h.lo.cover]; exact k
    exact h.down_mono hm (this.resolve_left hz)
  have F0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ a0) := by
    intro z hz
    refine ⟨fun k => le_of_not_gt fun l => k (h.lo.up_left hz l), fun l k => ?_⟩
    rcases eq_or_lt_of_le l with e | e
    · exact h.lo.not_range_of_up k ((h.lo.left z hz).2 e)
    · exact h.lo.disj.le_bot ⟨k, h.lo.down_left hz e⟩
  have F1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1) := by
    intro z hz
    refine ⟨fun k => le_of_not_gt fun l => k (h.lo.up_right hz l), fun l k => ?_⟩
    rcases eq_or_lt_of_le l with e | e
    · exact h.lo.not_range_of_up k ((h.lo.right z hz).2 e)
    · have : z ∈ downSet f := by
        refine h.lo.proper.mem_downSet_of_ray fun t ht hc => ?_
        have := (h.lo.right _ (by simpa using hz)).1 hc
        simp at this
        linarith
      exact h.lo.disj.le_bot ⟨k, this⟩
  have G0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ c0 ≤ z.im) := by
    intro z hz
    refine ⟨fun k => le_of_not_gt fun l => k (h.hi.down_left hz l), fun l k => ?_⟩
    rcases eq_or_lt_of_le l with e | e
    · exact h.hi.not_range_of_down k ((h.hi.left z hz).2 e.symm)
    · exact h.hi.disj.le_bot ⟨h.hi.up_left hz e, k⟩
  have G1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im) := by
    intro z hz
    refine ⟨fun k => le_of_not_gt fun l => ?_, fun l k => ?_⟩
    · refine k (h.hi.proper.mem_downSet_of_ray fun t ht hc => ?_)
      have := (h.hi.right _ (by simpa using hz)).1 hc
      simp at this
      linarith
    rcases eq_or_lt_of_le l with e | e
    · exact h.hi.not_range_of_down k ((h.hi.right z hz).2 e.symm)
    · exact h.hi.disj.le_bot ⟨h.hi.up_right hz e, k⟩
  have l0 : (-1 + (y0 : ℂ) * Complex.I).re ≤ 0 := by simp
  have r0 : m ≤ (((m : ℂ) + 1) + (y1 : ℂ) * Complex.I).re := by simp
  have j1 : JoinedIn Fᶜ (-1 + y0 * Complex.I) ((m + 1) + y1 * Complex.I) := by
    rw [hF, compl_compl]
    have a : -1 + (y0 : ℂ) * Complex.I ∈ upSet f := h.lo.up_left l0 (by simpa using hy0.1)
    have b : ((m : ℂ) + 1) + (y1 : ℂ) * Complex.I ∈ upSet f :=
      h.lo.up_right r0 (by simpa using hy1.1)
    exact ((h.lo.open_up.isConnected_iff_isPathConnected).1 ⟨⟨_, a⟩, h.lo.pre_up⟩).joinedIn _ a _ b
  have j2 : JoinedIn Gᶜ (-1 + y0 * Complex.I) ((m + 1) + y1 * Complex.I) := by
    rw [hG, compl_compl]
    have a : -1 + (y0 : ℂ) * Complex.I ∈ downSet g := h.hi.down_left l0 (by simpa using hy0.2)
    have b : ((m : ℂ) + 1) + (y1 : ℂ) * Complex.I ∈ downSet g := by
      refine h.hi.proper.mem_downSet_of_ray fun t ht hc => ?_
      have := (h.hi.right _ (by simp)).1 hc
      simp at this
      linarith [hy1.2]
    exact ((h.hi.open_down.isConnected_iff_isPathConnected).1 ⟨⟨_, a⟩, h.hi.pre_down⟩).joinedIn _ a _ b
  obtain ⟨s, ss, st, fi, op, off⟩ := N77_4Between.arcBetween m hm F G Fc Gc FG a0 a1 c0 c1
    F0 F1 G0 G1 y0 hy0 y1 hy1 (by push_cast; exact j1) (by push_cast; exact j2)
  have L : Line m y0 y1 s (lineOf s) := line_of hm ⟨ss, st, fi, op⟩
  have W := L.wall hm
  have up : range (lineOf s) ⊆ upSet f ∩ downSet g := by
    rw [L.range_eq]
    rintro z ((⟨a, b⟩ | hz) | ⟨a, b⟩)
    · exact ⟨h.lo.up_left a (by rw [b]; exact hy0.1), h.hi.down_left a (by rw [b]; exact hy0.2)⟩
    · have := off z hz
      rw [mem_union, not_or] at this
      exact ⟨not_not.1 this.1, not_not.1 this.2⟩
    · refine ⟨h.lo.up_right a (by rw [b]; exact hy1.1), ?_⟩
      refine h.hi.proper.mem_downSet_of_ray fun t ht hc => ?_
      have := (h.hi.right _ (by simpa using a)).1 hc
      simp at this
      linarith [hy1.2]
  refine ⟨s, L, ⟨h.lo, W, hy0.1, hy1.1, ?_⟩, ⟨W, h.hi, hy0.2, hy1.2, ?_⟩⟩
  · exact disjoint_left.2 fun z hz hz' => h.lo.not_range_of_up (up hz').1 hz
  · exact disjoint_left.2 fun z hz hz' => h.hi.not_range_of_down (up hz).2 hz'

/-- A line below its translate by one period is below all later translates. -/
private theorem periods {m y0 y1 T : ℝ} {f : ℝ → ℂ} (hm : 0 < m)
    (h : Lt m y0 y1 (y0 + T) (y1 + T) f (fun t => f t + (T : ℂ) * Complex.I)) {a b : ℤ} (hab : a ≤ b) :
    downSet (fun t => f t + ((T * a : ℝ) : ℂ) * Complex.I) ⊆
        downSet (fun t => f t + ((T * b : ℝ) : ℂ) * Complex.I) ∧
      upSet (fun t => f t + ((T * b : ℝ) : ℂ) * Complex.I) ⊆
        upSet (fun t => f t + ((T * a : ℝ) : ℂ) * Complex.I) := by
  induction b, hab using Int.le_induction with
  | base => exact ⟨Subset.rfl, Subset.rfl⟩
  | succ n _ ih =>
    have s := h.shift (T * n)
    have e : (fun t => f t + (T : ℂ) * Complex.I + ((T * n : ℝ) : ℂ) * Complex.I) =
        (fun t => f t + ((T * ((n + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      funext t; push_cast; ring
    rw [e] at s
    exact ⟨ih.1.trans (s.down_mono hm), (s.up_mono hm).trans ih.2⟩

/-- Ribbons about two consecutive crossing arcs, disjoint from each other and from all translates. -/
theorem two_tubes {m T : ℝ} (hm : 0 < m) {x0 x1 y0 y1 : ℝ} {X Y : Curve}
    (hX : Cross m x0 x1 X) (hY : Cross m y0 y1 Y) (h0 : x0 < y0) (h1 : x1 < y1)
    (h0' : y0 < x0 + T) (h1' : y1 < x1 + T)
    (d1 : Disjoint (range (lineOf X)) (range (lineOf Y)))
    (d2 : Disjoint (range (lineOf Y)) (range (fun t => lineOf X t + (T : ℂ) * Complex.I))) :
    ∃ (F : SphereMap) (V U E : Set Sph) (G : SphereMap) (W Z E' : Set Sph),
      Tube m X F V U E ∧ Tube m Y G W Z E' ∧
      U ∪ Z ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} ∧
      (∀ j : ℤ, Disjoint U (OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' Z)) ∧
      (∀ j : ℤ, j ≠ 0 →
        Disjoint U (OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' U) ∧
        Disjoint Z (OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' Z)) := by
  have LX := line_of hm hX
  have LY := line_of hm hY
  have XY : Lt m x0 x1 y0 y1 (lineOf X) (lineOf Y) := ⟨LX.wall hm, LY.wall hm, h0, h1, d1⟩
  have YX : Lt m y0 y1 (x0 + T) (x1 + T) (lineOf Y) (fun t => lineOf X t + (T : ℂ) * Complex.I) :=
    ⟨LY.wall hm, (LX.wall hm).shift T, h0', h1', d2⟩
  have mid : ∀ {a b : ℝ}, a < b → (a + b) / 2 ∈ Ioo a b := fun h => ⟨by linarith, by linarith⟩
  obtain ⟨c2, Lc2, Xc2, c2Y⟩ := between hm XY (mid XY.h0) (mid XY.h1)
  obtain ⟨e1, Le1, c2e1, e1Y⟩ := between hm c2Y (mid c2Y.h0) (mid c2Y.h1)
  obtain ⟨e2, Le2, Ye2, e2X⟩ := between hm YX (mid YX.h0) (mid YX.h1)
  have back : Lt m ((y0 + (x0 + T)) / 2 + -T) ((y1 + (x1 + T)) / 2 + -T) x0 x1 (fun t => lineOf e2 t + ((-T : ℝ) : ℂ) * Complex.I) (lineOf X) := by
    have s := e2X.shift (-T)
    have e : (fun t => lineOf X t + (T : ℂ) * Complex.I + ((-T : ℝ) : ℂ) * Complex.I) = lineOf X := by
      funext t; push_cast; ring
    rw [e, add_neg_cancel_right, add_neg_cancel_right] at s
    exact s
  obtain ⟨c1, Lc1, e2c1, c1X⟩ := between hm back (mid back.h0) (mid back.h1)
  obtain ⟨d1', Ld1, c1d1, d1X⟩ := between hm c1X (mid c1X.h0) (mid c1X.h1)
  obtain ⟨d2', Ld2, Xd2, d2c2⟩ := between hm Xc2 (mid Xc2.h0) (mid Xc2.h1)
  obtain ⟨p1, Lp1, e1p1, p1Y⟩ := between hm e1Y (mid e1Y.h0) (mid e1Y.h1)
  obtain ⟨p2, Lp2, Yp2, p2e2⟩ := between hm Ye2 (mid Ye2.h0) (mid Ye2.h1)
  have c1c2 := c1X.trans Xc2 hm
  have e1e2 := e1Y.trans Ye2 hm
  have below : ∀ {a0 a1 b0 b1 : ℝ} {c c' : Curve}, Line m a0 a1 c (lineOf c) →
      Line m b0 b1 c' (lineOf c') → Lt m a0 a1 b0 b1 (lineOf c) (lineOf c') →
      Below m a0 a1 b0 b1 c c' (lineOf c) (lineOf c') :=
    fun a b h => ⟨a, b, h.h0, h.h1, h.disj⟩
  obtain ⟨F, hF⟩ := ribbon hm (below Lc1 Ld1 c1d1) (below Ld1 LX d1X) (below LX Ld2 Xd2)
    (below Ld2 Lc2 d2c2) (below Lc1 Lc2 c1c2)
  obtain ⟨G, hG⟩ := ribbon hm (below Le1 Lp1 e1p1) (below Lp1 LY p1Y) (below LY Lp2 Yp2)
    (below Lp2 Le2 p2e2) (below Le1 Le2 e1e2)
  -- translates of the outer lines
  have unshift : ∀ (f : ℝ → ℂ), (fun t => f t + ((T * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) = f := by
    intro f; funext t; simp
  have one : ∀ (f : ℝ → ℂ), (fun t => f t + ((T * ((1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      fun t => f t + (T : ℂ) * Complex.I := by
    intro f; funext t; simp
  have neg : ∀ (f : ℝ → ℂ), (fun t => f t + ((T * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      fun t => f t + ((-T : ℝ) : ℂ) * Complex.I := by
    intro f; funext t; simp
  -- `e2 < D c1`
  have e2Dc1 := e2c1.shift T
  have back' : (fun t => lineOf e2 t + ((-T : ℝ) : ℂ) * Complex.I + (T : ℂ) * Complex.I) =
      lineOf e2 := by
    funext t; push_cast; ring
  rw [back'] at e2Dc1
  simp only [neg_add_cancel_right, add_neg_cancel_right, midpoint_self] at e2Dc1
  have c1e1 := c1c2.trans c2e1 hm
  have c2e2 := c2e1.trans e1e2 hm
  have c2Dc1 := c2e2.trans e2Dc1 hm
  have c1Dc1 := c1c2.trans c2Dc1 hm
  have Dc1Dc2 := c1c2.shift T
  have Dc1De1 := c1e1.shift T
  have c2Dc2 := c2Dc1.trans Dc1Dc2 hm
  have e2De1 := e2Dc1.trans Dc1De1 hm
  have e1De1 := e1e2.trans e2De1 hm
  have De1De2 := e1e2.shift T
  have e2De2 := e2De1.trans De1De2 hm
  have Pc1 := fun a b (h : a ≤ b) => periods hm (T := T) c1Dc1 (a := a) (b := b) h
  have Pc2 := fun a b (h : a ≤ b) => periods hm (T := T) c2Dc2 (a := a) (b := b) h
  have Pe1 := fun a b (h : a ≤ b) => periods hm (T := T) e1De1 (a := a) (b := b) h
  have Pe2 := fun a b (h : a ≤ b) => periods hm (T := T) e2De2 (a := a) (b := b) h
  -- a point of a translated band
  have tr : ∀ (j : ℤ) (S Q : Set ℂ) (x : Sph), x ∈ pt '' S →
      x ∈ OnePoint.map (fun w : ℂ => w + (T : ℂ) * (j : ℂ) * Complex.I) '' (pt '' Q) →
      ∃ w ∈ Q, w + ((T * j : ℝ) : ℂ) * Complex.I ∈ S := by
    rintro j S Q x ⟨z, hz, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, e⟩
    refine ⟨w, hw, ?_⟩
    have : w + (T : ℂ) * (j : ℂ) * Complex.I = z := OnePoint.coe_injective e
    have e' : w + ((T * j : ℝ) : ℂ) * Complex.I = z := by rw [← this]; push_cast; ring
    rw [e']; exact hz
  have up : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, Wall m a0 a1 f → ∀ (j : ℤ) {w : ℂ}, w ∈ upSet f →
      w + ((T * j : ℝ) : ℂ) * Complex.I ∈ upSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) :=
    fun h j _ hw => (h.shift_sides _ _).1.2 hw
  have down : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, Wall m a0 a1 f → ∀ (j : ℤ) {w : ℂ}, w ∈ downSet f →
      w + ((T * j : ℝ) : ℂ) * Complex.I ∈ downSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) :=
    fun h j _ hw => (h.shift_sides _ _).2.2 hw
  have no : ∀ {a0 a1 : ℝ} {f : ℝ → ℂ}, Wall m a0 a1 f → ∀ (j : ℤ) {z : ℂ},
      z ∈ upSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) →
      z ∈ downSet (fun t => f t + ((T * j : ℝ) : ℂ) * Complex.I) → False :=
    fun h j _ a b => (h.shift _).disj.le_bot ⟨a, b⟩
  -- `D⁻¹ c2 < c1` and `D⁻¹ e2 < e1`
  have bk : ∀ {a0 a1 b0 b1 : ℝ} {f g : ℝ → ℂ},
      Lt m a0 a1 (b0 + T) (b1 + T) f (fun t => g t + (T : ℂ) * Complex.I) →
      upSet g ⊆ upSet (fun t => f t + ((T * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro a0 a1 b0 b1 f g h
    have s := h.shift (-T)
    have e : (fun t => g t + (T : ℂ) * Complex.I + ((-T : ℝ) : ℂ) * Complex.I) = g := by
      funext t; push_cast; ring
    rw [e] at s
    rw [neg]
    exact s.up_mono hm
  refine ⟨F, _, _, _, G, _, _, _, hF, hG, ?_, fun j => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · rw [← image_union]
    exact image_mono (union_subset (fun z hz => hz.2) fun z hz => hz.2)
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, hz⟩ := tr j _ _ x hx hx'
    rcases le_or_gt 0 j with k | k
    · have a := c2e1.down_mono hm hz.1.2
      have b := (Pe1 0 j k).1 (by rw [unshift]; exact a)
      exact no (Le1.wall hm) j (up (Le1.wall hm) j hw.1.1) b
    · have a := e2c1.up_mono hm hz.1.1
      rw [← neg] at a
      have b := (Pe2 j (-1) (by omega)).2 a
      exact no (Le2.wall hm) j b (down (Le2.wall hm) j hw.1.2)
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, hz⟩ := tr j _ _ x hx hx'
    rcases lt_or_gt_of_ne hj with k | k
    · have a := bk (g := lineOf c1) c2Dc1 hz.1.1
      have b := (Pc2 j (-1) (by omega)).2 a
      exact no (Lc2.wall hm) j b (down (Lc2.wall hm) j hw.1.2)
    · have a := c2Dc1.down_mono hm hz.1.2
      have b := (Pc1 1 j (by omega)).1 (by rw [one]; exact a)
      exact no (Lc1.wall hm) j (up (Lc1.wall hm) j hw.1.1) b
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, hz⟩ := tr j _ _ x hx hx'
    rcases lt_or_gt_of_ne hj with k | k
    · have e2e1 : Lt m _ _ _ _ (lineOf e2) (fun t => lineOf e1 t + (T : ℂ) * Complex.I) := e2De1
      have a := bk (g := lineOf e1) e2e1 hz.1.1
      have b := (Pe2 j (-1) (by omega)).2 a
      exact no (Le2.wall hm) j b (down (Le2.wall hm) j hw.1.2)
    · have a := e2De1.down_mono hm hz.1.2
      have b := (Pe1 1 j (by omega)).1 (by rw [one]; exact a)
      exact no (Le1.wall hm) j (up (Le1.wall hm) j hw.1.1) b


end IGBlueprint.Lib.N77_4Band
