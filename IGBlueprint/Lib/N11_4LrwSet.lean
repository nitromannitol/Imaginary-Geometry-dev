import IGBlueprint.Lib.N11_4LrwCov
import IGBlueprint.Lib.N11_4LrwOrd
import IGBlueprint.Lib.N11_4LrwJn
import IGBlueprint.Lib.N11_4LrsSid

/-!
# Node 11.4, the short curve at a label: a label in its place

What the join needs of one label `X`, moved by its offset `o`: its ways are lanes of the half ring (`Out.lane`), off its skin (`Out.off_skin`), and in the frame of the
chord they are ways off the chord which uses it (`Out.way`); its box lies in the half ring (`box_inside`); what blocks near the label lies in the skin or deep
(`strand_sub`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo
open IGBlueprint.Lib.N11_4Lrs (door spread Skin movedArcs_eq patches_sub dil_open_half pt_half)

theorem near_bottom {d : ℝ} {q : Sph} : q ∈ End.bottom.near d ↔ low (-d) q := Iff.rfl

theorem near_top {d : ℝ} {q : Sph} : q ∈ End.top.near d ↔ high d q := by
  change low (-d) (exchange q) ↔ _
  rw [N10_8Fin.low_exch, neg_neg]

/-- The ring of a window. -/
theorem window (e : End) {L : ℝ} (hL : 0 < L) : ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
    (∀ q, q ∈ e.near (-(8 * L)) → q ∉ e.near (6 * L) → ∃ z : ℂ, q = pt z ∧ r < ‖z‖ ∧ ‖z‖ < R) ∧
    ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → pt z ∈ e.near (-(9 * L)) ∧ pt z ∉ e.near (7 * L) := by
  cases e
  · refine ⟨Real.exp (-(13 / 2 * L)), Real.exp (8 * L), Real.exp_pos _, Real.exp_pos _, fun q h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · rw [near_bottom, neg_neg] at h1
      rw [near_bottom] at h2
      obtain ⟨z, rfl, hz⟩ := pt_of_low h1
      rw [low_pt, not_lt] at h2
      exact ⟨z, rfl, (Real.exp_lt_exp.2 (by linarith)).trans_le h2, hz⟩
    · rw [near_bottom, near_bottom, neg_neg, low_pt, low_pt, not_lt]
      exact ⟨h2.trans (Real.exp_lt_exp.2 (by linarith)), (Real.exp_le_exp.2 (by linarith)).trans h1.le⟩
  · refine ⟨Real.exp (-(8 * L)), Real.exp (13 / 2 * L), Real.exp_pos _, Real.exp_pos _, fun q h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · rw [near_top] at h1 h2
      obtain ⟨z, rfl, hz⟩ := pt_of_not_high h2
      exact ⟨z, rfl, high_pt.1 h1, hz.trans_lt (Real.exp_lt_exp.2 (by linarith))⟩
    · rw [near_top, near_top, high_pt, high_pt, not_lt]
      exact ⟨(Real.exp_lt_exp.2 (by linarith)).trans h1, h2.le.trans (Real.exp_le_exp.2 (by linarith))⟩

theorem not_near_of_high {e : End} {a : ℝ} {q : Sph} (h : high (-a) (e.turn q)) : q ∉ e.near a := fun h' => high_low le_rfl h h'

theorem moved_not_near {e : End} {a b o : ℝ} (h : a + o ≤ b) {q : Sph} (hq : q ∉ e.near a) : dilation (Real.exp (e.sign * o)) q ∉ e.near b := fun h' =>
  hq ((dil_near e o a q).1 (N11_4Md.near_mono h h'))

theorem moved_near {e : End} {a b o : ℝ} (h : b ≤ a + o) {q : Sph} (hq : q ∈ e.near a) : dilation (Real.exp (e.sign * o)) q ∈ e.near b :=
  N11_4Md.near_mono h ((dil_near e o a q).2 hq)

theorem dil_ray {t : ℝ} {s : Side} {q : Sph} (h : q ∈ s.physicalRay) : dilation (Real.exp t) q ∈ s.physicalRay := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨Real.exp t * x, ?_, by change pt _ = pt _; push_cast; rfl⟩
  change 0 < s.sign * (Real.exp t * x)
  have hx' : 0 < s.sign * x := hx
  rw [mul_left_comm]; exact mul_pos (Real.exp_pos t) hx'

section
variable {e : End} {L o σ : ℝ} {X : ArcLabel} {K : Set Curve} {s : Side} {g : ℝ → Sph}

/-- The way moved by the offset. -/
def shifted (e : End) (o : ℝ) (g : ℝ → Sph) (u : ℝ) : Sph := dilation (Real.exp (e.sign * o)) (g u)

theorem Out.lane (h : Out e L X K σ s g) (hL : 0 < L) (o0 : 0 ≤ o) (o1 : o ≤ L) {r R : ℝ}
    (hw : ∀ q, q ∈ e.near (-(8 * L)) → q ∉ e.near (6 * L) → ∃ z : ℂ, q = pt z ∧ r < ‖z‖ ∧ ‖z‖ < R) : Lane s r R (shifted e o g) where
  cont := (dil_cont _).comp_continuousOn h.cont
  half := fun u hu => dil_open_half (h.half u hu)
  wall := dil_ray h.wall
  ring := fun u hu => by
    refine hw _ (moved_near (a := -(36 / 5 * L)) (by linarith) ?_) (moved_not_near (a := 21 / 5 * L) (by linarith) (not_near_of_high (h.up u hu)))
    change low _ _
    rw [neg_neg]; exact h.down u hu

theorem closure_skin : closure (Skin e o X K) ⊆ dilation (Real.exp (e.sign * o)) '' (closure (spread K) ∪ ⋃ k ∈ Iio (X.broad.n - 1), closure (X.broad.patch k)) := by
  rw [Skin, closure_union, (finite_Iio _).closure_biUnion, movedArcs_eq, dil_closure, image_union, image_iUnion₂]
  refine union_subset_union_right _ (iUnion₂_mono fun k _ => ?_)
  rw [closure_patchAt]

theorem Out.off_skin (h : Out e L X K σ s g) : ∀ u ∈ Icc (0 : ℝ) 1, shifted e o g u ∉ closure (Skin e o X K) := fun u hu hq => by
  obtain ⟨q, hq, e1⟩ := closure_skin hq
  obtain rfl := dil_inj _ e1
  rcases hq with hq | hq
  · exact h.arcs u hu hq
  · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
    have hk' : k < X.broad.n - 1 := hk
    exact h.patch u hu k (by omega) hq

/-- The way in the frame of the chord. -/
theorem Out.way (h : Out e L X K σ s g) (hL : 1 ≤ L) (hB : X.B.valid) (hchk : X.checkArc = checkArc e L K) {D : ℝ} {c : Curve}
    (hu : Uses X e (moveHeight (e.sign * (D + o)) c)) : WayTo s c (dilation (Real.exp (e.sign * D)) '' (shifted e o g '' Icc 0 1)) := by
  have cg : ContinuousOn (shifted e o g) (Icc 0 1) := (dil_cont _).comp_continuousOn h.cont
  have cl : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ closure IGBlueprint.half ∧ g u ≠ pole := fun u hu => by
    rcases hu.2.lt_or_eq with h1 | rfl
    · have h2 := h.half u ⟨hu.1, h1⟩
      exact ⟨subset_closure h2, fun h3 => N17_2Comp.pole_not_mem_half (h3 ▸ h2)⟩
    · obtain ⟨x, -, h2⟩ := h.wall
      rw [← h2]; exact ⟨N7_3Fin.realPt_mem x, OnePoint.coe_ne_infty _⟩
  refine ⟨(isCompact_Icc.image_of_continuousOn cg).image (dil_cont _), (isPreconnected_Icc.image _ cg).image _ (dil_cont _).continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact dil_half (dil_half (cl u hu).1)
  · rintro ⟨_, ⟨u, hu, rfl⟩, h1⟩
    obtain ⟨z, hz⟩ := N11_4GeoA.exists_pt (cl u hu).2
    unfold shifted at h1
    rw [hz] at h1
    exact OnePoint.coe_ne_infty _ h1
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨u, hu', rfl⟩, rfl⟩ hc
    refine h.off_chord hL hB hchk hu u hu' ?_
    rw [trace_moved]
    refine ⟨_, hc, ?_⟩
    unfold shifted
    rw [dil_exp, dil_exp, show -(e.sign * (D + o)) + e.sign * D + e.sign * o = 0 by ring, dil_zero_exp]
  · exact ⟨_, ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩, dil_ray (dil_ray h.wall)⟩

/-- The box lies in the half ring. -/
theorem box_inside (hL : 0 < L) (hB : X.B.valid) (hb : X.B.area ⊆ band 0 (L / 2)) (o0 : 0 ≤ o) (o1 : o ≤ L) {r R : ℝ}
    (hw : ∀ q, q ∈ e.near (-(8 * L)) → q ∉ e.near (6 * L) → ∃ z : ℂ, q = pt z ∧ r < ‖z‖ ∧ ‖z‖ < R) : Disjoint (boxAt e o X.B) (outer r R) := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ h
  have hbq := hb hq
  have n1 : q ∈ e.near (-L) := by
    obtain ⟨h1, h2⟩ := hbq
    rw [zero_add] at h1
    rw [zero_sub] at h2
    cases e
    · rw [near_bottom, neg_neg]; exact N11_4Fam.low_of_not_high (by linarith) h1
    · rw [near_top]; exact N11_4Fam.high_of_not_low (by linarith) h2
  obtain ⟨z, hz, h1, h2⟩ := hw _ (moved_near (a := -L) (o := o) (by linarith) n1) (moved_not_near (a := L) (by linarith) (not_near_of_band e (by linarith) hbq))
  have h3 := dil_open_half (t := e.sign * o) (hB.2.2 hq)
  exact not_outer.2 ⟨z, hz, pt_half.1 (hz ▸ h3), h1, h2⟩ h

/-- The middle of the side `v` lies in the closed first patch, and the crossings in the central arcs. -/
def Snug (X : ArcLabel) (G : BoxData) (K : Set Curve) : Prop :=
  0 < X.broad.n - 1 ∧ vMid X.B ⊆ closure (X.broad.patch 0) ∧ ∀ x ∈ G.K, ∃ m ∈ K, x.trace ⊆ m.trace

theorem strand_sub {J : Junction} {X : ArcLabel} {F : BoxData} (hs : Snug X F K) {n : ℝ} (hn : X.broad.patch (X.broad.n - 1) = J.e.near (n * L))
    (h8 : 8 ≤ n) (hL : 0 < L) (o0 : 0 ≤ o) : J.strand ⟨X, F, K, o⟩ ⊆ closure (J.e.near (8 * L)) ∪ closure (Skin J.e o X K) := by
  obtain ⟨h0, h1, h2⟩ := hs
  refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
  · refine (patches_sub hn).trans (union_subset_union_left _ (closure_mono (N11_4Md.near_mono ?_)))
    nlinarith
  · refine Subset.trans ?_ subset_union_right
    have h3 : dilation (Real.exp (J.e.sign * o)) '' vMid X.B ⊆ closure (patchAt J.e o X.broad 0) := by
      rw [closure_patchAt]; exact image_mono h1
    exact h3.trans (closure_mono fun z hz => Or.inr (mem_iUnion₂.2 ⟨0, h0, hz⟩))
  · exact (subset_union_left.trans subset_closure).trans subset_union_right
  · refine Subset.trans ?_ ((subset_union_left.trans subset_closure).trans subset_union_right)
    refine iUnion₂_subset fun x hx => ?_
    obtain ⟨m, hm, hxm⟩ := h2 x hx
    refine Subset.trans ?_ (subset_iUnion₂ m hm)
    rw [trace_movedTo, trace_movedTo]
    exact image_mono hxm

end

end IGBlueprint.Lib.N11_4Lrw
