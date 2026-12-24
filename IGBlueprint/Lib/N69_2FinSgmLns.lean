import IGBlueprint.Lib.N69_2FinStaChr

/-!
# Node 69.2, `SeamGerm`: a half disc between a line and its next sheet is in a lens

`E` maps the points of a half disc off the two lines, the positive real points to the first line and the negative ones to its next sheet.
**`half_lens`**: then the half disc is in one lens, and the image of the tip is the entry of this lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc pk Below Gap)
open IGBlueprint.Lib.N29_7Fin (sheet_zero sheet_line)
open IGBlueprint.Lib.N29_8Geo (Pair)

/-- The closed half disc without its tip. -/
def tipped (δ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < δ} \ {0}

theorem half_ne {δ : ℝ} {z : ℂ} (hz : z ∈ halfDisk δ) : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl (0 : ℝ) hz.1

theorem half_tipped (δ : ℝ) : halfDisk δ ⊆ tipped δ := fun _ hz => ⟨⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩, half_ne hz⟩

theorem half_dense {δ : ℝ} {z : ℂ} (h0 : 0 ≤ z.im) (h : ‖z‖ < δ) : z ∈ closure (halfDisk δ) := by
  have h2 : ball (0 : ℂ) δ ∩ closure H ⊆ closure (ball 0 δ ∩ H) := isOpen_ball.inter_closure
  have h3 := h2 ⟨mem_ball_zero_iff.2 h, N29_7Fin.mem_clH.2 h0⟩
  rwa [inter_comm] at h3

theorem half_conn (δ : ℝ) : IsPreconnected (halfDisk δ) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem real_tipped {δ x : ℝ} (hx : x ≠ 0) (h : |x| < δ) : (x : ℂ) ∈ tipped δ :=
  ⟨⟨by simp, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩, fun e => hx (Complex.ofReal_eq_zero.1 (mem_singleton_iff.1 e))⟩

variable {p : Seed} {θ φ : ℝ} {a c : PlaneRay} {E : ℂ → ℂ} {q : ℂ} {δ s t : ℝ}

/-- **The half disc is in one lens, with the tip at the entry.** -/
theorem half_lens (hP : Pair p θ φ a c) (hδ : 0 < δ) (hc : ContinuousOn E (tipped δ))
    (hoff : ∀ z ∈ halfDisk δ, E z ∉ range a.tipLog ∧ E z ∉ range (deck 1 ∘ a.tipLog))
    (hr : ∀ x : ℝ, x ∈ Ioo 0 δ → E x ∈ range a.tipLog ∧ E x ∉ range (deck 1 ∘ a.tipLog))
    (hl : ∀ x : ℝ, x ∈ Ioo (-δ) 0 → E x ∈ range (deck 1 ∘ a.tipLog) ∧ E x ∉ range a.tipLog)
    (h0 : Tendsto (pk ∘ E) (𝓝[tipped δ] 0) (𝓝 q)) (hs : s ∈ Icc (0 : ℝ) 1) (h1 : lineArc a.tipLog s = q) (ht : t ∈ Icc (0 : ℝ) 1)
    (h2 : lineArc (deck 1 ∘ a.tipLog) t = q)
    (hgt : ∃ s' ∈ Icc (0 : ℝ) 1, s < s' ∧ ∃ x ∈ Ioo 0 δ, lineArc a.tipLog s' = pk (E (x : ℝ))) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ MapsTo E (halfDisk δ) (points l.dom) ∧ l.entry = pt q ∧
      ∀ x : ℝ, x ≠ 0 → |x| < δ → E x ∉ points l.dom ∧ pk (E x) ≠ q := by
  set f := a.tipLog with hf
  set g := deck 1 ∘ a.tipLog with hg
  have lf : ProperLine f := hP.old.line
  have lg : ProperLine g := N29_2.properLine_deck lf 1
  have hfg : Below f g := hP.below.1.trans hP.below.2
  have hcl : ∀ x : ℝ, x ≠ 0 → |x| < δ → E x ∈ closure (E '' halfDisk δ) := fun x hx hxd =>
    ((hc _ (real_tipped hx hxd)).mono (half_tipped δ)).mem_closure_image (half_dense (by simp) (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have hcon : IsPreconnected (E '' halfDisk δ) := (half_conn δ).image _ (hc.mono (half_tipped δ))
  have hx1 : δ / 2 ≠ 0 ∧ |δ / 2| < δ ∧ δ / 2 ∈ Ioo 0 δ := ⟨by positivity, by rw [abs_of_pos (by positivity)]; linarith, by positivity, by linarith⟩
  have hx2 : -(δ / 2) ≠ 0 ∧ |-(δ / 2)| < δ ∧ -(δ / 2) ∈ Ioo (-δ) 0 := ⟨neg_ne_zero.2 hx1.1, by rw [abs_neg]; exact hx1.2.1, by linarith, by linarith⟩
  -- the side of the first line
  have up : E '' halfDisk δ ⊆ upSet f := by
    obtain ⟨hU, hD, hd, hcc, -⟩ := lf.sides'
    have hsub : E '' halfDisk δ ⊆ upSet f ∪ downSet f := by rintro _ ⟨z, hz, rfl⟩; rw [hcc]; exact (hoff z hz).1
    rcases hcon.subset_or_subset hU hD hd hsub with h | h
    · exact h
    exfalso
    obtain ⟨h3, h4⟩ := hl _ hx2.2.2
    obtain ⟨r, hr'⟩ := h3
    have h5 := (N29_5Fin.mem_closure_downSet lf).1 (closure_mono h (hcl _ hx2.1 hx2.2.1))
    have h6 : E (-(δ / 2) : ℝ) ∈ upSet f ∪ downSet f := by rw [hcc]; exact h4
    exact hfg.up lg r (hr' ▸ h6.resolve_left h5)
  have down : E '' halfDisk δ ⊆ downSet g := by
    obtain ⟨hU, hD, hd, hcc, -⟩ := lg.sides'
    have hsub : E '' halfDisk δ ⊆ upSet g ∪ downSet g := by rintro _ ⟨z, hz, rfl⟩; rw [hcc]; exact (hoff z hz).2
    rcases hcon.subset_or_subset hU hD hd hsub with h | h
    · exfalso
      obtain ⟨h3, h4⟩ := hr _ hx1.2.2
      obtain ⟨r, hr'⟩ := h3
      have h5 := (N29_5Fin.mem_closure_upSet lg).1 (closure_mono h (hcl _ hx1.1 hx1.2.1))
      have h6 : E (δ / 2 : ℝ) ∈ upSet g ∪ downSet g := by rw [hcc]; exact h4
      exact hfg.down lf r (hr' ▸ h6.resolve_right h5)
    · exact h
  have hgap : E '' halfDisk δ ⊆ Gap f g := fun z hz => ⟨up hz, down hz⟩
  obtain ⟨z₀, hz₀⟩ : (halfDisk δ).Nonempty := by
    refine closure_nonempty_iff.1 ⟨0, half_dense (by simp) (by simpa using hδ)⟩
  obtain ⟨l, l1, l2, l3⟩ := N29_9Fin.exists_lens_at hP (hgap ⟨z₀, hz₀, rfl⟩)
  have hG := N29_7Fin.gap_sheets hP.old p θ
  have hin : MapsTo E (halfDisk δ) (points l.dom) := by
    obtain ⟨y, hy, hU⟩ := l1.1.2.1
    rw [hU] at l3 ⊢
    rw [connectedComponentIn_eq l3]
    intro z hz
    refine hcon.subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ ?_ ⟨z, hz, rfl⟩
    rw [hG]; exact hgap
  have hdg : points l.dom ⊆ Gap f g := by
    obtain ⟨y, hy, hU⟩ := l1.1.2.1
    rw [hU, ← hG]; exact connectedComponentIn_subset _ _
  have hroom : ∀ y ∈ closure (E '' halfDisk δ), pt (pk y) ∈ closure l.room := fun y hy => by
    have h3 : Continuous fun y : ℂ => pt (pk y) := OnePoint.continuous_coe.comp N29_5Fin.continuous_pk
    refine closure_mono ?_ (image_closure_subset_closure_image h3 ⟨y, hy, rfl⟩)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨E z, hin hz, rfl⟩
  have e0 : (sheets p θ a.sequence 0).pos = f := sheet_zero hP.old p θ
  have e1 : (sheets p θ a.sequence 1).pos = g := (sheet_line hP.old p θ 1).2.1
  have hq : pt q ∈ closure l.room := by
    have hne : (𝓝[halfDisk δ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (half_dense (by simp) (by simpa using hδ))
    have h3 : Tendsto (fun z => pt (pk (E z))) (𝓝[halfDisk δ] 0) (𝓝 (pt q)) :=
      (OnePoint.continuous_coe.tendsto q).comp (h0.mono_left (nhdsWithin_mono _ (half_tipped δ)))
    refine mem_closure_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using ⟨E z, hin hz, rfl⟩
  have hen : l.entry = pt q := by
    obtain ⟨s', hs', hlt, x, hx, hxe⟩ := hgt
    have h3 := entry_of (a := sheets p θ a.sequence 0) (c := sheets p θ a.sequence 1) (l := l) (by rw [e0]; exact lf) (by rw [e0, e1])
      (by rw [e0, e1]; exact hfg) l1.1 hs ht (by rw [e0, e1, h1, h2]) (by rw [e0, h1]; exact hq)
      ⟨s', hs', hlt, by
        rw [e0, hxe]; exact hroom _ (hcl x hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2))⟩
    rw [h3, e0, h1]
  refine ⟨l, l1, l2, hin, hen, fun x hx hxd => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h3, h4⟩ := hdg h
    rcases lt_or_gt_of_ne hx with h5 | h5
    · obtain ⟨r, hr'⟩ := (hl x ⟨by linarith [(abs_lt.1 hxd).1], h5⟩).1
      exact (N29_5Fin.range_notMem_sides lg r).2 (hr' ▸ h4)
    · obtain ⟨r, hr'⟩ := (hr x ⟨h5, (abs_lt.1 hxd).2⟩).1
      exact (N29_5Fin.range_notMem_sides lf r).1 (hr' ▸ h3)
  · -- the tip is on both lines
    have hD : q ∈ N29_5Fin.Diam := h ▸ N29_5Fin.pk_mem _
    have m1 := N29_5Fin.mem_Ioo_of_Diam hs (h1.symm ▸ hD)
    have m2 := N29_5Fin.mem_Ioo_of_Diam ht (h2.symm ▸ hD)
    rw [N29_5Fin.lineArc_mid m1] at h1
    rw [N29_5Fin.lineArc_mid m2] at h2
    have k1 := N29_5Fin.pk_injective (h1.trans h.symm)
    have k2 := N29_5Fin.pk_injective (h2.trans h.symm)
    rcases lt_or_gt_of_ne hx with h5 | h5
    · exact (hl x ⟨by linarith [(abs_lt.1 hxd).1], h5⟩).2 ⟨_, k1⟩
    · exact (hr x ⟨h5, (abs_lt.1 hxd).2⟩).2 ⟨_, k2⟩

end IGBlueprint.Lib.N69_2Fin
