import IGBlueprint.Lib.N29_8PlaneRel
import IGBlueprint.Lib.N17_1FinScale

/-!
# Node 29.8, from the plane to the fibres: the image of the map of a code

`log_eq`: the line of a code is the log line of the ray. `image_eq`: the map of a code has the same image as the lens
which contains its base point. `exists_mob`: two conformal maps of the half-plane onto the same set differ by a
real Möbius map.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin

/-- Two continuous logarithms with one common value are equal. -/
theorem log_unique {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t, Complex.exp (f t) = Complex.exp (g t))
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  choose n hn using fun t => Complex.exp_eq_exp_iff_exists_int.1 (h t)
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hc : Continuous fun t => (n t : ℂ) := by
    have h1 : (fun t => (n t : ℂ)) = fun t => (f t - g t) / (2 * π * Complex.I) := funext fun t => by
      rw [hn t]; field_simp; ring
    rw [h1]; exact (hf.sub hg).div_const _
  have hc' : Continuous n := by
    have h1 : IsClosedEmbedding (fun m : ℤ => (m : ℂ)) := Complex.isClosedEmbedding_intCast
    exact h1.isEmbedding.continuous_iff.2 hc
  have h2 : n t = n 0 := PreconnectedSpace.constant inferInstance hc'
  have h3 : n 0 = 0 := by
    have h4 := hn 0
    rw [h0] at h4
    have h5 : (n 0 : ℂ) * (2 * π * Complex.I) = 0 := by linear_combination -h4
    exact_mod_cast (mul_eq_zero.1 h5).resolve_right hpi
  rw [hn t, h2, h3]; push_cast; ring

theorem log_eq {a : RayPath} (hf : Fine (rayDecode a)) {L : C(ℝ, ℂ)} (h : LineOK a L) :
    (L : ℝ → ℂ) = (rayDecode a).tipLog :=
  funext fun t => log_unique L.continuous hf.cont (fun t => (h.lift t).trans (hf.exp t).symm)
    (h.zero.trans (log0_eq hf.gen (hf.ne 0))) t

/-- A connected set off a line is on one side. -/
theorem up_of_conn {f : ℝ → ℂ} {V : Set ℂ} (hV : IsPreconnected V) (hd : V ⊆ (range f)ᶜ) {x : ℂ} (hx : x ∈ V) :
    (x ∈ upSet f → V ⊆ upSet f) ∧ (x ∈ downSet f → V ⊆ downSet f) := by
  constructor
  all_goals
    intro h v hv
    refine (show ∀ᶠ y : ℝ in _, _ from h).mono fun y hy => ?_
    rw [connectedComponentIn_eq hy]
    exact hV.subset_connectedComponentIn hx hd hv

variable {n j : ℕ} {L : ℝ → ℂ} {F : C(Hs, ℂ)}

theorem ext0_cont (F : C(Hs, ℂ)) : ContinuousOn (ext0 F) H := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact F.continuous.congr fun z => (ext0_eq _ z.2).symm

theorem ext0_image (F : C(Hs, ℂ)) : ext0 F '' H = range F := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (ext0_eq _ hz).symm⟩
  · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, ext0_eq _ z.2⟩

theorem ChartOK.injOn (h : ChartOK n j L F) : InjOn (ext0 F) H := fun z hz w hw he => by
  by_contra hne
  refine h.inj ⟨z, hz⟩ ⟨w, hw⟩ (fun h1 => hne (congrArg Subtype.val h1)) ?_
  rw [ext0_eq _ hz, ext0_eq _ hw] at he
  exact congrArg Complex.exp he

theorem ChartOK.open (h : ChartOK n j L F) : IsOpen (range F) := by
  rw [← ext0_image]; exact N24_3Fin.isOpen_image isOpen_Hp h.diff h.injOn

theorem range_conn (F : C(Hs, ℂ)) : IsPreconnected (range F) := by
  rw [← ext0_image]
  exact (N29_7Fin.convex_H.isPreconnected).image _ (ext0_cont F)

/-- **The image of `F` is closed in the complement of the two lines.** -/
theorem ChartOK.closed (h : ChartOK n j L F) {w : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ t, ε ≤ ‖w - L t‖ ∧ ε ≤ ‖w - deck 1 (L t)‖) (hc : w ∈ closure (range F)) : w ∈ range F := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨R, hR⟩ := exists_nat_gt (‖w‖ + 1)
  obtain ⟨N, hN⟩ := h.prop R m
  have hK : IsCompact (F '' (CompactExhaustion.choice Hs N)) :=
    ((CompactExhaustion.choice Hs).isCompact N).image F.continuous
  by_contra hcon
  have hw' : w ∉ F '' (CompactExhaustion.choice Hs N) := fun ⟨z, _, hz⟩ => hcon ⟨z, hz⟩
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hw'
  set s := min r (min 1 (1 / ((m : ℝ) + 1))) with hs
  have hs0 : 0 < s := lt_min hr (lt_min one_pos (by positivity))
  have hd : Dense (range (denseSeq Hs)) := denseRange_denseSeq Hs
  have hcl : w ∈ closure (F '' range (denseSeq Hs)) := by
    have h1 : range F ⊆ closure (F '' range (denseSeq Hs)) := by
      rw [← image_univ, ← hd.closure_eq]; exact image_closure_subset_closure_image F.continuous
    exact closure_minimal h1 isClosed_closure hc
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 hcl s hs0
  rw [dist_eq_norm] at hi
  have h1 : s ≤ r := min_le_left _ _
  have h2 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : s ≤ 1 / ((m : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rcases hN i with h4 | h4 | ⟨t, h4 | h4⟩
  · have h5 : F (denseSeq Hs i) ∈ ball w r := by rw [mem_ball, dist_comm, dist_eq_norm]; linarith
    exact hrK h5 ⟨_, h4, rfl⟩
  · have h5 := norm_sub_norm_le (F (denseSeq Hs i)) w
    rw [norm_sub_rev] at h5; linarith
  · have h5 := (hw t).1
    have h6 := norm_add_le (w - F (denseSeq Hs i)) (F (denseSeq Hs i) - L t)
    rw [sub_add_sub_cancel] at h6; linarith
  · have h5 := (hw t).2
    have h6 := norm_add_le (w - F (denseSeq Hs i)) (F (denseSeq Hs i) - deck 1 (L t))
    rw [sub_add_sub_cancel] at h6; linarith

/-- A point off a proper line has a positive distance from it. -/
theorem line_far {f : ℝ → ℂ} (hf : ProperLine f) {w : ℂ} (hw : w ∉ range f) : ∃ ε > 0, ∀ t, ε ≤ ‖w - f t‖ := by
  have hcl : IsClosed (range f) := by
    rw [← isOpen_compl_iff, ← hf.sides.2.2.2.1]
    exact hf.sides.1.union hf.sides.2.1
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl w hw
  refine ⟨ε, hε, fun t => ?_⟩
  by_contra hcon
  have h1 : f t ∈ ball w ε := by rw [mem_ball, dist_comm, dist_eq_norm]; exact not_le.1 hcon
  exact h h1 (mem_range_self t)

theorem image_eq {e : PlaneRay} (hc : Clean e) {p : Seed} {θ : ℝ} {l : Lens}
    (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) (h : ChartOK n j e.tipLog F)
    (hn : denseSeq ℂ n ∈ points l.dom) : range F = points l.dom := by
  have hsub := hc.dom_sub hl
  obtain ⟨x, hx, hU⟩ := hl.2.1
  rw [gap_sheets hc.fine] at hx hU
  have hn' : denseSeq ℂ n ∈ range F := h.base
  have ho1 : range F ⊆ (range e.tipLog)ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨t, ht⟩; exact (h.off z t).1 ht.symm
  have ho2 : range F ⊆ (range (deck 1 ∘ e.tipLog))ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨t, ht⟩; exact (h.off z t).2 ht.symm
  refine Subset.antisymm ?_ ?_
  · have h1 : range F ⊆ Gap e.tipLog (deck 1 ∘ e.tipLog) := fun v hv =>
      ⟨(up_of_conn (range_conn F) ho1 hn').1 (hsub hn).1 hv, (up_of_conn (range_conn F) ho2 hn').2 (hsub hn).2 hv⟩
    rw [hU] at hn ⊢
    rw [connectedComponentIn_eq hn]
    exact (range_conn F).subset_connectedComponentIn hn' h1
  · have hcon : IsPreconnected (points l.dom) := by rw [hU]; exact isPreconnected_connectedComponentIn
    refine hcon.subset_of_closure_inter_subset h.open ⟨_, hn, hn'⟩ ?_
    rintro w ⟨hw, hwd⟩
    have h1 : w ∉ range e.tipLog := by
      obtain ⟨y, hy⟩ := (show ∀ᶠ y : ℝ in atTop, _ from (hsub hwd).1).exists
      exact connectedComponentIn_subset _ _ hy
    have h2 : w ∉ range (deck 1 ∘ e.tipLog) := by
      obtain ⟨y, hy⟩ := (show ∀ᶠ y : ℝ in atBot, _ from (hsub hwd).2).exists
      exact connectedComponentIn_subset _ _ hy
    obtain ⟨ε₁, he1, h1⟩ := line_far hc.fine.line h1
    obtain ⟨ε₂, he2, h2⟩ := line_far (properLine_deck hc.fine) h2
    exact h.closed (lt_min he1 he2) (fun t => ⟨(min_le_left _ _).trans (h1 t), (min_le_right _ _).trans (h2 t)⟩) hw

open QuantumZipper.CA (realMobius) in
/-- **Two conformal maps of the half-plane onto the same set differ by a real Möbius map.** -/
theorem exists_mob {f g : ℂ → ℂ} {V : Set ℂ} (hfd : DifferentiableOn ℂ f H) (hfb : BijOn f H V)
    (hgd : DifferentiableOn ℂ g H) (hgb : BijOn g H V) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ ∀ z ∈ H, realMobius a b c d z ∈ H ∧ f z = g (realMobius a b c d z) := by
  obtain ⟨hid, hib⟩ := InteractingSLE.isConformalBijection_invFunOn isOpen_Hp ⟨hgd, hgb⟩
  obtain ⟨a, b, c, d, hdet, hM⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H
    (hid.comp hfd hfb.mapsTo) (hib.comp hfb)
  refine ⟨a, b, c, d, hdet, fun z hz => ?_⟩
  have h1 : Function.invFunOn g H (f z) = realMobius a b c d z := hM hz
  have h2 := hgb.surjOn (hfb.mapsTo hz)
  rw [← h1]
  exact ⟨Function.invFunOn_mem h2, (Function.invFunOn_eq h2).symm⟩

end IGBlueprint.Lib.N29_8Plane
