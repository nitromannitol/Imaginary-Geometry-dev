import IGBlueprint.Lib.N44_2FinLab
import IGBlueprint.Lib.N29_4FinMeasB

/-!
# Node 44.2, step `EdgeStep`: what is known at an observed time

`cut a T`: the path `a` up to `T`, traversed in unit time, and then a vertical line. Its hull data at the time one are those of `a` at
`T`, so the measurability of the hull data at fixed times gives the measurability at the observed times.
`next`: a compact set outside the hull stays outside for a short time (no driver is needed).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE InteractingSLE.Coupling

/-! ### A path cut at a time -/

def cut (a : HalfPath) (T : ℝ≥0) : HalfPath := ⟨fun t => if t ≤ 1 then a.η (t * T) else a.η T + ((t : ℝ) - 1 : ℝ) * Complex.I⟩

variable {a c : HalfPath} {T t : ℝ≥0}

theorem cut_valid (ha : a.valid) (hT : 0 < T) : (cut a T).valid := by
  obtain ⟨h1, h2, h3, -, h5⟩ := ha
  have hc : Continuous (cut a T).η := by
    refine Continuous.if_le (h1.comp (continuous_id.mul continuous_const)) (by fun_prop) continuous_id continuous_const fun x hx => ?_
    have hx' : x = 1 := hx
    simp [hx']
  refine ⟨hc, by simp [cut, h2], fun t => ?_, ?_, ?_⟩
  · simp only [cut]; split_ifs with h
    · exact h3 _
    · have : (1 : ℝ) < t := by exact_mod_cast not_le.1 h
      have := h3 T
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
      linarith
  · refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ (f₁ := fun t : ℝ≥0 => (t : ℝ) - 1) ?_ (tendsto_atTop_add_const_right _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id))
    filter_upwards [eventually_gt_atTop 1] with t ht
    have h6 : (cut a T).η t = a.η T + ((t : ℝ) - 1 : ℝ) * Complex.I := ite_eq_right (not_le.2 ht)
    rw [h6]
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have := h3 T
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    linarith
  · refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
    have key : ∀ y ∈ U, y < 1 → (U ∩ (cut a T).η ⁻¹' H).Nonempty := fun y hy hy1 => by
      have hO : IsOpen ((fun s : ℝ≥0 => s / T) ⁻¹' (U ∩ Iio 1)) := (hU.inter isOpen_Iio).preimage (by fun_prop)
      obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := h5.inter_open_nonempty _ hO ⟨y * T, by
        rw [mem_preimage, mul_div_cancel_right₀ _ hT.ne']; exact ⟨hy, hy1⟩⟩
      refine ⟨s / T, hs1, ?_⟩
      show (cut a T).η (s / T) ∈ H
      have h6 : (cut a T).η (s / T) = a.η (s / T * T) := ite_eq_left (le_of_lt hs2)
      rw [h6, div_mul_cancel₀ _ hT.ne']; exact hs3
    by_cases hx1 : ∃ y ∈ U, 1 < y
    · obtain ⟨y, hy, hy1⟩ := hx1
      refine ⟨y, hy, ?_⟩
      show (cut a T).η y ∈ H
      have h6 : (cut a T).η y = a.η T + ((y : ℝ) - 1 : ℝ) * Complex.I := ite_eq_right (not_le.2 hy1)
      have : (1 : ℝ) < y := by exact_mod_cast hy1
      have := h3 T
      rw [h6]
      show 0 < Complex.im _
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
      linarith
    · push Not at hx1
      rcases (hx1 x hx).lt_or_eq with h | h
      · exact key x hx h
      · obtain ⟨l, hl, hl2⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hx) ⟨0, by rw [h]; exact one_pos⟩
        obtain ⟨y, h6, h7⟩ := exists_between hl
        exact key y (hl2 ⟨h6, h7.le⟩) (h7.trans_eq h)

theorem cut_track (a : HalfPath) (T : ℝ≥0) : (cut a T).track 1 = a.track T := by
  unfold HalfPath.track
  ext z
  constructor
  · rintro ⟨s, ⟨-, hs⟩, rfl⟩
    refine ⟨s * T, ⟨zero_le, mul_le_of_le_one_left zero_le hs⟩, ?_⟩
    exact (ite_eq_left hs).symm
  · rintro ⟨s, ⟨-, hs⟩, rfl⟩
    rcases eq_or_lt_of_le (zero_le (a := T)) with h | h
    · refine ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩
      have : s = 0 := le_antisymm (hs.trans h.ge) zero_le
      show ite _ _ _ = _
      rw [ite_eq_left zero_le, zero_mul, this]
    · refine ⟨s / T, ⟨zero_le, (div_le_one h).2 hs⟩, ?_⟩
      show ite _ _ _ = _
      rw [ite_eq_left ((div_le_one h).2 hs), div_mul_cancel₀ _ h.ne']

/-- The hull data depend on the track only. -/
theorem data_congr {s t : ℝ≥0} (h : a.track s = c.track t) : a.exterior s = c.exterior t ∧ a.cap s = c.cap t ∧ a.g s = c.g t ∧
    (∀ e, a.extent e s = c.extent e t) ∧ (∀ e, a.edge e s = c.edge e t) ∧ ∀ e x, a.mark e x s = c.mark e x t := by
  have h1 : a.exterior s = c.exterior t := by unfold HalfPath.exterior; rw [h]
  have h2 : a.data s = c.data t := by unfold HalfPath.data HalfPath.hydro; rw [h1]
  have h3 : a.g s = c.g t := by unfold HalfPath.g HalfPath.f; rw [h2]
  have h4 : ∀ e, a.extent e s = c.extent e t := fun e => by unfold HalfPath.extent; rw [h]
  have h5 : ∀ x, a.survivingImage s x = c.survivingImage t x := fun x => by unfold HalfPath.survivingImage; rw [h1, h3]
  have h6 : ∀ e, a.edge e s = c.edge e t := fun e => by unfold HalfPath.edge; simp only [h4, h5]
  exact ⟨h1, by unfold HalfPath.cap; rw [h2], h3, h4, h6, fun e x => by unfold HalfPath.mark; rw [h4, h6, h5]⟩

/-! ### Survival for a short time -/

/-- A compact part of an open connected set is in a compact connected part. -/
theorem exists_hold {U K : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U) {p : ℂ} (hp : p ∈ U) :
    ∃ C ⊆ U, IsCompact C ∧ IsPreconnected C ∧ K ⊆ C ∧ p ∈ C := by
  have hP : IsPathConnected U := hU.isConnected_iff_isPathConnected.1 ⟨⟨p, hp⟩, hc⟩
  have h1 : ∀ x : U, ∃ r : ℝ, 0 < r ∧ closedBall (x : ℂ) r ⊆ U := fun x => by
    obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds x.2)
    exact ⟨r, hr, h2⟩
  choose r hr hb using h1
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : U => ball (x : ℂ) (r x)) (fun _ => isOpen_ball) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hKU hx⟩, mem_ball_self (hr _)⟩
  choose γ hγ using fun x : U => hP.joinedIn p hp x x.2
  refine ⟨{p} ∪ ⋃ x ∈ F, (range (γ x) ∪ closedBall (x : ℂ) (r x)), ?_, ?_, ?_, ?_, Or.inl rfl⟩
  · refine union_subset (singleton_subset_iff.2 hp) (iUnion₂_subset fun x _ => union_subset ?_ (hb x))
    rintro _ ⟨s, rfl⟩; exact hγ x s
  · exact isCompact_singleton.union (F.finite_toSet.isCompact_biUnion fun x _ => (isCompact_range (γ x).continuous).union (isCompact_closedBall _ _))
  · have e : ({p} ∪ ⋃ x ∈ F, (range (γ x) ∪ closedBall (x : ℂ) (r x))) =
        ⋃₀ (insert {p} ((fun x : U => range (γ x) ∪ closedBall (x : ℂ) (r x)) '' F)) := by
      rw [sUnion_insert, sUnion_image]; rfl
    rw [e]
    refine isPreconnected_sUnion p _ ?_ ?_
    · rintro s (rfl | ⟨x, -, rfl⟩)
      · rfl
      · exact Or.inl ⟨0, (γ x).source⟩
    · rintro s (rfl | ⟨x, -, rfl⟩)
      · exact isPreconnected_singleton
      · exact (isPreconnected_range (γ x).continuous).union (x : ℂ) ⟨1, (γ x).target⟩ (mem_closedBall_self (hr x).le)
          (convex_closedBall _ _).isPreconnected
  · refine hF.trans (subset_union_of_subset_right (iUnion₂_mono fun x _ => subset_union_of_subset_right ball_subset_closedBall _) _)

/-- **A compact set outside the hull stays outside for a short time.** -/
theorem next (ha : a.valid) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ a.exterior t) : ∃ u > t, K ⊆ a.exterior u := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (ha.1.norm)).isBounded.bddAbove (s := (fun s => ‖a.η s‖) '' Icc 0 (t + 1))
  have hMb : ∀ s ≤ t + 1, ‖a.η s‖ ≤ max M 0 := fun s hs => (hM ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)
  set p : ℂ := ((max M 0 + 1 : ℝ) : ℂ) * Complex.I with hp
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hpi : 0 < p.im := by simp [hp]; positivity
  have hpn : max M 0 < ‖p‖ := by
    rw [hp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hpt : p ∈ a.exterior t := mem_ext' ha hM0 (fun s hs => hMb s (hs.trans le_self_add)) hpi hpn
  have hcU : IsPreconnected (a.exterior t) := by
    rw [ext_eq ha]
    exact HalfPlaneSep.isPreconnected_H_diff_fillH (N29_3.isCompact_image ha.1 t).isClosed (N29_3.isCompact_image ha.1 t).isBounded
  obtain ⟨C, hCU, hCc, hCp, hKC, hpC⟩ := exists_hold (N29_8Fin.ext_open ha t) hcU hK hs hpt
  have hcl : ∀ s, IsClosed (a.track s) := fun s => (N29_3.isCompact_image ha.1 s).isClosed
  have hd : a.η t ∉ C := fun hc => by
    have h1 := hCU hc
    rw [ext_eq ha] at h1
    exact (HalfPlaneSep.H_diff_fillH_subset_H_diff (hcl t) h1).2 ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  obtain ⟨u, hu, hu2⟩ := exists_Ico_subset_of_mem_nhds (ha.1.continuousAt.preimage_mem_nhds (hCc.isClosed.isOpen_compl.mem_nhds hd))
    ⟨t + 1, lt_add_one t⟩
  obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hu (lt_add_one t))
  refine ⟨v, hv1, hKC.trans ?_⟩
  have hdis : Disjoint (a.track v) C := by
    rw [disjoint_left]
    rintro _ ⟨s, ⟨-, hs⟩, rfl⟩ hc
    rcases le_or_gt s t with h | h
    · have h1 := hCU hc
      rw [ext_eq ha] at h1
      exact (HalfPlaneSep.H_diff_fillH_subset_H_diff (hcl t) h1).2 ⟨s, ⟨zero_le, h⟩, rfl⟩
    · exact hu2 ⟨h.le, hs.trans_lt (hv2.trans_le (min_le_left _ _))⟩ hc
  rw [ext_eq ha]
  refine N29_8Fin.ball_sub (hcl v) hCp (hCU.trans (N29_8Fin.ext_sub_H ha t)) hdis hpC ?_
  have := mem_ext' ha hM0 (fun s hs => hMb s (hs.trans (hv2.le.trans (min_le_right _ _)))) hpi hpn
  rwa [ext_eq ha] at this

theorem next_ev (ha : a.valid) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ a.exterior t) : ∀ᶠ s in 𝓝[>] t, K ⊆ a.exterior s := by
  obtain ⟨u, hu, h1⟩ := next ha hK hs
  filter_upwards [Ioo_mem_nhdsGT hu] with s hs'
  rw [ext_eq ha] at h1 ⊢
  exact h1.trans (N29_4Fin.ext_anti hs'.2.le)

end IGBlueprint.Lib.N44_2Fin
