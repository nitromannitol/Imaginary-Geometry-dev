import IGBlueprint.Lib.N49_5FinMvb

/-!
# Node 49.5: the size of a point of the cover

`siz x` is the distance of the projection from the target in the disc. The part of small size and the part of large size are connected
(`low_conn`, `high_conn`), so a disk whose boundary has large (small) size has large (small) size (`dom_ge`, `dom_le`). Small size
means near the seed (`siz_seed`), and, uniformly in the target, near the target below (`siz_of_near`, `near_of_siz`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up bb bb_pt bb_pole up_ne up_cont ex_up up_tendsto dual_seed sub_star_ne)
open IGBlueprint.Lib.N59_2Fin (ex closure_half_im)
open IGBlueprint.Lib.N60_2Fin (up_zero up_closure)

variable {u v : ℂ} {x y : Sph} {η r : ℝ} {U : Region}

theorem siz_up (T : ℂ) : siz (up T) = Real.exp T.re := by rw [siz_eq (up_ne T), ex_up, Complex.norm_exp]

theorem up_of (hx : x ∈ closure half) (h0 : x ≠ pt 0) : ∃ T : ℂ, T.re ≤ 0 ∧ up T = x := by
  refine ⟨lg x, ?_, up_lg h0⟩
  have h1 := norm_ex_le hx h0
  rw [← exp_lg, Complex.norm_exp] at h1
  exact Real.exp_le_one_iff.1 h1

theorem siz_le_one (hx : x ∈ closure half) : siz x ≤ 1 := by
  by_cases h0 : x = pt 0
  · rw [h0, siz_zero]; exact zero_le_one
  · rw [siz_eq h0]; exact norm_ex_le hx h0

theorem siz_pole : siz pole = 1 := by rw [← up_zero, siz_up]; simp

theorem siz_pos (h0 : x ≠ pt 0) : 0 < siz x := by rw [siz_eq h0]; exact norm_pos_iff.2 (ex_ne x)

theorem up_far : Tendsto (fun n : ℕ => up (-(n : ℂ))) atTop (𝓝 (pt 0)) := by
  refine up_tendsto ?_
  simp only [norm_neg, Complex.norm_natCast]
  exact tendsto_natCast_atTop_atTop

/-- The part of small size is connected. -/
theorem low_conn (hr : 0 < r) (h1 : r ≤ 1) : IsPreconnected {x ∈ closure half | siz x < r} := by
  have h2 : IsPreconnected (up '' {T : ℂ | T.re < Real.log r}) := (convex_halfSpace_re_lt _).isPreconnected.image _ up_cont.continuousOn
  have h3 : {x ∈ closure half | siz x < r} = insert (pt 0) (up '' {T : ℂ | T.re < Real.log r}) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      by_cases h0 : x = pt 0
      · exact Or.inl h0
      · obtain ⟨T, -, rfl⟩ := up_of hx h0
        rw [siz_up] at h
        exact Or.inr ⟨T, (Real.lt_log_iff_exp_lt hr).2 h, rfl⟩
    · rintro (rfl | ⟨T, hT, rfl⟩)
      · exact ⟨N17_2Chart.pt_zero_mem, by rw [siz_zero]; exact hr⟩
      · have hT : T.re < Real.log r := hT
        exact ⟨up_closure (hT.le.trans (Real.log_nonpos hr.le h1)), by rw [siz_up]; exact (Real.lt_log_iff_exp_lt hr).1 hT⟩
  rw [h3]
  refine h2.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine mem_closure_of_tendsto up_far ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log r)
  filter_upwards [eventually_ge_atTop n] with m hm
  refine ⟨_, ?_, rfl⟩
  show (-(m : ℂ)).re < _
  have : (n : ℝ) ≤ m := by exact_mod_cast hm
  simp; linarith

/-- The part of large size is connected. -/
theorem high_conn (hr : 0 < r) : IsPreconnected {x ∈ closure half | r < siz x} := by
  have h3 : {x ∈ closure half | r < siz x} = up '' ({T : ℂ | Real.log r < T.re} ∩ {T | T.re ≤ 0}) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have h0 : x ≠ pt 0 := fun e => by rw [e, siz_zero] at h; linarith
      obtain ⟨T, hT, rfl⟩ := up_of hx h0
      rw [siz_up] at h
      exact ⟨T, ⟨(Real.log_lt_iff_lt_exp hr).2 h, hT⟩, rfl⟩
    · rintro ⟨T, ⟨hT, h0⟩, rfl⟩
      exact ⟨up_closure h0, by rw [siz_up]; exact (Real.log_lt_iff_lt_exp hr).1 hT⟩
  rw [h3]
  exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_le _)).isPreconnected.image _ up_cont.continuousOn

/-- A domain with boundary of large size has large size. -/
theorem dom_ge (hU : IsOpen U) (hh : U ⊆ half) (hr : 0 < r) (h1 : r ≤ 1) (hf : ∀ x ∈ frontier U, r ≤ siz x) : ∀ x ∈ closure U, r ≤ siz x := by
  have key : ∀ x ∈ U, r ≤ siz x := by
    intro x hx
    by_contra h
    have h2 := N14_1.subset_of_frontier (low_conn hr h1) hU (fun y hy hf' => absurd (hf y hf') (not_le.2 hy.2))
      ⟨x, ⟨subset_closure (hh hx), not_le.1 h⟩, hx⟩
    have h3 : pt 0 ∈ U := h2 ⟨N17_2Chart.pt_zero_mem, by rw [siz_zero]; exact hr⟩
    exact N7_3Fin.realPt_not_half 0 (by rw [N7_3Fin.realPt_zero]; exact hh h3)
  intro x hx
  by_cases h : x ∈ U
  · exact key x h
  · exact hf x (by rw [hU.frontier_eq]; exact ⟨hx, h⟩)

/-- A domain with boundary of small size has small size. -/
theorem dom_le (hU : IsOpen U) (hh : U ⊆ half) (hr : 0 < r) (h1 : r < 1) (hf : ∀ x ∈ frontier U, siz x ≤ r) : ∀ x ∈ closure U, siz x ≤ r := by
  have key : ∀ x ∈ U, siz x ≤ r := by
    intro x hx
    by_contra h
    have h2 := N14_1.subset_of_frontier (high_conn hr) hU (fun y hy hf' => absurd (hf y hf') (not_le.2 hy.2))
      ⟨x, ⟨subset_closure (hh hx), not_le.1 h⟩, hx⟩
    have h3 : pole ∈ U := h2 ⟨N17_2Chart.pole_mem, by rw [siz_pole]; exact h1⟩
    exact N17_2Comp.pole_not_mem_half (hh h3)
  intro x hx
  by_cases h : x ∈ U
  · exact key x h
  · exact hf x (by rw [hU.frontier_eq]; exact ⟨hx, h⟩)

/-- Small size means near the seed. -/
theorem siz_seed {O : Set Sph} (hO : O ∈ 𝓝 (pt 0)) : ∃ κ > 0, ∀ x ∈ closure half, siz x ≤ κ → x ∈ O := by
  have h1 : Tendsto up (comap (fun T : ℂ => ‖T‖) atTop) (𝓝 (pt 0)) := by
    have := up_tendsto (l := comap (fun T : ℂ => ‖T‖) atTop) (T := id) tendsto_comap
    exact this
  obtain ⟨S, hS, hS'⟩ := mem_comap.1 (h1 hO)
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 hS
  refine ⟨Real.exp (-|R|), Real.exp_pos _, fun x hx h => ?_⟩
  by_cases h0 : x = pt 0
  · rw [h0]; exact mem_of_mem_nhds hO
  · obtain ⟨T, -, rfl⟩ := up_of hx h0
    rw [siz_up, Real.exp_le_exp] at h
    refine hS' (hR ‖T‖ ?_)
    have h3 := Complex.abs_re_le_norm T
    have h4 := neg_abs_le T.re
    linarith [le_abs_self R]

theorem siz_bb (hu : u ∈ H) (h0 : x ≠ pt 0) : siz x = ‖bb (-u⁻¹) (coverOut u x)‖ := by rw [siz_eq h0, ex_bb hu h0]

theorem inv_tendsto {ι : Type*} {l : Filter ι} {v : ι → ℂ} (hu : u ∈ H) (hv : Tendsto v l (𝓝 u)) : Tendsto (fun i => -(v i)⁻¹) l (𝓝 (-u⁻¹)) :=
  (hv.inv₀ (N59_2Fin.ne_zero_of_H hu)).neg

/-- Near the target below means small size. -/
theorem siz_of_near {ι : Type*} {l : Filter ι} {v : ι → ℂ} (hu : u ∈ H) (hvH : ∀ i, v i ∈ H) (hv : Tendsto v l (𝓝 u)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ O ∈ 𝓝 (pt (-u⁻¹)), ∀ᶠ i in l, ∀ x ∈ closure half, coverOut (v i) x ∈ O → siz x ≤ κ := by
  have hm : 0 < (-u⁻¹).im := (dual_seed hu).1
  set m := (-u⁻¹).im
  refine ⟨pt '' ball (-u⁻¹) (κ * m / 4), OnePoint.isOpenEmbedding_coe.image_mem_nhds.2 (ball_mem_nhds _ (by positivity)), ?_⟩
  have h1 := Metric.tendsto_nhds.1 (inv_tendsto hu hv) (min (κ * m / 4) (m / 2)) (by positivity)
  filter_upwards [h1] with i hi x hx hO
  by_cases h0 : x = pt 0
  · rw [h0, siz_zero]; exact hκ.le
  obtain ⟨w, hw, e⟩ := hO
  have hcl := cover_mem (hvH i) hx h0
  rw [← e] at hcl
  have him := closure_half_im hcl
  rw [siz_bb (hvH i) h0, ← e, show pt w = pt w from rfl]
  show ‖bb _ (pt w)‖ ≤ κ
  rw [dist_eq_norm] at hi
  have hi1 := hi.trans_le (min_le_left _ _)
  have hi2 := hi.trans_le (min_le_right _ _)
  rw [mem_ball, dist_eq_norm] at hw
  have h2 : m / 2 ≤ ‖w - star (-(v i)⁻¹)‖ := by
    have h3 := Complex.abs_im_le_norm (w - star (-(v i)⁻¹))
    have h4 := (abs_le.1 (Complex.abs_im_le_norm (-(v i)⁻¹ - -u⁻¹))).1
    have h5 : (w - star (-(v i)⁻¹)).im = w.im + (-(v i)⁻¹).im := by
      rw [Complex.sub_im, show (star (-(v i)⁻¹)).im = -(-(v i)⁻¹).im from Complex.conj_im _, sub_neg_eq_add]
    have h6 : (-(v i)⁻¹ - -u⁻¹).im = (-(v i)⁻¹).im - m := Complex.sub_im _ _
    rw [h5] at h3
    have := le_abs_self (w.im + (-(v i)⁻¹).im)
    linarith
  rw [bb_pt, norm_div, div_le_iff₀ (by linarith)]
  have h7 : ‖w - -(v i)⁻¹‖ ≤ κ * m / 4 + κ * m / 4 := by
    calc ‖w - -(v i)⁻¹‖ = ‖(w - -u⁻¹) - (-(v i)⁻¹ - -u⁻¹)‖ := by ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  nlinarith

/-- Small size means near the target below. -/
theorem near_of_siz {ι : Type*} {l : Filter ι} {v : ι → ℂ} (hu : u ∈ H) (hvH : ∀ i, v i ∈ H) (hv : Tendsto v l (𝓝 u)) {O : Set Sph}
    (hO : O ∈ 𝓝 (pt (-u⁻¹))) : ∃ κ > 0, ∀ᶠ i in l, ∀ x ∈ closure half, x ≠ pt 0 → siz x ≤ κ → coverOut (v i) x ∈ O := by
  have hm : 0 < (-u⁻¹).im := (dual_seed hu).1
  set m := (-u⁻¹).im
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.preimage_mem_nhds hO)
  refine ⟨min (1 / 2) (ε / (16 * m)), by positivity, ?_⟩
  have h1 := Metric.tendsto_nhds.1 (inv_tendsto hu hv) (min (ε / 4) m) (by positivity)
  filter_upwards [h1] with i hi x hx h0 hs
  rw [siz_bb (hvH i) h0] at hs
  have hcl := cover_mem (hvH i) hx h0
  generalize coverOut (v i) x = q at hs hcl ⊢
  induction q using OnePoint.rec with
  | infty =>
    change ‖bb _ pole‖ ≤ _ at hs
    rw [bb_pole, norm_one] at hs
    have := hs.trans (min_le_left _ _); norm_num at this
  | coe w =>
    refine hb ?_
    change ‖bb _ (pt w)‖ ≤ _ at hs
    have h2 := sub_star_ne (dual_seed (hvH i)).1 (closure_half_im hcl)
    rw [bb_pt, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at hs
    rw [dist_eq_norm] at hi
    have hi1 := hi.trans_le (min_le_left _ _)
    have hi2 := hi.trans_le (min_le_right _ _)
    set b := -(v i)⁻¹
    have h3 : ‖w - star b‖ ≤ ‖w - b‖ + 4 * m := by
      have e : w - star b = (w - b) + (b - star b) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [star_im, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (dual_seed (hvH i)).1)]
      have h4 := (abs_le.1 (Complex.abs_im_le_norm (b - -u⁻¹))).2
      have h6 : (b - -u⁻¹).im = b.im - m := Complex.sub_im _ _
      rw [show ‖(2 : ℂ)‖ = 2 by simp]
      linarith
    have h5 : ‖w - b‖ ≤ min (1 / 2) (ε / (16 * m)) * (‖w - b‖ + 4 * m) := hs.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h6 : ‖w - b‖ ≤ ε / 2 := by
      have a1 : min (1 / 2) (ε / (16 * m)) * ‖w - b‖ ≤ 1 / 2 * ‖w - b‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have a2 : min (1 / 2) (ε / (16 * m)) * (4 * m) ≤ ε / (16 * m) * (4 * m) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have a3 : ε / (16 * m) * (4 * m) = ε / 4 := by field_simp; norm_num
      rw [mul_add] at h5; linarith
    rw [mem_ball, dist_eq_norm]
    calc ‖w - -u⁻¹‖ = ‖(w - b) + (b - -u⁻¹)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith

/-- Late targets are close. -/
theorem near_ev {ι : Type*} {l : Filter ι} {v : ι → ℂ} (hu : u ∈ H) (hv : Tendsto v l (𝓝 u)) (hη : 0 < η) (h1 : η ≤ 1) :
    ∀ᶠ i in l, Near u (v i) η ∧ Near (v i) u η := by
  have hm : 0 < (-u⁻¹).im := (dual_seed hu).1
  filter_upwards [Metric.tendsto_nhds.1 (inv_tendsto hu hv) (η * (-u⁻¹).im / 16) (by positivity)] with i hi
  rw [dist_eq_norm] at hi
  have h2 := (abs_le.1 (Complex.abs_im_le_norm (-(v i)⁻¹ - -u⁻¹))).1
  have h6 : (-(v i)⁻¹ - -u⁻¹).im = (-(v i)⁻¹).im - (-u⁻¹).im := Complex.sub_im _ _
  refine ⟨⟨hη, h1, ?_⟩, hη, h1, ?_⟩
  · rw [norm_sub_rev]; nlinarith
  · have h7 : (-u⁻¹).im / 2 ≤ (-(v i)⁻¹).im := by nlinarith
    nlinarith

end IGBlueprint.Lib.N49_5Fin
