import IGBlueprint.Lib.N72_7FinAbdMap

/-!
# Node 72.7, `AbkDom`: the domain at the time of the cut

`before_cut`: before `σ` the free point `y` is on the boundary of the domain. `free_pt`: there is a point further on which stays free.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Abk
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_int)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {r : Radial} {τ σ : ℝ≥0} {α g : ℝ}

/-- A turn of a point over `x ∈ (0,1)` is not near `0`. -/
theorem int_far {x : ℝ} {w : ℂ} {n : ℤ} (h : w.re + n = x) : min x (1 - x) ≤ ‖w‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm w)
  rcases le_or_gt n 0 with h1 | h1
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h1
    exact (min_le_left _ _).trans (by have := le_abs_self w.re; linarith)
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact (min_le_right _ _).trans (by have := neg_le_abs w.re; linarith)

/-- The half line over `x`. -/
def ray (x : ℝ) : Set ℂ := {z | z.re = x ∧ 0 < z.im}

theorem ray_pre (x : ℝ) : IsPreconnected (ray x) := by
  have h : Convex ℝ (ray x) := ((convex_singleton x).is_linear_preimage Complex.reLm.isLinear).inter (convex_halfSpace_im_gt 0)
  exact h.isPreconnected

theorem ray_high (x c : ℝ) : ∃ z ∈ ray x, c < z.im :=
  ⟨⟨x, |c| + 1⟩, ⟨rfl, show 0 < |c| + 1 by positivity⟩, show c < |c| + 1 by linarith [le_abs_self c]⟩

/-- **Places joined to the top off the lifted path** go to the domain. -/
theorem to_dom (hw : Whole r) (hA : AllGen r.W) {M : Set ℂ} (hM : IsPreconnected M) (hH : ∀ z ∈ M, 0 < z.im) (hh : ∀ c : ℝ, ∃ z ∈ M, c < z.im)
    (h : ∀ z ∈ M, ∀ u ≤ σ, ∀ n : ℤ, cv (r.rest τ) u + n ≠ z) : gg r τ '' M ⊆ r.dom (τ + σ) := by
  rw [N64_8Fin.dom_comp hw]
  refine (subset_insert _ _).trans ((tall hA hM hH hh).subset_connectedComponentIn (mem_insert _ _) (insert_subset (hw.zero_mem _) ?_))
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(dom_off hw (gg_mem hA (hH z hz))).1, off_trace hw hA (hH z hz) (h z hz)⟩

theorem up_tend (x : ℝ) : Tendsto (fun t : ℝ => (⟨x, t⟩ : ℂ)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.im}] (x : ℂ)) := by
  have h3 : Continuous fun t : ℝ => (⟨x, t⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact le_of_lt ht

/-- A real place under a set of places. -/
theorem real_adh (hA : AllGen r.W) {x y : ℝ} (e : N72_3Fin.Lap.em r.W τ x = y) {M : Set ℂ} {κ : ℝ} (hκ : 0 < κ) (h : ∀ t ∈ Ioo 0 κ, (⟨x, t⟩ : ℂ) ∈ M) :
    cis y ∈ closure (gg r τ '' M) := by
  have h1 : gg r τ x = cis y := by unfold gg; rw [e, cis_exp]
  rw [← h1]
  refine mem_closure_of_tendsto (((gg_cont hA) (x : ℂ) (by simp)).tendsto.comp (up_tend x)) ?_
  filter_upwards [Ioo_mem_nhdsGT hκ] with t ht
  exact ⟨_, h t ht, rfl⟩

/-- **Before the cut the free point is on the boundary.** -/
theorem before_cut (hw : Whole r) (h : Fr r.W τ α g) {η y : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Ioc α g) (e : N72_3Fin.Lap.em r.W τ η = y)
    (hn : ∀ u ≤ σ, ‖cv (r.rest τ) u‖ < 1 / 2) (hf : ∀ u < σ, ∀ ξ ∈ Icc η (1 / 2), cv (r.rest τ) u ≠ (ξ : ℂ)) {s : ℝ≥0} (hs : s < τ + σ) : cis y ∈ closure (r.dom s) := by
  have hA := h.gen
  rcases le_total s τ with h1 | h1
  · exact closure_mono (N23_1.radialDomain_mono_of_generated (hA.gen0 _) (hA.gen0 _) h1) (h.alive y hy)
  obtain ⟨u, rfl⟩ := exists_add_of_le h1
  have hu : u < σ := lt_of_add_lt_add_left hs
  have hc : Continuous (cv (r.rest τ)) := Fnr.cv_cont (N28_1Fin.allGen_shift hA τ)
  have hJ : IsClosed (cv (r.rest τ) '' Icc 0 u) := (isCompact_Icc.image hc).isClosed
  obtain ⟨κ, hκ, hκJ⟩ := (isCompact_Icc.image Complex.continuous_ofReal (s := Icc η (1 / 2))).exists_thickening_subset_open hJ.isOpen_compl (by
    rintro _ ⟨ξ, hξ, rfl⟩ ⟨v, hv, h2⟩
    exact hf v (hv.2.trans_lt hu) ξ hξ h2)
  set B : Set ℂ := {z | z.re ∈ Icc η (1 / 2) ∧ z.im ∈ Ioo 0 κ} with hB
  have hBp : IsPreconnected B :=
    (((convex_Icc η (1 / 2)).is_linear_preimage Complex.reLm.isLinear).inter ((convex_Ioo 0 κ).is_linear_preimage Complex.imLm.isLinear)).isPreconnected
  have hM : IsPreconnected (B ∪ ray (1 / 2)) :=
    IsPreconnected.union (⟨1 / 2, κ / 2⟩ : ℂ) ⟨⟨hη.2.le, le_rfl⟩, show 0 < κ / 2 by positivity, show κ / 2 < κ by linarith⟩ ⟨rfl, show 0 < κ / 2 by positivity⟩ hBp (ray_pre _)
  have h2 := to_dom hw hA (σ := u) (τ := τ) hM (by rintro z (hz | hz); exacts [hz.2.1, hz.2])
    (fun c => by obtain ⟨z, hz, h3⟩ := ray_high (1 / 2) c; exact ⟨z, Or.inr hz, h3⟩) fun z hz v hv n h3 => by
      have h4 := hn v (hv.trans hu.le)
      have h5 : (cv (r.rest τ) v).re + n = z.re := by rw [← h3]; simp
      rcases hz with hz | hz
      · rcases eq_or_ne n 0 with rfl | hn0
        · have hz' : z ∈ cv (r.rest τ) '' Icc 0 u := ⟨v, ⟨bot_le, hv⟩, by simpa using h3⟩
          refine hκJ (mem_thickening_iff.2 ⟨(z.re : ℂ), ⟨_, hz.1, rfl⟩, ?_⟩) hz'
          rw [dist_eq_norm]
          have : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by linear_combination -(Complex.re_add_im z)
          rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.2.1]
          exact hz.2.2
        · have h6 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h4)
          have h7 := hz.1
          rcases lt_or_gt_of_ne hn0 with h8 | h8
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            linarith [h7.1, h7.2, h6.1, h6.2, hη.1]
          · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
            linarith [h7.1, h7.2, h6.1, h6.2, hη.1]
      · have h6 := int_far (x := 1 / 2) (h5.trans hz.1)
        norm_num at h6 h4
        linarith
  exact closure_mono h2 (real_adh hA e hκ fun t ht => Or.inl ⟨⟨le_rfl, hη.2.le⟩, ht⟩)

/-- **A point further on stays free**, also off a small half disc about `α`. -/
theorem free_pt (hw : Whole r) (h : Fr r.W τ α g) : ∃ ε₀ > 0, ∃ z₀ ∈ Ioo (α + ε₀) (r.W 0 + 2 * π), ∃ κ > 0, ∀ σ : ℝ≥0, (∀ u ≤ σ, ‖cv (r.rest τ) u‖ < κ) →
    cis z₀ ∈ closure (connectedComponentIn (r.dom (τ + σ) \ (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - α‖ ≤ ε₀}) 0) \ r.trace (τ + σ) := by
  have hA := h.gen
  obtain ⟨x, hx, hx1, hr⟩ := h.real
  obtain ⟨z₀, hz₀, e⟩ := hr x ⟨hx, le_rfl⟩
  have hκ : 0 < min x (1 - x) := lt_min hx (by linarith)
  obtain ⟨ε₁, hε₁, hfar⟩ := far_base h hκ
  have hz1 := hz₀.1
  have hpos : 0 < (z₀ - α) / 2 := by linarith
  refine ⟨min ε₁ ((z₀ - α) / 2), lt_min hε₁ hpos, z₀, ⟨?_, hz₀.2.trans_lt h.hi⟩, _, hκ, fun σ hn => ⟨?_, fun ht => ?_⟩⟩
  · have := min_le_right ε₁ ((z₀ - α) / 2); linarith
  · -- the half line over `x`
    have h1 := to_dom hw hA (σ := σ) (τ := τ) (ray_pre x) (fun z hz => hz.2) (ray_high x) fun z hz v hv n h3 =>
      (hn v hv).not_ge (int_far (n := n) (by rw [← hz.1, ← h3]; simp))
    have h2 : insert (0 : ℂ) (gg r τ '' ray x) ⊆ r.dom (τ + σ) \ (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - α‖ ≤ min ε₁ ((z₀ - α) / 2)} := by
      refine insert_subset ⟨N64_8Fin.zero_dom hw _, fun ⟨ζ, _, h3⟩ => Complex.exp_ne_zero _ h3⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨h1 ⟨z, hz, rfl⟩, fun ⟨ζ, hζ, h3⟩ => ?_⟩
      obtain ⟨n, hn'⟩ := exp_eq (show Complex.exp (Complex.I * ζ) = Complex.exp (Complex.I * N72_3Fin.Lap.em r.W τ z) from h3)
      rw [← em_int hA] at hn'
      have h4 := hfar (z + n) (nn_int hz.2.le n) (int_far (n := -n) (by rw [← hz.1]; simp))
      rw [← hn'] at h4
      exact h4.not_ge (hζ.2.trans (min_le_left _ _))
    have h3 := (tall (τ := τ) hA (ray_pre x) (fun z hz => hz.2) (ray_high x)).subset_connectedComponentIn (mem_insert _ _) h2
    exact closure_mono ((subset_insert _ _).trans h3) (real_adh hA e one_pos fun t ht => ⟨rfl, ht.1⟩)
  · rcases trace_cases ht with ⟨u, hu, h1⟩ | ⟨u, hu, h1⟩
    · exact h.clear z₀ hz₀ u hu.2 h1
    · rw [tip_gg hA, cis_exp] at h1
      obtain ⟨n, h2⟩ := exp_eq h1.symm
      have h3 : N72_3Fin.Lap.em r.W τ (cv (r.rest τ) u + (-n : ℤ)) = z₀ := by rw [em_int hA, h2]; push_cast; ring
      have h4 := h.uniq hz₀ (nn_int (cv_nn' hA u) _) (by simp) h3 e
      exact (hn u hu).not_ge (int_far (n := -n) (by have := congrArg Complex.re h4; simpa using this))

end IGBlueprint.Lib.N72_7Fin.Abd
