import IGBlueprint.Lib.N42_4FinDefs
import IGBlueprint.Lib.N34_5FinPrjGeo

/-!
# Node 42.4: the closed sector in packed coordinates

`isCompact_adm`: the closed region between two proper lines, in diamond coordinates and with the two ends, is compact.
`expPacked_cont`: `expPacked` is continuous on the diamond with its two ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {f g : ℝ → ℂ}

/-- The points high above a line in a slab are above the line. -/
theorem high_up (hg : ProperLine g) (a b : ℝ) : ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → C < z.im → z ∈ upSet g := by
  obtain ⟨C, hC⟩ := hg.exists_im_bound (min a 0) (max b 0)
  obtain ⟨hU, hD, hd, hc, hUc, hDc, ⟨Y, hY⟩, -, -⟩ := hg.sides'
  refine ⟨C, fun z hz hzC => ?_⟩
  let S : Set ℂ := {w | w.re ∈ Icc (min a 0) (max b 0) ∧ C < w.im}
  have hS : IsPreconnected S := by
    have : Convex ℝ S := ((convex_Icc (min a 0) (max b 0)).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Ioi C).is_linear_preimage Complex.imLm.isLinear)
    exact this.isPreconnected
  have hzS : z ∈ S := ⟨⟨(min_le_left _ _).trans hz.1, hz.2.trans (le_max_left _ _)⟩, hzC⟩
  have hm : (((max Y (C+1) : ℝ) : ℂ) * Complex.I) ∈ S := by
    have : C + 1 ≤ max Y (C+1) := le_max_right _ _
    refine ⟨by simp, ?_⟩
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith
  refine hS.subset_left_of_subset_union hU hD hd (fun w hw => ?_) ⟨_, hm, hY _ (le_max_left _ _)⟩ hzS
  · rw [hc]
    rintro ⟨t, rfl⟩
    exact absurd ((le_abs_self _).trans_lt (hC t hw.1)) (not_lt.2 hw.2.le)

/-- The points deep below a line in a slab are below the line. -/
theorem deep_down (hg : ProperLine g) (a b : ℝ) : ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → z.im < C → z ∈ downSet g := by
  obtain ⟨C, hC⟩ := hg.exists_im_bound (min a 0) (max b 0)
  obtain ⟨hU, hD, hd, hc, hUc, hDc, -, ⟨Y, hY⟩, -⟩ := hg.sides'
  refine ⟨-C, fun z hz hzC => ?_⟩
  let S : Set ℂ := {w | w.re ∈ Icc (min a 0) (max b 0) ∧ w.im < -C}
  have hS : IsPreconnected S := by
    have : Convex ℝ S := ((convex_Icc (min a 0) (max b 0)).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Iio (-C)).is_linear_preimage Complex.imLm.isLinear)
    exact this.isPreconnected
  have hzS : z ∈ S := ⟨⟨(min_le_left _ _).trans hz.1, hz.2.trans (le_max_left _ _)⟩, hzC⟩
  have hm : (((min Y (-C-1) : ℝ) : ℂ) * Complex.I) ∈ S := by
    have : min Y (-C-1) ≤ -C-1 := min_le_right _ _
    refine ⟨by simp, ?_⟩
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith
  refine hS.subset_right_of_subset_union hU hD hd (fun w hw => ?_) ⟨_, hm, hY _ (min_le_left _ _)⟩ hzS
  · rw [hc]
    rintro ⟨t, rfl⟩
    have h1 := (abs_lt.1 (hC t hw.1)).1
    exact absurd hw.2 (not_lt.2 h1.le)

theorem spread_lt {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (h : x < y) : spread x < spread y := by
  rw [← strictMono_squeeze.lt_iff_lt, squeeze_spread hx, squeeze_spread hy]; exact h

/-- A finite point of the edge of the diamond has a neighbourhood off the admissible region. -/
theorem edge_off (hf : ProperLine f) (hg : ProperLine g) {w : ℂ} (hw : |w.re| + |w.im| = 1) (hr : |w.re| < 1) :
    ∀ᶠ v in 𝓝 w, v ∉ Adm f g := by
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℝ, |a| < 1 ∧ |b| < 1 ∧ w.re ∈ Ioo a b := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hr
    refine ⟨(w.re - 1) / 2, (w.re + 1) / 2, abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := high_up hg (spread a) (spread b)
  obtain ⟨C', hC'⟩ := deep_down hf (spread a) (spread b)
  have hre : ∀ᶠ v : ℂ in 𝓝 w, v.re ∈ Ioo a b := Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds hab.1 hab.2)
  have hq : ContinuousAt (fun v : ℂ => v.im / (1 - |v.re|)) w :=
    Complex.continuous_im.continuousAt.div (continuous_const.sub Complex.continuous_re.abs).continuousAt
      (sub_pos.2 hr).ne'
  have hz : ∀ v : ℂ, v ∈ Diam → v.re ∈ Ioo a b → (unpk v).re ∈ Icc (spread a) (spread b) := fun v hv h => by
    have h1 := (diam_bounds hv).1
    have e : (unpk v).re = spread v.re := by simp [unpk]
    rw [e]; exact ⟨(spread_lt ha h1 h.1).le, (spread_lt h1 hb h.2).le⟩
  have hi : ∀ v : ℂ, (unpk v).im = spread (v.im / (1 - |v.re|)) := fun v => by simp [unpk]
  have hne : 1 - |w.re| ≠ 0 := (sub_pos.2 hr).ne'
  have hends : ∀ᶠ v : ℂ in 𝓝 w, v ≠ 1 ∧ v ≠ -1 := by
    have n1 : w ≠ 1 := by rintro rfl; simp at hr
    have n2 : w ≠ -1 := by rintro rfl; simp at hr
    exact (eventually_ne_nhds n1).and (eventually_ne_nhds n2)
  rcases le_total 0 w.im with h0 | h0
  · have e1 : w.im / (1 - |w.re|) = 1 := by
      rw [div_eq_one_iff_eq hne]; rw [abs_of_nonneg h0] at hw; linarith
    have h1 : ∀ᶠ v : ℂ in 𝓝 w, squeeze C < v.im / (1 - |v.re|) := by
      refine hq.eventually (Ioi_mem_nhds ?_); show squeeze C < w.im / (1 - |w.re|); rw [e1]; exact (abs_lt.1 (abs_squeeze_lt C)).2
    filter_upwards [hre, h1, hends] with v a1 a2 a3 a4
    have hv : v ∈ Diam := a4.1.resolve_right fun h => h.elim a3.1 a3.2
    refine a4.2.1 ⟨unpk v, hC _ (hz v hv a1) ?_, pk_unpk hv⟩
    rw [hi, ← strictMono_squeeze.lt_iff_lt, squeeze_spread (diam_bounds hv).2]; exact a2
  · have e1 : w.im / (1 - |w.re|) = -1 := by
      rw [div_eq_iff hne]; rw [abs_of_nonpos h0] at hw; linarith
    have h1 : ∀ᶠ v : ℂ in 𝓝 w, v.im / (1 - |v.re|) < squeeze C' := by
      refine hq.eventually (Iio_mem_nhds ?_); show w.im / (1 - |w.re|) < squeeze C'; rw [e1]; exact (abs_lt.1 (abs_squeeze_lt C')).1
    filter_upwards [hre, h1, hends] with v a1 a2 a3 a4
    have hv : v ∈ Diam := a4.1.resolve_right fun h => h.elim a3.1 a3.2
    refine a4.2.2 ⟨unpk v, hC' _ (hz v hv a1) ?_, pk_unpk hv⟩
    rw [hi, ← strictMono_squeeze.lt_iff_lt, squeeze_spread (diam_bounds hv).2]; exact a2

/-- **The closed region between two lines is compact in diamond coordinates.** -/
theorem isCompact_adm (hf : ProperLine f) (hg : ProperLine g) : IsCompact (Adm f g) := by
  have hb : Adm f g ⊆ {w : ℂ | |w.re| + |w.im| ≤ 1} := by
    rintro w ⟨h | rfl | rfl, -⟩
    · exact (show |w.re| + |w.im| < 1 from h).le
    · simp
    · simp
  have hcl : IsClosed (Adm f g) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro w hw
    by_cases h1 : 1 < |w.re| + |w.im|
    · have h2 : IsOpen {w : ℂ | 1 < |w.re| + |w.im|} :=
        isOpen_lt continuous_const (Complex.continuous_re.abs.add Complex.continuous_im.abs)
      exact mem_of_superset (h2.mem_nhds h1) fun v hv hv' => (not_le.2 (show 1 < |v.re| + |v.im| from hv)) (hb hv')
    by_cases h2 : w ∈ Diam
    · have h3 : w ∈ pk '' upSet g ∨ w ∈ pk '' downSet f := by
        by_contra h; push Not at h; exact hw ⟨Or.inl h2, h.1, h.2⟩
      rcases h3 with h3 | h3
      · exact mem_of_superset ((isOpenMap_pk _ hg.sides.1).mem_nhds h3) fun v hv hv' => hv'.2.1 hv
      · exact mem_of_superset ((isOpenMap_pk _ hf.sides.2.1).mem_nhds h3) fun v hv hv' => hv'.2.2 hv
    · have h3 : |w.re| + |w.im| = 1 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      refine edge_off hf hg h3 (lt_of_le_of_ne (by linarith [abs_nonneg w.im]) fun h4 => ?_)
      have h5 : w.im = 0 := abs_eq_zero.1 (by linarith)
      rcases (abs_eq zero_le_one).1 h4 with h6 | h6
      · exact hw (by rw [show w = 1 from Complex.ext h6 h5]; exact one_mem_Adm)
      · exact hw (by rw [show w = -1 from Complex.ext (by simpa using h6) (by simpa using h5)]; exact neg_one_mem_Adm)
  refine Metric.isCompact_of_isClosed_isBounded hcl ((Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset fun w hw => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im w).trans (hb hw)

/-! ### `expPacked` on the diamond -/

theorem expPacked_neg : expPacked (pt (-1)) = pt 0 := ite_eq_left rfl

theorem expPacked_one : expPacked (pt 1) = pole := by
  unfold expPacked
  rw [ite_eq_right (fun h => by
    have := OnePoint.coe_injective h
    norm_num at this), ite_eq_left rfl]

theorem norm_exp_unpk (w : ℂ) : ‖Complex.exp (unpk w)‖ = Real.exp (spread w.re) := by
  rw [Complex.norm_exp]; congr 1; simp [unpk]

theorem expPacked_diam {w : ℂ} (hw : w ∈ Diam) : expPacked (pt w) = pt (Complex.exp (unpk w)) := by
  conv_lhs => rw [← pk_unpk hw]
  exact N34_5FinPrj.expPacked_pk _

/-- **`expPacked` is continuous on the diamond with its two ends.** -/
theorem expPacked_cont : ContinuousOn (fun w : ℂ => expPacked (pt w)) {w | w ∈ Diam ∨ w = 1 ∨ w = -1} := by
  have e : {w : ℂ | w ∈ Diam ∨ w = 1 ∨ w = -1} = Diam ∪ ({1} ∪ {-1}) := rfl
  have hre : ∀ {w : ℂ}, w ∈ Diam → w.re ∈ Ioo (-1 : ℝ) 1 := fun hw => abs_lt.1 (diam_bounds hw).1
  have hpi := Real.pi_pos
  have key : ∀ {w₀ : ℂ} {y : Sph}, Tendsto (fun w : ℂ => pt (Complex.exp (unpk w))) (𝓝[Diam] w₀) (𝓝 y) →
      (w₀ = 1 ∨ w₀ = -1) → expPacked (pt w₀) = y →
      ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (Diam ∪ ({1} ∪ {-1})) w₀ := by
    intro w₀ y h1 h2 h3
    have hfin : ∀ c : ℂ, ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) {c} w₀ := fun c => by
      by_cases hc : w₀ = c
      · rw [hc]; exact continuousWithinAt_singleton
      · exact continuousWithinAt_of_notMem_closure (by rw [closure_singleton]; exact hc)
    refine ContinuousWithinAt.union ?_ ((hfin 1).union (hfin (-1)))
    show Tendsto _ _ (𝓝 (expPacked (pt w₀)))
    rw [h3]
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun w hw => (expPacked_diam hw).symm)
  rw [e]
  rintro w (hw | rfl | rfl)
  · have h1 : ContinuousOn (fun w : ℂ => pt (Complex.exp (unpk w))) Diam :=
      OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn continuousOn_unpk)
    have h2 : ContinuousAt (fun w : ℂ => expPacked (pt w)) w :=
      ((h1 w hw).continuousAt (isOpen_Diam.mem_nhds hw)).congr
        (by filter_upwards [isOpen_Diam.mem_nhds hw] with v hv using (expPacked_diam hv).symm)
    exact h2.continuousWithinAt
  · refine key (y := pole) ?_ (Or.inl rfl) expPacked_one
    have h1 : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝[Diam] 1) (𝓝[<] (π / 2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => ?_⟩
      · have : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝 1) (𝓝 (π / 2 * (1 : ℂ).re)) :=
          (continuous_const.mul Complex.continuous_re).tendsto _
        rw [Complex.one_re, mul_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · show π / 2 * w.re < π / 2
        nlinarith [(hre hw).2]
    have h2 : Tendsto (fun w : ℂ => ‖Complex.exp (unpk w)‖) (𝓝[Diam] 1) atTop := by
      simp only [norm_exp_unpk]
      exact Real.tendsto_exp_atTop.comp (Real.tendsto_tan_pi_div_two.comp h1)
    have h3 : Tendsto (fun w : ℂ => Complex.exp (unpk w)) (𝓝[Diam] 1) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 h2
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at h3
    exact tendsto_comap_iff.1 h3
  · refine key (y := pt 0) ?_ (Or.inr rfl) expPacked_neg
    have h1 : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝[Diam] (-1)) (𝓝[>] (-(π / 2))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => ?_⟩
      · have : Tendsto (fun w : ℂ => π / 2 * w.re) (𝓝 (-1)) (𝓝 (π / 2 * (-1 : ℂ).re)) :=
          (continuous_const.mul Complex.continuous_re).tendsto _
        rw [show (-1 : ℂ).re = -1 by simp, mul_neg_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · show -(π / 2) < π / 2 * w.re
        nlinarith [(hre hw).1]
    have h2 : Tendsto (fun w : ℂ => ‖Complex.exp (unpk w)‖) (𝓝[Diam] (-1)) (𝓝 0) := by
      simp only [norm_exp_unpk]
      exact Real.tendsto_exp_atBot.comp (Real.tendsto_tan_neg_pi_div_two.comp h1)
    exact (OnePoint.continuous_coe.tendsto _).comp (tendsto_zero_iff_norm_tendsto_zero.2 h2)

end IGBlueprint.Lib.N42_4Fin
