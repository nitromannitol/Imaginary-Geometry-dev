import IGBlueprint.Lib.N24_1Assembly
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.CurveBorel

/- Prefix matching from N37_3Uniq and radial inversion and lifting from N24_5J,
   with only the prerequisites available before S24Window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_2.Prefix
open IGBlueprint IGBlueprint.Lib

theorem radialMap_eq_of_inv {W W' : Angle} {t : ℝ≥0} (hW : diskGenerated W t)
    (hW' : diskGenerated W' t) (h : EqOn (radialInv W t) (radialInv W' t) D) {y : ℂ}
    (hy : y ∈ radialDomain W t) :
    y ∈ radialDomain W' t ∧ radialMap W t y = radialMap W' t y := by
  obtain ⟨x, hx, hxy⟩ := hW.2.2.1.surjOn hy
  have hy' : y ∈ radialDomain W' t := by
    rw [← hxy, h hx]; exact hW'.2.2.1.mapsTo hx
  refine ⟨hy', ?_⟩
  have e1 : radialMap W t y = x := by rw [← hxy]; exact hW.2.2.2.1.1 hx
  have e2 : radialMap W' t y = x := by rw [← hxy, h hx]; exact hW'.2.2.2.1.1 hx
  rw [e1, e2]

theorem radQ_inj {a b : ℂ} (ha : a ≠ 1) (hb : b ≠ 1) (h : radQ a = radQ b) : a = b := by
  unfold radQ at h
  have ha' : (1 : ℂ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hb' : (1 : ℂ) - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  rw [div_eq_div_iff ha' hb'] at h
  linear_combination h / 2

theorem ne_one_of_mem_D {a : ℂ} (ha : ‖a‖ < 1) : a ≠ 1 := fun h => by
  rw [h, norm_one] at ha; exact lt_irrefl _ ha

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; push_cast; rw [add_mul, Complex.exp_add]

theorem cis_ne_zero (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem eq_of_cis_eq_one {a : ℝ} (h : cis a = 1) : ∃ n : ℤ, a = n * (2 * Real.pi) := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [Complex.mul_im] using this

theorem cis_pi : cis Real.pi = -1 := by unfold cis; exact Complex.exp_pi_mul_I

theorem cis_neg_pi : cis (-Real.pi) = -1 := by
  unfold cis; push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- A continuous lift of a circle valued map is unique given one value. -/
theorem eq_of_cis_comp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, cis (f x) = cis (g x)) (h0 : f 0 = g 0) : f = g := by
  set d := fun x => f x - g x with hd
  have hdc : Continuous d := hf.sub hg
  have hd1 : ∀ x, cis (d x) = 1 := fun x => by
    have : cis (f x) = cis (d x) * cis (g x) := by
      rw [← cis_add]; congr 1; simp [hd]
    rw [h x] at this
    have := mul_right_cancel₀ (cis_ne_zero (g x)) (this.symm.trans (one_mul _).symm)
    exact this
  funext x
  by_contra hne
  have hx : d x ≠ 0 := fun h' => hne (by simp only [hd] at h'; linarith)
  obtain ⟨n, hn⟩ := eq_of_cis_eq_one (hd1 x)
  have hd0 : d 0 = 0 := by simp [hd, h0]
  have hn0 : n ≠ 0 := fun h' => hx (by rw [hn, h']; simp)
  have hivt := intermediate_value_uIcc (a := 0) (b := x) hdc.continuousOn
  rw [hd0] at hivt
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have : -Real.pi ∈ uIcc 0 (d x) := by
      rw [uIcc_of_ge (by rw [hn]; nlinarith)]
      constructor <;> [rw [hn]; skip] <;> nlinarith
    obtain ⟨c, -, hc⟩ := hivt this
    have := hd1 c
    rw [hc, cis_neg_pi] at this
    norm_num at this
  · have hle : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have : Real.pi ∈ uIcc 0 (d x) := by
      rw [uIcc_of_le (by rw [hn]; nlinarith)]
      constructor <;> [skip; rw [hn]] <;> nlinarith
    obtain ⟨c, -, hc⟩ := hivt this
    have := hd1 c
    rw [hc, cis_pi] at this
    norm_num at this

open IGBlueprint.Lib.CurveBorel
attribute [local instance] CurveBorel.sphMetric

local notation "I" => unitInterval

/-! ### Matching of prefixes -/

/-- **Matching of prefixes** for raw curves of matching cost zero. -/
theorem exists_match2 {p q : RawCurve} (hm : matchCost p q = 0) (u : I) :
    ∃ v : I, q v = p u ∧ (∀ v' ≤ v, ∃ u' ≤ u, p u' = q v') ∧
      ∀ u' ≤ u, ∃ v' ≤ v, q v' = p u' := by
  have hex : ∀ k : ℕ, ∃ e : I ≃o I, mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    exists_mc_lt (by rw [hm]; positivity)
  choose e he using hex
  have hcost : ∀ k u, dist (p u) (q (e k u)) ≤ 1 / ((k : ℝ) + 1) := fun k u =>
    (dist_le_sdist _ _).trans ((le_mc p q (e k) u).trans (he k).le)
  obtain ⟨v, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun k => e k u)
    (fun k => mem_univ _)
  have hv : q v = p u := N61_1.eq_of_lim_dist hlim
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) fun k => by
      rw [dist_comm]; exact hcost (φ k) u
  obtain ⟨-, h1⟩ := N61_1.exists_mono_match hm u
  refine ⟨v, hv, fun v' hv' => ?_, fun u' hu' => ?_⟩
  · rcases hv'.lt_or_eq with hlt | heq
    · have hev : ∀ᶠ k in atTop, (v' : ℝ) < (e (φ k) u : ℝ) :=
        ((continuous_subtype_val.tendsto v).comp hlim).eventually (lt_mem_nhds hlt)
      obtain ⟨u', -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
        (x := fun k => (e (φ k)).symm v') (fun k => mem_univ _)
      have hlt' : ∀ᶠ k in atTop, ((e (φ (ψ k))).symm v' : ℝ) < u := by
        filter_upwards [hψ.tendsto_atTop.eventually hev] with k hk
        have h1 := (e (φ (ψ k))).symm.strictMono (Subtype.coe_lt_coe.1 hk)
        rw [OrderIso.symm_apply_apply] at h1
        exact h1
      refine ⟨u', Subtype.coe_le_coe.1 (le_of_tendsto
        ((continuous_subtype_val.tendsto u').comp hlim') (hlt'.mono fun k hk => hk.le)),
        N61_1.eq_of_lim_dist hlim'
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop) fun k => ?_⟩
      have h := hcost (φ (ψ k)) ((e (φ (ψ k))).symm v')
      rw [OrderIso.apply_symm_apply] at h
      exact h
    · exact ⟨u, le_rfl, by rw [heq, hv]⟩
  · obtain ⟨v', -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
      (x := fun k => e (φ k) u') (fun k => mem_univ _)
    refine ⟨v', Subtype.coe_le_coe.1 (le_of_tendsto_of_tendsto'
      ((continuous_subtype_val.tendsto v').comp hlim')
      ((continuous_subtype_val.tendsto v).comp (hlim.comp hψ.tendsto_atTop))
      fun k => Subtype.coe_le_coe.2 ((e (φ (ψ k))).monotone hu')), ?_⟩
    exact N61_1.eq_of_lim_dist hlim'
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop) fun k => by
        rw [dist_comm]; exact hcost (φ (ψ k)) u'

/-! ### Prefixes of segments -/

/-- A time `x ≤ s u` is `s u'` for some `u' ≤ u`. -/
theorem exists_time (s x : ℝ≥0) (u : I) (hx : (x : ℝ) ≤ s * u) :
    ∃ u' : I, u' ≤ u ∧ ((s : ℝ) * u').toNNReal = x := by
  by_cases hs : (s : ℝ) = 0
  · have hx0 : (x : ℝ) = 0 := le_antisymm (by simpa [hs] using hx) x.2
    refine ⟨0, unitInterval.nonneg', ?_⟩
    rw [hs, zero_mul, Real.toNNReal_zero]
    exact (NNReal.coe_eq_zero.1 hx0).symm
  · have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (Ne.symm hs)
    have hu1 : (x : ℝ) / s ≤ u := by rw [div_le_iff₀ hs']; linarith
    refine ⟨⟨(x : ℝ) / s, div_nonneg x.2 s.2, hu1.trans u.2.2⟩, Subtype.coe_le_coe.1 hu1, ?_⟩
    show ((s : ℝ) * ((x : ℝ) / s)).toNNReal = x
    rw [mul_div_cancel₀ _ hs, Real.toNNReal_coe]

end IGBlueprint.Lib.N24_2.Prefix
