import IGBlueprint.Lib.N72_3FinRooGrm
import IGBlueprint.Lib.N56_1FinMir
import IGBlueprint.Lib.N72_3FinRooTrn

/-!
# Node 72.3, `RootStep`: the path near its root

`Sm σ`: for small times the disk path does not come back to its root, it meets the circle on both sides of the root, and on the side `-σ` in an uncountable set.
`sm_of_gm`: this is read in one half-plane chart from `Gm`. `sm_neg`: the reflection. `nearStep`: the small times give all times (`no_return`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip cis_eq_exp coverStep coverInv_step coverStep_im coverStep_self continuousOn_backre)

/-- **The disk path near its root.** -/
def Sm (σ : ℝ) (W : Angle) : Prop := ∃ T : ℝ≥0, 0 < T ∧ (∀ t, 0 < t → t ≤ T → radialTip W t ≠ cis (W 0)) ∧
  (∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ ∃ y : ℝ, 0 < σ * y ∧ radialCoverTip W t = W 0 + y) ∧
  ∀ ε > 0, ¬ {y : ℝ | σ * y < 0 ∧ ∃ t, 0 < t ∧ t < ε ∧ radialCoverTip W t = W 0 + y}.Countable

variable {W : Angle}

/-- On the circle the lifted tip is real. -/
theorem cover_real_of (hA : AllGen W) {t : ℝ≥0} {b : ℝ} (h : radialTip W t = cis b) : ∃ n : ℤ, radialCoverTip W t = b + 2 * π * n := by
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), cis_eq_exp] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hn)⟩

/-- **From the chart to the circle.** -/
theorem sm_of_gm (hA : AllGen W) {a T : ℝ} (hT : 0 < T) {θ A C c : ℝ → ℝ} (h0 : θ 0 = a) (hw : IsWindow W T θ A C c)
    (hs : chordDriver A C θ W c T 0 = 0) {W₀ : ℝ≥0 → ℝ} (hg : Gm W₀)
    (hd : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ W c T v) : Sm 1 W := by
  obtain ⟨η, hη, hW₀c, hW₀0, h1, h2, h3⟩ := hg
  have hcm : StrictMonoOn c (Icc 0 T) := hw.strictMonoOn_u
  have hc0 : c 0 = 0 := hw.u_zero
  have hAp : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT.le⟩
  have hcT : 0 < c T := by
    have := hcm ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
    rwa [hc0] at this
  have hηc : Continuous η := continuousOn_univ.1 (by simpa using hη.2.1)
  have htip : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ x : ℝ, radialTip W t = bmap (A 0) (C 0) a x ↔ η (c t).toNNReal = x := fun t ht x => by
    have g1 := LP.isGeneratingTrace_reflect hη
    obtain ⟨g2, g3⟩ := RadialChordal.window_trace hw (Wc := -W₀) (fun v hv => by rw [Pi.neg_apply, hd v hv, neg_neg]) g1
    have g4 := hw.radialTip_eq hs g2 g3 ht
    rw [h0] at g4
    have him : 0 ≤ (η (c t).toNNReal).im := Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hW₀c.continuousOn hW₀0 _
    rw [g4]
    unfold bmap
    rw [(RadialChordal.injOn_mobInv hAp (cis_ne_zero a)).eq_iff
      (show 0 ≤ (LP.reflectC (η (c t).toNNReal)).im by simpa [LP.reflectC] using him)
      (show 0 ≤ (((-x : ℝ) : ℂ)).im by simp),
      ← LP.reflectC_ofReal, LP.reflectC_injective.eq_iff]
  have hstart : cis (W 0) = bmap (A 0) (C 0) a 0 := by
    rw [← tip_zero hA]
    exact (htip 0 (by simpa using hT.le) 0).2 (by rw [NNReal.coe_zero, hc0, Real.toNNReal_zero, hη.1]; simp)
  -- the positions near the root
  set β := bang (A 0) (C 0) a with hβ
  have hβc : Continuous β := continuous_bang
  have hβa : ∀ x y : ℝ, x < y → β y < β x := fun x y h => bang_lt hAp h
  have hloc : ∃ δ > 0, ∃ e > 0, e ≤ T ∧ ∀ t : ℝ≥0, (t : ℝ) < e → ∀ x : ℝ, |x| < δ → η (c t).toNNReal = x →
      radialCoverTip W t = W 0 + (β x - β 0 : ℝ) := by
    obtain ⟨δ, hδ, h4⟩ := Metric.continuous_iff.1 hβc 0 1 one_pos
    obtain ⟨e, he, h5⟩ := Metric.continuous_iff.1 (continuous_coverTip hA) 0 1 one_pos
    refine ⟨δ, hδ, min e T, lt_min he hT, min_le_right _ _, fun t ht x hx hxt => ?_⟩
    have h6 := h4 x (by rwa [Real.dist_eq, sub_zero])
    have h7 := h5 t (by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]; exact ht.trans_le (min_le_left _ _))
    rw [radialCoverTip_zero hA.cont (hA.gen0 0)] at h7
    have h8 := (htip t (ht.le.trans (min_le_right _ _)) x).2 hxt
    rw [bmap_eq hAp] at h8 hstart
    obtain ⟨n, hn⟩ := cover_real_of hA h8
    obtain ⟨m, hm⟩ : ∃ m : ℤ, β 0 = W 0 + 2 * π * m := by
      rw [cis_eq_exp, cis_eq_exp] at hstart
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hstart
      refine ⟨-m, ?_⟩
      have : (W 0 : ℂ) = β 0 + m * (2 * π) := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hm)
      have h9 : W 0 = β 0 + m * (2 * π) := by exact_mod_cast this
      push_cast; linarith
    rw [hn, show ((β x : ℂ) + 2 * π * n) = ((β x + 2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h7
    rw [Real.dist_eq] at h6
    have hnm : n + m = 0 := by
      by_contra hne
      have h9 : (1 : ℝ) ≤ |((n + m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h10 : 2 * π * ((n + m : ℤ) : ℝ) = (β x + 2 * π * n - W 0) - (β x - β 0) := by push_cast; linarith
      have h11 : |2 * π * ((n + m : ℤ) : ℝ)| < 2 := by
        rw [h10]; exact (abs_sub _ _).trans_lt (by linarith)
      rw [abs_mul, abs_of_pos (by positivity)] at h11
      nlinarith [Real.pi_gt_three]
    have h12 : (n : ℝ) = -m := by
      have : ((n + m : ℤ) : ℝ) = 0 := by exact_mod_cast hnm
      push_cast at this; linarith
    rw [hn]
    have : β x + 2 * π * n = W 0 + (β x - β 0) := by rw [h12]; linarith
    exact_mod_cast this
  obtain ⟨δ, hδ, e, he, heT, hloc⟩ := hloc
  -- small clock times
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ V : ℝ≥0, 0 < V ∧ ∀ v ≤ V, ∃ t : ℝ≥0, (t : ℝ) < e ∧ t < ε ∧ (c t).toNNReal = v ∧ ‖η v‖ < δ := fun ε hε => by
    obtain ⟨κ, hκ, h4⟩ := Metric.continuous_iff.1 hηc 0 δ hδ
    set s : ℝ := min e ε / 2 with hsd
    have hε' : (0 : ℝ) < ε := hε
    have hm : 0 < min e ε := lt_min he hε'
    have hs0 : 0 < s := half_pos hm
    have hse : s < e := (half_lt_self hm).trans_le (min_le_left _ _)
    have hsε : s < ε := (half_lt_self hm).trans_le (min_le_right _ _)
    have hsT : s ∈ Icc 0 T := ⟨hs0.le, hse.le.trans heT⟩
    have hcs : 0 < c s := by
      have := hcm ⟨le_rfl, hT.le⟩ hsT hs0
      rwa [hc0] at this
    refine ⟨min (c s).toNNReal (κ / 2).toNNReal, lt_min (Real.toNNReal_pos.2 hcs) (Real.toNNReal_pos.2 (half_pos hκ)), fun v hv => ?_⟩
    have hv1 : (v : ℝ) ≤ c s := by
      have := NNReal.coe_le_coe.2 (hv.trans (min_le_left _ _))
      rwa [Real.coe_toNNReal _ hcs.le] at this
    have hv2 : (v : ℝ) ≤ κ / 2 := by
      have := NNReal.coe_le_coe.2 (hv.trans (min_le_right _ _))
      rwa [Real.coe_toNNReal _ (half_pos hκ).le] at this
    have h5 : (v : ℝ) ∈ c '' Icc 0 s := by rw [RadialChordal.u_image hw hsT]; exact ⟨v.2, hv1⟩
    obtain ⟨t, ht, hte⟩ := h5
    refine ⟨⟨t, ht.1⟩, ht.2.trans_lt hse, NNReal.coe_lt_coe.1 (ht.2.trans_lt hsε), by show (c t).toNNReal = v; rw [hte, Real.toNNReal_coe], ?_⟩
    have h6 := h4 v (by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg v)]; linarith)
    rwa [hη.1, dist_zero_right] at h6
  have hpos : ∀ {t : ℝ≥0} {x : ℝ}, (c t).toNNReal = 0 → η (c t).toNNReal = x → x = 0 := fun {t x} h h' => by
    rw [h, hη.1] at h'; exact_mod_cast h'.symm
  refine ⟨⟨T, hT.le⟩, hT, fun t ht htT he' => ?_, fun ε hε => ?_, fun ε hε hcnt => ?_⟩
  · rw [hstart] at he'
    refine h1 _ ?_ (((htip t htT 0).1 he').trans Complex.ofReal_zero)
    refine Real.toNNReal_pos.2 ?_
    have := hcm ⟨le_rfl, hT.le⟩ (show (t : ℝ) ∈ Icc 0 T from ⟨t.2, htT⟩) ht
    rwa [hc0] at this
  · obtain ⟨V, hV, h4⟩ := hsmall ε hε
    obtain ⟨v, hv, x, hx, hvx⟩ := h2 V hV
    obtain ⟨t, h5, h6, h7, h8⟩ := h4 v hv
    rw [hvx, Complex.norm_real, Real.norm_eq_abs] at h8
    have h9 : η (c t).toNNReal = x := by rw [h7, hvx]
    refine ⟨t, pos_iff_ne_zero.2 fun h => hx.ne (hpos (t := t) (by rw [h, NNReal.coe_zero, hc0, Real.toNNReal_zero]) h9), h6, _, ?_, hloc t h5 x h8 h9⟩
    linarith [hβa x 0 hx]
  · obtain ⟨V, hV, h4⟩ := hsmall ε hε
    refine h3 V hV ?_
    refine countable_of_injective_of_countable_image (f := fun x => β x - β 0) (fun x _ y _ hxy => ?_) (hcnt.mono ?_)
    · rcases lt_trichotomy x y with h | h | h
      · have := hβa x y h; simp only at hxy; linarith
      · exact h
      · have := hβa y x h; simp only at hxy; linarith
    · rintro _ ⟨x, ⟨⟨v, hv, hvx⟩, hx⟩, rfl⟩
      have hx' : (0 : ℝ) < x := hx
      obtain ⟨t, h5, h6, h7, h8⟩ := h4 v hv
      rw [hvx, Complex.norm_real, Real.norm_eq_abs] at h8
      have h9 : η (c t).toNNReal = x := by rw [h7, hvx]
      refine ⟨by linarith [hβa 0 x hx'], t, pos_iff_ne_zero.2 fun h => hx'.ne' (hpos (t := t) (by rw [h, NNReal.coe_zero, hc0, Real.toNNReal_zero]) h9), h6,
        hloc t h5 x h8 h9⟩

/-- **Near the root**, force at the gap `2π`. -/
theorem sm_full {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) : ∀ᵐ r ∂OneRadial K c μ w fullTurn, Sm 1 r.W := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hK0 hc hx, radStep K c μ w hK0 hc _ (gm_pair hK h1 h2)] with r hA hr
  obtain ⟨a, T, hT, θ, g1, g2, g3⟩ := live_rat hA.cont le_rfl (live_zero r.W)
  have hT' : (0 : ℚ) < T := by exact_mod_cast hT
  obtain ⟨A, C, u, W₀, U₀, h4, h5, h6, h7, -⟩ := hr a T θ hT' g1 g2 g3
  exact sm_of_gm hA hT g1 h4 h5 h6 h7

end IGBlueprint.Lib.N72_3Fin.Roo
