import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `AbtNul`: above the critical weight the path leaves holes at its root

`Hole W`: arbitrarily near the root, on its positive side, there are circle points which the path never visits. `hole_ae`: this holds for the path from the root with the
force at the gap zero. For the chord the visited points on the side of the force have a dimension below one (`ownStep`); one half-plane chart gives the small times,
and the path does not come back to its root (`Nr.ret`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen cis_eq_exp)
open IGBlueprint.Lib.ExtMillerWu (Hs cD cT cDr)

/-- The chord leaves holes on the right of its start. -/
def Gn (w : ℝ≥0 → ℝ) : Prop := ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace w ⊤ η ∧ Continuous w ∧ w 0 = 0 ∧ ∀ δ > 0, ∃ x ∈ Ioo (0 : ℝ) δ, ∀ t, η t ≠ x

/-- The path leaves holes on the positive side of its root. -/
def Hole (W : Angle) : Prop := ∀ ε > 0, ∃ y ∈ Ioo (0 : ℝ) ε, ∀ t, radialTip W t ≠ cis (W 0 + y)

/-- The same on the negative side, up to a small time. -/
def Holn (W : Angle) : Prop := ∃ T : ℝ≥0, 0 < T ∧ ∀ ε > 0, ∃ y ∈ Ioo (-ε) (0 : ℝ), ∀ t ≤ T, radialTip W t ≠ cis (W 0 + y)

variable {K ρ : ℝ} {W : Angle}

theorem gn_pair (hK : 4 < K) (h1 : crit K < ρ) (h2 : ρ < avoid K) : Pair K ρ fun w _ => Gn w := by
  intro ν hν
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at h1; linarith
  obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage hK0 hρ hν
  filter_upwards [hae, germStep K ρ hK hρ ν hν, ownStep K ρ hK0 hρ h1 h2 ν hν] with f a1 a3 a4
  obtain ⟨-, hc, hw0, -, -, -⟩ := a3
  have hη : IsGeneratingTrace (cD K ρ f) ⊤ (Y f).η := by
    have h5 := a1.1.1.1
    rwa [a1.1.2.1, a1.2] at h5
  refine ⟨(Y f).η, hη, hc, hw0, fun δ hδ => ?_⟩
  by_contra! hno
  have h3 : Ioo (0 : ℝ) δ ⊆ Hs (cDr K ρ f) := fun x hx => by
    obtain ⟨t, ht⟩ := hno x hx
    exact (hitStep _ _ hc hw0 hη).1 x t hx.1 ht
  have h4 := (dimH_mono h3).trans a4.1
  rw [Real.dimH_of_nonempty_interior (by rw [interior_Ioo]; exact nonempty_Ioo.2 hδ), Module.finrank_self, Nat.cast_one] at h4
  have h5 : forcedDim K ρ < 1 := by
    unfold forcedDim
    unfold crit at h1
    have : 0 < (ρ + 2) * (ρ + 4 - K / 2) / K := div_pos (mul_pos (by linarith) (by linarith)) hK0
    linarith
  exact absurd h4 (not_le.2 (by unfold dd; rw [ENNReal.ofReal_lt_one]; exact h5))

/-- **From the chart to the circle.** -/
theorem holn_of_gn (hA : AllGen W) {a T : ℝ} (hT : 0 < T) {θ A C c : ℝ → ℝ} (h0 : θ 0 = a) (hw : IsWindow W T θ A C c)
    (hs : chordDriver A C θ W c T 0 = 0) {W₀ : ℝ≥0 → ℝ} (hg : Gn W₀)
    (hd : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ W c T v) : Holn W := by
  obtain ⟨η, hη, hW₀c, hW₀0, h1⟩ := hg
  have hc0 : c 0 = 0 := hw.u_zero
  have hAp : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT.le⟩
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
  set β := bang (A 0) (C 0) a with hβ
  have hβc : Continuous β := continuous_bang
  rw [bmap_eq hAp] at hstart
  obtain ⟨m, hm⟩ : ∃ m : ℤ, W 0 = β 0 + m * (2 * π) := by
    rw [cis_eq_exp, cis_eq_exp] at hstart
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hstart
    refine ⟨m, ?_⟩
    have : (W 0 : ℂ) = β 0 + m * (2 * π) := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hm)
    exact_mod_cast this
  refine ⟨⟨T, hT.le⟩, hT, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h4⟩ := Metric.continuous_iff.1 hβc 0 ε hε
  obtain ⟨x, hx, h5⟩ := h1 δ hδ
  have h6 := h4 x (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)
  rw [Real.dist_eq] at h6
  have h7 : β x < β 0 := bang_lt hAp hx.1
  refine ⟨β x - β 0, ⟨by linarith [(abs_lt.1 h6).1], by linarith⟩, fun t ht he => h5 _ ((htip t ht x).1 ?_)⟩
  rw [he, bmap_eq hAp, cis_eq_exp, cis_eq_exp]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  have h8 : W 0 + (β x - β 0) = β x + m * (2 * π) := by rw [hm]; ring
  rw [h8]; push_cast; ring

theorem holn_full {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K < c) (h2 : c < avoid K) : ∀ᵐ r ∂OneRadial K c μ w fullTurn, Holn r.W := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hK0 hc hx, radStep K c μ w hK0 hc _ (gn_pair hK h1 h2)] with r hA hr
  obtain ⟨a, T, hT, θ, g1, g2, g3⟩ := live_rat hA.cont le_rfl (live_zero r.W)
  have hT' : (0 : ℚ) < T := by exact_mod_cast hT
  obtain ⟨A, C, u, W₀, U₀, h4, h5, h6, h7, -⟩ := hr a T θ hT' g1 g2 g3
  exact holn_of_gn hA hT g1 h4 h5 h6 h7

theorem holn_zero {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K < c) (h2 : c < avoid K) : ∀ᵐ r ∂OneRadial K c μ w 0, Holn fun t => -r.W t := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  refine N56_1Fin.ae_reflect_gap (p := fun W _ => Holn W) hK0 hc ⟨le_rfl, by positivity⟩ ?_
  rw [sub_zero]
  exact holn_full hK h1 h2

/-- **The path from the root leaves holes.** -/
theorem hole_ae {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K < c) (h2 : c < avoid K) : ∀ᵐ r ∂OneRadial K c μ w 0, Hole r.W := by
  have hK0 : 0 < K := by linarith
  filter_upwards [holn_zero hK h1 h2, nearStep K c μ w hK h1.le h2] with r ⟨T, hT, h3⟩ hr
  have hA := hr.gen
  have hA' : AllGen fun s => -r.W s := N66_2Fin.allGen_neg hA
  have hcont : Continuous (radialTip r.W) := by
    have := N23_1Fin.continuous_coverTip hA
    have e : radialTip r.W = fun t => Complex.exp (Complex.I * N23_1.radialCoverTip r.W t) := funext fun t => (N23_1.radialCoverTip_exp hA.cont (hA.gen0 t)).symm
    rw [e]; fun_prop
  -- after the time `T` the path stays away from its root
  obtain ⟨κ, hκ, h4⟩ : ∃ κ > 0, ∀ t ≥ T, κ ≤ ‖radialTip r.W t - cis (r.W 0)‖ := by
    have h5 : ∀ᶠ t in atTop, ‖radialTip r.W t‖ < 1 / 2 := by
      have h6 := (tendsto_norm.comp hr.lim)
      rw [norm_zero] at h6
      exact h6.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨S, hS⟩ := eventually_atTop.1 h5
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := T) (b := max T S)).exists_isMinOn ⟨T, le_rfl, le_max_left _ _⟩
      (hcont.sub continuous_const).norm.continuousOn (f := fun t => ‖radialTip r.W t - cis (r.W 0)‖)
    have hpos : 0 < ‖radialTip r.W t₀ - cis (r.W 0)‖ := norm_pos_iff.2 (sub_ne_zero.2 (hr.ret t₀ (hT.trans_le ht₀.1)))
    refine ⟨min (1/2) ‖radialTip r.W t₀ - cis (r.W 0)‖, lt_min (by norm_num) hpos, fun t ht => ?_⟩
    rcases le_total t (max T S) with h | h
    · exact (min_le_right _ _).trans (hmin ⟨ht, h⟩)
    · refine (min_le_left _ _).trans ?_
      have h6 := hS t ((le_max_right _ _).trans h)
      have h7 : ‖cis (r.W 0)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have h8 := norm_sub_norm_le (cis (r.W 0)) (radialTip r.W t)
      rw [norm_sub_rev] at h8
      linarith
  intro ε hε
  have hcis : Continuous fun y : ℝ => cis (r.W 0 + y) := by unfold cis; fun_prop
  obtain ⟨δ, hδ, h5⟩ := Metric.continuous_iff.1 hcis 0 κ hκ
  obtain ⟨y, hy, h6⟩ := h3 (min ε δ) (lt_min hε hδ)
  refine ⟨-y, ⟨by linarith [hy.2], by have := min_le_left ε δ; linarith [hy.1]⟩, fun t he => ?_⟩
  rcases le_total t T with ht | ht
  · refine h6 t ht ?_
    rw [N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t), he, ← N20_2.cis_neg_eq_conj]
    congr 1; ring
  · have h7 := h5 (-y) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_neg hy.2]; have := min_le_right ε δ; linarith [hy.1])
    rw [add_zero, dist_eq_norm, ← he] at h7
    exact absurd (h4 t ht) (not_le.2 h7)

end IGBlueprint.Lib.N72_7Fin.Abt
