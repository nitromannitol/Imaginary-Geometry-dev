import IGBlueprint.Lib.RadialHolo
import IGBlueprint.Lib.N20_1W
import IGBlueprint.Lib.N20_1X
import IGBlueprint.Lib.GapPath
import IGBlueprint.Lib.ArcSurvive

/-!
# Node 20.1: circle points under the radial flow

The circle-point part of the control step (CTRL-J) of the completion of 20.1 (IG.tex 8741-8776).
A point `cis θ` of the circle, kept away from the driver, moves under the radial Loewner flow by
the angle equation `θ' = cot((θ - W)/2)`. The inverse map at the final time sends the disk near
`cis θ(T)` to the disk near `cis θ(0)`, with a Lipschitz bound, and sends the circle point
`cis θ(T)` itself to `cis θ(0)`.

* `field_sub`, `field_lip`: away from the singular point, the radial field is Lipschitz with
  constant `1 + 2/κ²`.
* `stay`: a continuity (first exit) argument.
* `rev_deriv`: the time reversal of a trajectory.
* `inv_near`: the backward Gronwall comparison of the inverse map with a circle trajectory.
* `circle_traj`: `cis θ` satisfies the radial equation when `θ` satisfies the angle equation
  (with `radQ_cis` and `cis_mul_cis` of `ArcFlow`).
* `inv_circle`: the inverse map at the circle point `cis θ(T)` is `cis θ(0)`.
* `angle_follow`: under a driver within `ε` of a linear control, every start has an angle flow
  that stays within `δ` of the deterministic gap flow, and its circle point has the original
  circle point as preimage.
* `angle_contract`: two angle flows approach each other at rate at least `1/2`.
* `deriv_of_int`, `inv_force`: the integral form of the angle equation (the force coordinate of
  radial paths) gives the derivative form, so the force point at time `T` has the original
  force point as preimage while the gap stays in a band.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1J

open IGBlueprint IGBlueprint.Lib

/-! ### The radial field away from its singular point -/

theorem field_sub {a b c : ℂ} (ha : 1 - a * c ≠ 0) (hb : 1 - b * c ≠ 0) :
    a * radQ (a * c) - b * radQ (b * c) = (a - b) * (-1 + 2 / ((1 - a * c) * (1 - b * c))) := by
  have hu : (1 - a * c) * (1 - a * c)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hv : (1 - b * c) * (1 - b * c)⁻¹ = 1 := mul_inv_cancel₀ hb
  unfold radQ
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination (-a + 2 * b * (1 - b * c)⁻¹) * hu + (b - 2 * a * (1 - a * c)⁻¹) * hv

/-- The radial field is Lipschitz, with constant `1 + 2/κ²`, on the points `ζ` with
`κ ≤ ‖1 - ζ c‖`. -/
theorem field_lip {c : ℂ} {κ : ℝ} (hκ : 0 < κ) {a b : ℂ} (ha : κ ≤ ‖1 - a * c‖)
    (hb : κ ≤ ‖1 - b * c‖) :
    ‖a * radQ (a * c) - b * radQ (b * c)‖ ≤ (1 + 2 / κ ^ 2) * ‖a - b‖ := by
  have ha0 : 1 - a * c ≠ 0 := fun h => by rw [h, norm_zero] at ha; linarith
  have hb0 : 1 - b * c ≠ 0 := fun h => by rw [h, norm_zero] at hb; linarith
  rw [field_sub ha0 hb0, norm_mul, mul_comm]
  gcongr
  calc ‖-1 + 2 / ((1 - a * c) * (1 - b * c))‖
      ≤ ‖(-1 : ℂ)‖ + ‖2 / ((1 - a * c) * (1 - b * c))‖ := norm_add_le _ _
    _ ≤ 1 + 2 / κ ^ 2 := by
      rw [norm_neg, norm_one, norm_div, norm_mul, Complex.norm_two]
      gcongr
      rw [sq]
      exact mul_le_mul ha hb hκ.le (hκ.le.trans ha)

/-! ### A first exit argument -/

/-- If `φ` starts below `M` and, at every time before which it stayed below `M`, is at most
`M' < M`, then it is at most `M'` throughout. -/
theorem stay {φ : ℝ → ℝ} {a b M M' : ℝ} (hφ : ContinuousOn φ (Icc a b)) (hMM : M' < M)
    (h : ∀ t ∈ Icc a b, (∀ u ∈ Ico a t, φ u < M) → φ t ≤ M') :
    ∀ t ∈ Icc a b, φ t ≤ M' := by
  set S := Icc a b ∩ φ ⁻¹' Ici M with hS
  by_cases hne : S.Nonempty
  · exfalso
    have hcl : IsClosed S := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
    have hmem := hcl.csInf_mem hne hbdd
    have hle := h (sInf S) hmem.1 fun u hu => by
      by_contra hc
      have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, le_of_not_gt hc⟩
      exact absurd (csInf_le hbdd huS) (not_le.2 hu.2)
    have : M ≤ φ (sInf S) := hmem.2
    linarith
  · intro t ht
    refine h t ht fun u hu => ?_
    by_contra hc
    exact hne ⟨u, ⟨hu.1, hu.2.le.trans ht.2⟩, le_of_not_gt hc⟩

/-! ### Time reversal -/

theorem rev_deriv {y : ℝ → ℂ} {F : ℝ → ℂ → ℂ} {T : ℝ}
    (hy : ∀ r ∈ Icc 0 T, HasDerivWithinAt y (F r (y r)) (Icc 0 T) r) :
    ContinuousOn (fun s => y (T - s)) (Icc 0 T) ∧
      ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => y (T - s)) (-F (T - s) (y (T - s))) (Ici s) s := by
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc : ContinuousOn y (Icc 0 T) := fun r hr => (hy r hr).continuousWithinAt
  refine ⟨hc.comp (continuousOn_const.sub continuousOn_id) hmaps, fun s hs => ?_⟩
  have hs' : s ∈ Icc 0 T := Ico_subset_Icc_self hs
  have hd : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) s := by
    simpa using ((hasDerivAt_id s).const_sub T).hasDerivWithinAt
  have := (hy (T - s) (hmaps hs')).scomp s hd hmaps
  rw [neg_one_smul] at this
  exact this.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hs.2)
    (Icc_subset_Icc hs.1 le_rfl))

/-! ### The inverse map near a circle trajectory -/

variable {W : Angle} {T : ℝ≥0}

/-- **The backward comparison.** Let `c` satisfy the radial equation on `[0, T]` and stay at
distance `κ` from the singular point (`κ ≤ ‖1 - c r e^{-iW r}‖`). A point `v` of the disk within
`ε` of `c T`, with `ε e^{KT} < κ/2` and `K = 1 + 8/κ²`, has its preimage within `ε e^{KT}` of
`c 0`. -/
theorem inv_near (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {c : ℝ → ℂ}
    (hc : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt c (radField W r (c r)) (Icc 0 (T : ℝ)) r)
    {κ : ℝ} (hκ : 0 < κ) (hsep : ∀ r ∈ Icc 0 (T : ℝ), κ ≤ ‖1 - c r * cis (-W r.toNNReal)‖)
    {v : ℂ} (hv : v ∈ D) (hvc : ‖v - c T‖ * Real.exp ((1 + 8 / κ ^ 2) * T) < κ / 2) :
    ‖radialInv W T v - c 0‖ ≤ ‖v - c T‖ * Real.exp ((1 + 8 / κ ^ 2) * T) := by
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hv
  rw [radialInv_eq_of_solOn hW hv hy hyT]
  set K : ℝ := 1 + 8 / κ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set M' := ‖v - c T‖ * Real.exp (K * T)
  obtain ⟨hfc, hfd⟩ := rev_deriv (F := radField W) fun r hr => (hy r hr).2
  obtain ⟨hgc, hgd⟩ := rev_deriv (F := radField W) hc
  set f := fun s => y ((T : ℝ) - s)
  set g := fun s => c ((T : ℝ) - s)
  set V : ℝ → ℂ → ℂ := fun s ζ => -radField W ((T : ℝ) - s) ζ
  set St : ℝ → Set ℂ := fun s => {ζ | κ / 2 ≤ ‖1 - ζ * cis (-W ((T : ℝ) - s).toNNReal)‖}
  have hlip : ∀ s, LipschitzOnWith (Real.toNNReal K) (V s) (St s) := fun s => by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]
    have := field_lip (half_pos hκ) ha hb
    have h2 : 2 / (κ / 2) ^ 2 = 8 / κ ^ 2 := by field_simp; ring
    rw [h2] at this
    simp only [V, radField]
    rw [neg_sub_neg, norm_sub_rev]
    exact this
  have hmemT : ∀ s ∈ Icc 0 (T : ℝ), (T : ℝ) - s ∈ Icc 0 (T : ℝ) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hφ : ContinuousOn (fun s => ‖f s - g s‖) (Icc 0 (T : ℝ)) := (hfc.sub hgc).norm
  have key := stay hφ (show M' < κ / 2 from hvc) fun t ht hbelow => by
    have hg := dist_le_of_trajectories_ODE_of_mem (v := V) (s := St) (K := Real.toNNReal K)
      (a := 0) (b := t) (fun s _ => hlip s) (hfc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hfd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs => by
        have hs' : s ∈ Icc 0 (T : ℝ) := ⟨hs.1, hs.2.le.trans ht.2⟩
        have h1 := hsep _ (hmemT s hs')
        have h2 := hbelow s hs
        show κ / 2 ≤ ‖1 - y ((T : ℝ) - s) * cis (-W ((T : ℝ) - s).toNNReal)‖
        have : ‖(y ((T : ℝ) - s) - c ((T : ℝ) - s)) * cis (-W ((T : ℝ) - s).toNNReal)‖ < κ / 2 := by
          rw [norm_mul, norm_cis, mul_one]; exact h2
        have h3 := norm_sub_norm_le (1 - c ((T : ℝ) - s) * cis (-W ((T : ℝ) - s).toNNReal))
          ((y ((T : ℝ) - s) - c ((T : ℝ) - s)) * cis (-W ((T : ℝ) - s).toNNReal))
        have h4 : 1 - c ((T : ℝ) - s) * cis (-W ((T : ℝ) - s).toNNReal) -
            (y ((T : ℝ) - s) - c ((T : ℝ) - s)) * cis (-W ((T : ℝ) - s).toNNReal) =
            1 - y ((T : ℝ) - s) * cis (-W ((T : ℝ) - s).toNNReal) := by ring
        rw [h4] at h3
        linarith)
      (hgc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hgd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs => by
        have hs' : s ∈ Icc 0 (T : ℝ) := ⟨hs.1, hs.2.le.trans ht.2⟩
        have h1 := hsep _ (hmemT s hs')
        show κ / 2 ≤ ‖1 - c ((T : ℝ) - s) * cis (-W ((T : ℝ) - s).toNNReal)‖
        linarith)
      (δ := ‖v - c T‖) (by simp only [f, g, sub_zero, dist_eq_norm, hyT]; exact le_rfl)
      t (right_mem_Icc.2 ht.1)
    rw [dist_eq_norm, Real.coe_toNNReal _ hK0, sub_zero] at hg
    refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ht.2 hK0)) (norm_nonneg _))
  have := key T (right_mem_Icc.2 T.coe_nonneg)
  simpa only [f, g, sub_self] using this

/-! ### Circle trajectories from the angle equation -/

/-- **The circle trajectory.** If `θ' = cot((θ - W)/2)` on `[0, T]` off the singular point,
then `cis θ` satisfies the radial equation. -/
theorem circle_traj {θ : ℝ → ℝ}
    (hθ : ∀ r ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    (hs : ∀ r ∈ Icc 0 (T : ℝ), Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0) :
    ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt (fun r => cis (θ r))
      (radField W r (cis (θ r))) (Icc 0 (T : ℝ)) r := by
  intro r hr
  have h := (((hθ r hr).ofReal_comp).mul_const Complex.I).cexp
  have hv : radField W r (cis (θ r)) =
      Complex.exp (↑(θ r) * Complex.I) *
        (↑(Real.cot ((θ r - W r.toNNReal) / 2)) * Complex.I) := by
    unfold radField
    rw [cis_mul_cis, ← sub_eq_add_neg, radQ_cis (hs r hr), mul_comm Complex.I]
    rfl
  rw [hv]
  exact h

/-- The distance to the singular point is at least `2 sin(α/2)` while the angle gap stays in
`[α, 2π - α]`. -/
theorem sep_of_gap {α φ : ℝ} (hα : 0 < α) (hφ : φ ∈ Icc α (2 * π - α)) :
    2 * Real.sin (α / 2) ≤ ‖1 - cis φ‖ := by
  rw [norm_one_sub_cis]
  have h := N20_1W.sin_half_ge hα (by linarith : 2 * π - α < 2 * π) hφ
  have h2 : Real.sin ((2 * π - α) / 2) = Real.sin (α / 2) := by
    rw [show (2 * π - α) / 2 = π - α / 2 by ring, Real.sin_pi_sub]
  rw [h2, min_self] at h
  have := le_abs_self (Real.sin (φ / 2))
  linarith

/-- **The inverse map near a circle point.** Let `θ' = cot((θ - W)/2)` on `[0, T]`, with the gap
`θ - W` in `[α, 2π - α]`. Then near `cis θ(T)` the inverse map lies near `cis θ(0)`:
`‖F v - cis θ(0)‖ ≤ ‖v - cis θ(T)‖ e^{KT}` once `‖v - cis θ(T)‖ e^{KT} < sin(α/2)`. Here
`F = radialInv W T` and `K = 1 + 8/κ²` with `κ = 2 sin(α/2)`. -/
theorem inv_angle (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {θ : ℝ → ℝ}
    (hθ : ∀ r ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    {α : ℝ} (hα : 0 < α) (hαπ : α < π)
    (hgap : ∀ r ∈ Icc 0 (T : ℝ), θ r - W r.toNNReal ∈ Icc α (2 * π - α))
    {v : ℂ} (hv : v ∈ D)
    (hvc : ‖v - cis (θ T)‖ * Real.exp ((1 + 8 / (2 * Real.sin (α / 2)) ^ 2) * T) <
      2 * Real.sin (α / 2) / 2) :
    ‖radialInv W T v - cis (θ 0)‖ ≤
      ‖v - cis (θ T)‖ * Real.exp ((1 + 8 / (2 * Real.sin (α / 2)) ^ 2) * T) := by
  have hsa : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs : ∀ r ∈ Icc 0 (T : ℝ), Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := fun r hr => by
    have h := N20_1W.sin_half_ge hα (by linarith : 2 * π - α < 2 * π) (hgap r hr)
    have h2 : Real.sin ((2 * π - α) / 2) = Real.sin (α / 2) := by
      rw [show (2 * π - α) / 2 = π - α / 2 by ring, Real.sin_pi_sub]
    rw [h2, min_self] at h
    exact (lt_of_lt_of_le hsa h).ne'
  exact inv_near hW (circle_traj hθ hs) (by positivity) (fun r hr => by
    rw [cis_mul_cis, ← sub_eq_add_neg]; exact sep_of_gap hα (hgap r hr)) hv hvc

/-- **The inverse map at a circle point.** Under the hypotheses of `inv_angle`, the inverse map
at the circle point `cis θ(T)` is `cis θ(0)`, and it is the limit of the inverse map from the
disk. -/
theorem inv_circle (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {θ : ℝ → ℝ}
    (hθ : ∀ r ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    {α : ℝ} (hα : 0 < α) (hαπ : α < π)
    (hgap : ∀ r ∈ Icc 0 (T : ℝ), θ r - W r.toNNReal ∈ Icc α (2 * π - α)) :
    Tendsto (radialInv W T) (𝓝[D] (cis (θ T))) (𝓝 (cis (θ 0))) ∧
      radialInv W T (cis (θ T)) = cis (θ 0) := by
  set K : ℝ := 1 + 8 / (2 * Real.sin (α / 2)) ^ 2
  have hsa : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hE : 0 < Real.exp (K * T) := Real.exp_pos _
  have ht : Tendsto (radialInv W T) (𝓝[D] (cis (θ T))) (𝓝 (cis (θ 0))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (Real.sin (α / 2)) (ε / 2) / Real.exp (K * T), by positivity, fun v hv hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    have hd' : ‖v - cis (θ T)‖ * Real.exp (K * T) < min (Real.sin (α / 2)) (ε / 2) := by
      rwa [lt_div_iff₀ hE] at hd
    have h := inv_angle hW hθ hα hαπ hgap hv (by
      have := min_le_left (Real.sin (α / 2)) (ε / 2)
      linarith)
    have := min_le_right (Real.sin (α / 2)) (ε / 2)
    linarith
  refine ⟨ht, ?_⟩
  have hnD : cis (θ T) ∉ D := by
    show cis (θ T) ∉ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_cis]; exact lt_irrefl _
  have hcl : cis (θ T) ∈ closure D := by
    show cis (θ T) ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
  have : (𝓝[D] (cis (θ T))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hf : Tendsto (fun y => Classical.epsilon fun z => z ∈ radialDomain W T ∧
      radialMap W T z = y) (𝓝[D] (cis (θ T))) (𝓝 (cis (θ 0))) := by
    refine ht.congr' (eventually_nhdsWithin_of_forall fun v hv => ?_)
    unfold radialInv
    simp only [hv, ↓reduceIte]
  unfold radialInv
  simp only [hnD, ↓reduceIte]
  exact hf.limUnder_eq

/-! ### Angle flows under a driver in a tube -/

/-- **Angle flows follow the control.** Let `W` be continuous with `|W t - W 0 - c t| ≤ ε` on
`[0, T]`. Let `y` be the deterministic gap flow `y t = x + ∫₀ᵗ cot(y/2) - c t` inside
`[α + δ, β' - δ]`, where `cot(·/2)` is `L`-Lipschitz on `[α, β']` and `ε e^{LT} < δ`. Then the
point of angle `x + W 0` has an angle flow `θ' = cot((θ - W)/2)` on `[0, T]` whose gap `θ - W` stays
within `δ` of `y`. Its circle point at time `T` has the inverse image `cis (x + W 0)`. -/
theorem angle_follow (hW : Continuous W) {y : ℝ≥0 → ℝ} (hy : Continuous y)
    {α β' x c δ ε L : ℝ} (hα : 0 < α) (hβ : β' < 2 * π) (hL : 0 < L)
    (hf : ∀ u ∈ Icc α β', ∀ v ∈ Icc α β',
      |Real.cot (u / 2) - Real.cot (v / 2)| ≤ L * |u - v|)
    (hE : ∀ t ≤ T, |W t - W 0 - c * t| ≤ ε) (hεδ : ε * Real.exp (L * T) < δ)
    (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = x + (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) - c * t) :
    ∃ θ : ℝ → ℝ, θ 0 = x + W 0 ∧
      (∀ r ∈ Icc 0 (T : ℝ),
        HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r) ∧
      (∀ t ≤ T, |θ t - W t - y t| < δ) ∧
      radialInv W T (cis (θ T)) = cis (x + W 0) := by
  have hδ : 0 < δ := lt_of_le_of_lt (mul_nonneg ((abs_nonneg _).trans (hE 0 bot_le))
    (Real.exp_pos _).le) hεδ
  have hαβ : α + δ ≤ β' - δ := by
    have := hyS 0 bot_le; linarith [this.1, this.2]
  set e : ℝ := min α (2 * π - β') with he
  have he0 : 0 < e := lt_min hα (by linarith)
  have heπ : e < π := by
    have h1 := min_le_left α (2 * π - β')
    have h2 := min_le_right α (2 * π - β')
    linarith
  have hband : Icc α β' ⊆ Icc e (2 * π - e) := fun z hz =>
    ⟨(min_le_left _ _).trans hz.1, by linarith [hz.2, min_le_right α (2 * π - β')]⟩
  set b := GapPath.gDrift 1 0 e
  have hb : GapPath.Admissible b := GapPath.admissible_gDrift zero_le_one he0 heπ
  have hbcot : ∀ z ∈ Icc α β', b z = Real.cot (z / 2) := fun z hz => by
    show GapPath.gDrift 1 0 e z = _
    rw [GapPath.gDrift_of_mem (hband hz)]; ring
  have hWr : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  set w : ℝ → ℝ := fun r => -(W r.toNNReal - W 0)
  have hw : Continuous w := (hWr.sub continuous_const).neg
  obtain ⟨X, hXdef⟩ : ∃ X, X = GapPath.pathSol b x w := ⟨_, rfl⟩
  have hder := GapPath.uncSol_hasDerivWithinAt (x := x) hb hw T.coe_nonneg
  have hcU : ContinuousOn (GapPath.uncSol b x w) (Icc 0 (T : ℝ)) := fun s hs =>
    (hder s hs).continuousWithinAt
  have hcX : ContinuousOn X (Icc 0 (T : ℝ)) := by
    rw [hXdef]; exact hcU.add hw.continuousOn
  set Xn : ℝ≥0 → ℝ := fun t => X (min (t : ℝ) T)
  have hXn : Continuous Xn := hcX.comp_continuous (continuous_subtype_val.min continuous_const)
    fun t => ⟨le_min t.coe_nonneg T.coe_nonneg, min_le_right _ _⟩
  have hXt : ∀ t : ℝ≥0, t ≤ T → Xn t = X t := fun t ht => by
    simp only [Xn, min_eq_left (show (t : ℝ) ≤ T from ht)]
  have hX0 : X 0 = x := by
    have := GapPath.pathSol_eq (b := b) (x := x) hb hw (le_refl (0 : ℝ))
    rw [← hXdef] at this
    rw [this]
    simp [w]
  have hfol := N20_1X.follow' (X := Xn) (E := fun t => W t - W 0 - c * t) hXn hy hL hf hE hεδ
    hyS hyeq (by
      rw [hXt 0 bot_le]
      have := hyeq 0 bot_le
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, sub_zero,
        add_zero] at this
      rw [NNReal.coe_zero, hX0, ← this, sub_self, abs_zero]; exact hδ.le)
    (fun t ht hin => by
      rw [hXt t ht]
      have heq := GapPath.pathSol_eq (b := b) (x := x) hb hw t.coe_nonneg
      rw [← hXdef] at heq
      have hint : (∫ s in (0 : ℝ)..t, b (X s)) =
          ∫ u in (0 : ℝ)..t, Real.cot (Xn u.toNNReal / 2) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le t.coe_nonneg] at hu
        have hut : u.toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
        have h1 := hXt u.toNNReal (hut.trans ht)
        rw [Real.coe_toNNReal _ hu.1] at h1
        have h2 := hin u.toNNReal hut
        rw [hXt _ (hut.trans ht), Real.coe_toNNReal _ hu.1] at h2
        simp only [h1]
        exact hbcot _ h2
      show X t = _
      rw [heq, hint]
      simp only [w, Real.toNNReal_coe]
      ring)
  have hgap : ∀ r ∈ Icc 0 (T : ℝ), X r ∈ Icc α β' := fun r hr => by
    have hrT : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2
    have h1 := hfol r.toNNReal hrT
    have h2 := hyS r.toNNReal hrT
    rw [hXt _ hrT, Real.coe_toNNReal _ hr.1] at h1
    rw [abs_lt] at h1
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  set θ : ℝ → ℝ := fun r => GapPath.uncSol b x w r + W 0
  have hθX : ∀ r, θ r - W r.toNNReal = X r := fun r => by
    simp only [θ, hXdef, GapPath.pathSol, w]; ring
  have hθ : ∀ r ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt θ (Real.cot ((θ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r := by
    intro r hr
    rw [hθX, ← hbcot _ (hgap r hr), hXdef]
    exact (hder r hr).add_const (W 0)
  have hθ0 : θ 0 = x + W 0 := by
    have h := hθX 0
    rw [Real.toNNReal_zero, hX0] at h
    linarith
  refine ⟨θ, hθ0, hθ, fun t ht => ?_, ?_⟩
  · have h1 := hfol t ht
    rw [hXt t ht] at h1
    have h2 := hθX t
    rw [Real.toNNReal_coe] at h2
    rw [h2]; exact h1
  · obtain ⟨-, hinv⟩ := inv_circle hWr.continuousOn hθ he0 heπ fun r hr => by
      rw [hθX]; exact hband (hgap r hr)
    rw [hinv, hθ0]

/-- **Angular contraction.** Two angle flows `θ₁, θ₂` (`θᵢ' = cot((θᵢ - W)/2)`) whose gaps
stay in `(0, 2π)` on `[0, T]` satisfy `|θ₁ T - θ₂ T| ≤ e^{-T/2} |θ₁ 0 - θ₂ 0|`. -/
theorem angle_contract {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : ∀ r ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt θ₁ (Real.cot ((θ₁ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    (h₂ : ∀ r ∈ Icc 0 (T : ℝ),
      HasDerivWithinAt θ₂ (Real.cot ((θ₂ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    (g₁ : ∀ r ∈ Icc 0 (T : ℝ), θ₁ r - W r.toNNReal ∈ Ioo 0 (2 * π))
    (g₂ : ∀ r ∈ Icc 0 (T : ℝ), θ₂ r - W r.toNNReal ∈ Ioo 0 (2 * π)) :
    |θ₁ T - θ₂ T| ≤ Real.exp (-(T : ℝ) / 2) * |θ₁ 0 - θ₂ 0| := by
  set Dl : ℝ → ℝ := fun r => Real.exp r * (θ₁ r - θ₂ r) ^ 2
  have hd : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt Dl
      (Real.exp r * (θ₁ r - θ₂ r) ^ 2 + Real.exp r * (2 * (θ₁ r - θ₂ r) *
        (Real.cot ((θ₁ r - W r.toNNReal) / 2) - Real.cot ((θ₂ r - W r.toNNReal) / 2))))
      (Icc 0 (T : ℝ)) r := fun r hr => by
    have := ((Real.hasDerivAt_exp r).hasDerivWithinAt).mul (((h₁ r hr).sub (h₂ r hr)).pow 2)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hanti : AntitoneOn Dl (Icc 0 (T : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (T : ℝ))
      (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => ((hd r (interior_subset hr)).mono interior_subset))
    intro r hr
    have hr' := interior_subset hr
    have hm := GapContraction.cot_half_monotone (g₁ r hr') (g₂ r hr')
    have he := Real.exp_pos r
    have hdiff : (θ₁ r - W r.toNNReal) - (θ₂ r - W r.toNNReal) = θ₁ r - θ₂ r := by ring
    rw [hdiff] at hm
    nlinarith
  have h0T := hanti (left_mem_Icc.2 T.coe_nonneg) (right_mem_Icc.2 T.coe_nonneg) T.coe_nonneg
  simp only [Dl, Real.exp_zero, one_mul] at h0T
  have hE : Real.exp (-(T : ℝ) / 2) ^ 2 * Real.exp T = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring
  have hsq : (θ₁ T - θ₂ T) ^ 2 ≤ (Real.exp (-(T : ℝ) / 2) * |θ₁ 0 - θ₂ 0|) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [Real.exp_pos (T : ℝ), sq_nonneg (θ₁ T - θ₂ T)]
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2 |> fun h =>
    abs_le.2 ⟨(abs_le_of_sq_le_sq' hsq (by positivity)).1, h⟩

/-- **From the integral form to the derivative form.** If `V t = V 0 + cotInt (V - W) t` on
`[0, T]` with the gap `V - W` in `[α, β'] ⊆ (0, 2π)`, then `r ↦ V r` satisfies the angle
equation. -/
theorem deriv_of_int {V : Angle} (hV : Continuous V) (hW : Continuous W) {α β' : ℝ}
    (hα : 0 < α) (hβ : β' < 2 * π) (hband : ∀ t ≤ T, V t - W t ∈ Icc α β')
    (hint : ∀ t ≤ T, V t = V 0 + cotInt (fun s => V s - W s) t) :
    ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt (fun r : ℝ => V r.toNNReal)
      (Real.cot ((V r.toNNReal - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r := by
  set G : ℝ≥0 → ℝ := fun s => V s - W s
  set p : ℝ → ℝ≥0 := fun u => (min u T).toNNReal
  have hp : Continuous p := continuous_real_toNNReal.comp (continuous_id.min continuous_const)
  have hpT : ∀ u, p u ≤ T := fun u => by
    simp only [p]
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    exact max_le (min_le_right _ _) T.coe_nonneg
  have hpu : ∀ u : ℝ, u ≤ T → p u = u.toNNReal := fun u hu => by
    simp only [p, min_eq_left hu]
  set g : ℝ → ℝ := fun u => Real.cot (G (p u) / 2)
  have hg : Continuous g :=
    (N20_1W.continuousOn_cot_half hα hβ).comp_continuous ((hV.sub hW).comp hp)
      fun u => hband _ (hpT u)
  intro r hr
  have hF := ((hg.integral_hasStrictDerivAt 0 r).hasDerivAt.hasDerivWithinAt
    (s := Icc 0 (T : ℝ))).const_add (V 0)
  have hgr : g r = Real.cot ((V r.toNNReal - W r.toNNReal) / 2) := by
    simp only [g, G, hpu r hr.2]
  rw [← hgr]
  refine hF.congr (fun u hu => ?_) ?_
  · have hu' : u.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
    rw [hint _ hu', cotInt, Real.coe_toNNReal _ hu.1]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu.1] at hv
    simp only [g, G, hpu v (hv.2.trans hu.2)]
  · have hr' : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2
    rw [hint _ hr', cotInt, Real.coe_toNNReal _ hr.1]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hr.1] at hv
    simp only [g, G, hpu v (hv.2.trans hr.2)]

/-- **The force point keeps its preimage.** If the force coordinate satisfies
`V t = V 0 + cotInt (V - W) t` on `[0, T]` and the gap stays in `[α, 2π - α]`, then the inverse
map at the circle point `cis (V T)` is `cis (V 0)`. -/
theorem inv_force {V : Angle} (hV : Continuous V) (hW : Continuous W) {α : ℝ} (hα : 0 < α)
    (hαπ : α < π) (hband : ∀ t ≤ T, V t - W t ∈ Icc α (2 * π - α))
    (hint : ∀ t ≤ T, V t = V 0 + cotInt (fun s => V s - W s) t) :
    radialInv W T (cis (V T)) = cis (V 0) := by
  have hd := deriv_of_int hV hW hα (by linarith) hband hint
  have hWr : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  obtain ⟨-, h⟩ := inv_circle (θ := fun r : ℝ => V r.toNNReal) hWr.continuousOn hd hα hαπ
    fun r hr => by
      have hr' : r.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2
      exact hband _ hr'
  simpa only [Real.toNNReal_coe, Real.toNNReal_zero] using h

end IGBlueprint.Lib.N20_1J
