import IGBlueprint.Lib.N21_1PairTelescope

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- The weighted cost is uniformly comparable to the sum of coordinate
differences times the inverse power of the mean width. -/
theorem weighted_cost_bounds {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (w : Wts r l)
    {S u Lx Ly Lz : ℝ} (hS : 0 < S) (hu : u ∈ Icc 0 1)
    (hx : 0 ≤ Lx) (hy : 0 ≤ Ly) (hz : 0 ≤ Lz) :
    min w.mw w.η * (S^(-w.α))*(Lx+Ly+Lz) ≤ w.D S u Lx Ly Lz ∧
      w.D S u Lx Ly Lz ≤ max w.Mw w.η*(S^(-w.α))*(Lx+Ly+Lz) := by
  have hpow : 0 ≤ S^(-w.α) := Real.rpow_nonneg hS.le _
  have hfx := mul_le_mul_of_nonneg_right ((min_le_left w.mw w.η).trans (w.mw_le_f hu)) hx
  have hgy := mul_le_mul_of_nonneg_right ((min_le_left w.mw w.η).trans (w.mw_le_g hu)) hy
  have hz' := mul_le_mul_of_nonneg_right (min_le_right w.mw w.η) hz
  have hL₁ : min w.mw w.η*(Lx+Ly+Lz) ≤ w.Lw u Lx Ly Lz := by
    unfold Wts.Lw
    nlinarith
  have hf' := mul_le_mul_of_nonneg_right ((w.f_le_Mw hr hl hu).trans (le_max_left w.Mw w.η)) hx
  have hg' := mul_le_mul_of_nonneg_right ((w.g_le_Mw hl hu).trans (le_max_left w.Mw w.η)) hy
  have hz'' := mul_le_mul_of_nonneg_right (le_max_right w.Mw w.η) hz
  have hL₂ : w.Lw u Lx Ly Lz ≤ max w.Mw w.η*(Lx+Ly+Lz) := by
    unfold Wts.Lw
    nlinarith
  constructor
  · rw [Wts.D,show min w.mw w.η*S^(-w.α)*(Lx+Ly+Lz) =
      S^(-w.α)*(min w.mw w.η*(Lx+Ly+Lz)) by ring]
    exact mul_le_mul_of_nonneg_left hL₁ hpow
  · rw [Wts.D,show max w.Mw w.η*S^(-w.α)*(Lx+Ly+Lz) =
      S^(-w.α)*(max w.Mw w.η*(Lx+Ly+Lz)) by ring]
    exact mul_le_mul_of_nonneg_left hL₂ hpow

/-- When both states remain in a small-width localization, ordinary
coordinate distances are bounded by the weighted comparison cost with a
fixed constant independent of the width. -/
theorem local_distance_le_cost {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (w : Wts r l)
    {x₁ x₂ y₁ y₂ W₁ W₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hS : 0 < pS x₁ x₂ y₁ y₂) (hS₁ : pS x₁ x₂ y₁ y₂ ≤ 1) :
    |x₁-x₂|+|y₁-y₂|+|W₁-W₂| ≤
      (min w.mw w.η)⁻¹*w.D (pS x₁ x₂ y₁ y₂) (((x₁+x₂)/2)/pS x₁ x₂ y₁ y₂)
        |x₁-x₂| |y₁-y₂| |W₁-W₂| := by
  let S := pS x₁ x₂ y₁ y₂
  have hu : ((x₁+x₂)/2)/S ∈ Icc 0 1 := by
    refine ⟨div_nonneg (by positivity) hS.le,(div_le_one hS).2 ?_⟩
    dsimp [S,pS]
    linarith
  have hα : 0 < w.α := by linarith [w.hc,w.hcα]
  have hpow : 1 ≤ S^(-w.α) := by
    rw [← Real.one_rpow (-w.α)]
    exact Real.rpow_le_rpow_of_nonpos hS hS₁ (neg_nonpos.2 hα.le)
  have hmin : 0 < min w.mw w.η := lt_min (w.mw_pos hr hl) w.hη
  have hsum : 0 ≤ |x₁-x₂|+|y₁-y₂|+|W₁-W₂| := by positivity
  have h := (weighted_cost_bounds hl hr w hS hu (abs_nonneg (x₁-x₂)) (abs_nonneg (y₁-y₂)) (abs_nonneg (W₁-W₂))).1
  have hh : min w.mw w.η*(|x₁-x₂|+|y₁-y₂|+|W₁-W₂|) ≤
      min w.mw w.η*S^(-w.α)*(|x₁-x₂|+|y₁-y₂|+|W₁-W₂|) := by
    have hm := mul_le_mul_of_nonneg_left hpow hmin.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hm hsum
  have hi := mul_le_mul_of_nonneg_left (hh.trans h) (inv_nonneg.2 hmin.le)
  rw [← mul_assoc,inv_mul_cancel₀ hmin.ne',one_mul] at hi
  exact hi

/-- The cost between adjacent initial states in the equal subdivision of a
straight segment has the midpoint-width bound used by the expectation
telescope. -/
theorem initial_subdivision_cost {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (w : Wts r l)
    {x₀ x₁ y₀ y₁ W₀ W₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁)
    (hs₀ : 0 < x₀+y₀) (hs₁ : 0 < x₁+y₁) {N j : ℕ} (hj : j < N) :
    let v (k : ℕ) (a b : ℝ) := (1-(k:ℝ)/N)*a+(k:ℝ)/N*b
    let x := v j x₀ x₁
    let x' := v (j+1) x₀ x₁
    let y := v j y₀ y₁
    let y' := v (j+1) y₀ y₁
    let S := pS x x' y y'
    let θ := ((j:ℝ)+1/2)/N
    w.D S (((x+x')/2)/S) |x-x'| |y-y'| |v j W₀ W₁-v (j+1) W₀ W₁| ≤
      (max w.Mw w.η*(|x₀-x₁|+|y₀-y₁|+|W₀-W₁|))*
      ((1/(N:ℝ))*(((1-θ)*(x₀+y₀)+θ*(x₁+y₁))^(-w.α))) := by
  dsimp only
  let v (k : ℕ) (a b : ℝ) := (1-(k:ℝ)/N)*a+(k:ℝ)/N*b
  let x := v j x₀ x₁
  let x' := v (j+1) x₀ x₁
  let y := v j y₀ y₁
  let y' := v (j+1) y₀ y₁
  let S := pS x x' y y'
  let θ := ((j:ℝ)+1/2)/N
  have hN : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hθ : 0 < θ ∧ θ < 1 := by
    dsimp [θ]
    have hJ : (j:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hj
    exact ⟨by positivity,(div_lt_one hN).2 (by linarith)⟩
  have hSe : S = (1-θ)*(x₀+y₀)+θ*(x₁+y₁) := by
    dsimp [S,pS,θ,x,x',y,y',v]
    push_cast
    ring
  have hS : 0 < S := by
    rw [hSe]
    exact add_pos (mul_pos (sub_pos.2 hθ.2) hs₀) (mul_pos hθ.1 hs₁)
  have hv (k : ℕ) (hk : k ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ v k a b := by
    unfold v
    exact add_nonneg (mul_nonneg (sub_nonneg.2 ((div_le_one hN).2 (Nat.cast_le.2 hk))) ha)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN.le) hb)
  have hu : ((x+x')/2)/S ∈ Icc 0 1 := by
    have hx := hv j hj.le hx₀ hx₁
    have hx' := hv (j+1) (Nat.succ_le_of_lt hj) hx₀ hx₁
    have hy := hv j hj.le hy₀ hy₁
    have hy' := hv (j+1) (Nat.succ_le_of_lt hj) hy₀ hy₁
    refine ⟨div_nonneg (by dsimp [x,x']; positivity) hS.le,(div_le_one hS).2 ?_⟩
    dsimp [S,pS,y,y']
    linarith
  have he (a b : ℝ) : |v j a b-v (j+1) a b| = (1/(N:ℝ))*|a-b| := by
    rw [show v j a b-v (j+1) a b = (1/(N:ℝ))*(a-b) by dsimp [v]; push_cast; ring,
      abs_mul,abs_of_nonneg (one_div_nonneg.2 hN.le)]
  change w.D S (((x+x')/2)/S) |x-x'| |y-y'| |v j W₀ W₁-v (j+1) W₀ W₁| ≤ _
  refine (weighted_cost_bounds hl hr w hS hu (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)).2.trans_eq ?_
  dsimp only [x,x',y,y']
  rw [he,he,he,hSe]
  change _ = (max w.Mw w.η*(|x₀-x₁|+|y₀-y₁|+|W₀-W₁|))*
    ((1/(N:ℝ))*(((1-θ)*(x₀+y₀)+θ*(x₁+y₁))^(-w.α)))
  ring

end IGBlueprint.Lib.N21_1Pair
