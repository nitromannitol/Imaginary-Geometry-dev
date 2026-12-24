import IGBlueprint.Lib.N49_5FinSiz

/-!
# Node 49.5: divided differences of the comparison map

`dd_near`: off the target, the divided differences of `mv u v` in the coordinate of the half-plane are uniformly close to one for `v` near `u`.
In the logarithmic coordinate `T` the map is `T ↦ T + φ T`, `φ = log ∘ rat ∘ exp`, and the coordinate of the half-plane is `-i / T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_ne up_inj ex_up)
open IGBlueprint.Lib.N59_2Fin (ex)
open IGBlueprint.Lib.N60_2Fin (up_zero up_closure)

variable {u v : ℂ} {η : ℝ}

def ph (u v T : ℂ) : ℂ := Complex.log (rat u v (Complex.exp T))

/-- The logarithmic coordinates of `Reg η`. -/
def Lr (η : ℝ) : Set ℂ := {T | Real.log η ≤ T.re} ∩ {T | T.re ≤ 0}

theorem lr_conv : Convex ℝ (Lr η) := (convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)

theorem lr_norm (hη : 0 < η) {T : ℂ} (hT : T ∈ Lr η) : η ≤ ‖Complex.exp T‖ ∧ ‖Complex.exp T‖ ≤ 1 := by
  rw [Complex.norm_exp]
  exact ⟨(Real.log_le_iff_le_exp hη).1 hT.1, Real.exp_le_one_iff.2 hT.2⟩

theorem lr_of (hη : 0 < η) {x : Sph} (hx : x ∈ Reg η) : lg x ∈ Lr η := by
  have h1 := hx.2.2
  have h2 := norm_ex_le hx.1 hx.2.1
  rw [← exp_lg, Complex.norm_exp] at h1 h2
  exact ⟨(Real.log_le_iff_le_exp hη).2 h1, Real.exp_le_one_iff.1 h2⟩

theorem zero_lr (hη : 0 < η) (h1 : η ≤ 1) : (0 : ℂ) ∈ Lr η := ⟨by simpa using Real.log_nonpos hη.le h1, by simp⟩

/-- The derivative of the correction is small. -/
theorem ph_deriv (hu : u ∈ H) (hN : Near u v η) {T : ℂ} (hT : T ∈ Lr η) :
    ∃ d, HasDerivAt (ph u v) d T ∧ ‖d‖ ≤ 6 / (η * (-u⁻¹).im) * ‖(-u⁻¹) - (-v⁻¹)‖ := by
  have hη := hN.1
  obtain ⟨e1, e2⟩ := lr_norm hη hT
  obtain ⟨h1, h2, h3⟩ := rat_slit hu e1 e2 hN
  have hi := dual_im hu
  set E := Complex.exp T with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  set p := -u⁻¹ with hp
  set q := -v⁻¹ with hq
  set δ := ‖p - q‖ with hδ
  have hδ' : δ ≤ η * p.im / 8 := hN.2.2
  have hδ1 : δ ≤ p.im / 8 := by have := hN.2.1; nlinarith
  set N : ℂ := (q - star p) + (p - q) / E with hNd
  set D : ℂ := (p - star q) - (star p - star q) * E with hDd
  have hrat : rat u v E = N / D := rfl
  have hs : ‖star p - star q‖ = δ := by rw [← star_sub, norm_star]
  have hD : p.im ≤ ‖D‖ := by
    have g1 : ‖p - star q‖ ≥ 2 * p.im - δ := by
      have : p - star q = (p - star p) + (star p - star q) := by ring
      have g2 : ‖p - star p‖ = 2 * p.im := by
        rw [star_im, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hi.le]; simp
      rw [this]
      have := norm_sub_norm_le (p - star p) (-(star p - star q))
      rw [norm_neg, sub_neg_eq_add, g2, hs] at this
      linarith
    have g3 : ‖(star p - star q) * E‖ ≤ δ := by rw [norm_mul, hs]; exact mul_le_of_le_one_right (norm_nonneg _) e2
    have := norm_sub_norm_le (p - star q) ((star p - star q) * E)
    linarith
  have hD0 : D ≠ 0 := norm_pos_iff.1 (hi.trans_le hD)
  have hdE : HasDerivAt (fun T => Complex.exp T) E T := Complex.hasDerivAt_exp T
  have hdN : HasDerivAt (fun T => (q - star p) + (p - q) / Complex.exp T) (-(p - q) / E) T := by
    have := ((hasDerivAt_const T (p - q)).div hdE hE0).const_add (q - star p)
    refine this.congr_deriv ?_
    rw [zero_mul, zero_sub, ← hE]; field_simp
  have hdD : HasDerivAt (fun T => (p - star q) - (star p - star q) * Complex.exp T) (-((star p - star q) * E)) T :=
    (hdE.const_mul (star p - star q)).const_sub (p - star q)
  have hdr := hdN.div hdD hD0
  have hdl := hdr.clog h1
  refine ⟨_, hdl, ?_⟩
  set M := rat u v E with hM
  have hM0 : M ≠ 0 := Complex.slitPlane_ne_zero h1
  have hND : N = M * D := by rw [hrat]; field_simp
  have e3 : ((-(p - q) / E) * D - N * -((star p - star q) * E)) / D ^ 2 / (N / D) = (-(p - q) / E) / D / M + (star p - star q) * E / D := by
    rw [hND]; field_simp; ring
  have key : ‖(-(p - q) / E) / D / M + (star p - star q) * E / D‖ ≤ 6 / (η * p.im) * δ := by
    have a1 : ‖(-(p - q) / E) / D / M‖ ≤ δ / η / p.im / (5 / 8) := by
      rw [norm_div, norm_div, norm_div, norm_neg]
      gcongr
    have a2 : ‖(star p - star q) * E / D‖ ≤ δ / p.im := by
      rw [norm_div, norm_mul, hs]
      refine div_le_div₀ (norm_nonneg _) (mul_le_of_le_one_right (norm_nonneg _) e2) hi hD
    have a3 : δ / p.im ≤ δ / η / p.im := by
      refine div_le_div_of_nonneg_right ?_ hi.le
      rw [le_div_iff₀ hη]; exact mul_le_of_le_one_right (norm_nonneg _) hN.2.1
    refine (norm_add_le _ _).trans ((add_le_add a1 (a2.trans a3)).trans ?_)
    have a4 : 0 ≤ δ / η / p.im := by positivity
    have a5 : 6 / (η * p.im) * δ = 6 * (δ / η / p.im) := by field_simp
    rw [a5]; linarith
  rw [← e3] at key
  exact key

/-- The correction is Lipschitz with a small constant. -/
theorem ph_lip (hu : u ∈ H) (hv : v ∈ H) (hN : Near u v η) {S T : ℂ} (hS : S ∈ Lr η) (hT : T ∈ Lr η) :
    ‖ph u v T - ph u v S‖ ≤ 6 / (η * (-u⁻¹).im) * ‖(-u⁻¹) - (-v⁻¹)‖ * ‖T - S‖ ∧ ph u v 0 = 0 := by
  constructor
  · choose! d hd hd' using fun T (hT : T ∈ Lr η) => ph_deriv hu hN hT
    exact lr_conv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x hx => (hd x hx).hasDerivWithinAt) hd' hS hT
  · have h := rat_mul hu hv (q := pole) N17_2Chart.pole_mem (by rw [N62_7Fin.bb_pole]; exact one_ne_zero)
    rw [N62_7Fin.bb_pole, N62_7Fin.bb_pole, mul_one] at h
    unfold ph; rw [Complex.exp_zero, h, Complex.log_one]

theorem value_up {T : ℂ} (hT : T ≠ 0) : value (up T) = -Complex.I / T := by
  unfold up
  rw [N59_2Fin.exchange_of_ne (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hT), N59_2Fin.value_pt, mul_inv, inv_neg, Complex.inv_I]
  field_simp

theorem dd_alg {p a b : ℂ} {k : ℝ} (hk : k ≤ 1 / 4) (h1 : ‖p - 1‖ ≤ k) (h2 : ‖a - 1‖ ≤ k) (h3 : ‖b - 1‖ ≤ k) : a ≠ 0 ∧ b ≠ 0 ∧ ‖p / (a * b) - 1‖ ≤ 6 * k := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans h1
  have l : ∀ {a : ℂ}, ‖a - 1‖ ≤ k → 3 / 4 ≤ ‖a‖ := fun {a} h => by
    have := norm_sub_norm_le (1 : ℂ) (1 - a)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
  have la := l h2
  have lb := l h3
  have ha : a ≠ 0 := norm_pos_iff.1 (by linarith)
  have hb : b ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨ha, hb, ?_⟩
  have e : p / (a * b) - 1 = ((p - 1) - (a - 1) - (b - 1) - (a - 1) * (b - 1)) / (a * b) := by field_simp; ring
  rw [e, norm_div, norm_mul]
  have hn : ‖(p - 1) - (a - 1) - (b - 1) - (a - 1) * (b - 1)‖ ≤ k + k + k + k * k := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) ?_)
    rw [norm_mul]; exact mul_le_mul h2 h3 (norm_nonneg _) hk0
  rw [div_le_iff₀ (by positivity)]
  have hab : 9 / 16 ≤ ‖a‖ * ‖b‖ := by nlinarith
  nlinarith

/-- **Divided differences are close to one.** -/
theorem dd_near {v : ℕ → ℂ} (hu : u ∈ H) (hvH : ∀ n, v n ∈ H) (hv : Tendsto v atTop (𝓝 u)) (hη : 0 < η) (h1 : η ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ x ∈ Reg η, x ≠ pole → mv u (v n) x ≠ pole ∧ ‖value x‖ / 2 ≤ ‖value (mv u (v n) x)‖) ∧
      ∀ x ∈ Reg η, ∀ y ∈ Reg η, x ≠ pole → y ≠ pole → x ≠ y →
        ‖(value (mv u (v n) y) - value (mv u (v n) x)) / (value y - value x) - 1‖ ≤ ε := by
  have hi := dual_im hu
  have h2 := inv_tendsto hu hv
  have h3 : Tendsto (fun n => 6 / (η * (-u⁻¹).im) * ‖(-u⁻¹) - (-(v n)⁻¹)‖) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := -u⁻¹)).sub h2
    rw [sub_self] at this
    simpa using this.norm.const_mul (6 / (η * (-u⁻¹).im))
  filter_upwards [near_ev hu hv hη h1, h3.eventually (gt_mem_nhds (show 0 < min (1 / 4) (ε / 6) by positivity))] with n ⟨hN, _⟩ hn
  set k := 6 / (η * (-u⁻¹).im) * ‖(-u⁻¹) - (-(v n)⁻¹)‖ with hk
  have k1 : k ≤ 1 / 4 := hn.le.trans (min_le_left _ _)
  have k2 : 6 * k ≤ ε := by have := hn.le.trans (min_le_right (1 / 4) (ε / 6)); linarith
  have hlip := fun {S T : ℂ} hS hT => ph_lip hu (hvH n) hN (S := S) (T := T) hS hT
  have h0 := zero_lr hη h1
  -- one point
  have one : ∀ x ∈ Reg η, x ≠ pole → lg x ≠ 0 ∧ mv u (v n) x = up (lg x + ph u (v n) (lg x)) ∧ ‖(lg x + ph u (v n) (lg x)) / lg x - 1‖ ≤ k := fun x hx hp => by
    have g1 : lg x ≠ 0 := fun e => hp (by rw [← up_lg hx.2.1, e, up_zero])
    refine ⟨g1, by rw [mv_def hx.2.1]; rfl, ?_⟩
    have g2 := (hlip h0 (lr_of hη hx)).1
    rw [(hlip h0 h0).2, sub_zero, sub_zero] at g2
    have g3 : (lg x + ph u (v n) (lg x)) / lg x - 1 = ph u (v n) (lg x) / lg x := by field_simp; ring
    rw [g3, norm_div, div_le_iff₀ (norm_pos_iff.2 g1)]; exact g2
  have nz : ∀ x ∈ Reg η, x ≠ pole → lg x + ph u (v n) (lg x) ≠ 0 := fun x hx hp e => by
    obtain ⟨g1, -, g3⟩ := one x hx hp
    rw [e, zero_div, zero_sub, norm_neg, norm_one] at g3; linarith
  refine ⟨fun x hx hp => ?_, fun x hx y hy hxp hyp hxy => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := one x hx hp
    have g4 := nz x hx hp
    refine ⟨fun e => g4 (up_inj (by rw [← g2, e, up_zero])), ?_⟩
    rw [g2, value_up g4]
    conv_lhs => rw [← up_lg hx.2.1, value_up g1]
    rw [norm_div, norm_div, norm_neg, Complex.norm_I]
    have g5 : ‖lg x + ph u (v n) (lg x)‖ ≤ 2 * ‖lg x‖ := by
      have := norm_sub_norm_le ((lg x + ph u (v n) (lg x)) / lg x) 1
      rw [norm_one, norm_div] at this
      have g6 : ‖lg x + ph u (v n) (lg x)‖ / ‖lg x‖ ≤ 2 := by linarith
      rwa [div_le_iff₀ (norm_pos_iff.2 g1)] at g6
    rw [div_div, mul_comm]
    exact one_div_le_one_div_of_le (norm_pos_iff.2 g4) g5
  · obtain ⟨a1, a2, a3⟩ := one x hx hxp
    obtain ⟨b1, b2, b3⟩ := one y hy hyp
    have a4 := nz x hx hxp
    have b4 := nz y hy hyp
    have hne : lg y - lg x ≠ 0 := fun e => hxy (by rw [← up_lg hx.2.1, ← up_lg hy.2.1, sub_eq_zero.1 e])
    have g2 := (hlip (lr_of hη hx) (lr_of hη hy)).1
    have g3 : ‖((lg y + ph u (v n) (lg y)) - (lg x + ph u (v n) (lg x))) / (lg y - lg x) - 1‖ ≤ k := by
      have e : ((lg y + ph u (v n) (lg y)) - (lg x + ph u (v n) (lg x))) / (lg y - lg x) - 1 = (ph u (v n) (lg y) - ph u (v n) (lg x)) / (lg y - lg x) := by
        field_simp; ring
      rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]; exact g2
    obtain ⟨-, -, g4⟩ := dd_alg k1 g3 a3 b3
    refine le_trans (le_of_eq ?_) (g4.trans k2)
    congr 2
    have vx : value x = -Complex.I / lg x := by conv_lhs => rw [← up_lg hx.2.1, value_up a1]
    have vy : value y = -Complex.I / lg y := by conv_lhs => rw [← up_lg hy.2.1, value_up b1]
    rw [a2, b2, value_up a4, value_up b4, vx, vy]
    generalize lg x + ph u (v n) (lg x) = P at a4
    generalize lg y + ph u (v n) (lg y) = Q at b4
    have hI := Complex.I_ne_zero
    have hne' : lg x - lg y ≠ 0 := fun e => hne (by rw [← neg_sub, e, neg_zero])
    have e1 : -Complex.I / Q - -Complex.I / P = -Complex.I * (P - Q) / (P * Q) := by field_simp; ring
    have e2 : -Complex.I / lg y - -Complex.I / lg x = -Complex.I * (lg x - lg y) / (lg x * lg y) := by field_simp; ring
    rw [e1, e2]
    field_simp
    ring

end IGBlueprint.Lib.N49_5Fin
