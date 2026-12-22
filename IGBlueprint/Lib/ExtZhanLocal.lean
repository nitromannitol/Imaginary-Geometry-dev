import IGBlueprint.Lib.ExtZhanAlgTwo
import IGBlueprint.Lib.ExtZhanFun

/-! # The reflected generator of `f` is small near the diagonal -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {ι : Type} [Fintype ι] {κ : ℝ}

theorem vf_vf {g : (ι → ℝ) → ℝ} {y : ι → ℝ} (hy : ∀ i, 0 < y i) (hg : ContDiffAt ℝ 2 g y) (k l : ℤ) :
    vf k (vf l g) y = fderiv ℝ (fderiv ℝ g) y (pw k y) (pw l y) + fderiv ℝ g y (dpw l y (pw k y)) := by
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hd.clm_apply (hasFDerivAt_pw l hy)
  have h2 : fderiv ℝ (vf l g) y = _ := h1.fderiv
  rw [vf, h2]; simp [add_comm]

theorem pi_norm_le {v : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |v i| ≤ r) : ‖v‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 h

theorem lamS_bound {m : ι → ι → ℝ} {y : ι → ℝ} {d : ℝ} (h : ∀ i j, |y i - y j| ≤ d) :
    |lamS m y| ≤ 2 * wt m * d ^ 2 := by
  have h1 : ∀ i j, |m i j * (2 * (y i - y j) ^ 2)| ≤ |m i j| * (2 * d ^ 2) := fun i j => by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (y i - y j) ^ 2)]
    have : (y i - y j) ^ 2 ≤ d ^ 2 := sq_le_sq' (abs_le.1 (h i j)).1 (abs_le.1 (h i j)).2
    gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 i j)).trans (le_of_eq ?_))
  unfold wt
  simp only [← Finset.sum_mul]; ring

theorem lamR_bound {m : ι → ι → ℝ} {y : ι → ℝ} {c d : ℝ} (hc : 0 < c) (hy : ∀ i, c ≤ y i)
    (h : ∀ i j, |y i - y j| ≤ d) : c ^ 4 * |lamR m y| ≤ 2 * wt m * d ^ 2 := by
  have h2 : ∀ i j, |1 / y i - 1 / y j| ≤ d / c ^ 2 := fun i j => by
    have hi := hc.trans_le (hy i); have hj := hc.trans_le (hy j)
    have e : 1 / y i - 1 / y j = (y j - y i) / (y i * y j) := by field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hi hj)]
    exact div_le_div₀ ((abs_nonneg _).trans (h j i)) (h j i) (by positivity) (by
      rw [sq]; exact mul_le_mul (hy i) (hy j) hc.le hi.le)
  have h3 := lamS_bound (m := m) (y := fun i => 1 / y i) h2
  have e : lamS m (fun i => 1 / y i) = lamR m y := rfl
  rw [e] at h3
  calc c ^ 4 * |lamR m y| ≤ c ^ 4 * (2 * wt m * (d / c ^ 2) ^ 2) := by gcongr
    _ = _ := by field_simp

/-- The powers of the displacement from `c`. -/
def dl (c : ℝ) (k : ℕ) (x : ι → ℝ) : ι → ℝ := fun i => (x i - c) ^ k

/-- The remainder vector. -/
def dr (c : ℝ) (x : ι → ℝ) : ι → ℝ := fun i => (x i - c) ^ 3 / x i

/-- The reflected generator in terms of displacements. -/
theorem Lop_id {a b : ι} {f : (ι → ℝ) → ℝ} {m : ι → ι → ℝ} {x : ι → ℝ} (hx : x ∈ Cfg a b)
    (hf : ContDiffOn ℝ (3 : ℕ) f (Cfg a b)) (hgen : gen κ f x = lamR m x * f x)
    (h0 : ∀ y ∈ Cfg a b, vf 1 f y = 0) (c : ℝ) (D : (ι → ℝ) →L[ℝ] ℝ) (hD : D = fderiv ℝ f x)
    (D2 : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (hD2 : D2 = fderiv ℝ (fderiv ℝ f) x)
    (e δ δ2 δ3 ρ : ι → ℝ) (he : e = fun _ => 1) (hδ : δ = fun i => x i - c) (hδ2 : δ2 = dl c 2 x)
    (hδ3 : δ3 = dl c 3 x) (hρ : ρ = dr c x) :
    Lop κ m f x = κ / 2 * (-4 * c * D δ2 - 4 * c ^ 2 * D δ + D2 δ2 δ2 - 2 * c ^ 2 * D2 e δ2) +
      κ * (2 * c ^ 2 * D δ + 3 * c * D δ2 + D δ3) - 2 * (-2 * c ^ 2 * D δ + c * D δ2 - c * D ρ) -
      2 * (2 * c ^ 2 * D δ + 3 * c * D δ2 + D δ3) + c ^ 4 * lamR m x * f x - lamS m x * f x := by
  have hp := Cfg.pos hx
  have hU := isOpen_Cfg a b
  have hfx : ContDiffAt ℝ 2 f x := (hf.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)
  -- relations
  have hs : IsSymmSndFDerivAt ℝ f x := hfx.isSymmSndFDerivAt (by simp)
  have hpw1 : ∀ z : ι → ℝ, pw 1 z = z := fun z => by funext i; simp [pw]
  have hs' : ∀ v w, D2 v w = D2 w v := fun v w => by rw [hD2]; exact hs.eq v w
  have r1 : D x = 0 := by have := h0 x hx; rwa [vf, hpw1, ← hD] at this
  have r2 : ∀ w, D2 w x = -D w := fun w => by
    have hd : HasFDerivAt (fderiv ℝ f) D2 x := by
      rw [hD2]
      exact ((hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h1 := hd.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
    have h2 : HasFDerivAt (fun z => fderiv ℝ f z (id z)) (0 : (ι → ℝ) →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with z hz
      have := h0 z hz; rwa [vf, hpw1] at this
    have h3 := congrArg (fun L => L w) (h1.unique h2)
    simp [← hD] at h3
    linarith
  have r3 : c * D e = -D δ := by
    have : x = c • e + δ := by funext i; simp [he, hδ]
    have h1 := r1
    rw [this, map_add, map_smul, smul_eq_mul] at h1; linarith
  have p0 : pw 0 x = e := by funext i; simp [pw, he]
  have p2 : pw 2 x = (2 * c) • x + (δ2 - c ^ 2 • e) := by
    funext i; simp [pw, he, hδ2, dl]; norm_cast; ring
  have p3 : pw 3 x = c ^ 3 • e + (3 * c ^ 2) • δ + (3 * c) • δ2 + δ3 := by
    funext i; simp [pw, he, hδ, hδ2, hδ3, dl]; norm_cast; ring
  have pm : c ^ 4 • pw (-1) x = c ^ 3 • e - c ^ 2 • δ + c • δ2 - c • ρ := by
    funext i
    have := (hp i).ne'
    simp [pw, he, hδ, hδ2, hρ, dl, dr]
    field_simp; ring
  have q2 : dpw 2 x (pw 2 x) = (2 : ℝ) • pw 3 x := by
    funext i
    simp [dpw, pw]; norm_cast; ring
  have E1 : D2 (pw 2 x) (pw 2 x) = -4 * c * (D δ2 - c ^ 2 * D e) + D2 δ2 δ2 - 2 * c ^ 2 * D2 e δ2 +
      c ^ 4 * D2 e e := by
    have s1 : ∀ w, D2 x w = -D w := fun w => by rw [hs' x w]; exact r2 w
    have s2 : D2 δ2 e = D2 e δ2 := hs' _ _
    rw [p2]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, s1, r2, r1, s2]
    ring
  have E2 : κ / 2 * D2 e e = lamR m x * f x - 2 * D (pw (-1) x) := by
    have h1 := hgen
    rw [gen_eq_vf hfx, vf_vf hp hfx, p0, ← hD, ← hD2] at h1
    have h2 : dpw 0 x e = 0 := by funext i; simp [dpw]
    rw [h2, map_zero, add_zero] at h1
    simp only [vf, ← hD] at h1
    linarith
  have E3 : c ^ 4 * D (pw (-1) x) = -2 * c ^ 2 * D δ + c * D δ2 - c * D ρ := by
    have h1 := congrArg D pm
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at h1
    rw [h1]; linear_combination c ^ 2 * r3
  have E4 : D (pw 3 x) = 2 * c ^ 2 * D δ + 3 * c * D δ2 + D δ3 := by
    rw [p3]; simp only [map_add, map_smul, smul_eq_mul]; linear_combination c ^ 2 * r3
  rw [Lop, vf_vf hp hfx, q2, map_smul, smul_eq_mul, ← hD, ← hD2, E1]
  simp only [vf]
  rw [← hD, E4]
  linear_combination c ^ 4 * E2 - 2 * E3 + 2 * κ * c ^ 2 * r3

/-- The arithmetic of the final estimate. -/
theorem Lop_arith {κ B G c z1 z2 z3 z4 z5 z6 z7 z8 : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (g1 : |c ^ 2 * z1| ≤ B) (g2 : |c * z2| ≤ B) (g3 : |z3| ≤ B) (g4 : |c * z4| ≤ B) (g5 : |z5| ≤ B)
    (g6 : |c ^ 2 * z6| ≤ B) (g7 : |z7| ≤ G) (g8 : |z8| ≤ G) :
    |κ / 2 * (-4 * c * z2 - 4 * c ^ 2 * z1 + z5 - 2 * c ^ 2 * z6) +
      κ * (2 * c ^ 2 * z1 + 3 * c * z2 + z3) - 2 * (-2 * c ^ 2 * z1 + c * z2 - c * z4) -
      2 * (2 * c ^ 2 * z1 + 3 * c * z2 + z3) + z7 - z8| ≤ (10 * κ + 20) * B + 2 * G := by
  rw [abs_le] at g1 g2 g3 g4 g5 g6 g7 g8
  have k1 : ∀ {z : ℝ}, -B ≤ z ∧ z ≤ B → -(κ * B) ≤ κ * z ∧ κ * z ≤ κ * B := fun {z} hz =>
    ⟨by have := mul_le_mul_of_nonneg_left hz.1 hκ.le; linarith, mul_le_mul_of_nonneg_left hz.2 hκ.le⟩
  have hκB : 0 ≤ κ * B := by positivity
  obtain ⟨l1, l1'⟩ := k1 g1; obtain ⟨l2, l2'⟩ := k1 g2; obtain ⟨l3, l3'⟩ := k1 g3
  obtain ⟨l5, l5'⟩ := k1 g5; obtain ⟨l6, l6'⟩ := k1 g6
  obtain ⟨g1, g1'⟩ := g1; obtain ⟨g2, g2'⟩ := g2; obtain ⟨g3, g3'⟩ := g3; obtain ⟨g4, g4'⟩ := g4
  obtain ⟨g7, g7'⟩ := g7; obtain ⟨g8, g8'⟩ := g8
  rw [abs_le]
  constructor <;> linarith

/-- **Local bound of the reflected generator.** -/
theorem Lop_bound (hκ : 0 < κ) {a b : ι} {f : (ι → ℝ) → ℝ} {m : ι → ι → ℝ} {x : ι → ℝ} (hx : x ∈ Cfg a b)
    (hf : ContDiffOn ℝ (3 : ℕ) f (Cfg a b)) (hgen : gen κ f x = lamR m x * f x)
    (h0 : ∀ y ∈ Cfg a b, vf 1 f y = 0) (hf1 : |f x| ≤ 1) {A : ℝ}
    (hA1 : (x b - x a) ^ 1 * ‖iteratedFDeriv ℝ 1 f x‖ ≤ A)
    (hA2 : (x b - x a) ^ 2 * ‖iteratedFDeriv ℝ 2 f x‖ ≤ A) :
    |Lop κ m f x| ≤ (10 * κ + 20) * A * x b ^ 2 + 4 * wt m * (x b - x a) ^ 2 := by
  have hp := Cfg.pos hx
  have hU := isOpen_Cfg a b
  have hfx : ContDiffAt ℝ 2 f x := (hf.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)
  set D := fderiv ℝ f x with hD
  set D2 := fderiv ℝ (fderiv ℝ f) x with hD2
  set c := x a with hc
  set v := x b with hv
  set d := v - c with hd
  have hc0 : 0 < c := hx.1
  have hd0 : 0 < d := sub_pos.2 hx.2.1
  have hv0 : 0 < v := hp b
  have hcv : c ≤ v := hx.2.1.le
  have hdv : d ≤ v := by rw [hd]; linarith
  rw [pow_one, norm_iteratedFDeriv_one] at hA1
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hA2
  norm_num at hA2
  have hA : 0 ≤ A := le_trans (by positivity) hA1
  have hwt := wt_nonneg m
  -- vectors
  let e : ι → ℝ := fun _ => 1
  let δ : ι → ℝ := fun i => x i - c
  let δ2 : ι → ℝ := dl c 2 x
  let δ3 : ι → ℝ := dl c 3 x
  let ρ : ι → ℝ := dr c x
  have hδ : ∀ i, 0 ≤ x i - c ∧ x i - c ≤ d := fun i => by
    obtain ⟨h1, h2⟩ := Cfg.le hx i; exact ⟨by linarith, by linarith⟩
  have n0 : ‖e‖ ≤ 1 := pi_norm_le zero_le_one fun i => by simp [e]
  have n1 : ‖δ‖ ≤ d := pi_norm_le hd0.le fun i => by
    rw [abs_of_nonneg (hδ i).1]; exact (hδ i).2
  have n2 : ‖δ2‖ ≤ d ^ 2 := pi_norm_le (by positivity) fun i => by
    simp only [δ2, dl]; rw [abs_of_nonneg (pow_nonneg (hδ i).1 _)]; exact pow_le_pow_left₀ (hδ i).1 (hδ i).2 _
  have n3 : ‖δ3‖ ≤ d ^ 3 := pi_norm_le (by positivity) fun i => by
    simp only [δ3, dl]; rw [abs_of_nonneg (pow_nonneg (hδ i).1 _)]; exact pow_le_pow_left₀ (hδ i).1 (hδ i).2 _
  have n4 : ‖ρ‖ ≤ d ^ 2 := pi_norm_le (by positivity) fun i => by
    have h1 := (hδ i).1
    simp only [ρ, dr]
    rw [abs_of_nonneg (div_nonneg (pow_nonneg h1 _) (hp i).le), div_le_iff₀ (hp i), pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ h1 (hδ i).2 _) (by linarith) h1 (by positivity)
  -- first order bounds
  have hDn : ∀ {w : ι → ℝ} {r : ℝ}, ‖w‖ ≤ d * r → 0 ≤ r → |D w| ≤ A * r := fun {w r} hw hr => by
    calc |D w| ≤ ‖D‖ * ‖w‖ := D.le_opNorm w
      _ ≤ ‖D‖ * (d * r) := by gcongr
      _ = d * ‖D‖ * r := by ring
      _ ≤ A * r := by gcongr
  have b1 : |D δ| ≤ A * 1 := hDn (by simpa using n1) zero_le_one
  have b2 : |D δ2| ≤ A * d := hDn (by simpa [sq] using n2) hd0.le
  have b3 : |D δ3| ≤ A * d ^ 2 := hDn (n3.trans (by rw [pow_succ']) ) (by positivity)
  have b4 : |D ρ| ≤ A * d := hDn (by simpa [sq] using n4) hd0.le
  have b5 : |D2 δ2 δ2| ≤ A * d ^ 2 := by
    calc |D2 δ2 δ2| ≤ ‖D2‖ * ‖δ2‖ * ‖δ2‖ := D2.le_opNorm₂ δ2 δ2
      _ ≤ ‖D2‖ * d ^ 2 * d ^ 2 := by gcongr
      _ = d ^ 2 * ‖D2‖ * d ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b6 : |D2 e δ2| ≤ A := by
    calc |D2 e δ2| ≤ ‖D2‖ * ‖e‖ * ‖δ2‖ := D2.le_opNorm₂ e δ2
      _ ≤ ‖D2‖ * 1 * d ^ 2 := by gcongr
      _ = d ^ 2 * ‖D2‖ := by ring
      _ ≤ _ := hA2
  -- final estimate
  have hv2 : ∀ {z g : ℝ}, |z| ≤ A * g → 0 ≤ g → ∀ {k : ℝ}, 0 ≤ k → k * g ≤ v ^ 2 → |k * z| ≤ A * v ^ 2 :=
    fun {z g} hz hg {k} hk hkg => by
      rw [abs_mul, abs_of_nonneg hk]
      calc k * |z| ≤ k * (A * g) := by gcongr
        _ = A * (k * g) := by ring
        _ ≤ _ := by gcongr
  have g1 : |c ^ 2 * D δ| ≤ A * v ^ 2 := hv2 b1 zero_le_one (by positivity) (by rw [mul_one]; gcongr)
  have g2 : |c * D δ2| ≤ A * v ^ 2 := hv2 b2 hd0.le hc0.le (by rw [sq]; gcongr)
  have g3 : |1 * D δ3| ≤ A * v ^ 2 := hv2 b3 (by positivity) zero_le_one (by rw [one_mul]; gcongr)
  have g4 : |c * D ρ| ≤ A * v ^ 2 := hv2 b4 hd0.le hc0.le (by rw [sq]; gcongr)
  have g5 : |1 * D2 δ2 δ2| ≤ A * v ^ 2 := hv2 b5 (by positivity) zero_le_one (by rw [one_mul]; gcongr)
  have g6 : |c ^ 2 * D2 e δ2| ≤ A * v ^ 2 := hv2 (by simpa using b6) zero_le_one (by positivity)
    (by rw [mul_one]; gcongr)
  have hdiff : ∀ i j, |x i - x j| ≤ d := fun i j => by
    have h1 := hδ i; have h2 := hδ j
    rw [abs_le]; constructor <;> linarith
  have g7 : |c ^ 4 * lamR m x * f x| ≤ 2 * wt m * d ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c ^ 4)]
    exact (mul_le_of_le_one_right (by positivity) hf1).trans
      (lamR_bound hc0 (fun i => (Cfg.le hx i).1) hdiff)
  have g8 : |lamS m x * f x| ≤ 2 * wt m * d ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf1).trans (lamS_bound hdiff)
  rw [Lop_id hx hf hgen h0 c D hD D2 hD2 e δ δ2 δ3 ρ rfl rfl rfl rfl rfl]
  rw [one_mul] at g3 g5
  refine (Lop_arith hκ (by positivity) g1 g2 g3 g4 g5 g6 g7 g8).trans (le_of_eq ?_)
  ring

end IGBlueprint.Lib.ExtZhan
