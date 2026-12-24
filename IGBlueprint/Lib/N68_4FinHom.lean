import IGBlueprint.Lib.N68_4FinCns
import IGBlueprint.Lib.N68_4FinPai

/-!
# Node 68.4: homotopy of two paths

`box_hom`: the winding of a pair of paths does not change along a homotopy during which the ends of one path stay off the other path.
`box_half`: the winding is zero if the differences along the four edges are in one half-plane. `jm m z` is the imaginary part of `z / m` for `‖m‖ = 1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

variable {P Q : ℝ → ℂ} {a b c d : ℝ}

/-- **Homotopy.** -/
theorem box_hom {F G : ℝ → ℝ → ℂ} (hab : a ≤ b) (hcd : c ≤ d) (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ Icc a b))
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ Icc c d))
    (p0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, F r a ≠ G r t) (p1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, F r b ≠ G r t)
    (q0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b, F r s ≠ G r c) (q1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b, F r s ≠ G r d) :
    box (F 0) a b (G 0) c d = box (F 1) a b (G 1) c d := by
  have ma := left_mem_Icc.2 hab
  have mb := right_mem_Icc.2 hab
  have mc := left_mem_Icc.2 hcd
  have md := right_mem_Icc.2 hcd
  have cF : ∀ x ∈ Icc a b, ContinuousOn (fun p : ℝ × ℝ => F p.1 x) (Icc 0 1 ×ˢ Icc c d) := fun x hx =>
    hF.comp (f := fun p : ℝ × ℝ => (p.1, x)) (by fun_prop) fun p hp => ⟨hp.1, hx⟩
  have cG : ∀ x ∈ Icc c d, ContinuousOn (fun p : ℝ × ℝ => G p.1 x) (Icc 0 1 ×ˢ Icc a b) := fun x hx =>
    hG.comp (f := fun p : ℝ × ℝ => (p.1, x)) (by fun_prop) fun p hp => ⟨hp.1, hx⟩
  have k1 := inc_square (G := fun p : ℝ × ℝ => F p.1 p.2 - G p.1 c) zero_le_one hab (hF.sub (cG c mc)) fun p hp => sub_ne_zero.2 (q0 _ hp.1 _ hp.2)
  have k2 := inc_square (G := fun p : ℝ × ℝ => F p.1 b - G p.1 p.2) zero_le_one hcd ((cF b mb).sub hG) fun p hp => sub_ne_zero.2 (p1 _ hp.1 _ hp.2)
  have k3 := inc_square (G := fun p : ℝ × ℝ => F p.1 p.2 - G p.1 d) zero_le_one hab (hF.sub (cG d md)) fun p hp => sub_ne_zero.2 (q1 _ hp.1 _ hp.2)
  have k4 := inc_square (G := fun p : ℝ × ℝ => F p.1 a - G p.1 p.2) zero_le_one hcd ((cF a ma).sub hG) fun p hp => sub_ne_zero.2 (p0 _ hp.1 _ hp.2)
  simp only [box]
  linear_combination k3 + k4 - k1 - k2

/-- The coordinate across the direction `m`. -/
def jm (m z : ℂ) : ℝ := (conj m * z).im

theorem jm_add (m z w : ℂ) : jm m (z + w) = jm m z + jm m w := by unfold jm; rw [mul_add, Complex.add_im]
theorem jm_sub (m z w : ℂ) : jm m (z - w) = jm m z - jm m w := by unfold jm; rw [mul_sub, Complex.sub_im]
theorem jm_smul (m : ℂ) (r : ℝ) (z : ℂ) : jm m (r * z) = r * jm m z := by
  unfold jm; rw [show conj m * ((r : ℂ) * z) = (r : ℂ) * (conj m * z) by ring, Complex.im_ofReal_mul]

theorem jm_self {m : ℂ} (hm : ‖m‖ = 1) (z : ℂ) : jm m (m * z) = z.im := by
  unfold jm
  rw [← mul_assoc, mul_comm (conj m) m, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]; simp

theorem jm_I {m : ℂ} (hm : ‖m‖ = 1) : jm m (Complex.I * m) = 1 := by rw [mul_comm, jm_self hm]; simp

theorem jm_le {m : ℂ} (hm : ‖m‖ = 1) (z : ℂ) : |jm m z| ≤ ‖z‖ := by
  unfold jm
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj, hm, one_mul]

theorem jm_diff (m m' z : ℂ) : |jm m z - jm m' z| ≤ ‖m - m'‖ * ‖z‖ := by
  have : jm m z - jm m' z = (conj (m - m') * z).im := by unfold jm; rw [map_sub, sub_mul, Complex.sub_im]
  rw [this]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]

theorem jm_ea {m : ℂ} (hm : ‖m‖ = 1) (x : ℝ) : jm m (m * ea x) = Real.sin x := by
  rw [jm_self hm]; unfold ea; exact Complex.exp_ofReal_mul_I_im x

theorem jm_cont (m : ℂ) : Continuous (jm m) := by unfold jm; fun_prop

/-- **All differences along the edges in one half-plane.** -/
theorem box_half {m : ℂ} (hm : ‖m‖ = 1) (hab : a ≤ b) (hcd : c ≤ d) (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc c d))
    (p0 : ∀ t ∈ Icc c d, jm m (P a) < jm m (Q t)) (p1 : ∀ t ∈ Icc c d, jm m (P b) < jm m (Q t))
    (q0 : ∀ s ∈ Icc a b, jm m (P s) < jm m (Q c)) (q1 : ∀ s ∈ Icc a b, jm m (P s) < jm m (Q d)) : box P a b Q c d = 0 := by
  have m0 : m ≠ 0 := fun h => by rw [h, norm_zero] at hm; exact zero_ne_one hm
  set u : ℂ := Complex.I * conj m with hu
  have u0 : u ≠ 0 := mul_ne_zero Complex.I_ne_zero ((map_ne_zero _).2 m0)
  set S : Set ℂ := {z | jm m z < 0}
  have hre : ∀ z, (u * z).re = -jm m z := fun z => by
    rw [hu, mul_assoc, Complex.I_mul_re]; rfl
  have hs : ∀ z ∈ S, u * z ∈ Complex.slitPlane := fun z hz => Or.inl (by rw [hre]; exact neg_pos.2 hz)
  have hℓ : ContinuousOn (fun z => Complex.log (u * z) - Complex.log u) S := (ContinuousOn.clog (by fun_prop) hs).sub continuousOn_const
  have he : ∀ z ∈ S, Complex.exp (Complex.log (u * z) - Complex.log u) = id z := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by
      have h1 : jm m z < 0 := hz
      rw [h] at h1; simp [jm] at h1
    rw [Complex.exp_sub, Complex.exp_log (mul_ne_zero u0 hz0), Complex.exp_log u0]; field_simp; rfl
  have ma := left_mem_Icc.2 hab
  have mb := right_mem_Icc.2 hab
  have mc := left_mem_Icc.2 hcd
  have md := right_mem_Icc.2 hcd
  have neg : ∀ {x y : ℂ}, jm m x < jm m y → x - y ∈ S := fun {x y} h => by
    show jm m (x - y) < 0; rw [jm_sub]; linarith
  have e1 := inc_of_log hℓ he (p := fun s => P s - Q c) (hP.sub continuousOn_const) (fun s hs => neg (q0 s hs)) hab
  have e2 := inc_of_log hℓ he (p := fun t => P b - Q t) (continuousOn_const.sub hQ) (fun t ht => neg (p1 t ht)) hcd
  have e3 := inc_of_log hℓ he (p := fun s => P s - Q d) (hP.sub continuousOn_const) (fun s hs => neg (q1 s hs)) hab
  have e4 := inc_of_log hℓ he (p := fun t => P a - Q t) (continuousOn_const.sub hQ) (fun t ht => neg (p0 t ht)) hcd
  simp only [id] at e1 e2 e3 e4
  rw [box, e1, e2, e3, e4]; ring

end IGBlueprint.Lib.N68_4Fin
