import IGBlueprint.Lib.ExtZhanHyp
import IGBlueprint.Lib.ExtZhanInv

/-! # The generator on products, functions of a ratio, and products of powers of linear forms -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {ι : Type} [Fintype ι] {κ : ℝ} {U : Set (ι → ℝ)}

theorem dAt {F : (ι → ℝ) → ℝ} {n : ℕ} (hn : 1 ≤ n) (hU : IsOpen U) (hF : ContDiffOn ℝ n F U)
    {z : ι → ℝ} (hz : z ∈ U) : DifferentiableAt ℝ F z :=
  (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))

theorem gen_comb (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i) {F G : (ι → ℝ) → ℝ} (a b : ℝ)
    (hF : ContDiffOn ℝ (2 : ℕ) F U) (hG : ContDiffOn ℝ (2 : ℕ) G U) {y : ι → ℝ} (hy : y ∈ U) :
    gen κ (fun z => a * F z + b * G z) y = a * gen κ F y + b * gen κ G y := by
  have h1 : ∀ k, ∀ z ∈ U, vf k (fun z => a * F z + b * G z) z = a * vf k F z + b * vf k G z :=
    fun k z hz => vf_comb (dAt (by norm_num) hU hF hz) (dAt (by norm_num) hU hG hz) _ _ k
  have c2 : ∀ {F : (ι → ℝ) → ℝ}, ContDiffOn ℝ (2 : ℕ) F U → ContDiffAt ℝ 2 F y := fun hF =>
    (hF.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)
  have hs : ContDiffOn ℝ (2 : ℕ) (fun z => a * F z + b * G z) U :=
    (contDiffOn_const.mul hF).add (contDiffOn_const.mul hG)
  rw [gen_eq_vf (c2 hs), gen_eq_vf (c2 hF), gen_eq_vf (c2 hG), vf_congr hU (h1 0) 0 y hy, h1 (-1) y hy,
    vf_comb (dAt (by norm_num) hU (vf_smooth hU hp (n := 1) hF 0) hy)
      (dAt (by norm_num) hU (vf_smooth hU hp (n := 1) hG 0) hy)]
  ring

/-- Product rule. -/
theorem gen_mul (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiffOn ℝ (2 : ℕ) F U) (hG : ContDiffOn ℝ (2 : ℕ) G U) {y : ι → ℝ} (hy : y ∈ U) :
    gen κ (fun z => F z * G z) y = F y * gen κ G y + gen κ F y * G y + κ * (vf 0 F y * vf 0 G y) := by
  have h1 : ∀ k, ∀ z ∈ U, vf k (fun z => F z * G z) z = 1 * (F z * vf k G z) + 1 * (vf k F z * G z) :=
    fun k z hz => by rw [vf_mul (dAt (by norm_num) hU hF hz) (dAt (by norm_num) hU hG hz)]; ring
  have c2 : ∀ {F : (ι → ℝ) → ℝ}, ContDiffOn ℝ (2 : ℕ) F U → ContDiffAt ℝ 2 F y := fun hF =>
    (hF.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)
  have dF := dAt (by norm_num) hU hF hy
  have dG := dAt (by norm_num) hU hG hy
  have dF0 := dAt (by norm_num) hU (vf_smooth hU hp (n := 1) hF 0) hy
  have dG0 := dAt (by norm_num) hU (vf_smooth hU hp (n := 1) hG 0) hy
  rw [gen_eq_vf (c2 (hF.mul hG)), gen_eq_vf (c2 hF), gen_eq_vf (c2 hG),
    vf_congr hU (h1 0) 0 y hy, h1 (-1) y hy, vf_comb (f := fun z => F z * vf 0 G z) (g := fun z => vf 0 F z * G z)
      (dF.mul dG0) (dF0.mul dG), vf_mul dF dG0,
    vf_mul dF0 dG]
  ring

/-! ### Functions of a ratio -/

theorem vf_ratio {h : ℝ → ℝ} {h1 : ℝ} {i j : ι} {y : ι → ℝ} (hj : 0 < y j)
    (hd : HasDerivAt h h1 (y i / y j)) (k : ℤ) :
    vf k (fun z => h (z i / z j)) y = h1 * ((y i ^ k - y i / y j * y j ^ k) / y j) := by
  have hi := hasFDerivAt_apply (𝕜 := ℝ) i y
  have hj' := hasFDerivAt_apply (𝕜 := ℝ) j y
  have hinv := (hasDerivAt_inv hj.ne').comp_hasFDerivAt y hj'
  have h2 := hd.comp_hasFDerivAt_of_eq y (hi.mul hinv) (by simp [div_eq_mul_inv])
  have h3 : HasFDerivAt (fun z : ι → ℝ => h (z i / z j)) _ y :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [div_eq_mul_inv])
  rw [vf, h3.fderiv]
  simp [pw]
  field_simp
  ring

theorem gen_ratio (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i) {i j : ι} {V : Set ℝ}
    (hV : ∀ y ∈ U, y i / y j ∈ V) {h h1 : ℝ → ℝ} {h2 : ℝ}
    (hF : ContDiffOn ℝ (2 : ℕ) (fun z : ι → ℝ => h (z i / z j)) U)
    (d1 : ∀ z ∈ V, HasDerivAt h (h1 z) z) {y : ι → ℝ} (hy : y ∈ U)
    (d2 : HasDerivAt h1 h2 (y i / y j)) :
    gen κ (fun z => h (z i / z j)) y = 1 / y j ^ 2 * (2 * (1 / (y i / y j) - y i / y j) * h1 (y i / y j) +
      κ / 2 * ((1 - y i / y j) ^ 2 * h2 - 2 * (1 - y i / y j) * h1 (y i / y j))) := by
  have hi := hp y hy i
  have hj := hp y hy j
  have e0 : ∀ z ∈ U, vf 0 (fun z => h (z i / z j)) z =
      (fun t => h1 t * (1 - t)) (z i / z j) * (fun s : ℝ => s⁻¹) (z j / 1) := fun z hz => by
    rw [vf_ratio (hp z hz j) (d1 _ (hV z hz))]
    have := (hp z hz j).ne'
    simp; field_simp
  have hdj : HasFDerivAt (fun z : ι → ℝ => (z j)⁻¹) _ y :=
    (hasDerivAt_inv hj.ne').comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) j y)
  have hg : HasDerivAt (fun t => h1 t * (1 - t)) (h2 * (1 - y i / y j) - h1 (y i / y j)) (y i / y j) := by
    have := d2.mul ((hasDerivAt_id (y i / y j)).const_sub 1)
    convert! this using 1; simp; ring
  have hgF : DifferentiableAt ℝ (fun z : ι → ℝ => (fun t => h1 t * (1 - t)) (z i / z j)) y := by
    have : DifferentiableAt ℝ (fun z : ι → ℝ => z i / z j) y := by
      have h3 := (hasFDerivAt_apply (𝕜 := ℝ) i y).differentiableAt.mul hdj.differentiableAt
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [div_eq_mul_inv])
    exact DifferentiableAt.comp (g := fun t => h1 t * (1 - t)) y hg.differentiableAt this
  have hvj : vf 0 (fun z : ι → ℝ => (z j)⁻¹) y = -(y j ^ 2)⁻¹ := by
    rw [vf, hdj.fderiv]; simp [pw]
  rw [gen_eq_vf ((hF.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)), vf_congr hU e0 0 y hy]
  simp only [div_one]
  rw [vf_mul (f := fun z : ι → ℝ => (fun t => h1 t * (1 - t)) (z i / z j)) hgF hdj.differentiableAt,
    hvj, vf_ratio (h := fun t => h1 t * (1 - t)) hj hg, vf_ratio hj (d1 _ (hV y hy))]
  simp only [zpow_zero, zpow_neg, zpow_one]
  field_simp
  ring

/-! ### Products of powers of linear forms -/

variable {K : Type} [Fintype K]

/-- `∏ ℓ_k ^ r_k`. -/
def lin (r : K → ℝ) (ℓ : K → (ι → ℝ) →L[ℝ] ℝ) (y : ι → ℝ) : ℝ :=
  Real.exp (∑ k, r k * Real.log (ℓ k y))

omit [Fintype ι] in
theorem lin_pos (r : K → ℝ) (ℓ : K → (ι → ℝ) →L[ℝ] ℝ) (y : ι → ℝ) : 0 < lin r ℓ y := Real.exp_pos _

theorem contDiffOn_lin (r : K → ℝ) (ℓ : K → (ι → ℝ) →L[ℝ] ℝ) (hl : ∀ y ∈ U, ∀ k, 0 < ℓ k y) {n : ℕ} :
    ContDiffOn ℝ n (lin r ℓ) U := by
  refine Real.contDiff_exp.comp_contDiffOn (ContDiffOn.sum fun k _ => contDiffOn_const.mul ?_)
  exact (ℓ k).contDiff.contDiffOn.log fun y hy => (hl y hy k).ne'

theorem vf_lin (r : K → ℝ) (ℓ : K → (ι → ℝ) →L[ℝ] ℝ) {y : ι → ℝ} (hl : ∀ k, 0 < ℓ k y) (k : ℤ) :
    vf k (lin r ℓ) y = lin r ℓ y * ∑ j, r j * (ℓ j (pw k y) / ℓ j y) := by
  have h1 : HasFDerivAt (fun y => ∑ k, r k * Real.log (ℓ k y)) (∑ k, r k • ((ℓ k y)⁻¹ • ℓ k)) y :=
    HasFDerivAt.fun_sum fun k _ => (((ℓ k).hasFDerivAt.log (hl k).ne').const_mul (r k))
  have h2 : HasFDerivAt (lin r ℓ) _ y := h1.exp
  rw [vf, h2.fderiv]
  simp [lin, div_eq_inv_mul]

theorem gen_lin (hU : IsOpen U) (r : K → ℝ) (ℓ : K → (ι → ℝ) →L[ℝ] ℝ)
    (hl : ∀ y ∈ U, ∀ k, 0 < ℓ k y) {y : ι → ℝ} (hy : y ∈ U) :
    gen κ (lin r ℓ) y = lin r ℓ y * (2 * ∑ j, r j * (ℓ j (pw (-1) y) / ℓ j y) +
      κ / 2 * ((∑ j, r j * (ℓ j (fun _ => 1) / ℓ j y)) ^ 2 -
        ∑ j, r j * (ℓ j (fun _ => 1) / ℓ j y) ^ 2)) := by
  have e0 : ∀ z : ι → ℝ, pw 0 z = fun _ => 1 := fun z => by funext i; simp [pw]
  have hs : ContDiffOn ℝ (2 : ℕ) (lin r ℓ) U := contDiffOn_lin r ℓ hl
  have h0 : ∀ z ∈ U, vf 0 (lin r ℓ) z = lin r ℓ z * ∑ j, r j * (ℓ j (fun _ => 1) / ℓ j z) :=
    fun z hz => by rw [vf_lin r ℓ (hl z hz), e0]
  have h1 : HasFDerivAt (fun z => ∑ j, r j * (ℓ j (fun _ => 1) / ℓ j z))
      (∑ j, r j • (ℓ j (fun _ => 1) • (-(ℓ j y ^ 2)⁻¹ • ℓ j))) y := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact (((hasDerivAt_inv (hl y hy j).ne').comp_hasFDerivAt y (ℓ j).hasFDerivAt).const_mul _).const_mul _
  rw [gen_eq_vf ((hs.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)), vf_congr hU h0 0 y hy,
    vf_mul (dAt (by norm_num) hU hs hy) h1.differentiableAt, h0 y hy, vf_lin r ℓ (hl y hy)]
  have h2 : vf 0 (fun z => ∑ j, r j * (ℓ j (fun _ => 1) / ℓ j z)) y =
      -∑ j, r j * (ℓ j (fun _ => 1) / ℓ j y) ^ 2 := by
    rw [vf, h1.fderiv, e0, ← Finset.sum_neg_distrib]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hl y hy j).ne'
    field_simp
  rw [h2]; ring

end IGBlueprint.Lib.ExtZhan
