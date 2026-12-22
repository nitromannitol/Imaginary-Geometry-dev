import IGBlueprint.Lib.ExtZhanAlg

/-! # The reflected generator commutes with the generator -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {ι : Type} [Fintype ι] {κ : ℝ}

theorem gen_eq_vf {F : (ι → ℝ) → ℝ} {y : ι → ℝ} (hF : ContDiffAt ℝ 2 F y) (κ : ℝ) :
    gen κ F y = κ / 2 * vf 0 (vf 0 F) y + 2 * vf (-1) F y := by
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have e0 : ∀ z : ι → ℝ, pw 0 z = fun _ => 1 := fun z => by funext i; simp [pw]
  have h1 : fderiv ℝ (vf 0 F) y (fun _ => 1) = fderiv ℝ (fderiv ℝ F) y (fun _ => 1) (fun _ => 1) := by
    have h2 := (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (fun _ : ι => (1 : ℝ)) y)).congr_of_eventuallyEq
      (f₁ := vf 0 F) (Eventually.of_forall fun z => by simp only [vf, e0])
    rw [h2.fderiv]; simp
  have h3 : (fun i => 2 / y i) = (2 : ℝ) • pw (-1) y := by
    funext i; simp [pw, div_eq_mul_inv]
  rw [gen, h3, map_smul, smul_eq_mul]
  simp only [vf] at h1 ⊢
  rw [e0, h1]; ring

/-- The generator conjugated by `x ↦ 1 / x`. -/
def Lop (κ : ℝ) (m : ι → ι → ℝ) (f : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  κ / 2 * vf 2 (vf 2 f) y - 2 * vf 3 f y - lamS m y * f y

theorem contDiff_lamS (m : ι → ι → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (lamS m) := by
  unfold lamS; fun_prop

theorem contDiffAt_lamR (m : ι → ι → ℝ) {n : WithTop ℕ∞} {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    ContDiffAt ℝ n (lamR m) y := by
  have h : ∀ i : ι, ContDiffAt ℝ n (fun y : ι → ℝ => 1 / y i) y := fun i =>
    contDiffAt_const.div (contDiff_apply ℝ ℝ i).contDiffAt (hy i).ne'
  unfold lamR
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    contDiffAt_const.mul (contDiffAt_const.mul (((h i).sub (h j)).pow 2))

variable {U : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {m : ι → ι → ℝ}

theorem Lop_smooth (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i) {n : ℕ}
    (hf : ContDiffOn ℝ (n + 2 : ℕ) f U) : ContDiffOn ℝ n (Lop κ m f) U := by
  have h1 : ∀ k, ContDiffOn ℝ (n + 1 : ℕ) (vf k f) U := fun k => vf_smooth hU hp hf k
  have h2 := vf_smooth hU hp (h1 2) 2
  exact ((contDiffOn_const.mul h2).sub (contDiffOn_const.mul ((h1 3).of_le (by norm_cast; omega)))).sub
    ((contDiff_lamS m).contDiffOn.mul (hf.of_le (by norm_cast; omega)))

/-- **The commutation.** -/
theorem gen_Lop (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i) (hf : ContDiffOn ℝ (5 : ℕ) f U)
    (h1 : ∀ y ∈ U, gen κ f y = lamR m y * f y) (h0 : ∀ y ∈ U, vf 1 f y = 0) :
    ∀ y ∈ U, gen κ (Lop κ m f) y = lamR m y * Lop κ m f y := by
  -- smoothness bookkeeping
  have s1 : ∀ k, ContDiffOn ℝ (4 : ℕ) (vf k f) U := fun k => vf_smooth hU hp (n := 4) hf k
  have s2 : ∀ k l, ContDiffOn ℝ (3 : ℕ) (vf k (vf l f)) U := fun k l => vf_smooth hU hp (n := 3) (s1 l) k
  have s3 : ∀ k l j, ContDiffOn ℝ (2 : ℕ) (vf k (vf l (vf j f))) U := fun k l j =>
    vf_smooth hU hp (n := 2) (s2 l j) k
  have at2 : ∀ {n : ℕ} {g : (ι → ℝ) → ℝ}, 2 ≤ n → ContDiffOn ℝ n g U → ∀ y ∈ U, ContDiffAt ℝ 2 g y :=
    fun hn hg y hy => ((hg.contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast hn))
  have df : ∀ {n : ℕ} {g : (ι → ℝ) → ℝ}, 2 ≤ n → ContDiffOn ℝ n g U → ∀ y ∈ U, DifferentiableAt ℝ g y :=
    fun hn hg y hy => (at2 hn hg y hy).differentiableAt (by norm_num)
  have dS : ∀ y, DifferentiableAt ℝ (lamS m) y := fun y => (contDiff_lamS m (n := 1)).differentiable (by norm_num) y
  have dR : ∀ y ∈ U, DifferentiableAt ℝ (lamR m) y := fun y hy =>
    (contDiffAt_lamR m (n := 1) (hp y hy)).differentiableAt (by norm_num)
  have cm : ∀ {n : ℕ} {g : (ι → ℝ) → ℝ}, 2 ≤ n → ContDiffOn ℝ n g U → ∀ k l : ℤ, ∀ y ∈ U,
      vf k (vf l g) y = vf l (vf k g) y + ((l : ℝ) - k) * vf (k + l - 1) g y := fun hn hg k l y hy =>
    vf_comm (hp y hy) (at2 hn hg y hy) k l
  -- the equation in terms of `vf`
  have H : ∀ y ∈ U, κ / 2 * vf 0 (vf 0 f) y + 2 * vf (-1) f y = lamR m y * f y := fun y hy => by
    rw [← gen_eq_vf (at2 (by norm_num) hf y hy), h1 y hy]
  -- consequences of the Euler equation
  have hE : ∀ k, ∀ y ∈ U, vf k (vf 1 f) y = 0 := fun k y hy => by
    rw [vf_congr hU (g := fun _ => 0) h0 k y hy]; simp [vf]
  have E0 : ∀ y ∈ U, vf 1 (vf 0 f) y = -vf 0 f y := fun y hy => by
    have := cm (by norm_num) hf 1 0 y hy
    rw [hE 0 y hy] at this; norm_num at this; linarith
  have E2 : ∀ y ∈ U, vf 1 (vf 2 f) y = vf 2 f y := fun y hy => by
    have := cm (by norm_num) hf 1 2 y hy
    rw [hE 2 y hy] at this; norm_num at this; linarith
  have AB : ∀ y ∈ U, vf 0 (vf 2 f) y = vf 2 (vf 0 f) y := fun y hy => by
    have := cm (by norm_num) hf 0 2 y hy
    norm_num at this; rw [h0 y hy] at this; linarith
  -- `AABB f = BBAA f`
  have c1 : ∀ y ∈ U, vf 0 (vf 2 (vf 2 f)) y = 1 * vf 2 (vf 0 (vf 2 f)) y + 2 * vf 2 f y := fun y hy => by
    have := cm (by norm_num) (s1 2) 0 2 y hy
    norm_num at this; rw [E2 y hy] at this; linarith
  have E4 : ∀ y ∈ U, vf 1 (vf 0 (vf 2 f)) y = 0 := fun y hy => by
    have := cm (by norm_num) (s1 2) 1 0 y hy
    rw [vf_congr hU E2 0 y hy] at this; norm_num at this; linarith
  have c2 : ∀ y ∈ U, vf 0 (vf 0 (vf 2 f)) y = 1 * vf 2 (vf 0 (vf 0 f)) y + (-2) * vf 0 f y := fun y hy => by
    rw [vf_congr hU AB 0 y hy]
    have := cm (by norm_num) (s1 0) 0 2 y hy
    norm_num at this; rw [E0 y hy] at this; linarith
  have c3 : ∀ y ∈ U, vf 0 (vf 0 (vf 2 (vf 2 f))) y = vf 2 (vf 2 (vf 0 (vf 0 f))) y := fun y hy => by
    rw [vf_congr hU c1 0 y hy, vf_comb (df (by norm_num) (s2 2 0 |> fun _ => s3 2 0 2) y hy)
      (df (by norm_num) (s1 2) y hy)]
    have h5 := cm (by norm_num) (s2 0 2) 0 2 y hy
    norm_num at h5; rw [E4 y hy] at h5
    rw [h5, vf_congr hU c2 2 y hy, vf_comb (df (by norm_num) (s3 2 0 0) y hy) (df (by norm_num) (s1 0) y hy),
      AB y hy]
    ring
  -- `AAD f`
  have d1 : ∀ y ∈ U, vf 0 (vf 3 f) y = 1 * vf 3 (vf 0 f) y + 3 * vf 2 f y := fun y hy => by
    have := cm (by norm_num) hf 0 3 y hy
    norm_num at this; linarith
  have d2 : ∀ y ∈ U, vf 0 (vf 0 (vf 3 f)) y = vf 3 (vf 0 (vf 0 f)) y + 6 * vf 2 (vf 0 f) y := fun y hy => by
    rw [vf_congr hU d1 0 y hy, vf_comb (df (by norm_num) (s2 3 0) y hy) (df (by norm_num) (s1 2) y hy), AB y hy]
    have := cm (by norm_num) (s1 0) 0 3 y hy
    norm_num at this; linarith
  -- `CBB f` and `CD f`
  have e1 : ∀ y ∈ U, vf (-1) (vf 2 f) y = 1 * vf 2 (vf (-1) f) y + 3 * vf 0 f y := fun y hy => by
    have := cm (by norm_num) hf (-1) 2 y hy
    norm_num at this; linarith
  have e2 : ∀ y ∈ U, vf (-1) (vf 2 (vf 2 f)) y = vf 2 (vf 2 (vf (-1) f)) y + 6 * vf 2 (vf 0 f) y := fun y hy => by
    have := cm (by norm_num) (s1 2) (-1) 2 y hy
    norm_num at this
    rw [this, vf_congr hU e1 2 y hy, vf_comb (df (by norm_num) (s2 2 (-1)) y hy) (df (by norm_num) (s1 0) y hy),
      AB y hy]
    ring
  have e3 : ∀ y ∈ U, vf (-1) (vf 3 f) y = vf 3 (vf (-1) f) y := fun y hy => by
    have := cm (by norm_num) hf (-1) 3 y hy
    norm_num at this; rw [h0 y hy] at this; linarith
  -- the equation differentiated
  have H2 : ∀ k, ∀ y ∈ U, κ / 2 * vf k (vf 0 (vf 0 f)) y + 2 * vf k (vf (-1) f) y =
      lamR m y * vf k f y + vf k (lamR m) y * f y := fun k y hy => by
    rw [← vf_comb (df (by norm_num) (s2 0 0) y hy) (df (by norm_num) (s1 (-1)) y hy), vf_congr hU H k y hy,
      vf_mul (dR y hy) (df (by norm_num) hf y hy)]
  have H3 : ∀ y ∈ U, κ / 2 * vf 2 (vf 2 (vf 0 (vf 0 f))) y + 2 * vf 2 (vf 2 (vf (-1) f)) y =
      lamR m y * vf 2 (vf 2 f) y := fun y hy => by
    have h5 : ∀ y ∈ U, κ / 2 * vf 2 (vf 0 (vf 0 f)) y + 2 * vf 2 (vf (-1) f) y = lamR m y * vf 2 f y :=
      fun y hy => by rw [H2 2 y hy, vf_two_lamR m (hp y hy)]; ring
    rw [← vf_comb (df (by norm_num) (s3 2 0 0) y hy) (df (by norm_num) (s2 2 (-1)) y hy), vf_congr hU h5 2 y hy,
      vf_mul (dR y hy) (df (by norm_num) (s1 2) y hy), vf_two_lamR m (hp y hy)]
    ring
  -- derivatives of the reflected operator
  have w1 : ∀ k, ∀ y ∈ U, vf k (Lop κ m f) y = κ / 2 * vf k (vf 2 (vf 2 f)) y - 2 * vf k (vf 3 f) y -
      lamS m y * vf k f y - vf k (lamS m) y * f y := fun k y hy => by
    have e : ∀ z ∈ U, Lop κ m f z = 1 * (κ / 2 * vf 2 (vf 2 f) z + (-2) * vf 3 f z) +
        (-1) * (lamS m z * f z) := fun z _ => by simp only [Lop]; ring
    have a1 := df (by norm_num) (s2 2 2) y hy
    have a2 := df (by norm_num) (s1 3) y hy
    have a3 := df (by norm_num) hf y hy
    rw [vf_congr hU e k y hy, vf_comb (f := fun z => κ / 2 * vf 2 (vf 2 f) z + (-2) * vf 3 f z)
      (g := fun z => lamS m z * f z) ((a1.const_mul _).add (a2.const_mul _)) ((dS y).mul a3),
      vf_comb a1 a2, vf_mul (dS y) a3]
    ring
  intro y hy
  have a4 : vf 0 (vf 0 (Lop κ m f)) y = κ / 2 * vf 0 (vf 0 (vf 2 (vf 2 f))) y - 2 * vf 0 (vf 0 (vf 3 f)) y -
      lamS m y * vf 0 (vf 0 f) y := by
    have e : ∀ z ∈ U, vf 0 (Lop κ m f) z = 1 * (κ / 2 * vf 0 (vf 2 (vf 2 f)) z + (-2) * vf 0 (vf 3 f) z) +
        (-1) * (lamS m z * vf 0 f z) := fun z hz => by rw [w1 0 z hz, vf_zero_lamS]; ring
    have a1 := df (by norm_num) (s3 0 2 2) y hy
    have a2 := df (by norm_num) (s2 0 3) y hy
    have a3 := df (by norm_num) (s1 0) y hy
    rw [vf_congr hU e 0 y hy, vf_comb (f := fun z => κ / 2 * vf 0 (vf 2 (vf 2 f)) z + (-2) * vf 0 (vf 3 f) z)
      (g := fun z => lamS m z * vf 0 f z) ((a1.const_mul _).add (a2.const_mul _)) ((dS y).mul a3),
      vf_comb a1 a2, vf_mul (dS y) a3, vf_zero_lamS]
    ring
  have hL2 : ContDiffAt ℝ 2 (Lop κ m f) y :=
    ((Lop_smooth hU hp (n := 3) hf).contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)
  rw [gen_eq_vf hL2, a4, w1 (-1) y hy, c3 y hy, d2 y hy, e2 y hy, e3 y hy, Lop]
  have hV := vf_potentials m (hp y hy)
  linear_combination (κ / 2) * H3 y hy - 2 * H2 3 y hy - lamS m y * H y hy - 2 * f y * hV

end IGBlueprint.Lib.ExtZhan
