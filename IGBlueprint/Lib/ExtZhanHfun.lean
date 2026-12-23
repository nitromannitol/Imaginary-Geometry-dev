import IGBlueprint.Lib.ExtZhanGenB
import IGBlueprint.Lib.ExtZhanTop

/-! # The exact radial solution `z ^ lam * F z` -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {ι : Type} [Fintype ι] {κ l : ℝ}

/-- The exponent of the pair weight. -/
def pl (κ l : ℝ) : ℝ := l * (κ * l + 4 - κ) / 4

/-- The coefficients of the hypergeometric factor. -/
def cf (κ l : ℝ) : ℕ → ℝ := hy (2 * l) (1 - 4 / κ) (2 * l + 4 / κ)

def Fl (κ l : ℝ) : ℝ → ℝ := ps (cf κ l)

/-- The exact solution. -/
def hh (κ l z : ℝ) : ℝ := z ^ l * Fl κ l z

/-- The critical value. -/
def lc (κ : ℝ) : ℝ := 1 / 2 - 2 / κ

theorem cf_c (hl : lc κ ≤ l) : 1 ≤ 2 * l + 4 / κ := by
  have : 4 / κ = 2 * (2 / κ) := by ring
  rw [lc] at hl; linarith

theorem summable_cf (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) : Summable fun n => |cf κ l n| := by
  refine summable_hy (cf_c hl) ?_
  have : 1 < 4 / κ := by rw [lt_div_iff₀ hκ]; linarith
  linarith

theorem conv_cf (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) : Conv (cf κ l) :=
  conv_hy (summable_cf hκ hκ4 hl)

theorem contOn_Fl (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) : ContinuousOn (Fl κ l) (Icc 0 1) :=
  contOn_ps (summable_cf hκ hκ4 hl)

/-- First and second derivatives. -/
def hh1 (κ l z : ℝ) : ℝ := l * z ^ (l - 1) * Fl κ l z + z ^ l * ps (da (cf κ l)) z

def hh2 (κ l z : ℝ) : ℝ := l * ((l - 1) * z ^ (l - 2)) * Fl κ l z +
  2 * (l * z ^ (l - 1) * ps (da (cf κ l)) z) + z ^ l * ps (da (da (cf κ l))) z

theorem hasDerivAt_hh (h : Conv (cf κ l)) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hh κ l) (hh1 κ l z) z ∧ HasDerivAt (hh1 κ l) (hh2 κ l z) z := by
  have hz1 : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have p0 := Real.hasDerivAt_rpow_const (p := l) (Or.inl hz.1.ne')
  have p1 := Real.hasDerivAt_rpow_const (p := l - 1) (Or.inl hz.1.ne')
  have d0 := h.hasDerivAt hz1
  have d1 := h.da.hasDerivAt hz1
  constructor
  · exact p0.mul d0
  · have := ((p1.const_mul l).mul d0).add (p0.mul d1)
    convert! this using 1
    rw [hh2, show l - 1 - 1 = l - 2 by ring, Fl]; ring

/-- The equation of `hh`. -/
theorem ode_hh (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    2 * (1 / z - z) * hh1 κ l z + κ / 2 * ((1 - z) ^ 2 * hh2 κ l z - 2 * (1 - z) * hh1 κ l z) =
      pl κ l * (2 * (1 / z - 1) ^ 2) * hh κ l z := by
  have hz1 : |z| < 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hc : (0 : ℝ) < 2 * l + 4 / κ := by linarith [cf_c hl]
  have h := ode_hy hc (conv_cf hκ hκ4 hl) hz1
  have h0 := hz.1.ne'
  have e1 : z ^ (l - 1) = z ^ l / z := by rw [Real.rpow_sub hz.1, Real.rpow_one]
  have e2 : z ^ (l - 2) = z ^ l / z ^ 2 := by
    rw [Real.rpow_sub hz.1]; norm_num
  rw [hh, hh1, hh2, e1, e2, pl]
  change z * (1 - z) * ps (da (da (cf κ l))) z + (2 * l + 4 / κ - (2 * l + (1 - 4 / κ) + 1) * z) *
    ps (da (cf κ l)) z - 2 * l * (1 - 4 / κ) * Fl κ l z = 0 at h
  generalize z ^ l = A
  generalize Fl κ l z = f at *
  generalize ps (da (cf κ l)) z = f1 at *
  generalize ps (da (da (cf κ l))) z = f2 at *
  have hk := hκ.ne'
  field_simp at h ⊢
  linear_combination (4 * A * (1 - z) * z) * h

variable {U : Set (ι → ℝ)}

omit [Fintype ι] in
theorem ratio_mem {a b : ι} {y : ι → ℝ} (hy : y ∈ Cfg a b) : y a / y b ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hy.1 (hy.1.trans hy.2.1), (div_lt_one (hy.1.trans hy.2.1)).2 hy.2.1⟩

theorem contDiffOn_ratio {a b : ι} (hU : U ⊆ Cfg a b) {h : ℝ → ℝ} {n : WithTop ℕ∞}
    (hh : ContDiffOn ℝ n h (Ioo 0 1)) : ContDiffOn ℝ n (fun z : ι → ℝ => h (z a / z b)) U := by
  refine hh.comp ?_ fun y hy => ratio_mem (hU hy)
  exact (contDiff_apply ℝ ℝ a).contDiffOn.div (contDiff_apply ℝ ℝ b).contDiffOn
    fun y hy => (Cfg.pos (hU hy) b).ne'

theorem contDiffOn_rpow (l : ℝ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (fun z : ℝ => z ^ l) (Ioo 0 1) :=
  fun z hz => (Real.contDiffAt_rpow_const_of_ne hz.1.ne').contDiffWithinAt

theorem contDiffOn_hh (h : Conv (cf κ l)) (n : ℕ) : ContDiffOn ℝ n (hh κ l) (Ioo 0 1) :=
  (contDiffOn_rpow l).mul ((h.contDiffOn n).mono fun z hz => ⟨by linarith [hz.1], hz.2⟩)

/-- The weight concentrated on one pair. -/
def sg [DecidableEq ι] (a b : ι) (p : ℝ) : ι → ι → ℝ := fun i j => if i = a ∧ j = b then p else 0

theorem lamR_sg [DecidableEq ι] (a b : ι) (p : ℝ) (y : ι → ℝ) :
    lamR (sg a b p) y = p * (2 * (1 / y a - 1 / y b) ^ 2) := by
  unfold lamR sg
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem lamR_add (m m' : ι → ι → ℝ) (y : ι → ℝ) :
    lamR (fun i j => m i j + m' i j) y = lamR m y + lamR m' y := by
  simp only [lamR, add_mul, Finset.sum_add_distrib]

theorem pair_sq {ya yb : ℝ} (ha : 0 < ya) (hb : 0 < yb) :
    (1 / ya - 1 / yb) ^ 2 = 1 / yb ^ 2 * (1 / (ya / yb) - 1) ^ 2 := by
  field_simp

/-- **The generator on the exact solution.** -/
theorem gen_hh [DecidableEq ι] (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) {a b : ι} (hU : IsOpen U)
    (hUC : U ⊆ Cfg a b) {y : ι → ℝ} (hy : y ∈ U) :
    gen κ (fun z => hh κ l (z a / z b)) y = lamR (sg a b (pl κ l)) y * hh κ l (y a / y b) := by
  have hc := conv_cf hκ hκ4 hl
  have hz := ratio_mem (hUC hy)
  rw [gen_ratio hU (fun y hy => Cfg.pos (hUC hy)) (V := Ioo 0 1) (fun y hy => ratio_mem (hUC hy))
    (contDiffOn_ratio hUC (contDiffOn_hh hc 2)) (fun z hz => (hasDerivAt_hh hc hz).1) hy
    (hasDerivAt_hh hc hz).2, ode_hh hκ hκ4 hl hz, lamR_sg, pair_sq (Cfg.pos (hUC hy) a)
    (Cfg.pos (hUC hy) b)]
  ring

/-- The generator on a power of the ratio. -/
theorem gen_pow [DecidableEq ι] {a b : ι} (hU : IsOpen U) (hUC : U ⊆ Cfg a b) {y : ι → ℝ} (hy : y ∈ U) :
    gen κ (fun z => (z a / z b) ^ l) y - lamR (sg a b (pl κ l)) y * (y a / y b) ^ l =
      1 / y b ^ 2 * ((1 - y a / y b) / (y a / y b)) * ((4 - κ) * l) * (y a / y b) ^ l := by
  have hz := ratio_mem (hUC hy)
  have hb := (Cfg.pos (hUC hy) b)
  have p0 : ∀ q : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z : ℝ => z ^ q) (q * z ^ (q - 1)) z :=
    fun q z hz => Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')
  rw [gen_ratio (h := fun z => z ^ l) hU (fun y hy => Cfg.pos (hUC hy)) (V := Ioo 0 1)
    (fun y hy => ratio_mem (hUC hy))
    (contDiffOn_ratio hUC (contDiffOn_rpow l)) (p0 l) hy ((p0 (l - 1) _ hz).const_mul l), lamR_sg,
    pair_sq (Cfg.pos (hUC hy) a) hb]
  generalize y a / y b = z at *
  have h0 := hz.1.ne'
  have e1 : z ^ (l - 1) = z ^ l / z := by rw [Real.rpow_sub hz.1, Real.rpow_one]
  have e2 : z ^ (l - 1 - 1) = z ^ l / z ^ 2 := by
    rw [show l - 1 - 1 = l - 2 by ring, Real.rpow_sub hz.1]; norm_num
  rw [e1, e2, pl]
  generalize z ^ l = A
  field_simp
  ring

end IGBlueprint.Lib.ExtZhan
