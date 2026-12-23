import IGBlueprint.Lib.ExtZhanPath

/-! # The total exponent as a smooth function of the positions -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ} {ι : Type} [Fintype ι]

theorem norm_mul_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {O : Set E}
    (hO : IsOpen O) {n : ℕ} (hf : ContDiffOn ℝ n f O) (hg : ContDiffOn ℝ n g O) {x : E} (hx : x ∈ O) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hO.uniqueDiffOn hx (n := n) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hO hx] using h

/-- Configurations with extreme points `a` and `b`. -/
def Cfg (a b : ι) : Set (ι → ℝ) :=
  {x | 0 < x a ∧ x a < x b ∧ ∀ i, i ≠ a → i ≠ b → x a < x i ∧ x i < x b}

theorem isOpen_Cfg (a b : ι) : IsOpen (Cfg a b) := by
  have h3 : IsOpen {x : ι → ℝ | ∀ i, i ≠ a → i ≠ b → x a < x i ∧ x i < x b} := ?_
  · exact (isOpen_lt continuous_const (continuous_apply a)).inter
      ((isOpen_lt (continuous_apply a) (continuous_apply b)).inter h3)
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ?_
  exact (isOpen_lt (continuous_apply a) (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) (continuous_apply b))

omit [Fintype ι] in
theorem Cfg.le {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) (i : ι) : x a ≤ x i ∧ x i ≤ x b := by
  by_cases h1 : i = a
  · subst h1; exact ⟨le_rfl, hx.2.1.le⟩
  by_cases h2 : i = b
  · subst h2; exact ⟨hx.2.1.le, le_rfl⟩
  · exact ⟨(hx.2.2 i h1 h2).1.le, (hx.2.2 i h1 h2).2.le⟩

omit [Fintype ι] in
theorem Cfg.pos {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) (i : ι) : 0 < x i :=
  hx.1.trans_le (Cfg.le hx i).1

/-- The rate of the weighted product of two-point invariants. -/
def lamR (m : ι → ι → ℝ) (y : ι → ℝ) : ℝ := ∑ i, ∑ j, m i j * (2 * (1 / y i - 1 / y j) ^ 2)

theorem contOn_lamR (m : ι → ι → ℝ) : ContinuousOn (lamR m) {y | ∀ i, 0 < y i} := by
  have h : ∀ i : ι, ContinuousOn (fun y : ι → ℝ => 1 / y i) {y | ∀ i, 0 < y i} := fun i =>
    continuousOn_const.div (continuous_apply i).continuousOn fun y hy => (hy i).ne'
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (continuousOn_const.mul (((h i).sub (h j)).pow 2))

/-- The rate at time `s ⊔ 0` as a function of the starting points. -/
def lamT (W : ℝ → ℝ) (m : ι → ι → ℝ) (s : ℝ) (x : ι → ℝ) : ℝ := lamR m (Xv W x (max s 0))

/-- The total exponent. -/
def Lam (W : ℝ → ℝ) (m : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∫ s, lamT W m s x ∂(volume.restrict (Ioi 0))

def c2 (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * cq i) * (2 * cq (n - i))

theorem c2_nonneg (n : ℕ) : 0 ≤ c2 n := Finset.sum_nonneg fun i _ => by
  have := cq_pos i; have := cq_pos (n - i); positivity

/-- The total weight. -/
def wt (m : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, |m i j|

theorem wt_nonneg (m : ι → ι → ℝ) : 0 ≤ wt m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Alive.contDiffAt_pair (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (i j : ι) : ContDiffAt ℝ n (fun y : ι → ℝ => q W t (y i) - q W t (y j)) x := by
  have hsm : ∀ k : ι, ContDiffAt ℝ n (fun y : ι → ℝ => q W t (y k)) x := fun k =>
    ContDiffAt.comp (g := q W t) (f := fun y : ι → ℝ => y k) x
      ((h.contDiffOn_q ht n).contDiffAt (Ioi_mem_nhds (hx k))) (contDiff_apply ℝ ℝ k).contDiffAt
  exact (hsm i).sub (hsm j)

theorem Alive.contDiffAt_lamT (h : Alive W) (m : ι → ι → ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (s : ℝ) (n : ℕ) : ContDiffAt ℝ n (lamT W m s) x := by
  unfold lamT lamR
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    contDiffAt_const.mul (contDiffAt_const.mul ((h.contDiffAt_pair hx (le_max_right s 0) n i j).pow 2))

/-- Derivative bound of the rate. -/
theorem Alive.lamT_bound (h : Alive W) (m : ι → ι → ℝ) {x : ι → ℝ} {u v S A : ℝ} (hu : 0 < u)
    (huv : u < v) (hxu : ∀ i, u ≤ x i) (hxv : ∀ i, x i ≤ v) {s : ℝ} (hs : 0 ≤ s) (hA0 : 0 < A)
    (hA : ∀ i, Ctl W (x i) s A) (hS : D W v s / X W u s ≤ S) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (lamT W m s) x‖ ≤
      2 * wt m * c2 n * ((v - u) * S * (1 / X W u s)) ^ 2 * ((1 + (v - u) * A) / (v - u)) ^ n := by
  have hx : ∀ i, 0 < x i := fun i => hu.trans_le (hxu i)
  have hd : 0 < v - u := by linarith
  set G := (v - u) * S * (1 / X W u s) with hG
  set K := (1 + (v - u) * A) / (v - u) with hK
  have hS0 : 0 ≤ S := (div_pos D_pos (h.X_pos hu hs)).le.trans hS
  have hG0 : 0 ≤ G := by have := h.X_pos hu hs; positivity
  have hK0 : 0 ≤ K := by positivity
  have hsq : ∀ i j, ‖iteratedFDeriv ℝ n (fun y : ι → ℝ => (q W s (y i) - q W s (y j)) ^ 2) x‖ ≤
      c2 n * G ^ 2 * K ^ n := by
    intro i j
    let g : (ι → ℝ) → ℝ := fun y => q W s (y i) - q W s (y j)
    have hgO : ContDiffOn ℝ n g {y : ι → ℝ | ∀ i, 0 < y i} := fun y hy =>
      (h.contDiffAt_pair hy hs n i j).contDiffWithinAt
    have h1 := norm_mul_on isOpen_pos hgO hgO hx
    have e : (fun y : ι → ℝ => (q W s (y i) - q W s (y j)) ^ 2) = fun y => g y * g y := by
      funext y; simp only [g]; ring
    rw [e]
    refine h1.trans ?_
    unfold c2
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k + (n - k) = n := by have := Finset.mem_range.1 hk; omega
    have b1 := h.diff_bound hu huv hxu hxv hs hA0 hA hS k i j
    have b2 := h.diff_bound hu huv hxu hxv hs hA0 hA hS (n - k) i j
    have hc1 := (cq_pos k).le
    have hc2 := (cq_pos (n - k)).le
    calc (n.choose k : ℝ) * ‖iteratedFDeriv ℝ k g x‖ * ‖iteratedFDeriv ℝ (n - k) g x‖
        ≤ (n.choose k : ℝ) * (2 * cq k * G * K ^ k) * (2 * cq (n - k) * G * K ^ (n - k)) := by
          gcongr
      _ = _ := by rw [← hkn, pow_add]; simp only [hkn]; ring
  have hterm : ∀ i j, ContDiffAt ℝ n
      (fun y : ι → ℝ => m i j * (2 * (q W s (y i) - q W s (y j)) ^ 2)) x := fun i j =>
    contDiffAt_const.mul (contDiffAt_const.mul ((h.contDiffAt_pair hx hs n i j).pow 2))
  have hms : max s 0 = s := max_eq_left hs
  have e : lamT W m s = fun y => ∑ i, ∑ j, m i j * (2 * (q W s (y i) - q W s (y j)) ^ 2) := by
    funext y; simp only [lamT, lamR, hms]; rfl
  rw [e, iteratedFDeriv_fun_sum_apply fun i _ => ContDiffAt.sum fun j _ => hterm i j]
  have hin : ∀ i j, ‖iteratedFDeriv ℝ n (fun y : ι → ℝ => m i j * (2 * (q W s (y i) - q W s (y j)) ^ 2)) x‖
      ≤ |m i j| * (2 * (c2 n * G ^ 2 * K ^ n)) := by
    intro i j
    have e2 : (fun y : ι → ℝ => m i j * (2 * (q W s (y i) - q W s (y j)) ^ 2)) =
        fun y => (m i j * 2) • (q W s (y i) - q W s (y j)) ^ 2 := by funext y; simp [mul_assoc]
    rw [e2, iteratedFDeriv_const_smul_apply' ((h.contDiffAt_pair hx hs n i j).pow 2), norm_smul,
      Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsq i j) zero_le_two) (abs_nonneg _)
  calc _ ≤ ∑ i, ∑ j, |m i j| * (2 * (c2 n * G ^ 2 * K ^ n)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [iteratedFDeriv_fun_sum_apply fun j _ => hterm i j]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hin i j)
    _ = _ := by
        unfold wt
        simp only [← Finset.sum_mul]
        ring

/-- Data controlling the flow between `u` and `v` on the whole time axis. -/
structure Bnd (W : ℝ → ℝ) (u v S η : ℝ) : Prop where
  hu : 0 < u
  huv : u < v
  hS : 0 < S
  hη : 0 < η
  bd : ∀ t : ℝ, 0 ≤ t → D W v t / X W u t ≤ S * Real.exp (-(η * In W u t))

/-- The factor per derivative. -/
def Kf (u v S η : ℝ) : ℝ := (1 + (v - u) * (S * (1 + 1 / (2 * η)))) / (v - u)

theorem Bnd.integral_bound (h : Alive W) {u v S η : ℝ} (hb : Bnd W u v S η) (m : ι → ι → ℝ)
    {x : ι → ℝ} (hxu : ∀ i, u ≤ x i) (hxv : ∀ i, x i ≤ v) (n : ℕ) :
    ∫⁻ s, ‖iteratedFDeriv ℝ n (lamT W m s) x‖ₑ ∂(volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (2 * wt m * c2 n * (((v - u) * S) ^ 2 / (4 * η)) * Kf u v S η ^ n) := by
  obtain ⟨hu, huv, hS, hη, hbd⟩ := hb
  have hd : 0 < v - u := by linarith
  have hK0 : 0 ≤ Kf u v S η := by unfold Kf; positivity
  have hw := wt_nonneg m
  have hc := c2_nonneg n
  set Q := 2 * wt m * c2 n * ((v - u) * S) ^ 2 * Kf u v S η ^ n with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ s ∈ Ioi (0 : ℝ), ‖iteratedFDeriv ℝ n (lamT W m s) x‖ₑ ≤
      ENNReal.ofReal (Q * (Real.exp (-(2 * η * In W u s)) * (1 / X W u s ^ 2))) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := (mem_Ioi.1 hs).le
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (h.lamT_bound m hu huv hxu hxv hs0 (A := S * (1 + 1 / (2 * η))) (by positivity)
      (fun i => h.ctl_of_bound hu hS.le hη hbd (hxu i) (hxv i) s) (hbd s hs0) n).trans (le_of_eq ?_)
    have e : Real.exp (-(2 * η * In W u s)) = Real.exp (-(η * In W u s)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e, hQ, Kf]; ring
  refine (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)).trans ?_
  -- monotone limit of finite horizons
  have hcont : ContinuousOn (fun s => Real.exp (-(2 * η * In W u s)) * (1 / X W u s ^ 2)) (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (h.contOn_In hu)).neg).mul
      (h.contOn_div hu 1 2)
  have hun : Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (0 : ℝ) k := by
    ext s
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun hs => (exists_nat_ge s).imp fun _ hn => ⟨hs, hn⟩, fun ⟨_, hs⟩ => hs.1⟩
  have hdir : Directed (· ⊆ ·) fun k : ℕ => Ioc (0 : ℝ) k :=
    (monotone_nat_of_le_succ fun k => Ioc_subset_Ioc_right (by push_cast; linarith)).directed_le
  rw [hun, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun k => ?_
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hint := (intervalIntegrable_of_Ici hcont le_rfl hk).const_mul Q
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk).1 hint)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s _ => by positivity)),
    ← intervalIntegral.integral_of_le hk, intervalIntegral.integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := h.integral_exp_In hu (η := 2 * η) (by positivity) hk
  have h2 : (∫ s in (0 : ℝ)..k, Real.exp (-(2 * η * In W u s)) * (1 / X W u s ^ 2)) ≤ 1 / (4 * η) :=
    h1.trans (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left h2 hQ0).trans (le_of_eq ?_)
  rw [hQ]; ring

theorem Bnd.of_tame (hT : Tame W) {u v : ℝ} (hu : 0 < u) (huv : u < v) : ∃ S η, Bnd W u v S η := by
  obtain ⟨S, η, hS, hη, h⟩ := hT u v hu huv
  exact ⟨S, η, hu, huv, hS, hη, fun t ht => (h t ht).1⟩

theorem Alive.measurable_lamT (h : Alive W) (m : ι → ι → ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Measurable fun s => lamT W m s x := by
  have h1 := (h.contOn_comp hx (contOn_lamR m)).comp_continuous (f := fun s : ℝ => max s 0)
    (by fun_prop) fun s => mem_Ici.2 (le_max_right _ _)
  exact h1.measurable

theorem locL1_lamT (h : Alive W) (hT : Tame W) (m : ι → ι → ℝ) (a b : ι) (k : ℕ) :
    LocL1 (volume.restrict (Ioi 0)) (Cfg a b) (lamT W m) k := by
  intro x hx
  have ho : IsOpen (Cfg a b ∩ {y : ι → ℝ | x a / 2 < y a ∧ y b < x b + 1}) :=
    (isOpen_Cfg a b).inter ((isOpen_lt continuous_const (continuous_apply a)).inter
      (isOpen_lt (continuous_apply b) continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x ⟨hx, by linarith [hx.1], by linarith⟩
  have hu : 0 < x a / 2 := half_pos hx.1
  have huv : x a / 2 < x b + 1 := by linarith [hx.1, hx.2.1]
  obtain ⟨S, η, hb⟩ := Bnd.of_tame hT hu huv
  refine ⟨ε, hε, fun y hy => (hball hy).1, ∑ j ∈ Finset.range (k + 1),
    ENNReal.ofReal (2 * wt m * c2 j * (((x b + 1 - x a / 2) * S) ^ 2 / (4 * η)) *
      Kf (x a / 2) (x b + 1) S η ^ j), (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne,
    fun y hy j hj => ?_⟩
  obtain ⟨hyC, hy1, hy2⟩ := hball hy
  refine (hb.integral_bound h m (fun i => hy1.le.trans (Cfg.le hyC i).1)
    (fun i => (Cfg.le hyC i).2.trans hy2.le) j).trans ?_
  exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (2 * wt m * c2 j *
    (((x b + 1 - x a / 2) * S) ^ 2 / (4 * η)) * Kf (x a / 2) (x b + 1) S η ^ j))
    (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))

theorem contDiffOn_Lam (h : Alive W) (hT : Tame W) (m : ι → ι → ℝ) (a b : ι) (k : ℕ) :
    ContDiffOn ℝ k (Lam W m) (Cfg a b) :=
  contDiffOn_integral (isOpen_Cfg a b) k
    (fun s _ hx => (h.contDiffAt_lamT m (Cfg.pos hx) s (k + 1)).contDiffWithinAt)
    (fun _ hx => h.measurable_lamT m (Cfg.pos hx)) (locL1_lamT h hT m a b (k + 1))

/-- **Derivative bounds of the total exponent.** -/
theorem Bnd.Lam_bound (h : Alive W) (hT : Tame W) {a b : ι} (m : ι → ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ Cfg a b) {S η : ℝ} (hb : Bnd W (x a) (x b) S η) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Lam W m) x‖ ≤
      2 * wt m * c2 n * (((x b - x a) * S) ^ 2 / (4 * η)) * Kf (x a) (x b) S η ^ n := by
  have h1 := enorm_iteratedFDeriv_integral_le (isOpen_Cfg a b) n
    (fun s _ hx => (h.contDiffAt_lamT m (Cfg.pos hx) s (n + 1)).contDiffWithinAt)
    (fun _ hx => h.measurable_lamT m (Cfg.pos hx)) (locL1_lamT h hT m a b (n + 1)) x hx
  have h2 := h1.trans (hb.integral_bound h m (fun i => (Cfg.le hx i).1) (fun i => (Cfg.le hx i).2) n)
  rw [← ofReal_norm] at h2
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h2
  have hd : 0 < x b - x a := by linarith [hx.2.1]
  have := wt_nonneg m; have := c2_nonneg n; have := hb.hS; have := hb.hη
  unfold Kf; positivity

end IGBlueprint.Lib.ExtZhan
