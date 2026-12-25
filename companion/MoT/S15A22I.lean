import IGBlueprint.Lib.N11_4ShkStg
import IGBlueprint.Lib.N72_4FinPrbClk
import IGBlueprint.Lib.N72_7FinAcs
import MoT.S15A22G

/-!
# 15.A22, part I: the sum over cells and labels

`tau`, `xi`: Borel versions of `T_s` and `x_s`. `Occ` is the formula of 15.A1 for the mean occupation after a label. `occ`: the same formula for the functional `Fj`, with the
martingale as the density. `cells`: for a grid of points `q` (cells of mesh `1/(n+1)`) and a grid of labels, the sum of the means is at most the integral over `x` of `C x^{-p}`
times the mean of `Fq g q` under the law with the force `-4` at `x`, where `q` is the point of the grid just below `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

attribute [-instance] IGBlueprint.curveTopology

variable {a b : Stage} {t : ℝ≥0} {q x β k r C : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {v s : ℝ≥0} {n M j : ℕ} {g : Curve → ℝ≥0∞} {μ : Measure Stage}

/-! ## Borel versions -/

def tau (β : ℝ) (a : Stage) (s : ℝ≥0) : ℝ≥0 := S08I.inv β s (gap0 (drv a))
def xi (β : ℝ) (a : Stage) (s : ℝ≥0) : ℝ := (Lib.StageLaw.creg a.η (tau β a s)).re

theorem measurable_tau (β : ℝ) : Measurable fun p : Stage × ℝ≥0 => tau β p.1 p.2 := by
  have h : ∀ m, Measurable fun p : Stage × ℝ≥0 => S08I.clk β (gap0 (drv p.1)) (S08I.pt' m) := fun m =>
    (S08I.measurable_clk β _).comp (measurable_gap0D.comp (measurable_drv.comp measurable_fst))
  exact (Measurable.iInf fun m => Measurable.ite (measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_snd) (h m))
    measurable_const measurable_const).ennreal_toNNReal

theorem measurable_tau' (β : ℝ) (v : ℝ≥0) : Measurable fun a : Stage => tau β a v :=
  (measurable_tau β).comp (f := fun a : Stage => (a, v)) (measurable_id.prodMk measurable_const)

theorem measurable_xi (β : ℝ) : Measurable fun p : Stage × ℝ≥0 => xi β p.1 p.2 :=
  Complex.measurable_re.comp (Lib.N42_1StageCurve.measurable_etaTime.comp (f := fun p : Stage × ℝ≥0 => (p.1, tau β p.1 p.2))
    (measurable_fst.prodMk (measurable_tau β)))

theorem measurable_segTau (β : ℝ) : Measurable fun p : Stage × ℝ≥0 => seg p.1 (tau β p.1 p.2) :=
  Lib.N42_1StageCurve.measurable_segment.comp (f := fun p : Stage × ℝ≥0 => (p.1, tau β p.1 p.2)) (measurable_fst.prodMk (measurable_tau β))

theorem tau_eq (h : Gd β ℓ a) (s : ℝ≥0) : tau β a s = cT ℓ a s :=
  S08I.inv_eq (by rw [zeros_gap0 h.chord]; exact h.gap) h.clock.cont h.clock.top

theorem xi_eq (h : Gd β ℓ a) (s : ℝ≥0) : xi β a s = cX ℓ a s := by
  unfold xi; rw [tau_eq h, Lib.StageLaw.creg_eq h.chord.cont]; rfl

theorem seg_eq (h : Gd β ℓ a) (s : ℝ≥0) : seg a (tau β a s) = a.segment (cT ℓ a s) := by
  rw [tau_eq h]; exact Lib.N42_1StageCurve.segment_eq a _ h.chord.cont

/-! ## The occupation after a label -/

/-- The formula of 15.A1: given the past of `T_v`, the mean occupation of `x_s`, `s > v`. -/
def Occ (k r C : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) (μ : Measure Stage) : Prop :=
  ∀ (v : ℝ≥0) (G : ℝ≥0 × Stage → ℝ≥0∞) (φ : ℝ → ℝ≥0∞), Measurable G → Measurable φ →
    ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * ∫⁻ s in Ioi v, φ (cX ℓ a s) ∂Lev.leb ∂μ =
      ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * (∫⁻ x in Ioi (cX ℓ a v),
        φ x * ENNReal.ofReal (C * deriv (contactChart ℓ a v) x * contactChart ℓ a v x ^ (-(2 * (r + 2) / k)))) ∂μ

/-- The functional read from the stopped stage. -/
def Gj (g : Curve → ℝ≥0∞) (β q : ℝ) (M j : ℕ) (p : ℝ≥0 × Stage) : ℝ≥0∞ := if sw q (drv p.2) ≤ p.1 then Fj g β q M j p.2 else 0

theorem measurable_Gj (hg : Measurable g) (β q : ℝ) (M j : ℕ) : Measurable (Gj g β q M j) :=
  Measurable.ite (measurableSet_le ((measurable_sw q).comp (measurable_drv.comp measurable_snd)) measurable_fst)
    ((measurable_Fj hg β q M j).comp measurable_snd) measurable_const

theorem Gj_stop (h : Gd β ℓ a) (h0 : 0 < q) (M j : ℕ) :
    Gj g β q M j (cT ℓ a (gr M j), stopStage a (cT ℓ a (gr M j))) = Fj g β q M j a := by
  set T := cT ℓ a (gr M j) with hT
  set b := stopStage a T with hb
  have hW := h.chord.shore.cont
  have hWb : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have hη := h.chord.cont
  have hηb : Continuous b.η := hη.comp (continuous_const.min continuous_id)
  have htop := h.chord.shore.top
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life := h.chord.shore.lt
  have hd : ∀ u ≤ T, drv b u = drv a u := fun u hu => by
    rw [drv_eq hW, drv_eq hWb]; show a.W (min T u) = _; rw [min_eq_right hu]
  have he : ∀ u ≤ T, b.η u = a.η u := fun u hu => by show a.η (min T u) = _; rw [min_eq_right hu]
  by_cases h1 : Fj g β q M j a = 0
  · rw [h1]
    unfold Gj
    split_ifs with h2
    · by_contra h3
      have h2 : sw q (drv b) ≤ T := h2
      have h4 := (Fj_core hηb hη (fun u hu => hd u (hu.trans h2)) (fun u hu => (he u (hu.trans h2)).symm) (hlt _) h3).2
      exact h3 (h4.symm.trans h1)
    · rfl
  · obtain ⟨hl, hh⟩ := Fj_ne h1
    have h2 : sw q (drv a) ≤ T := (lab_le h h0 hh hl.1).2
    have h3 := Fj_core hη hηb (fun u hu => (hd u (hu.trans h2)).symm) (fun u hu => he u (hu.trans h2)) (hlt _) h1
    exact (ite_eq_left (show sw q (drv b) ≤ T by rw [h3.1]; exact h2)).trans h3.2

/-- **The occupation formula for `Fj`, with the martingale as density.** -/
theorem occ (hk : 0 < k) (hC : 0 ≤ C) (hO : Occ k r C ℓ μ) (hae : ∀ᵐ a ∂μ, Gd β ℓ a) (h0 : 0 < q) (hg : Measurable g) (M j : ℕ) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ a, Fj g β q M j a * ∫⁻ s in Ioi (gr M j), φ (xi β a s) ∂Lev.leb ∂μ =
      ∫⁻ a, Fj g β q M j a * (∫⁻ x in Ioi (0 : ℝ), φ x * (ENNReal.ofReal C * martE k r x (drv a) (tau β a (gr M j)))) ∂μ := by
  have h1 := hO (gr M j) (Gj g β q M j) φ (measurable_Gj hg β q M j) hφ
  refine Eq.trans (lintegral_congr_ae ?_) (h1.trans (lintegral_congr_ae ?_))
  · filter_upwards [hae] with a h
    rw [Gj_stop h h0]
    simp only [xi_eq h]
  · filter_upwards [hae] with a h
    rw [Gj_stop h h0]
    congr 1
    have hX := cX_nonneg h (gr M j)
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioi (cX ℓ a (gr M j))
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hX.trans_lt hx), density_eq hk hC h hx, tau_eq h]
    · rw [indicator_of_notMem hx]
      by_cases hx0 : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx0, tau_eq h, martE_zero (gp_cT_dead h hx0 (not_lt.1 hx)), mul_zero, mul_zero]
      · rw [indicator_of_notMem hx0]

/-! ## Cells -/

/-- The cell of `x` and its lower point. -/
def idx (n : ℕ) (x : ℝ) : ℕ := ⌈((n : ℝ) + 1) * x⌉₊ - 1
def pl (n : ℕ) (x : ℝ) : ℝ := idx n x / ((n : ℝ) + 1)

theorem measurable_idx (n : ℕ) : Measurable (idx n) :=
  (measurable_from_nat (f := fun m : ℕ => m - 1)).comp (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))

theorem pl_lt (n : ℕ) (hx : 0 < x) : pl n x < x ∧ x ≤ pl n x + 1 / ((n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 0 < ((n : ℝ) + 1) * x := mul_pos h0 hx
  have h2 : 0 < ⌈((n : ℝ) + 1) * x⌉₊ := Nat.ceil_pos.2 h1
  have h3 : ((idx n x : ℕ) : ℝ) = (⌈((n : ℝ) + 1) * x⌉₊ : ℝ) - 1 := by
    unfold idx; rw [Nat.cast_sub h2, Nat.cast_one]
  have h4 := Nat.ceil_lt_add_one h1.le
  have h5 := Nat.le_ceil (((n : ℝ) + 1) * x)
  unfold pl
  rw [← add_div, div_lt_iff₀ h0, le_div_iff₀ h0, h3]
  constructor <;> linarith

theorem tendsto_pl (hx : 0 < x) : Tendsto (fun n => pl n x) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => by have := (pl_lt n hx).2; show _ ≤ _; linarith) fun n => (pl_lt n hx).1.le

/-- The indicator of the part of `A` in the cell `i > 0`. -/
def cel (A : Set ℝ) (n i : ℕ) (x : ℝ) : ℝ≥0∞ := if x ∈ A ∧ idx n x = i ∧ 0 < i then 1 else 0

theorem measurableSet_cel {A : Set ℝ} (hA : MeasurableSet A) (n i : ℕ) : MeasurableSet {x | x ∈ A ∧ idx n x = i ∧ 0 < i} :=
  hA.inter ((measurable_idx n (measurableSet_singleton i)).inter (MeasurableSet.const _))

theorem measurable_cel {A : Set ℝ} (hA : MeasurableSet A) (n i : ℕ) : Measurable (cel A n i) :=
  Measurable.ite (measurableSet_cel hA n i) measurable_const measurable_const

/-- The bound for a given `x`: the mean of `Fq` under the law with the force `-4` at `x`. -/
def Kx (g : Curve → ℝ≥0∞) (k r C : ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal C * (ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * ∫⁻ b, Fq g (pl n x) b ∂stageLaw k (pw r x))

/-- The density at the label `v`, as a function of the sample and of `x`. -/
def den (β k r C : ℝ) (v : ℝ≥0) (a : Stage) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal C * martE k r x (drv a) (tau β a v)

theorem measurable_den (v : ℝ≥0) : Measurable fun p : Stage × ℝ => den β k r C v p.1 p.2 :=
  (measurable_martE (X := fun p : Stage × ℝ => p.2) measurable_snd (measurable_drv.comp measurable_fst) ((measurable_tau' β v).comp measurable_fst)).const_mul _

theorem measurable_den_x (v : ℝ≥0) (a : Stage) : Measurable fun x => den β k r C v a x :=
  (measurable_martE (X := fun x : ℝ => x) measurable_id (measurable_const (a := drv a)) (measurable_const (a := tau β a v))).const_mul _

theorem measurable_den_a (v : ℝ≥0) (x : ℝ) : Measurable fun a => den β k r C v a x :=
  (measurable_martE (X := fun _ : Stage => x) measurable_const measurable_drv (measurable_tau' β v)).const_mul _

/-- One label, for a given `x`. -/
theorem lab_x (hk : 0 < k) (hr : -2 < r) (hae : ∀ᵐ a ∂stageLaw k (fw r), Gd β ℓ a) (hg : Measurable g) (h0 : 0 < q) (hqx : q < x) (M j : ℕ) :
    ∫⁻ a, Fj g β q M j a * den β k r C (gr M j) a x ∂stageLaw k (fw r) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * ∫⁻ b, Fj g β q M j b ∂stageLaw k (pw r x)) := by
  have hm : Measurable fun a => martE k r x (drv a) (tau β a (gr M j)) := measurable_martE measurable_const measurable_drv (measurable_tau' β (gr M j))
  have e : ∀ a, Fj g β q M j a * den β k r C (gr M j) a x = ENNReal.ofReal C * (Fj g β q M j a * martE k r x (drv a) (tau β a (gr M j))) :=
    fun a => mul_left_comm _ _ _
  have h1 := one_label hk hr h0 hqx hg hae M j
  have h2 : ∫⁻ a, Fj g β q M j a * martE k r x (drv a) (tau β a (gr M j)) ∂stageLaw k (fw r) =
      ∫⁻ a, Fj g β q M j a * martE k r x (drv a) (cT ℓ a (gr M j)) ∂stageLaw k (fw r) := lintegral_congr_ae (hae.mono fun a h => by
    show _ * martE k r x (drv a) (tau β a _) = _
    rw [tau_eq h])
  have h3 : ∫⁻ a, Fj g β q M j a * den β k r C (gr M j) a x ∂stageLaw k (fw r) =
      ENNReal.ofReal C * ∫⁻ a, Fj g β q M j a * martE k r x (drv a) (tau β a (gr M j)) ∂stageLaw k (fw r) :=
    (lintegral_congr e).trans (lintegral_const_mul _ ((measurable_Fj hg β q M j).mul hm))
  rw [h3, h2]
  exact mul_le_mul_right h1 _

/-- All labels, for a given `x`. -/
theorem labs_x (hk : 0 < k) (hr : -2 < r) (hae : ∀ᵐ a ∂stageLaw k (fw r), Gd β ℓ a) (hg : Measurable g) (h0 : 0 < q) (hqx : q < x) (M : ℕ) :
    ∑' j, ∫⁻ a, Fj g β q M j a * den β k r C (gr M j) a x ∂stageLaw k (fw r) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * ∫⁻ b, Fq g q b ∂stageLaw k (pw r x)) := by
  refine (ENNReal.tsum_le_tsum fun j => lab_x hk hr hae hg h0 hqx M j).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← lintegral_tsum fun j => (measurable_Fj hg β q M j).aemeasurable]
  exact mul_le_mul_right (mul_le_mul_right (lintegral_mono fun b => tsum_Fj_le g β q M b) _) _

/-- One label: the integral over `x` outside. -/
theorem swap_x (hk : 0 < k) (hC : 0 ≤ C) (hO : Occ k r C ℓ μ) (hae : ∀ᵐ a ∂μ, Gd β ℓ a) [SFinite μ] (hg : Measurable g) (h0 : 0 < q) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) (M j : ℕ) :
    ∫⁻ a, Fj g β q M j a * ∫⁻ s in Ioi (gr M j), φ (xi β a s) ∂Lev.leb ∂μ =
      ∫⁻ x in Ioi (0 : ℝ), φ x * ∫⁻ a, Fj g β q M j a * den β k r C (gr M j) a x ∂μ := by
  have hF := measurable_Fj hg β q M j
  have hjm : Measurable fun p : Stage × ℝ => Fj g β q M j p.1 * (φ p.2 * den β k r C (gr M j) p.1 p.2) :=
    (hF.comp measurable_fst).mul ((hφ.comp measurable_snd).mul (measurable_den _))
  have h1 : ∀ a, Fj g β q M j a * (∫⁻ x in Ioi (0 : ℝ), φ x * den β k r C (gr M j) a x) =
      ∫⁻ x in Ioi (0 : ℝ), Fj g β q M j a * (φ x * den β k r C (gr M j) a x) := fun a =>
    (lintegral_const_mul _ (hφ.mul (measurable_den_x _ a))).symm
  have h2 : ∀ x, ∫⁻ a, Fj g β q M j a * (φ x * den β k r C (gr M j) a x) ∂μ = φ x * ∫⁻ a, Fj g β q M j a * den β k r C (gr M j) a x ∂μ := fun x =>
    (lintegral_congr fun a => mul_left_comm _ _ _).trans (lintegral_const_mul _ (hF.mul (measurable_den_a _ x)))
  refine (occ hk hC hO hae h0 hg M j hφ).trans ((lintegral_congr h1).trans ?_)
  rw [lintegral_lintegral_swap (f := fun a x => Fj g β q M j a * (φ x * den β k r C (gr M j) a x)) hjm.aemeasurable]
  exact lintegral_congr h2

/-- One cell, all labels. -/
theorem one_cell (hk : 0 < k) (hr : -2 < r) (hC : 0 ≤ C) (hO : Occ k r C ℓ (stageLaw k (fw r))) (hae : ∀ᵐ a ∂stageLaw k (fw r), Gd β ℓ a)
    (hP : SFinite (stageLaw k (fw r))) (hg : Measurable g) {A : Set ℝ} (hA : MeasurableSet A) (n M i : ℕ) :
    ∑' j, ∫⁻ a, Fj g β (i / ((n : ℝ) + 1)) M j a * ∫⁻ s in Ioi (gr M j), cel A n i (xi β a s) ∂Lev.leb ∂stageLaw k (fw r) ≤
      ∫⁻ x in Ioi (0 : ℝ), cel A n i x * Kx g k r C n x := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have e : ∀ x, cel A n 0 x = 0 := fun x => ite_eq_right fun h => lt_irrefl _ h.2.2
    simp [e]
  have hq : (0 : ℝ) < i / ((n : ℝ) + 1) := by positivity
  set q : ℝ := i / ((n : ℝ) + 1) with hqd
  have hφ := measurable_cel hA n i
  have hm : ∀ j, Measurable fun x => cel A n i x * ∫⁻ a, Fj g β q M j a * den β k r C (gr M j) a x ∂stageLaw k (fw r) := fun j =>
    hφ.mul (Measurable.lintegral_prod_left' (f := fun p : Stage × ℝ => Fj g β q M j p.1 * den β k r C (gr M j) p.1 p.2)
      (((measurable_Fj hg β q M j).comp measurable_fst).mul (measurable_den _)))
  refine (tsum_congr fun j => swap_x hk hC hO hae hg hq hφ M j).le.trans ?_
  rw [← lintegral_tsum fun j => (hm j).aemeasurable]
  refine lintegral_mono fun x => ?_
  show ∑' j, cel A n i x * _ ≤ _
  rw [ENNReal.tsum_mul_left]
  by_cases hc : x ∈ A ∧ idx n x = i ∧ 0 < i
  · refine mul_le_mul_right ?_ _
    have e2 : pl n x = q := by unfold pl; rw [hc.2.1]
    have hx : 0 < x := by
      by_contra hx
      have h2 : ⌈((n : ℝ) + 1) * x⌉₊ = 0 := Nat.ceil_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hx))
      have h3 := hc.2.1
      unfold idx at h3; omega
    have hqx : q < x := by rw [← e2]; exact (pl_lt n hx).1
    unfold Kx; rw [e2]
    exact labs_x hk hr hae hg hq hqx M
  · rw [show cel A n i x = 0 from ite_eq_right hc, zero_mul]; exact zero_le

/-- **All cells and all labels.** -/
theorem cells (hk : 0 < k) (hr : -2 < r) (hC : 0 ≤ C) (hO : Occ k r C ℓ (stageLaw k (fw r))) (hae : ∀ᵐ a ∂stageLaw k (fw r), Gd β ℓ a)
    (hP : SFinite (stageLaw k (fw r))) (hg : Measurable g) {A : Set ℝ} (hA : MeasurableSet A) (n M : ℕ) :
    ∑' i : ℕ, ∑' j, ∫⁻ a, Fj g β (i / ((n : ℝ) + 1)) M j a * ∫⁻ s in Ioi (gr M j), cel A n i (xi β a s) ∂Lev.leb ∂stageLaw k (fw r) ≤
      ∫⁻ x in Ioi (0 : ℝ) ∩ A, Kx g k r C n x := by
  refine (ENNReal.tsum_le_tsum fun i => one_cell hk hr hC hO hae hP hg hA n M i).trans ?_
  have e : ∀ i, ∫⁻ x in Ioi (0 : ℝ), cel A n i x * Kx g k r C n x = ∫⁻ x in Ioi (0 : ℝ) ∩ {x | x ∈ A ∧ idx n x = i ∧ 0 < i}, Kx g k r C n x := fun i => by
    rw [inter_comm, ← Measure.restrict_restrict (measurableSet_cel hA n i), ← lintegral_indicator (measurableSet_cel hA n i)]
    refine lintegral_congr fun x => ?_
    by_cases hc : x ∈ A ∧ idx n x = i ∧ 0 < i
    · rw [show cel A n i x = 1 from ite_eq_left hc, one_mul, indicator_of_mem (show x ∈ {x | x ∈ A ∧ idx n x = i ∧ 0 < i} from hc)]
    · rw [show cel A n i x = 0 from ite_eq_right hc, zero_mul, indicator_of_notMem (show x ∉ {x | x ∈ A ∧ idx n x = i ∧ 0 < i} from hc)]
  simp only [e]
  rw [← lintegral_iUnion (fun i => measurableSet_Ioi.inter (measurableSet_cel hA n i)) fun i j hij => ?_]
  · refine lintegral_mono_set (iUnion_subset fun i x hx => ⟨hx.1, hx.2.1⟩)
  · exact disjoint_left.2 fun x hx hx' => hij (hx.2.2.1.symm.trans hx'.2.2.1)

end MoT.S15A22
