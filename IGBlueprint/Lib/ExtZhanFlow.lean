import IGBlueprint.Lib.ExtZhanReg
import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import QuantumZipper.Proofs.RS.RealAlive

/-! # The real Loewner flow to the right of the driver, and its complex extension

`X W x t = g_t(x) - W_t`, `D W x t = g_t'(x)`. All points of `(0, ∞)` are assumed to be alive
for ever (`Alive W`). The flow extends holomorphically to the disc of radius `1 / (16 A)` around
`x`, where `A` bounds `D / X` and `∫ D / X ^ 3`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap)

namespace IGBlueprint.Lib.ExtZhan

/-- A continuous driver started at `0` which swallows no positive point. -/
structure Alive (W : ℝ → ℝ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  sol : ∀ x : ℝ, 0 < x → ∀ T : ℝ, 0 ≤ T → ∃ u, IsForwardSol W (x : ℂ) T u

/-- The centred real flow. -/
def X (W : ℝ → ℝ) (x t : ℝ) : ℝ := (fwdMap W t (x : ℂ)).re

/-- The spatial derivative of the flow. -/
def D (W : ℝ → ℝ) (x t : ℝ) : ℝ := Real.exp (-∫ s in (0 : ℝ)..t, 2 / X W x s ^ 2)

variable {W : ℝ → ℝ} {x y t T : ℝ}

theorem isForwardSol_congr {z : ℂ} {u v : ℝ → ℂ} (hu : IsForwardSol W z T u)
    (h : EqOn v u (Icc 0 T)) : IsForwardSol W z T v := by
  refine ⟨hu.1.congr h, fun t ht => ?_⟩
  rw [h ht]
  refine ⟨(hu.2 t ht).1, ?_⟩
  rw [(hu.2 t ht).2]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [h ⟨hs.1, hs.2.trans ht.2⟩]

theorem Alive.isSol (h : Alive W) (hx : 0 < x) (hT : 0 ≤ T) :
    IsForwardSol W (x : ℂ) T (fun t => (X W x t : ℂ)) := by
  obtain ⟨u, hu⟩ := h.sol x hx T hT
  refine isForwardSol_congr hu fun t ht => ?_
  have h1 := InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hu ht
  have h2 := QuantumZipper.im_isForwardSol_real h.cont hT hu t ht
  apply Complex.ext <;> simp [X, h1, h2]

theorem Alive.fwdMap_eq (h : Alive W) (hx : 0 < x) (ht : 0 ≤ t) :
    fwdMap W t (x : ℂ) = (X W x t : ℂ) :=
  InteractingSLE.fwdMap_eq_of_isForwardSol h.cont (h.isSol hx ht) ⟨ht, le_rfl⟩

theorem Alive.X_pos (h : Alive W) (hx : 0 < x) (ht : 0 ≤ t) : 0 < X W x t := by
  have := QuantumZipper.re_pos_isForwardSol_real h.cont ht (h.isSol hx ht)
    (by rw [h.zero]; exact hx) t ⟨ht, le_rfl⟩
  simpa using this

theorem Alive.contOn (h : Alive W) (hx : 0 < x) : ContinuousOn (X W x) (Ici 0) := by
  intro t ht
  have h1 := (h.isSol hx (T := t + 1) (by linarith [mem_Ici.1 ht])).1 t
    ⟨ht, by linarith⟩
  have h2 := Complex.continuous_re.continuousAt.comp_continuousWithinAt h1
  have h3 : ContinuousWithinAt (X W x) (Icc 0 (t + 1)) t := by simpa [Function.comp_def] using h2
  refine h3.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

theorem Alive.X_eq (h : Alive W) (hx : 0 < x) (ht : 0 ≤ t) :
    X W x t = x - W t + ∫ s in (0 : ℝ)..t, 2 / X W x s := by
  have h1 := ((h.isSol hx ht).2 t ⟨ht, le_rfl⟩).2
  have h2 : (∫ s in (0 : ℝ)..t, (2 : ℂ) / (X W x s : ℂ)) =
      ((∫ s in (0 : ℝ)..t, 2 / X W x s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast; rfl
  rw [h2] at h1
  beta_reduce at h1
  exact_mod_cast h1

theorem Alive.X_zero (h : Alive W) (hx : 0 < x) : X W x 0 = x := by
  rw [h.X_eq hx le_rfl]; simp [h.zero]

/-- Continuity on `[0,∞)` gives interval integrability. -/
theorem intervalIntegrable_of_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable f volume a b := by
  refine (hf.mono fun s hs => ?_).intervalIntegrable
  exact (le_inf ha hb).trans hs.1

theorem Alive.contOn_div (h : Alive W) (hx : 0 < x) (c : ℝ) (n : ℕ) :
    ContinuousOn (fun s => c / X W x s ^ n) (Ici 0) :=
  continuousOn_const.div ((h.contOn hx).pow n) fun _ hs => pow_ne_zero _ (h.X_pos hx hs).ne'

theorem Alive.contOn_div_mul (h : Alive W) (hx : 0 < x) (hy : 0 < y) (c : ℝ) :
    ContinuousOn (fun s => c / (X W x s * X W y s)) (Ici 0) :=
  continuousOn_const.div ((h.contOn hx).mul (h.contOn hy)) fun _ hs =>
    mul_ne_zero (h.X_pos hx hs).ne' (h.X_pos hy hs).ne'

/-- The two-point identity. -/
theorem Alive.X_sub (h : Alive W) (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) :
    X W y t - X W x t = (y - x) * Real.exp (-∫ s in (0 : ℝ)..t, 2 / (X W y s * X W x s)) := by
  have h1 := QuantumZipper.FwdHolo.sol_sub_eq (h.isSol hx ht) (h.isSol hy ht) t ⟨ht, le_rfl⟩
  have h2 : (∫ s in (0 : ℝ)..t, (2 : ℂ) / ((X W y s : ℂ) * (X W x s : ℂ))) =
      ((∫ s in (0 : ℝ)..t, 2 / (X W y s * X W x s) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast; rfl
  rw [h2] at h1
  exact_mod_cast h1

theorem Alive.X_lt (h : Alive W) (hx : 0 < x) (hxy : x < y) (ht : 0 ≤ t) : X W x t < X W y t := by
  have h1 := h.X_sub hx (hx.trans hxy) ht
  have h2 : 0 < (y - x) * Real.exp (-∫ s in (0 : ℝ)..t, 2 / (X W y s * X W x s)) :=
    mul_pos (by linarith) (Real.exp_pos _)
  linarith

theorem Alive.X_le (h : Alive W) (hx : 0 < x) (hxy : x ≤ y) (ht : 0 ≤ t) : X W x t ≤ X W y t := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  · exact (h.X_lt hx hxy ht).le

theorem D_pos : 0 < D W x t := Real.exp_pos _

theorem Alive.contOn_primitive {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Ici 0) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  have h1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (uIcc 0 (t + 1)) :=
    intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_of_Ici hf le_rfl (by linarith : (0 : ℝ) ≤ t + 1)).1.congr_set_ae
        (by rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)]; exact Ioc_ae_eq_Icc.symm))
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at h1
  refine (h1 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

theorem Alive.contOn_D (h : Alive W) (hx : 0 < x) : ContinuousOn (D W x) (Ici 0) :=
  Real.continuous_exp.comp_continuousOn (Alive.contOn_primitive (h.contOn_div hx 2 2)).neg

/-- `A` controls the complex neighbourhood of `x` on `[0, T]`. -/
def Ctl (W : ℝ → ℝ) (x T A : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, D W x t / X W x t ≤ A ∧ ∫ s in (0 : ℝ)..t, D W x s / X W x s ^ 3 ≤ A

theorem Alive.contOn_Y3 (h : Alive W) (hx : 0 < x) :
    ContinuousOn (fun s => D W x s / X W x s ^ 3) (Ici 0) :=
  (h.contOn_D hx).div ((h.contOn hx).pow 3) fun _ hs => pow_ne_zero _ (h.X_pos hx hs).ne'

/-- A priori bound for a complex solution near the real point `x`. -/
theorem Alive.near_bound (h : Alive W) (hx : 0 < x) (hT : 0 ≤ T) {A : ℝ} (hA : Ctl W x T A)
    {z : ℂ} (hz : ‖z - x‖ * A ≤ 1 / 16) {v : ℝ → ℂ} (hv : IsForwardSol W z T v) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖v t - X W x t‖ ≤ 2 * ‖z - x‖ * D W x t := by
  have hsol := h.isSol hx hT
  have hid := QuantumZipper.FwdHolo.sol_sub_eq hsol hv
  set c := ‖z - x‖ with hc
  rcases (norm_nonneg (z - x)).eq_or_lt with h0 | hc0
  · intro t ht
    have : z - x = 0 := norm_eq_zero.1 h0.symm
    rw [hid t ht, this]; simp [hc, ← h0]
  rw [← hc] at hc0
  set g : ℝ → ℝ := fun t => ‖v t - X W x t‖ / D W x t with hg
  have hgc : ContinuousOn g (Icc 0 T) :=
    ((hv.1.sub hsol.1).norm).div ((h.contOn_D hx).mono Icc_subset_Ici_self) fun _ _ => D_pos.ne'
  suffices H : ∀ t ∈ Icc (0 : ℝ) T, g t < 2 * c by
    intro t ht
    have := H t ht
    rw [hg, div_lt_iff₀ D_pos] at this
    exact this.le
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hgt₁⟩ := hcon
  have hcl : IsClosed (Icc (0 : ℝ) T ∩ g ⁻¹' Ici (2 * c)) :=
    hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcomp : IsCompact (Icc (0 : ℝ) T ∩ g ⁻¹' Ici (2 * c)) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨τ, ⟨hτ, hgτ⟩, hmin⟩ := hcomp.exists_isMinOn ⟨t₁, ht₁, hgt₁⟩ continuousOn_id
  have hlt : ∀ s ∈ Icc (0 : ℝ) T, s < τ → g s < 2 * c := by
    intro s hs hsτ
    by_contra hh
    push Not at hh
    exact absurd (hmin ⟨hs, hh⟩) (not_le.2 hsτ)
  -- the exponent
  have hsub : ∀ s ∈ Icc (0 : ℝ) τ, s ∈ Icc (0 : ℝ) T := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
  have hF1 : ContinuousOn (fun s => (2 : ℂ) / (v s * X W x s)) (Icc 0 τ) := by
    refine continuousOn_const.div ((hv.1.mono hsub).mul (hsol.1.mono hsub)) fun s hs => ?_
    exact mul_ne_zero (hv.2 s (hsub s hs)).1 (hsol.2 s (hsub s hs)).1
  have hF1i : IntervalIntegrable (fun s => (2 : ℂ) / (v s * X W x s)) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hτ.1]
  have hre : (∫ s in (0 : ℝ)..τ, (2 : ℂ) / (v s * X W x s)).re =
      ∫ s in (0 : ℝ)..τ, ((2 : ℂ) / (v s * X W x s)).re :=
    (intervalIntegral.intervalIntegral_re hF1i).symm
  have hF1r : IntervalIntegrable (fun s => ((2 : ℂ) / (v s * X W x s)).re) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hτ.1]
    exact Complex.continuous_re.comp_continuousOn hF1
  have hF2 := intervalIntegrable_of_Ici (h.contOn_div hx 2 2) le_rfl hτ.1
  have hF3 := (intervalIntegrable_of_Ici (h.contOn_Y3 hx) le_rfl hτ.1).const_mul (8 * c)
  have hval : g τ = c * Real.exp (∫ s in (0 : ℝ)..τ,
      (2 / X W x s ^ 2 - ((2 : ℂ) / (v s * X W x s)).re)) := by
    rw [hg]
    simp only
    rw [hid τ hτ, norm_mul, Complex.norm_exp, Complex.neg_re, hre, D, mul_div_assoc,
      ← Real.exp_sub, intervalIntegral.integral_sub hF2 hF1r]
    congr 2; ring
  have hexp : (∫ s in (0 : ℝ)..τ, (2 / X W x s ^ 2 - ((2 : ℂ) / (v s * X W x s)).re)) ≤ 1 / 2 := by
    have h1 : (∫ s in (0 : ℝ)..τ, (2 / X W x s ^ 2 - ((2 : ℂ) / (v s * X W x s)).re)) ≤
        ∫ s in (0 : ℝ)..τ, 8 * c * (D W x s / X W x s ^ 3) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hτ.1 (hF2.sub hF1r) hF3 fun s hs => ?_
      have hsT := hsub s (Ioo_subset_Icc_self hs)
      have hXp := h.X_pos hx hs.1.le
      have hDp : 0 < D W x s := D_pos
      have hgs := hlt s hsT hs.2
      rw [hg, div_lt_iff₀ hDp] at hgs
      have hAs := (hA s hsT).1
      have hsmall : 2 * c * D W x s ≤ X W x s / 2 := by
        rw [div_le_iff₀ hXp] at hAs
        nlinarith [mul_le_mul_of_nonneg_left hAs hc0.le, mul_le_mul_of_nonneg_right hz hXp.le]
      have hvn : X W x s / 2 ≤ ‖v s‖ := by
        have h3 : ‖(X W x s : ℂ)‖ = X W x s := by
          rw [Complex.norm_real, Real.norm_of_nonneg hXp.le]
        have h4 := norm_sub_norm_le (X W x s : ℂ) (v s)
        rw [h3, norm_sub_rev] at h4
        linarith
      have hvp : 0 < ‖v s‖ := by linarith [half_pos hXp]
      have hv0 : v s ≠ 0 := norm_pos_iff.1 hvp
      have hX0 : (X W x s : ℂ) ≠ 0 := by exact_mod_cast hXp.ne'
      have e1 : 2 / X W x s ^ 2 - ((2 : ℂ) / (v s * X W x s)).re =
          ((2 : ℂ) * (v s - X W x s) / (X W x s ^ 2 * v s)).re := by
        have : ((2 / X W x s ^ 2 : ℝ) : ℂ) - (2 : ℂ) / (v s * X W x s) =
            (2 : ℂ) * (v s - X W x s) / (X W x s ^ 2 * v s) := by
          push_cast; field_simp
        rw [← this, Complex.sub_re, Complex.ofReal_re]
      rw [e1]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hXp.le,
        Complex.norm_ofNat]
      calc 2 * ‖v s - X W x s‖ / (X W x s ^ 2 * ‖v s‖)
          ≤ 2 * (2 * c * D W x s) / (X W x s ^ 2 * (X W x s / 2)) := by
            gcongr
        _ = 8 * c * (D W x s / X W x s ^ 3) := by field_simp; ring
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := (hA τ hτ).2
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  have h5 : Real.exp (1 / 2) < 2 := by
    have h6 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h6
  have h7 : g τ < 2 * c := by
    rw [hval]
    have := (Real.exp_le_exp.2 hexp).trans_lt h5
    nlinarith
  exact absurd hgτ (not_le.2 h7)

end IGBlueprint.Lib.ExtZhan
