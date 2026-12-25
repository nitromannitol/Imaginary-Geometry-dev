import IGBlueprint.Lib.N8_2FarSetup
import MoT.Pf.S02_B6b
import MoT.S15A22A

/-!
# 15.A1, part A: shift and scaling of the functionals of the driver

* `aft T w`: the driver after `T`. At a contact `T` the images after `T` are those of the driver `aft T w`, from the image at `T` (`gp_aft`, `gap0_aft`).
* `dil c w = c w(c^{-2} ·)`: the dilated driver; `gp_dil`, `gap0_dil`.
* `gp_le_self`: the gap of `x` never exceeds `x`.
* `Tv β s w`: the right inverse of the clock, as a functional of the driver. `Ck β w`: the clock exists. `Tv_aft`, `Tv_dil`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.S15A22
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow InteractingSLE.Sec5.Prop59NodeTree InteractingSLE.Sec5.CrossCond.StagedRepLater

variable {w : Dr} {x β c : ℝ} {T t s v r : ℝ≥0}

/-! ## The driver after a time -/

/-- The driver after the time `T`, from `0`. -/
def aft (T : ℝ≥0) (w : Dr) : Dr := ⟨fun t => w (T + t) - w T, (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

theorem aft_apply (T : ℝ≥0) (w : Dr) (t : ℝ≥0) : aft T w t = w (T + t) - w T := rfl

theorem im_aft (x : ℝ) (w : Dr) (T t : ℝ≥0) : im (im x w T - w T) (aft T w) t = im x w (T + t) - w T := by
  have h := rightImg_shiftDrv (continuous_rl w) T.coe_nonneg t.coe_nonneg x
  rw [rl_coe] at h
  rw [im_apply, im_apply, im_apply, NNReal.coe_add, ← h]
  refine InteractingSLE.Supp8.GB6.rightImg_congr (continuous_shiftDrv (continuous_rl w) T) t.coe_nonneg fun u hu => ?_
  show w (T + u.toNNReal) - w T = w ((T : ℝ) + u).toNNReal - w (T : ℝ).toNNReal
  rw [Real.toNNReal_add T.coe_nonneg hu.1, Real.toNNReal_coe]

variable (hT : gap0 w T = 0)
include hT

theorem im_at : im 0 w T = w T := by rw [gap0_apply] at hT; linarith

theorem gp_at (x : ℝ) : gp x w T = im x w T - w T := by rw [gp_apply, im_at hT]

theorem gp_aft (x : ℝ) (t : ℝ≥0) : gp (gp x w T) (aft T w) t = gp x w (T + t) := by
  have h0 := im_aft 0 w T t
  rw [im_at hT, sub_self] at h0
  rw [gp_apply, gp_at hT, im_aft, h0, gp_apply]; ring

theorem gap0_aft (t : ℝ≥0) : gap0 (aft T w) t = gap0 w (T + t) := by
  have h0 := im_aft 0 w T t
  rw [im_at hT, sub_self] at h0
  rw [gap0_apply, h0, aft_apply, gap0_apply]; ring

theorem zeros_aft : {t | gap0 (aft T w) t = 0} = Lev.shiftSet {t | gap0 w t = 0} T := by
  ext t; simp only [Lev.shiftSet, mem_ofPred_eq, gap0_aft hT]

omit hT

/-! ## Dilations -/

/-- The driver dilated by `c`: `c w(c^{-2} ·)`. -/
def dil (c : ℝ≥0) (w : Dr) : Dr := ⟨fun t => c * w ((c ^ 2)⁻¹ * t), continuous_const.mul (w.continuous.comp (continuous_const.mul continuous_id))⟩

theorem im_dil {c : ℝ≥0} (hc : 0 < c) (x : ℝ) (w : Dr) (t : ℝ≥0) : im (c * x) (dil c w) (c ^ 2 * t) = c * im x w t := by
  have h := rightImg_scale (continuous_rl w) (NNReal.coe_pos.2 hc) x t.coe_nonneg
  rw [im_apply, im_apply, ← h, NNReal.coe_mul, NNReal.coe_pow]
  refine InteractingSLE.Supp8.GB6.rightImg_congr (continuous_scD (continuous_rl w) c) (by positivity) fun u hu => ?_
  show (c : ℝ) * w ((c ^ 2)⁻¹ * u.toNNReal) = c * w (u / (c : ℝ) ^ 2).toNNReal
  congr 2
  rw [div_eq_inv_mul, Real.toNNReal_mul (by positivity)]
  congr 1
  rw [Real.toNNReal_inv, Real.toNNReal_pow c.coe_nonneg, Real.toNNReal_coe]

theorem gp_dil {c : ℝ≥0} (hc : 0 < c) (x : ℝ) (w : Dr) (t : ℝ≥0) : gp (c * x) (dil c w) (c ^ 2 * t) = c * gp x w t := by
  have h0 := im_dil hc 0 w t
  rw [mul_zero] at h0
  rw [gp_apply, gp_apply, im_dil hc, h0]; ring

theorem gap0_dil {c : ℝ≥0} (hc : 0 < c) (w : Dr) (t : ℝ≥0) : gap0 (dil c w) (c ^ 2 * t) = c * gap0 w t := by
  have h0 := im_dil hc 0 w t
  rw [mul_zero] at h0
  rw [gap0_apply, gap0_apply, h0]
  show _ - (c : ℝ) * w ((c ^ 2)⁻¹ * (c ^ 2 * t)) = _
  rw [inv_mul_cancel_left₀ (by positivity)]; ring

/-! ## The gap decreases -/

theorem gp_le_self (hx : 0 ≤ x) (w : Dr) (t : ℝ≥0) : gp x w t ≤ x := by
  rcases eq_or_ne (gp x w t) 0 with h | h
  · rw [h]; exact hx
  have hx : 0 < x := lt_of_le_of_ne hx fun e => h (by rw [← e]; exact sub_self _)
  have hc := continuous_rl w
  have ha := alive_of_gp hx h
  rw [gp_apply, sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (imgSet_nonempty hc 0 t.coe_nonneg) ?_
  rintro _ ⟨y, hy, hya, rfl⟩
  rw [im_apply, rightImg_eq_gImg hc t.coe_nonneg ha]
  rcases lt_trichotomy y x with h1 | h1 | h1
  · have := (cflow_lt_and_sub_le hc hya h1 t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).2
    simp only [gImg]; linarith
  · rw [h1]; linarith
  · have := (cflow_lt_and_sub_le hc ha h1 t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
    simp only [gImg]; linarith

/-! ## The clock -/

/-- The right inverse of the local time, read from the driver. -/
def Tv (β : ℝ) (s : ℝ≥0) (w : Dr) : ℝ≥0 := S08I.inv β s (gap0 w)

/-- `ℓ` is the clock of the contacts of `w`. -/
structure Ck (β : ℝ) (w : Dr) (ℓ : ℝ≥0 → ℝ≥0) : Prop where
  clock : Lev.IsClock {t | gap0 w t = 0} ℓ
  gap : Lev.GapClock β {t | gap0 w t = 0} ℓ

variable {ℓ : ℝ≥0 → ℝ≥0}

theorem Tv_eq (h : Ck β w ℓ) (s : ℝ≥0) : Tv β s w = Lev.invR ℓ s := S08I.inv_eq h.gap h.clock.cont h.clock.top

theorem gap0_Tv (h : Ck β w ℓ) (s : ℝ≥0) : gap0 w (Tv β s w) = 0 := by rw [Tv_eq h]; exact (S08I.invR_spec h.clock s).2

theorem ell_Tv (h : Ck β w ℓ) (s : ℝ≥0) : ℓ (Tv β s w) = s := by rw [Tv_eq h]; exact (S08I.invR_spec h.clock s).1

theorem Tv_mono (h : Ck β w ℓ) (hst : s ≤ t) : Tv β s w ≤ Tv β t w := by
  rw [Tv_eq h, Tv_eq h]; exact (Pf.S02_B6b.strictMono_invR h.clock).monotone hst

/-- The clock after `T_v`. -/
theorem Tv_aft (h : Ck β w ℓ) (v r : ℝ≥0) : Tv β r (aft (Tv β v w) w) = Tv β (v + r) w - Tv β v w := by
  set T := Tv β v w with hTdef
  have hT : gap0 w T = 0 := gap0_Tv h v
  have hl : ℓ T = v := ell_Tv h v
  have h1 := Pf.S02_B6b.gapClock_shift h.gap h.clock.mono (show T ∈ {t | gap0 w t = 0} from hT)
  rw [← zeros_aft hT] at h1
  have hc : Continuous fun t => ℓ (T + t) - ℓ T := (h.clock.cont.comp (continuous_const.add continuous_id)).sub continuous_const
  have ht : Tendsto (fun t => ℓ (T + t) - ℓ T) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h.clock.top.eventually_ge_atTop (b + ℓ T)] with t ht
    exact le_tsub_of_add_le_right (ht.trans (h.clock.mono le_add_self))
  have e : Tv β r (aft T w) = Lev.invR (fun t => ℓ (T + t) - ℓ T) r := S08I.inv_eq h1 hc ht
  rw [e, Tv_eq h (v + r)]
  have hTR : T ≤ Lev.invR ℓ (v + r) := by rw [← Tv_eq h]; exact Tv_mono h le_self_add
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu => csInf_le (OrderBot.bddBelow _) ?_
    show r < ℓ (T + u) - ℓ T
    have h2 : Lev.invR ℓ (v + r) < T + u := by
      have := tsub_lt_iff_left hTR |>.1 hu
      exact this
    obtain ⟨z, hz, hzu⟩ := exists_lt_of_csInf_lt (h.clock.top.eventually_gt_atTop (v + r)).exists h2
    rw [hl, lt_tsub_iff_left]
    exact lt_of_lt_of_le hz (h.clock.mono hzu.le)
  · refine le_csInf (ht.eventually_gt_atTop r).exists fun u hu => ?_
    have hu : r < ℓ (T + u) - ℓ T := hu
    rw [hl, lt_tsub_iff_left] at hu
    rw [tsub_le_iff_left]
    exact csInf_le (OrderBot.bddBelow _) hu

/-! ### Scaling of the clock -/

theorem gapCount_dil {F : Set ℝ≥0} {c : ℝ≥0} (hc : 0 < c) (δ : ℝ) (t : ℝ≥0) :
    Lev.gapCount ((fun u => c * u) ⁻¹' F) δ t = Lev.gapCount F (c * δ) (c * t) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  unfold Lev.gapCount
  refine Set.ncard_congr (fun g _ => (c * g.1, c * g.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨g, h1, h2⟩
    refine ⟨⟨mul_lt_mul_of_pos_left g.lt hc, g.left, g.right, fun u hu hF => ?_⟩, mul_le_mul_right h1 c, ?_⟩
    · refine g.empty (c⁻¹ * u) ⟨?_, ?_⟩ (by show c * (c⁻¹ * u) ∈ F; rw [mul_inv_cancel_left₀ hc.ne']; exact hF)
      · have := hu.1; dsimp only at this ⊢; rw [lt_inv_mul_iff₀ hc]; exact this
      · have := hu.2; dsimp only at this ⊢; rw [inv_mul_lt_iff₀ hc]; exact this
    · dsimp only at h2 ⊢; push_cast; rw [← mul_sub]; exact mul_lt_mul_of_pos_left h2 hc'
  · rintro ⟨a, b⟩ ⟨a', b'⟩ - - e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (mul_left_cancel₀ hc.ne' e1) (mul_left_cancel₀ hc.ne' e2)
  · rintro ⟨a, b⟩ ⟨g, h1, h2⟩
    refine ⟨(c⁻¹ * a, c⁻¹ * b), ⟨⟨mul_lt_mul_of_pos_left g.lt (inv_pos.2 hc), ?_, ?_, fun u hu hF => ?_⟩, ?_, ?_⟩, ?_⟩
    · show c * (c⁻¹ * a) ∈ F; rw [mul_inv_cancel_left₀ hc.ne']; exact g.left
    · show c * (c⁻¹ * b) ∈ F; rw [mul_inv_cancel_left₀ hc.ne']; exact g.right
    · refine g.empty (c * u) ⟨?_, ?_⟩ hF
      · have := hu.1; dsimp only at this ⊢; rwa [inv_mul_lt_iff₀ hc] at this
      · have := hu.2; dsimp only at this ⊢; rwa [lt_inv_mul_iff₀ hc] at this
    · dsimp only at h1 ⊢; rwa [inv_mul_le_iff₀ hc]
    · dsimp only at h2 ⊢; push_cast; rw [← mul_sub, lt_inv_mul_iff₀ hc']; exact h2
    · simp only [mul_inv_cancel_left₀ hc.ne']

theorem gapClock_dil {F : Set ℝ≥0} {c : ℝ≥0} (hc : 0 < c) (h : Lev.GapClock β F ℓ) :
    Lev.GapClock β ((fun u => c * u) ⁻¹' F) fun t => (c ^ β)⁻¹ * ℓ (c * t) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have hcb : (0 : ℝ) < (c : ℝ) ^ β := Real.rpow_pos_of_pos hc' _
  have hm : Tendsto (fun δ : ℝ => (c : ℝ) * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun δ hδ => mul_pos hc' hδ⟩
    have : Tendsto (fun δ : ℝ => (c : ℝ) * δ) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  unfold Lev.GapClock at h ⊢
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_
  obtain ⟨U, hU, hev⟩ := Metric.tendstoLocallyUniformly_iff.1 h (ε * (c : ℝ) ^ β) (mul_pos hε hcb) (c * x)
  refine ⟨(fun t => c * t) ⁻¹' U, (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hU, ?_⟩
  filter_upwards [hm.eventually hev, self_mem_nhdsWithin] with δ h1 hδ y hy
  have h2 := h1 (c * y) hy
  have hδ : 0 < δ := hδ
  rw [Real.dist_eq] at h2 ⊢
  have e : (((c ^ β)⁻¹ * ℓ (c * y) : ℝ≥0) : ℝ) - Real.Gamma (1 - β) * δ ^ β * Lev.gapCount ((fun u => c * u) ⁻¹' F) δ y =
      ((c : ℝ) ^ β)⁻¹ * (ℓ (c * y) - Real.Gamma (1 - β) * (c * δ) ^ β * Lev.gapCount F (c * δ) (c * y)) := by
    rw [gapCount_dil hc, Real.mul_rpow hc'.le hδ.le]
    push_cast
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hcb), inv_mul_lt_iff₀ hcb]
  exact h2.trans_eq (mul_comm _ _)

/-- **The clock of the dilated driver.** -/
theorem Tv_dil {c : ℝ≥0} (hc : 0 < c) (h : Ck β w ℓ) (s : ℝ≥0) : Tv β s w = (c ^ 2)⁻¹ * Tv β (c ^ (2 * β) * s) (dil c w) := by
  have hc2 : 0 < (c ^ 2)⁻¹ := by positivity
  have hF : {t | gap0 (dil c w) t = 0} = (fun u => (c ^ 2)⁻¹ * u) ⁻¹' {t | gap0 w t = 0} := by
    ext t
    have := gap0_dil hc w ((c ^ 2)⁻¹ * t)
    rw [mul_inv_cancel_left₀ (by positivity)] at this
    simp only [mem_ofPred_eq, mem_preimage, this, mul_eq_zero, NNReal.coe_eq_zero, hc.ne', false_or]
  have h1 := gapClock_dil hc2 h.gap
  rw [← hF] at h1
  set k : ℝ≥0 := (((c ^ 2)⁻¹) ^ β)⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 (NNReal.rpow_pos hc2)
  have hke : k = c ^ (2 * β) := by
    rw [hk, NNReal.inv_rpow, inv_inv, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]; norm_num
  have hcont : Continuous fun t => k * ℓ ((c ^ 2)⁻¹ * t) := continuous_const.mul (h.clock.cont.comp (continuous_const.mul continuous_id))
  have ht : Tendsto (fun t => k * ℓ ((c ^ 2)⁻¹ * t)) atTop atTop :=
    (h.clock.top.comp (tendsto_id.const_mul_atTop hc2)).const_mul_atTop hk0
  have e : Tv β (c ^ (2 * β) * s) (dil c w) = Lev.invR (fun t => k * ℓ ((c ^ 2)⁻¹ * t)) (c ^ (2 * β) * s) := S08I.inv_eq h1 hcont ht
  rw [e, Tv_eq h, ← hke]
  have hne : {t | k * s < k * ℓ ((c ^ 2)⁻¹ * t)}.Nonempty := (ht.eventually_gt_atTop _).exists
  refine le_antisymm ?_ ?_
  · rw [le_inv_mul_iff₀ (by positivity)]
    refine le_csInf hne fun t htm => ?_
    have htm : s < ℓ ((c ^ 2)⁻¹ * t) := lt_of_mul_lt_mul_left htm hk0.le
    rw [← le_inv_mul_iff₀ (by positivity)]
    exact csInf_le (OrderBot.bddBelow _) htm
  · refine le_csInf (h.clock.top.eventually_gt_atTop s).exists fun t htm => ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    refine csInf_le (OrderBot.bddBelow _) ?_
    show k * s < k * ℓ ((c ^ 2)⁻¹ * (c ^ 2 * t))
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact mul_lt_mul_of_pos_left htm hk0

end MoT.S15A1
