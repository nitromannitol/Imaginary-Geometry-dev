import IGBlueprint.Lib.N8_1FinBack
import IGBlueprint.Lib.N8_2FinRst
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N53_4FinOwn
import IGBlueprint.Lib.N50_2FinHuf
import IGBlueprint.Lib.N50_2FinSwt

/-!
# Node 50.2, step `LastStep`: dilated stages

`good_same`: a full stage is determined by its path. `scaled_good`: if the path of `b` is the dilated path of `a`, then `b` is the dilated stage.
`fut_scaled`: the lifted futures of the two stages; `swE_scaled`: the swallowing times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N8_1Fin (Scaled)

variable {a b : Stage} {s : ℝ≥0} {T : ℝ≥0}

/-- **A full stage is determined by its path.** -/
theorem good_same (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (h : a.path = b.path) : a.η = b.η ∧ a.W = b.W := by
  obtain ⟨Φ, C⟩ := N53_4Fin.exists_clk ha h
  obtain ⟨Φ', C'⟩ := N53_4Fin.exists_clk hb rfl
  have key : ∀ x, Φ x = Φ' x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [C.zero, C'.zero]
    have hx' : 0 < x := pos_iff_ne_zero.2 hx
    have h0 : 0 < Φ x := by rw [← C.zero]; exact C.mono hx'
    obtain ⟨y, hy⟩ := C'.surj (Φ x) ⟨h0.le, C.lt x⟩
    have hy0 : 0 < y := pos_iff_ne_zero.2 fun e => by rw [e, C'.zero] at hy; exact h0.ne hy
    have h1 := (C.fits x hx').cap
    have h2 := (C'.fits y hy0).cap
    rw [hy] at h2
    rw [← hy, ← h2.symm.trans h1]
  have hη : a.η = b.η := funext fun x => OnePoint.coe_injective ((C.run x).symm.trans ((congrArg _ (key x)).trans (C'.run x)))
  refine ⟨hη, funext fun t => ?_⟩
  exact N4_5CapacityRead.driver_eq_before_end ha.1 hb.1 ha.2.2.1.1 hb.2.2.1.1 ha.2.2.2 hb.2.2.2 (ha.2.1.trans hb.2.1.symm) (fun x _ => congrFun hη x)
    (show (t : ℝ≥0∞) < a.life by rw [ha.2.1]; exact ENNReal.coe_lt_top)

theorem sdil_good {c : ℝ≥0} (hc : c ≠ 0) (ha : a ∈ GoodSt) : N61_1.sdil c a ∈ GoodSt := by
  refine ⟨N61_1.generated_sdil hc ha.1, ?_, ⟨N61_1.continuous_dil c ha.2.2.1.1, fun s i => N61_1.continuous_dil c (ha.2.2.1.2 s i)⟩, ?_⟩
  · show a.life / c = ⊤
    rw [ha.2.1]; exact ENNReal.top_div_coe
  · show (√(c : ℝ))⁻¹ * a.W (c * 0) = 0
    rw [mul_zero, ha.2.2.2, mul_zero]

theorem sq_ne (hs : 0 < s) : (s ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hs.ne')

theorem rt_inv : (√(((s ^ 2)⁻¹ : ℝ≥0) : ℝ))⁻¹ = s := by
  rw [NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, Real.sqrt_sq s.coe_nonneg, inv_inv]

theorem sdil_path (hs : 0 < s) (ha : a ∈ GoodSt) : (N61_1.sdil (s ^ 2)⁻¹ a).path = a.path.map (dilation s) := by
  rw [N61_1.path_sdil (sq_ne hs) ha.1, rt_inv]

/-- **The stage with the dilated path is the dilated stage.** -/
theorem scaled_good (hs : 0 < s) (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (h : b.path = a.path.map (dilation s)) : Scaled s a b := by
  obtain ⟨h1, h2⟩ := good_same hb (sdil_good (sq_ne hs) ha) (h.trans (sdil_path hs ha).symm)
  have e : ∀ t : ℝ≥0, (s ^ 2)⁻¹ * (s ^ 2 * t) = t := fun t => by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · rw [ha.2.1, hb.2.1, ENNReal.mul_top (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hs.ne'))]
  · rw [h1]
    show (((√(((s ^ 2)⁻¹ : ℝ≥0) : ℝ))⁻¹ : ℝ) : ℂ) * a.η ((s ^ 2)⁻¹ * (s ^ 2 * t)) = _
    rw [e, rt_inv]
  · rw [h2]
    show (√(((s ^ 2)⁻¹ : ℝ≥0) : ℝ))⁻¹ * a.W ((s ^ 2)⁻¹ * (s ^ 2 * t)) = _
    rw [e, rt_inv]

/-- **The lifted futures of scaled stages.** -/
theorem fut_scaled (hs : 0 < s) (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (h : Scaled s a b) (hT : 0 < T) :
    b.liftedFuture (s ^ 2 * T) = (a.liftedFuture T).map (dilation s) := by
  obtain ⟨e, he, heW, -⟩ := N8_2Fin.exists_rest ha hT
  have hE : a.liftedFuture T = e.path := by
    refine N4_6Lifted.liftedFuture_eq ha.1 he.1 ha.2.2.1.1 he.2.2.1.1 ha.2.2.2 he.2.2.2 hT (by rw [ha.2.1]; exact ENNReal.coe_lt_top)
      (by rw [ha.2.1, he.2.1]; exact ENNReal.top_sub_coe.symm) fun t _ => ?_
    rw [heW]; rfl
  have hg := sdil_good (sq_ne hs) he
  have hT' : 0 < s ^ 2 * T := mul_pos (pow_pos hs 2) hT
  rw [hE, ← sdil_path hs he]
  refine N4_6Lifted.liftedFuture_eq hb.1 hg.1 hb.2.2.1.1 hg.2.2.1.1 hb.2.2.2 hg.2.2.2 hT' (by rw [hb.2.1]; exact ENNReal.coe_lt_top)
    (by rw [hb.2.1, hg.2.1]; exact ENNReal.top_sub_coe.symm) fun t _ => ?_
  have e0 : t = s ^ 2 * ((s ^ 2)⁻¹ * t) := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
  have e1 : s ^ 2 * T + t = s ^ 2 * (T + (s ^ 2)⁻¹ * t) := by rw [mul_add, ← e0]
  show (√(((s ^ 2)⁻¹ : ℝ≥0) : ℝ))⁻¹ * e.W ((s ^ 2)⁻¹ * t) = _
  rw [rt_inv, e1, h.W, h.W, heW]
  show (s : ℝ) * (a.W (T + (s ^ 2)⁻¹ * t) - a.W T) = _
  ring

theorem hull_scaled (hs : 0 < s) (h : Scaled s a b) (t : ℝ≥0) (y : ℂ) : (s : ℂ) * y ∈ b.toDrive.hull (s ^ 2 * t) ↔ y ∈ a.toDrive.hull t := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hi : 0 < (s : ℝ)⁻¹ := inv_pos.2 hs'
  show _ ∈ QuantumZipper.fwdHull b.toDrive.realDriver _ ↔ _ ∈ QuantumZipper.fwdHull a.toDrive.realDriver _
  rw [N8_1Fin.scaled_driver hs h, QuantumZipper.LoewnerAlgebra.mem_fwdHull_scale_iff _ hi (NNReal.coe_nonneg _)]
  have e1 : (((s : ℝ)⁻¹ : ℝ) : ℂ) * ((s : ℂ) * y) = y := by
    rw [← mul_assoc]; push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast hs'.ne'), one_mul]
  have e2 : (s : ℝ)⁻¹ ^ 2 * ((s ^ 2 * t : ℝ≥0) : ℝ) = t := by push_cast; field_simp
  rw [e2]
  exact iff_of_eq (congrArg (· ∈ _) e1)

/-- **The swallowing times of scaled stages.** -/
theorem swE_scaled (hs : 0 < s) (ha : a ∈ GoodSt) (hb : b ∈ GoodSt) (h : Scaled s a b) {y : ℂ} (hy : y ∈ H) (hT : swE y a = T) :
    swE ((s : ℂ) * y) b = ((s ^ 2 * T : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨t, ht, e⟩ := swE_mem hy ha.2.2.1.1 (by rw [hT]; exact ENNReal.coe_ne_top)
  have e : t = T := ENNReal.coe_injective (e.symm.trans hT)
  subst e
  refine le_antisymm (sInf_le ⟨_, ⟨by rw [hb.2.1]; exact ENNReal.coe_lt_top, (hull_scaled hs h t y).2 ht.2⟩, rfl⟩) (le_sInf ?_)
  rintro _ ⟨r, hr, rfl⟩
  have e0 : r = s ^ 2 * ((s ^ 2)⁻¹ * r) := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
  have h1 : y ∈ a.toDrive.hull ((s ^ 2)⁻¹ * r) := (hull_scaled hs h _ y).1 (by rw [← e0]; exact hr.2)
  have h2 : (t : ℝ≥0∞) ≤ ((s ^ 2)⁻¹ * r : ℝ≥0) := by
    rw [← hT]; exact sInf_le ⟨_, ⟨by rw [ha.2.1]; exact ENNReal.coe_lt_top, h1⟩, rfl⟩
  rw [e0]
  exact ENNReal.coe_le_coe.2 (mul_le_mul_right (ENNReal.coe_le_coe.1 h2) _)

end IGBlueprint.Lib.N50_2Fin.LastZ
