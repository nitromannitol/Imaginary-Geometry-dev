import IGBlueprint.Lib.N72_3FinRooGrm
import IGBlueprint.Lib.BesselHit

/-!
# Node 72.3, `RootStep`: the last swallowed point of the chord at a fixed time

`Tp w v x`: at the time `v` the points of `(0, x)` are swallowed by the driver `w` and the points beyond `x` are not. For a fixed null set `N` and almost every `v`,
almost surely `Tp w v x` excludes `x ∈ N` (`tp_null`): by scaling the point at the time `v` has the law of `√v` times the point at the time one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.ExtMillerWu (cD cT cDr wiener_unique ae_eq_cD measurable_cD)

/-- The last swallowed point is `x`. -/
def Tp (w : ℝ → ℝ) (v x : ℝ) : Prop := (∀ y, 0 < y → y < x → ¬ Alive w y v) ∧ ∀ y, x < y → Alive w y v

/-- The swallowed points as a number. -/
def Ob (σ : ℝ) (w : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < q}, (LP.LP3.aliveSet σ (q.1 : ℝ) (by exact_mod_cast q.2) v)ᶜ.indicator (fun _ => ENNReal.ofReal (q.1 : ℝ)) w

theorem measurable_Ob (σ : ℝ) (v : ℝ≥0) : Measurable fun w => Ob σ w v :=
  Measurable.iSup fun _ => measurable_const.indicator (LP.LP3.measurableSet_aliveSet _ _ _ _).compl

theorem mem_dead {σ : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {x : ℝ} (hx : 0 < x) (v : ℝ≥0) :
    w ∈ (LP.LP3.aliveSet σ x hx v)ᶜ ↔ ¬ Alive (fun s => σ * w s.toNNReal) x v := by
  rw [mem_compl_iff, LP.LP3.mem_aliveSet_iff hw hw0]
  refine not_congr ⟨fun ⟨u, hu⟩ => N2_6.alive_of_isForwardSol v.coe_nonneg (by simpa [hw0] using hx) hu, N2_6.isForwardSol_of_alive⟩

theorem cont_mul {w : ℝ≥0 → ℝ} (hw : Continuous w) (σ : ℝ) : Continuous fun s : ℝ => σ * w s.toNNReal :=
  continuous_const.mul (hw.comp continuous_real_toNNReal)

/-- **The number at the last swallowed point.** -/
theorem ob_eq {σ : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {v : ℝ≥0} {x : ℝ} (hx : 0 < x) (h : Tp (fun s => σ * w s.toNNReal) v x) :
    Ob σ w v = ENNReal.ofReal x := by
  refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun c hc => ?_)
  · by_cases hq : w ∈ (LP.LP3.aliveSet σ (q.1 : ℝ) (by exact_mod_cast q.2) v)ᶜ
    · rw [indicator_of_mem hq]
      refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => ?_)
      exact (mem_dead hw hw0 _ v).1 hq (h.2 _ hlt)
    · rw [indicator_of_notMem hq]; exact zero_le
  · have hc' : c ≠ ⊤ := ne_top_of_lt hc
    have h1 : c.toReal < x := by rwa [← ENNReal.ofReal_toReal hc', ENNReal.ofReal_lt_ofReal_iff hx] at hc
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn h1
    have hq0 : 0 < q := by exact_mod_cast ENNReal.toReal_nonneg.trans_lt h2
    refine lt_of_lt_of_le ?_ (le_iSup _ (⟨q, hq0⟩ : {q : ℚ // 0 < q}))
    rw [indicator_of_mem ((mem_dead hw hw0 _ v).2 (h.1 _ (by exact_mod_cast hq0) h3))]
    show c < ENNReal.ofReal q
    rwa [← ENNReal.ofReal_toReal hc', ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt h2)]

/-- The rescaled driver. -/
def Sc (l : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := fun t => (√(l : ℝ))⁻¹ * w (l * t)

theorem pos_scale {w : ℝ → ℝ} {l y t : ℝ} (hl : 0 < l) {X : ℝ → ℝ} (h : IsPosSol w y (l * t) X) :
    IsPosSol (fun s => (√l)⁻¹ * w (l * s)) ((√l)⁻¹ * y) t fun s => (√l)⁻¹ * X (l * s) := by
  have hk : 0 < (√l)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hl)
  have hm : ∀ s ∈ Icc 0 t, l * s ∈ Icc 0 (l * t) := fun s hs => ⟨mul_nonneg hl.le hs.1, mul_le_mul_of_nonneg_left hs.2 hl.le⟩
  refine ⟨continuousOn_const.mul (h.1.comp (by fun_prop) hm), fun s hs => ⟨mul_pos hk (h.2 _ (hm s hs)).1, ?_⟩⟩
  have h1 := (h.2 _ (hm s hs)).2
  have h2 : ∫ r in (0 : ℝ)..s, 2 / ((√l)⁻¹ * X (l * r)) = (√l)⁻¹ * ∫ r in (0 : ℝ)..(l * s), 2 / X r := by
    have h3 := intervalIntegral.integral_comp_mul_left (fun u : ℝ => 2 / X u) (a := 0) (b := s) hl.ne'
    rw [mul_zero, smul_eq_mul] at h3
    have h4 : ∀ r, 2 / ((√l)⁻¹ * X (l * r)) = √l * (2 / X (l * r)) := fun r => by
      rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
    simp only [h4]
    rw [intervalIntegral.integral_const_mul, h3, ← mul_assoc]
    congr 1
    have := Real.mul_self_sqrt hl.le
    have hs' := (Real.sqrt_pos.2 hl).ne'
    field_simp
    nlinarith
  show (√l)⁻¹ * X (l * s) = (√l)⁻¹ * y - (√l)⁻¹ * w (l * s) + ∫ r in (0 : ℝ)..s, 2 / ((√l)⁻¹ * X (l * r))
  rw [h2, h1]; ring

theorem alive_scale {w : ℝ≥0 → ℝ} {σ y : ℝ} {l : ℝ≥0} (hl : 0 < l) (t : ℝ≥0) :
    Alive (fun s => σ * Sc l w s.toNNReal) ((√(l : ℝ))⁻¹ * y) t ↔ Alive (fun s => σ * w s.toNNReal) y ((l * t : ℝ≥0) : ℝ) := by
  have hl' : (0 : ℝ) < l := hl
  have e : (fun s : ℝ => σ * Sc l w s.toNNReal) = fun s => (√(l : ℝ))⁻¹ * (fun r : ℝ => σ * w r.toNNReal) (l * s) := by
    funext s
    simp only [Sc]
    rw [show ((l : ℝ) * s).toNNReal = l * s.toNNReal by rw [Real.toNNReal_mul l.coe_nonneg, Real.toNNReal_coe]]
    ring
  rw [e, NNReal.coe_mul]
  constructor
  · rintro ⟨X, hX⟩
    have h1 : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 hl'
    have h2 := pos_scale (l := (l : ℝ)⁻¹) h1 (t := l * t) (X := X) (y := (√(l : ℝ))⁻¹ * y) (w := fun s => (√(l : ℝ))⁻¹ * (fun r : ℝ => σ * w r.toNNReal) (l * s)) (by rw [inv_mul_cancel_left₀ hl'.ne']; exact hX)
    have h3 : (√((l : ℝ)⁻¹))⁻¹ = √(l : ℝ) := by rw [Real.sqrt_inv, inv_inv]
    have h4 := (Real.sqrt_pos.2 hl').ne'
    rw [h3, ← mul_assoc, mul_inv_cancel₀ h4, one_mul] at h2
    refine ⟨_, (?_ : IsPosSol _ y (l * t) fun s => √(l : ℝ) * X ((l : ℝ)⁻¹ * s))⟩
    convert h2 using 1
    funext s
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul, mul_inv_cancel_left₀ hl'.ne']
  · rintro ⟨X, hX⟩
    exact ⟨_, pos_scale hl' hX⟩

/-- **Scaling of the number.** -/
theorem ob_scale {σ : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {l : ℝ≥0} (hl : 0 < l) :
    Ob σ w l = ENNReal.ofReal (√(l : ℝ)) * Ob σ (Sc l w) 1 := by
  have hl' : (0 : ℝ) < l := hl
  have hs := Real.sqrt_pos.2 hl'
  have hw' : Continuous (Sc l w) := continuous_const.mul (hw.comp (continuous_const.mul continuous_id))
  have hw0' : Sc l w 0 = 0 := by simp [Sc, hw0]
  have key : ∀ (y : ℝ), Alive (fun s => σ * Sc l w s.toNNReal) ((√(l : ℝ))⁻¹ * y) (1 : ℝ≥0) ↔ Alive (fun s => σ * w s.toNNReal) y l := fun y => by
    rw [alive_scale hl, mul_one]
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · by_cases hq : w ∈ (LP.LP3.aliveSet σ (q.1 : ℝ) (by exact_mod_cast q.2) l)ᶜ
    · rw [indicator_of_mem hq]
      have hq0 : (0 : ℝ) < q.1 := by exact_mod_cast q.2
      have h1 := (mem_dead hw hw0 _ l).1 hq
      refine le_of_forall_lt fun c hc => ?_
      have hc' : c ≠ ⊤ := ne_top_of_lt hc
      have h2 : c.toReal < q.1 := by rwa [← ENNReal.ofReal_toReal hc', ENNReal.ofReal_lt_ofReal_iff hq0] at hc
      have h3 : (√(l : ℝ))⁻¹ * c.toReal < (√(l : ℝ))⁻¹ * q.1 := mul_lt_mul_of_pos_left h2 (inv_pos.2 hs)
      obtain ⟨p, h4, h5⟩ := exists_rat_btwn h3
      have hp0 : (0 : ℝ) < p := (mul_nonneg (inv_nonneg.2 hs.le) ENNReal.toReal_nonneg).trans_lt h4
      have hp1 : 0 < p := by exact_mod_cast hp0
      have h6 : ¬ Alive (fun s => σ * Sc l w s.toNNReal) p (1 : ℝ≥0) := fun h => h1 ((key _).1 (h.of_le (cont_mul hw' σ) h5.le zero_le_one))
      have h7 : ENNReal.ofReal p ≤ Ob σ (Sc l w) 1 := by
        refine le_trans ?_ (le_iSup _ (⟨p, hp1⟩ : {q : ℚ // 0 < q}))
        rw [indicator_of_mem ((mem_dead hw' hw0' hp0 1).2 h6)]
      refine lt_of_lt_of_le ?_ (mul_le_mul_right h7 _)
      rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_toReal hc', ENNReal.ofReal_lt_ofReal_iff (mul_pos hs hp0)]
      rwa [inv_mul_lt_iff₀ hs] at h4
    · rw [indicator_of_notMem hq]; exact zero_le
  · unfold Ob
    rw [ENNReal.mul_iSup]
    refine iSup_le fun p => ?_
    by_cases hp : Sc l w ∈ (LP.LP3.aliveSet σ (p.1 : ℝ) (by exact_mod_cast p.2) 1)ᶜ
    · rw [indicator_of_mem hp]
      have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast p.2
      have h1 := (mem_dead hw' hw0' _ 1).1 hp
      rw [← ENNReal.ofReal_mul hs.le]
      refine le_of_forall_lt fun c hc => ?_
      have hc' : c ≠ ⊤ := ne_top_of_lt hc
      rw [← ENNReal.ofReal_toReal hc', ENNReal.ofReal_lt_ofReal_iff (mul_pos hs hp0)] at hc
      obtain ⟨q, h4, h5⟩ := exists_rat_btwn hc
      have hq0 : (0 : ℝ) < q := ENNReal.toReal_nonneg.trans_lt h4
      have hq1 : 0 < q := by exact_mod_cast hq0
      have h6 : ¬ Alive (fun s => σ * w s.toNNReal) q l := fun h => h1 (((key _).2 h).of_le (cont_mul hw' σ) (by
        rw [inv_mul_le_iff₀ hs]; exact h5.le) zero_le_one)
      refine lt_of_lt_of_le ?_ (le_iSup _ (⟨q, hq1⟩ : {q : ℚ // 0 < q}))
      rw [indicator_of_mem ((mem_dead hw hw0 hq0 l).2 h6)]
      show c < ENNReal.ofReal q
      rwa [← ENNReal.ofReal_toReal hc', ENNReal.ofReal_lt_ofReal_iff hq0]
    · rw [indicator_of_notMem hp, mul_zero]; exact zero_le

end IGBlueprint.Lib.N72_3Fin.Roo
