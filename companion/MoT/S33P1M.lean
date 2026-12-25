import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76QuantumData
import Mathlib
import MoT.SrfBase

/-!
# 33.P1, part M: the charts which move both marks of a disk

`markChart a b` maps `(ℍ; 0, ∞)` to `(ℍ; a, b)`: `chg γ hWin (markChart a b) h` is the disk `h` with opening mark `a` and closing mark `b`, for
real `a ≠ b`. The normalization is chosen such that moving the opening mark again is a translation of the chart (`markChart_shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

/-- `z ↦ b - 1/(z + 1/(b-a))`: it maps `0` to `a` and `∞` to `b`. -/
def markChart (a b : ℝ) : ℂ → ℂ := fun z => (b : ℂ) - (z + (((b - a)⁻¹ : ℝ) : ℂ))⁻¹

/-- Its boundary values. -/
def markReal (a b x : ℝ) : ℝ := b - (x + (b - a)⁻¹)⁻¹

theorem markReal_zero {a b : ℝ} : markReal a b 0 = a := by simp [markReal]

theorem mark_den {a b : ℝ} {z : ℂ} (hz : 0 < z.im) : z + (((b - a)⁻¹ : ℝ) : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
  exact hz.ne' this

theorem conf_mark (a b : ℝ) : Conf (markChart a b) hWin hWin where
  diff z hz := by
    have h0 := mark_den (a := a) (b := b) (show 0 < z.im from hz)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w + (((b - a)⁻¹ : ℝ) : ℂ)) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (w + (((b - a)⁻¹ : ℝ) : ℂ))⁻¹) z := h1.inv h0
    exact ((differentiableAt_const (b : ℂ)).sub h2).differentiableWithinAt
  inj z _ w _ h := by
    have h1 : (z + (((b - a)⁻¹ : ℝ) : ℂ))⁻¹ = (w + (((b - a)⁻¹ : ℝ) : ℂ))⁻¹ := sub_right_injective h
    exact add_right_cancel (inv_injective h1)
  maps z hz := by
    have hz' : 0 < z.im := hz
    have h0 := mark_den (a := a) (b := b) hz'
    show 0 < (markChart a b z).im
    have e : (markChart a b z).im = z.im / Complex.normSq (z + (((b - a)⁻¹ : ℝ) : ℂ)) := by
      simp [markChart, Complex.inv_im, neg_div]
    rw [e]
    exact div_pos hz' (Complex.normSq_pos.2 h0)

/-- **Moving the opening mark again.** -/
theorem markChart_shift {a b x : ℝ} (z : ℂ) : markChart a b (z + x) = markChart (markReal a b x) b z := by
  have e : (b - markReal a b x)⁻¹ = x + (b - a)⁻¹ := by simp [markReal]
  unfold markChart
  rw [e]
  push_cast
  ring_nf

/-- The boundary values are limits of the chart. -/
theorem tendsto_mark {a b x : ℝ} (hx : x + (b - a)⁻¹ ≠ 0) : Tendsto (markChart a b) (𝓝[points hWin] (x : ℂ)) (𝓝 (markReal a b x : ℂ)) := by
  have h0 : (x : ℂ) + (((b - a)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  have h1 : ContinuousAt (markChart a b) x := continuousAt_const.sub ((continuousAt_id.add continuousAt_const).inv₀ h0)
  have h2 : markChart a b x = (markReal a b x : ℂ) := by unfold markChart markReal; push_cast; rfl
  rw [← h2]
  exact h1.tendsto.mono_left nhdsWithin_le_nhds

/-- The points at which the boundary values are finite and not zero. -/
def markDom (a b : ℝ) : Set ℝ := {x | x + (b - a)⁻¹ ≠ 0 ∧ markReal a b x ≠ 0}

theorem isOpen_markDom (a b : ℝ) : IsOpen (markDom a b) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h1 : ContinuousAt (fun x : ℝ => x + (b - a)⁻¹) x := by fun_prop
  have h2 : ContinuousAt (markReal a b) x := continuousAt_const.sub (h1.inv₀ hx.1)
  exact (h1.eventually_ne hx.1).and (h2.eventually_ne hx.2)

/-- The boundary values take every value but `0` and `b`. -/
theorem image_markDom {a b : ℝ} : markReal a b '' markDom a b = {0, b}ᶜ := by
  ext y
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.2, fun h => inv_ne_zero hx.1 (sub_eq_self.1 h)⟩
  · rintro ⟨h0, hb⟩
    have e : markReal a b ((b - y)⁻¹ - (b - a)⁻¹) = y := by simp [markReal]
    refine ⟨_, ⟨?_, by rwa [e]⟩, e⟩
    rw [sub_add_cancel]
    exact inv_ne_zero (sub_ne_zero.2 (Ne.symm hb))

theorem continuousOn_markReal (a b : ℝ) : ContinuousOn (markReal a b) (markDom a b) := fun _ hx =>
  (continuousAt_const.sub ((continuousAt_id.add continuousAt_const).inv₀ hx.1)).continuousWithinAt

theorem injOn_markReal (a b : ℝ) : InjOn (markReal a b) (markDom a b) := fun _ _ _ _ h =>
  add_right_cancel (inv_injective (sub_right_injective h))

end MoT.S33P1
