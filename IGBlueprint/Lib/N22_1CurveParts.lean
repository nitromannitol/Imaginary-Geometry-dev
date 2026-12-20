import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N1_2Mark

/-! Raw curve portions and monotone changes of parameter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.StrongMarkov
open IGBlueprint IGBlueprint.Lib.N4_3Rep
local notation "I" => unitInterval

/-- A monotone change of clock fixing the ends does not change the curve. -/
theorem ofFun_comp' {F : ℝ → Sph} (hF : ContinuousOn F I) {φ : ℝ → ℝ}
    (hmap : ∀ u ∈ I, φ u ∈ I) (hc : ContinuousOn φ I) (hm : MonotoneOn φ I) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : Curve.ofFun (F ∘ φ) = Curve.ofFun F := by
  let R : RawCurve := ⟨fun u => F u, hF.comp_continuous continuous_subtype_val Subtype.prop⟩
  let φI : I → I := fun u => ⟨φ u, hmap u u.2⟩
  have hφc : Continuous φI := (hc.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  rw [N1_2.ofFun_eq_ofRaw (q := R) fun u => rfl,
    N1_2.ofFun_eq_ofRaw (q := R.comp ⟨φI, hφc⟩) fun u => rfl]
  exact N6_3.ofRaw_comp_mono hφc (fun u v huv => hm u.2 v.2 huv) (Subtype.ext h0) (Subtype.ext h1)
    fun u => rfl

/-- The normalized clock of `p`, on the reals. -/
def phr (p : RawCurve) (x : ℝ) : ℝ := (Phi p (projIcc 0 1 zero_le_one x) : ℝ)

theorem continuous_phr (p : RawCurve) : Continuous (phr p) :=
  continuous_subtype_val.comp ((Phi_continuous p).comp continuous_projIcc)

theorem monotone_phr (p : RawCurve) : Monotone (phr p) := fun _ _ h =>
  Phi_mono p (monotone_projIcc zero_le_one h)

theorem phr_mem (p : RawCurve) (x : ℝ) : phr p x ∈ I := (Phi p _).2

theorem phr_zero {p : RawCurve} (hL : 0 < Curve.clock p 1) : phr p 0 = 0 := by
  unfold phr
  rw [projIcc_left]
  exact congrArg Subtype.val (Phi_zero p hL)

theorem phr_one {p : RawCurve} (hL : 0 < Curve.clock p 1) : phr p 1 = 1 := by
  unfold phr
  rw [projIcc_right]
  exact congrArg Subtype.val (Phi_one p hL)

theorem run_phr {p : RawCurve} (hL : 0 < Curve.clock p 1) (x : ℝ) :
    (Curve.ofRaw p).run (phr p x) = p (projIcc 0 1 zero_le_one x) := by
  rw [N1_1.run_mk _ (phr_mem p x)]
  exact N1_1.rep_ofRaw_Phi hL _

theorem affine_mem {α β s : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (hab : α ≤ β) (hs : s ∈ I) :
    α + (β - α) * s ∈ I :=
  ⟨by nlinarith [hs.1, hα.1], by nlinarith [hs.2, hβ.2, hs.1]⟩

/-- **The part of `ofRaw p` between two clock times** is the curve of `p` on the matching
interval. -/
theorem part_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I)
    (hab : α ≤ β) :
    (Curve.ofRaw p).part (phr p α) (phr p β) =
      Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (α + (β - α) * s)) := by
  set c := Curve.ofRaw p
  have hab' : phr p α ≤ phr p β := monotone_phr p hab
  have hlo : ∀ s ∈ I, phr p α ≤ phr p (α + (β - α) * s) := fun s hs =>
    monotone_phr p (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hab) hs.1))
  have hhi : ∀ s ∈ I, phr p (α + (β - α) * s) ≤ phr p β := fun s hs =>
    monotone_phr p (by nlinarith [hs.2, hs.1])
  unfold Curve.part
  rcases hab'.lt_or_eq with hlt | heq
  · set a := phr p α
    set b := phr p β
    have hba : 0 < b - a := sub_pos.2 hlt
    set φ : ℝ → ℝ := fun s => (phr p (α + (β - α) * s) - a) / (b - a) with hφ
    have key : ∀ s, a + (b - a) * φ s = phr p (α + (β - α) * s) := fun s => by
      simp only [hφ]
      field_simp
      ring
    have hφ0 : φ 0 = 0 := by simp [hφ, a]
    have hφ1 : φ 1 = 1 := by
      simp only [hφ, mul_one, add_sub_cancel]
      exact div_self hba.ne'
    have hmono : MonotoneOn φ I := fun x hx y hy hxy =>
      div_le_div_of_nonneg_right (sub_le_sub_right (monotone_phr p (by nlinarith [hx.1, hy.1]))
        _) hba.le
    have hmap : ∀ s ∈ I, φ s ∈ I := fun s hs =>
      ⟨div_nonneg (sub_nonneg.2 (hlo s hs)) hba.le,
        (div_le_one hba).2 (sub_le_sub_right (hhi s hs) _)⟩
    have hcont : ContinuousOn φ I :=
      (((continuous_phr p).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const).div_const _ |>.continuousOn
    have hF : ContinuousOn (fun s => c.run (a + (b - a) * s)) I :=
      ((N17_2Window.continuous_run c).comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    rw [← ofFun_comp' hF hmap hcont hmono hφ0 hφ1]
    refine N1_2.ofFun_congr fun s _ => ?_
    show c.run (a + (b - a) * φ s) = _
    rw [key s, run_phr hL]
  · refine N1_2.ofFun_congr fun s hs => ?_
    have h1 : c.run (phr p α + (phr p β - phr p α) * s) = p (projIcc 0 1 zero_le_one α) := by
      rw [← heq, sub_self, zero_mul, add_zero]
      exact run_phr hL α
    rw [h1]
    refine eq_of_Phi_eq p hL (Subtype.ext ?_)
    have h2 := hhi s hs
    rw [← heq] at h2
    exact le_antisymm (hlo s hs) h2

end IGBlueprint.Lib.StrongMarkov
