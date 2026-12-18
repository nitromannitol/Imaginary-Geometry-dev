import IGBlueprint.Lib.N24_4Characteristic
import IGBlueprint.Lib.N24_4RecordSigma
import IGBlueprint.Lib.N24_4RecordLimit
import IGBlueprint.Lib.N24_4Undo

/-! Under stationarity, conditioning on the entire ray preserves the
phase in the scaling formula for resonant characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
namespace IGBlueprint.Lib.N24_4
open N21_2 N24_5

theorem exp_ne (d : ℝ) : (Real.exp d : ℂ) ≠ 0 := by simp

theorem record_shift {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    [IsFiniteMeasure J] (hgood : ∀ᵐ x ∂J, x.1 ∈ Good)
    (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0))
    {d : ℝ} (hT : MeasurePreserving (rescale p d) J J)
    (ψ : PlaneTest) (hψ : resonant p.r ψ) :
    ∀ᵐ x ∂J, recordChar J ψ (rescale p d x) =
      recordChar J (push (exp_ne d) ψ) x * cis (-p.b*d*mass ψ) := by
  have hn : ∀ᵐ x ∂J, x.1.normalized := h0
  have hS := rescale_back hp d hn
  rw [hT.map_eq] at hS
  have he := hn.mono fun x hx => rescale_inverse hp d x hx
  have hi := rescale_undo hp d J
  rw [hT.map_eq] at hi
  have hc := cond_phase hp hT hS
    (read_change hT Prod.fst Prod.fst _ (measurable_viewedAt d) (.of_forall fun _ => rfl))
    (read_change hS Prod.fst Prod.fst _ (measurable_viewedAt (-d)) (.of_forall fun _ => rfl))
    he (hi.mono fun _ hy => congrArg Prod.snd hy.symm) (exp_ne d) hψ
  unfold recordChar
  rw [record_sigma hgood h0]
  filter_upwards [he,hT.quasiMeasurePreserving.ae hc] with x hx h
  rw [h,hx,mul_comm]

end IGBlueprint.Lib.N24_4
