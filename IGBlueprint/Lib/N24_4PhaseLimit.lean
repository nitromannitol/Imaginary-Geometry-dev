import IGBlueprint.Lib.N24_4Iterate
import IGBlueprint.Lib.N24_4Decorrelate

/-! The conditional character of a product at two different scales.
Its phase has modulus one even when the tests have nonzero mass. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N24_5

variable {p : Seed} {J : Measure (PlanePair p)} {φ ψ : PlaneTest}

def jointChar (J : Measure (PlanePair p)) (d : ℝ) (φ ψ : PlaneTest) (n : ℕ)
    (x : PlanePair p) : ℂ :=
  recordChar J (φ + push (exp_ne (n*d)) ψ) x * cis (-p.b*(n*d)*mass ψ)

theorem record_bound (hJ : PlanePrescription p J)
    (ht : ∀ᵐ x ∂J, Tendsto x.1.η atTop (Bornology.cobounded ℂ))
    (hφ : resonant p.r φ) : ∀ᵐ x ∂J, ‖recordChar J φ x‖ ≤ 1 := by
  obtain ⟨M,hM⟩ := exists_record_limit hJ
  filter_upwards [hJ.2.2.1,ht,hM φ hφ] with x hx htx hf
  exact le_of_tendsto hf.norm
    (char_late_bound (show x.1.generated from fun t => (hx.2 t).1) htx (fun m => M m x) φ)

theorem joint_limit (hp : p.good) (hJ : PlanePrescription p J)
    (ht : ∀ᵐ x ∂J, Tendsto x.1.η atTop (Bornology.cobounded ℂ))
    (hgood : ∀ᵐ x ∂J, x.1 ∈ Good) (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0))
    {d : ℝ} (hd : 0 < d) (hT : MeasurePreserving (rescale p d) J J)
    (hφ : resonant p.r φ) (hψ : resonant p.r ψ) :
    ∀ᵐ x ∂J, Tendsto (fun n => jointChar J d φ ψ n x -
      recordChar J φ x * recordChar J ψ ((rescale p d)^[n] x)) atTop (𝓝 0) := by
  haveI := hJ.1
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)*d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  have hi := ae_all_iff.2 (chi_iter hT (F := recordChar J)
    (record_shift hp hgood h0 hT) ψ hψ)
  filter_upwards [hi,record_decorrelation hJ ht hφ hψ hlim (fun n => exp_ne _)] with x hx hl
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine (tendsto_zero_iff_norm_tendsto_zero.1 hl).congr fun n => ?_
  rw [jointChar,hx,← mul_assoc (recordChar J φ x),← sub_mul,norm_mul,Lib.norm_cis,mul_one]

end IGBlueprint.Lib.N24_4
