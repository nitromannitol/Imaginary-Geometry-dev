import IGBlueprint.Lib.N24_4ScaleGreen
import IGBlueprint.Lib.N24_4ExpLimit
import IGBlueprint.Lib.N24_4RecordLimit

/-! Asymptotic conditional factorization for resonant plane characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N24_5

theorem record_decorrelation {p : Seed} {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J)
    (ht : ∀ᵐ x ∂J, Tendsto x.1.η atTop (Bornology.cobounded ℂ))
    {φ ψ : PlaneTest} (hφ : resonant p.r φ) (hψ : resonant p.r ψ)
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (hp : ∀ n, (Real.exp (d n) : ℂ) ≠ 0) :
    ∀ᵐ x ∂J, Tendsto (fun n => recordChar J (φ + push (hp n) ψ) x -
      recordChar J φ x * recordChar J (push (hp n) ψ) x) atTop (𝓝 0) := by
  let g := fun n => push (hp n) ψ
  have hg (n) : resonant p.r (g n) := by simpa only [g,resonant,mass_push] using hψ
  obtain ⟨M,hM⟩ := exists_record_limit hJ
  have h₁ := ae_all_iff.2 fun n => hM (g n) (hg n)
  have h₂ := ae_all_iff.2 fun n => hM (φ+g n) (resonant_add hφ (hg n))
  filter_upwards [hJ.2.2.1,ht,hM φ hφ,h₁,h₂] with x hgen htx hf hgs hfg
  have he : x.1.generated := fun t => (hgen.2 t).1
  let m := fun n => M n x
  let v := fun n (k : ℕ) => greenCov (x.1.outside k) φ (g n)
  exact exp_product_limit (v := v) hf hgs hfg (char_late_bound he htx m φ)
    (fun n => char_late_bound he htx m (g n))
    (fun n => char_late_product he htx m φ (g n))
    (fun _ h => green_push_late he htx (φ := φ) (ψ := ψ) hd hp h)

end IGBlueprint.Lib.N24_4
