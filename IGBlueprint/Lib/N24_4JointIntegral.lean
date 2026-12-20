import IGBlueprint.Lib.N24_4PhaseLimit

/-! Identify the two-scale conditional character by its integrals on ray events. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
namespace IGBlueprint.Lib.N24_4
open N21_2 N24_5

variable {p : Seed} {J : Measure (PlanePair p)} [IsFiniteMeasure J]
  {φ ψ : PlaneTest} {C : Set (PlanePair p)}

theorem record_integral (hp : p.good)
    (hgood : ∀ᵐ x ∂J, x.1 ∈ Good) (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0))
    (hφ : resonant p.r φ) (hC : MeasurableSet[readSigma J Prod.fst] C) :
    ∫ x in C, recordChar J φ x ∂J = ∫ x in C, x.2.character φ ∂J := by
  unfold recordChar
  rw [record_sigma hgood h0]
  apply setIntegral_condExp (N21_3.readSigma_le J Prod.fst) _ hC
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_character (seed_r_pos hp) hφ).comp measurable_snd).aestronglyMeasurable ?_
  exact .of_forall fun x => (Lib.norm_cis _).le

theorem joint_integral (hp : p.good)
    (hgood : ∀ᵐ x ∂J, x.1 ∈ Good) (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0))
    {d : ℝ} (hT : MeasurePreserving (rescale p d) J J)
    (hφ : resonant p.r φ) (hψ : resonant p.r ψ) (n : ℕ)
    (hC : MeasurableSet[readSigma J Prod.fst] C) :
    ∫ x in C, jointChar J d φ ψ n x ∂J =
      ∫ x in C, x.2.character φ * ((rescale p d)^[n] x).2.character ψ ∂J := by
  have hg : resonant p.r (push (exp_ne (n*d)) ψ) := by
    simpa only [resonant,mass_push] using hψ
  have hi := chi_iter hT (F := fun f x => x.2.character f) (fun f hf =>
    .of_forall fun x => scale_character (exp_ne d) _ (seed_r_pos hp) hf x.2) ψ hψ n
  unfold jointChar
  rw [integral_mul_const,record_integral hp hgood h0 (resonant_add hφ hg) hC,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hi] with x hx
  rw [hx]
  simp only [ModField.character,map_add,N21_2.cis_add,mul_assoc]

end IGBlueprint.Lib.N24_4
