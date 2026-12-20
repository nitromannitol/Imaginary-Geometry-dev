import IGBlueprint.Lib.N24_4MovingEvent

/-! Replace two characters by their separate ray projections, even on
events varying with the dilation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N24_5

variable {p : Seed} {J : Measure (PlanePair p)} {φ ψ : PlaneTest}

theorem record_meas (hgood : ∀ᵐ x ∂J, x.1 ∈ Good)
    (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0)) (φ : PlaneTest) :
    Measurable[readSigma J Prod.fst] (recordChar J φ) := by
  unfold recordChar
  rw [record_sigma hgood h0]
  exact stronglyMeasurable_condExp.measurable

theorem compare_integrals (hp : p.good) (hJ : PlanePrescription p J)
    (ht : ∀ᵐ x ∂J, Tendsto x.1.η atTop (Bornology.cobounded ℂ))
    (hgood : ∀ᵐ x ∂J, x.1 ∈ Good) (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0))
    {d : ℝ} (hd : 0 < d) (hT : MeasurePreserving (rescale p d) J J)
    (hφ : resonant p.r φ) (hψ : resonant p.r ψ)
    {C : ℕ → Set (PlanePair p)} (hC : ∀ n, MeasurableSet[readSigma J Prod.fst] (C n)) :
    Tendsto (fun n => (∫ x in C n, x.2.character φ * ((rescale p d)^[n] x).2.character ψ ∂J) -
      ∫ x in C n, recordChar J φ x * recordChar J ψ ((rescale p d)^[n] x) ∂J) atTop (𝓝 0) := by
  haveI := hJ.1
  have hm (f : PlaneTest) : Measurable (recordChar J f) :=
    (record_meas hgood h0 f).mono (N21_3.readSigma_le J Prod.fst) le_rfl
  simp_rw [← joint_integral hp hgood h0 hT hφ hψ _ (hC _)]
  refine moving_event (f := jointChar J d φ ψ)
    (g := fun n x => recordChar J φ x * recordChar J ψ ((rescale p d)^[n] x))
    (fun n => (hm _).mul_const _) (fun n => (hm φ).mul ((hm ψ).comp (hT.iterate n).measurable))
    ?_ ?_ (joint_limit hp hJ ht hgood h0 hd hT hφ hψ)
    (fun n => N21_3.readSigma_le J Prod.fst _ (hC n))
  · intro n
    have hg : resonant p.r (push (exp_ne (n*d)) ψ) := by
      simpa only [resonant,mass_push] using hψ
    simpa only [jointChar,norm_mul,Lib.norm_cis,mul_one] using
      record_bound hJ ht (resonant_add hφ hg)
  · intro n
    filter_upwards [record_bound hJ ht hφ,
      (hT.iterate n).quasiMeasurePreserving.ae (record_bound hJ ht hψ)] with x hx hy
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy

end IGBlueprint.Lib.N24_4
