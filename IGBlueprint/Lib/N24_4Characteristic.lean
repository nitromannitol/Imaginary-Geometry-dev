import IGBlueprint.Lib.N24_4Conjugate
import IGBlueprint.Lib.N24_4Marginal
import IGBlueprint.Lib.N24_4Green

/-! Conditional characteristic functions transform with the same
deterministic phase on both sides of the stopped Green identity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
namespace IGBlueprint.Lib.N24_4
open N21_2 N24_5

theorem phase_gaussian (c m v : ℝ) :
    cis c * charGaussian m v = charGaussian (m+c) v := by
  unfold cis charGaussian
  rw [← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

variable {p : Seed} {P Q : Measure (PlanePair p)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
  {H K : Type} [MeasurableSpace H] [MeasurableSpace K]
    {F : PlanePair p → H} {G : PlanePair p → K} {S T : PlanePair p → PlanePair p}

theorem cond_phase (hp : p.good)
    (hT : MeasurePreserving T P Q) (hS : MeasurePreserving S Q P)
    (hTm : Measurable[(readSigma P F),(readSigma Q G)] T) (hSn : Measurable[(readSigma Q G),(readSigma P F)] S) (he : ∀ᵐ x ∂P, S (T x) = x)
    {d : ℝ} (hfield : ∀ᵐ y ∂Q, y.2 = (S y).2.inChart ⊤
      (fun z => (Real.exp d : ℂ)*z) (fun _ => -p.b*d))
    (hd : (Real.exp d : ℂ) ≠ 0) {φ : PlaneTest} (hφ : resonant p.r φ) :
    condExp (readSigma Q G) Q (fun y => y.2.character φ) =ᵐ[Q] fun y =>
      cis (-p.b*d*mass φ) * condExp (readSigma P F) P (fun x => x.2.character (push hd φ)) (S y) := by
  have hr := seed_r_pos hp
  let f : PlanePair p → ℂ := fun x => x.2.character (push hd φ)
  have hp' : resonant p.r (push hd φ) := by simpa only [resonant,mass_push] using hφ
  have hf : Integrable f P := by
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_character hr hp').comp measurable_snd).aestronglyMeasurable ?_
    exact .of_forall fun x => (Lib.norm_cis _).le
  let a := cis (-p.b*d*mass φ)
  have herr : (fun y : PlanePair p => y.2.character φ) =ᵐ[Q] a • (f ∘ S) := by
    filter_upwards [hfield] with y hy
    rw [hy,scale_character hd _ hr hφ,mul_comm]
    rfl
  refine (condExp_congr_ae herr).trans ((condExp_smul a (f ∘ S) (readSigma Q G)).trans ?_)
  filter_upwards [cond_change (N21_3.readSigma_le P F) (N21_3.readSigma_le Q G) hT hS hTm hSn he hf] with y hy
  exact congrArg (a * ·) hy

end IGBlueprint.Lib.N24_4
