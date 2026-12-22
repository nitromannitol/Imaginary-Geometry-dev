import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_FullExitLaw
import IGBlueprint.Lib.N27_1_ReceiverRead
import IGBlueprint.Lib.N27_1_ReceiverReplace

/-! 27.1: the conditional law of a later exit given the field and the zeroth ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem ReceiverExit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    {K : Kernel (Fld b.U) (ℕ → Ray)} [IsMarkovKernel K] (hK : Given P h γ K)
    (hi : ∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g))
    {W : Window} (hw : W ≤ b.U) (i : ℕ) (hz : z i ∈ points W) (hi0 : i ≠ 0) :
    let E := fun x => localExit b.U W (z i)
      (Ray.addIndex (γ x i) (pinShift b (Seed.flow k 0 0).r W (h x)))
    let L := fun T : Fld b.U => b.gauge.localize W T
    ∃ M : Kernel (Fld W) Ray, IsMarkovKernel M ∧
      Given P (L ∘ h) E M ∧ Given P h E (fun T => M (L T)) ∧
      Given P (fun x => (h x,γ x 0)) E (fun q => M (L q.1)) := by
  intro E L
  have : IsProbabilityMeasure P := hf.2.2.1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty Ray := ⟨γ (Classical.arbitrary Ω) 0⟩
  obtain ⟨hL, -, -⟩ := LabelCI hf hw i hz
  have hLm : Measurable L := hL
  obtain ⟨M, hM, hM1, hM2⟩ := FullExitLaw hf hK hw i hz
  have hF : h =ᵐ[P] hf.2.2.2.1.1.mk h := hf.2.2.2.1.1.ae_eq_mk
  have hK' : Given P (hf.2.2.2.1.1.mk h) γ K := RMk.given_congr hK hF (EventuallyEq.refl _ _)
  have hi' : ∀ᵐ g ∂P.map (hf.2.2.2.1.1.mk h),
      iIndepFun (fun i (w : ℕ → Ray) => w i) (K g) := Measure.map_congr hF ▸ hi
  have hm : Measurable (fun q : Fld b.U × Ray =>
      localExitRead b.U W (z i) (pinShift b (Seed.flow k 0 0).r W q.1) q.2) :=
    measurable_localExitRead b.U W (z i) ((measurable_pinShift b _ hw).comp measurable_fst)
      measurable_snd
  obtain ⟨J, hJm, hJ1, hJ2⟩ := ReceiverRead hK' hi' hi0 hm
  have hE : (fun x => localExitRead b.U W (z i)
      (pinShift b (Seed.flow k 0 0).r W (hf.2.2.2.1.1.mk h x)) (γ x i)) =ᵐ[P] E := by
    filter_upwards [hF, (LabelRegular hf i).1] with x h1 h2
    show localExitRead b.U W (z i)
      (pinShift b (Seed.flow k 0 0).r W (hf.2.2.2.1.1.mk h x)) (γ x i) =
      localExit b.U W (z i) (Ray.addIndex (γ x i) (pinShift b (Seed.flow k 0 0).r W (h x)))
    rw [localExitRead_eq _ _ _ _ (fun m => (h2 m).1), ← h1]
  have hm2 : Given P (hf.2.2.2.1.1.mk h) (fun x => localExitRead b.U W (z i)
      (pinShift b (Seed.flow k 0 0).r W (hf.2.2.2.1.1.mk h x)) (γ x i)) (M.comap L hLm) :=
    RMk.given_congr hM2 hF hE.symm
  refine ⟨M, hM, hM1, hM2, ?_⟩
  exact RMk.given_congr (ReceiverReplace hJ2 hm2 hJ1)
    (by filter_upwards [hF] with x hx; rw [← hx]) hE

end IGBlueprint.Lib.N27_1
