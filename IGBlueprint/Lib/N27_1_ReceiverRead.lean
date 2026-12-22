import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N27_1_ReadGiven
import IGBlueprint.Lib.N27_1_ReceiverLaw
import IGBlueprint.Lib.N20_0Given

/-! 27.1: reading a later ray given the field, with or without the zeroth ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric


theorem ReceiverRead {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K]
    (hk : Given P F Γ K)
    (hi : ∀ᵐ g ∂P.map F, iIndepFun (fun i (w : ℕ → Y) => w i) (K g))
    {i : ℕ} (hi0 : i ≠ 0)
    {X : Type} [MeasurableSpace X] {f : G × Y → X} (hf : Measurable f) :
    ∃ J : Kernel G X, IsMarkovKernel J ∧
      Given P (fun ω => (F ω, Γ ω 0)) (fun ω => f (F ω, Γ ω i)) (fun q => J q.1) ∧
      Given P F (fun ω => f (F ω, Γ ω i)) J := by
  have hf' : Measurable (fun q : G × (ℕ → Y) => f (q.1, q.2 i)) :=
    hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  obtain ⟨J, hJm, hJ, hJe⟩ := ReadGiven hk hf'
  let Ki : Kernel G Y := K.map fun w : ℕ → Y => w i
  have hKi : IsMarkovKernel Ki := Kernel.IsMarkovKernel.map K (measurable_pi_apply i)
  have hfst : Measurable (fun q : G × Y => q.1) := measurable_fst
  let Kq : Kernel (G × Y) Y := Kernel.comap Ki (fun q : G × Y => q.1) hfst
  have hKq : IsMarkovKernel Kq := Kernel.IsMarkovKernel.comap Ki hfst
  have hKqe : ∀ q : G × Y, Kq q = (K q.1).map (fun w : ℕ → Y => w i) :=
    fun q => Kernel.map_apply K (measurable_pi_apply i) q.1
  have h100 : Given P (fun ω => (F ω, Γ ω 0)) (fun ω => Γ ω i)
      (fun q : G × Y => (K q.1).map (fun w : ℕ → Y => w i)) := ReceiverLaw hk hi hi0
  have hr : Given P (fun ω => (F ω, Γ ω 0)) (fun ω => Γ ω i) Kq :=
    N20_0.given_kernel_congr h100 (Eventually.of_forall fun q => (hKqe q).symm)
  have hg : Measurable (fun q : (G × Y) × Y => f (q.1.1, q.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨J', -, hJ', hJ'e⟩ := ReadGiven hr hg
  refine ⟨J, hJm, N20_0.given_kernel_congr hJ' (Eventually.of_forall fun q => ?_), hJ⟩
  have hsec : Measurable (fun y : Y => f (q.1, y)) := hf.comp measurable_prodMk_left
  show J' q = J q.1
  rw [hJ'e, hKqe, hJe, Measure.map_map hsec (measurable_pi_apply i)]
  rfl

end IGBlueprint.Lib.N27_1
