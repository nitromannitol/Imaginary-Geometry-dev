import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2GivenPull

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2

/-- A common history event permits transfer of the later compact
level's actual conditional kernel to the maximal coupling. In the
restricted history marginal both observations are literally identical. -/
theorem given_on_common_cut {X Y H : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace H] [Nonempty Y] {P : Measure X} [IsFiniteMeasure P]
    {T : X→Y} (hT : AEMeasurable T P) {R : X→H} {S : Y→H}
    {L : Kernel H Y} [IsMarkovKernel L] (hL : Given (P.map T) S id L)
    {E : Set H} (hE : MeasurableSet E)
    (hCut : ∀ᵐ x∂P,(R x∈E↔S (T x)∈E))
    (hEq : ∀ᵐ x∂P.restrict (R ⁻¹' E),R x=S (T x)) :
    Given (P.restrict (R ⁻¹' E)) R T L := by
  have hBase : Given P (S∘T) T L := by
    simpa only [id_comp] using given_pullback hT L hL
  have hRes := given_restrict_record hBase hE
  have hResEq : P.restrict (R ⁻¹' E)=P.restrict ((S∘T) ⁻¹' E):=
    Measure.restrict_congr_set (hCut.mono fun x hx=>hx)
  rw [←hResEq] at hRes
  exact RMk.given_congr hRes (hEq.mono fun _ hx=>hx.symm) (ae_of_all _ fun _=>rfl)

/-- The full maximal conditional kernel and the conditional compact
level agree on their actual recorded marginal for almost every common
past, including all countably many later levels. -/
theorem common_cut_level_kernels {X Y Z H : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace H]
    [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure X} [IsFiniteMeasure P] {R : X→H}
    {E : Set H} (hE : MeasurableSet E)
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P R id K)
    (T : ℕ→X→Y) (L : ℕ→Kernel H Y) [∀ n,IsMarkovKernel (L n)]
    (hL : ∀ n,Given (P.restrict (R ⁻¹' E)) R (T n) (L n))
    {C : Y→Z} {D : Z→Y} (hC : Measurable C) (hD : Measurable D)
    {B : Set Y} (hB : MeasurableSet B) (hInv : ∀ y∈B,D (C y)=y)
    (hSupport : ∀ n,∀ᵐ x∂P.restrict (R ⁻¹' E),T n x∈B) :
    ∀ᵐ y∂(P.restrict (R ⁻¹' E)).map R,
      ∀ n,AEMeasurable (T n) (K y)∧(K y).map (T n)=L n y := by
  have hKr:=given_restrict_record hK hE
  exact ae_all_iff.2 fun n=>conditional_read_eq_on_code hKr (hL n) hC hD hB hInv (hSupport n)

end IGBlueprint.Lib.N25_6
