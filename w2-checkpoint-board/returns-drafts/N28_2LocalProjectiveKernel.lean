import IGBlueprint.Lib.N28_2ProjectiveCodeLaw
import IGBlueprint.Lib.N22_1SigmaKernelUnique
import IGBlueprint.Lib.N21_2CutCoupling

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N22_1 N21_2

/-- Conditional helper laws in two ambient experiments can be
compared on all prelanding compact exits by the interior field
marginals separately. No absolute continuity of the full field
law arbitrarily near the bank is required. -/
theorem local_projective_kernel_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {H : ℕ→Type*} [∀ n,MeasurableSpace (H n)]
    (P : Measure X) (L M : Kernel X (ℕ→Y)) [IsMarkovKernel L] [IsMarkovKernel M]
    (R : (n : ℕ)→X→H n) (hR : ∀ n,Measurable (R n))
    (μ : (n : ℕ)→Measure (H n)) (hAC : ∀ n,P.map (R n)≪μ n)
    (K K' : (n : ℕ)→Kernel (H n) Y)
    (hSame : ∀ n,∀ᵐ h∂μ n,K n h=K' n h)
    (hL : ∀ n,∀ᵐ x∂P,(L x).map (fun z=>z n)=K n (R n x))
    (hM : ∀ n,∀ᵐ x∂P,(M x).map (fun z=>z n)=K' n (R n x))
    (clip : ℕ→ℕ→Y→Y) (hclip : ∀ i j,Measurable (clip i j))
    (hConsL : ∀ i j,i≤j→∀ᵐ x∂P,∀ᵐ z∂L x,z i=clip i j (z j))
    (hConsM : ∀ i j,i≤j→∀ᵐ x∂P,∀ᵐ z∂M x,z i=clip i j (z j)) :
    ∀ᵐ x∂P,L x=M x := by
  have hSingle (n : ℕ) : ∀ᵐ x∂P,(L x).map (fun z=>z n)=(M x).map (fun z=>z n) := by
    filter_upwards [hL n,hM n,ae_of_ae_map (hR n).aemeasurable ((hAC n).ae_le (hSame n))] with x hx hy hz
    exact hx.trans (hz.trans hy.symm)
  have hCl : ∀ᵐ x∂P,∀ i j,i≤j→∀ᵐ z∂L x,z i=clip i j (z j) :=
    ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>ae_all_iff.2 fun hij=>hConsL i j hij
  have hCm : ∀ᵐ x∂P,∀ i j,i≤j→∀ᵐ z∂M x,z i=clip i j (z j) :=
    ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>ae_all_iff.2 fun hij=>hConsM i j hij
  filter_upwards [ae_all_iff.2 hSingle,hCl,hCm] with x hx hl hm
  exact projective_code_law clip hclip hl hm hx

/-- Consistency of actual compact exits is inherited by any version
of their conditional kernel on the law of the retained field. -/
theorem given_projective_consistency {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→X} {F : Ω→ℕ→Y}
    (hA : Measurable A) (hF : Measurable F) (K : Kernel X (ℕ→Y)) [IsMarkovKernel K]
    (hK : Given P A F K) (clip : ℕ→ℕ→Y→Y) (hclip : ∀ i j,Measurable (clip i j))
    (hCons : ∀ i j,i≤j→∀ᵐ x∂P,F x i=clip i j (F x j)) :
    ∀ i j,i≤j→∀ᵐ h∂P.map A,∀ᵐ z∂K h,z i=clip i j (z j) := by
  intro i j hij
  let E : Set (ℕ→Y) := {z|z i=clip i j (z j)}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply i)
    ((hclip i j).comp (measurable_pi_apply j))
  haveI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  apply (Measure.ae_compProd_iff (measurable_snd hE)).1
  rw [←given_sigmaFinite_pair hA hF hK]
  exact (ae_map_iff (hA.prodMk hF).aemeasurable (measurable_snd hE)).2 (hCons i j hij)

/-- Collect the countably many reference level and clipping laws
on a single Borel full-measure field carrier. The reference tests
may involve dependent interior field restriction types. -/
theorem reference_projective_carrier {H Y : Type*} [MeasurableSpace H] [MeasurableSpace Y]
    (μ : Measure H) (K : Kernel H (ℕ→Y)) (B : ℕ→H→Measure Y)
    (clip : ℕ→ℕ→Y→Y)
    (hRef : ∀ n,∀ᵐ h∂μ,(K h).map (fun z=>z n)=B n h)
    (hCons : ∀ i j,i≤j→∀ᵐ h∂μ,∀ᵐ z∂K h,z i=clip i j (z j)) :
    ∃ E : Set H,MeasurableSet E ∧ (∀ᵐ h∂μ,h∈E) ∧
      ∀ h∈E,(∀ n,(K h).map (fun z=>z n)=B n h) ∧
        (∀ i j,i≤j→∀ᵐ z∂K h,z i=clip i j (z j)) := by
  let good : H→Prop := fun h=>(∀ n,(K h).map (fun z=>z n)=B n h) ∧
    (∀ i j,i≤j→∀ᵐ z∂K h,z i=clip i j (z j))
  have hGood : ∀ᵐ h∂μ,good h := by
    filter_upwards [ae_all_iff.2 hRef,ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>
      ae_all_iff.2 fun hij=>hCons i j hij] with h h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hGood)
  refine ⟨Nᶜ,hNm.compl,by rw [ae_iff];simpa using hN0,?_⟩
  intro h hh
  by_contra hn
  exact hh (hN hn)

/-- When the actual retained cap law is absolutely continuous with
respect to the reference cap, both the reference one-level kernel
laws and its consistency are inherited on that actual experiment.
The physical helper need only supply its own corresponding
one-level reads and consistency. -/
theorem reference_projective_kernel_eq {X H Y : Type*} [MeasurableSpace X]
    [MeasurableSpace H] [MeasurableSpace Y]
    (P : Measure X) (μ : Measure H) (R : X→H) (hR : Measurable R)
    (hAC : P.map R≪μ)
    (L : Kernel X (ℕ→Y)) (K : Kernel H (ℕ→Y))
    [IsMarkovKernel L] [IsMarkovKernel K]
    (B : ℕ→H→Measure Y)
    (hRef : ∀ n,∀ᵐ h∂μ,(K h).map (fun z=>z n)=B n h)
    (hActual : ∀ n,∀ᵐ x∂P,(L x).map (fun z=>z n)=B n (R x))
    (clip : ℕ→ℕ→Y→Y) (hclip : ∀ i j,Measurable (clip i j))
    (hConsL : ∀ i j,i≤j→∀ᵐ x∂P,∀ᵐ z∂L x,z i=clip i j (z j))
    (hConsK : ∀ i j,i≤j→∀ᵐ h∂μ,∀ᵐ z∂K h,z i=clip i j (z j)) :
    ∀ᵐ x∂P,L x=K (R x) := by
  have hSame (n : ℕ) : ∀ᵐ x∂P,(L x).map (fun z=>z n)=(K (R x)).map (fun z=>z n) := by
    filter_upwards [hActual n,ae_of_ae_map hR.aemeasurable (hAC.ae_le (hRef n))] with x hx hy
    exact hx.trans hy.symm
  have hCl : ∀ᵐ x∂P,∀ i j,i≤j→∀ᵐ z∂L x,z i=clip i j (z j) :=
    ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>ae_all_iff.2 fun hij=>hConsL i j hij
  have hCk : ∀ᵐ x∂P,∀ i j,i≤j→∀ᵐ z∂K (R x),z i=clip i j (z j) :=
    ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>ae_all_iff.2 fun hij=>
      ae_of_ae_map hR.aemeasurable (hAC.ae_le (hConsK i j hij))
  filter_upwards [ae_all_iff.2 hSame,hCl,hCk] with x hx hl hk
  exact projective_code_law clip hclip hl hk hx

/-- The one-level equality needed in the previous lemma is an
ordinary kernel uniqueness consequence when two actual joint
compact-exit laws are conformally identified. Only the retained
local-field law enters this equality. -/
theorem local_kernel_eq_of_joint_law {Ω Ω' H Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace H] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Ω→H} {B : Ω'→H} {F : Ω→Y} {G : Ω'→Y}
    (hA : Measurable A) (hB : Measurable B) (hF : Measurable F) (hG : Measurable G)
    (K K' : Kernel H Y) [IsMarkovKernel K] [IsMarkovKernel K']
    (hK : Given P A F K) (hK' : Given Q B G K')
    (hJoint : P.map (fun x=>(A x,F x))=Q.map (fun x=>(B x,G x))) :
    ∀ᵐ y∂P.map A,K y=K' y := by
  have hMarg : P.map A=Q.map B := by
    have h := congrArg (Measure.map Prod.fst) hJoint
    rwa [Measure.map_map measurable_fst (hA.prodMk hF),Measure.map_map measurable_fst (hB.prodMk hG)] at h
  letI : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  letI : IsProbabilityMeasure (Q.map B) := Measure.isProbabilityMeasure_map hB.aemeasurable
  have hQ := given_sigmaFinite_pair hB hG hK'
  have hK'' : Given P A F K' := by
    refine given_of_compProd_ae hA.aemeasurable hF.aemeasurable K' ?_
    rw [hMarg,←hQ,hJoint]
  exact given_sigmaFinite_kernel_unique hA hF K K' hK hK''

end IGBlueprint.Lib.N28_2
