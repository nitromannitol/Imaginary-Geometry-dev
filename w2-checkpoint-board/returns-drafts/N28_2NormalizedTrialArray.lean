import IGBlueprint.Lib.N28_2RecordedTrialAssembly
import IGBlueprint.Lib.N28_2ProjectiveCodeLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A full normalized trial code is conditionally identified by
its actual compact-level laws whenever the record field belongs to
the Borel reference carrier. No independence between successive
levels of one helper is used. -/
theorem normalized_selected_comparison {Ω A H C Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace H]
    [MeasurableSpace C] [MeasurableSpace Y]
    {Z : ℕ→Type*} [∀ j,MeasurableSpace (Z j)]
    (P : Measure Ω) (R : Ω→A) (H₀ : Ω→H)
    (L : (j : ℕ)→Kernel H (Z j))
    (i : A→ℕ→ℕ)
    (N : ℕ→(j : ℕ)→A×Z j→ℕ→Y) (hN : ∀ n j,Measurable (N n j))
    (K : Kernel C (ℕ→Y))
    [∀ j,IsMarkovKernel (L j)] [IsMarkovKernel K]
    (G : ℕ→Ω→C) (B : ℕ→C→Measure Y) {E : Set C}
    (clip : ℕ→ℕ→Y→Y) (hclip : ∀ i j,Measurable (clip i j))
    (hRef : ∀ h∈E,(∀ m,(K h).map (fun z=>z m)=B m h) ∧
      (∀ r s,r≤s→∀ᵐ z∂K h,z r=clip r s (z s)))
    (hGood : ∀ᵐ x∂P,∀ᶠ n in atTop,G n x∈E)
    (hLevels : ∀ᵐ x∂P,∀ᶠ n in atTop,∀ m,
      (L (i (R x) n) (H₀ x)).map (fun z=>N n (i (R x) n) (R x,z) m)=B m (G n x))
    (hCons : ∀ᵐ x∂P,∀ᶠ n in atTop,∀ r s,r≤s→
      ∀ᵐ z∂(L (i (R x) n) (H₀ x)),N n (i (R x) n) (R x,z) r=
        clip r s (N n (i (R x) n) (R x,z) s)) :
    ∀ᵐ x∂P,∀ᶠ n in atTop,
      (L (i (R x) n) (H₀ x)).map (fun z=>N n (i (R x) n) (R x,z))=K (G n x) := by
  filter_upwards [hGood,hLevels,hCons] with x hx hL hC
  filter_upwards [hx,hL,hC] with n hn hLevel hCo
  let μ := L (i (R x) n) (H₀ x)
  let F := fun z=>N n (i (R x) n) (R x,z)
  have hF : Measurable F := (hN n _).comp measurable_prodMk_left
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure (μ.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hRef' := hRef (G n x) hn
  have hC' (r s : ℕ) (hrs : r≤s) :
      ∀ᵐ z∂μ.map F,z r=clip r s (z s) := by
    apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun (measurable_pi_apply r)
      ((hclip r s).comp (measurable_pi_apply s)))).2
    exact hCo r s hrs
  have hEq (m : ℕ) : (μ.map F).map (fun z=>z m)=(K (G n x)).map (fun z=>z m) := by
    rw [Measure.map_map (measurable_pi_apply m) hF,hRef'.1 m]
    exact hLevel m
  exact projective_code_law clip hclip hC' hRef'.2 hEq

/-- The actual fixed original helper array has infinitely many
successful normalized wall trials, once the selected helper's
conditional normalized-code law has the exact reference kernel
and the retained field satisfies the reference coin-tail event.
The normalization may vary with both record and trial position. -/
theorem ae_normalized_selected_trials {Ω A H C Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace H]
    [MeasurableSpace C] [MeasurableSpace Y]
    {Z : ℕ→Type*} [∀ j,MeasurableSpace (Z j)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω→A) (H₀ : Ω→H) (hR : Measurable R) (hH : Measurable H₀)
    (L : (j : ℕ)→Kernel H (Z j)) [∀ j,IsMarkovKernel (L j)]
    (i : A→ℕ→ℕ) (hi : Measurable i) (hinj : ∀ᵐ a∂P.map R,Function.Injective (i a))
    (N : ℕ→(j : ℕ)→A×Z j→Y) (hN : ∀ n j,Measurable (N n j))
    (K : Kernel C Y) [IsMarkovKernel K] {D : Set Y} (hD : MeasurableSet D)
    (G : ℕ→Ω→C)
    (hCompare : ∀ᵐ x∂P,∀ᶠ n in atTop,
      (L (i (R x) n) (H₀ x)).map (fun z=>N n (i (R x) n) (R x,z))=K (G n x))
    (hCoin : ∀ᵐ x∂P,∀ᵐ u∂Measure.infinitePi (fun _ : ℕ=>bankCoin),
      ∀ M : ℕ,∃ n≥M,u n<(K (G n x) D).toReal) :
    let μ := P⊗ₘ dependentArrayKernel (fun j=>(L j).comap H₀ hH)
    ∀ᵐ y∂μ,∀ M : ℕ,∃ n≥M,N n (i (R y.1) n) (R y.1,y.2 (i (R y.1) n))∈D := by
  intro μ
  let D' (n j : ℕ) : Set (A×Z j) := N n j ⁻¹' D
  have hD' (n j : ℕ) : MeasurableSet (D' n j) := hN n j hD
  apply ae_selected_indexed_trials_of_coin P R H₀ hR hH L i hi hinj D' hD'
  filter_upwards [hCompare,hCoin] with x hx hCoin'
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 hx
  filter_upwards [hCoin'] with u hu M
  obtain ⟨n,hn,hs⟩ := hu (max M M₀)
  have h := congrArg (fun μ : Measure Y=>μ D) (hM₀ n ((le_max_right _ _).trans hn))
  rw [Measure.map_apply ((hN n _).comp measurable_prodMk_left) hD] at h
  exact ⟨n,(le_max_left _ _).trans hn,by rw [show
    L (i (R x) n) (H₀ x) (Prod.mk (R x) ⁻¹' D' n (i (R x) n))=K (G n x) D from h];exact hs⟩

end IGBlueprint.Lib.N28_2
