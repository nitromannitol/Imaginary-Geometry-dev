import IGBlueprint.Lib.N27_5DependentCompletion

/-! In the retained union-record fiber the two original stopped
arcs and the two reference stopped arcs are read by the same
deterministic cap readers of a single observed field. Domination
of that field implies domination of the entire three-coordinate
observation. The completion retains the actual past. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5DualCompletion

/-- Joint reference completion of both stopped graphs and their
one common observed field, with an arbitrary conull condition of
the same reference field and the retained past. -/
theorem ae_dual_graph_completion {Ω Y A Z C D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace Z] [MeasurableEq Z] [MeasurableSpace C] [MeasurableEq C]
    [MeasurableSpace D] [MeasurableEq D]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure A) [IsProbabilityMeasure Q]
    (past : Ω→Y) (obs : Ω→Z×C×D) (hPast : Measurable past) (hObs : Measurable obs)
    (K : Kernel Y (Z×C×D)) [IsMarkovKernel K]
    (f : A→Z) (c : Y×A→C) (d : Y×A→D)
    (hf : Measurable f) (hc : Measurable c) (hd : Measurable d)
    (G : Y×Z→C) (J : Y×Z→D)
    (hG : Measurable G) (hJ : Measurable J)
    (hLaw : P.map (fun ω=>(past ω,obs ω))=(P.map past) ⊗ₘ K)
    (hField : ∀ᵐ y∂P.map past,(K y).map Prod.fst≪Q.map f)
    (hActual : ∀ᵐ y∂P.map past,∀ᵐ p∂K y,
      p.2.1=G (y,p.1) ∧ p.2.2=J (y,p.1))
    (hRef : ∀ᵐ y∂P.map past,∀ᵐ a∂Q,c (y,a)=G (y,f a) ∧ d (y,a)=J (y,f a))
    {Good : Y×A→Prop} (hGood : ∀ᵐ a∂(P.map past).prod Q,Good a) :
    ∀ᵐ ω∂P,∃ a,Good (past ω,a) ∧ f a=(obs ω).1 ∧
      c (past ω,a)=(obs ω).2.1 ∧ d (past ω,a)=(obs ω).2.2 := by
  let R (p : Y×A) : Z×C×D := (f p.2,c p,d p)
  have hR : Measurable R := (hf.comp measurable_snd).prodMk (hc.prodMk hd)
  have hDom : ∀ᵐ y∂P.map past,K y≪Q.map (fun a=>R (y,a)) := by
    filter_upwards [hField,hActual,hRef] with y hF hA hB
    let G₀ (z : Z) := G (y,z)
    let J₀ (z : Z) := J (y,z)
    have hG₀ : Measurable G₀ := hG.comp measurable_prodMk_left
    have hJ₀ : Measurable J₀ := hJ.comp measurable_prodMk_left
    have h :=
      N27_5JointGraphs.joint_graph_observation_ac (K y) Q
        (Y₁:=Prod.fst) (Y₂:=f) measurable_fst.aemeasurable hf.aemeasurable hF
        (C₁:=fun p=>p.2.1) (D₁:=fun p=>p.2.2)
        (C₂:=fun a=>c (y,a)) (D₂:=fun a=>d (y,a))
        G₀ J₀ hG₀ hJ₀ (hA.mono fun _ h=>h.1) (hA.mono fun _ h=>h.2)
        (hB.mono fun _ h=>h.1) (hB.mono fun _ h=>h.2)
    have he : (fun p : Z×C×D=>(p.1,p.2.1,p.2.2))=id := by funext p;rcases p with ⟨a,b,c⟩;rfl
    rw [he,Measure.map_id] at h
    exact h
  have h := N27_5DependentCompletion.ae_past_preserving_dependent_completion
    P Q past obs hPast hObs K R hR hLaw hDom hGood
  filter_upwards [h] with ω ⟨a,ha,he⟩
  exact ⟨a,ha,congrArg Prod.fst he,congrArg (fun p=>p.2.1) he,
    congrArg (fun p=>p.2.2) he⟩

end IGBlueprint.Lib.N27_5DualCompletion

#print axioms IGBlueprint.Lib.N27_5DualCompletion.ae_dual_graph_completion
