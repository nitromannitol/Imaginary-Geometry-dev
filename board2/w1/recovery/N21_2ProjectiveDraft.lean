import IGBlueprint.Lib.N21_2
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib

set_option autoImplicit false
noncomputable section
open Set Finset Filter Topology MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal
namespace IGBlueprint.Lib.N21_2

variable {X : ℕ → Type} [∀ n,MeasurableSpace (X n)] [∀ n,StandardBorelSpace (X n)]
  [∀ n,Nonempty (X n)]

/-- Consistent probability laws on a countable sequence of restriction
spaces have a joint law on their compatible sequences. The conditional
kernel of the next space given its restriction defines the forward
trajectory. -/
theorem exists_compatible_sequence (μ : ∀ n,Measure (X n)) [∀ n,IsProbabilityMeasure (μ n)]
    (p : ∀ n,X (n+1)→X n) (hp : ∀ n,Measurable (p n))
    (hc : ∀ n,(μ (n+1)).map (p n)=μ n) :
    ∃ Q : Measure (∀ n,X n),IsProbabilityMeasure Q ∧
      (∀ n,Q.map (fun x=>x n)=μ n) ∧
      (∀ᵐ x∂Q,∀ n,p n (x (n+1))=x n) := by
  let last (n : ℕ) (x : ∀ i : Finset.Iic n,X i) : X n := x ⟨n,Finset.mem_Iic.2 le_rfl⟩
  have hlast (n : ℕ) : Measurable (last n) := measurable_pi_apply _
  let k (n : ℕ) := condDistrib id (p n) (μ (n+1))
  let κ (n : ℕ) := (k n).comap (last n) (hlast n)
  let Q := Kernel.trajMeasure (μ 0) κ
  haveI : ∀ n,IsMarkovKernel (κ n) := fun n=>by dsimp [κ,k]; infer_instance
  haveI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hpair (n : ℕ) (hμ : Q.map (fun x=>x n)=μ n) :
      Q.map (fun x=>(x n,x (n+1)))=(μ (n+1)).map (fun x=>(p n x,x)) := by
    have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (μ₀:=μ 0) (κ:=κ) (a:=n)
    change Q.map (frestrictLe n) ⊗ₘ κ n = Q.map (fun x=>(frestrictLe n x,x (n+1))) at h
    have hproj : Measurable (fun x : (∀ i : Finset.Iic n,X i) × X (n+1)=>(last n x.1,x.2)) :=
      ((hlast n).comp measurable_fst).prodMk measurable_snd
    have he := congrArg (fun ν=>ν.map (fun x : (∀ i : Finset.Iic n,X i) × X (n+1)=>(last n x.1,x.2))) h
    rw [Measure.map_map hproj (by fun_prop)] at he
    change ((Q.map (frestrictLe n)) ⊗ₘ κ n).map _=Q.map (fun x=>(x n,x (n+1))) at he
    have hd : (μ (n+1)).map (fun x=>(p n x,x)) = (μ (n+1)).map (p n) ⊗ₘ k n :=
      (compProd_map_condDistrib (hp n).aemeasurable measurable_id.aemeasurable).symm
    rw [← he,hd,hc n,← hμ]
    ext S hS
    rw [Measure.map_apply hproj hS,Measure.compProd_apply (hproj hS),Measure.compProd_apply hS]
    have hm : Measurable (fun a : X n=>(k n a) ((fun b : X (n+1)=>(a,b)) ⁻¹' S)) :=
      Kernel.measurable_kernel_prodMk_left (κ:=k n) hS
    change (∫⁻ a, k n (last n a) (Prod.mk (last n a) ⁻¹' S) ∂Q.map (frestrictLe n)) = _
    rw [lintegral_map hm (measurable_pi_apply n)]
    exact lintegral_map (hm.comp (hlast n)) (measurable_frestrictLe n)
  have hzero : Q.map (fun x=>x 0)=μ 0 := by
    have h := Kernel.traj_map_frestrictLe (κ:=κ) 0 0
    rw [Kernel.partialTraj_self] at h
    change (Kernel.traj κ 0).map (frestrictLe 0)=Kernel.id at h
    have hQ : Q.map (frestrictLe 0)=(μ 0).map (MeasurableEquiv.piUnique _).symm := by
      change (Kernel.trajMeasure (μ 0) κ).map (frestrictLe 0)=_
      rw [Kernel.trajMeasure,Measure.map_comp _ _ (by fun_prop),h,Measure.id_comp]
    have he := congrArg (fun ν=>ν.map (last 0)) hQ
    rw [Measure.map_map (hlast 0) (by fun_prop),Measure.map_map (hlast 0) (MeasurableEquiv.piUnique _).symm.measurable] at he
    change Q.map (fun x=>x 0)=(μ 0).map id at he
    rwa [Measure.map_id] at he
  have hmarg (n : ℕ) : Q.map (fun x=>x n)=μ n := by
    induction n with
    | zero=>exact hzero
    | succ n ih=>
      have h := congrArg (fun ν=>ν.map (Prod.snd : X n × X (n+1)→X (n+1))) (hpair n ih)
      rw [Measure.map_map measurable_snd (by fun_prop),Measure.map_map measurable_snd (by fun_prop)] at h
      change Q.map (fun x=>x (n+1))=(μ (n+1)).map id at h
      rwa [Measure.map_id] at h
  refine ⟨Q,inferInstance,hmarg,ae_all_iff.2 fun n=>?_⟩
  have hgraph : MeasurableSet {x : X n × X (n+1) | p n x.2=x.1} :=
    measurableSet_eq_fun ((hp n).comp measurable_snd) measurable_fst
  have he : ∀ᵐ x∂(μ (n+1)).map (fun x=>(p n x,x)),p n x.2=x.1 :=
    ae_map_iff ((hp n).prodMk measurable_id).aemeasurable hgraph |>.2 (ae_of_all _ fun _=>rfl)
  rw [← hpair n (hmarg n)] at he
  exact (ae_map_iff (by fun_prop : AEMeasurable (fun x : ∀ n,X n=>(x n,x (n+1))) Q) hgraph).1 he

end IGBlueprint.Lib.N21_2
