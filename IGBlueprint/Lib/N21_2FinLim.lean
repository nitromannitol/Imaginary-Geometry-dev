import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib
import IGBlueprint.Laws

/-! # Node 21.2: a projective limit of laws on standard Borel spaces -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Finset Preorder
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_2Fin

/-- A consistent sequence of laws on standard Borel spaces is the sequence of marginals of one law. -/
theorem exists_invLimit {X : ℕ → Type} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    [∀ n, Nonempty (X n)] (Λ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (Λ n)]
    (pr : ∀ n, X (n + 1) → X n) (hpr : ∀ n, Measurable (pr n)) (h : ∀ n, (Λ (n + 1)).map (pr n) = Λ n) :
    ∃ M : Measure (∀ n, X n), IsProbabilityMeasure M ∧ (∀ n, M.map (fun x => x n) = Λ n) ∧
      ∀ᵐ x ∂M, ∀ n, pr n (x (n + 1)) = x n := by
  have hev : ∀ n : ℕ, Measurable fun x : (∀ i : Finset.Iic n, X i) => x ⟨n, Finset.mem_Iic.2 le_rfl⟩ :=
    fun n => measurable_pi_apply _
  have hpm : ∀ n, Measurable fun y : X (n + 1) => (pr n y, y) := fun n => (hpr n).prodMk measurable_id
  let κ : ∀ n : ℕ, Kernel (∀ i : Finset.Iic n, X i) (X (n + 1)) := fun n =>
    (condDistrib (fun y : X (n + 1) => y) (pr n) (Λ (n + 1))).comap _ (hev n)
  have hκ : ∀ n, IsMarkovKernel (κ n) := fun n => by
    show IsMarkovKernel (Kernel.comap _ _ _); infer_instance
  let M := Kernel.trajMeasure (Λ 0) κ
  have hpair : ∀ n, M.map (fun x => x n) = Λ n →
      M.map (fun x => (x n, x (n + 1))) = (Λ (n + 1)).map (fun y => (pr n y, y)) := fun n hn => by
    have h1 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (μ₀ := Λ 0) (κ := κ) (a := n)
    have h2 : Measurable fun x : (∀ i : Finset.Iic n, X i) × X (n + 1) =>
        (x.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩, x.2) := ((hev n).comp measurable_fst).prodMk measurable_snd
    have h3 := congrArg (Measure.map (fun x : (∀ i : Finset.Iic n, X i) × X (n + 1) =>
        (x.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩, x.2))) h1
    rw [Measure.map_map h2 (by fun_prop)] at h3
    refine Eq.trans h3.symm ?_
    have h4 : ((M.map (frestrictLe n)) ⊗ₘ κ n).map (fun x : (∀ i : Finset.Iic n, X i) × X (n + 1) =>
        (x.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩, x.2)) =
        ((M.map (frestrictLe n)).map fun x => x ⟨n, Finset.mem_Iic.2 le_rfl⟩) ⊗ₘ
          condDistrib (fun y : X (n + 1) => y) (pr n) (Λ (n + 1)) := by
      ext S hS
      rw [Measure.map_apply h2 hS, Measure.compProd_apply (h2 hS), Measure.compProd_apply hS,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hS) (hev n)]
      rfl
    rw [h4, Measure.map_map (hev n) (by fun_prop)]
    have h5 : M.map ((fun x : (∀ i : Finset.Iic n, X i) => x ⟨n, Finset.mem_Iic.2 le_rfl⟩) ∘
        frestrictLe n) = (Λ (n + 1)).map (pr n) := by rw [h n]; exact hn
    rw [h5]
    exact compProd_map_condDistrib (X := pr n) (Y := fun y : X (n + 1) => y) (μ := Λ (n + 1))
      (hpr n).aemeasurable measurable_id.aemeasurable
  have hmarg : ∀ n, M.map (fun x => x n) = Λ n := fun n => by
    induction n with
    | zero =>
      have h1 : M.map (frestrictLe 0) = (Λ 0).map (MeasurableEquiv.piUnique _).symm := by
        show (Kernel.trajMeasure (Λ 0) κ).map (frestrictLe 0) = _
        rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
          Kernel.partialTraj_self, Measure.id_comp]
      have h2 := congrArg (Measure.map fun x : (∀ i : Finset.Iic 0, X i) =>
        x ⟨0, Finset.mem_Iic.2 le_rfl⟩) h1
      rw [Measure.map_map (hev 0) (by fun_prop), Measure.map_map (hev 0)
        (MeasurableEquiv.measurable _)] at h2
      exact h2.trans Measure.map_id
    | succ n ih =>
      have h1 := congrArg (Measure.map Prod.snd) (hpair n ih)
      rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map measurable_snd
        (hpm n)] at h1
      exact h1.trans Measure.map_id
  refine ⟨M, inferInstance, hmarg, ae_all_iff.2 fun n => ?_⟩
  have hS : MeasurableSet {z : X n × X (n + 1) | pr n z.2 = z.1} :=
    measurableSet_eq_fun ((hpr n).comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ z ∂M.map (fun x => (x n, x (n + 1))), pr n z.2 = z.1 := by
    rw [hpair n (hmarg n), ae_map_iff (hpm n).aemeasurable hS]
    exact Eventually.of_forall fun _ => rfl
  exact ae_of_ae_map (by fun_prop) h1

end IGBlueprint.Lib.N21_2Fin
