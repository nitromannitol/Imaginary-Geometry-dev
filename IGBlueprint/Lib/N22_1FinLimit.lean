import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Node 22.1: inverse limits of probability laws

A sequence of laws `Q i` on a standard Borel space with maps carrying `Q (i+1)` to `Q i` is the
sequence of marginals of one law of compatible sequences (`exists_inverse_limit`, by the theorem
of Ionescu-Tulcea).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N22_1Fin

theorem map_compProd_comap {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ] {g : X → Y} (hg : Measurable g)
    (η : Kernel Y Z) [IsMarkovKernel η] :
    (μ ⊗ₘ (η.comap g hg)).map (fun z => (g z.1, z.2)) = (μ.map g) ⊗ₘ η := by
  have hm : Measurable fun z : X × Z => (g z.1, z.2) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.map_apply hm (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (η.measurable_coe hB) hg]
    have : (fun z : X × Z => (g z.1, z.2)) ⁻¹' (A ×ˢ B) = (g ⁻¹' A) ×ˢ B := by ext; simp
    rw [this, Measure.compProd_apply_prod (hg hA) hB]
    rfl
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.compProd_apply_univ,
      Measure.compProd_apply_univ, Measure.map_apply hg MeasurableSet.univ, preimage_univ]

theorem exists_inverse_limit {S : Type} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (Q : ℕ → Measure S) (hQ : ∀ i, IsProbabilityMeasure (Q i)) (ρ : ℕ → S → S)
    (hρ : ∀ i, Measurable (ρ i)) (h : ∀ i, (Q (i + 1)).map (ρ i) = Q i) :
    ∃ T : Measure (ℕ → S), IsProbabilityMeasure T ∧ (∀ i, T.map (fun x => x i) = Q i) ∧
      ∀ i, ∀ᵐ x ∂T, ρ i (x (i + 1)) = x i := by
  let g : (n : ℕ) → ((i : Finset.Iic n) → S) → S := fun n y => y ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hg : ∀ n, Measurable (g n) := fun n => measurable_pi_apply _
  let η : (n : ℕ) → Kernel S S := fun n => condDistrib id (ρ n) (Q (n + 1))
  let κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → S) S := fun n => (η n).comap (g n) (hg n)
  have : ∀ n, IsMarkovKernel (κ n) := fun n => inferInstance
  let T : Measure (ℕ → S) := Kernel.trajMeasure (X := fun _ => S) (Q 0) κ
  have hT : IsProbabilityMeasure T := inferInstance
  have hstep : ∀ n, T.map (fun x => (x n, x (n + 1))) = (T.map fun x => x n) ⊗ₘ η n := fun n => by
    have h1 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => S) (μ₀ := Q 0) (κ := κ) (a := n)
    have h2 := congrArg (fun ν => Measure.map (fun z : ((i : Finset.Iic n) → S) × S =>
      (g n z.1, z.2)) ν) h1
    have hfr : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => S) n) := by fun_prop
    have hm1 : Measurable fun z : ((i : Finset.Iic n) → S) × S => (g n z.1, z.2) :=
      ((hg n).comp measurable_fst).prodMk measurable_snd
    have hm2 : Measurable fun x : ℕ → S =>
        (Preorder.frestrictLe (π := fun _ : ℕ => S) n x, x (n + 1)) :=
      hfr.prodMk (measurable_pi_apply _)
    rw [map_compProd_comap _ (hg n) (η n), Measure.map_map (hg n) hfr,
      Measure.map_map hm1 hm2] at h2
    exact h2.symm
  have hpair : ∀ n, T.map (fun x => x n) = Q n →
      T.map (fun x => (x n, x (n + 1))) = (Q (n + 1)).map fun s => (ρ n s, s) := fun n hn => by
    rw [hstep n, hn, ← h n]
    exact compProd_map_condDistrib (hρ n).aemeasurable aemeasurable_id
  have hmarg : ∀ n, T.map (fun x => x n) = Q n := by
    intro n
    induction n with
    | zero =>
      have h0 := Kernel.traj_map_frestrictLe (X := fun _ => S) (κ := κ) 0 0
      show (Kernel.trajMeasure (X := fun _ => S) (Q 0) κ).map _ = _
      have e : (fun x : ℕ → S => x 0) = g 0 ∘ Preorder.frestrictLe (π := fun _ : ℕ => S) 0 := rfl
      have hfr : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => S) 0) := by fun_prop
      rw [e, ← Measure.map_map (hg 0) hfr]
      unfold Kernel.trajMeasure
      rw [Measure.map_comp _ _ hfr, h0, Kernel.partialTraj_self, Measure.id_comp,
        Measure.map_map (hg 0) (MeasurableEquiv.measurable _)]
      convert Measure.map_id using 2
      funext s
      exact (MeasurableEquiv.piUnique fun i : Finset.Iic 0 => (fun _ : ℕ => S) i).apply_symm_apply s
    | succ n ih =>
      have h1 := hpair n ih
      have h2 := congrArg (Measure.map Prod.snd) h1
      have hm2 : Measurable fun x : ℕ → S => (x n, x (n + 1)) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hm3 : Measurable fun s => (ρ n s, s) := (hρ n).prodMk measurable_id
      rw [Measure.map_map measurable_snd hm2, Measure.map_map measurable_snd hm3] at h2
      exact h2.trans Measure.map_id
  refine ⟨T, hT, hmarg, fun n => ?_⟩
  have hset : MeasurableSet {z : S × S | ρ n z.2 = z.1} :=
    measurableSet_eq_fun ((hρ n).comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ z ∂T.map (fun x => (x n, x (n + 1))), ρ n z.2 = z.1 := by
    rw [hpair n (hmarg n)]
    exact (ae_map_iff ((hρ n).prodMk measurable_id).aemeasurable hset).2 (.of_forall fun _ => rfl)
  exact ae_of_ae_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable h1

end IGBlueprint.Lib.N22_1Fin
