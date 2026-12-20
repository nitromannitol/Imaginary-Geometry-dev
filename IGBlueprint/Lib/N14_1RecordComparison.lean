import IGBlueprint.Lib.N14_1Order
import IGBlueprint.Lib.N14_1Labels

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- At a fixed strip scale the two sampling-order comparisons on exact
records, together with cross-label reference overlap, imply domination of
the reconstructed longer-label law in one of the two orders. The measures
here are the actual unnormalized restrictions before taking records. -/
theorem record_comparison_of_factorization
    {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    (ν π : Measure (Curve × Curve)) [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (read : Curve → X) (hread : Measurable read) (readR : Curve → Y) (hreadR : Measurable readR)
    (draw : X → Curve) (hdraw : Measurable draw)
    (E A : ι → Set Curve) (D : Set Curve)
    (B : ι → Kernel X Y) [∀ i, IsFiniteKernel (B i)]
    (C' : ι → Kernel Y X) [∀ i, IsSFiniteKernel (C' i)]
    {c C : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    {R : Set X} (hRm : MeasurableSet R) (hR : ∀ i, MapsTo read (E i) R)
    (hov : ∀ i i', ∀ x ∈ R, ∀ x' ∈ R, ¬ B i x ⟂ₘ B i' x')
    (hme : ∀ i, MeasurableSet (E i))
    (hfac : ∀ ρ ∈ ({ν,π} : Set (Measure (Curve × Curve))), ∀ i,
      let Eρ := ((ρ.map Prod.fst).restrict (E i)).map read
      let Aρ := ((ρ.map Prod.fst).restrict (A i)).map read
      let Dρ := ((ρ.map Prod.snd).restrict D).map readR
      let Pρ := (ρ.restrict (A i ×ˢ D)).map (fun z => (read z.1,readR z.2))
      c • (Eρ ⊗ₘ B i) ≤ Pρ ∧ Pρ ≤ C • (Aρ ⊗ₘ B i) ∧
      c • (Dρ ⊗ₘ C' i).map Prod.swap ≤ Pρ ∧ Pρ ≤ C • (Dρ ⊗ₘ C' i).map Prod.swap) :
    let K := (Fintype.card ι : ℝ≥0∞)*(C/c)^2
    let T := draw ∘ read
    (((ν.map Prod.fst).restrict (⋃ i, E i)).map T ≤ K • (π.map Prod.fst).map T) ∨
    (((π.map Prod.fst).restrict (⋃ i, E i)).map T ≤ K • (ν.map Prod.fst).map T) := by
  intro K T
  let EL := fun (ρ : Measure (Curve × Curve)) i => ((ρ.map Prod.fst).restrict (E i)).map read
  let AL := fun (ρ : Measure (Curve × Curve)) i => ((ρ.map Prod.fst).restrict (A i)).map read
  let DR := fun ρ : Measure (Curve × Curve) => ((ρ.map Prod.snd).restrict D).map readR
  let P := fun (ρ : Measure (Curve × Curve)) i => (ρ.restrict (A i ×ˢ D)).map (fun z => (read z.1,readR z.2))
  haveI (i : ι) : IsFiniteMeasure (EL ν i) := by dsimp [EL]; infer_instance
  haveI (i : ι) : IsFiniteMeasure (EL π i) := by dsimp [EL]; infer_instance
  haveI (i : ι) : IsFiniteMeasure (AL ν i) := by dsimp [AL]; infer_instance
  haveI (i : ι) : IsFiniteMeasure (AL π i) := by dsimp [AL]; infer_instance
  haveI : IsFiniteMeasure (DR ν) := by dsimp [DR]; infer_instance
  haveI : IsFiniteMeasure (DR π) := by dsimp [DR]; infer_instance
  have hν (i : ι) := hfac ν (by simp) i
  have hπ (i : ι) := hfac π (by simp) i
  have hcarry (ρ : Measure (Curve × Curve)) (i : ι) : EL ρ i Rᶜ = 0 := by
    have hAE : ∀ᵐ x ∂(ρ.map Prod.fst).restrict (E i), read x ∈ R := by
      filter_upwards [ae_restrict_mem (hme i)] with x hx
      exact hR i hx
    have hAE' : ∀ᵐ x ∂EL ρ i, x ∈ R :=
      (ae_map_iff hread.aemeasurable hRm).2 hAE
    exact measure_eq_zero_iff_ae_notMem.2 (hAE'.mono fun x hx => not_not.2 hx)
  obtain ⟨F,hF,hFπ,hFν⟩ := hahn_decomposition (DR ν) (DR π)
  have hFν' : (DR ν).restrict Fᶜ ≤ (DR π).restrict Fᶜ := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
    exact hFν _ (hs.inter hF.compl) inter_subset_right
  have hFπ' : (DR π).restrict F ≤ (DR ν).restrict F := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
    exact hFπ _ (hs.inter hF) inter_subset_right
  have hcomp := one_order B C' hc hc'
    (Eν := EL ν) (Eπ := EL π) (Aν := AL ν) (Aπ := AL π)
    (Dν := DR ν) (Dπ := DR π) (Pν := P ν) (Pπ := P π)
    (fun i => ⟨(hν i).1,(hν i).2.1⟩) (fun i => ⟨(hπ i).1,(hπ i).2.1⟩)
    (fun i => (hν i).2.2) (fun i => (hπ i).2.2) hov (hcarry ν) (hcarry π) hF hFν' hFπ'
  have hsum (ρ σ : Measure (Curve × Curve)) (h : ∀ i, EL ρ i ≤ (C/c)^2 • AL σ i) :
      ((ρ.map Prod.fst).restrict (⋃ i, E i)).map T ≤ K • (σ.map Prod.fst).map T := by
    exact map_restrict_label_union_le (hdraw.comp hread)
      (fun i => map_record_comparison hread hdraw (h i))
  exact hcomp.imp (hsum ν π) (hsum π ν)

end IGBlueprint.Lib.N14_1
