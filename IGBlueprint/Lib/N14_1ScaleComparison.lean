import IGBlueprint.Lib.N14_1RecordBand
import IGBlueprint.Lib.N14_1RecordComparison

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Uniform two-order factorization and cross-label overlap on the actual
central records at strip levels ±n give the requisite comparison of the full
marginals of any two candidate bichord laws. In particular the record
convergence uses only their support, with no prior marginal identification. -/
theorem limit_bound_of_scale_factorizations {k : ℝ} {w : Word}
    {ν π : Measure (Curve × Curve)} (hν : Bichord k w ν) (hπ : Bichord k w π)
    {ι : Type} [Fintype ι]
    (E A : ℕ → ι → Set Curve) (D : ℕ → Set Curve)
    (B : ℕ → ι → Kernel Curve Curve) [∀ n i, IsFiniteKernel (B n i)]
    (C' : ℕ → ι → Kernel Curve Curve) [∀ n i, IsSFiniteKernel (C' n i)]
    {c C : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hC : C ≠ ∞)
    (R : ℕ → Set Curve) (hRm : ∀ n, MeasurableSet (R n))
    (hme : ∀ n i, MeasurableSet (E n i))
    (hscale : ∀ᶠ n : ℕ in atTop,
      let T := centralRecordRead (fun e => atLevel (e.sign*(n : ℝ)))
      (∀ i, MapsTo T (E n i) (R n)) ∧
      (∀ i i', ∀ x ∈ R n, ∀ x' ∈ R n, ¬ B n i x ⟂ₘ B n i' x') ∧
      ((ν.map Prod.fst).real (⋃ i, E n i)ᶜ ≤ 1/4) ∧
      ((π.map Prod.fst).real (⋃ i, E n i)ᶜ ≤ 1/4) ∧
      ∀ ρ ∈ ({ν,π} : Set (Measure (Curve × Curve))), ∀ i,
        let Eρ := ((ρ.map Prod.fst).restrict (E n i)).map T
        let Aρ := ((ρ.map Prod.fst).restrict (A n i)).map T
        let Dρ := ((ρ.map Prod.snd).restrict (D n)).map T
        let Pρ := (ρ.restrict (A n i ×ˢ D n)).map (fun z => (T z.1,T z.2))
        c • (Eρ ⊗ₘ B n i) ≤ Pρ ∧ Pρ ≤ C • (Aρ ⊗ₘ B n i) ∧
        c • (Dρ ⊗ₘ C' n i).map Prod.swap ≤ Pρ ∧ Pρ ≤ C • (Dρ ⊗ₘ C' n i).map Prod.swap) :
    LimitBound (ν.map Prod.fst) (π.map Prod.fst) ∨
      LimitBound (π.map Prod.fst) (ν.map Prod.fst) := by
  letI := hν.1
  letI := hπ.1
  let T := fun n : ℕ => centralRecordRead (fun e => atLevel (e.sign*(n : ℝ)))
  have hT (n : ℕ) : Measurable (T n) :=
    measurable_centralRecordRead _ fun e => isClosed_atLevel (e.sign*n)
  let K := (Fintype.card ι : ℝ≥0∞)*(C/c)^2
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top (ENNReal.div_ne_top hC hc))
  refine limitBound_or_of_truncations (R := T) hT
    (bichord_ae_centralRecord_levels hν).1 (bichord_ae_centralRecord_levels hπ).1
    (E := fun n => ⋃ i, E n i) (F := fun n => ⋃ i, E n i)
    (fun n => MeasurableSet.iUnion (hme n)) (fun n => MeasurableSet.iUnion (hme n))
    (δ := 1/4) (by norm_num) (by norm_num) (K := K.toNNReal) ?_
  filter_upwards [hscale] with n hn
  obtain ⟨hcarry,hov,hcovν,hcovπ,hfac⟩ := hn
  have h := record_comparison_of_factorization ν π (T n) (hT n) (T n) (hT n)
    id measurable_id (E n) (A n) (D n) (B n) (C' n) hc hc'
    (hRm n) hcarry hov (hme n) hfac
  change (((ν.map Prod.fst).restrict (⋃ i, E n i)).map (id ∘ T n) ≤ K • (π.map Prod.fst).map (id ∘ T n)) ∨
    (((π.map Prod.fst).restrict (⋃ i, E n i)).map (id ∘ T n) ≤ K • (ν.map Prod.fst).map (id ∘ T n)) at h
  rw [ENNReal.coe_toNNReal hK]
  exact h.imp (fun h => ⟨hcovν,h⟩)
    (fun h => ⟨hcovπ,h⟩)

end IGBlueprint.Lib.N14_1
