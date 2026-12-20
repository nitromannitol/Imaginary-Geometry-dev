import IGBlueprint.Lib.N29_4FullDriver
import Mathlib.MeasureTheory.Constructions.Projective

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The full capacity driver has the reference driving law, since every
finite coordinate cylinder can be compared on a sufficiently large
bounded physical window. -/
theorem full_driver_law {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {V W : Ω → ℝ≥0 → ℝ} (hWm : Measurable W)
    (hW : ∀ᵐ x ∂P, Continuous (W x) ∧ V x = W x ∘ (X x).cap)
    (hinf : ∀ᵐ x ∂P, Tendsto (X x).cap atTop atTop)
    {ν : Measure Drive} [IsProbabilityMeasure ν]
    (hWin : ∀ (R : ℝ), 0 < R → ∀ (T : ℝ≥0), 0 < T →
      ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀) (Y : Ω × (ℕ → ℝ) → Drive),
        HasLawOn (P.prod P₀) Y ν ∧
        ∀ᵐ p ∂(P.prod P₀), (X p.1).track T ⊆ ball 0 R →
          ∀ t ≤ T, (Y p).W ((X p.1).cap t) = V p.1 t) :
    HasLawOn P W (ν.map Drive.W) := by
  refine ⟨hWm.aemeasurable,?_⟩
  have hmono (I : Finset ℝ≥0) (D : Set (I → ℝ)) (hD : MeasurableSet D) :
      P (W ⁻¹' cylinder I D) ≤ ν (Drive.W ⁻¹' cylinder I D) := by
    let K := I.sup id
    have hK (i : I) : (i : ℝ≥0) ≤ K := Finset.le_sup (f := id) i.2
    let A := W ⁻¹' cylinder I D
    let E := fun T : ℕ => A ∩ {x | (K:ℝ) ≤ observedCapacity (X x) (T+1)}
    have hAm : MeasurableSet A := (hWm.comp measurable_id) (hD.cylinder _)
    have hEm (T : ℕ) : MeasurableSet (E T) := hAm.inter
      (measurableSet_le measurable_const ((measurable_observedCapacity hA _).mono (F.le _) le_rfl))
    have hE (T : ℕ) : P (E T) ≤ ν (Drive.W ⁻¹' cylinder I D) := by
      let t₀ : ℝ≥0 := T+1
      let B := fun n : ℕ => E T ∩ physicalBound X t₀ n
      have hBm (n : ℕ) : MeasurableSet (B n) := (hEm T).inter
        (measurableSet_physicalBound (fun t => (hA t).mono (F.le t) le_rfl) t₀ n)
      have hBmono : Monotone B := fun i j hij x hx => ⟨hx.1,fun r => (hx.2 r).trans (by exact_mod_cast hij)⟩
      refine measure_le_of_exhaustion hBmono ?_ ?_
      · filter_upwards [hX] with x hx he
        obtain ⟨R,hR⟩ := (N29_3.isCompact_image hx.1 t₀).isBounded.subset_closedBall (0 : ℂ)
        obtain ⟨n,hn⟩ := exists_nat_ge R
        exact mem_iUnion.2 ⟨n,he,(physicalBound_iff hx.1).2 (hR.trans (closedBall_subset_closedBall hn))⟩
      · intro n
        obtain ⟨P₀,hP₀,Y,hY,hYeq⟩ := hWin (n+1) (by positivity) t₀ (by dsimp [t₀]; positivity)
        letI : IsProbabilityMeasure P₀ := hP₀
        have hx' : ∀ᵐ p ∂(P.prod P₀), (X p.1).valid ∧ Continuous (W p.1) ∧ V p.1 = W p.1 ∘ (X p.1).cap :=
          Measure.quasiMeasurePreserving_fst.ae (hX.and hW)
        have hs : ∀ᵐ p ∂(P.prod P₀), p.1 ∈ B n → (Y p).W ∈ cylinder I D := by
          filter_upwards [hYeq,hx'] with p he hx hp
          have htrack : (X p.1).track t₀ ⊆ ball 0 ((n:ℝ)+1) :=
            ((physicalBound_iff hx.1.1).1 hp.2).trans (closedBall_subset_ball (by linarith))
          have hcap : K ≤ (X p.1).cap t₀ := by
            have hh := hp.1.2
            change (K:ℝ) ≤ observedCapacity (X p.1) t₀ at hh
            rw [observedCapacity_eq hx.1] at hh
            exact_mod_cast hh
          have hEq : I.restrict (Y p).W = I.restrict (W p.1) := by
            funext i
            obtain ⟨t,ht,hct⟩ := cap_range_Icc hx.1 ((hK i).trans hcap)
            change (Y p).W i.val = W p.1 i.val
            rw [←hct,he htrack t ht,hx.2.2]
            rfl
          change I.restrict (Y p).W ∈ D
          rw [hEq]
          exact hp.1.1
        calc P (B n) = (P.prod P₀) (Prod.fst ⁻¹' B n) := by
                rw [←Measure.map_apply measurable_fst (hBm n),Measure.map_fst_prod,measure_univ,one_smul]
          _ ≤ (P.prod P₀) (Y ⁻¹' (Drive.W ⁻¹' cylinder I D)) := measure_mono_ae hs
          _ = ν (Drive.W ⁻¹' cylinder I D) := by
            rw [←hY.2,Measure.map_apply_of_aemeasurable hY.1 (measurable_driveW (hD.cylinder _))]
    let B := fun N : ℕ => ⋂ T : ℕ, ⋂ (_ : N ≤ T), E T
    have hBmono : Monotone B := fun i j hij x hx => mem_iInter.2 fun T => mem_iInter.2 fun ht =>
      mem_iInter.1 (mem_iInter.1 hx T) (hij.trans ht)
    apply measure_le_of_exhaustion hBmono ?_ (fun N => (measure_mono (iInter_subset_of_subset N (iInter_subset_of_subset le_rfl (Subset.rfl)))).trans (hE N))
    filter_upwards [hX,hinf] with x hx hf ha
    have ht : Tendsto (fun T : ℕ => (T : ℝ≥0)+1) atTop atTop := tendsto_atTop_mono (fun T => le_add_of_nonneg_right zero_le) tendsto_natCast_atTop_atTop
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((hf.comp ht).eventually_ge_atTop K)
    refine mem_iUnion.2 ⟨N,mem_iInter.2 fun T => mem_iInter.2 fun ht => ⟨ha,?_⟩⟩
    change (K:ℝ) ≤ observedCapacity (X x) ((T:ℝ≥0)+1)
    rw [observedCapacity_eq hx]
    exact_mod_cast hN T ht
  have hprob : IsProbabilityMeasure (P.map W) := inferInstance
  have hprob' : IsProbabilityMeasure (ν.map Drive.W) := inferInstance
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℝ≥0 => ℝ)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun s hs => ?_) (by simp [measure_univ])
  obtain ⟨I,D,hD,rfl⟩ := (mem_measurableCylinders _).mp hs
  rw [Measure.map_apply hWm (hD.cylinder _),Measure.map_apply measurable_driveW (hD.cylinder _)]
  apply le_antisymm (hmono I D hD)
  have hcompl := hmono I Dᶜ hD.compl
  have hAm : MeasurableSet (cylinder I D : Set (ℝ≥0 → ℝ)) := hD.cylinder I
  have hP := measure_add_measure_compl (μ := P) (hWm hAm)
  have hν := measure_add_measure_compl (μ := ν) (measurable_driveW hAm)
  have hcompl' : P (W ⁻¹' cylinder I D)ᶜ ≤ ν (Drive.W ⁻¹' cylinder I D)ᶜ := hcompl
  apply ENNReal.le_of_add_le_add_right (measure_ne_top P (W ⁻¹' cylinder I D)ᶜ)
  calc
    ν (Drive.W ⁻¹' cylinder I D)+P (W ⁻¹' cylinder I D)ᶜ ≤
        ν (Drive.W ⁻¹' cylinder I D)+ν (Drive.W ⁻¹' cylinder I D)ᶜ := add_le_add_right hcompl' _
    _ = 1 := hν.trans measure_univ
    _ = P (W ⁻¹' cylinder I D)+P (W ⁻¹' cylinder I D)ᶜ := (hP.trans measure_univ).symm

end IGBlueprint.Lib.N29_4
