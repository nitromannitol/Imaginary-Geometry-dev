import MoT.S06P8H

/-!
# 6.P8: one completion for all levels (09-marks 280 to 310)

The actual lists of the levels `0, -1, -2, …`, each completed by the list of one independent Poisson chain, have jointly the law of
the lists of a Poisson chain, and are independent of what is observed at the start. No weak limit of couplings.

`S06P5.n6_P7b` is false (`S06P5E`) and is NOT used; the corrected form `S06P5.n6_P7b` is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8

open Anc6 Sk06 S06P2

/-- A finite measure on sequences is determined by the images under maps of single late entries: if for each `N` the entries `n ≤ N` are, almost surely for both measures, the same
measurable function of the entry `N`, and the entry `N` has the same law, then the sequences have the same law. -/
theorem map_eq_of_levels {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace F] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    {f : X → ℕ → F} {g : Y → ℕ → F} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) {T : ℕ → ℕ → F → F} {Λ : ℕ → Measure F}
    (hfl : ∀ n, μ.map (fun x => f x n) = Λ n) (hgl : ∀ n, ν.map (fun y => g y n) = Λ n) (hT : ∀ N, ∀ n < N, AEMeasurable (T N n) (Λ N))
    (hfT : ∀ᵐ x ∂μ, ∀ N, ∀ n < N, f x n = T N n (f x N)) (hgT : ∀ᵐ y ∂ν, ∀ N, ∀ n < N, g y n = T N n (g y N)) : μ.map f = ν.map g := by
  have hfn : ∀ n, AEMeasurable (fun x => f x n) μ := fun n => (measurable_pi_apply n).comp_aemeasurable hf
  have hgn : ∀ n, AEMeasurable (fun y => g y n) ν := fun n => (measurable_pi_apply n).comp_aemeasurable hg
  have key : ∀ I : Finset ℕ, (μ.map f).map I.restrict = (ν.map g).map I.restrict := fun I => by
    set N := I.sup id with hN
    have hI : ∀ i : I, i.1 = N ∨ i.1 < N := fun i => (Finset.le_sup (f := id) i.2).eq_or_lt
    let G : F → (i : I) → F := fun L i => if i.1 = N then L else T N i.1 L
    have hG : AEMeasurable G (Λ N) := aemeasurable_pi_iff.2 fun i => by
      by_cases h : i.1 = N
      · simp only [G, ite_eq_left h]; exact aemeasurable_id
      · simp only [G, ite_eq_right h]; exact hT N i.1 ((hI i).resolve_left h)
    rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hf,
      AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hg]
    have e1 : (I.restrict ∘ f) =ᵐ[μ] G ∘ fun x => f x N := hfT.mono fun x hx => by
      funext i
      show f x i.1 = if i.1 = N then f x N else T N i.1 (f x N)
      split_ifs with h
      · rw [h]
      · exact hx N i.1 ((hI i).resolve_left h)
    have e2 : (I.restrict ∘ g) =ᵐ[ν] G ∘ fun y => g y N := hgT.mono fun x hx => by
      funext i
      show g x i.1 = if i.1 = N then g x N else T N i.1 (g x N)
      split_ifs with h
      · rw [h]
      · exact hx N i.1 ((hI i).resolve_left h)
    rw [Measure.map_congr e1, Measure.map_congr e2, ← AEMeasurable.map_map_of_aemeasurable (by rw [hfl]; exact hG) (hfn N),
      ← AEMeasurable.map_map_of_aemeasurable (by rw [hgl]; exact hG) (hgn N), hfl, hgl]
  have h1 : IsProjectiveLimit (μ.map f) fun I : Finset ℕ => (μ.map f).map I.restrict := fun I => rfl
  have h2 : IsProjectiveLimit (ν.map g) fun I : Finset ℕ => (μ.map f).map I.restrict := fun I => (key I).symm
  have : ∀ I : Finset ℕ, IsFiniteMeasure ((μ.map f).map I.restrict) := fun I => inferInstance
  exact h1.unique h2

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

theorem aemeasurable_chain (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    AEMeasurable (fun r (n k : ℕ) => chainMark γ (-(n : ℝ)) r k) (thinRaw γ w) :=
  aemeasurable_pi_iff.2 fun n => ((S06P8A.lists hγ hw hw').2.2 (-(n : ℝ))).1

theorem aemeasurable_full (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) :
    AEMeasurable (fun p (n k : ℕ) => fullMark γ D S H (-(n : ℝ)) k p) (P.prod (thinRaw γ w)) :=
  aemeasurable_pi_iff.2 fun n => (full_law hγ hw hw' E (-(n : ℝ))).1

/-- The joint law of the completed lists on an event which is observed at the start. -/
theorem joint_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) {A : Set Ω}
    (hA : MeasurableSet[(E.stop 0).measurableSpace] A) :
    ((P.prod (thinRaw γ w)).restrict (Prod.fst ⁻¹' A)).map (fun p (n k : ℕ) => fullMark γ D S H (-(n : ℝ)) k p) =
      P A • (thinRaw γ w).map fun r (n k : ℕ) => chainMark γ (-(n : ℝ)) r k := by
  have hc := S06P8A.lists hγ hw hw'
  have hlt : ∀ N n : ℕ, n < N → -(N : ℝ) < -(n : ℝ) := fun N n h => neg_lt_neg (Nat.cast_lt.2 h)
  rw [← Measure.map_smul _ (aemeasurable_chain hγ hw hw')]
  refine map_eq_of_levels (T := fun _ n => thinList (-(n : ℝ))) (Λ := fun n => P A • Measure.infinitePi fun _ : ℕ => hitLaw γ (-wedgeDrift γ w) (-(n : ℝ)))
    (aemeasurable_full hγ hw hw' E).restrict ((aemeasurable_chain hγ hw hw').smul_measure _) (fun n => (full_law hγ hw hw' E _).2 A hA) (fun n => ?_)
    (fun N n hn => (aemeasurable_thinList (hc.1 _) (hlt N n hn)).smul_measure _) ?_ ?_
  · rw [Measure.map_smul _ (hc.2.2 _).1]
    exact congrArg (P A • ·) (hc.2.2 (-(n : ℝ))).2
  · refine ae_restrict_of_ae ((ae_full hγ hw hw' E).mono fun p hp N n hn => hp N _ (hlt N n hn))
  · exact Measure.ae_smul_measure ((ae_chain hγ hw hw').mono fun r hr N n hn => (hr N).2 _ (hlt N n hn)) _

/-- **6.P8.** -/
theorem lists : ∀ {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos),
    HasLawOn (P.prod (thinRaw γ w)) (fun p (n k : ℕ) => fullMark γ D S H (-(n : ℝ)) k p)
      ((thinRaw γ w).map fun r (n k : ℕ) => chainMark γ (-(n : ℝ)) r k) ∧
    Indep ((E.stop 0).measurableSpace.comap Prod.fst)
      (MeasurableSpace.comap (fun p (n k : ℕ) => fullMark γ D S H (-(n : ℝ)) k p) inferInstance) (P.prod (thinRaw γ w)) := by
  intro γ w Ω mΩ P _ 𝒢 D S H pos hγ hw hw' E
  have hm := aemeasurable_full hγ hw hw' E
  have h1 : (P.prod (thinRaw γ w)).map (fun p (n k : ℕ) => fullMark γ D S H (-(n : ℝ)) k p) =
      (thinRaw γ w).map fun r (n k : ℕ) => chainMark γ (-(n : ℝ)) r k := by
    have := joint_law hγ hw hw' E MeasurableSet.univ
    rwa [preimage_univ, Measure.restrict_univ, measure_univ, one_smul] at this
  refine ⟨⟨hm, h1⟩, ?_⟩
  rw [Indep_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have h2 := congrArg (fun μ => μ B) (joint_law hγ hw hw' E hA)
  have hA' : MeasurableSet A := (E.stop 0).measurableSpace_le _ hA
  rw [Measure.map_apply_of_aemeasurable hm.restrict hB, Measure.restrict_apply' (measurable_fst hA'), Measure.smul_apply, ← h1,
    Measure.map_apply_of_aemeasurable hm hB, smul_eq_mul, inter_comm] at h2
  rw [h2, measurePreserving_fst.measure_preimage hA'.nullMeasurableSet]

end MoT.S06P8
