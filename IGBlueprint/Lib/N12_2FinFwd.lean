import IGBlueprint.Lib.N12_2FinRec
import IGBlueprint.Lib.N12_2FinAsm
import IGBlueprint.Lib.N7_3FinInd

/-!
# Node 12.2: the forward step of a strip chain

`wlk_ker`: the walks of a row given its past. `red_ker`: the next middle given the walks. `fwd_ker`: both, with the law
`Profile.forward` of 11.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (CL cl_of_given)
open IGBlueprint.Lib.N9_4Fin (rd rd_aem redraw_eq measurable_shields)
open IGBlueprint.Lib.N9_4Fin (GP)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {P : Measure Chain}

/-- What is known before the walks of a row. -/
abbrev Pst := Curve × (ℕ → StripRow)

theorem wlk_ker (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) (j : ℤ) :
    ∃ κ : Kernel Curve Walks, IsMarkovKernel κ ∧ (∀ᵐ X ∂P, κ (X.old j) = p.K k (X.old j)) ∧
      CL P (fun X => X.past j) (fun X => (X j).walks p k) (κ.comap Prod.fst measurable_fst) := by
  have hPp := hP.1
  obtain ⟨-, hm, h1, -⟩ := hP.2 j
  obtain ⟨F, hFm, hF⟩ := N13_4Fin.exists_fresh hk hp
  have c1 : CL P (fun X => X.past j) (fun X => (X j).2) (F.comap Prod.fst measurable_fst) :=
    cl_of_given h1 (hm.mono fun X hX => (hF _ hX).symm)
  have h2 : IsProbabilityMeasure (P.map fun X => X.old j) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_old j).aemeasurable).2 hPp
  have h3 := N13_4Fin.walks_aem hk hp hF
    ((ae_map_iff (measurable_old j).aemeasurable N9_4Fin.measurableSet_middle).2 hm)
  set φ := h3.mk _ with hφ
  have mφ : Measurable φ := h3.measurable_mk
  have h4 : ∀ᵐ X ∂P, (X j).walks p k = φ (X j) := by
    have h5 : ∀ᵐ r ∂P.map (fun X => X j), StripRow.walks r p k = φ r := (row_law hP hF j).symm ▸ h3.ae_eq_mk
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h5
  have h5 : ∀ᵐ X ∂P, ∀ᵐ f ∂F (X.old j), StripRow.walks (X.old j, f) p k = φ (X.old j, f) :=
    ae_of_ae_map (measurable_old j).aemeasurable (Measure.ae_ae_of_ae_compProd h3.ae_eq_mk)
  set κ : Kernel Curve Walks := (Kernel.id ×ₖ F).map φ with hκ
  have eκ : ∀ x, κ x = (F x).map fun f => φ (x, f) := fun x => by
    rw [hκ, Kernel.map_apply _ mφ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mφ measurable_prodMk_left]
    rfl
  have iκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ mφ
  refine ⟨κ, iκ, ?_, ?_⟩
  · filter_upwards [hm, h5] with X a b
    rw [eκ, ← (N13_4Fin.walks_law hk hp hw a).2, ← hF _ a]
    exact (Measure.map_congr b).symm
  · have c2 := c1.output (K' := κ.comap Prod.fst measurable_fst) (T := fun q : Pst × (HField × HField) => φ (q.1.1, q.2))
      (mφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) (.of_forall fun X => (eκ _).symm)
    exact c2.congr (.of_forall fun _ => rfl) (h4.mono fun X hX => hX.symm)

theorem red_ker (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) (j : ℤ) :
    ∃ κ : Kernel Walks Curve, IsMarkovKernel κ ∧
      (∀ᵐ w ∂P.map (fun X => (X j).walks p k), κ w = p.redraw k (shields w)) ∧
      CL P (fun X => (X.past j, (X j).walks p k)) (fun X => X.old (j + 1)) (κ.comap Prod.snd measurable_snd) := by
  have hPp := hP.1
  obtain ⟨-, -, -, h1⟩ := hP.2 j
  have mW := walks_row hk hp hP j
  have mo := (measurable_old j).aemeasurable (μ := P)
  have h2 : AEMeasurable (fun w : Walks => p.redraw k (shields w)) (P.map fun X => (X j).walks p k) := by
    set L := P.map fun X => (X.old j, (X j).walks p k) with hL
    have e1 : L.map Prod.snd = P.map fun X => (X j).walks p k :=
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (mo.prodMk mW)
    rw [← e1]
    have : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff (mo.prodMk mW)).2 hPp
    refine aem_snd (K := fun w : Walks => p.redraw k (shields w)) ?_
    have mT : Measurable fun z : Curve × Walks => (z.1, shields z.2) := measurable_fst.prodMk (measurable_shields.comp measurable_snd)
    have h3 : ∀ᵐ z ∂L.map fun z : Curve × Walks => (z.1, shields z.2), z ∈ GP := by
      rw [hL, AEMeasurable.map_map_of_aemeasurable mT.aemeasurable (mo.prodMk mW)]
      refine (ae_map_iff (mT.comp_aemeasurable (mo.prodMk mW)) N9_4Fin.measurableSet_gp).2 ?_
      exact N10_9Fin.row_gp hp hw hk hP j
    have h4 := (rd_aem hk h3).comp_measurable mT
    refine h4.congr (.of_forall fun z => (redraw_eq hw _).symm)
  have h3 : ∀ᵐ w ∂P.map (fun X => (X j).walks p k), IsProbabilityMeasure (p.redraw k (shields w)) := by
    have h4 := ae_of_ae_map h1.1 h1.2.2.2.1
    have h5 : NullMeasurableSet {w : Walks | IsProbabilityMeasure (p.redraw k (shields w))} (P.map fun X => (X j).walks p k) := by
      refine h2.nullMeasurableSet_preimage (s := {μ : Measure Curve | IsProbabilityMeasure μ}) ?_
      have e2 : {μ : Measure Curve | IsProbabilityMeasure μ} = (fun μ : Measure Curve => μ univ) ⁻¹' {1} := by
        ext μ; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
      rw [e2]; exact Measure.measurable_coe .univ (measurableSet_singleton _)
    rw [ae_iff]
    refine (Measure.map_apply₀ mW h5.compl).trans ?_
    exact ae_iff.1 h4
  obtain ⟨κ, hκ, e⟩ := N1_1.exists_markov_version h2 h3
  refine ⟨κ, hκ, e, ?_⟩
  obtain ⟨F, hFm, hF⟩ := N13_4Fin.exists_fresh hk hp
  have h4 := N13_4Fin.walks_aem hk hp hF
    ((ae_map_iff mo N9_4Fin.measurableSet_middle).2 (hP.2 j).2.1)
  rw [← row_law hP hF j] at h4
  set φ := h4.mk _ with hφ
  have mφ : Measurable φ := h4.measurable_mk
  have h5 : ∀ᵐ X ∂P, (X j).walks p k = φ (X j) := ae_of_ae_map (measurable_pi_apply j).aemeasurable h4.ae_eq_mk
  have mφ' : Measurable fun z : StripRow × (ℕ → StripRow) => φ z.1 := mφ.comp measurable_fst
  have c1 : CL P (fun X => X.current j) (fun X => X.old (j + 1)) (κ.comap (fun z => φ z.1) mφ') := by
    refine cl_of_given h1 ?_
    filter_upwards [ae_of_ae_map mW e, h5] with X a b
    show p.redraw k (shields ((X j).walks p k)) = κ (φ (X j))
    rw [← b, a]
  have c2 := c1.coarsen (K' := κ.comap Prod.snd measurable_snd)
    (g := fun z : StripRow × (ℕ → StripRow) => (((z.1.1, z.2) : Pst), φ z.1))
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk mφ') (.of_forall fun X => rfl)
  exact c2.congr (h5.mono fun X hX => Prod.ext rfl hX.symm) (.of_forall fun _ => rfl)

/-- **The forward step.** -/
theorem fwd_ker (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hP : StripChain p k P) (j : ℤ) :
    ∃ κ : Kernel Curve Output, IsMarkovKernel κ ∧ (∀ᵐ X ∂P, κ (X.old j) = p.forward k (X.old j)) ∧
      CL P (fun X => X.past j) (fun X => ((X j).walks p k, X.old (j + 1))) (κ.comap Prod.fst measurable_fst) := by
  have hPp := hP.1
  obtain ⟨κ₁, i1, e1, c1⟩ := wlk_ker hk hp hw hP j
  obtain ⟨κ₂, i2, e2, c2⟩ := red_ker hk hp hw hP j
  have mW := walks_row hk hp hP j
  set κ : Kernel Curve Output := κ₁ ⊗ₖ (κ₂.comap Prod.snd measurable_snd) with hκ
  have lκ : ∀ x, ∀ f : Output → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂κ x = ∫⁻ w, ∫⁻ y, f (w, y) ∂κ₂ w ∂κ₁ x := fun x f hf => by
    rw [hκ, Kernel.lintegral_compProd _ _ _ hf]; rfl
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · have h1 : ∀ᵐ X ∂P, ∀ᵐ w ∂κ₁ (X.old j), κ₂ w = p.redraw k (shields w) := by
      obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 e2)
      have h2 : ∀ᵐ X ∂P, (X.past j, (X j).walks p k) ∈ (univ : Set Pst) ×ˢ Nᶜ := by
        have h3 : ∀ᵐ w ∂P.map (fun X => (X j).walks p k), w ∈ Nᶜ := ae_iff.2 (by simpa using h0)
        exact (ae_of_ae_map mW h3).mono fun X hX => ⟨trivial, hX⟩
      filter_upwards [(c1.ae_iff (MeasurableSet.univ.prod mN.compl)).1 h2] with X hX
      exact hX.mono fun w hw => by_contra fun h => hw.2 (hN h)
    filter_upwards [e1, h1] with X a b
    have hm : AEMeasurable (fun w => (p.redraw k (shields w)).map (Prod.mk w)) (κ₁ (X.old j)) :=
      ⟨_, meas_mk κ₂.measurable fun _ => inferInstance, b.mono fun w hw => by simp only [hw]⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    unfold Profile.forward
    rw [lκ _ f hf, ← a]
    refine Eq.trans ?_ (lint_joint (K := fun w => p.redraw k (shields w)) hm hf).symm
    refine lintegral_congr_ae (b.mono fun w hw => ?_)
    show _ = ∫⁻ y, f (w, y) ∂p.redraw k (shields w)
    rw [← hw]
  · refine ⟨c1.mF, mW.prodMk (measurable_old _).aemeasurable, fun f hf => ?_⟩
    have h1 := c2.test (fun q : (Pst × Walks) × Curve => f (q.1.1, (q.1.2, q.2)))
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    refine h1.trans ?_
    have h2 := c1.test (fun q : Pst × Walks => ∫⁻ y, f (q.1, (q.2, y)) ∂κ₂ q.2) (by
      exact Measurable.lintegral_kernel_prod_right' (κ := κ₂.comap (Prod.snd : Pst × Walks → Walks) measurable_snd)
        (f := fun q : (Pst × Walks) × Curve => f (q.1.1, (q.1.2, q.2)))
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    refine h2.trans (lintegral_congr fun X => ?_)
    exact (lκ _ _ (hf.comp measurable_prodMk_left)).symm

end IGBlueprint.Lib.N12_2Fin
