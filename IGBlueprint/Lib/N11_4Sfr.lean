import IGBlueprint.Lib.N11_4SfrMes
import IGBlueprint.Lib.N11_4RfcFin
import IGBlueprint.Lib.N11_4SdmPar

/-! # Node 11.4: `FacFullR` is true

As `N11_4Rfc.facFull`, with the density of the laws in place of the affinities. The density `D z` of the laws before the curve is chosen jointly
measurable (`exists_dens`); the good set is the projection of the Borel set of a parameter, a record, nice codes and laws of the field with the
condition `Ok` and the equation `e ^ g • (law in the gates, second chord) = D z • (law in the gates, first chord)` (`meas_dens`). Almost every record is in
the set by `exists_ratioR`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sfr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kme IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Rfc
open IGBlueprint.Lib.N11_1FinAff (Pos)
open IGBlueprint.Lib.N11_1Wid (tallC tallC_valid tall_law)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs initial)

/-- **The good records with the density, for any number of gates.** -/
theorem facFullR_gates [Tall] {k δ B : ℝ} {n N : ℕ} (hk : ordinary k) (hδ : 0 < δ) (hH : Hh * min δ 1 = 1) {Z : Type} [MeasurableSpace Z]
    [StandardBorelSpace Z] {V : Set Z} {C : Z → Comparison n} (hV : Ana V) (hW : ∀ z ∈ V, N11_4.Comparison.validW (C z) N B δ) (F : Fam V C)
    {g : Z × Curve → ℝ} (hg : Measurable g) (hd : ∀ z ∈ V, logDensity ((C z).law k true) ((C z).law k false) fun e => g (z, e)) :
    ∃ G : Set (Z × Curve), Ana G ∧ (∀ y ∈ G, y.1 ∈ V ∧ ∃ K m, N11_4Sdm.FacR k (tallC (C y.1) δ) y.2 (g y) K m) ∧
      ∀ z ∈ V, ∀ᵐ e ∂(C z).law k false, (z, e) ∈ G := by
  have hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ := fun z hz => N11_3Rmu.valid'_of hδ (hW z hz)
  have := std_field
  have : StandardBorelSpace Cod := standard_cod
  have := std_row (n := n)
  have hδ' := div_pos hδ Wid.Hh_pos
  -- the density before the curve
  have pi : ∀ (t : Bool) (z : V), IsProbabilityMeasure (initial k ((tallC (C z) δ).A t)) := fun t z => prob_init hH hδ hC k t z
  have := pi true
  have := pi false
  obtain ⟨D, mD, hD⟩ := exists_dens (meas_initial hV hH hδ hC F k true) (meas_initial hV hH hδ hC F k false)
    fun z : V => init_equiv hk hδ' (tallC_valid hH hδ (hC z z.2))
  have pl := fun t => prob_lw hH hδ hC k t
  have hS : Ana {x : V × Curve | ∃ q : Bool → Cde, (∀ t, Ok k ((tallC (C x.1) δ).A t) x.2 (q t).1 (q t).2.1 (q t).2.2) ∧
      ENNReal.ofReal (Real.exp (g (x.1, x.2))) • lw k δ C true (x.1, (q true).2.2) = (lw k δ C false (x.1, (q false).2.2)).withDensity fun y => D (x.1, y)} := by
    refine Ana.proj (S := {x : (V × Curve) × (Bool → Cde) | (∀ t, Ok k ((tallC (C x.1.1) δ).A t) x.1.2 (x.2 t).1 (x.2 t).2.1 (x.2 t).2.2) ∧
      ENNReal.ofReal (Real.exp (g (x.1.1, x.1.2))) • lw k δ C true (x.1.1, (x.2 true).2.2) =
        (lw k δ C false (x.1.1, (x.2 false).2.2)).withDensity fun y => D (x.1.1, y)}) (MeasurableSet.ana ?_)
    refine MeasurableSet.inter (meas_all fun t => ?_) ?_
    · have mq : Measurable fun x : (V × Curve) × (Bool → Cde) => (x.1, x.2 t) := measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
      exact mq (meas_ok hV hH hδ hC F k t)
    · have mz : Measurable fun x : (V × Curve) × (Bool → Cde) => x.1.1 := measurable_fst.comp measurable_fst
      have mp : ∀ t, Measurable fun x : (V × Curve) × (Bool → Cde) => (x.1.1, (x.2 t).2.2) := fun t =>
        mz.prodMk (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)))
      have ml := fun t => (meas_lw hV hH hδ hC F k t).comp (mp t)
      have p1 : ∀ x : (V × Curve) × (Bool → Cde), IsProbabilityMeasure (lw k δ C true (x.1.1, (x.2 true).2.2)) := fun x => pl true _
      have p0 : ∀ x : (V × Curve) × (Bool → Cde), IsProbabilityMeasure (lw k δ C false (x.1.1, (x.2 false).2.2)) := fun x => pl false _
      exact meas_dens (μ := fun x : (V × Curve) × (Bool → Cde) => lw k δ C true (x.1.1, (x.2 true).2.2))
        (ν := fun x : (V × Curve) × (Bool → Cde) => lw k δ C false (x.1.1, (x.2 false).2.2)) (D := fun q : ((V × Curve) × (Bool → Cde)) × Row n => D (q.1.1.1, q.2)) (ml true) (ml false)
        (Real.measurable_exp.comp (hg.comp ((measurable_subtype_coe.comp mz).prodMk (measurable_snd.comp measurable_fst))))
        (mD.comp ((mz.comp measurable_fst).prodMk measurable_snd))
  refine ⟨_, push hV hS, ?_, fun z hz => ?_⟩
  · rintro ⟨z, e⟩ ⟨hz, q, h1, h2⟩
    choose m hm using fun t => (h1 t).law hk (tval hH hδ hC ⟨z, hz⟩ t)
    exact ⟨hz, fun t => (q t).2.2, m, hm, fun y => D (⟨z, hz⟩, y), (hD ⟨z, hz⟩).1, (hD ⟨z, hz⟩).2, h2⟩
  · have hv := tallC_valid hH hδ (hC z hz)
    obtain ⟨g', K, h1, h2⟩ := exists_ratioR hk hδ' hv (hD ⟨z, hz⟩).1 (hD ⟨z, hz⟩).2
    have h4 := ae_nice_law hk hδ' hv h1
    have hf : IsFiniteMeasure ((tallC (C z) δ).law k false) := by
      have := Wid.N11_1Rep.finite_records hk.1 (hv.2.2.2.1 false) (tallC (C z) δ).S
      unfold Wid.Comparison.law
      infer_instance
    have h5 : logDensity ((tallC (C z) δ).law k true) ((tallC (C z) δ).law k false) fun e => g (z, e) := by
      rw [tall_law hH hδ (hC z hz) hk true, tall_law hH hδ (hC z hz) hk false]
      exact hd z hz
    rw [← tall_law hH hδ (hC z hz) hk false]
    filter_upwards [h2, h4, density_unique h1 h5] with e e1 e2 e3
    obtain ⟨f1, f2⟩ := e1
    choose m f1 using f1
    choose c T hc using e2
    refine ⟨hz, fun t => (c t, T t, ⟨K t e, (f1 t).prob⟩), fun t => ok_of_law hk (tval hH hδ hC ⟨z, hz⟩ t) (f1 t) (hc t), ?_⟩
    rw [e3] at f2
    exact f2

/-- **`FacFullR`.** -/
theorem facFullR : N11_4Sdm.FacFullR := by
  intro _ k δ B N hk hδ _ hH Z _ _ V C hV hW F g hg hd
  exact facFullR_gates hk hδ hH hV hW F hg hd

end IGBlueprint.Lib.N11_4Sfr
