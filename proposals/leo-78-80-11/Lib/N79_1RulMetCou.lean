import IGBlueprint.Lib.N79_1Angle

/-!
# Node 79.1, `MeetStep`: a plane field which continues a given field

`exists_couple`: let `T` be a field on `X` whose class modulo the period has a law below that of the plane field on `X`. On a larger space there is
a plane field `G`, with a class below the plane law, which IS `T` on `X`, with no period between them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1RulMet

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- A shift by a random constant is measurable. -/
theorem aemeasurable_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {T : Ω → Fld U} {c : Ω → ℝ} (hT : AEMeasurable T P)
    (hc : AEMeasurable c P) : AEMeasurable (fun ω => shift (T ω) (c ω)) P := by
  have h : Measurable fun x : Fld U × ℝ => shift x.1 x.2 := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    have e : (fun x : Fld U × ℝ => shift x.1 x.2 φ) = fun x => x.1 φ + x.2 * mass φ := by
      funext x; rw [N21_2Fin.shift_apply]
    exact e ▸ ((LQGMetric.measurable_distOn_iff.1 measurable_fst φ).add (measurable_snd.mul_const _))
  exact h.comp_aemeasurable (hT.prodMk hc)

theorem exists_couple {p : Seed} (hp : p.good) {X : Window} (hXne : (points X).Nonempty) {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {T : α → Fld X} (hT : Measurable T)
    (hac : μ.map (fun a => reduceField p.r (T a)) ≪ (wpField p.r).map fun f => f.part X) :
    ∃ (ρ : Measure (α × PlaneField)) (G : α × PlaneField → PlaneField), IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = μ ∧ AEMeasurable G ρ ∧
      ρ.map (fun ω => reduceField p.r (G ω)) ≪ wpField p.r ∧ ∀ᵐ ω ∂ρ, restrictField X (G ω) = T ω.1 := by
  have hr := N21_2.seed_r_pos hp
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have : IsProbabilityMeasure (plaw p) := isProb_plaw hp
  have : Nonempty PlaneField := ⟨0⟩
  set ν := plaw p with hν
  set Y : PlaneField → Fld X := fun h => N79_1Angle.code p.r X h with hY
  have hrep : Measurable fun x : ModField X p.r => x.rep := N21_2Fin.measurable_rep hr
  have hYm : Measurable Y := hrep.comp ((N21_2Fin.measurable_reduce _).comp (N25_2.measurable_restrictField le_top))
  set C : α → Fld X := fun a => (reduceField p.r (T a)).rep with hC
  have hCm : Measurable C := hrep.comp ((N21_2Fin.measurable_reduce _).comp hT)
  have hw : wpField p.r = ν.map (reduceField p.r) := by
    rw [← law_nf hp 0 0]; congr 1; funext h
    exact congrArg _ (N34_3.moveField_zero_zero h)
  have hlaw : μ.map C ≪ ν.map Y := by
    have e1 : μ.map C = (μ.map fun a => reduceField p.r (T a)).map fun x => x.rep :=
      (Measure.map_map hrep ((N21_2Fin.measurable_reduce _).comp hT)).symm
    have hq : Measurable fun f : WPField p.r => f.part X :=
      (N21_2Fin.measurable_reduce _).comp ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))
    have e2 : ν.map Y = ((wpField p.r).map fun f => f.part X).map fun x => x.rep := by
      rw [hw, Measure.map_map hq (N21_2.measurable_reduce _), Measure.map_map hrep (hq.comp (N21_2.measurable_reduce _))]
      congr 1; funext h
      have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
      obtain ⟨φ, hφ⟩ : ∃ φ : Test (⊤ : Window), mass φ = 1 := N21_2Fin.exists_mass_one ⟨0, trivial⟩
      exact (congrArg ModField.rep (N21_2.part_reduce hr le_top hφ h)).symm
    rw [e1, e2]; exact hac.map hrep
  set κ := condDistrib (id : PlaneField → PlaneField) Y ν with hκ
  have hj : (ν.map Y) ⊗ₘ κ = ν.map fun h => (Y h, h) :=
    compProd_map_condDistrib (X := Y) (Y := id) hYm.aemeasurable measurable_id.aemeasurable
  have hpm : Measurable fun h : PlaneField => (Y h, h) := hYm.prodMk measurable_id
  have k1 : ∀ᵐ c ∂ν.map Y, ∀ᵐ h ∂κ c, Y h = c := by
    have h1 : ∀ᵐ x ∂(ν.map Y) ⊗ₘ κ, Y x.2 = x.1 := by
      rw [hj]
      refine (ae_map_iff (p := fun x : Fld X × PlaneField => Y x.2 = x.1) hpm.aemeasurable
        (measurableSet_eq_fun (hYm.comp measurable_snd) measurable_fst)).2 ?_
      exact Eventually.of_forall fun _ => rfl
    exact Measure.ae_ae_of_ae_compProd h1
  have k2 : ∀ s : Set PlaneField, MeasurableSet s → ν s = 0 → ∀ᵐ c ∂ν.map Y, κ c s = 0 := fun s hs h0 => by
    have h1 : ∀ᵐ x ∂(ν.map Y) ⊗ₘ κ, x.2 ∉ s := by
      rw [hj]
      refine (ae_map_iff (p := fun x : Fld X × PlaneField => x.2 ∉ s) hpm.aemeasurable (measurable_snd hs).compl).2 ?_
      exact measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with c hc using measure_eq_zero_iff_ae_notMem.2 hc
  set κ' := κ.comap C hCm with hκ'
  set ρ : Measure (α × PlaneField) := μ ⊗ₘ κ' with hρ
  have hfst : ρ.map Prod.fst = μ := Measure.fst_compProd μ κ'
  have r1 : ∀ᵐ ω ∂ρ, Y ω.2 = C ω.1 := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hYm.comp measurable_snd) (hCm.comp measurable_fst)) ?_
    exact ae_of_ae_map hCm.aemeasurable (hlaw.ae_le k1)
  have r2 : ρ.map Prod.snd ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.map_apply measurable_snd hs, measure_eq_zero_iff_ae_notMem]
    refine Measure.ae_compProd_of_ae_ae (measurable_snd hs).compl ?_
    filter_upwards [ae_of_ae_map hCm.aemeasurable (hlaw.ae_le (k2 s hs h0))] with a ha using measure_eq_zero_iff_ae_notMem.1 ha
  obtain ⟨φ, hφ⟩ : ∃ φ : Test X, mass φ = 1 := N21_2Fin.exists_mass_one hXne
  have hres : Measurable (restrictField X : PlaneField → Fld X) := N25_2.measurable_restrictField le_top
  set c : α × PlaneField → ℝ := fun ω => T ω.1 φ - restrictField X ω.2 φ with hc
  have hcm : Measurable c := ((LQGMetric.measurable_distOn_iff.1 hT φ).comp measurable_fst).sub
    ((LQGMetric.measurable_distOn_iff.1 hres φ).comp measurable_snd)
  have hGm : AEMeasurable (fun ω : α × PlaneField => shift ω.2 (c ω)) ρ :=
    aemeasurable_shift measurable_snd.aemeasurable hcm.aemeasurable
  have key : ∀ᵐ ω ∂ρ, ∃ j : ℤ, c ω = j * p.r ∧ T ω.1 = shift (restrictField X ω.2) (j * p.r) := by
    filter_upwards [r1] with ω h
    have h1 : reduceField p.r (restrictField X ω.2) = reduceField p.r (T ω.1) := by
      have h2 : reduceField p.r (reduceField p.r (restrictField X ω.2)).rep = reduceField p.r (reduceField p.r (T ω.1)).rep :=
        congrArg (reduceField p.r) h
      rwa [N21_2Fin.reduce_rep hr, N21_2Fin.reduce_rep hr] at h2
    obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 h1
    refine ⟨j, ?_, hj⟩
    show T ω.1 φ - restrictField X ω.2 φ = _
    rw [hj, N21_2Fin.shift_apply, hφ]; ring
  refine ⟨ρ, fun ω => shift ω.2 (c ω), inferInstance, hfst, hGm, ?_, ?_⟩
  · have h1 : ρ.map (fun ω => reduceField p.r (shift ω.2 (c ω))) = ρ.map fun ω => reduceField p.r ω.2 := by
      refine Measure.map_congr ?_
      filter_upwards [key] with ω ⟨j, hj, _⟩
      show reduceField p.r (shift ω.2 (c ω)) = _
      rw [hj]; exact reduce_shift_int _ _ _
    rw [h1, hw]
    have h2 := r2.map (N21_2.measurable_reduce p.r)
    rwa [Measure.map_map (N21_2.measurable_reduce _) measurable_snd] at h2
  · filter_upwards [key] with ω ⟨j, hj, hT⟩
    rw [N29_12Fin.restrict_shift le_top, hj, hT]

end IGBlueprint.Lib.N79_1RulMet
