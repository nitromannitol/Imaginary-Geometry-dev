import MoT.S06P8

/-!
# 6.P9a: the realization (09-marks 308 to 310, "Disintegrate given the actual record to realize the coupling on an extension")

The auxiliary space is the space of the second chain times `[0,1]`; the chain is drawn from the conditional law of a Poisson
chain given its lists, at the completed lists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S06P8

open Anc6 Sk06 S06P2

/-- **Transfer.** `L` is a random variable on `(Y, R)`; `V` on `Ω × Y` has, on events `A` of the first factor, the law `P(A) · L(R)`. With one more uniform variable `u` one can draw `r` with
`(V, r)` distributed as `(L, id)`, on the same events. -/
theorem transfer {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Measure Y} [IsProbabilityMeasure R] {L : Y → Z} (hL : AEMeasurable L R) {V : Ω × Y → Z} (hV : Measurable V) :
    ∃ r : Ω × (Y × I) → Y, Measurable r ∧ ∀ A, MeasurableSet A → ((P.prod R).restrict (Prod.fst ⁻¹' A)).map V = P A • R.map L →
      ((P.prod (R.prod (volume : Measure I))).restrict (Prod.fst ⁻¹' A)).map (fun p => (V (p.1, p.2.1), r p)) = P A • R.map fun y => (L y, y) := by
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib id L R)
  have hΦ : Measurable fun q : Z × I => (q.1, f q.1 q.2) := measurable_fst.prodMk hf
  have key : ((R.map L).prod (volume : Measure I)).map (fun q => (q.1, f q.1 q.2)) = R.map fun y => (L y, y) := by
    have h1 := compProd_map_condDistrib (μ := R) hL aemeasurable_id
    refine Eq.trans (Measure.ext fun s hs => ?_) h1
    have : SFinite (R.map L) := inferInstance
    rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs), Measure.compProd_apply hs]
    refine lintegral_congr fun z => ?_
    have hz : Measurable (f z) := hf.comp measurable_prodMk_left
    rw [← hfκ z, Measure.map_apply hz (measurable_prodMk_left hs)]
    rfl
  have hψ : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Ω) (β := Y) (γ := I)).symm (P.prod (R.prod volume)) ((P.prod R).prod volume) :=
    (measurePreserving_prodAssoc P R volume).symm _
  have hVI : Measurable fun q : (Ω × Y) × I => (V q.1, q.2) := (hV.comp measurable_fst).prodMk measurable_snd
  refine ⟨fun p => f (V (p.1, p.2.1)) p.2.2, ?_, fun A hA h => ?_⟩
  · exact hf.comp (hVI.comp hψ.measurable)
  · have h2 := (hψ.restrict_preimage (s := Prod.fst ⁻¹' (Prod.fst ⁻¹' A)) (measurable_fst (measurable_fst hA))).map_eq
    have h3 : ((P.prod R).prod (volume : Measure I)).restrict (Prod.fst ⁻¹' (Prod.fst ⁻¹' A)) = ((P.prod R).restrict (Prod.fst ⁻¹' A)).prod volume := by
      rw [← Measure.restrict_univ (μ := (volume : Measure I)), Measure.prod_restrict, Set.prod_univ, Measure.restrict_univ]
    have h4 : (((P.prod R).restrict (Prod.fst ⁻¹' A)).prod (volume : Measure I)).map (fun q => (V q.1, q.2)) = (P A • R.map L).prod volume := by
      have := Measure.map_prod_map ((P.prod R).restrict (Prod.fst ⁻¹' A)) (volume : Measure I) hV measurable_id
      rw [Measure.map_id, h] at this
      exact this.symm
    have e : (fun p : Ω × (Y × I) => (V (p.1, p.2.1), f (V (p.1, p.2.1)) p.2.2)) =
        (fun q : Z × I => (q.1, f q.1 q.2)) ∘ (fun q : (Ω × Y) × I => (V q.1, q.2)) ∘ (MeasurableEquiv.prodAssoc (α := Ω) (β := Y) (γ := I)).symm := rfl
    rw [h3] at h2
    rw [e, ← Measure.map_map hΦ (hVI.comp hψ.measurable), ← Measure.map_map hVI hψ.measurable]
    rw [show Prod.fst ⁻¹' A = (MeasurableEquiv.prodAssoc (α := Ω) (β := Y) (γ := I)).symm ⁻¹' (Prod.fst ⁻¹' (Prod.fst ⁻¹' A)) from rfl, h2, h4,
      Measure.prod_smul_left, Measure.map_smul _ hΦ.aemeasurable, key]

theorem std_chain : StandardBorelSpace (RawChain HField) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  infer_instance

/-- **6.P9a.** -/
theorem realization : ∀ {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos),
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (r : Ω × X → RawChain HField),
      Realizes (E.stop 0).measurableSpace γ w P D S H μ r := by
  intro γ w Ω mΩ P _ 𝒢 D S H pos hγ hw hw' E
  have : StandardBorelSpace (RawChain HField) := std_chain
  have : StandardBorelSpace Fl := LQGMetric.standardBorelSpace_distOn quantumStrip
  have : Nonempty (RawChain HField) := ⟨fun _ => none⟩
  set R := thinRaw γ w with hR
  let L : RawChain HField → ℕ → ℕ → Fl := fun r n k => chainMark γ (-(n : ℝ)) r k
  have hL : AEMeasurable L R := aemeasurable_chain hγ hw hw'
  have hF := aemeasurable_full hγ hw hw' E
  let V : Ω × RawChain HField → ℕ → ℕ → Fl := hF.mk _
  have hV : Measurable V := hF.measurable_mk
  obtain ⟨r, hr, hrA⟩ := transfer (P := P) (R := R) hL hV
  set μ : Measure (RawChain HField × I) := R.prod volume with hμ
  have hW : Measurable fun p : Ω × (RawChain HField × I) => (V (p.1, p.2.1), r p) :=
    (hV.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk hr
  have law : ∀ A, MeasurableSet[(E.stop 0).measurableSpace] A →
      ((P.prod μ).restrict (Prod.fst ⁻¹' A)).map (fun p => (V (p.1, p.2.1), r p)) = P A • R.map fun y => (L y, y) := fun A hA =>
    hrA A ((E.stop 0).measurableSpace_le _ hA) <| by
      rw [Measure.map_congr (ae_restrict_of_ae hF.ae_eq_mk.symm)]; exact joint_law hγ hw hw' E hA
  have hLi : AEMeasurable (fun y => (L y, y)) R := hL.prodMk aemeasurable_id
  have lawr : ∀ A, MeasurableSet[(E.stop 0).measurableSpace] A → ((P.prod μ).restrict (Prod.fst ⁻¹' A)).map r = P A • R := fun A hA => by
    have h1 := congrArg (Measure.map Prod.snd) (law A hA)
    rw [Measure.map_map measurable_snd hW, Measure.map_smul _ measurable_snd.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hLi] at h1
    exact h1.trans (congrArg (P A • ·) Measure.map_id)
  have law1 := law univ MeasurableSet.univ
  have lawr1 := lawr univ MeasurableSet.univ
  rw [preimage_univ, Measure.restrict_univ, measure_univ, one_smul] at law1 lawr1
  refine ⟨RawChain HField × I, inferInstance, μ, r, inferInstance, ⟨hr.aemeasurable, lawr1⟩, ?_, ?_⟩
  · rw [Indep_iff]
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    have h2 := congrArg (fun ν => ν B) (lawr A hA)
    have hA' : MeasurableSet A := (E.stop 0).measurableSpace_le _ hA
    rw [Measure.map_apply hr hB, Measure.restrict_apply' (measurable_fst hA'), Measure.smul_apply, ← lawr1,
      Measure.map_apply hr hB, smul_eq_mul, inter_comm] at h2
    rw [h2, measurePreserving_fst.measure_preimage hA'.nullMeasurableSet]
  · have hq : AEMeasurable r (P.prod μ) := hr.aemeasurable
    have a1 : ∀ᵐ p ∂P.prod μ, ∀ n k : ℕ, ∃ i, IsPick γ (-(n : ℝ)) (r p) k i := by
      refine ae_of_ae_map (p := fun y => ∀ n k : ℕ, ∃ i, IsPick γ (-(n : ℝ)) y k i) hq ?_
      rw [lawr1]; exact (S06P8A.lists hγ hw hw').2.1
    have a2 : ∀ᵐ p ∂P.prod μ, L (r p) = hL.mk L (r p) := by
      refine ae_of_ae_map (p := fun y => L y = hL.mk L y) hq ?_
      rw [lawr1]; exact hL.ae_eq_mk
    have hS : MeasurableSet {q : (ℕ → ℕ → Fl) × RawChain HField | hL.mk L q.2 = q.1} :=
      measurableSet_eq_fun (hL.measurable_mk.comp measurable_snd) measurable_fst
    have a3 : ∀ᵐ p ∂P.prod μ, hL.mk L (r p) = V (p.1, p.2.1) := by
      refine ae_of_ae_map (p := fun q : (ℕ → ℕ → Fl) × RawChain HField => hL.mk L q.2 = q.1) hW.aemeasurable ?_
      rw [law1]
      refine (ae_map_iff hLi hS).2 ?_
      exact hL.ae_eq_mk.symm
    have a4 : ∀ᵐ p ∂P.prod μ, V (p.1, p.2.1) = fun (n k : ℕ) => fullMark γ D S H (-(n : ℝ)) k (p.1, p.2.1) :=
      ((MeasurePreserving.id P).prod (measurePreserving_fst (μ := R) (ν := (volume : Measure I)))).quasiMeasurePreserving.ae hF.ae_eq_mk.symm
    filter_upwards [a1, a2, a3, a4] with p h1 h2 h3 h4 n k hk
    refine ⟨h1 n k, ?_⟩
    have h5 : L (r p) n k = fullMark γ D S H (-(n : ℝ)) k (p.1, p.2.1) := by rw [h2, h3, h4]
    refine h5.trans ?_
    unfold fullMark
    exact ite_eq_left hk

end MoT.S06P8
