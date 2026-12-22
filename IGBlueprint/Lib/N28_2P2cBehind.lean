import IGBlueprint.Lib.N28_2P2cReads
import IGBlueprint.Lib.N28_2P2b

/-!
# Node 28.2, piece P2c: the reading of the path behind a landing in an independent chart

`read_behind`: a strand which is independent of the past is read in the chart of a landing whose domain is chosen
independently: almost surely this holds for all landings of the domain at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

/-- A function which is continuous on the half-plane and measurable in the parameter is jointly measurable there. -/
theorem exists_joint {T : Type*} [MeasurableSpace T] {g : T → ℂ → ℂ} (hc : ∀ t, ContinuousOn (g t) H)
    (hm : ∀ w ∈ H, Measurable fun t => g t w) :
    ∃ G : T × ℂ → ℂ, Measurable G ∧ ∀ t, ∀ w ∈ H, G (t, w) = g t w := by
  classical
  have h1 : Measurable (Function.uncurry fun (w : H) (t : T) => g t w) :=
    measurable_uncurry_of_continuous_of_measurable (fun t => (hc t).domRestrict) fun w => hm w w.2
  refine ⟨fun q => if h : q.2 ∈ H then g q.1 q.2 else 0, ?_, fun t w hw => dite_eq_left hw⟩
  have hs : MeasurableSet {q : T × ℂ | q.2 ∈ H} := measurable_snd N28_2FinPer.isOpen_H.measurableSet
  refine Measurable.dite (s := {q : T × ℂ | q.2 ∈ H}) (f := fun q => g q.1.1 q.1.2) (g := fun _ => 0) ?_
    measurable_const hs
  exact h1.comp (f := fun q : {q : T × ℂ | q.2 ∈ H} => ((⟨q.1.2, q.2⟩ : H), q.1.1))
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk.prodMk (measurable_fst.comp measurable_subtype_coe))

/-- An almost sure statement on the product with the reference law holds for a sample which is absolutely continuous
with respect to it. -/
theorem ae_of_law {Ω Y Z S : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace S]
    (ν : Measure Y) [IsProbabilityMeasure ν] (R : Measure Ω) [IsFiniteMeasure R] (ρ : Measure S)
    [IsProbabilityMeasure ρ] {z : Ω → Z} {x : Ω → S} (hz : AEMeasurable z R) (hx : AEMeasurable x R)
    (hl : R.map (fun ω => (z ω, x ω)) ≪ (R.map z).prod ρ) {Q : (Y × Z) × S → Prop}
    (h : ∀ᵐ q ∂(ν.prod (R.map z)).prod ρ, Q q) : ∀ᵐ q ∂ν.prod R, Q ((q.1, z q.2), x q.2) := by
  have h1 : ∀ᵐ r ∂ν.prod ((R.map z).prod ρ), Q ((r.1, r.2.1), r.2.2) :=
    ((measurePreserving_prodAssoc ν (R.map z) ρ).symm).quasiMeasurePreserving.ae h
  have hk : AEMeasurable (fun ω => (z ω, x ω)) R := hz.prodMk hx
  have h2 : ∀ᵐ r ∂ν.prod (R.map (fun ω => (z ω, x ω))), Q ((r.1, r.2.1), r.2.2) :=
    (Measure.AbsolutelyContinuous.rfl.prod hl).ae_le h1
  rw [Measure.map_congr hk.ae_eq_mk] at h2
  have h3 : ν.prod (R.map (hk.mk _)) = (ν.prod R).map (Prod.map id (hk.mk _)) := by
    have := Measure.map_prod_map ν R measurable_id hk.measurable_mk
    rwa [Measure.map_id] at this
  rw [h3] at h2
  have h4 := ae_of_ae_map (measurable_id.prodMap hk.measurable_mk).aemeasurable h2
  filter_upwards [h4, Measure.quasiMeasurePreserving_snd.ae hk.ae_eq_mk] with q h5 h6
  have h7 : hk.mk _ q.2 = (z q.2, x q.2) := h6.symm
  simp only [id_eq, h7, Prod.map_fst, Prod.map_snd] at h5
  exact h5

/-- **The path behind a landing is read in the chart of an independent domain.** -/
theorem read_behind {k m : ℝ} (hk : flowing k) (hm : -2 < m) {s : Side} {Ω Z Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace Z] [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P] (ν : Measure Y)
    [IsProbabilityMeasure ν] {D : Y → Set ℂ} (hD : ∀ y, IsOpen (D y) ∧ D y ⊆ H)
    (hDm : MeasurableSet {q : Y × ℂ | q.2 ∈ D q.1}) {u : Y → ℂ} (hu : Measurable u) {N : Nest} (hN : N.valid)
    {c₀ : ℝ} {h : Ω → HField} {E : Set Ω} {z : Ω → Z} {f : Z → ℂ → ℂ} {a : Z → ℂ → ℝ} {x : Ω → Curve × HField}
    (hF : Fresh P k m s c₀ h E z f a x) :
    ∀ᵐ q ∂ν.prod (P.restrict E), ∀ (W : Set ℂ) (p : ℝ → ℂ) (τ : ℝ), τ ∈ Ioo (0 : ℝ) 1 →
      Behind W p τ (f (z q.2)) (x q.2).1 → ∀ (e : Side) (χ : ℂ → ℂ) (ω : ℂ → ℝ), Lands (D q.1) W (u q.1) N e p τ χ →
        Lift H χ ω → ∃ τ' ∈ Ioo (0 : ℝ) 1, LandRead k N s χ ω (h q.2) p τ τ' := by
  have hprob : IsProbabilityMeasure (paired k (.one s 0 m)) :=
    N4_1.isProbabilityMeasure_paired hk.1 (N4_6.ready_one s hm).1
  let T : Set (Y × Z) := {q | ContinuousOn (f q.2) H ∧ InjOn (f q.2) H}
  obtain ⟨G, hG, hGf⟩ := exists_joint (T := T) (g := fun t => f t.1.2) (fun t => t.2.1) fun w hw =>
    (hF.mf w hw).comp (measurable_snd.comp measurable_subtype_coe)
  have hy : Measurable fun q : T × ℂ => q.1.1.1 := by fun_prop
  have hHm : MeasurableSet {q : T × ℂ | q.2 ∈ H} := measurable_snd N28_2FinPer.isOpen_H.measurableSet
  have hVm : MeasurableSet {q : T × ℂ | q.2 ∈ H ∩ f q.1.1.2 ⁻¹' D q.1.1.1} := by
    have h1 : {q : T × ℂ | q.2 ∈ H ∩ f q.1.1.2 ⁻¹' D q.1.1.1} =
        {q : T × ℂ | q.2 ∈ H} ∩ (fun q : T × ℂ => (q.1.1.1, G q)) ⁻¹' {q : Y × ℂ | q.2 ∈ D q.1} := by
      ext q
      refine and_congr_right fun hq => ?_
      show f q.1.1.2 q.2 ∈ D q.1.1.1 ↔ G (q.1, q.2) ∈ D q.1.1.1
      rw [hGf q.1 q.2 hq]
    rw [h1]
    exact hHm.inter ((hy.prodMk hG) hDm)
  have hC : MeasurableSet {q : T × ℂ | q.2 ∈ H ∧ f q.1.1.2 q.2 = u q.1.1.1} := by
    have h1 : {q : T × ℂ | q.2 ∈ H ∧ f q.1.1.2 q.2 = u q.1.1.1} =
        {q : T × ℂ | q.2 ∈ H} ∩ {q : T × ℂ | G q = u q.1.1.1} := by
      ext q
      refine and_congr_right fun hq => ?_
      show f q.1.1.2 q.2 = u q.1.1.1 ↔ G (q.1, q.2) = u q.1.1.1
      rw [hGf q.1 q.2 hq]
    rw [h1]
    exact hHm.inter (measurableSet_eq_fun hG (hu.comp hy))
  have key := ae_of_law ν (P.restrict E) (paired k (.one s 0 m)) hF.mz hF.mx hF.law
    (ae_reads_on hk hm s hN (ν.prod ((P.restrict E).map z)) (T := T) (V := fun t => H ∩ f t.1.2 ⁻¹' D t.1.1)
      (fun t => ⟨t.2.1.isOpen_inter_preimage N28_2FinPer.isOpen_H (hD t.1.1).1, inter_subset_left⟩) hVm hC
      fun t c c' h1 h2 => t.2.2 h1.1 h2.1 (h1.2.trans h2.2.symm))
  filter_upwards [key, Measure.quasiMeasurePreserving_snd.ae hF.lift, Measure.quasiMeasurePreserving_snd.ae hF.field]
    with q h1 h2 h3 W p τ hτ hB e χ ω hL hω
  obtain ⟨z₀, hz₀, hzu, B, β, hI, hR⟩ := landRead_of hτ hB h2 (hD q.1).1 (hD q.1).2 hN hL hω
  exact hR k m s (x q.2).2 (h q.2) c₀ hm h3
    (h1 ⟨hB.holo.continuousOn, hB.inj.mono subset_closure⟩ z₀ ⟨hz₀, hzu⟩ B β hI)

end IGBlueprint.Lib.N28_2P2
