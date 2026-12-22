import IGBlueprint.Lib.N28_2P2Goal

/-!
# Node 28.2, piece P2: a restart keeps the product law, and the shape of a fresh strand

`prod_restart`: a strand which is independent of the past, restarted on an event so that the new strand is independent
of a record `R` of the old one, is independent of the past together with the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

/-- **A restart keeps the product law.** -/
theorem prod_restart {Ω Y S X T : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace T] {μ : Measure Ω} [IsFiniteMeasure μ] {y : Ω → Y} {p : Ω → S}
    (hy : AEMeasurable y μ) (hp : AEMeasurable p μ) {ν : Measure S} [IsProbabilityMeasure ν]
    (hl : μ.map (fun ω => (y ω, p ω)) = (μ.map y).prod ν) {L : Set S} (hL : NullMeasurableSet L ν) {R : S → T}
    (hR : Measurable R) {x : S → X} (hx : AEMeasurable x (ν.restrict L)) {ϖ : Measure X} [IsProbabilityMeasure ϖ]
    (hi : (ν.restrict L).map (fun s => (R s, x s)) = ((ν.restrict L).map R).prod ϖ) :
    NullMeasurableSet (p ⁻¹' L) μ ∧ AEMeasurable (fun ω => x (p ω)) (μ.restrict (p ⁻¹' L)) ∧
      (∀ q : S → Prop, (∀ᵐ s ∂ν.restrict L, q s) → ∀ᵐ ω ∂μ.restrict (p ⁻¹' L), q (p ω)) ∧
      (μ.restrict (p ⁻¹' L)).map (fun ω => ((y ω, R (p ω)), x (p ω))) =
        ((μ.restrict (p ⁻¹' L)).map fun ω => (y ω, R (p ω))).prod ϖ := by
  have hac : μ.map p ≪ ν := by
    have h1 : μ.map p = (μ.map fun ω => (y ω, p ω)).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hy.prodMk hp)]; rfl
    rw [h1, hl]
    exact Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  obtain ⟨L₀, hL₀, he⟩ := hL
  have he' : p ⁻¹' L =ᵐ[μ] p ⁻¹' L₀ := by
    have h1 := ae_of_ae_map hp (hac.ae_le he)
    exact h1.mono fun ω h => h
  have hN : ν.restrict L = ν.restrict L₀ := Measure.restrict_congr_set he
  rw [hN] at hx hi ⊢
  rw [Measure.restrict_congr_set he']
  set N := ν.restrict L₀ with hNdef
  set κ := μ.restrict (p ⁻¹' L₀) with hκ
  have hyp : AEMeasurable (fun ω => (y ω, p ω)) μ := hy.prodMk hp
  have h1 : κ.map (fun ω => (y ω, p ω)) = (μ.map y).prod N := by
    have h2 := Measure.restrict_map_of_aemeasurable hyp (MeasurableSet.univ.prod hL₀)
    rw [hl, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    rw [h2, hκ]
    congr 2
    ext ω; simp
  have hκμ : κ ≪ μ := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hyp' : AEMeasurable (fun ω => (y ω, p ω)) κ := hyp.mono_ac hκμ
  have hp' : AEMeasurable p κ := hp.mono_ac hκμ
  have hpN : κ.map p ≪ N := by
    have h2 : κ.map p = (κ.map fun ω => (y ω, p ω)).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hyp']; rfl
    rw [h2, h1]
    exact Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  have hae : ∀ q : S → Prop, (∀ᵐ s ∂N, q s) → ∀ᵐ ω ∂κ, q (p ω) := fun q hq =>
    ae_of_ae_map hp' (hpN.ae_le hq)
  set x₀ := hx.mk x with hx₀
  have mx₀ : Measurable x₀ := hx.measurable_mk
  have hxx : ∀ᵐ ω ∂κ, x (p ω) = x₀ (p ω) := hae _ hx.ae_eq_mk
  refine ⟨(hp.nullMeasurableSet_preimage hL₀).congr he'.symm,
    (mx₀.comp_aemeasurable hp').congr (hxx.mono fun ω h => h.symm), hae, ?_⟩
  have hi₀ : N.map (fun s => (R s, x₀ s)) = (N.map R).prod ϖ := by
    rw [← hi]
    exact Measure.map_congr (hx.ae_eq_mk.mono fun s h => by show (R s, x₀ s) = (R s, x s); rw [h])
  have mg : Measurable fun q : Y × S => ((q.1, R q.2), x₀ q.2) :=
    (measurable_fst.prodMk (hR.comp measurable_snd)).prodMk (mx₀.comp measurable_snd)
  have mr : Measurable fun q : Y × S => (q.1, R q.2) := measurable_fst.prodMk (hR.comp measurable_snd)
  have e1 : κ.map (fun ω => ((y ω, R (p ω)), x (p ω))) =
      ((μ.map y).prod N).map fun q : Y × S => ((q.1, R q.2), x₀ q.2) := by
    rw [← h1, AEMeasurable.map_map_of_aemeasurable mg.aemeasurable hyp']
    exact Measure.map_congr (hxx.mono fun ω h => by
      show ((y ω, R (p ω)), x (p ω)) = ((y ω, R (p ω)), x₀ (p ω)); rw [h])
  have e2 : κ.map (fun ω => (y ω, R (p ω))) = ((μ.map y).prod N).map fun q : Y × S => (q.1, R q.2) := by
    rw [← h1, AEMeasurable.map_map_of_aemeasurable mr.aemeasurable hyp']; rfl
  have e3 : ((μ.map y).prod N).map (fun q : Y × S => (q.1, R q.2)) = (μ.map y).prod (N.map R) := by
    have := Measure.map_prod_map (μ.map y) N measurable_id hR
    rw [Measure.map_id] at this
    exact this.symm
  have e4 : ((μ.map y).prod N).map (fun q : Y × S => (q.1, (R q.2, x₀ q.2))) =
      (μ.map y).prod ((N.map R).prod ϖ) := by
    have := Measure.map_prod_map (μ.map y) N measurable_id (hR.prodMk mx₀)
    rw [Measure.map_id, hi₀] at this
    exact this.symm
  rw [e1, e2, e3]
  have e5 := (measurePreserving_prodAssoc (μ.map y) (N.map R) ϖ).symm
  have m4 : Measurable fun q : Y × S => (q.1, (R q.2, x₀ q.2)) :=
    measurable_fst.prodMk ((hR.comp measurable_snd).prodMk (mx₀.comp measurable_snd))
  rw [← e5.map_eq, ← e4]
  exact (Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable) m4).symm

/-- The identity is a plate. -/
theorem plate_id : N27_4Fin.Plate (fun z => z) fun _ => 0 := by
  refine ⟨continuousOn_id, differentiableOn_id, injOn_id _, mapsTo_id _,
    tendsto_norm_cobounded_atTop.mono_left inf_le_left, continuousOn_const, fun z _ => ?_⟩
  have h1 : deriv (fun z : ℂ => z) z = 1 := deriv_id z
  rw [h1]
  simp [ArgOf, cis]

/-- A lift only depends on the values on the half-plane. -/
theorem lift_congr {f g : ℂ → ℂ} {α β : ℂ → ℝ} (h : Lift H f α) (h1 : EqOn g f H) (h2 : EqOn β α H) :
    Lift H g β := by
  refine ⟨h.1.congr h2, fun z hz => ?_⟩
  have h3 : deriv g z = deriv f z :=
    (h1.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hz)).deriv_eq
  rw [h2 hz, h3]
  exact h.2 z hz

open Classical in
/-- A family of maps, corrected so that all of them send the half-plane to itself. -/
def fixMap {R : Type} (G : R → ℂ → ℂ) (r : R) (w : ℂ) : ℂ := if w ∈ H ∧ G r w ∉ H then Complex.I else G r w

theorem fixMap_mem {R : Type} (G : R → ℂ → ℂ) (r : R) {w : ℂ} (hw : w ∈ H) : fixMap G r w ∈ H := by
  unfold fixMap
  split_ifs with h
  · show (0 : ℝ) < Complex.I.im; simp
  · exact not_not.1 fun h1 => h ⟨hw, h1⟩

theorem fixMap_eq {R : Type} {G : R → ℂ → ℂ} {r : R} {g : ℂ → ℂ} (h : EqOn (G r) g (closure H)) (hg : MapsTo g H H) :
    EqOn (fixMap G r) g (closure H) := by
  intro w hw
  unfold fixMap
  rw [ite_eq_right fun h1 => h1.2 (by rw [h hw]; exact hg h1.1), h hw]

theorem measurable_fixMap {R : Type} [MeasurableSpace R] {G : R → ℂ → ℂ} (hG : ∀ z ∈ H, Measurable fun r => G r z)
    {w : ℂ} (hw : w ∈ H) : Measurable fun r => fixMap G r w := by
  have hO : MeasurableSet H := QuantumZipper.isOpen_H.measurableSet
  unfold fixMap
  refine Measurable.ite ?_ measurable_const (hG w hw)
  exact (MeasurableSet.const _).inter (hG w hw hO).compl

/-- A measurable family of maps which are continuous on the half-plane may be read at a measurable point. -/
theorem measurable_at {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y] {F : Y → ℂ → ℂ}
    (mF : ∀ z ∈ H, Measurable fun v => F v z) (cF : ∀ v, ContinuousOn (F v) H) {y : R → Y} (hy : Measurable y)
    {g : R → ℂ} (hg : Measurable g) (hgH : ∀ r, g r ∈ H) : Measurable fun r => F (y r) (g r) := by
  have h1 : Measurable (Function.uncurry fun (i : H) (v : Y) => F v (i : ℂ)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun v => (cF v).comp_continuous continuous_subtype_val fun i => i.2) fun i => mF i i.2
  exact h1.comp ((hg.subtype_mk (h := hgH)).prodMk hy)

end IGBlueprint.Lib.N28_2P2
