import IGBlueprint.Lib.N7_3FinTail
import IGBlueprint.Lib.N6_3FinKer

/-!
# Node 7.3: the law of the noise, for a fixed last state

`fib_last`: given the stage launched from a fixed state, if the pass ends, the noise has the law of
the word of the next pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin (bk st Reg ae_reg aeFit)

variable {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}

/-- A fixed observation. -/
theorem cl_const {A Y C : Type} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace C]
    [Nonempty C] {μ : Measure C} [IsProbabilityMeasure μ] {a : A} {T : A × C → Y} (hT : Measurable T)
    {Λ : Kernel A Y} [IsMarkovKernel Λ] {E : Set A} (hE : MeasurableSet E)
    (hfib : a ∈ E → μ.map (fun g => T (a, g)) = Λ a) :
    CL ((μ.map fun g => (a, g)).restrict (Prod.fst ⁻¹' E)) Prod.fst T Λ := by
  let ρ : Measure (Unit × C) := μ.map fun g => ((), g)
  have hm0 : Measurable fun g : C => ((), g) := measurable_const.prodMk measurable_id
  have hρ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).2 inferInstance
  have hgv : Given ρ Prod.fst Prod.snd fun _ => μ := by
    refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, aemeasurable_const,
      Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
    rw [lintegral_const, Measure.restrict_apply_univ,
      show {ω : Unit × C | ω.1 ∈ A ∧ ω.2 ∈ B} = A ×ˢ B from rfl,
      Measure.map_apply hm0 (hA.prod hB), Measure.map_apply hm0 (measurable_fst hA)]
    by_cases hu : () ∈ A
    · have e1 : (fun h : C => ((), h)) ⁻¹' A ×ˢ B = B := by ext h; simp [hu]
      have e2 : (fun h : C => ((), h)) ⁻¹' (Prod.fst ⁻¹' A) = univ := by ext h; simp [hu]
      rw [e1, e2, measure_univ, mul_one]
    · have e1 : (fun h : C => ((), h)) ⁻¹' A ×ˢ B = ∅ := by ext h; simp [hu]
      have e2 : (fun h : C => ((), h)) ⁻¹' (Prod.fst ⁻¹' A) = ∅ := by ext h; simp [hu]
      rw [e1, e2, measure_empty, mul_zero]
  have e : (μ.map fun g => (a, g)) =
      ρ.map fun p : Unit × C => ((fun _ : Unit => a) p.1, p.2) := by
    have hm1 : Measurable fun p : Unit × C => ((fun _ : Unit => a) p.1, p.2) :=
      measurable_const.prodMk measurable_snd
    rw [Measure.map_map hm1 hm0]
    rfl
  rw [e]
  exact cl_fiber measurable_const hgv hT hE (Eventually.of_forall fun _ hl => hfib hl)

/-- The next word after a last piece. -/
def lwd (k : ℝ) (s : Side) (u : Wall) (q : Cst × Stage) : Word := passWord k s (rem s (u, Rch s q))

theorem measurable_lwd (k : ℝ) (s : Side) :
    Measurable fun p : Wall × (Cst × Stage) => lwd k s p.1 p.2 :=
  (measurable_passWord k s).comp ((measurable_rem s).comp
    (measurable_fst.prodMk ((measurable_Rch s).comp measurable_snd)))

/-- The law of the last field. -/
theorem tail_law (hk : ordinary k) (hS : St k s u h c) {a : Stage}
    (hfit : c.w.ready → a ∈ Reg ∧ Fit s c.w a) (hl : (st c, a) ∈ lst s) {μ : Measure HField}
    [IsProbabilityMeasure μ] {S : Set ℝ} (hSf : S.Finite)
    (hμ : InteractingSLE.IsGFFWithBoundaryData μ (tfd k s c.w a) (tht k s c.w a) S)
    (hu : ∃ m, InteractingSLE.IsBoundedHarmonicExtension (tht k s c.w a) S m) :
    μ.map (fun g => nse k s ((st c, a), g)) = WK k (lwd k s u (st c, a)) := by
  obtain ⟨h1, α, β, hα, h2, h3⟩ := tail_end hk hS hfit hl
  rw [show (fun g => nse k s ((st c, a), g)) = fun g => affPull α β (tfd k s c.w a g) from funext h2]
  unfold lwd
  rw [WK_eq hk (passWord_ordered h1)]
  exact aff_law hSf hμ hu hα h3

/-- **The noise, for a fixed last state.** -/
theorem fib_last (hk : ordinary k) (hS : St k s u h c) :
    CL (((c.w.field k).map fun g => (smp k (c.w, g), g)).restrict {p | (st c, p.1) ∈ lst s})
      (fun p => (st c, p.1)) (fun p => nse k s ((st c, p.1), p.2))
      ((WK k).comap (lwd k s u) ((measurable_lwd k s).comp measurable_prodMk_left)) := by
  have hE : MeasurableSet {a : Stage | (st c, a) ∈ lst s} :=
    measurable_prodMk_left (measurableSet_lst s)
  have hT : Measurable fun p : Stage × HField => nse k s ((st c, p.1), p.2) :=
    (measurable_nse k s).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  let Λ : Kernel (Cst × Stage) HField :=
    (WK k).comap (lwd k s u) ((measurable_lwd k s).comp measurable_prodMk_left)
  let Λ' : Kernel Stage HField := Λ.comap (Prod.mk (st c)) measurable_prodMk_left
  suffices h : CL (((c.w.field k).map fun g => (smp k (c.w, g), g)).restrict
      (Prod.fst ⁻¹' {a : Stage | (st c, a) ∈ lst s})) Prod.fst
      (fun p : Stage × HField => nse k s ((st c, p.1), p.2)) Λ' from
    h.coarsen (K' := Λ) (g := Prod.mk (st c)) measurable_prodMk_left
      (Eventually.of_forall fun p => rfl)
  have hcls : Cls k s c.w := ⟨hS.ord, fun r hr' => hS.hgt.cum_opp hk hS.ord hr'⟩
  by_cases hr : c.w.ready
  · obtain ⟨G, K₀, hG, -, hmap, hae⟩ := region_law hk hr
    have hp : IsProbabilityMeasure (paired k c.w) := N4_5K.isProb_paired hk hr
    rw [smp_law hk hr, ← hmap]
    refine cl_fiber hG N4_5K.given_condKernel hT hE ?_
    have h1 : (paired k c.w).map (fun p => G p.1) = stageLaw k c.w := by
      have hGm : Measurable fun p : Curve × HField => (G p.1, p.2) :=
        (hG.comp measurable_fst).prodMk measurable_snd
      rw [← N15_6.coupled_fst hk.1 hr.1, ← hmap, Measure.map_map measurable_fst hGm]
      rfl
    have h2 : ((paired k c.w).map Prod.fst).map G = stageLaw k c.w := by
      rw [Measure.map_map hG measurable_fst]; exact h1
    have h3 := ae_smp_fit hk hr hcls
    rw [← h2] at h3
    filter_upwards [hae, N6_3Fin.completed_pocket hk hr, ae_of_ae_map hG.aemeasurable h3]
      with d hc1 hc2 hc3 hl
    have hpath : (G d).path = d := hc1.1
    have hlife : (G d).life = ⊤ := by
      rcases hl with h4 | h4
      · exact h4.2
      · exact absurd hr h4.1
    have hfin : (G d).path.finish = pole := StrongMarkov.path_finish' hc3.2.gen hlife
    obtain ⟨-, h5⟩ := side1_incident hc3.2.walk hc3.2.simple hfin
    have hgff := hc2 (hpath ▸ hfin) _ (hpath ▸ h5.chord)
    refine tail_law hk hS (fun _ => hc3) hl (N4_5J.changes_finite h5.chord c.w) ?_ ?_
    · unfold tfd tht
      simp only [hr, ite_true]
      rw [hpath]
      exact hgff
    · unfold tht
      simp only [hr, ite_true]
      obtain ⟨m, hm, -⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension
        (N4_5PointMean.piecewiseConstant_heights h5.chord k c.w)
      exact ⟨m, by simpa only [Set.Finite.coe_toFinset] using hm⟩
  · have hsm : ∀ g, smp k (c.w, g) = default := fun g => ite_eq_right hr
    have hprob : IsProbabilityMeasure (c.w.field k) := N7_1F.isProb_word k _
    rw [show (fun g => (smp k (c.w, g), g)) = fun g => ((default : Stage), g) from
      funext fun g => by rw [hsm g]]
    refine cl_const hT hE fun hl => ?_
    refine tail_law hk hS (fun h => absurd h hr) hl (N4_5J.marks_fin c.w) ?_ ?_
    · unfold tfd tht
      simp only [hr, ite_false]
      exact N7_1F.gff_word k c.w
    · unfold tht
      simp only [hr, ite_false]
      exact ⟨_, N7_1F.mean_spec k c.w⟩

end IGBlueprint.Lib.N7_3Fin
