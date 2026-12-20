import IGBlueprint.Lib.N2_4Swallow

/-!
# Node 2.4, conjuncts 3 and 4: reduction to the runs

The landing point `(η τ).re` at the first contact `τ` is read at the measurable swallowing time
`N2_7Life.sig` of `x` (`landM`, measurable through the joint measurability of the continuous
trace). It agrees with the landing point on `N2_4Swallow.goodSet`, which carries every run.

* `conj3_of_core`: if on every run each point `y > x` is still exposed at the contact, the landing
  is `x` under the stage law (the tip is at least `x` and below every exposed point,
  `N2_4Swallow.tip_at_contact`).
* `conj4_of_core`: a positive density of the landing law on every run passes to the stage law.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_4Land

open IGBlueprint IGBlueprint.Lib.N2_4 IGBlueprint.Lib.N2_4Swallow

/-- The trace made continuous (zero when it is not). -/
def etaC (a : Stage) : ℝ≥0 → ℂ := if Continuous a.η then a.η else fun _ => 0

/-- The landing point read at the measurable swallowing time of `x`. -/
def landM (x : ℝ) (hx : 0 < x) (a : Stage) : ℝ :=
  (etaC a (N2_7Life.sig x hx a.W).toNNReal).re

theorem measurable_landM (x : ℝ) (hx : 0 < x) : Measurable (landM x hx) := by
  obtain ⟨mW, -, -⟩ := measurable_drive_obs
  obtain ⟨mη, mc, -⟩ := N2_5.measurable_stage_obs
  have hcont : ∀ a : Stage, Continuous fun t => etaC a t := fun a => by
    unfold etaC
    split_ifs with h
    · exact h
    · exact continuous_const
  have hS : MeasurableSet {a : Stage | decide (Continuous a.η) = true} :=
    mc (measurableSet_singleton true)
  have hmeas : ∀ t : ℝ≥0, Measurable fun a : Stage => etaC a t := fun t => by
    have e : (fun a : Stage => etaC a t) =
        fun a => if decide (Continuous a.η) = true then a.η t else 0 := by
      funext a
      unfold etaC
      by_cases h : Continuous a.η <;> simp [h]
    rw [e]
    exact Measurable.ite hS ((measurable_pi_apply t).comp mη) measurable_const
  have hU : Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) => etaC a t) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  have ms : Measurable fun a : Stage => (N2_7Life.sig x hx a.W).toNNReal :=
    ENNReal.measurable_toNNReal.comp ((N2_7Life.measurable_sig x hx).comp mW)
  have h := Complex.continuous_re.measurable.comp (hU.comp (ms.prodMk measurable_id))
  exact h

/-- On `goodSet` the landing point is `landM`. -/
theorem land_eq_landM {x : ℝ} (hx : 0 < x) {a : Stage} (ha : a ∈ goodSet x hx) :
    (a.η (sInf {u | a.toDrive.contact .right 0 u})).re = landM x hx a := by
  rw [landing_eq (facts_of_mem hx ha).1]
  have hηc : Continuous a.η := of_decide_eq_true ha.2.1
  unfold landM etaC
  rw [if_pos hηc]

/-- It suffices to keep each rational point beyond the mark exposed at the contact. -/
theorem conj3_of_rat_exposed {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ ≤ crit q)
    (hcore : ∀ (e : Experiment) (X : e.space → Stage), Runs q (w1 x ρ) e.law X →
      ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).toDrive.contact .right 0 t →
        ∀ y : ℚ, x < (y : ℝ) → (X ω).toDrive.exposed (y : ℝ) t) :
    ∀ᵐ a ∂stageLaw q (.one .right x ρ),
      (a.η (sInf {t | a.toDrive.contact .right 0 t})).re = x := by
  have hρ' : ρ < avoid q := hρ.trans_lt (N2_7.crit_lt_avoid q)
  rw [one_right]
  obtain ⟨e, X, hR, -, hmap⟩ : IsStageLaw q (w1 x ρ) (stageLaw q (w1 x ρ)) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq (ordered_one hx.le))
  have hXm : Measurable X := hR.1
  have hSm : MeasurableSet (goodSet x hx ∩ {a | landM x hx a = x}) :=
    (measurableSet_goodSet x hx).inter
      (measurableSet_eq_fun (measurable_landM x hx) measurable_const)
  rw [← hmap]
  have h1 : ∀ᵐ a ∂(e.law.map X), a ∈ goodSet x hx ∩ {a | landM x hx a = x} := by
    rw [ae_map_iff (p := fun a : Stage => a ∈ goodSet x hx ∩ {a | landM x hx a = x})
      hXm.aemeasurable hSm]
    filter_upwards [ae_tip_of_runs hq hx hρ' hR, hcore e X hR] with ω ht hc
    obtain ⟨hmem, τ, hsig, hcon, hle, hlt, -⟩ := ht
    refine ⟨hmem, ?_⟩
    show landM x hx (X ω) = x
    have hηc : Continuous (X ω).η := of_decide_eq_true hmem.2.1
    unfold landM etaC
    rw [if_pos hηc, hsig, ENNReal.toNNReal_coe]
    refine le_antisymm ?_ hle
    by_contra hgt
    obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (not_le.1 hgt)
    exact lt_asymm (hlt y hy1 (hc τ hcon y hy1)) hy2
  filter_upwards [h1] with a ha
  rw [land_eq_landM hx ha.1]
  exact ha.2

/-- Exposure of all points beyond the mark implies the exact landing value. -/
theorem conj3_of_core {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ ≤ crit q)
    (hcore : ∀ (e : Experiment) (X : e.space → Stage), Runs q (w1 x ρ) e.law X →
      ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (X ω).toDrive.contact .right 0 t →
        ∀ y : ℝ, x < y → (X ω).toDrive.exposed y t) :
    ∀ᵐ a ∂stageLaw q (.one .right x ρ),
      (a.η (sInf {t | a.toDrive.contact .right 0 t})).re = x :=
  conj3_of_rat_exposed hq hx hρ fun e X hR =>
    (hcore e X hR).mono fun _ h t ht y hy => h t ht y hy

/-- **Conjunct 4 of node 2.4 from its core on the runs**: a positive density of the landing law
on every run. -/
theorem conj4_of_core {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ < avoid q)
    (hcore : ∀ (e : Experiment) (X : e.space → Stage), Runs q (w1 x ρ) e.law X →
      ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y ∈ Ioi x, 0 < f y) ∧
        e.law.map (fun ω => ((X ω).η (sInf {t | (X ω).toDrive.contact .right 0 t})).re) =
          weight (volume.restrict (Ioi x)) f) :
    IsProbabilityMeasure ((stageLaw q (.one .right x ρ)).map
        fun a => (a.η (sInf {t | a.toDrive.contact .right 0 t})).re) ∧
      ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y ∈ Ioi x, 0 < f y) ∧
        (stageLaw q (.one .right x ρ)).map
          (fun a => (a.η (sInf {t | a.toDrive.contact .right 0 t})).re) =
          weight (volume.restrict (Ioi x)) f := by
  rw [one_right]
  obtain ⟨e, X, hR, -, hmap⟩ : IsStageLaw q (w1 x ρ) (stageLaw q (w1 x ρ)) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq (ordered_one hx.le))
  have hXm : Measurable X := hR.1
  have hP : IsProbabilityMeasure e.law := by
    obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
    exact hEv.1
  have hG : ∀ᵐ ω ∂e.law, X ω ∈ goodSet x hx := ae_mem_of_runs hq hx hρ hR
  have hGs : ∀ᵐ a ∂(e.law.map X), a ∈ goodSet x hx :=
    (ae_map_iff hXm.aemeasurable (measurableSet_goodSet x hx)).2 hG
  have hM := measurable_landM x hx
  have hae : (fun a : Stage => (a.η (sInf {t | a.toDrive.contact .right 0 t})).re)
      =ᵐ[e.law.map X] landM x hx := by
    filter_upwards [hGs] with a ha
    exact land_eq_landM hx ha
  have hae' : (landM x hx ∘ X) =ᵐ[e.law]
      fun ω => ((X ω).η (sInf {t | (X ω).toDrive.contact .right 0 t})).re := by
    filter_upwards [hG] with ω hω
    exact (land_eq_landM hx hω).symm
  have e1 : (e.law.map X).map
      (fun a : Stage => (a.η (sInf {t | a.toDrive.contact .right 0 t})).re) =
      e.law.map (fun ω => ((X ω).η (sInf {t | (X ω).toDrive.contact .right 0 t})).re) := by
    rw [Measure.map_congr hae, Measure.map_map hM hXm]
    exact Measure.map_congr hae'
  obtain ⟨f, hfm, hfp, hf⟩ := hcore e X hR
  rw [← hmap, e1]
  have hAE := (hM.comp hXm).aemeasurable.congr hae'
  refine ⟨⟨?_⟩, f, hfm, hfp, hf⟩
  rw [Measure.map_apply_of_aemeasurable hAE MeasurableSet.univ, Set.preimage_univ]
  exact hP.measure_univ

end IGBlueprint.Lib.N2_4Land
