import IGBlueprint.Lib.N40_4FinQPln
import IGBlueprint.Lib.N42_4FinBox
import IGBlueprint.Lib.N42_1FinMMap

/-!
# Node 40.4: the lines and their changes are measurable

`aem_ofFun`: a random curve is measurable if its points are. `Bm u p ν`: the packed lines of the plans `cut u n`, the changes of `u` and
their points are measurable under `ν`. `bm_law`: this holds for the law of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_mid lineArc_zero lineArc_one lineArc_continuousOn pk continuous_pk)
open IGBlueprint.Lib.N42_4Fin (aem_pos aem_sector ae_sector reduce_sector ae_fct)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

theorem aem_ofFun {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {F : Ω → ℝ → Sph} (hc : ∀ᵐ ω ∂ν, ContinuousOn (F ω) (Icc 0 1))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, AEMeasurable (fun ω => F ω t) ν) : AEMeasurable (fun ω => Curve.ofFun (F ω)) ν := by
  obtain ⟨G, hG, hGm, he⟩ := N42_1Fin.exists_version (K := Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩ hc hF
  let R : Ω → RawCurve := fun ω => ⟨G ω, hG ω⟩
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.2 fun u => hGm u
  refine ⟨fun ω => Curve.ofRaw (R ω), N42_1Fin.measurable_ofRaw.comp hR, ?_⟩
  filter_upwards [he] with ω h
  exact N1_2.ofFun_eq_ofRaw fun u => h u

theorem packed_ofFun (b : Passage) : b.packedLine = Curve.ofFun fun t => pt (lineArc b.pos t) := by
  unfold Passage.packedLine
  congr 1
  funext t
  unfold lineArc N29_5Fin.lt
  split_ifs <;> rfl

theorem aem_packed {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {b : Ω → Passage} (hb : ∀ᵐ ω ∂ν, ProperLine (b ω).pos)
    (hF : ∀ s, AEMeasurable (fun ω => (b ω).pos s) ν) : AEMeasurable (fun ω => (b ω).packedLine) ν := by
  simp only [packed_ofFun]
  refine aem_ofFun (hb.mono fun ω h => OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn h)) fun t ht => ?_
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
  · simp only [lineArc_zero]; exact aemeasurable_const
  · simp only [lineArc_one]; exact aemeasurable_const
  · simp only [lineArc_mid h]
    exact (OnePoint.continuous_coe.comp continuous_pk).measurable.comp_aemeasurable (hF _)

variable {p : Seed} {K : ℝ} {u : StrictPlan}

/-- The point of the `j`-th change. -/
def wpt (u : StrictPlan) (p : Seed) (j : ℕ) (h : PlaneField) : Sph :=
  ((run u p h).stages[j]?).elim (pt (-1)) fun x => packed ((line u p h).pos x.2)

/-- The measurable data of a plan. -/
structure Bm (u : StrictPlan) (p : Seed) (ν : Measure PlaneField) : Prop where
  crv : ∀ n, AEMeasurable (fun h => (line (cut u n) p h).packedLine) ν
  stg : AEMeasurable (fun h => (run u p h).stages) ν
  pts : ∀ j, AEMeasurable (wpt u p j) ν

theorem aem_stages (hp : p.sector K) (hu : u.valid) :
    AEMeasurable (fun h => (run u p h).stages) ((wpField p.r).map (sectorField p)) := by
  obtain ⟨E, A, M, -, hA, -, h0⟩ := N40_2Rep.run_read hp (N40_2Rep.choice_jointDisk (p := p) hp.2.2.1.1) hu
  refine ⟨fun h => A (reduceField p.r h), hA.comp (N22_1Fin.measurable_reduceField p.r), ae_sector hp ?_⟩
  filter_upwards [h0, shiftStep K p u hp hu] with x h1 h5
  obtain ⟨m, hm⟩ := sector_shift p x
  rw [reduce_sector hp x, hm, h5 m]
  exact h1.2.1

theorem bm_law (h403 : Repaired40_3) (hp : p.sector K) (hu : u.valid) : Bm u p ((wpField p.r).map (sectorField p)) := by
  have hline : ∀ {v : StrictPlan}, v.valid → ∀ᵐ h ∂(wpField p.r).map (sectorField p), ProperLine (line v p h).pos := fun hv =>
    ae_sector hp ((ae_fct h403 hp hv).mono fun x hx => hx.1.line)
  have hs := aem_stages hp hu
  refine ⟨fun n => aem_packed (hline (cut_valid hu n)) (aem_pos h403 hp (cut_valid hu n)), hs, fun j => ?_⟩
  have ho := (N30_2Rec.measurable_getElem?' (α := ℝ × ℝ) j).comp_aemeasurable hs
  have hr : AEMeasurable (fun h => ((run u p h).stages[j]?).elim (0 : ℝ) Prod.snd) ((wpField p.r).map (sectorField p)) := by
    have h1 : Measurable fun o : Option (ℝ × ℝ) => o.elim (0 : ℝ) Prod.snd := N34_5Fin.meas_opt measurable_snd
    exact h1.comp_aemeasurable ho
  have hq : AEMeasurable (fun h => (line u p h).pos (((run u p h).stages[j]?).elim (0 : ℝ) Prod.snd)) ((wpField p.r).map (sectorField p)) :=
    N42_1Fin.aemeasurable_at (K := univ) (F := fun h s => (line u p h).pos s) MeasurableSet.univ
      ((hline hu).mono fun h h1 => h1.cont.continuousOn) (fun s _ => aem_pos h403 hp hu s) hr (ae_of_all _ fun _ => mem_univ _)
  have h2 : AEMeasurable (fun h => (((run u p h).stages[j]?).isSome, packed ((line u p h).pos (((run u p h).stages[j]?).elim (0 : ℝ) Prod.snd))))
      ((wpField p.r).map (sectorField p)) := by
    have h3 : Measurable fun o : Option (ℝ × ℝ) => o.isSome := N34_5Fin.meas_opt measurable_const
    exact (h3.comp_aemeasurable ho).prodMk ((OnePoint.continuous_coe.comp continuous_pk).measurable.comp_aemeasurable hq)
  have h4 : Measurable fun z : Bool × Sph => if z.1 = true then z.2 else pt (-1) :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const
  refine (h4.comp_aemeasurable h2).congr (ae_of_all _ fun h => ?_)
  have h5 : ∀ o : Option (ℝ × ℝ), (if o.isSome = true then packed ((line u p h).pos (o.elim (0 : ℝ) Prod.snd)) else pt (-1)) =
      o.elim (pt (-1)) fun x => packed ((line u p h).pos x.2) := by
    rintro (- | x) <;> rfl
  exact h5 _

/-- The measurable data in the fibres. -/
theorem Bm.fib {X : Type} [MeasurableSpace X] {ν : Measure PlaneField} (h : Bm u p ν) {κ : X → Measure PlaneField} {Q : Measure X}
    (hq : ∀ q : PlaneField → Prop, (∀ᵐ y ∂ν, q y) → ∀ᵐ x ∂Q, ∀ᵐ y ∂κ x, q y) : ∀ᵐ x ∂Q, Bm u p (κ x) := by
  have key : ∀ {β : Type} [MeasurableSpace β] {f : PlaneField → β}, AEMeasurable f ν → ∀ᵐ x ∂Q, AEMeasurable f (κ x) := fun hf =>
    (hq _ hf.ae_eq_mk).mono fun x hx => ⟨_, hf.measurable_mk, hx⟩
  filter_upwards [ae_all_iff.2 fun n => key (h.crv n), key h.stg, ae_all_iff.2 fun j => key (h.pts j)] with x a1 a2 a3
  exact ⟨a1, a2, a3⟩

end IGBlueprint.Lib.N40_4Fin
