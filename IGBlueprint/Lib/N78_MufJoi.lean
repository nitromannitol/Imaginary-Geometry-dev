import IGBlueprint.Lib.N78_MufPst
import IGBlueprint.Lib.N78_MufWrd
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N56_3FinStrand

/-!
# Node 78.1: the law of independent pieces up to the last chamber

`Pieces p w s κ`: under `κ` the path is an ordered partner of the held path `w.2`, and its pieces in the complete chambers are independent chordal lines of
the words of the chambers. `past_law`: such a law is fixed up to the entrance of the last chamber. `cut_law`: a law with an independent rest is the law of
the past joined with the rest, also when the last chamber is the first one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok (full)

attribute [-instance] IGBlueprint.curveTopology

/-- The pieces of the moving path are free: ordered partner, chordal pieces, independent. -/
def Pieces (p : PairParameters) (w : AnnularCut × Curve) (s : Bool) (κ : Measure Curve) : Prop :=
  (∀ᵐ B ∂κ, w.1.ordered (if s then (w.2, B) else (B, w.2))) ∧
  (∀ D ∈ full w.1 w.2 s, HasLawOn κ D.piece (inChart D.chart (chordal p.q (w.1.word p s w.2 D)))) ∧
  iIndepFun (fun (D : full w.1 w.2 s) (B : Curve) => D.val.piece B) κ

theorem past_law {p : PairParameters} {w : AnnularCut × Curve} {s : Bool} (hI : w.1.marked) (hs : w.1.separated) {ν ν' : Measure Curve}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (h : Pieces p w s ν) (h' : Pieces p w s ν')
    {D : Chamber} (hD : D ∈ w.1.disks w.2 s) (e : (closure D.U ∩ w.1.oneEdge).Nonempty) :
    ν.map (fun B => B.through {D.enter}) = ν'.map (fun B => B.through {D.enter}) := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  obtain ⟨X, hX⟩ := h.1.exists
  have hc : Countable (full w.1 w.2 s) := (N78_Mok.full_countable hI hs hX).to_subtype
  set bad : Set Curve := {B | ¬ w.1.ordered (if s then (w.2, B) else (B, w.2))} with hbad
  have bad0 : (ν + ν') bad = 0 := by
    rw [Measure.add_apply, show ν bad = 0 from ae_iff.1 h.1, show ν' bad = 0 from ae_iff.1 h'.1, add_zero]
  set G : Set Curve := (toMeasurable (ν + ν') bad)ᶜ with hG
  have mG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have Gord : ∀ B ∈ G, w.1.ordered (if s then (w.2, B) else (B, w.2)) := fun B k => by
    by_contra c'
    exact k (subset_toMeasurable _ _ c')
  have Gn : (ν + ν') Gᶜ = 0 := by rw [hG, compl_compl, measure_toMeasurable, bad0]
  rw [Measure.add_apply, add_eq_zero] at Gn
  let _ := upgradeStandardBorel Curve
  exact N78_Determine.map_determined_indep (P := fun (D : full w.1 w.2 s) (B : Curve) => D.val.piece B) (fun D => N79_1Rul.measurable_piece D.1)
    (N79_1Rul.measurable_upto D.enter) mG
    (fun x hx y hy k => past_same w.1 hI hs w.2 s x y (Gord x hx) (Gord y hy) D hD e fun E hE => k ⟨E, hE⟩)
    Gn.1 Gn.2 h.2.2 h'.2.2 fun E => (h.2.1 E.1 E.2).2.trans (h'.2.1 E.1 E.2).2.symm

/-- A constant curve joined with a curve from the same point. -/
theorem const_join {B : Curve} {z : Sph} (hB0 : B.start = z) : (Curve.const z).join B = B := by
  let ψ : ℝ → ℝ := fun t => max 0 (2 * t - 1)
  have hψc : ContinuousOn ψ unitInterval := by fun_prop
  have hψm : MonotoneOn ψ unitInterval := fun x _ y _ hxy => max_le_max le_rfl (by linarith)
  have hψmap : ∀ x ∈ unitInterval, ψ x ∈ unitInterval := fun x hx => ⟨le_max_left _ _, max_le zero_le_one (by linarith [hx.2])⟩
  have heq : (Curve.const z).join B = Curve.ofFun (B.run ∘ ψ) := by
    unfold Curve.join
    refine N5_2.ofFun_congr fun t ht => ?_
    dsimp only [Function.comp_apply, ψ]
    split_ifs with h
    · rw [max_eq_left (by linarith), N7_3Base.curve_const_run]; exact hB0.symm
    · rw [max_eq_right (by linarith)]
  rw [heq, N5_2.ofFun_comp (N1_2.continuousOn_run B) hψmap hψc hψm (by simp [ψ]) (by norm_num [ψ])]
  exact N1_2.ofFun_run (N4_3Rep.hasRep B)

/-- The part of a simple path up to its start is constant. -/
theorem through_start {B : Curve} (hs : B.Simple) {z : Sph} (hz : B.start = z) :
    B.through {z} = Curve.const z ∧ B.after (B.through {z}) = B := by
  have t0 : B.firstTime {z} = 0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, hz⟩)) (N2_9.firstTime_nonneg _ _)
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1
  constructor
  · unfold Curve.through Curve.part Curve.const
    refine N5_2.ofFun_congr fun t _ => ?_
    rw [t0]
    simpa [Curve.start] using hz
  · rw [N14_1.after_through_simple hs, t0, N1_1.part_zero_one]

/-- A path through the entrance, with an independent rest, is the past joined with the rest. -/
theorem cut_law {ν F : Measure Curve} [IsProbabilityMeasure ν] {z : Sph} (hB : ∀ᵐ B ∂ν, B.Simple ∧ z ∈ B.trace ∧ B.finish ≠ z)
    (h0 : (∀ᵐ B ∂ν, B.start = z) ∨ ∀ᵐ B ∂ν, B.start ≠ z)
    (h : Given ν (fun B => B.through {z}) (fun B => B.after (B.through {z})) (fun _ => F)) :
    ν = ((ν.map (fun B => B.through {z})).prod F).map (fun q => q.1.join q.2) := by
  rcases h0 with h0 | h0
  · have e1 : ν = F := Root782.law_of_given_start ν F z (by filter_upwards [hB, h0] with B a b using ⟨a.1, b⟩) h
    have hF : IsProbabilityMeasure F := e1 ▸ inferInstance
    have e2 : ν.map (fun B => B.through {z}) = Measure.dirac (Curve.const z) := by
      rw [Measure.map_congr (g := fun _ => Curve.const z) (by filter_upwards [hB, h0] with B a b using (through_start a.1 b).1), Measure.map_const,
        measure_univ, one_smul]
    rw [e2, Measure.dirac_prod, Measure.map_map CurveMeas.measurable_join (measurable_const.prodMk measurable_id : Measurable (Prod.mk (Curve.const z) : Curve → Curve × Curve)), ← e1]
    refine Measure.map_id.symm.trans (Measure.map_congr ?_)
    filter_upwards [h0] with B b using (const_join b).symm
  · exact Root782.law_of_given_past ν F z (by filter_upwards [hB, h0] with B a b using ⟨a.1, a.2.1, b, a.2.2⟩) h

/-- What every ordered partner does at the entrance of the last chamber. -/
theorem at_entrance {I : AnnularCut} (hI : I.marked) (hs : I.separated) {A B : Curve} {s : Bool} (o : I.ordered (if s then (A, B) else (B, A)))
    {D : Chamber} (hD : D ∈ I.disks A s) (e : (closure D.U ∩ I.oneEdge).Nonempty) :
    B.Simple ∧ D.enter ∈ B.trace ∧ B.finish ≠ D.enter ∧ B.start = I.start s := by
  have q := Root782.passes I hI hs A B s o D hD e
  have t : B.Simple ∧ B.start = I.start s ∧ B.finish ∈ I.oneEdge := by
    have := o.1 s
    cases s <;> exact ⟨this.1, this.2.1, this.2.2.1⟩
  exact ⟨t.1, q.1, fun c => q.2 (c ▸ t.2.2), t.2.1⟩

end IGBlueprint.Lib.N78_Muf
