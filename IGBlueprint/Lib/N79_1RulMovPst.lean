import IGBlueprint.Lib.N79_1RulMovPts
import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N56_3FinStrand

/-!
# Step 1b of 79.1, `MoveStep`: the past before the last disk

`recover`: a random curve which is determined by countably many of its pieces is a function of the data which give the pieces.
`measurable_walks`: the walks with a given end are a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- **Determination.** -/
theorem recover {Ω X ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι] {Q : Measure Ω} (D : ι → Chamber) {S : Set Curve}
    (hS : MeasurableSet S) (hinj : ∀ L ∈ S, ∀ M ∈ S, (∀ i, (D i).piece L = (D i).piece M) → L = M) {Z : ι → Ω → X}
    (hZ : ∀ i, AEMeasurable (Z i) Q) {g : ι → X → Curve} (hg : ∀ i, Measurable (g i)) {Y : Ω → Curve} (hY : ∀ᵐ ω ∂Q, Y ω ∈ S)
    (hp : ∀ i, ∀ᵐ ω ∂Q, (D i).piece (Y ω) = g i (Z i ω)) : Recovers Q (fun ω i => Z i ω) Y := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 : StandardBorelSpace S := hS.standardBorel
  set Φ : S → ι → Curve := fun L i => (D i).piece L.1 with hΦ
  have hm : Measurable Φ := measurable_pi_iff.2 fun i => (measurable_piece (D i)).comp measurable_subtype_coe
  have hΦi : Function.Injective Φ := fun L M e => Subtype.ext (hinj L.1 L.2 M.1 M.2 fun i => congrFun e i)
  have hE : MeasurableEmbedding Φ := hm.measurableEmbedding hΦi
  refine ⟨aemeasurable_pi_iff.2 hZ, fun x => Function.extend Φ Subtype.val (fun _ => default) fun i => g i (x i),
    (hE.measurable_extend measurable_subtype_coe measurable_const).comp (measurable_pi_iff.2 fun i => (hg i).comp (measurable_pi_apply i)), ?_⟩
  filter_upwards [hY, ae_all_iff.2 hp] with ω h1 h2
  have h3 : (fun i => g i (Z i ω)) = Φ ⟨Y ω, h1⟩ := funext fun i => (h2 i).symm
  show Function.extend Φ Subtype.val (fun _ => default) (fun i => g i (Z i ω)) = Y ω
  rw [h3, hΦi.extend_apply]

theorem sub_lane {I : AnnularCut} (hI : 0 < I.modulus) {A : Curve} {second : Bool} {K : Set Sph} : K ⊆ lane I A second ↔
    K ⊆ closure (pt '' I.gap A second) ∩ insert pole (pt '' {z : ℂ | 0 ≤ z.re}) ∧ Disjoint K (insert pole (pt '' {z : ℂ | I.modulus ≤ z.re})) := by
  constructor
  · intro h
    have h1 : ∀ x ∈ K, ∃ w : ℂ, x = pt w ∧ 0 ≤ w.re ∧ w.re < I.modulus := fun x hx => by
      rcases (h hx).2 with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · exact ⟨w, rfl, hw.1.le, hw.2⟩
      · have hw' : w.re = 0 := hw
        exact ⟨w, rfl, hw'.ge, by rw [hw']; exact hI⟩
    refine ⟨fun x hx => ⟨(h hx).1, ?_⟩, Set.disjoint_left.2 fun x hx hx' => ?_⟩
    · obtain ⟨w, rfl, h2, -⟩ := h1 x hx
      exact Or.inr ⟨w, h2, rfl⟩
    · obtain ⟨w, rfl, -, h2⟩ := h1 x hx
      rcases hx' with h3 | ⟨v, hv, h3⟩
      · exact OnePoint.coe_ne_infty w h3
      · rw [OnePoint.coe_injective h3] at hv
        exact absurd h2 (not_lt.2 hv)
  · rintro ⟨h1, h2⟩ x hx
    refine ⟨(h1 hx).1, ?_⟩
    have h3 := Set.disjoint_left.1 h2 hx
    rcases (h1 hx).2 with h4 | ⟨w, hw, rfl⟩
    · exact absurd (Or.inl h4) h3
    · have h5 : w.re < I.modulus := by
        by_contra h6
        exact h3 (Or.inr ⟨w, not_lt.1 h6, rfl⟩)
      have hw' : 0 ≤ w.re := hw
      rcases hw'.eq_or_lt with h6 | h6
      · exact Or.inr ⟨w, h6.symm, rfl⟩
      · exact Or.inl ⟨w, ⟨h6, h5⟩, rfl⟩

/-- **The walks to a given end are a Borel set.** -/
theorem measurable_walks {I : AnnularCut} (hI : 0 < I.modulus) (A : Curve) (second : Bool) (x : Sph) :
    MeasurableSet {L : Curve | Walk I A second L ∧ L.finish = x} := by
  have h1 : IsClosed (closure (pt '' I.gap A second) ∩ insert pole (pt '' {z : ℂ | 0 ≤ z.re})) :=
    isClosed_closure.inter (N5_2Fin.isClosed_insert_pole (isClosed_le continuous_const Complex.continuous_re))
  have h2 : IsCompact (insert pole (pt '' {z : ℂ | I.modulus ≤ z.re})) :=
    (N5_2Fin.isClosed_insert_pole (isClosed_le continuous_const Complex.continuous_re)).isCompact
  have e : {L : Curve | Walk I A second L ∧ L.finish = x} = (({L : Curve | L.Simple} ∩ (fun L : Curve => L.start) ⁻¹' {I.start second}) ∩
      ({L : Curve | L.trace ⊆ closure (pt '' I.gap A second) ∩ insert pole (pt '' {z : ℂ | 0 ≤ z.re})} ∩
        {L : Curve | Disjoint L.trace (insert pole (pt '' {z : ℂ | I.modulus ≤ z.re}))})) ∩ (fun L : Curve => L.finish) ⁻¹' {x} := by
    ext L
    simp only [Walk, sub_lane hI, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    tauto
  rw [e]
  exact ((N4_5I.measurableSet_simple.inter (N1_1.measurable_start (measurableSet_singleton _))).inter
    ((measurable_trace h1).inter (N4_1.measurableSet_disjoint_trace h2))).inter (N1_1.measurable_finish (measurableSet_singleton _))

end IGBlueprint.Lib.N79_1RulMov
