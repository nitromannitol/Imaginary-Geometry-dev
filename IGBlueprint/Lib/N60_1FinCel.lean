import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N51_1FinTreLim
import IGBlueprint.Lib.N15_3Good
import IGBlueprint.Lib.N47_2FinBanFlo

/-!
# Node 60.1: the cell is measurable (`CellMeas`), and Fubini for its boundary

`q` is in the component of `u` off `B` iff a finite chain of rational balls from `u` to `q` in the half-plane misses `B`. A real point is on
the boundary of the cell iff rational points of the cell come arbitrarily close.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_3P (rball rUnion Joined chain_of_open)

theorem mem_comp_iff {B : Curve} {u q : ℂ} (hu : u ∈ H) : pt q ∈ B.atPoint u ↔
    ∃ s : Finset (ℚ × ℚ × ℚ), (IsPreconnected (rUnion s) ∧ rUnion s ⊆ H ∧ u ∈ rUnion s ∧ q ∈ rUnion s) ∧
      ∀ b ∈ s, Disjoint B.trace (pt '' rball b) := by
  have hho : IsOpen (half : Set Sph) := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H
  have hAo : IsOpen (half \ B.trace) := hho.sdiff (N9_8.isClosed_trace B)
  constructor
  · intro h
    have hun : pt u ∈ B.atPoint u := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
    set D : Set ℂ := pt ⁻¹' B.atPoint u with hD
    have hsub : B.atPoint u ⊆ half \ B.trace := connectedComponentIn_subset _ _
    have hDo : IsOpen D := hAo.connectedComponentIn.preimage OnePoint.continuous_coe
    have hDc : IsPreconnected D := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 ?_
      have e : (OnePoint.some '' D : Set Sph) = B.atPoint u := image_preimage_eq_of_subset (f := pt) fun v hv => by
        obtain ⟨z, -, e⟩ := (hsub hv).1; exact ⟨z, e⟩
      rw [e]; exact isPreconnected_connectedComponentIn
    obtain ⟨s, h1, h2, h3, h4⟩ := chain_of_open hDo hDc (a := u) (b := q) hun h
    refine ⟨s, ⟨h1, fun z hz => ?_, h3, h4⟩, fun b hb => disjoint_left.2 ?_⟩
    · obtain ⟨y, hy, e⟩ := (hsub (h2 hz)).1
      rwa [← OnePoint.coe_injective e]
    · rintro _ hp ⟨z, hz, rfl⟩
      exact (hsub (h2 (mem_biUnion hb hz))).2 hp
  · rintro ⟨s, ⟨h1, h2, h3, h4⟩, h5⟩
    refine (h1.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ h3) ?_ (mem_image_of_mem _ h4)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨z, h2 hz, rfl⟩, fun h => ?_⟩
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz
    exact disjoint_left.1 (h5 b hb) h ⟨z, hzb, rfl⟩

theorem measurableSet_comp {u q : ℂ} (hu : u ∈ H) : MeasurableSet {B : Curve | pt q ∈ B.atPoint u} := by
  simp only [mem_comp_iff hu]
  refine measurableSet_setOfPred.2 (Measurable.exists fun s => Measurable.and measurable_const ?_)
  refine Measurable.forall fun b => Measurable.imp measurable_const ?_
  exact measurableSet_setOfPred.1 (N15_3P.measurableSet_disjoint (N15_3P.isCompact_rball b))

theorem cellMeas : CellMeas := fun h35 _ _ hK hw _ hu _ _ =>
  ((N51_1Fin.Tre.Pth.past (N51_1Fin.Tre.pth_of h35 hK hw hu) hu).nullMeasurable (measurableSet_comp hu) :)

/-- **Fubini.** If every fixed real point outside a null set is almost surely off the closure of the cell, then almost surely the closure of
the cell meets the line in a null set. -/
theorem closure_null {P : Measure HField} [SFinite P] {C : HField → Region} (hC : ∀ g, IsOpen (C g)) (hCh : ∀ g, C g ⊆ half)
    (hm : ∀ q ∈ H, NullMeasurableSet {g | pt q ∈ C g} P) (h : ∀ᵐ x : ℝ, ∀ᵐ g ∂P, realPt x ∉ closure (C g)) :
    ∀ᵐ g ∂P, volume {x : ℝ | realPt x ∈ closure (C g)} = 0 := by
  let c : ℚ × ℚ → ℂ := fun q => ⟨q.1, q.2⟩
  have hex : ∀ q : ℚ × ℚ, ∃ A : Set HField, MeasurableSet A ∧ ∀ᵐ g ∂P, c q ∈ H → (g ∈ A ↔ pt (c q) ∈ C g) := fun q => by
    by_cases hq : c q ∈ H
    · obtain ⟨A, hA, hA'⟩ := hm _ hq
      exact ⟨A, hA, hA'.mono fun g hg _ => (Eq.to_iff hg).symm⟩
    · exact ⟨∅, MeasurableSet.empty, Eventually.of_forall fun g h => absurd h hq⟩
  choose A hA hA' using hex
  let p : ℝ → HField → Prop := fun x g => ∀ n : ℕ, ∃ q : ℚ × ℚ, c q ∈ H ∧ dist (c q) (x : ℂ) < 1/((n:ℝ)+1) ∧ g ∈ A q
  have hpm : MeasurableSet {y : ℝ × HField | ¬ p y.1 y.2} := by
    refine measurableSet_setOfPred.2 (Measurable.not (Measurable.forall fun n => Measurable.exists fun q => ?_))
    refine Measurable.and measurable_const (Measurable.and ?_ ?_)
    · refine measurableSet_setOfPred.1 (measurableSet_lt ?_ measurable_const)
      exact measurable_const.dist (Complex.measurable_ofReal.comp measurable_fst)
    · exact measurableSet_setOfPred.1 (measurable_snd (hA q))
  have hall : ∀ᵐ g ∂P, ∀ x : ℝ, p x g ↔ realPt x ∈ closure (C g) := by
    filter_upwards [ae_all_iff.2 hA'] with g hg x
    have hopen : IsOpen (pt ⁻¹' C g) := (hC g).preimage OnePoint.continuous_coe
    have e1 : realPt x ∈ closure (C g) ↔ (x : ℂ) ∈ closure (pt ⁻¹' C g) := by
      rw [← N47_2Fin.mem_closure_pt, image_preimage_eq_of_subset]
      · rfl
      · intro v hv; obtain ⟨z, -, e⟩ := hCh g hv; exact ⟨z, e⟩
    rw [e1, Metric.mem_closure_iff]
    constructor
    · intro hp ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, h1, h2, h3⟩ := hp n
      exact ⟨c q, (hg q h1).1 h3, by rw [dist_comm]; exact h2.trans hn⟩
    · intro hp n
      obtain ⟨z, hz, hd'⟩ := hp (1/((n:ℝ)+1)) (by positivity)
      have hO : IsOpen (pt ⁻¹' C g ∩ ball (x : ℂ) (1/((n:ℝ)+1))) := hopen.inter isOpen_ball
      obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ × ℚ, c q ∈ pt ⁻¹' C g ∩ ball (x : ℂ) (1/((n:ℝ)+1)) := by
        have hd : DenseRange c := by
          have h1 : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
          exact (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h1 Complex.equivRealProdCLM.symm.continuous
        exact hd.exists_mem_open hO ⟨z, hz, by rw [mem_ball, dist_comm]; exact hd'⟩
      have hqH : c q ∈ H := by
        obtain ⟨y, hy, e⟩ := hCh g hq1
        rwa [← OnePoint.coe_injective e]
      exact ⟨q, hqH, hq2, (hg q hqH).2 hq1⟩
  have h1 : ∀ᵐ x : ℝ, ∀ᵐ g ∂P, ¬ p x g := by
    filter_upwards [h] with x hx
    filter_upwards [hx, hall] with g hg1 hg2 h2
    exact hg1 ((hg2 x).1 h2)
  have h2 := (Measure.ae_ae_comm hpm).1 h1
  filter_upwards [h2, hall] with g hg1 hg2
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hg1)
  exact not_not.2 ((hg2 x).2 hx)

end IGBlueprint.Lib.N60_1Fin
