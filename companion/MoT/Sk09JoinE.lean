import MoT.Sk09JoinB
import MoT.Sk09JoinA
import MoT.S09B2AB
import MoT.S09D2G
import MoT.S09F

/-!
# Section 9, the join, part E: 9g, Theorem 9.1 for `w < k/2`

`n9g` is proved from `S09D2.observed_pin` (observed pin), `S09F.circle_lists` (unit circle pin), `S09F.gap_reads` (the lists are Borel), `S09B2A.lists_determine_chain`, `S09B2B.beads_good` (lists determine the chain) and
the uniform shift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist le_tvDist le_tvDist')
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09

open Anc Anc6 Anc7 Anc8

theorem shift_zero' {U : Window} (h : Fld U) : shift h 0 = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  simp only [S03F1.shift_eval]; ring

theorem tendsto_apply {X : Type} [MeasurableSpace X] {μ : ℝ → Measure X} {ν : Measure X} [IsFiniteMeasure ν]
    (h : Tendsto (fun b => tvDist (μ b) ν) atTop (𝓝 0)) {S : Set X} (hS : MeasurableSet S) :
    Tendsto (fun b => μ b S) atTop (𝓝 (ν S)) := by
  have lo : Tendsto (fun b => ν S - tvDist (μ b) ν) atTop (𝓝 (ν S)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := ν S)) h (Or.inl (measure_ne_top ν S))
  have hi : Tendsto (fun b => ν S + tvDist (μ b) ν) atTop (𝓝 (ν S)) := by simpa using (tendsto_const_nhds (x := ν S)).add h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun b => tsub_le_iff_left.2 (by rw [add_comm]; exact tsub_le_iff_left.1 (le_tvDist' hS)))
    fun b => tsub_le_iff_left.1 (le_tvDist hS)

/-- The cutoff number `n`. -/
def cutoff (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

/-- **The joint lists of the cut cone and of the wedge have the same law**, for finitely many cutoffs. -/
theorem lists_eq {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (n : ℕ) :
    (coneRay γ w).map (fun p (i : Fin n) => slitBig γ (cutoff i) p.2 p.1) =
      (thinRaw γ w).map fun r (i : Fin n) => rawBig γ (cutoff i) r := by
  have := prob_wpLaw hγ hw
  have hP : IsProbabilityMeasure (circleRay γ w) := by unfold circleRay; infer_instance
  have hP' : IsProbabilityMeasure (coneRay γ w) := by unfold coneRay; infer_instance
  have hT : IsProbabilityMeasure (thinRaw γ w) := by unfold thinRaw; infer_instance
  have E := inwardPair_circleRay hγ hw
  obtain ⟨c, hc, h1⟩ := MoT.S09D2.observed_pin hγ hw hw' E
  choose F hF hread using fun i : Fin n => ((MoT.S09F.gap_reads hγ hw hw').1 E).read (cutoff i) (cutoff_pos i)
  have hread' := ae_all_iff.2 hread
  have hsh : Measurable fun q : (PlaneField × PlaneRay) × ℝ => (q.1.2, shift q.1.1 q.2) :=
    (measurable_snd.comp measurable_fst).prodMk
      (Lib.N25_2.measurable_shiftMap.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hV : Measurable fun (q : (PlaneField × PlaneRay) × ℝ) (i : Fin n) => F i (q.1.2, shift q.1.1 q.2) :=
    measurable_pi_iff.2 fun i => (hF i).comp hsh
  have a1 := h1 n (fun i => cutoff i) fun i => cutoff_pos i
  have a2 := (MoT.S09F.circle_lists hγ hw hw').1 n (fun i => cutoff i) fun i => cutoff_pos i
  refine Measure.ext fun S hS => ?_
  have rd : ∀ s : PlaneField × PlaneRay → ℝ, AEMeasurable s (circleRay γ w) →
      (circleRay γ w).map (fun p (i : Fin n) => slitBig γ (cutoff i) p.2 (shift p.1 (s p))) S =
        ∫⁻ p, S.indicator (fun _ => 1) (fun i : Fin n => F i (p.2, shift p.1 (s p))) ∂circleRay γ w := by
    intro s hs
    have hm : AEMeasurable (fun (p : PlaneField × PlaneRay) (i : Fin n) => F i (p.2, shift p.1 (s p))) (circleRay γ w) :=
      hV.comp_aemeasurable (aemeasurable_id.prodMk hs)
    have e : (fun (p : PlaneField × PlaneRay) (i : Fin n) => slitBig γ (cutoff i) p.2 (shift p.1 (s p))) =ᵐ[circleRay γ w]
        fun p i => F i (p.2, shift p.1 (s p)) := by
      filter_upwards [hread'] with p hp
      exact funext fun i => hp i (s p)
    rw [Measure.map_congr e, ← lintegral_indicator_one hS, lintegral_map' (measurable_one.indicator hS).aemeasurable hm]
    rfl
  refine (soft (P := circleRay γ w) (g := fun q => S.indicator (fun _ => 1) fun i : Fin n => F i (q.1.2, shift q.1.1 q.2))
    ((measurable_const.indicator hS).comp hV) (fun q => ?_) hc ?_ ?_).symm
  · by_cases hq : (fun i : Fin n => F i (q.1.2, shift q.1.1 q.2)) ∈ S <;> simp [hq]
  · exact (tendsto_apply a1 hS).congr fun b => rd (fun p => c p - b) (hc.sub_const b)
  · exact (tendsto_apply a2 hS).congr fun b => rd (fun _ => -b) aemeasurable_const

/-- All lists together. -/
theorem all_lists_eq {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    AEMeasurable (fun (p : PlaneField × PlaneRay) (n : ℕ) => slitBig γ (cutoff n) p.2 p.1) (coneRay γ w) ∧
    AEMeasurable (fun r (n : ℕ) => rawBig γ (cutoff n) r) (thinRaw γ w) ∧
    (coneRay γ w).map (fun p (n : ℕ) => slitBig γ (cutoff n) p.2 p.1) = (thinRaw γ w).map fun r (n : ℕ) => rawBig γ (cutoff n) r := by
  have := prob_wpLaw hγ hw
  have hP' : IsProbabilityMeasure (coneRay γ w) := by unfold coneRay; infer_instance
  have hT : IsProbabilityMeasure (thinRaw γ w) := by unfold thinRaw; infer_instance
  have m1 : AEMeasurable (fun (p : PlaneField × PlaneRay) (n : ℕ) => slitBig γ (cutoff n) p.2 p.1) (coneRay γ w) := by
    refine aemeasurable_pi_iff.2 fun n => ?_
    obtain ⟨F, hF, hread⟩ := (MoT.S09F.gap_reads hγ hw hw').2.read (cutoff n) (cutoff_pos n)
    refine (hF.comp (measurable_snd.prodMk measurable_fst)).aemeasurable.congr ?_
    filter_upwards [hread] with p hp
    have := hp 0
    simp only [shift_zero'] at this
    exact this.symm
  have m2 : AEMeasurable (fun r (n : ℕ) => rawBig γ (cutoff n) r) (thinRaw γ w) :=
    aemeasurable_pi_iff.2 fun n => (MoT.S09B2B.beads_good hγ hw hw').2 (cutoff n) (cutoff_pos n)
  refine ⟨m1, m2, ?_⟩
  refine IsProjectiveLimit.unique (P := fun I : Finset ℕ =>
    ((thinRaw γ w).map fun r (n : ℕ) => rawBig γ (cutoff n) r).map I.restrict) (fun I => ?_) fun I => rfl
  obtain ⟨n, hn⟩ := I.exists_nat_subset_range
  let pr : (Fin n → ℕ → Option HField) → (I → ℕ → Option HField) := fun y i => y ⟨i, Finset.mem_range.1 (hn i.2)⟩
  have hpr : Measurable pr := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have q1 : AEMeasurable (fun (p : PlaneField × PlaneRay) (i : Fin n) => slitBig γ (cutoff i) p.2 p.1) (coneRay γ w) :=
    aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.1 m1 i
  have q2 : AEMeasurable (fun r (i : Fin n) => rawBig γ (cutoff i) r) (thinRaw γ w) :=
    aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.1 m2 i
  have hr : Measurable (I.restrict : (ℕ → ℕ → Option HField) → _) := Finset.measurable_restrict I
  have e := congrArg (Measure.map pr) (lists_eq hγ hw hw' n)
  rw [AEMeasurable.map_map_of_aemeasurable hpr.aemeasurable q1, AEMeasurable.map_map_of_aemeasurable hpr.aemeasurable q2] at e
  rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable m1]
  exact e.trans (AEMeasurable.map_map_of_aemeasurable hr.aemeasurable m2).symm

/-- A labelled collection lists its own entries. -/
theorem lists_self (γ : ℝ) (r : RawChain HField) :
    Lists (Entry.before (r := r)) (fun i => Bead.of γ (Entry.field i)) (r.map (Bead.of γ)) := by
  have hs : ∀ n, ((r.map (Bead.of γ)) n).isSome ↔ (r n).isSome := fun n => by simp [RawChain.map]
  have hl : ∀ (n : ℕ) (h : ((r.map (Bead.of γ)) n).isSome), (((r.map (Bead.of γ)) n).get h) = (lab r n, Bead.of γ (fieldAt r n)) := by
    intro n h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hs n).1 h)
    simp [RawChain.map, lab, fieldAt, hx]
  refine ⟨Equiv.subtypeEquivRight hs, fun n => ?_, fun n m => ?_⟩
  · rw [hl]; rfl
  · rw [hl, hl]; rfl

/-- **9g, Theorem 9.1 for `w < k/2`** (`12-inward.tex` lines 164 to 173): the components of the slit plane cut from the cone of weight `w`, ordered
from `0` to `∞`, are a thin wedge of weight `w`. The form is that of Corollary 8.2. -/
theorem n9g {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ C : PlaneField × PlaneRay → Chain (Bead γ), HasLawOn (coneRay γ w) C (wedge γ w) ∧
      ∀ᵐ p ∂coneRay γ w, (∀ g : SlitGap p.2, ∃ f, g.IsField γ p.1 f) ∧
        ∀ f : SlitGap p.2 → HField, (∀ g : SlitGap p.2, g.IsField γ p.1 (f g)) →
          IsChainOf SlitGap.before (fun g => Bead.of γ (f g)) (C p) := by
  obtain ⟨Ψ, hΨ, hch⟩ := MoT.S09B2A.lists_determine_chain γ
  obtain ⟨m1, m2, e⟩ := all_lists_eq hγ hw hw'
  refine ⟨fun p => Ψ fun n => slitBig γ (cutoff n) p.2 p.1, ⟨hΨ.comp_aemeasurable m1, ?_⟩, ?_⟩
  · have e1 := congrArg (Measure.map Ψ) e
    rw [AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable m1, AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable m2] at e1
    refine e1.trans ?_
    unfold wedge rawWedge
    rw [ite_eq_right (not_le.2 hw')]
    refine Measure.map_congr ?_
    filter_upwards [(MoT.S09B2B.beads_good hγ hw hw').1] with r hr
    exact (hch _ _ _ hr).2 _ (lists_self γ r)
  · filter_upwards [(MoT.S09F.circle_lists hγ hw hw').2, (MoT.S09F.gap_reads hγ hw hw').2.chart] with p hp hc
    refine ⟨fun g => ⟨_, (hc g).1⟩, fun f hf => ?_⟩
    have : (fun g => Bead.of γ (f g)) = fun g : SlitGap p.2 => Bead.of γ (gapField γ p.1 g) := funext fun g => (hc g).2 _ (hf g)
    rw [this]
    exact hch _ _ _ hp

end MoT.Sk09
