import IGBlueprint.Lib.N47_2FinLawDefs
import IGBlueprint.Lib.N47_2FinWal
import IGBlueprint.Lib.N47_2FinBanIsl
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N47_2FinFil
import IGBlueprint.Lib.N9_4FinCnjF

/-!
# Node 47.2, step `LawStep`: from the tip to the disc, statement and measurability

`OutStep`: if the law of the field at the tip is good, the cells in the disc have the graph laws. Then the measurability of the event of an
inner tip, of the observed data, of the walks for fixed step data, and the walks as a function of the banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

/-- Two samples with the same slit and the same walks. -/
structure Near (d : Candidate) (K : ℝ) (w : Word) (g₀ g : HField) : Prop where
  av : d.available K w g
  f : (d.slit K w g).state.chart = (d.slit K w g₀).state.chart
  q : (d.slit K w g).state.past = (d.slit K w g₀).state.past
  wd : (d.slit K w g).state.w = (d.slit K w g₀).state.w
  l : (d.slit K w g).state.last = (d.slit K w g₀).state.last
  z : d.walks K w g = d.walks K w g₀

/-- **From the tip to the disc** (deterministic, for the samples with the almost sure property `p`). -/
def OutStep : Prop := Open42_2 → ∀ (K : ℝ) (w : Word) (u : ℂ) (d : Candidate), 4 < K → w.branching K → u ∈ H → d.valid K w →
  ∃ p : HField → Prop, (∀ᵐ g ∂w.field K, p g) ∧ ∀ g₀, d.available K w g₀ → p g₀ →
    ∀ ν : Measure HField, IsProbabilityMeasure ν → (∀ᵐ g ∂ν, p g ∧ Near d K w g₀ g) →
      AEMeasurable (fun g => (d.slit K w g).state.h) ν →
      GoodAt K ((d.slit K w g₀).state.w, (d.slit K w g₀).state.last) (d.walks K w g₀ .left) (d.walks K w g₀ .right)
        (ν.map fun g => (d.slit K w g).state.h) →
      N47_2Fin.componentGraphs K w u (d.banks K w u g₀) (N47_2Fin.cut d K w u) ν

/-! ### The event of an inner tip -/

theorem meas_last {α : Type} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) :
    MeasurableSet {l : List α | ∃ e, l.getLast? = some e ∧ e ∈ A} := by
  have h1 : ∀ i : ℕ, Measurable fun l : List α => l[i]? := fun i => (measurable_pi_apply i).comp (comap_measurable _)
  have h2 : MeasurableSet (some '' A) := MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)
  have h3 : MeasurableSet ({none} : Set (Option α)) := MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have h4 : {l : List α | ∃ e, l.getLast? = some e ∧ e ∈ A} = ⋃ n : ℕ, (fun l : List α => l[n]?) ⁻¹' (some '' A) ∩
      (fun l : List α => l[n + 1]?) ⁻¹' {none} := by
    ext l
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨e, he, hA⟩
      rw [List.getLast?_eq_getElem?] at he
      have hl : l ≠ [] := by rintro rfl; simp at he
      have hl' : 0 < l.length := List.length_pos_iff.2 hl
      exact ⟨l.length - 1, ⟨e, hA, he.symm⟩, List.getElem?_eq_none (by omega)⟩
    · rintro ⟨n, ⟨e, hA, he⟩, h5⟩
      refine ⟨e, ?_, hA⟩
      rw [List.getLast?_eq_getElem?]
      have h6 := List.getElem?_eq_none_iff.1 h5
      have h7 : n < l.length := by
        by_contra hn
        rw [List.getElem?_eq_none (not_lt.1 hn)] at he
        exact Option.some_ne_none _ he
      rw [show l.length - 1 = n by omega]; exact he.symm
  rw [h4]
  exact MeasurableSet.iUnion fun n => (h1 n h2).inter (h1 (n + 1) h3)

/-- The event of an inner tip, in terms of the end and of the log. -/
def tipSet : Set (Sph × WordLog) :=
  {x | x.1 ∈ half ∧ ∃ e, x.2.getLast? = some e ∧ e ∈ {e : WordEvent | 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false}}

theorem meas_tipSet : MeasurableSet tipSet := by
  have h1 : Measurable fun e : WordEvent => (e.θ, e.active, e.direction, e.duration, e.naturalEnd, e.used) := comap_measurable _
  have h0 : MeasurableSet {o : Option Stage | o.isSome} := by
    have : {o : Option Stage | o.isSome} = {none}ᶜ := by
      ext o; cases o <;> simp
    rw [this]
    exact (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)).compl
  have h2 : MeasurableSet {e : WordEvent | 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false} :=
    (measurableSet_lt measurable_const (h1.snd.snd.snd.fst)).inter ((h1.snd.fst h0).inter
      (h1.snd.snd.snd.snd.fst (measurableSet_singleton false)))
  exact (measurable_fst N1_2.isRegion_half.1.measurableSet).inter (measurable_snd (meas_last h2))

theorem mem_tipSet {c : Outward} : (c.state.past.finish, c.log) ∈ tipSet ↔ c.insideTip := Iff.rfl

/-! ### The walks for fixed step data -/

theorem aem_wk {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (ha : b.permits k tipPlan) (s : Side) :
    AEMeasurable (Wal.wk k b s) b.law := by
  have := N42_1Fin.prob_law hk hb
  have hv := side_valid s
  have ha' := permits_mono ha (side_sub s)
  obtain ⟨C, m1, m2, e, Φ, γ, h⟩ := N42_1Fin.inv_all hk hb hv ha' (N42_1Fin.bound b [foreverTurn s.θ s])
  refine h.mo.past.congr ?_
  filter_upwards [N42_1Fin.ae_path hk hb hv ha'] with ω h1
  show _ = (Outward.result k b [foreverTurn s.θ s] ω).state.past
  rw [N42_1Fin.result_eq hk hv.2.2 h1]

theorem aem_wks {K : ℝ} (hK : 4 < K) {b : Steps} (hb : b.valid) (ha : b.permits (dual K) tipPlan) : AEMeasurable (wks K b) b.law :=
  (aem_wk (dual_flowing hK) hb ha .left).prodMk (aem_wk (dual_flowing hK) hb ha .right)

/-! ### The walks as a function of the banks -/

/-- **A curve is read back from its image** under a map which is injective on a set around it. -/
theorem map_back {f : SphereMap} {S : Set Sph} {X : Curve} (hc : ContinuousOn f X.trace) (hi : InjOn f S) (hX : X.trace ⊆ S) :
    (X.map f).map (InverseOn f S) = X := by
  have hK : IsCompact X.trace := (N9_8.isClosed_trace X).isCompact
  have hL : IsCompact (f '' X.trace) := hK.image_of_continuousOn hc
  have h1 : EqOn (InverseOn f S) (InverseOn f X.trace) (f '' X.trace) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [N6_4Fin.inverseOn_eq hi (hX hp), N6_4Fin.inverseOn_eq (hi.mono hX) hp]
  have hg : ContinuousOn (InverseOn f S) (f '' X.trace) := (N14_1.continuousOn_inverseOn hK hc (hi.mono hX)).congr h1
  rw [N17_2Chart.map_map hK hL subset_rfl hc (mapsTo_image _ _) hg]
  refine (N17_2Chart.map_congr subset_rfl fun p hp => ?_).trans (N1_1.map_id X)
  exact N6_4Fin.inverseOn_eq hi (hX hp)

end IGBlueprint.Lib.N47_2FinLaw
