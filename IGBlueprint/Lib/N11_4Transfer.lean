import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.N17_2Comp

/-!
# Node 11.4: a partition of the alternative chord carried to the chart of another chord

In the departure and the arrival comparison the two partitions have the same physical gate and the
same physical common part. So the gates and their rectangles are built once, in the chart of the
alternative chord, which depends on the recorded data only. For one chord `d` of the fibre it
remains to give the change of charts `φ` on the closure of the common part and on the gates
(`Fit`). Then `⟨d, φ ∘ core, φ ∘ gate⟩` is a partition with the same bounds (`pull_validW`), and the
pair is a comparison (`pair_validW`). Nothing here is analytic: the derivative bound of the gate
condition only sees the physical map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4

variable {n : ℕ}

private theorem pt_value_fit {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => rfl

/-- The closure of the common part together with the closed gates. -/
def fitDom (Q : Partition n) : Set Sph := closure Q.common ∪ ⋃ i, Q.gate i '' withRails

/-- The common part together with the open gates. -/
def fitInt (Q : Partition n) : Set Sph := Q.common ∪ ⋃ i, Q.gate i '' rect

/-- The partition of the chart of `d` obtained from `Q` by the change of charts `φ`. -/
def pull (d : ChordData) (Q : Partition n) (φ : SphereMap) : Partition n :=
  ⟨d, φ ∘ Q.core, fun i => φ ∘ Q.gate i⟩

/-- `φ` is the change from the chart of the alternative chord `Q.d` to the chart of `d`. -/
structure Fit (d : ChordData) (Q : Partition n) (φ : SphereMap) : Prop where
  agree : EqOn (d.f ∘ φ) Q.d.f (fitDom Q)
  cont : ContinuousOn φ (fitDom Q)
  inj : InjOn φ (fitDom Q)
  maps : MapsTo φ (fitInt Q) half
  diff : ∀ z, pt z ∈ fitInt Q → DifferentiableAt ℂ (localCoord φ) z
  boundary : ∀ w ∈ closure Q.common, w ∉ half → φ w ∉ half
  zero : φ (pt 0) = pt 0
  rail : ∀ i, ∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray,
    φ (Q.gate i z) = realPt x ∧ x ∉ d.w.marks
  reading : ∀ w ∈ closure Q.common, w ∉ half → d.sameReading Q.d (φ w) w
  railReading : ∀ i, ∀ z ∈ withRails \ rect,
    d.sameReading Q.d (φ (Q.gate i z)) (Q.gate i z)
  pole : (pole ∈ closure Q.common ∧ φ pole = pole) ∨
    ∃ i, Q.inCap i pole ∧ (pull d Q φ).inCap i pole

theorem rect_subset_withRails : rect ⊆ withRails := fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2⟩

theorem transverse_subset_withRails : transverse ⊆ withRails := fun _ h => h.1

theorem isCompact_transverse : IsCompact transverse := by
  have e : transverse = (fun t : ℝ => (t : ℂ) * I) '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨z.im, h2, by apply Complex.ext <;> simp [h3]⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨by norm_num, by simpa using ht⟩, by simp⟩
  rw [e]
  exact isCompact_Icc.image (by fun_prop)

theorem pull_common (d : ChordData) (Q : Partition n) (φ : SphereMap) :
    (pull d Q φ).common = φ '' Q.common := image_comp φ Q.core half

theorem pull_wall (d : ChordData) (Q : Partition n) (φ : SphereMap) :
    (pull d Q φ).wall = φ '' Q.wall := by
  show (⋃ i, (φ ∘ Q.gate i) '' transverse) = φ '' ⋃ i, Q.gate i '' transverse
  rw [image_iUnion]
  exact iUnion_congr fun i => image_comp φ (Q.gate i) transverse

variable {d : ChordData} {Q : Partition n} {φ : SphereMap} {N : ℕ} {B δ : ℝ}

theorem wall_subset_fitDom (Q : Partition n) : Q.wall ⊆ fitDom Q :=
  (iUnion_mono fun _ => image_mono transverse_subset_withRails).trans subset_union_right

theorem common_subset_fitDom (Q : Partition n) : Q.common ⊆ fitDom Q :=
  subset_closure.trans subset_union_left

theorem gate_mem_fitDom (Q : Partition n) (i : Fin n) : MapsTo (Q.gate i) withRails (fitDom Q) :=
  fun z hz => Or.inr (mem_iUnion.2 ⟨i, z, hz, rfl⟩)

theorem common_subset_half (hQ : Partition.validW Q N B δ) : Q.common ⊆ half := by
  obtain ⟨-, -, -, -, -, ⟨z, -, e⟩, -⟩ := hQ
  rw [e]
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem common_disjoint_wall (hQ : Partition.validW Q N B δ) : Disjoint Q.common Q.wall := by
  obtain ⟨-, -, -, -, -, ⟨z, -, e⟩, -⟩ := hQ
  refine disjoint_left.2 fun x hx => ?_
  rw [e] at hx
  exact (connectedComponentIn_subset _ _ hx).2

/-- The core maps `closure half` into the closure of the common part. -/
theorem core_mapsTo_closure (hQ : Partition.validW Q N B δ) :
    MapsTo Q.core (closure half) (closure Q.common) := by
  obtain ⟨-, -, -, -, h, -, -⟩ := hQ
  exact fun z hz => h.1.1.2.image_closure ⟨z, hz, rfl⟩

/-- A point of the closure of the common part which is in `half` and off the wall is in it. -/
theorem mem_common_of_closure (hQ : Partition.validW Q N B δ) {z : Sph} (hz : z ∈ closure Q.common)
    (h1 : z ∈ half) (h2 : z ∉ Q.wall) : z ∈ Q.common := by
  obtain ⟨-, -, -, -, -, ⟨z0, hz0, e⟩, -⟩ := hQ
  have hsub : Q.common ⊆ half \ Q.wall := e ▸ connectedComponentIn_subset _ _
  have hz0c : z0 ∈ Q.common := e ▸ mem_connectedComponentIn hz0
  have hpre : IsPreconnected (insert z Q.common) :=
    (e ▸ isPreconnected_connectedComponentIn : IsPreconnected Q.common).subset_closure
      (subset_insert _ _) (insert_subset hz subset_closure)
  have h := hpre.subset_connectedComponentIn (F := half \ Q.wall)
    (mem_insert_of_mem _ hz0c) (insert_subset ⟨h1, h2⟩ hsub)
  rw [e]
  exact h (mem_insert _ _)

/-- The carried core is a holomorphic injective map, so its image is open. -/
theorem isOpen_image_common (hQ : Partition.validW Q N B δ) (F : Fit d Q φ) : IsOpen (φ '' Q.common) := by
  have hch : StripChart Q.core Q.common (pt 0) (Q.core pole) := hQ.2.2.2.2.1
  have hbij := hch.1.1.1.2.2.1
  have hc : ∀ z : ℂ, z ∈ QuantumZipper.H → Q.core (pt z) ∈ Q.common := fun z hz =>
    hbij.mapsTo (mem_image_of_mem pt hz)
  have hcp : ∀ z : ℂ, z ∈ QuantumZipper.H → Q.core (pt z) ≠ pole := fun z hz h =>
    N17_2Comp.pole_not_mem_half (common_subset_half hQ (h ▸ hc z hz))
  have hfp : ∀ z : ℂ, z ∈ QuantumZipper.H → φ (Q.core (pt z)) ≠ pole := fun z hz h =>
    N17_2Comp.pole_not_mem_half (h ▸ F.maps (Or.inl (hc z hz)))
  set g : ℂ → ℂ := fun z => value (φ (Q.core (pt z))) with hg
  have hgd : DifferentiableOn ℂ g QuantumZipper.H := by
    intro z hz
    have h1 : DifferentiableAt ℂ (localCoord Q.core) z :=
      hch.1.1.1.2.2.2.2 z (mem_image_of_mem pt hz) (hcp z hz)
    have e1 : pt (localCoord Q.core z) = Q.core (pt z) := pt_value_fit (hcp z hz)
    have h2 : DifferentiableAt ℂ (localCoord φ) (localCoord Q.core z) :=
      F.diff _ (e1 ▸ Or.inl (hc z hz))
    have h3 := h2.comp z h1
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with y hy
    show value (φ (Q.core (pt y))) = value (φ (pt (value (Q.core (pt y)))))
    rw [pt_value_fit (hcp y hy)]
  have hopen : IsOpen (g '' QuantumZipper.H) := by
    have hpre : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
    rcases (hgd.analyticOnNhd N1_1.isOpen_H).is_constant_or_isOpen hpre with ⟨w, hw⟩ | ho
    · exfalso
      have h1 : (I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < I.im; simp
      have h2 : (2 * I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < (2 * I).im; simp
      have e : g I = g (2 * I) := (hw _ h1).trans (hw _ h2).symm
      have e' : φ (Q.core (pt I)) = φ (Q.core (pt (2 * I))) := by
        rw [← pt_value_fit (hfp _ h1), ← pt_value_fit (hfp _ h2)]
        exact congrArg pt e
      have e'' := F.inj (common_subset_fitDom Q (hc _ h1)) (common_subset_fitDom Q (hc _ h2)) e'
      have e3 := hch.2 (subset_closure (mem_image_of_mem pt h1))
        (subset_closure (mem_image_of_mem pt h2)) e''
      have e4 : (I : ℂ) = 2 * I := OnePoint.coe_injective e3
      have := congrArg Complex.im e4
      norm_num at this
    · exact ho _ subset_rfl N1_1.isOpen_H
  have e : φ '' Q.common = pt '' (g '' QuantumZipper.H) := by
    rw [← hbij.image_eq]
    show φ '' (Q.core '' (pt '' QuantumZipper.H)) = _
    rw [image_image, image_image, image_image]
    exact image_congr fun z hz => (pt_value_fit (hfp z hz)).symm
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen

/-- **The carried common part is a component of the complement of the carried wall.** -/
theorem isComp_pull (hQ : Partition.validW Q N B δ) (F : Fit d Q φ) :
    IsComp (half \ (pull d Q φ).wall) (pull d Q φ).common := by
  have hQ' := hQ
  obtain ⟨-, -, -, -, -, ⟨z0, hz0, e⟩, -⟩ := hQ'
  have hz0c : z0 ∈ Q.common := e ▸ mem_connectedComponentIn hz0
  rw [pull_wall, pull_common]
  set U := φ '' Q.common with hU
  have hUsub : U ⊆ half \ φ '' Q.wall := by
    rintro - ⟨w, hw, rfl⟩
    refine ⟨F.maps (Or.inl hw), ?_⟩
    rintro ⟨t, ht, et⟩
    have := F.inj (wall_subset_fitDom Q ht) (common_subset_fitDom Q hw) et
    exact (common_disjoint_wall hQ).le_bot ⟨hw, this ▸ ht⟩
  have hUpre : IsPreconnected U :=
    (e ▸ isPreconnected_connectedComponentIn : IsPreconnected Q.common).image _
      (F.cont.mono (common_subset_fitDom Q))
  have hcl : closure U ⊆ φ '' closure Q.common := by
    have hK : IsCompact (φ '' closure Q.common) :=
      isClosed_closure.isCompact.image_of_continuousOn (F.cont.mono subset_union_left)
    exact closure_minimal (image_mono subset_closure) hK.isClosed
  have h0 : φ z0 ∈ U := mem_image_of_mem _ hz0c
  refine ⟨φ z0, hUsub h0, Subset.antisymm
    (hUpre.subset_connectedComponentIn h0 hUsub) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_image_common hQ F) (isClosed_closure (s := U)).isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) ?_
    ⟨φ z0, mem_connectedComponentIn (hUsub h0), h0⟩
  intro w hw
  obtain ⟨hwh, hww⟩ := connectedComponentIn_subset _ _ hw
  by_cases hc : w ∈ closure U
  · obtain ⟨z, hz, rfl⟩ := hcl hc
    have hzh : z ∈ half := by
      by_contra h
      exact F.boundary z hz h hwh
    have hzw : z ∉ Q.wall := fun h => hww (mem_image_of_mem _ h)
    exact Or.inl (mem_image_of_mem _ (mem_common_of_closure hQ hz hzh hzw))
  · exact Or.inr hc

/-- The gate condition only sees the physical map. -/
theorem clearW_pull (hQ : Partition.validW Q N B δ) (F : Fit d Q φ) (hδ : 0 < δ) (i : Fin n) :
    clearW ((pull d Q φ).gate i) d δ := by
  obtain ⟨hc, hi, hm, -, a, ha, hdf, hbd⟩ := hQ.2.2.1 i
  have ha0 : 0 < a := lt_of_lt_of_le (lt_min hδ one_pos) ha.1
  have hgd := gate_mem_fitDom Q i
  have hrect : ∀ z ∈ {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1}, stretch a z ∈ rect := by
    intro z hz
    refine ⟨?_, hz.2⟩
    show |z.re / a| < 4
    rw [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0]
    exact hz.1
  have hS : IsOpen {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo (0 : ℝ) 1} :=
    (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
      (isOpen_Ioo.preimage continuous_im)
  refine ⟨F.cont.comp hc hgd, F.inj.comp hi hgd, ?_, F.rail i, a, ha, ?_, ?_⟩
  · exact fun z hz => F.maps (Or.inr (mem_iUnion.2 ⟨i, z, hz, rfl⟩))
  · intro z hz
    have h1 := (hdf z hz).differentiableAt (hS.mem_nhds hz)
    have hmem : Q.gate i (stretch a z) ∈ half := hm (hrect z hz)
    have hne : Q.gate i (stretch a z) ≠ pole := fun h =>
      N17_2Comp.pole_not_mem_half (h ▸ hmem)
    have e1 : pt ((value ∘ Q.gate i ∘ stretch a) z) = Q.gate i (stretch a z) :=
      pt_value_fit hne
    have h2 : DifferentiableAt ℂ (localCoord φ) ((value ∘ Q.gate i ∘ stretch a) z) :=
      F.diff _ (e1 ▸ Or.inr (mem_iUnion.2 ⟨i, _, hrect z hz, rfl⟩))
    refine ((h2.comp z h1).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hS.mem_nhds hz] with y hy
    have hy' : Q.gate i (stretch a y) ≠ pole := fun h =>
      N17_2Comp.pole_not_mem_half (h ▸ hm (hrect y hy))
    show value (φ (Q.gate i (stretch a y))) =
      value (φ (pt (value (Q.gate i (stretch a y)))))
    rw [pt_value_fit hy']
  · have hc0 : rCenter ∈ {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo (0 : ℝ) 1} := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [rCenter, ha0] <;> norm_num
    have e : (value ∘ d.f ∘ (pull d Q φ).gate i ∘ stretch a) =ᶠ[𝓝 rCenter]
        (value ∘ Q.d.f ∘ Q.gate i ∘ stretch a) := by
      filter_upwards [hS.mem_nhds hc0] with y hy
      have h := F.agree (hgd (rect_subset_withRails (hrect y hy)))
      exact congrArg value h
    show δ ≤ ‖deriv (value ∘ d.f ∘ (pull d Q φ).gate i ∘ stretch a) rCenter‖ /
      ‖(value ∘ d.f ∘ (pull d Q φ).gate i ∘ stretch a) rCenter‖
    rw [e.deriv_eq, e.eq_of_nhds]
    exact hbd

/-- **The carried partition is good, with the bounds of the alternative one.** -/
theorem pull_validW (hQ : Partition.validW Q N B δ) (F : Fit d Q φ) (hδ : 0 < δ) (hd : d.good)
    (hb : d.bounded N B) : Partition.validW (pull d Q φ) N B δ := by
  have hch : StripChart Q.core Q.common (pt 0) (Q.core pole) := hQ.2.2.2.2.1
  have hbij := hch.1.1.1.2.2.1
  have hcl := core_mapsTo_closure hQ
  have hcd : MapsTo Q.core (closure half) (fitDom Q) := fun z hz => Or.inl (hcl hz)
  have hcomp := isComp_pull hQ F
  have hpre : IsPreconnected (φ '' Q.common) := by
    obtain ⟨z, -, e⟩ := hQ.2.2.2.2.2.1
    exact (e ▸ isPreconnected_connectedComponentIn : IsPreconnected Q.common).image _
      (F.cont.mono (common_subset_fitDom Q))
  have hIH : (I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < I.im; simp
  refine ⟨hd, hb, fun i => clearW_pull hQ F hδ i, ?_, ?_, hcomp, ?_⟩
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro x ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    have e' := F.inj (gate_mem_fitDom Q j hz') (gate_mem_fitDom Q i hz) e
    exact (hQ.2.2.2.1 i j hij).le_bot ⟨⟨z, hz, rfl⟩, ⟨z', hz', e'⟩⟩
  · rw [pull_common]
    have h0 : (φ ∘ Q.core) (pt 0) = pt 0 := by
      have : Q.core (pt 0) = pt 0 := hch.1.2.1
      show φ (Q.core (pt 0)) = pt 0
      rw [this, F.zero]
    refine ⟨⟨⟨⟨⟨hch.1.1.1.1.1, hch.1.1.1.1.2⟩,
      ⟨isOpen_image_common hQ F, ?_, hpre⟩, ?_, ?_, ?_⟩, ?_⟩, h0, rfl⟩, ?_⟩
    · exact Nonempty.image _ ⟨_, hbij.mapsTo (mem_image_of_mem pt hIH)⟩
    · show BijOn (φ ∘ Q.core) half (φ '' Q.common)
      exact ((F.inj.mono (common_subset_fitDom Q)).bijOn_image).comp hbij
    · exact F.cont.comp hch.1.1.1.2.2.2.1 (fun z hz => hcd (subset_closure hz))
    · intro z hz hne
      have hw := hbij.mapsTo hz
      have hcp : Q.core (pt z) ≠ pole := fun h =>
        N17_2Comp.pole_not_mem_half (common_subset_half hQ (h ▸ hw))
      have h1 := hch.1.1.1.2.2.2.2 z hz hcp
      have e1 : pt (localCoord Q.core z) = Q.core (pt z) := pt_value_fit hcp
      have h2 : DifferentiableAt ℂ (localCoord φ) (localCoord Q.core z) :=
        F.diff _ (e1 ▸ Or.inl hw)
      refine (h2.comp z h1).congr_of_eventuallyEq ?_
      have ho : IsOpen {y : ℂ | pt y ∈ half} := by
        have e : {y : ℂ | pt y ∈ half} = QuantumZipper.H := by
          ext y
          exact ⟨fun ⟨u, hu, e⟩ => (OnePoint.coe_injective e) ▸ hu, fun h => mem_image_of_mem pt h⟩
        rw [e]
        exact N1_1.isOpen_H
      filter_upwards [ho.mem_nhds hz] with y hy
      have hy' : Q.core (pt y) ≠ pole := fun h =>
        N17_2Comp.pole_not_mem_half (common_subset_half hQ (h ▸ hbij.mapsTo hy))
      show value (φ (Q.core (pt y))) = value (φ (pt (value (Q.core (pt y)))))
      rw [pt_value_fit hy']
    · exact F.cont.comp hch.1.1.2 hcd
    · exact F.inj.comp hch.2 hcd
  · intro i z hz
    have h := hQ.2.2.2.2.2.2 i z hz
    rw [pull_common]
    show φ (Q.gate i z) ∈ φ '' Q.common ↔ z.re < 0
    rw [← h]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun hm => mem_image_of_mem _ hm⟩
    have := F.inj (common_subset_fitDom Q hw)
      (gate_mem_fitDom Q i (rect_subset_withRails hz)) e
    exact this ▸ hw

/-- The pair of the carried partition and the alternative one, with no stop. -/
def pair (d : ChordData) (Q : Partition n) (φ : SphereMap) : Comparison n :=
  ⟨fun t => cond t Q (pull d Q φ), ⟨∅, id⟩, ∅⟩

/-- **The pair is a comparison**, with equal places and equal readings on the rails. -/
theorem pair_validW (hQ : Partition.validW Q N B δ) (F : Fit d Q φ) (hδ : 0 < δ) (hd : d.good)
    (hb : d.bounded N B) : Comparison.validW (pair d Q φ) N B δ := by
  have hch : StripChart Q.core Q.common (pt 0) (Q.core pole) := hQ.2.2.2.2.1
  have hcl := core_mapsTo_closure hQ
  refine ⟨⟨by exact MeasurableSet.empty, measurable_id, fun c hc => hc.elim⟩,
    MeasurableSet.empty, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun z hz => F.agree (Or.inl (hcl hz)), ?_, ?_⟩
    · intro z hz hw
      have hwQ : Q.core z ∉ Q.wall := fun h => by
        apply hw
        show φ (Q.core z) ∈ (pull d Q φ).wall
        rw [pull_wall]
        exact mem_image_of_mem _ h
      refine F.reading _ (hcl hz.1) fun hh => hz.2 ?_
      have hm := mem_common_of_closure hQ (hcl hz.1) hh hwQ
      obtain ⟨u, hu, e⟩ := hch.1.1.1.2.2.1.surjOn hm
      exact (hch.2 (subset_closure hu) hz.1 e) ▸ hu
    · rcases F.pole with ⟨hp, hφ⟩ | ⟨i, h1, h2⟩
      · have hK : IsCompact (Q.core '' closure half) :=
          isClosed_closure.isCompact.image_of_continuousOn hch.1.1.2
        have hsub : closure Q.common ⊆ Q.core '' closure half := by
          refine closure_minimal ?_ hK.isClosed
          rw [← hch.1.1.1.2.2.1.image_eq]
          exact image_mono subset_closure
        obtain ⟨z, hz, e⟩ := hsub hp
        refine Or.inl ⟨z, hz, ?_, e⟩
        show φ (Q.core z) = pole
        rw [e, hφ]
      · exact Or.inr ⟨i, h2, h1⟩
  · intro t
    cases t
    · exact pull_validW hQ F hδ hd hb
    · exact hQ
  · exact fun i z hz => F.agree (gate_mem_fitDom Q i hz)
  · exact fun i z hz => F.railReading i z hz

end Lib.N11_4
end IGBlueprint
