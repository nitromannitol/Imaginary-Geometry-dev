import W2S.StubRoot
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N53_2FinExp
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.SphereTopology

/-! Piece `FacesAreLenses` of `stub_lenses`: every bounded face of the stub is a lens of the first path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)

/-- The finite points of the exponential of a lifted line are those of the line, and the origin. -/
theorem stub_lift_trace {a : Passage} {A : Curve} (h : a.lifts A) :
    (∀ w : ℂ, pt w ∈ A.trace → w = 0 ∨ w ∈ Complex.exp '' range a.pos) ∧
      ∀ x : ℝ, pt (Complex.exp (a.pos x)) ∈ A.trace := by
  have hp := N77_5Second.pl h.1
  have htr := N29_5Fin.packed_trace hp
  have hsub : a.packedLine.trace ⊆ N53_2Fin.Pts := by
    rw [htr]
    rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩
    by_cases h0 : t ≤ 0
    · left; simp [N29_5Fin.lineArc, h0]
    by_cases h1 : 1 ≤ t
    · right; left; simp [N29_5Fin.lineArc, h0, h1]
    · right; right
      exact ⟨a.pos (lt t), by rw [N29_5Fin.lineArc_mid ⟨not_le.1 h0, not_le.1 h1⟩]⟩
  have hA : A.trace = expPacked '' a.packedLine.trace := by
    rw [← h.2]; exact N53_2Fin.exp_trace hsub
  constructor
  · intro w hw
    rw [hA, htr] at hw
    obtain ⟨_, ⟨_, ⟨t, _, rfl⟩, rfl⟩, e⟩ := hw
    by_cases h0 : t ≤ 0
    · have e1 : lineArc a.pos t = -1 := by simp [N29_5Fin.lineArc, h0]
      rw [e1, N42_4Fin.expPacked_neg] at e
      exact Or.inl (OnePoint.coe_injective e).symm
    by_cases h1 : 1 ≤ t
    · have e1 : lineArc a.pos t = 1 := by simp [N29_5Fin.lineArc, h0, h1]
      rw [e1, N42_4Fin.expPacked_one] at e
      exact absurd e.symm (OnePoint.coe_ne_infty w)
    · rw [N29_5Fin.lineArc_mid ⟨not_le.1 h0, not_le.1 h1⟩, N34_5FinPrj.expPacked_pk] at e
      exact Or.inr ⟨_, ⟨lt t, rfl⟩, OnePoint.coe_injective e⟩
  · intro x
    obtain ⟨t, ht, hx⟩ := N29_5Fin.exists_lt x
    rw [hA, htr]
    refine ⟨pt (pk (a.pos x)), ⟨pk (a.pos x), ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩, rfl⟩,
      N34_5FinPrj.expPacked_pk _⟩
    rw [N29_5Fin.lineArc_mid ht, hx]

/-- The stub lies on the curve, holds the origin, and the curve leaves it only outwards. -/
theorem stub_prefix {A : Curve} {s : ℝ} (hA : A ∈ properCurves) (hg : stubGeometry A) :
    (orderedPrefix A s).trace ⊆ A.trace ∧ pt 0 ∈ (orderedPrefix A s).trace ∧
      A.trace ⊆ (orderedPrefix A s).trace ∪ closedExterior (orderedPrefix A s) := by
  obtain ⟨t, ht⟩ := N77_5RayOuter.prefix_nonempty hg s
  have htr : (orderedPrefix A s).trace = A.run '' Icc 0 t := by
    have e : orderedPrefix A s = A.part 0 t := ht.2.symm
    rw [e]; exact N15_1Simple.trace_part A le_rfl ht.1.1 ht.1.2
  refine ⟨?_, ?_, ?_⟩
  · rw [htr]
    exact image_mono (Icc_subset_Icc le_rfl ht.1.2)
  · rw [htr]
    exact ⟨0, ⟨le_rfl, ht.1.1⟩, hA.1⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hc : (coordinateRay A).capTime A s ≤ t := csInf_le ⟨0, fun v hv => hv.1.1⟩ ht
    by_cases h : u ≤ (coordinateRay A).capTime A s
    · left
      rw [htr]
      exact ⟨u, ⟨hu.1, h.trans hc⟩, rfl⟩
    · right
      exact hg.2.2.1 s ⟨u, ⟨(not_le.1 h).le, hu.2⟩, rfl⟩

theorem facesAreLenses : FacesAreLenses := by
  intro s A hA ⟨B, hB⟩
  obtain ⟨hprop, hg, _, hlens⟩ := hA
  have hord := hB.2.1
  have hlift : (heldLift A).lifts A := hord.1
  obtain ⟨T, _, hlp⟩ := N77_5Second.triple_of hord
  obtain ⟨_, _, _, hbij, -⟩ := hlp
  obtain ⟨htr1, htr2⟩ := stub_lift_trace hlift
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
    ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  set a := heldLift A with ha
  set c := (heldLift A).translate 1 with hc
  -- the lens of a gap component has a first point of the list
  have hcomp : ∀ y ∈ a.gapRegion c, ∃ l : Lens, (l.incident a c ∧ l.scaled) ∧
      l.physical = Complex.exp '' connectedComponentIn (a.gapRegion c) y := by
    intro y hy
    obtain ⟨l, hl, e⟩ := hlens _ ⟨y, hy, rfl⟩
    exact ⟨l, hl, by rw [Lens.physical, e]⟩
  constructor
  · obtain ⟨x, _, hx⟩ := N77_5Second.exists_gap T (show (0 : ℝ) < 1 by norm_num)
    have hy : (relativeLift a B).pos x ∈ a.gapRegion c := hx
    obtain ⟨l, hl, e⟩ := hcomp _ hy
    have hopen : IsOpen l.physical := Complex.isOpenMap_exp _ l.dom.isOpen
    have hne : l.physical.Nonempty := by
      rw [e]; exact ⟨_, _, mem_connectedComponentIn hy, rfl⟩
    have hex : ∃ i, planeList i ∈ l.physical := hD.exists_mem_open hopen hne
    exact ⟨Nat.find hex, l, hl, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  · rintro m ⟨hm1, hm2, hm3⟩
    obtain ⟨hsub, h0, hext⟩ := stub_prefix (s := s) hprop hg
    set S := orderedPrefix A s with hS
    set z := planeList m with hz
    have hSc : IsClosed S.trace := (N4_1.isCompact_trace S).isClosed
    have hzA : pt z ∉ A.trace := by
      intro hzA
      rcases hext hzA with h | h
      · exact hm1 h
      · have hV : IsOpen (connectedComponentIn S.traceᶜ (pt z)) := hSc.isOpen_compl.connectedComponentIn
        obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h _ hV (mem_connectedComponentIn hm1)
        apply hm2
        rw [connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']
        exact mem_connectedComponentIn hm1
    have hz0 : z ≠ 0 := fun h => hm1 (h ▸ h0)
    have hzs : z ∈ a.slitRegion := by
      rintro (h | ⟨_, ⟨x, rfl⟩, h⟩)
      · exact hz0 h
      · exact hzA (h ▸ htr2 x)
    obtain ⟨y, hy, hyz⟩ := hbij.surjOn hzs
    obtain ⟨l, hl, e⟩ := hcomp y hy
    have hzl : z ∈ l.physical := by
      rw [e]; exact ⟨y, mem_connectedComponentIn hy, hyz⟩
    refine ⟨l, hl, hzl, fun i hi hil => hm3 i hi ?_⟩
    have hconn : IsPreconnected ((fun w : ℂ => pt w) '' l.physical) := by
      rw [e]
      exact (isPreconnected_connectedComponentIn.image _ Complex.continuous_exp.continuousOn).image _
        OnePoint.continuous_coe.continuousOn
    have hin : (fun w : ℂ => pt w) '' l.physical ⊆ S.traceᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hwS
      rw [e] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hvs := hbij.mapsTo (connectedComponentIn_subset _ _ hv)
      rcases htr1 _ (hsub hwS) with h | h
      · exact hvs (Or.inl h)
      · exact hvs (Or.inr h)
    exact hconn.subset_connectedComponentIn ⟨z, hzl, rfl⟩ hin ⟨_, hil, rfl⟩

end IGBlueprint.E3

#print axioms IGBlueprint.E3.facesAreLenses
