import IGBlueprint.Lib.N61_2FinNst
import IGBlueprint.Lib.N72_2FinDefs

/-!
# Node 72.3, `RimStep`: a prefix of a radial path in the chart of a screened chord (deterministic)

`comp_back`: a component of the disc off the image of `A` is the image of a component of the half-plane off `A`, with the same boundary points in the
chart. `not_bad`: if the arc of the path up to `t` is the image of a prefix of the chord `X`, if the pole of the chord is still on the boundary of the
domain, and if `y` is screened for `X`, then the image of `y` is not a visited point on the boundary of the domain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole exists_seen Seen)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N60_1Fin (Screened)
open IGBlueprint.Lib.N61_2Fin (Bad)

theorem half_cpt : IsCompact (closure half) := isClosed_closure.isCompact

theorem comp_back {φ : SphereMap} (hφ : Extended φ half disc) (hi : InjOn φ (closure half)) {A C : Set Sph} (hA : A ⊆ closure half)
    (hC : IsComp (disc \ φ '' A) C) :
    IsComp (half \ A) (half ∩ φ ⁻¹' C) ∧ ∀ v ∈ closure half, φ v ∈ closure C → v ∈ closure (half ∩ φ ⁻¹' C) := by
  have hb : BijOn φ half disc := hφ.1.2.2.1
  set g := InverseOn φ (closure half) with hg
  have hgc : ContinuousOn g (φ '' closure half) := N14_1.continuousOn_inverseOn half_cpt hφ.2 hi
  have hgi : ∀ v ∈ closure half, g (φ v) = v := fun v hv => N6_4Fin.inverseOn_eq hi hv
  obtain ⟨z, hz, rfl⟩ := hC
  obtain ⟨v, hv, rfl⟩ := hb.surjOn hz.1
  have hvA : v ∈ half \ A := ⟨hv, fun h => hz.2 ⟨v, h, rfl⟩⟩
  set C := connectedComponentIn (disc \ φ '' A) (φ v) with hCd
  have hCs : C ⊆ disc \ φ '' A := connectedComponentIn_subset _ _
  have hV : half ∩ φ ⁻¹' C = connectedComponentIn (half \ A) v := by
    apply Subset.antisymm
    · have e : half ∩ φ ⁻¹' C = g '' C := by
        ext q; constructor
        · rintro ⟨h1, h2⟩; exact ⟨φ q, h2, hgi q (subset_closure h1)⟩
        · rintro ⟨c, hc, rfl⟩
          obtain ⟨q, hq, rfl⟩ := hb.surjOn (hCs hc).1
          rw [hgi q (subset_closure hq)]; exact ⟨hq, hc⟩
      have hp : IsPreconnected (half ∩ φ ⁻¹' C) := by
        rw [e]
        refine isPreconnected_connectedComponentIn.image _ (hgc.mono fun c hc => ?_)
        obtain ⟨q, hq, rfl⟩ := hb.surjOn (hCs hc).1
        exact ⟨q, subset_closure hq, rfl⟩
      exact hp.subset_connectedComponentIn ⟨hv, mem_connectedComponentIn hz⟩ fun q hq => ⟨hq.1, fun h => (hCs hq.2).2 ⟨q, h, rfl⟩⟩
    · intro q hq
      have hs : connectedComponentIn (half \ A) v ⊆ half \ A := connectedComponentIn_subset _ _
      refine ⟨(hs hq).1, ?_⟩
      have hp : IsPreconnected (φ '' connectedComponentIn (half \ A) v) :=
        isPreconnected_connectedComponentIn.image _ (hφ.2.mono fun q hq => subset_closure (hs hq).1)
      refine hp.subset_connectedComponentIn ⟨v, mem_connectedComponentIn hvA, rfl⟩ ?_ ⟨q, hq, rfl⟩
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨hb.mapsTo (hs hq).1, ?_⟩
      rintro ⟨a, ha, he⟩
      exact (hs hq).2 (hi (hA ha) (subset_closure (hs hq).1) he ▸ ha)
  refine ⟨⟨v, hvA, hV⟩, fun q hq h => ?_⟩
  have hsub : closure (half ∩ φ ⁻¹' C) ⊆ closure half := closure_mono inter_subset_left
  have hcl : IsClosed (φ '' closure (half ∩ φ ⁻¹' C)) := (isClosed_closure.isCompact.image_of_continuousOn (hφ.2.mono hsub)).isClosed
  have h1 : C ⊆ φ '' closure (half ∩ φ ⁻¹' C) := fun c hc => by
    obtain ⟨q, hq, rfl⟩ := hb.surjOn (hCs hc).1
    exact ⟨q, subset_closure ⟨hq, hc⟩, rfl⟩
  obtain ⟨q', hq', he⟩ := closure_minimal h1 hcl h
  exact hi (hsub hq') hq he ▸ hq'

theorem I_H : Complex.I ∈ H := N51_1Fin.Tre.I_mem

/-- **A screened point is not a visited boundary point of the domain.** -/
theorem not_bad {r : Radial} (hw : Whole r) (hA : N23_1Fin.AllGen r.W) (hT : N51_1Fin.Tame r) {t : ℝ≥0} {φ : SphereMap} {e : ℝ}
    (hc : ChordChart φ disc (pt 1) (cpt e)) (hi : InjOn φ (closure half)) {X : Curve} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hX : X.trace ⊆ closure half)
    (ha : r.arc t = (X.part 0 τ).map φ) (he : cis e ∈ closure (r.dom t) \ r.trace t) {x y : ℝ}
    (hxy : φ (realPt y) = roundIn Complex.I (realPt x)) (hs : Screened X y pole) : (x, (r.arc t).map (diskToHalf Complex.I)) ∉ Bad Complex.I := by
  rintro ⟨b1, b2, b3⟩
  set P := X.part 0 τ with hP
  have hPt : P.trace = X.run '' Icc 0 τ := N15_1.trace_part X le_rfl hτ.1 hτ.2
  have hPs : P.trace ⊆ closure half := by
    rw [hPt]; rintro _ ⟨s, hs, rfl⟩; exact hX ⟨s, ⟨hs.1, hs.2.trans hτ.2⟩, rfl⟩
  have hyc : realPt y ∈ closure half := frontier_subset_closure (N17_2Far.pt_real_mem y)
  have hxc : realPt x ∈ closure half := frontier_subset_closure (N17_2Far.pt_real_mem x)
  have hpc : pole ∈ closure half := frontier_subset_closure N17_2Far.pole_mem_frontier
  obtain ⟨σ, hσ⟩ := exists_seen (c := P) (Φ := φ) (hc.1.2.mono hPs) (hi.mono hPs)
  have htr : pt '' r.trace t = φ '' P.trace := by rw [← hw.arc_trace, ha, hσ.trace]
  have hfin : (r.arc t).finish = φ (X.run τ) := by
    have h1 := hσ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hσ.one, ← ha] at h1
    exact h1.trans (congrArg φ (N1_1J.part_finish X 0 τ))
  have hC : IsComp (disc \ φ '' P.trace) (pt '' r.dom t) := by
    rw [← htr]; exact N23_1.isComp_image_disk (N51_1Fin.zero_dom hT t) (hT.dom_eq t)
  obtain ⟨hV, hcl⟩ := comp_back hc.1 hi hPs hC
  have hdsub : pt '' r.dom t ⊆ closure disc := (image_mono (N51_1Fin.dom_sub hT t)).trans subset_closure
  -- the pole of the chord
  have h1 : pole ∈ closure (half ∩ φ ⁻¹' (pt '' r.dom t)) := by
    refine hcl _ hpc ?_
    rw [hc.2.2]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, he.1, rfl⟩
  have h2 : pole ∉ P.trace := fun h => by
    have : φ pole ∈ pt '' r.trace t := htr ▸ ⟨pole, h, rfl⟩
    rw [hc.2.2] at this
    obtain ⟨z, hz, h3⟩ := this
    exact he.2 (OnePoint.coe_injective h3 ▸ hz)
  -- the point
  have h3 : realPt y ∈ closure (half ∩ φ ⁻¹' (pt '' r.dom t)) := by
    refine hcl _ hyc ?_
    rw [hxy]
    rw [N51_1Fin.cell_eq hT hA hw I_H t] at b1
    have e1 : toH Complex.I '' r.dom t = diskToHalf Complex.I '' (pt '' r.dom t) := by rw [image_image]; rfl
    rw [e1] at b1
    have hsub : diskToHalf Complex.I '' (pt '' r.dom t) ⊆ closure half := by
      rw [← N47_2Fin.image_dth I_H]; exact image_mono hdsub
    have h4 := (((N47_2Fin.continuousOn_roundIn I_H) _ hxc).mono hsub).mem_closure_image b1
    have e2 : roundIn Complex.I '' (diskToHalf Complex.I '' (pt '' r.dom t)) = pt '' r.dom t := by
      rw [image_image]
      exact (image_congr fun q hq => N47_2Fin.roundIn_dth I_H (hdsub hq)).trans (image_id' _)
    rwa [e2] at h4
  rw [N61_2Fin.half_trace hw I_H] at b2
  obtain ⟨z, hz, h4⟩ := b2
  have hzc : pt z ∈ closure disc := by
    obtain ⟨s, -, rfl⟩ := hz
    rw [N76.closure_disc]; exact ⟨_, mem_closedBall_zero_iff.2 (N49_3Fin.norm_tip hA s), rfl⟩
  have h5 : pt z = φ (realPt y) := by
    rw [hxy, ← h4]; exact (N47_2Fin.roundIn_dth I_H hzc).symm
  have h6 : realPt y ∈ P.trace := by
    have : pt z ∈ φ '' P.trace := htr ▸ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, h7⟩ := this
    exact hi (hPs hq) hyc (h7.trans h5) ▸ hq
  rw [hPt] at h6
  obtain ⟨s, hs1, h7⟩ := h6
  have hsτ : s < τ := lt_of_le_of_ne hs1.2 fun h => b3 (by
    obtain ⟨σ', hσ'⟩ := exists_seen (c := r.arc t) (Φ := diskToHalf Complex.I) (N59_2Fin.continuous_diskToHalf _ I_H).continuousOn
      ((N36_2Fin.inj_toHalf I_H).injOn)
    have h8 := hσ'.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hσ'.one] at h8
    refine Eq.symm (h8.trans ?_)
    show diskToHalf Complex.I (r.arc t).finish = _
    rw [hfin, ← h, h7, hxy]
    exact (N47_2Fin.dth_roundIn I_H hxc).2)
  exact hs s ⟨hs1.1, hs1.2.trans hτ.2⟩ τ hτ hsτ h7 h2 _ hV h1 h3

end IGBlueprint.Lib.N72_3Fin
