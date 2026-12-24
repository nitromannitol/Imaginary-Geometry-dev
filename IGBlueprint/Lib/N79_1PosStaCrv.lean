import IGBlueprint.Lib.N79_1PosIdn
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.S60ShoreData

/-!
# Step 1a of 79.1, `StartStep`: curves with a common beginning

`launch_through`: the image of a chord, up to a crosscut, is the image of its segment in the launch. `through_stop`: a later stop does not
matter. `further`: a simple curve which begins along `Q` begins along `P`, if `P` and `Q` agree up to a closed set off their start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint
open IGBlueprint.Lib.N79_1Pos (Further)
open IGBlueprint.Lib.N50_2Fin.TailE (part_part)

theorem through_stop {c : Curve} {K M : Set Sph} (hK : IsClosed K) (h : Disjoint (c.through K).trace M) :
    (c.through M).through K = c.through K := by
  have hT := N15_3G1Cut.firstTime_mem c K
  have hS := N15_3G1Cut.firstTime_mem c M
  have hle : c.firstTime K ≤ c.firstTime M := by
    refine le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_
    rcases hs with rfl | hs
    · exact hT.2
    · by_contra hlt
      refine disjoint_left.1 h ?_ hs.2
      rw [N6_3Fin.trace_through]
      exact ⟨s, ⟨hs.1.1, (not_le.1 hlt).le⟩, rfl⟩
  by_cases hm : c.run (c.firstTime K) ∈ K
  · exact N4_6ClosedHit.through_part hS hle hm
  · have hd : Disjoint c.trace K := by
      by_contra hd
      exact hm (N4_6ClosedHit.first_hits hK hd)
    have h1 : c.firstTime K = 1 := N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c u) hu
    have h2 : c.firstTime M = 1 := le_antisymm hS.2 (h1 ▸ hle)
    have h3 : c.through M = c := by
      show c.part 0 (c.firstTime M) = c
      rw [h2]; exact N1_1.part_zero_one c
    rw [h3]

theorem further {A P Q : Curve} {K : Set Sph} (hK : IsClosed K) (hA : A.Simple) (hQ : Q.Simple)
    (h : P.through K = Q.through K) (hP0 : P.run 0 ∉ K) (hQ0 : Q.run 0 ∉ K) (h0 : A.run 0 = Q.run 0) {b : ℝ}
    (hb : b ∈ Ioc (0 : ℝ) 1) (hs : (A.part 0 b).subarc Q) : Further A P 0 0 := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  obtain ⟨u, hu, v, hv, e⟩ := hs
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hv.1, hv.2⟩
  have hu0 : u = 0 := by
    have h1 : (Q.part u v).run 0 = Q.run u := by
      exact N1_1J.part_start Q u v
    have h2 : (A.part 0 b).run 0 = A.run 0 := by
      exact N1_1J.part_start A 0 b
    rw [e, h2, h0] at h1
    exact (hQ I0 hu h1).symm
  subst hu0
  have hv0 : 0 < v := by
    refine lt_of_le_of_ne hvI.1 fun h1 => ?_
    have h2 := N79_1Pos.run_common hbI hvI e.symm I1
    rw [← h1, mul_one, zero_mul, ← h0] at h2
    exact hb.1.ne' (hA hbI I0 h2)
  have hT := N15_3G1Cut.firstTime_mem P K
  have hS := N15_3G1Cut.firstTime_mem Q K
  have hT0 := N27_4.firstTime_pos hK hP0
  have hS0 := N27_4.firstTime_pos hK hQ0
  have h' : P.part 0 (P.firstTime K) = Q.part 0 (Q.firstTime K) := h
  set τ := P.firstTime K
  set σ := Q.firstTime K
  have hw : 0 < min v σ := lt_min hv0 hS0
  have r1 : min v σ / v ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hw hv0).le, (div_le_one hv0).2 (min_le_left _ _)⟩
  have r2 : min v σ / σ ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hw hS0).le, (div_le_one hS0).2 (min_le_right _ _)⟩
  refine ⟨b * (min v σ / v), ⟨mul_pos hb.1 (div_pos hw hv0), ?_⟩, τ * (min v σ / σ), ⟨mul_pos hT0 (div_pos hw hS0), ?_⟩, ?_⟩
  · exact (mul_le_mul hb.2 r1.2 r1.1 zero_le_one).trans_eq (one_mul 1)
  · exact (mul_le_mul hT.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)
  · have a1 := part_part A hbI I0 r1
    have a2 := part_part Q hvI I0 r1
    have a3 := part_part P hT I0 r2
    have a4 := part_part Q hS I0 r2
    rw [mul_zero] at a1 a2 a3 a4
    rw [← a1, ← e, a2, ← a3, h', a4, mul_div_cancel₀ _ hv0.ne', mul_div_cancel₀ _ hS0.ne']

/-- **A chord up to a crosscut, in the launch.** -/
theorem launch_through {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N) {F J : SphereMap} (hF : ContinuousOn F (closure half))
    (hJ : EqOn (F ∘ A.embed) J (closure (onSphere N.outer.inside))) (hJi : InjOn J (closure (onSphere N.outer.inside)))
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (c.map F).through (J '' N.inner.edge.trace) = (A.segment N c).map J := by
  have hcl := hN.1
  have hKc : IsCompact (closure (onSphere N.outer.inside)) := isClosed_closure.isCompact
  have hin : closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside) :=
    closure_mono (hN.2.2.2.1.2.2.1.trans hN.2.2.2.2.2.2.1)
  have hedge : N.inner.edge.trace ⊆ closure (onSphere N.inner.inside) := by
    refine Subset.trans ?_ frontier_subset_closure
    rw [hcl.2.2.2.2.2.2.1]; exact subset_union_left
  have hE := hedge.trans hin
  have hmap : MapsTo A.embed (closure (onSphere N.outer.inside)) (closure half) := by
    have h1 : MapsTo A.embed (onSphere N.outer.inside) half := hA.2.2.2.2.1
    exact h1.closure_of_continuousOn hA.2.2.1
  have hV : IsClosed (A.embed '' N.inner.edge.trace) :=
    ((N19_2.isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono hE)).isClosed
  have hJc : ContinuousOn J (closure (onSphere N.outer.inside)) := (hF.comp hA.2.2.1 hmap).congr hJ.symm
  have hV' : IsClosed (J '' N.inner.edge.trace) :=
    ((N19_2.isCompact_trace _).image_of_continuousOn (hJc.mono hE)).isClosed
  have hsub := N4_1.segment_trace_subset hN hA h0 hc
  have key := N77_3Fin.Sup.through_map (K := closure half) (E := A.embed '' closure (onSphere N.inner.inside)) hF hc hV hV' (by
    rintro _ ⟨a, ha, rfl⟩
    have e : F (A.embed a) = J a := hJ (hin ha)
    rw [e]
    constructor
    · rintro ⟨a', ha', e'⟩
      rw [← hA.2.2.2.1 (hE ha') (hin ha) e']; exact mem_image_of_mem _ ha'
    · rintro ⟨a', ha', e'⟩
      rw [← hJi (hE ha') (hin ha) e']; exact mem_image_of_mem _ ha') hsub
  have htr := N5_4.segment_trace_closed hN hA h0 hc
  rw [key, ← N5_4.segment_map_embed hN hA h0 hc, N17_2Chart.map_map hKc isClosed_closure.isCompact htr hA.2.2.1 hmap hF]
  exact N17_2Chart.map_congr htr hJ

end IGBlueprint.Lib.N79_1PosSta
