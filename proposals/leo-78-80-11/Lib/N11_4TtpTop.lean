import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N14_1ActualPocketLaunch

/-! # Node 11.4, the tip of the path of a middle chord: plane topology

`one_tip`: a domain `U` of the half plane off two simple flanks from `0` to infinity and off a path `P` (a function `g` on `[0, 1]`), with a chart which sends `0` to the
end of `P`. The end of `P` is visited once by `P`, and it is off one of the flanks. Then only `0` goes to it.

The flanks may meet, one of them may go through the end of `P`, and `P` need not start on the line: `hook` shows that `P` meets the line or a flank before
its end, since the bank on the side of the flank which misses the end of `P` runs from this end to a point off the half plane. So what is left out of `U`
stays connected without the end of `P`, and `N11_4.preimage_unique` applies. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Ttp
open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {U : Region} {f : SphereMap} {c : Side → Curve} {g : ℝ → Sph}

theorem run_on (z : Curve) : ContinuousOn z.run I := N1_2.continuousOn_run z

theorem trace_cl (z : Curve) : IsClosed z.trace := (N4_1.isCompact_trace z).isClosed

theorem path_cl (hgc : ContinuousOn g I) : IsClosed (g '' I) := (isCompact_Icc.image_of_continuousOn hgc).isClosed

theorem compl_cl : IsClosed halfᶜ := (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl

theorem zero_off : (pt 0 : Sph) ∉ half := by
  rintro ⟨z, hz, e⟩
  rw [OnePoint.coe_injective e] at hz
  exact lt_irrefl (0 : ℝ) hz

theorem pole_off : (pole : Sph) ∉ half := by
  rintro ⟨z, -, e⟩
  exact OnePoint.coe_ne_infty z e

/-- What is off the half plane is connected, also without a point of the half plane. -/
theorem line_conn {p : Sph} (hp : p ∈ half) : IsPreconnected (halfᶜ \ {p}) := by
  rw [sdiff_singleton_eq_self (not_not.2 hp)]
  exact IGBlueprint.R11w.Rrd.below_conn.subset_closure (fun _ hq h1 => disjoint_left.1 IGBlueprint.R11w.Rrd.below_half hq (subset_closure h1)) IGBlueprint.R11w.Rrd.compl_below

/-- **The path meets the line or the flank before its end.** -/
theorem hook (hgc : ContinuousOn g I) (hf : ContinuousOn f (closure half)) (hl : f (pt 0) = g 1) (hg : f pole ∉ half) (hp : g 1 ∈ half) {s : Side} {t : Side}
    (hb : bank f s ⊆ (c t).trace ∪ g '' I) (ht : g 1 ∉ (c t).trace) : ∃ v ∈ Ico (0 : ℝ) 1, g v ∈ halfᶜ ∪ (c t).trace := by
  have hray : s.physicalRay ⊆ closure half := fun q ⟨x, _, e⟩ => e ▸ StrongMarkov.pt_mem_closure_half' (by simp)
  have hcl : closure s.physicalRay ⊆ closure half := closure_minimal hray isClosed_closure
  have hB : IsPreconnected (closure (bank f s)) := ((N5_3.side_ray_preconnected s).image _ (hf.mono hray)).closure
  have key : ∀ q ∈ closure s.physicalRay, f q ∈ closure (bank f s) := fun q hq => ((hf q (hcl hq)).mono hray).mem_closure_image hq
  have h0 := key _ (N14_1.zero_mem_closure_ray s)
  have h1 := key _ (N14_1.pole_mem_closure_ray s)
  have hsub : closure (bank f s) ⊆ (halfᶜ ∪ (c t).trace) ∪ g '' I :=
    closure_minimal (hb.trans (union_subset_union_left _ subset_union_right)) ((compl_cl.union (trace_cl _)).union (path_cl hgc))
  obtain ⟨q, -, hq, v, hv, e⟩ := isPreconnected_closed_iff.1 hB _ _ (compl_cl.union (trace_cl (c t))) (path_cl hgc) hsub
    ⟨_, h1, Or.inl hg⟩ ⟨_, h0, hl ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  refine ⟨v, ⟨hv.1, hv.2.lt_of_ne fun h => ?_⟩, e ▸ hq⟩
  rw [← e, h] at hq
  rcases hq with h2 | h2
  · exact h2 hp
  · exact ht h2

/-- A simple flank stays joined to the line when a point of the half plane is taken out. -/
theorem flank_join {z : Curve} (hz : halfChord z) (hs : z.Simple) {p : Sph} (hp : p ∈ half)
    {y : Sph} (hy : y ∈ z.trace) (hne : y ≠ p) : ∃ T ⊆ (halfᶜ ∪ z.trace) \ {p}, pt 0 ∈ T ∧ y ∈ T ∧ IsPreconnected T := by
  have h0 : z.run 0 = pt 0 := hz.1
  have h1 : z.run 1 = pole := hz.2.1
  have m0 : pt 0 ∈ halfᶜ \ {p} := ⟨zero_off, fun h => zero_off (h ▸ hp)⟩
  have m1 : pole ∈ halfᶜ \ {p} := ⟨pole_off, fun h => pole_off (h ▸ hp)⟩
  obtain ⟨r, hr, rfl⟩ := hy
  by_cases h : ∃ v ∈ Icc 0 r, z.run v = p
  · obtain ⟨v, hv, e⟩ := h
    have hvI : v ∈ I := ⟨hv.1, hv.2.trans hr.2⟩
    have hvr : v < r := hv.2.lt_of_ne fun k => hne (k ▸ e)
    refine ⟨(halfᶜ \ {p}) ∪ z.run '' Icc r 1, ?_, Or.inl m0, Or.inr ⟨r, ⟨le_rfl, hr.2⟩, rfl⟩,
      (line_conn hp).union pole m1 ⟨1, ⟨hr.2, le_rfl⟩, h1⟩ (isPreconnected_Icc.image _ ((run_on _).mono (Icc_subset_Icc hr.1 le_rfl)))⟩
    rintro _ (hq | ⟨x, hx, rfl⟩)
    · exact ⟨Or.inl hq.1, hq.2⟩
    · refine ⟨Or.inr ⟨x, ⟨hr.1.trans hx.1, hx.2⟩, rfl⟩, fun k => ?_⟩
      have := hs ⟨hr.1.trans hx.1, hx.2⟩ hvI (Eq.trans k e.symm)
      linarith [hx.1]
  · refine ⟨z.run '' Icc 0 r, ?_, ⟨0, ⟨le_rfl, hr.1⟩, h0⟩, ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩,
      isPreconnected_Icc.image _ ((run_on _).mono (Icc_subset_Icc le_rfl hr.2))⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Or.inr ⟨x, ⟨hx.1, hx.2.trans hr.2⟩, rfl⟩, fun k => h ⟨x, hx, k⟩⟩

/-- **The end of the path is seen once.** -/
theorem one_tip (hgc : ContinuousOn g I) (hc : ∀ t, halfChord (c t) ∧ (c t).Simple) (hU : IsComp (half \ ((⋃ t, (c t).trace) ∪ g '' I)) U) (hf : Extended f half U)
    (hl : f (pt 0) = g 1) (hg : f pole ∉ half) (hp : g 1 ∈ half) (once : ∀ v ∈ Ico (0 : ℝ) 1, g v ≠ g 1) {s t : Side}
    (hb : bank f s ⊆ (c t).trace ∪ g '' I) (ht : g 1 ∉ (c t).trace) {u : Sph} (hu : u ∈ closure half) (e : f u = g 1) : u = pt 0 := by
  set K : Set Sph := halfᶜ ∪ ((⋃ t, (c t).trace) ∪ g '' I) with hK
  have hKc : IsClosed K := compl_cl.union ((isClosed_iUnion_of_finite fun _ => trace_cl _).union (path_cl hgc))
  have eK : Kᶜ = half \ ((⋃ t, (c t).trace) ∪ g '' I) := by rw [hK, compl_union, compl_compl]; rfl
  have m0 : pt 0 ∈ halfᶜ \ {g 1} := ⟨zero_off, fun h => zero_off (h ▸ hp)⟩
  have hfl : ∀ t, ∀ y ∈ (c t).trace, y ≠ g 1 → ∃ T ⊆ K \ {g 1}, pt 0 ∈ T ∧ y ∈ T ∧ IsPreconnected T := fun t y hy hne => by
    obtain ⟨T, h1, h2⟩ := flank_join (hc t).1 (hc t).2 hp hy hne
    exact ⟨T, h1.trans (sdiff_subset_sdiff_left (union_subset_union_right _ (subset_union_of_subset_left (subset_iUnion (fun t => (c t).trace) t) _))), h2⟩
  have hln : ∀ y ∉ half, ∃ T ⊆ K \ {g 1}, pt 0 ∈ T ∧ y ∈ T ∧ IsPreconnected T := fun y hy =>
    ⟨_, sdiff_subset_sdiff_left subset_union_left, m0, ⟨hy, fun h => hy (h ▸ hp)⟩, line_conn hp⟩
  refine N11_4.preimage_unique hKc (eK ▸ hU) hf (Or.inr (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)) ?_ hu
    (StrongMarkov.pt_mem_closure_half' (by simp)) e hl
  refine isPreconnected_of_forall (pt 0) fun y hy => ?_
  rcases hy.1 with h1 | h1 | ⟨r, hr, rfl⟩
  · exact hln y h1
  · obtain ⟨t', h1⟩ := mem_iUnion.1 h1
    exact hfl t' y h1 hy.2
  · obtain ⟨v, hv, hvm⟩ := hook hgc hf.2 hl hg hp hb ht
    obtain ⟨T, h1, h2, h3, h4⟩ : ∃ T ⊆ K \ {g 1}, pt 0 ∈ T ∧ g v ∈ T ∧ IsPreconnected T :=
      hvm.elim (hln _) fun h => hfl t _ h (once v hv)
    have hr1 : r < 1 := hr.2.lt_of_ne fun h => hy.2 (by rw [h]; rfl)
    refine ⟨T ∪ g '' Ico 0 1, union_subset h1 ?_, Or.inl h2, Or.inr ⟨r, ⟨hr.1, hr1⟩, rfl⟩,
      h4.union (g v) h3 ⟨v, hv, rfl⟩ (isPreconnected_Ico.image _ ((hgc).mono Ico_subset_Icc_self))⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Or.inr (Or.inr ⟨x, Ico_subset_Icc_self hx, rfl⟩), once x hx⟩

end IGBlueprint.Lib.N11_4Ttp
