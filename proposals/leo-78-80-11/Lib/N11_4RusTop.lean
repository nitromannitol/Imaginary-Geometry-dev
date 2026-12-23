import IGBlueprint.Lib.S2_N11_4FreUse
import IGBlueprint.Lib.S2_N11_4Regions

/-!
# Node 11.4, the departure of the redrawn chord, part R9: topology

`lift_conn`: a connected set over which a chart takes each value once has a connected preimage.
`sub_arc`: the part of an arc which a second arc with the same first point covers.
`reach_arc`: an arc between two points outside the half plane stays joined to the outside when a point is taken away.
`apart_common`: what is joined off the gate to the common part does not reach the far side of the gate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

/-- An injective continuous map of a compact set has a continuous inverse. -/
theorem inv_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X] {f : X → Y} {T : Set X}
    (hT : IsCompact T) (hf : ContinuousOn f T) (hi : InjOn f T) : ContinuousOn (Function.invFunOn f T) (f '' T) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (T ∩ C), ((hT.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem h2, h1⟩, Function.invFunOn_eq h2⟩, h2⟩
  · rintro ⟨⟨u, ⟨h1, h2⟩, rfl⟩, h3⟩
    refine ⟨?_, h3⟩
    show Function.invFunOn f T (f u) ∈ C
    rwa [hi.leftInvOn_invFunOn h1]

theorem lift_conn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} {T : Set X}
    (hT : IsCompact T) (hf : ContinuousOn f T) (hi : InjOn f T) {P : Set Y} (hP : IsPreconnected P) (hs : P ⊆ f '' T) :
    IsPreconnected (T ∩ f ⁻¹' P) := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [eq_empty_of_isEmpty (T ∩ f ⁻¹' P)]
    exact isPreconnected_empty
  have e : T ∩ f ⁻¹' P = Function.invFunOn f T '' P := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨f u, h2, hi.leftInvOn_invFunOn h1⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Function.invFunOn_mem (hs hp), ?_⟩
      show f _ ∈ P
      rwa [Function.invFunOn_eq (hs hp)]
  rw [e]
  exact hP.image _ ((inv_cont hT hf hi).mono hs)

/-- An arc inside another arc with the same first point is a first part of it. -/
theorem sub_arc {Y : Type*} [TopologicalSpace Y] [T2Space Y] {γ g : ℝ → Y} (hγ : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hgi : InjOn g (Icc 0 1))
    (hs : g '' Icc 0 1 ⊆ γ '' Icc 0 1) (h0 : g 0 = γ 0) :
    ∃ β ∈ Icc (0 : ℝ) 1, g '' Icc 0 1 = γ '' Icc 0 β ∧ g 1 = γ β := by
  set h : ℝ → ℝ := Function.invFunOn γ (Icc 0 1) ∘ g with hh
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ContinuousOn h (Icc 0 1) := ((inv_cont isCompact_Icc hγ hγi).mono hs).comp hg fun u hu => mem_image_of_mem _ hu
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ Icc (0 : ℝ) 1 ∧ γ (h u) = g u := fun u hu =>
    ⟨Function.invFunOn_mem (hs (mem_image_of_mem _ hu)), Function.invFunOn_eq (hs (mem_image_of_mem _ hu))⟩
  have hi : InjOn h (Icc 0 1) := fun u hu v hv e => hgi hu hv (by rw [← (hm u hu).2, ← (hm v hv).2, e])
  have e0 : h 0 = 0 := hγi (hm 0 I0).1 I0 ((hm 0 I0).2.trans h0)
  have hmono : StrictMonoOn h (Icc 0 1) := by
    rcases hc.strictMonoOn_of_injOn_Icc' zero_le_one hi with k | k
    · exact k
    · have := k I0 I1 zero_lt_one
      rw [e0] at this
      exact absurd (hm 1 I1).1.1 (not_le.2 this)
  refine ⟨h 1, (hm 1 I1).1, ?_, ((hm 1 I1).2).symm⟩
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨h u, ⟨(hm u hu).1.1, hmono.monotoneOn hu I1 hu.2⟩, (hm u hu).2⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hc (by rwa [e0] : v ∈ Icc (h 0) (h 1))
    exact ⟨u, hu, (hm u hu).2.symm⟩

/-- A connected set in two closed sets which meets both meets their intersection. -/
theorem meet_both {Y : Type*} [TopologicalSpace Y] {E A B : Set Y} (hE : IsPreconnected E) (hA : IsClosed A) (hB : IsClosed B)
    (h : E ⊆ A ∪ B) (h1 : (E ∩ A).Nonempty) (h2 : (E ∩ B).Nonempty) : ∃ p ∈ E, p ∈ A ∧ p ∈ B := by
  obtain ⟨p, hp, h3⟩ := isPreconnected_closed_iff.1 hE A B hA hB h h1 h2
  exact ⟨p, hp, h3⟩

theorem reach_arc {c : Curve} (hs : c.Simple) (h0 : c.start ∉ half) (h1 : c.finish ∉ half) (p : Sph) : Reach p c.trace := by
  rintro _ ⟨s, hs01, rfl⟩ hne
  have hc := N1_2.continuousOn_run c
  by_cases h : ∃ t ∈ unitInterval, c.run t = p ∧ t < s
  · obtain ⟨t, ht, rfl, hts⟩ := h
    have hsub : Icc s 1 ⊆ unitInterval := Icc_subset_Icc_left hs01.1
    refine ⟨c.run '' Icc s 1, ?_, isPreconnected_Icc.image _ (hc.mono hsub), mem_image_of_mem _ (left_mem_Icc.2 hs01.2),
      c.run 1, mem_image_of_mem _ (right_mem_Icc.2 hs01.2), h1⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem _ (hsub hv), fun e => (hts.trans_le hv.1).ne' (hs (hsub hv) ht e)⟩
  · have hsub : Icc 0 s ⊆ unitInterval := Icc_subset_Icc_right hs01.2
    refine ⟨c.run '' Icc 0 s, ?_, isPreconnected_Icc.image _ (hc.mono hsub), mem_image_of_mem _ (right_mem_Icc.2 hs01.1),
      c.run 0, mem_image_of_mem _ (left_mem_Icc.2 hs01.1), h0⟩
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem _ (hsub hv), fun e => ?_⟩
    rcases hv.2.lt_or_eq with k | k
    · exact h ⟨v, hsub hv, e, k⟩
    · exact hne (k ▸ e)

/-! ### The line -/

theorem cont_realPt : Continuous realPt := OnePoint.continuous_coe.comp continuous_ofReal

theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := by exact_mod_cast OnePoint.coe_injective h

theorem ray_same {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (h : |x| = |y|) : x = y := by
  have h1 : 0 < s.sign * x := hx
  have h2 : 0 < s.sign * y := hy
  cases s
  · simp only [Side.sign, neg_mul, one_mul, Left.neg_pos_iff] at h1 h2
    rw [abs_of_neg h1, abs_of_neg h2] at h
    linarith
  · simp only [Side.sign, one_mul] at h1 h2
    rwa [abs_of_pos h1, abs_of_pos h2] at h

/-- The point of the ray `s` at the distance `a`. -/
theorem ray_abs {s : Side} {x : ℝ} (hx : x ∈ s.ray) : x = s.sign * |x| := by
  have h1 : 0 < s.sign * x := hx
  cases s
  · simp only [Side.sign, neg_mul, one_mul, Left.neg_pos_iff] at h1 ⊢
    rw [abs_of_neg h1]; ring
  · simp only [Side.sign, one_mul] at h1 ⊢
    rw [abs_of_pos h1]

theorem ray_mk (s : Side) {a : ℝ} (ha : 0 < a) : s.sign * a ∈ s.ray ∧ |s.sign * a| = a := by
  cases s <;> simp [Side.ray, Side.sign, ha, abs_of_pos ha]

theorem ray_side {s t : Side} {x : ℝ} (h : x ∈ s.ray) (h' : x ∈ t.ray) : s = t := by
  have h1 : 0 < s.sign * x := h
  have h2 : 0 < t.sign * x := h'
  cases s <;> cases t <;> simp [Side.sign] at h1 h2 ⊢ <;> linarith

theorem side_ne {s t : Side} (h : s ≠ t) : s = t.opp := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

/-- The line from the origin to a point of a ray. -/
def inw (s : Side) (a : ℝ) : Set Sph := (fun r : ℝ => realPt (s.sign * r)) '' Icc 0 a

/-- The line from a point of a ray outwards, with the pole. -/
def outw (s : Side) (a : ℝ) : Set Sph := (fun r : ℝ => realPt (s.sign * r)) '' Ici a ∪ {pole}

theorem inw_conn (s : Side) (a : ℝ) : IsPreconnected (inw s a) :=
  isPreconnected_Icc.image _ (cont_realPt.comp (continuous_const.mul continuous_id)).continuousOn

theorem outw_conn (s : Side) (a : ℝ) : IsPreconnected (outw s a) := by
  have h1 : IsPreconnected ((fun r : ℝ => realPt (s.sign * r)) '' Ici a) :=
    isPreconnected_Ici.image _ (cont_realPt.comp (continuous_const.mul continuous_id)).continuousOn
  refine h1.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 ?_))
  have ht : Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝 pole) := by
    have h2 : Tendsto (fun r : ℝ => ((s.sign * r : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun r => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      cases s <;> simp [Side.sign]
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h2
    exact OnePoint.tendsto_coe_infty.comp h2
  exact mem_closure_of_tendsto ht ((eventually_ge_atTop a).mono fun r hr => mem_image_of_mem _ hr)

theorem inw_cl (s : Side) (a : ℝ) : inw s a ⊆ closure half := by
  rintro _ ⟨r, -, rfl⟩
  exact N2_9.realPt_mem_closure_half _

theorem outw_cl (s : Side) (a : ℝ) : outw s a ⊆ closure half := by
  rintro _ (⟨r, -, rfl⟩ | rfl)
  · exact N2_9.realPt_mem_closure_half _
  · exact pole_mem_closure_half

theorem real_not_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨w, hw, e⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_irrefl _ (show ((x : ℂ)).im > 0 from hw)

/-! ### What the gate separates -/

theorem wall_compact {N : ℕ} {B δ : ℝ} {Q : Partition 1} (hQ : Partition.validW Q N B δ) :
    IsCompact (Q.gate 0 '' transverse) :=
  isCompact_transverse.image_of_continuousOn ((hQ.2.2.1 0).1.mono transverse_subset_withRails)

theorem apart_common {N : ℕ} {B δ : ℝ} {Q : Partition 1} (hQ : Partition.validW Q N B δ) {E : Set Sph}
    (hE : IsPreconnected E) (hEc : E ⊆ closure half) (hd : Disjoint E (Q.gate 0 '' transverse)) {p : Sph} (hp : p ∈ E)
    (hpc : p ∈ closure Q.common) {z : ℂ} (hz : z ∈ rect) (hz0 : 0 ≤ z.re) : Q.gate 0 z ∉ E := by
  intro hg
  have hho : IsOpen half := N17_2Far.isOpen_half
  have hwall : Q.wall = Q.gate 0 '' transverse := by
    unfold Partition.wall
    exact Subset.antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0]) (subset_iUnion (fun i => Q.gate i '' transverse) 0)
  have hW : ∀ q ∈ E, ∃ W ∈ 𝓝[half] q, IsPreconnected W ∧ W ⊆ half ∧ Disjoint W (Q.gate 0 '' transverse) := by
    intro q hq
    have h1 : (Q.gate 0 '' transverse)ᶜ ∈ 𝓝[half] q := mem_nhdsWithin_of_mem_nhds
      ((wall_compact hQ).isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hd hq h)
    obtain ⟨W, h2, h3, h4, h5⟩ := half_local h1
    exact ⟨W, h3, h4, h5, disjoint_left.2 fun q hq => h2 hq⟩
  choose! W hWn hWc hWh hWd using hW
  have hS := preconnected_collar hE hEc W hWn hWc hWh
  have hSs : (⋃ q ∈ E, W q) ⊆ half \ Q.wall := by
    intro q hq
    obtain ⟨u, hu, hqu⟩ := mem_iUnion₂.1 hq
    exact ⟨hWh u hu hqu, fun h => disjoint_left.1 (hWd u hu) hqu (hwall ▸ h)⟩
  have hgh : Q.gate 0 z ∈ half := (hQ.2.2.1 0).2.2.1 hz
  have hgS : Q.gate 0 z ∈ ⋃ q ∈ E, W q := mem_iUnion₂.2 ⟨_, hg, mem_of_mem_nhdsWithin hgh (hWn _ hg)⟩
  obtain ⟨O, hO, hpO, hOW⟩ := mem_nhdsWithin.1 (hWn p hp)
  obtain ⟨y, hyO, hyc⟩ := mem_closure_iff.1 hpc O hO hpO
  have hyS : y ∈ ⋃ q ∈ E, W q := mem_iUnion₂.2 ⟨p, hp, hOW ⟨hyO, common_subset_half hQ hyc⟩⟩
  have hin : Q.gate 0 z ∈ Q.common := by
    obtain ⟨w, -, e⟩ := hQ.2.2.2.2.2.1
    rw [e] at hyc ⊢
    rw [connectedComponentIn_eq hyc]
    exact hS.subset_connectedComponentIn hyS hSs hgS
  exact absurd ((hQ.2.2.2.2.2.2 0 z hz).1 hin) (not_lt.2 hz0)

end Lib.N11_4Rus
end IGBlueprint
