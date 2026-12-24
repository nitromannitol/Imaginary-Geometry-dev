import IGBlueprint.Lib.N11_4ArwTwin
import IGBlueprint.Lib.N11_4WlkFlkSet

/-!
# Node 11.4, the arrival at `redraw` and `walk s`: the flanks (B1 and B2), the fixed set `Z`

`hull_split`: the three parts of `hullA`. `touch_set`: the points where a central arc of the box label touches the line form a closed
set off the hull, so they have a closed neighbourhood off the hull. `seat_of`: `SeatA` from closed sets which miss the hull.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4Awa

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Rfl
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Arw
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

variable {J : Junction} {P Z V : Set Sph}

/-- The part of the box in the hull. -/
def corner : Set ℂ := {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2}

theorem corner_frame : corner ⊆ EndBox.frame := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩

theorem corner_compact : IsCompact corner := by
  have h : corner = Icc (-1 : ℝ) 2 ×ℂ Icc (-2 : ℝ) 2 := by
    ext z
    simp only [corner, mem_ofPred_eq, Complex.mem_reProdIm, abs_le, mem_Icc]
  rw [h]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem closed_hullA (hJ : Fit J) : IsClosed (hullA J) := by
  have hB : (J.box .free).F.box.valid := hJ.box.valid.1
  exact isClosed_closure.union (((corner_compact.image_of_continuousOn (hB.1.mono corner_frame)).isClosed).union
    (isClosed_closure.inter isClosed_closure))

/-- **The parts of the hull.** -/
theorem hull_split (hJ : Fit J) {p : Sph} (h : p ∈ hullA J) :
    (∃ k, k + 1 < (J.A.mid J.i).broad.n ∧ p ∈ closure ((J.A.mid J.i).broad.patch k)) ∨ p ∈ closure (J.e.near (6 * J.L)) ∨
      p ∈ (J.A.mid J.i).B.area := by
  have hL := hJ.pos
  have hBe : (J.box .free).F.box = (J.A.mid J.i).B := hJ.box.box
  rcases h with h | h | h
  · rw [((finite_lt_nat (J.A.mid J.i).broad.n).closure_biUnion _)] at h
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    have hk' : k < (J.A.mid J.i).broad.n := hk
    by_cases h1 : k + 1 < (J.A.mid J.i).broad.n
    · exact Or.inl ⟨k, h1, closure_mono inter_subset_left h⟩
    · obtain ⟨n, hn, hT⟩ := hJ.thr
      have e : k = (J.A.mid J.i).broad.n - 1 := by omega
      exact Or.inr (Or.inl (closure_mono ((e ▸ hT.ends.2.2.1).trans (near_mono (by nlinarith))) h))
  · rw [hBe] at h
    exact Or.inr (Or.inr (image_mono corner_frame h))
  · exact Or.inr (Or.inl h.1)

/-- The points where a central arc of the box label touches the line. -/
def contact (J : Junction) : Set Sph := ({q | ∃ c ∈ J.midK J.i, q ∈ c.trace} ∩ closure half) ∩ halfᶜ

theorem contact_closed (hA : Arcs J) : IsClosed (contact J) :=
  ((isClosed_traces hA.compact).inter isClosed_closure).inter N17_2Far.isOpen_half.isClosed_compl

theorem contact_hull (hJ : Fit J) (hA : Arcs J) : Disjoint (contact J) (hullA J) := by
  have hL := hJ.pos
  have hhalf : (J.A.mid J.i).B.area ⊆ half := hJ.vband.1.2.2
  refine disjoint_left.2 ?_
  rintro p ⟨⟨⟨c, hc, hp⟩, -⟩, hn⟩ h
  obtain ⟨-, a2, a3, -⟩ := hA.arc c hc
  rcases hull_split hJ h with ⟨k, hk, h⟩ | h | h
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      have h1 := hJ.inner.start
      rw [hJ.box.outer, hJ.box.box] at h1
      exact hn (hhalf (image_mono (fun z hz => hz.1) (h1 h)))
    · refine disjoint_left.1 (a2 k h0 hk) ?_ hp
      rwa [N11_4Wlk.patch_zero]
  · exact disjoint_left.1 a3.1 hp (closure_mono (near_mono (by linarith)) h)
  · exact hn (hhalf h)

attribute [local instance] CurveBorel.sphMetric in
/-- **The neighbourhood of the contact points.** -/
theorem touch_set (hJ : Fit J) (hA : Arcs J) (hV : IsClosed V) (hcV : Disjoint (contact J) V) : ∃ N : Set Sph, IsClosed N ∧
    Disjoint N (hullA J ∪ V) ∧ ∃ ρ > (0 : ℝ), ∀ p ∈ contact J, sBall p ρ ⊆ N := by
  obtain ⟨ρ, hρ, h⟩ := (disjoint_union_right.2 ⟨contact_hull hJ hA, hcV⟩).exists_cthickenings (contact_closed hA).isCompact
    ((closed_hullA hJ).union hV)
  refine ⟨Metric.cthickening ρ (contact J), Metric.isClosed_cthickening, h.mono_right (Metric.self_subset_cthickening _), ρ, hρ,
    fun p hp q hq => Metric.mem_cthickening_of_dist_le q p ρ _ hp ?_⟩
  rw [dist_comm]
  exact (CurveBorel.dist_le_sdist p q).trans (le_of_lt hq)

/-- `SeatA`, with the neighbourhood of the contact points added to `Z`; it stays off a given closed set `V`. -/
theorem seat_of (hJ : Fit J) (hA : Arcs J) (h1 : IsClosed P) (h2 : halfᶜ ⊆ P) (h3 : Disjoint P (J.A.mid J.i).B.area)
    (h4 : ∀ c ∈ J.midK J.i, c.trace ∩ P ⊆ halfᶜ) (h5 : IsClosed Z) (h6 : Disjoint Z (hullA J))
    (h7 : IsClosed V) (h8 : Disjoint V Z) (h9 : Disjoint (contact J) V) : ∃ Z', Z ⊆ Z' ∧ SeatA J P Z' ∧ Disjoint V Z' := by
  obtain ⟨N, n1, n2, ρ, hρ, n3⟩ := touch_set hJ hA h7 h9
  obtain ⟨n2, n4⟩ := disjoint_union_right.1 n2
  have hBe : (J.box .free).F.box = (J.A.mid J.i).B := hJ.box.box
  exact ⟨Z ∪ N, subset_union_left, ⟨h1, h2, hBe ▸ h3, fun c hc _ => inter_subset_left.trans (h4 c hc), h5.union n1,
    disjoint_union_left.2 ⟨h6, n2⟩, ρ, hρ, fun c hc _ p hp hc' hn =>
      inter_subset_left.trans ((n3 p ⟨⟨⟨c, hc, hp⟩, hc'⟩, hn⟩).trans subset_union_right)⟩,
    disjoint_union_right.2 ⟨h8, n4.symm⟩⟩

end Lib.N11_4Awa
end IGBlueprint
