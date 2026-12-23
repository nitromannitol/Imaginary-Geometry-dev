import IGBlueprint.Lib.N36_2FinVisRay
import IGBlueprint.Lib.N36_2FinVisPol
import IGBlueprint.Lib.N36_2FinMkt

/-!
# Node 36.2, step `VisitStep`: a point of the half-plane which no ray hits is visited once

`once_of`: let `x` be the image of `v` in the disk at a mark. If `x` is not a mark and if no ray from a mark hits `x` before it leaves a small
window in the disk, then the traversal of the disk visits `v` once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr seeds)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N31_7Fin (Fork)

local notation "I" => unitInterval

/-- The first visit of a point by a contour. -/
theorem first_visit {c : Contour} (hc : c.proper) {x : ℂ} {t : ℝ} (ht : c.η t = x) : ∃ t₀ ≤ t, c.η t₀ = x ∧ ∀ s < t₀, c.η s ≠ x := by
  have h1 : IsClosed {s | c.η s = x} := isClosed_eq hc.1 continuous_const
  have h2 : Tendsto c.η atBot (Bornology.cobounded ℂ) := by
    have h := (N24_5.tendsto_cobounded_of_pt (hc.2.1.comp tendsto_neg_atTop_atBot)).comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, neg_neg] using h
  have h3 : BddBelow {s | c.η s = x} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h2 (Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := x))))
    refine ⟨a, fun s hs => ?_⟩
    by_contra h
    exact ha s (not_le.1 h).le hs
  have hne : {s | c.η s = x}.Nonempty := ⟨t, ht⟩
  exact ⟨_, csInf_le h3 ht, h1.csInf_mem hne h3, fun s hs h => absurd (csInf_le h3 h) (not_le.2 hs)⟩

/-- **No visit, or one visit.** -/
theorem twice_hit {k : ℝ} {e e' : ℂ → PlaneRay} {c : Contour} {q : ℕ → ℂ} {D : Set ℂ} {u : ℂ} (hq : Sites q u)
    (W : World k e e' (seeds 0)) (F : Full e e' (seeds 0) c c.through)
    (f1 : ∀ v ∈ seeds 0, Fork (pth e v) (pth e)) (f2 : ∀ v ∈ seeds 0, Fork (pth e' v) (pth e')) (hD : IsOpen D) {x : ℂ} (hx : x ∈ D)
    (hxq : x ∉ range q)
    (r1 : ∀ (i : RatIx (univ : Set ℂ)) m, closure (points (ratW _ i).2) ⊆ D → q m ∈ points (ratW _ i).1 → pt x ∉ (stp (e (q m)) (ratW _ i).1 (q m)).trace)
    (r2 : ∀ (i : RatIx (univ : Set ℂ)) m, closure (points (ratW _ i).2) ⊆ D → q m ∈ points (ratW _ i).1 → pt x ∉ (stp (e' (q m)) (ratW _ i).1 (q m)).trace)
    {t₁ t₂ : ℝ} (h1 : c.η t₁ = x) (h2 : c.η t₂ = x) : t₁ = t₂ := by
  wlog h12 : t₁ < t₂ generalizing t₁ t₂
  · rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact absurd h h12
    · exact h
    · exact (this h2 h1 h).symm
  exfalso
  have d0 : (0 : ℂ) ∈ dyadicSeeds ⊤ := N32_2Fin.zero_mem_dy
  have hsq : seeds 0 ⊆ range q := insert_subset (hq.dy d0) hq.dy
  obtain ⟨t₀, ht, h3, h4⟩ := first_visit F.area.1 h1
  obtain ⟨i, a1, a2⟩ := (ratW_basis (univ : Set ℂ)).ex {x} D isCompact_singleton isConnected_singleton hD (singleton_subset_iff.2 hx) (subset_univ _)
  have hP := (ratW_basis (univ : Set ℂ)).pair i
  have hO : points (ratW (univ : Set ℂ) i).1 ∈ 𝓝 x := (ratW (univ : Set ℂ) i).1.isOpen.mem_nhds (singleton_subset_iff.1 a1)
  obtain ⟨m, hm, hmO, hp⟩ := twice_ray W (subset_insert _ _) F f1 f2 (fun h => hxq (hsq h)) (ht.trans_lt h12) h3 h2 h4 hO
  obtain ⟨n, rfl⟩ := hsq hm
  rcases hp with hp | hp
  · exact r1 i n a2 hmO (trace_stp (W.nL _ hm) hmO hP.ins.1 hp)
  · exact r2 i n a2 hmO (trace_stp (W.nR _ hm) hmO hP.ins.1 hp)

theorem fw_pt {c : Contour} {z x : ℂ} {r : ℝ} (h : fw c z r = pt x) : r < 1 ∧ c.η (c.through z + r / (1 - r)) = x := by
  unfold fw at h
  split_ifs at h with h1
  · exact ⟨h1, OnePoint.coe_injective h⟩
  · exact absurd h.symm (OnePoint.coe_ne_infty x)

/-- **The visits in the disk are visits in the plane.** -/
theorem once_of {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {j : ℕ} {l : Lens} (G : Geo k q L R c)
    (hl : l.atWalls k (wls (L j) (R j)) .right) {v x : ℂ} (hv : v ∈ H) (hx : l.chartAt (q j) (pt v) = pt x)
    (hu : ∀ t₁ t₂, c.η t₁ = x → c.η t₂ = x → t₁ = t₂) : Once (tvl c q j l) v := by
  obtain ⟨g, K⟩ := link G hl
  have hh : pt v ∈ half := half_mem.2 hv
  obtain ⟨s, hs, he⟩ : pt v ∈ (tvl c q j l).trace := by rw [K.trace]; exact subset_closure hh
  refine ⟨s, ⟨hs, he⟩, fun s' hs' => ?_⟩
  have h1 : fw c (q j) (g ⟨s, hs⟩) = pt x := ((K.run_iff hh ⟨s, hs⟩).1 he).trans hx
  have h2 : fw c (q j) (g ⟨s', hs'.1⟩) = pt x := ((K.run_iff hh ⟨s', hs'.1⟩).1 hs'.2).trans hx
  obtain ⟨a1, a2⟩ := fw_pt h1
  obtain ⟨b1, b2⟩ := fw_pt h2
  have h3 := add_left_cancel (hu _ _ a2 b2)
  have h4 : ((g ⟨s, hs⟩ : I) : ℝ) = g ⟨s', hs'.1⟩ := by
    rw [div_eq_div_iff (sub_pos.2 a1).ne' (sub_pos.2 b1).ne'] at h3
    linarith
  exact (congrArg Subtype.val (K.mono.injective (Subtype.ext h4))).symm

end IGBlueprint.Lib.N36_2Fin
