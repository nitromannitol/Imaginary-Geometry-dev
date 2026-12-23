import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N17_2Window

/-!
# Node 36.2: curves with dense single visits

`first_eq`: the first time of a point which is visited once. `near`: near a point which is visited once the curve is at each point at
nearby times only. `dense_visits`: each dense list of points which are visited once has dense times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint

variable {A : Curve}

theorem cont (A : Curve) : Continuous A.run := N17_2Window.continuous_run A

theorem half_mem {v : ℂ} : pt v ∈ half ↔ v ∈ H := by
  constructor
  · rintro ⟨w, hw, h⟩
    rwa [← OnePoint.coe_injective h]
  · exact fun h => ⟨v, h, rfl⟩

theorem first_eq {x : Sph} {t : ℝ} (h : A.times x = {t}) : A.firstTime {x} = t := by
  have ht : t ∈ A.times x := by rw [h]; rfl
  have e : insert 1 {s ∈ unitInterval | A.run s ∈ ({x} : Set Sph)} = {1, t} := by
    have : {s ∈ unitInterval | A.run s ∈ ({x} : Set Sph)} = A.times x := rfl
    rw [this, h]
  unfold Curve.firstTime
  rw [e]
  refine IsLeast.csInf_eq ⟨Or.inr rfl, ?_⟩
  rintro s (rfl | rfl)
  · exact ht.1.2
  · exact le_rfl

theorem times_of_once {v : ℂ} (h : Once A v) : A.times (pt v) = {A.firstTime {pt v}} := by
  obtain ⟨t, ht, hu⟩ := h
  have : A.times (pt v) = {t} := Set.eq_singleton_iff_unique_mem.2 ⟨ht, hu⟩
  rw [first_eq this, this]

theorem once_of_times {v : ℂ} {t : ℝ} (h : A.times (pt v) = {t}) : Once A v := by
  refine ⟨t, by rw [h]; rfl, fun s hs => ?_⟩
  rw [h] at hs; exact hs

theorem first_mem {v : ℂ} (h : Once A v) : A.firstTime {pt v} ∈ unitInterval ∧ A.run (A.firstTime {pt v}) = pt v := by
  have : A.firstTime {pt v} ∈ A.times (pt v) := by rw [times_of_once h]; rfl
  exact this

/-- **Near a point which is visited once** the curve is at each point at nearby times only. -/
theorem near {v : ℂ} {t ε : ℝ} (hv : v ∈ H) (h : A.times (pt v) = {t}) (hε : 0 < ε) :
    ∃ O : Set ℂ, IsOpen O ∧ v ∈ O ∧ O ⊆ H ∧ ∀ w ∈ O, ∀ s ∈ A.times (pt w), |s - t| < ε := by
  set C : Set ℝ := unitInterval ∩ {r | ε ≤ |r - t|} with hC
  have hCc : IsCompact C := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have h1 : IsClosed (A.run '' C) := (hCc.image (cont A)).isClosed
  have hv1 : pt v ∉ A.run '' C := by
    rintro ⟨r, hr, e⟩
    have : r ∈ A.times (pt v) := ⟨hr.1, e⟩
    rw [h] at this
    have h2 : ε ≤ |r - t| := hr.2
    rw [mem_singleton_iff.1 this, sub_self, abs_zero] at h2
    linarith
  refine ⟨H ∩ pt ⁻¹' (A.run '' C)ᶜ, ?_, ⟨hv, hv1⟩, inter_subset_left, fun w hw s hs => ?_⟩
  · refine IsOpen.inter ?_ (h1.isOpen_compl.preimage OnePoint.continuous_coe)
    have : H = {z : ℂ | 0 < z.im} := rfl
    rw [this]; exact isOpen_lt continuous_const Complex.continuous_im
  · by_contra hn
    exact hw.2 ⟨s, ⟨hs.1, not_lt.1 hn⟩, hs.2⟩

/-- **Each dense list of points which are visited once has dense times.** -/
theorem dense_visits {z : SeedList} (h : Sparse A) (hz : inHalf z) (h1 : ∀ i, Once A (z i)) : A.denseVisits z := by
  refine ⟨h1, fun s hs => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨t, ⟨v, hv, ht⟩, hst⟩ := Metric.mem_closure_iff.1 (h.2 hs) (ε/2) (by positivity)
  obtain ⟨O, hO, hvO, -, hn⟩ := near hv ht (half_pos hε)
  have hv2 : v ∈ closure (range z) := hz.1.2 (by
    show v ∈ points hWin
    exact hv)
  obtain ⟨_, hw, i, rfl⟩ := mem_closure_iff.1 hv2 O hO hvO
  refine ⟨_, ⟨i, rfl⟩, ?_⟩
  have h3 := hn _ hw _ (first_mem (h1 i))
  calc dist s (A.firstTime {pt (z i)}) ≤ dist s t + dist t (A.firstTime {pt (z i)}) := dist_triangle _ _ _
    _ < ε/2 + ε/2 := add_lt_add hst (by rw [dist_comm]; exact h3)
    _ = ε := by ring

end IGBlueprint.Lib.N36_2Fin
