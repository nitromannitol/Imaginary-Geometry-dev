import IGBlueprint.Lib.N35_3MenuDefs
import IGBlueprint.Lib.N35_3Max
import IGBlueprint.Lib.N35_3SplitAt
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.SphereTopology

/-!
# Node 35.3: the advance property passes through a third target

* `advance_symm`: the advance property is symmetric.
* `advance_of_hub`: if two curves have the advance property with the curve to `w`, for every `w` in a
  dense set of targets, then they have it with each other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N35_3

theorem available_symm {U : Region} {v u : Sph} {a : Curve} {t : ℝ}
    (h : availableTogether U v u a t) : availableTogether U u v a t := by
  obtain ⟨hv, hu, A, hA, hvA, huA⟩ := h
  exact ⟨hu, hv, A, hA, huA, hvA⟩

theorem advance_symm {U : Region} {v u : Sph} {a b : Curve} (h : Advance35 U v u a b) :
    Advance35 U u v b a := by
  refine ⟨h.1.symm, fun t ht s hs he hav => ?_⟩
  obtain ⟨s', hs', t', ht', he'⟩ := h.2 s hs t ht he.symm
    ((available_congr U v u a b he.symm).2 (available_symm hav))
  exact ⟨t', ht', s', hs', he'.symm⟩

/-- From a common prefix that does not separate the targets the last common prefix is later. -/
theorem max_later {U : Region} {v w : Sph} {a c : Curve} (h : Advance35 U v w a c) {t : ℝ}
    (ht : t ∈ unitInterval) (hav : availableTogether U v w a t) :
    ∃ t' ∈ Ioc t 1, ∃ r ∈ unitInterval, a.part 0 t' = c.part 0 r ∧
      ¬ availableTogether U v w a t' := by
  obtain ⟨t', ht', r, hr, he, hn⟩ := max35 U v w a c h
  refine ⟨t', ⟨?_, ht'.2⟩, r, hr, he, hn⟩
  by_contra hc
  exact hn (available_mono U v w a ht'.1 (not_lt.1 hc) ht.2 hav)

/-- A shorter prefix of a common prefix is a common prefix. -/
theorem common_shorter {b c : Curve} {s r q : ℝ} (hs : s ∈ unitInterval) (hr : r ∈ unitInterval)
    (hq : 0 ≤ q) (hqr : q ≤ r) (he : b.part 0 s = c.part 0 r) :
    ∃ s' ∈ Icc 0 s, b.part 0 s' = c.part 0 q := by
  rcases hr.1.eq_or_lt with h0 | h0
  · have hq0 : q = r := le_antisymm hqr (h0 ▸ hq)
    exact ⟨s, ⟨hs.1, le_rfl⟩, by rw [hq0, he]⟩
  · have hx : q / r ∈ unitInterval := ⟨div_nonneg hq h0.le, (div_le_one h0).2 hqr⟩
    refine ⟨s * (q / r), ⟨mul_nonneg hs.1 hx.1, mul_le_of_le_one_right hs.1 hx.2⟩, ?_⟩
    rw [← N1_1.part_part b hs hx, he, N1_1.part_part c hr hx, mul_div_cancel₀ q h0.ne']

theorem advance_of_hub {U : Region} (hU : IsOpen U) {v u : Sph} {a b : Curve}
    (hs : a.start = b.start) {W : Set Sph}
    (hW : ∀ O : Set Sph, IsOpen O → O ⊆ U → O.Nonempty → (O ∩ W).Nonempty) {c : Sph → Curve}
    (ha : ∀ w ∈ W, Advance35 U v w a (c w)) (hb : ∀ w ∈ W, Advance35 U u w b (c w)) :
    Advance35 U v u a b := by
  refine ⟨hs, fun t ht s hs' he hav => ?_⟩
  have hav' := (available_congr U v u a b he).1 hav
  obtain ⟨hv, hu, A, ⟨z, hz, rfl⟩, hvA, huA⟩ := hav
  have hO : IsOpen (U \ (a.part 0 t).trace) := hU.sdiff (N19_2.isCompact_trace _).isClosed
  obtain ⟨w, hwA, hw⟩ := hW _ hO.connectedComponentIn
    ((connectedComponentIn_subset _ _).trans diff_subset) ⟨z, mem_connectedComponentIn hz⟩
  have hwB : w ∉ (a.part 0 t).trace := (connectedComponentIn_subset _ _ hwA).2
  have h1 : availableTogether U v w a t := ⟨hv, hwB, _, ⟨z, hz, rfl⟩, hvA, subset_closure hwA⟩
  have h2 : availableTogether U u w b s :=
    (available_congr U u w a b he).1 ⟨hu, hwB, _, ⟨z, hz, rfl⟩, huA, subset_closure hwA⟩
  obtain ⟨t₁, ht₁, r₁, hr₁, e₁, n₁⟩ := max_later (ha w hw) ht h1
  obtain ⟨s₁, hs₁, r₂, hr₂, e₂, n₂⟩ := max_later (hb w hw) hs' h2
  have ht₁' : t₁ ∈ unitInterval := ⟨ht.1.trans ht₁.1.le, ht₁.2⟩
  have hs₁' : s₁ ∈ unitInterval := ⟨hs'.1.trans hs₁.1.le, hs₁.2⟩
  rcases le_total r₁ r₂ with h12 | h12
  · obtain ⟨s', hs'', e⟩ := common_shorter hs₁' hr₂ hr₁.1 h12 e₂
    have he' : a.part 0 t₁ = b.part 0 s' := e₁.trans e.symm
    refine ⟨t₁, ht₁, s', ⟨?_, hs''.2.trans hs₁.2⟩, he'⟩
    by_contra hc
    exact n₁ ((available_congr U v w a b he').2 (available_mono U v w b hs''.1 (not_lt.1 hc) hs'.2
      ((available_congr U v w a b he).1 h1)))
  · obtain ⟨t', ht'', e⟩ := common_shorter ht₁' hr₁ hr₂.1 h12 e₁
    have he' : a.part 0 t' = b.part 0 s₁ := e.trans e₂.symm
    refine ⟨t', ⟨?_, ht''.2.trans ht₁.2⟩, s₁, hs₁, he'⟩
    by_contra hc
    exact n₂ ((available_congr U u w a b he').1 (available_mono U u w a ht''.1 (not_lt.1 hc) ht.2
      ((available_congr U u w a b he).2 h2)))

end IGBlueprint.Lib.N35_3
