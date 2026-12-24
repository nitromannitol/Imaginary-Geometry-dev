import IGBlueprint.Lib.N79_1RulWstCut
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Step 1b of 79.1, `StopRun`: the path up to the stop is the trace of its driving function

`trace_of_hull`: for an injective path the path in its capacity clock is a generating trace of the driving function, up to the stop.
`eta_eq`: two generating traces of the same driving function are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint
open IGBlueprint.Lib.N29_4Fin (Kf cap_cont cap_mono cap_zero)
open IGBlueprint.Lib.N29_8Fin (cap_strict)
open InteractingSLE

variable {X : HalfPath} {c : ℝ≥0} {Q : ℝ≥0 → ℝ}

/-- **The path is the trace of its driving function**, in the capacity clock up to the stop. -/
theorem trace_of_hull (ha : X.valid) (hi : Function.Injective X.η)
    (hK : ∀ t ≤ c, Kf X t = QuantumZipper.fwdHull (fun r : ℝ => Q r.toNNReal) (X.cap t)) :
    ∃ β : ℝ≥0 → ℂ, IsGeneratingTrace Q (X.cap c : ℝ≥0∞) β ∧ ∀ t ≤ c, β (X.cap t) = X.η t := by
  have hm := cap_strict ha hi
  have hc := cap_cont ha
  set g : ℝ≥0 → ℝ≥0 := Function.invFunOn X.cap (Icc 0 c) with hg
  have hgc : ∀ t ≤ c, g (X.cap t) = t := fun t ht =>
    hm.injective.injOn.leftInvOn_invFunOn (show t ∈ Icc 0 c from ⟨zero_le, ht⟩)
  have himg : ∀ t ≤ c, X.cap '' Icc 0 t = Icc 0 (X.cap t) := fun t ht => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨zero_le, hm.monotone hs.2⟩
    · have := intermediate_value_Icc (zero_le (a := t)) hc.continuousOn
      rwa [cap_zero ha] at this
  have hβ : ∀ t ≤ c, (X.η ∘ g) (X.cap t) = X.η t := fun t ht => by rw [Function.comp_apply, hgc t ht]
  have him : ∀ t ≤ c, (X.η ∘ g) '' Icc 0 (X.cap t) = X.η '' Icc 0 t := fun t ht => by
    rw [← himg t ht, ← image_comp]
    exact image_congr fun s hs => hβ s (hs.2.trans ht)
  refine ⟨X.η ∘ g, ⟨?_, ?_, fun u hu => ?_⟩, hβ⟩
  · have := hβ 0 zero_le
    rwa [cap_zero ha, ha.2.1] at this
  · have e : {u : ℝ≥0 | (u : ℝ≥0∞) ≤ X.cap c} = X.cap '' Icc 0 c := by
      rw [himg c le_rfl]; ext u; simp
    rw [e, continuousOn_iff_isClosed]
    intro C hC
    refine ⟨X.cap '' (Icc 0 c ∩ X.η ⁻¹' C), ((isCompact_Icc.inter_right (hC.preimage ha.1)).image hc).isClosed, ?_⟩
    ext u
    constructor
    · rintro ⟨h1, t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht, by have h2 : (X.η ∘ g) (X.cap t) ∈ C := h1; rwa [hβ t ht.2] at h2⟩, rfl⟩, t, ht, rfl⟩
    · rintro ⟨⟨t, ⟨ht, h1⟩, rfl⟩, h2⟩
      exact ⟨by show (X.η ∘ g) (X.cap t) ∈ C; rw [hβ t ht.2]; exact h1, h2⟩
  · have hu' : u ∈ X.cap '' Icc 0 c := by
      rw [himg c le_rfl]; exact ⟨zero_le, by exact_mod_cast hu.le⟩
    obtain ⟨t, ht, rfl⟩ := hu'
    rw [← hK t ht.2, him t ht.2]
    exact isFilling_fillH (isCompact_Icc.image ha.1)

/-- **A path before the stop is on the trace of each stage with the same driving function.** -/
theorem eta_eq (ha : X.valid) (hi : Function.Injective X.η) (h0 : 0 < c) (hQ0 : Q 0 = 0) (hQ : Continuous Q)
    (hK : ∀ t ≤ c, Kf X t = QuantumZipper.fwdHull (fun r : ℝ => Q r.toNNReal) (X.cap t))
    {Y : Stage} (hY : Y.generated) (hYc : Continuous Y.W) (hY0 : Y.W 0 = 0) (hl : (X.cap c : ℝ≥0∞) ≤ Y.life)
    (hW : ∀ u : ℝ≥0, u < X.cap c → Y.W u = Q u) : ∀ t ≤ c, X.η t = Y.η (X.cap t) := by
  have hm := cap_strict ha hi
  obtain ⟨β, hβ, he⟩ := trace_of_hull ha hi hK
  have h1 : ∀ t < c, X.η t = Y.η (X.cap t) := fun t ht => by
    have h2 : (X.cap t : ℝ≥0∞) < X.cap c := by exact_mod_cast hm ht
    rw [← he t ht.le, ← LP.traceAt_eq_of_isGeneratingTrace hβ hQ.continuousOn hQ0 h2,
      ← LP.traceAt_eq_of_isGeneratingTrace hY.1 hYc.continuousOn hY0 (h2.trans_le hl)]
    exact LP.traceAt_congr fun r hr => (hW r (hr.trans_lt (hm ht))).symm
  have h3 : IsClosed {t | X.η t = Y.η (X.cap t)} :=
    isClosed_eq ha.1 ((N2_5.continuous_eta_of_generated hY).comp (cap_cont ha))
  have h4 : closure (Iio c) = Iic c := closure_Iio' ⟨0, h0⟩
  intro t ht
  have h5 : closure (Iio c) ⊆ {t | X.η t = Y.η (X.cap t)} := h3.closure_subset_iff.2 h1
  exact h5 (h4 ▸ ht)

end IGBlueprint.Lib.N79_1RulWst
