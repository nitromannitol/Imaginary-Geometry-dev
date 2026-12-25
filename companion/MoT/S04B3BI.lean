import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S76WeldingData
import MoT.S04B3BC
import MoT.S04B4D

/-!
# B3b, part I: the first hit of a level by the Bessel process

`isStoppingTime_first`: the first hit of `r` by a continuous adapted path is a stopping time, if the good event is known at time zero.
`sol_after`: on one path, the Bessel path after its first hit `τ` of `r`, stopped at its first zero, is the killed solution driven by `B(τ + ·) - B(τ)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B3B

open S04B4 InteractingSLE.Bessel

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- The first hit of `r` on the good event `G`, else zero. -/
def ft (G : Set Ω) (X : ℝ≥0 → Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ≥0 := by
  classical exact if ω ∈ G then sInf {t | X t ω = r} else 0

theorem isStoppingTime_first {G : Set Ω} (hG : MeasurableSet[𝓕 0] G) {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hc : ∀ ω, Continuous (X · ω)) {r : ℝ} (hr : 0 < r) (h0 : ∀ ω ∈ G, X 0 ω = 0) (hh : ∀ ω ∈ G, ∃ t, X t ω = r) :
    IsStoppingTime 𝓕 fun ω => (ft G X r ω : WithTop ℝ≥0) := by
  intro t
  have hst := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hX hc (isClosed_Ici (a := r)) (t + 1) t
  have hGt : MeasurableSet[𝓕 t] G := 𝓕.mono (zero_le (a := t)) _ hG
  have e : {ω | (ft G X r ω : WithTop ℝ≥0) ≤ t} = Gᶜ ∪ G ∩ {ω | ((hittingBtwn X (Ici r) 0 (t + 1) ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_compl_iff, mem_inter_iff]
    by_cases hω : ω ∈ G
    · simp only [hω, not_true_eq_false, false_or, true_and, ft, ite_true]
      have hcl : IsClosed {s | X s ω = r} := isClosed_eq (hc ω) continuous_const
      constructor
      · intro h
        have h1 : X (sInf {s | X s ω = r}) ω = r := hcl.csInf_mem (hh ω hω) (OrderBot.bddBelow _)
        exact (hittingBtwn_le_of_mem zero_le (h.trans le_self_add) (show X _ ω ∈ Ici r from h1.ge)).trans h
      · intro h
        have hex : ∃ s ≤ t, r ≤ X s ω := by
          by_contra hn
          push Not at hn
          unfold hittingBtwn at h
          split_ifs at h with h2
          · obtain ⟨s, hs, hs'⟩ := h2
            have h3 : IsClosed (Icc 0 (t + 1) ∩ {i | X i ω ∈ Ici r}) := isClosed_Icc.inter (isClosed_Ici.preimage (hc ω))
            exact absurd (h3.csInf_mem ⟨s, hs, hs'⟩ (OrderBot.bddBelow _)).2 (not_le.2 (hn _ h))
          · exact absurd h (not_le.2 (lt_add_one t))
        obtain ⟨s, hs, hs'⟩ := hex
        obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (zero_le (a := s)) (hc ω).continuousOn
          (show r ∈ Icc (X 0 ω) (X s ω) from ⟨by rw [h0 ω hω]; exact hr.le, hs'⟩)
        have h4 : sInf {s | X s ω = r} ≤ u := csInf_le (OrderBot.bddBelow _) hu'
        exact h4.trans (hu.2.trans hs)
    · simp [hω, ft]
  rw [e]
  exact hGt.compl.union (hGt.inter hst)

/-- **The killed solution after the first hit**, on one path. -/
theorem sol_after {a r : ℝ} {b x : ℝ≥0 → ℝ} (h : IsBesselPath a 0 b x) {τ : ℝ≥0} (hτ : x τ = r) (hz : ∃ z, τ < z ∧ x z = 0) {b' : HalfPath}
    (hb' : ∀ s, b' s = b (τ + s) - b τ) : Sol a r b' (kl (from' x τ)) := by
  have hc := h.1
  have hy : ∀ u, from' x τ u = x (τ + u) := fun u => S04L2.toC_apply (by fun_prop) u
  set z := Lev.hitZero (from' x τ) with hzd
  have hzm : from' x τ z = 0 := by
    obtain ⟨z', h1, h2⟩ := hz
    refine (isClosed_eq (from' x τ).continuous continuous_const : IsClosed {t | from' x τ t = 0}).csInf_mem ⟨z' - τ, ?_⟩ (OrderBot.bddBelow _)
    show from' x τ _ = 0
    rw [hy, add_tsub_cancel_of_le h1.le, h2]
  have hne : ∀ s < z, from' x τ s ≠ 0 := fun s hs h1 => absurd (csInf_le (OrderBot.bddBelow _) h1 : z ≤ s) (not_le.2 hs)
  have hw : ∀ s ≤ z, kl (from' x τ) s = x (τ + s) := fun s hs => by rw [kl_apply, ← hzd, min_eq_left hs, hy]
  refine (sol_of_life (ζ := (z : ℝ≥0∞)) ?_ (fun s hs => ?_) fun s hs => ?_).1
  · rw [hw 0 zero_le, add_zero, hτ]
  · have hs : s < z := by exact_mod_cast hs
    refine ⟨?_, ?_⟩
    · rw [hw s hs.le]
      exact lt_of_le_of_ne (h.2.1 _) (by rw [← hy]; exact (hne s hs).symm)
    · have e1 := h.2.2.2.2 (τ + s)
      have e2 := h.2.2.2.2 τ
      have h3 := intervalIntegral.integral_interval_sub_left (h.intervalIntegrable_div (τ + s)) (h.intervalIntegrable_div τ)
      have h4 : ∫ u in (0 : ℝ)..s, a / kl (from' x τ) u.toNNReal = ∫ u in (τ : ℝ)..(τ + s : ℝ≥0), a / x u.toNNReal := by
        have h5 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := s) (fun u : ℝ => a / x u.toNNReal) τ
        rw [add_zero] at h5
        push_cast
        rw [← h5]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le s.coe_nonneg] at hu
        have h6 : u.toNNReal ≤ z := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hs.le
        rw [hw _ h6, Real.toNNReal_add τ.coe_nonneg hu.1, Real.toNNReal_coe]
      rw [hw s hs.le, h4, ← h3, hb']
      rw [hτ] at e2
      linarith
  · have hs : z ≤ s := by exact_mod_cast hs
    rw [kl_apply, ← hzd, min_eq_right hs, hzm]

end MoT.S04B3B
