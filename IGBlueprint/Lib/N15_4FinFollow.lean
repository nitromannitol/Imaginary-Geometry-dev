import IGBlueprint.Lib.N6_3FinMeet

/-!
# Node 15.4: the second line follows the holder up to its landing

**`follow_contact`**: let two available paths agree as curves after each contact, the second one
ending at the pole. If they meet at a point visited by the simple first curve at a time `σ < T`, and
if `S` contains the first curve up to `T` and the second curve up to the contact, then the second
curve visits the point of the first curve at the time `T`, and before this visit it stays in `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N6_3Fin

local notation "I" => unitInterval

/-- A completed trace is at the pole only at its end. -/
theorem run_ne_pole {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ)
    (hL : 0 < Curve.clock (rawOf (ctFun η ζ)) 1) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    (completedTrace η ζ).run v ≠ pole := by
  obtain ⟨u, hu⟩ := Phi_surj (rawOf (ctFun η ζ)) hL ⟨v, hv.1, hv.2.le⟩
  have hvu : v = ((Phi (rawOf (ctFun η ζ)) u : I) : ℝ) := by rw [hu]
  have h1 : (completedTrace η ζ).run v = ctFun η ζ u := by
    rw [hvu]; exact run_Phi (continuousOn_ctFun hr) hL u
  have hu1 : (u : ℝ) < 1 := by
    refine lt_of_le_of_ne u.2.2 fun h => ?_
    have e : u = 1 := Subtype.ext h
    rw [e, Phi_one _ hL] at hvu
    exact hv.2.ne hvu
  rw [h1]
  show (if (u : ℝ) < 1 then _ else _) ≠ pole
  rw [ite_eq_left hu1]
  exact OnePoint.coe_ne_infty _

/-- **The second line follows the first one from the contact to the time `T`.** -/
theorem follow_contact {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} (h₁ : Regular η₁ ζ₁)
    (h₂ : Regular η₂ ζ₂)
    (hag : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ → (t : ℝ≥0∞) ≤ ζ₂ → η₁ s = η₂ t →
      InteractingSLE.AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t)
    (hs : (completedTrace η₁ ζ₁).Simple) (hfin : (completedTrace η₂ ζ₂).finish = pole)
    {σ τ T : ℝ} (hσ : 0 < σ) (hσT : σ < T) (hT : T < 1) (hτ : τ ∈ I)
    (he : (completedTrace η₁ ζ₁).run σ = (completedTrace η₂ ζ₂).run τ)
    (hB0 : (completedTrace η₂ ζ₂).run τ ≠ (completedTrace η₂ ζ₂).start) {S : Set Sph}
    (hS1 : ∀ s ∈ Icc 0 T, (completedTrace η₁ ζ₁).run s ∈ S)
    (hS2 : ∀ s ∈ Icc 0 τ, (completedTrace η₂ ζ₂).run s ∈ S) :
    ∃ t ∈ I, (completedTrace η₂ ζ₂).run t = (completedTrace η₁ ζ₁).run T ∧
      ∀ v ∈ Icc 0 t, (completedTrace η₂ ζ₂).run v ∈ S := by
  set c := completedTrace η₁ ζ₁ with hc
  set d := completedTrace η₂ ζ₂ with hd
  have hσI : σ ∈ I := ⟨hσ.le, (hσT.trans hT).le⟩
  have hTI : T ∈ I := ⟨(hσ.trans hσT).le, hT.le⟩
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hL₁ := clock_pos_of_run (continuousOn_ctFun h₁) hσI (fun h => hσ.ne' (hs hσI h0I h))
  have hL₂ := clock_pos_of_run (continuousOn_ctFun h₂) hτ hB0
  have hp : c.run σ ≠ pole := run_ne_pole h₁ hL₁ ⟨hσ.le, hσT.trans hT⟩
  have hpT : c.run T ≠ pole := run_ne_pole h₁ hL₁ ⟨hTI.1, hT⟩
  obtain ⟨s₀, hs₀, hs₀e, hs₀l, -⟩ := time_of_run h₁ hL₁ hσI hp
  obtain ⟨s₁, hs₁, hs₁e, hs₁l, -⟩ := time_of_run h₁ hL₁ hTI hpT
  obtain ⟨t₀, ht₀, ht₀e, ht₀l, ht₀r⟩ := time_of_run h₂ hL₂ hτ (he ▸ hp)
  have hs01 : s₀ < s₁ := by
    by_contra hle
    obtain ⟨τ', hτ', h'⟩ := hs₀l s₁ (not_lt.1 hle)
    have := hs ⟨hτ'.1, hτ'.2.trans hσI.2⟩ hTI (h'.trans hs₁e.symm)
    linarith [hτ'.2]
  have hst : η₁ s₀ = η₂ t₀ := OnePoint.coe_injective (hs₀e.symm.trans (he.trans ht₀e))
  obtain ⟨a, c', ha₀, haζ, hc₀, hcζ, hac, e, hee⟩ := hag s₀ t₀ hs₀ ht₀ hst
  have hζ₂ := life_top_of_finish h₂ hL₂ hfin
  have ha : (s₁ : ℝ≥0∞) ≤ a := by
    rcases hac with h | h
    · rw [h]; exact hs₁
    · rw [top_of_iso e.symm (h.trans hζ₂) ha₀]; exact le_top
  -- the contact time of the landing on the second path
  set t₁ := e ⟨s₁, hs01.le, ha⟩ with ht₁
  have hval : η₂ t₁ = η₁ s₁ := hee ⟨s₁, hs01.le, ha⟩
  have ht₁ζ : ((t₁ : ℝ≥0) : ℝ≥0∞) ≤ ζ₂ := t₁.2.2.trans hcζ
  obtain ⟨u, hu, hue⟩ := ht₀r t₁ t₁.2.1 ht₁ζ
  -- the first visit
  have hK : IsCompact (I ∩ d.run ⁻¹' {c.run T}) :=
    isCompact_Icc.of_isClosed_subset
      ((N1_2.continuousOn_run d).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨t', ht', hmin⟩ := hK.exists_isLeast
    ⟨u, ⟨hτ.1.trans hu.1, hu.2⟩, by
      show d.run u = c.run T
      rw [hue, hval, hs₁e]⟩
  refine ⟨t', ht'.1, ht'.2, fun v hv => ?_⟩
  rcases hv.2.eq_or_lt with hvt | hvt
  · rw [hvt, show d.run t' = c.run T from ht'.2]
    exact hS1 T ⟨hTI.1, le_rfl⟩
  have hvI : v ∈ I := ⟨hv.1, hv.2.trans ht'.1.2⟩
  obtain ⟨r, hr, hre, hrl, -⟩ := time_of_run h₂ hL₂ hvI
    (run_ne_pole h₂ hL₂ ⟨hv.1, hvt.trans_le ht'.1.2⟩)
  have hrt : r < t₁ := by
    by_contra hle
    obtain ⟨τ', hτ', h'⟩ := hrl t₁ (not_lt.1 hle)
    have h3 : d.run τ' = c.run T := by rw [h', hval, hs₁e]
    have := hmin ⟨⟨hτ'.1, hτ'.2.trans hvI.2⟩, h3⟩
    linarith [hτ'.2]
  rw [hre]
  rcases le_total r t₀ with h | h
  · obtain ⟨τ', hτ', h'⟩ := ht₀l r h
    rw [← h']
    exact hS2 τ' hτ'
  · have hrc : (r : ℝ≥0∞) ≤ c' := (ENNReal.coe_le_coe.2 hrt.le).trans t₁.2.2
    set s := e.symm ⟨r, h, hrc⟩ with hsdef
    have h3 : η₂ r = η₁ s := by
      have := hee s
      rw [hsdef, e.apply_symm_apply] at this
      exact this
    have h4 : (s : ℝ≥0) ≤ s₁ := by
      have h5 : s ≤ ⟨s₁, hs01.le, ha⟩ := by
        rw [hsdef, OrderIso.symm_apply_le]
        exact hrt.le
      exact h5
    obtain ⟨σ', hσ', h'⟩ := hs₁l s h4
    rw [h3, ← h']
    exact hS1 σ' hσ'

end IGBlueprint.Lib.N15_4Fin
