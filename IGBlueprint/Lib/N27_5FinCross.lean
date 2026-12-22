import IGBlueprint.Lib.N27_3FinRef
import IGBlueprint.Lib.N27_5FinGap

/-!
# Node 27.5: after a crossing the later contacts are one-sided

`side_in_chart`: in a chart of a domain onto the half-plane in which a curve is a piece of a proper
curve `γ`, points of the closed left (right) side of `γ` lie on the left (right) of the curve in every
straightening. `later_left`, `later_right`: after the first contact of a crossing pair, the crossing
path stays on the left of the receiver, near each later contact. `later_order`: the contacts of a
crossing pair occur in one order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open InteractingSLE
open InteractingSLE.Supp9B (IsProperCurve leftSide rightSide seedLine closedRightSide)
open InteractingSLE.Restart (IsPathGood)

/-- **Sides of a curve, read in a chart where it is a piece of a proper curve.** -/
theorem side_in_chart {D : Set ℂ} (hD : IsOpen D) {φ : ℂ → ℂ} (hφ : BijOn φ D H)
    (hφd : DifferentiableOn ℂ φ D) {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0)
    {ρ : ℝ → ℂ} {σ : ℝ → ℝ≥0} {s d : ℝ} (hρ : ContinuousOn ρ (Icc (s - d) (s + d)))
    (hρD : ∀ u ∈ Icc (s - d) (s + d), ρ u ∈ D ∧ φ (ρ u) = γ (σ u))
    (hσ : StrictMonoOn σ (Icc (s - d) (s + d))) {f : Flattening} (hf : PairLift univ f.F f.L)
    (hS : Straight f.F ρ s d) :
    ∀ᶠ z in 𝓝 (ρ s), z ∈ D ∧ (φ z ∈ closedLeftSide γ → 0 ≤ (f.F z).im) ∧
      (φ z ∈ closedRightSide γ → (f.F z).im ≤ 0) := by
  set ψ := Function.invFunOn φ D with hψ
  have hψφ : ∀ z ∈ D, ψ (φ z) = z := fun z hz => hφ.injOn.leftInvOn_invFunOn hz
  have hφψ : ∀ w ∈ H, φ (ψ w) = w := fun w hw => Function.invFunOn_eq (hφ.surjOn hw)
  have hψD : ∀ w ∈ H, ψ w ∈ D := fun w hw => Function.invFunOn_mem (hφ.surjOn hw)
  have hψd : DifferentiableOn ℂ ψ H := by
    have := SmallGammaGeodesics.CC.differentiableOn_leftInv hD hφd hφ.injOn hψφ
    rwa [hφ.image_eq] at this
  have hψi : InjOn ψ H := fun w hw w' hw' he => by rw [← hφψ w hw, he, hφψ w' hw']
  have hHc : Convex ℝ (H : Set ℂ) := convex_halfSpace_im_gt 0
  obtain ⟨ℓ, hℓ⟩ := N29_5Fin.exists_pairLift hHc isOpen_H ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
    Subset.rfl subset_closure hψd hψd.continuousOn hψi
  have hch : IsChart ψ ℓ := ⟨hψi, hψd.continuousOn, hℓ⟩
  have hd := hS.pos
  have hsI : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  -- the global straightening of the proper curve
  obtain ⟨F₀, hP, hline, hmono, hL, hR⟩ := N27_4Fin.exists_flat hγ h0
  set α : ℝ → ℂ := φ ∘ ρ with hα
  have hαγ : ∀ u ∈ Icc (s - d) (s + d), α u = seedLine γ (σ u) := fun u hu => by
    rw [Supp9B.seedLine_coe]; exact (hρD u hu).2
  have him : ∀ u ∈ Icc (s - d) (s + d), (F₀.F (α u)).im = 0 := fun u hu => by
    rw [hαγ u hu]; exact hline _
  obtain ⟨r1, r2, r3⟩ := recentre hP (him s hsI)
  set G := F₀.F.trans (Homeomorph.addRight (-F₀.F (α s))) with hG
  have hGS : Straight G α s d := by
    refine ⟨hd, ?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · show F₀.F (α s) + -F₀.F (α s) = 0
      ring
    · simp only [r3, hαγ u hu, hαγ v hv]
      exact sub_lt_sub_right (hmono (NNReal.coe_lt_coe.2 (hσ hu hv huv))) _
    · rw [r2]; exact him u hu
  have hαc : ContinuousOn α (Icc (s - d) (s + d)) :=
    hφd.continuousOn.comp hρ fun u hu => (hρD u hu).1
  have hαH : ∀ u ∈ Icc (s - d) (s + d), α u ∈ H := fun u hu => hφ.mapsTo (hρD u hu).1
  have hψα : ∀ u ∈ Icc (s - d) (s + d), ψ (α u) = ρ u := fun u hu => hψφ _ (hρD u hu).1
  have hfS : Straight (f.F ∘ ψ) α s d := by
    refine ⟨hd, ?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · show f.F (ψ (α s)) = 0
      rw [hψα s hsI]; exact hS.zero
    · show (f.F (ψ (α u))).re < (f.F (ψ (α v))).re
      rw [hψα u hu, hψα v hv]; exact hS.mono hu hv huv
    · show (f.F (ψ (α u))).im = 0
      rw [hψα u hu]; exact hS.real u hu
  have hHn : H ∈ 𝓝 (α s) := isOpen_H.mem_nhds (hαH s hsI)
  have hψc : ContinuousAt ψ (α s) := hψd.continuousOn.continuousAt hHn
  have hside := same_side r1 (hch.comp hf) hHn (f.F.continuous.comp_continuousOn hψd.continuousOn) hGS hfS
    hαc (by
      have h1 := hS.on_arc hρ
      rw [← hψα s hsI] at h1
      filter_upwards [hψc h1, hHn] with z hz hzH h2
      obtain ⟨u, hu, hue⟩ := hz h2
      have : z = α u := by rw [← hφψ z hzH, ← hue]; rfl
      rw [this]; exact hGS.real u hu)
  have hDn : D ∈ 𝓝 (ρ s) := hD.mem_nhds (hρD s hsI).1
  have hφc : ContinuousAt φ (ρ s) := hφd.continuousOn.continuousAt hDn
  filter_upwards [hDn, hφc.eventually hside] with z hz h1
  have h2 : (f.F ∘ ψ) (φ z) = f.F z := by show f.F (ψ (φ z)) = _; rw [hψφ z hz]
  rw [h2, r2] at h1
  have hray : φ z ∈ seedRayClosure γ → (F₀.F (φ z)).im = 0 := fun h => by
    obtain ⟨t, ht⟩ := Supp9B.seedLine_surj h0 h
    rw [← ht]; exact hline t
  refine ⟨hz, fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact (h1.1.1 (hL _ h)).le
    · by_contra! h3
      have := h1.2.2 h3
      rw [hray h] at this; exact lt_irrefl _ this
  · rcases h with h | h
    · exact (h1.2.1 (hR _ h)).le
    · by_contra! h3
      have := h1.1.2 h3
      rw [hray h] at this; exact lt_irrefl _ this

variable {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s₀ t₀ : ℝ≥0} {x₁ x₂ : ℝ}

/-- The data of a crossing in its chart, for the later contacts. -/
structure After (η₁ η₂ : ℝ≥0 → ℂ) (ζ₁ ζ₂ : ℝ≥0∞) (s₀ t₀ : ℝ≥0) (D : Set ℂ) (φ : ℂ → ℂ)
    (γ₁ γ₂ : ℝ≥0 → ℂ) : Prop where
  isOpen : IsOpen D
  bij : BijOn φ D H
  diff : DifferentiableOn ℂ φ D
  zero₁ : γ₁ 0 = 0
  zero₂ : γ₂ 0 = 0
  dom₁ : ∀ v : ℝ≥0, 0 < v → ((s₀ + v : ℝ≥0) : ℝ≥0∞) < ζ₁ → η₁ (s₀ + v) ∈ H →
    η₁ (s₀ + v) ∈ D ∧ φ (η₁ (s₀ + v)) = γ₁ v
  dom₂ : ∀ v : ℝ≥0, 0 < v → ((t₀ + v : ℝ≥0) : ℝ≥0∞) < ζ₂ → η₂ (t₀ + v) ∈ H →
    η₂ (t₀ + v) ∈ D ∧ φ (η₂ (t₀ + v)) = γ₂ v
  ord : ∀ u v : ℝ≥0, ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζ₁ → ((t₀ + v : ℝ≥0) : ℝ≥0∞) < ζ₂ →
    HasOrderedProperCompletions γ₂ v γ₁ u

theorem exists_after (hp₁ : IsPathGood η₁ ζ₁ x₁) (hp₂ : IsPathGood η₂ ζ₂ x₂)
    (hf : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀) (hs : (s₀ : ℝ≥0∞) < ζ₁) (ht : (t₀ : ℝ≥0∞) < ζ₂)
    (hC : CrossesFromRightAt η₁ ζ₁ s₀ η₂ ζ₂ t₀) :
    ∃ D φ γ₁ γ₂, After η₁ η₂ ζ₁ ζ₂ s₀ t₀ D φ γ₁ γ₂ := by
  obtain ⟨φ, hφ, γ₁, γ₂, h₁, h₂, hord⟩ := hC
  obtain ⟨hK, hDo, hDH, hDe⟩ := active_eq hp₁ hp₂ hf.1 hf.2.1
  have hst := hf.2.2.1
  have hnr := Sec7.IsFirstContact.no_return hp₁.1 hp₂.1 hf
  set D := activeDomain η₁ s₀ η₂ t₀ with hD
  have hφc : ∀ z ∈ D, Tendsto φ (𝓝[D] z) (𝓝 (φ z)) := fun z hz => (hφ.2.1.continuousOn z hz).tendsto
  have hcl : η₁ s₀ ∈ closure D := by
    have := (h₁ 0 (by simpa using hs)).1; simpa using this
  have hne0 : (𝓝[D] (η₁ s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine ⟨D, φ, γ₁, γ₂, hDo, hφ.1, hφ.2.1, ?_, ?_, fun v h0 hv hH => ?_, fun v h0 hv hH => ?_, hord⟩
  · have h3 := (h₁ 0 (by simpa using hs)).2
    rw [add_zero] at h3
    exact tendsto_nhds_unique h3 hφ.2.2.1
  · have h3 := (h₂ 0 (by simpa using ht)).2
    rw [add_zero, ← hst] at h3
    exact tendsto_nhds_unique h3 hφ.2.2.1
  · have hm : η₁ (s₀ + v) ∈ D := by
      rw [hDe]
      refine Restart.mem_H_diff_fillH_of_mem_closure hK.isClosed hH
        (hnr.1 _ (lt_add_of_pos_right _ h0) hv.le) ?_
      exact hDe ▸ (h₁ v hv).1
    have hne : (𝓝[D] (η₁ (s₀ + v))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h₁ v hv).1
    exact ⟨hm, (tendsto_nhds_unique (h₁ v hv).2 (hφc _ hm)).symm⟩
  · have hm : η₂ (t₀ + v) ∈ D := by
      rw [hDe]
      refine Restart.mem_H_diff_fillH_of_mem_closure hK.isClosed hH
        (hnr.2 _ (lt_add_of_pos_right _ h0) hv.le) ?_
      exact hDe ▸ (h₂ v hv).1
    have hne : (𝓝[D] (η₂ (t₀ + v))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h₂ v hv).1
    exact ⟨hm, (tendsto_nhds_unique (h₂ v hv).2 (hφc _ hm)).symm⟩

variable {D : Set ℂ} {φ : ℂ → ℂ} {γ₁ γ₂ : ℝ≥0 → ℂ}

/-- The contact in the chart. -/
theorem After.contact (h : After η₁ η₂ ζ₁ ζ₂ s₀ t₀ D φ γ₁ γ₂) (hi₁ : InjOn η₁ {t | (t : ℝ≥0∞) ≤ ζ₁})
    (hi₂ : InjOn η₂ {t | (t : ℝ≥0∞) ≤ ζ₂}) (hst : η₁ s₀ = η₂ t₀) {u v : ℝ≥0}
    (hu : ((s₀ + u : ℝ≥0) : ℝ≥0∞) < ζ₁) (hv : ((t₀ + v : ℝ≥0) : ℝ≥0∞) < ζ₂) (hH : η₁ (s₀ + u) ∈ H)
    (he : η₁ (s₀ + u) = η₂ (t₀ + v)) : γ₁ u = γ₂ v := by
  have hs : (s₀ : ℝ≥0∞) ≤ ζ₁ := le_trans (ENNReal.coe_le_coe.2 le_self_add) hu.le
  have ht : (t₀ : ℝ≥0∞) ≤ ζ₂ := le_trans (ENNReal.coe_le_coe.2 le_self_add) hv.le
  rcases eq_or_ne u 0 with rfl | h1
  · rw [add_zero, hst] at he
    have : t₀ = t₀ + v := hi₂ ht hv.le he
    have hv0 : v = 0 := by simpa using this.symm
    rw [hv0, h.zero₁, h.zero₂]
  · rcases eq_or_ne v 0 with rfl | h2
    · rw [add_zero, ← hst] at he
      have : s₀ + u = s₀ := hi₁ hu.le hs he
      exact absurd (by simpa using this) h1
    · rw [← (h.dom₁ u (pos_of_ne_zero h1) hu hH).2,
        ← (h.dom₂ v (pos_of_ne_zero h2) hv (he ▸ hH)).2, he]

/-- **The contacts of a crossing pair occur in one order.** -/
theorem After.order (h : After η₁ η₂ ζ₁ ζ₂ s₀ t₀ D φ γ₁ γ₂) (hi₁ : InjOn η₁ {t | (t : ℝ≥0∞) ≤ ζ₁})
    (hi₂ : InjOn η₂ {t | (t : ℝ≥0∞) ≤ ζ₂}) (hf : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀) {s t s' t' : ℝ≥0}
    (hs : (s : ℝ≥0∞) < ζ₁) (ht : (t : ℝ≥0∞) < ζ₂) (hs' : (s' : ℝ≥0∞) < ζ₁) (ht' : (t' : ℝ≥0∞) < ζ₂)
    (hH : η₁ s ∈ H) (hH' : η₁ s' ∈ H) (he : η₁ s = η₂ t) (he' : η₁ s' = η₂ t') : s ≤ s' ↔ t ≤ t' := by
  have key : ∀ {s t s' t' : ℝ≥0}, (s : ℝ≥0∞) < ζ₁ → (t : ℝ≥0∞) < ζ₂ → (s' : ℝ≥0∞) < ζ₁ →
      (t' : ℝ≥0∞) < ζ₂ → η₁ s ∈ H → η₁ s' ∈ H → η₁ s = η₂ t → η₁ s' = η₂ t' → t < t' → s < s' := by
    intro s t s' t' hs ht hs' ht' hH hH' he he' hlt
    obtain ⟨u, rfl⟩ := exists_add_of_le (hf.2.2.2 s t hs.le ht.le he).1
    obtain ⟨v, rfl⟩ := exists_add_of_le (hf.2.2.2 _ t hs.le ht.le he).2
    obtain ⟨u', rfl⟩ := exists_add_of_le (hf.2.2.2 s' t' hs'.le ht'.le he').1
    obtain ⟨v', rfl⟩ := exists_add_of_le (hf.2.2.2 _ t' hs'.le ht'.le he').2
    have h1 := h.contact hi₁ hi₂ hf.2.2.1 hs ht hH he
    have h2 := h.contact hi₁ hi₂ hf.2.2.1 hs' ht' hH' he'
    have hU : ((s₀ + max u u' : ℝ≥0) : ℝ≥0∞) < ζ₁ := by
      rcases max_choice u u' with h3 | h3 <;> rw [h3] <;> assumption
    have hV : ((t₀ + max v v' : ℝ≥0) : ℝ≥0∞) < ζ₂ := by
      rcases max_choice v v' with h3 | h3 <;> rw [h3] <;> assumption
    obtain ⟨a, b, ha, hb, hab⟩ := h.ord _ _ hU hV
    have ha0 : a 0 = 0 := by rw [ha.2.2.2.2 0 zero_le, h.zero₂]
    have hb0 : b 0 = 0 := by rw [hb.2.2.2.2 0 zero_le, h.zero₁]
    have := Supp9B.contact_order (Supp9B.isProperCurve_of_isProperCompletion ha)
      (Supp9B.isProperCurve_of_isProperCompletion hb) (by rw [ha0]; rfl) (by rw [hb0]; rfl)
      (by rw [ha0, hb0]) hab (s := v) (s' := v') (t := u) (t' := u')
      (by rw [ha.2.2.2.2 _ (le_max_left _ _), hb.2.2.2.2 _ (le_max_left _ _), h1])
      (by rw [ha.2.2.2.2 _ (le_max_right _ _), hb.2.2.2.2 _ (le_max_right _ _), h2])
      (lt_of_add_lt_add_left hlt)
    exact add_lt_add_right this s₀
  constructor
  · intro h1
    by_contra! h2
    exact absurd (key hs' ht' hs ht hH' hH he' he h2) (not_lt.2 h1)
  · intro h1
    rcases h1.lt_or_eq with h2 | rfl
    · exact (key hs ht hs' ht' hH hH' he he' h2).le
    · exact (hi₁ hs.le hs'.le (he.trans he'.symm)).le

/-- A window of times after `a` for a rescaled clock. -/
theorem clock_window {τ : ℝ → ℝ≥0} {s d : ℝ} {r₀ : ℝ≥0}
    (hτ : StrictMonoOn τ (Icc (s - d) (s + d))) (hlo : ∀ u ∈ Icc (s - d) (s + d), r₀ < τ u) :
    StrictMonoOn (fun u => τ u - r₀) (Icc (s - d) (s + d)) := fun u hu _ hv huv =>
  tsub_lt_tsub_right_of_le (hlo u hu).le (hτ hu hv huv)

/-- **The crossing path stays on the left of the receiver near each later contact.** -/
theorem After.left (h : After η₁ η₂ ζ₁ ζ₂ s₀ t₀ D φ γ₁ γ₂) {ρ β : ℝ → ℂ} {σ τ : ℝ → ℝ≥0} {s t d : ℝ} {C : ℝ≥0}
    (hd : 0 < d) (hρc : ContinuousOn ρ (Icc (s - d) (s + d)))
    (hρ : ∀ u ∈ Icc (s - d) (s + d), ρ u = η₂ (σ u) ∧ ρ u ∈ H ∧ t₀ < σ u ∧ (σ u : ℝ≥0∞) < ζ₂)
    (hσ : StrictMonoOn σ (Icc (s - d) (s + d))) (hβc : ContinuousAt β t) (hst : ρ s = β t)
    (hβ : ∀ᶠ u in 𝓝 t, β u = η₁ (τ u) ∧ β u ∈ H ∧ s₀ < τ u ∧ τ u ≤ C ∧
      (C : ℝ≥0∞) < ζ₁) {f : Flattening}
    (hf : PairLift univ f.F f.L) (hS : Straight f.F ρ s d) :
    ∀ᶠ u in 𝓝 t, 0 ≤ (f.F (β u)).im := by
  have hsI : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have hrI : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  obtain ⟨-, -, h1, h2⟩ := hβ.self_of_nhds
  have hadd : ∀ {a b : ℝ≥0}, a < b → a + (b - a) = b := fun hab => add_tsub_cancel_of_le hab.le
  have e1 := hadd (h1.trans_le h2.1)
  have e2 := hadd (hρ _ hrI).2.2.1
  obtain ⟨a, b, ha, hb, hab⟩ := h.ord (C - s₀) (σ (s + d) - t₀) (by rw [e1]; exact h2.2)
    (by rw [e2]; exact (hρ _ hrI).2.2.2)
  have ha0 : a 0 = 0 := by rw [ha.2.2.2.2 0 zero_le, h.zero₂]
  have key := side_in_chart h.isOpen h.bij h.diff (Supp9B.isProperCurve_of_isProperCompletion ha)
    (by rw [ha0]; rfl) hρc (σ := fun u => σ u - t₀) (fun u hu => by
      obtain ⟨p1, p2, p3, p4⟩ := hρ u hu
      have e3 := hadd p3
      have := h.dom₂ (σ u - t₀) (tsub_pos_of_lt p3) (by rw [e3]; exact p4) (by rw [e3, ← p1]; exact p2)
      rw [e3, ← p1] at this
      refine ⟨this.1, this.2.trans (ha.2.2.2.2 _ (tsub_le_tsub_right ?_ _)).symm⟩
      exact hσ.monotoneOn hu hrI hu.2)
    (clock_window hσ fun u hu => (hρ u hu).2.2.1) hf hS
  rw [hst] at key
  filter_upwards [hβc.eventually key, hβ] with u h3 h4
  obtain ⟨p1, p2, p3, p4, p5⟩ := h4
  have e3 := hadd p3
  have := h.dom₁ (τ u - s₀) (tsub_pos_of_lt p3)
    (by rw [e3]; exact (ENNReal.coe_le_coe.2 p4).trans_lt p5) (by rw [e3, ← p1]; exact p2)
  rw [e3, ← p1] at this
  refine h3.2.1 ?_
  rw [this.2, ← hb.2.2.2.2 _ (tsub_le_tsub_right p4 _)]
  exact hab ⟨_, rfl⟩

/-- **The crossed path stays on the right of the crossing path near each later contact.** -/
theorem After.right (h : After η₁ η₂ ζ₁ ζ₂ s₀ t₀ D φ γ₁ γ₂) {ρ β : ℝ → ℂ} {σ τ : ℝ → ℝ≥0} {s t d : ℝ} {C : ℝ≥0}
    (hd : 0 < d) (hρc : ContinuousOn ρ (Icc (s - d) (s + d)))
    (hρ : ∀ u ∈ Icc (s - d) (s + d), ρ u = η₁ (σ u) ∧ ρ u ∈ H ∧ s₀ < σ u ∧ (σ u : ℝ≥0∞) < ζ₁)
    (hσ : StrictMonoOn σ (Icc (s - d) (s + d))) (hβc : ContinuousAt β t) (hst : ρ s = β t)
    (hβ : ∀ᶠ u in 𝓝 t, β u = η₂ (τ u) ∧ β u ∈ H ∧ t₀ < τ u ∧ τ u ≤ C ∧
      (C : ℝ≥0∞) < ζ₂) {f : Flattening}
    (hf : PairLift univ f.F f.L) (hS : Straight f.F ρ s d) :
    ∀ᶠ u in 𝓝 t, (f.F (β u)).im ≤ 0 := by
  have hsI : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have hrI : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  obtain ⟨-, -, h1, h2⟩ := hβ.self_of_nhds
  have hadd : ∀ {a b : ℝ≥0}, a < b → a + (b - a) = b := fun hab => add_tsub_cancel_of_le hab.le
  have e1 := hadd (h1.trans_le h2.1)
  have e2 := hadd (hρ _ hrI).2.2.1
  obtain ⟨a, b, ha, hb, hab⟩ := h.ord (σ (s + d) - s₀) (C - t₀)
    (by rw [e2]; exact (hρ _ hrI).2.2.2) (by rw [e1]; exact h2.2)
  have ha0 : a 0 = 0 := by rw [ha.2.2.2.2 0 zero_le, h.zero₂]
  have hb0 : b 0 = 0 := by rw [hb.2.2.2.2 0 zero_le, h.zero₁]
  have hright := Supp9B.range_subset_closedRightSide (Supp9B.isProperCurve_of_isProperCompletion ha)
    (Supp9B.isProperCurve_of_isProperCompletion hb) (by rw [ha0]; rfl) (by rw [hb0]; rfl)
    (by rw [ha0, hb0]) hab
  have key := side_in_chart h.isOpen h.bij h.diff (Supp9B.isProperCurve_of_isProperCompletion hb)
    (by rw [hb0]; rfl) hρc (σ := fun u => σ u - s₀) (fun u hu => by
      obtain ⟨p1, p2, p3, p4⟩ := hρ u hu
      have e3 := hadd p3
      have := h.dom₁ (σ u - s₀) (tsub_pos_of_lt p3) (by rw [e3]; exact p4) (by rw [e3, ← p1]; exact p2)
      rw [e3, ← p1] at this
      refine ⟨this.1, this.2.trans (hb.2.2.2.2 _ (tsub_le_tsub_right ?_ _)).symm⟩
      exact hσ.monotoneOn hu hrI hu.2)
    (clock_window hσ fun u hu => (hρ u hu).2.2.1) hf hS
  rw [hst] at key
  filter_upwards [hβc.eventually key, hβ] with u h3 h4
  obtain ⟨p1, p2, p3, p4, p5⟩ := h4
  have e3 := hadd p3
  have := h.dom₂ (τ u - t₀) (tsub_pos_of_lt p3)
    (by rw [e3]; exact (ENNReal.coe_le_coe.2 p4).trans_lt p5) (by rw [e3, ← p1]; exact p2)
  rw [e3, ← p1] at this
  refine h3.2.2 ?_
  rw [this.2, ← ha.2.2.2.2 _ (tsub_le_tsub_right p4 _)]
  exact hright ⟨_, rfl⟩

end IGBlueprint.Lib.N27_5Fin
