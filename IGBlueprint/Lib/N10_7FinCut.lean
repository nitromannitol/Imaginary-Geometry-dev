import IGBlueprint.Lib.N10_7FinOut
import IGBlueprint.Lib.N9_3FinBetween

/-!
# Node 10.7: connected parts of a bank

`cut_zero`: a closed connected part of the image of the bank that contains the image of the origin and not
the image of the pole is the image of an initial interval. `cut_pole`: the same at the pole.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht Rim rim_cases rim_real rim_sub)

variable {f : SphereMap} {σ : Side} {S : Set Sph}

/-- A closed connected set in the image of the closed half-plane has a connected preimage. -/
theorem preconn_pre (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half))
    (hS : IsPreconnected S) (hsub : S ⊆ f '' closure half) :
    IsPreconnected (closure half ∩ f ⁻¹' S) := by
  let e : ↥(closure half : Set Sph) → Sph := fun p => f p
  have hce : Continuous e := continuousOn_iff_continuous_domRestrict.1 hc
  have hie : Function.Injective e := fun p q hpq => Subtype.ext (hi p.2 q.2 hpq)
  have hcl : Topology.IsClosedEmbedding e := by
    have : CompactSpace ↥(closure half : Set Sph) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    exact hce.isClosedEmbedding hie
  have hrange : S ⊆ range e := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := hsub hq
    exact ⟨⟨p, hp⟩, hpq⟩
  have h1 : IsPreconnected (e ⁻¹' S) := hcl.toIsInducing.isPreconnected_image.1
    (by rwa [image_preimage_eq_of_subset hrange])
  have h2 := h1.image (fun p : ↥(closure half : Set Sph) => (p : Sph)) continuous_subtype_val.continuousOn
  have h3 : (fun p : ↥(closure half : Set Sph) => (p : Sph)) '' (e ⁻¹' S) = closure half ∩ f ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
    · rintro ⟨h4, h5⟩
      exact ⟨⟨p, h4⟩, h5, rfl⟩
  rwa [h3] at h2

/-- **A connected part of the bank at the origin.** -/
theorem cut_zero (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hSc : IsClosed S)
    (hS : IsPreconnected S) (hsub : S ⊆ f '' Rim σ) (h0 : f (pt 0) ∈ S) (hp : f pole ∉ S) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∀ x : ℝ, 0 ≤ x → (f (realPt (σ.sign * x)) ∈ S ↔ x ≤ x₀) := by
  have hcr : Continuous fun x : ℝ => realPt (σ.sign * x) :=
    ChartChoice.continuous_realPt.comp (continuous_const.mul continuous_id)
  have hg : ContinuousOn (fun x : ℝ => f (realPt (σ.sign * x))) (Ici 0) :=
    hc.comp hcr.continuousOn fun x _ => realPt_mem _
  set T : Set ℝ := Ici 0 ∩ (fun x : ℝ => f (realPt (σ.sign * x))) ⁻¹' S with hT
  have hTc : IsClosed T := hg.preimage_isClosed_of_isClosed isClosed_Ici hSc
  have hT0 : (0 : ℝ) ∈ T := ⟨mem_Ici.2 le_rfl, by
    show f (realPt (σ.sign * 0)) ∈ S
    rwa [mul_zero, realPt_zero]⟩
  have hTb : BddAbove T := by
    have h1 : Tendsto (fun x : ℝ => f (realPt (σ.sign * x))) atTop (𝓝 (f pole)) :=
      (hc pole (rim_sub σ (Or.inr (Or.inl rfl)))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨far_pole σ, Eventually.of_forall fun z => realPt_mem _⟩)
    obtain ⟨b, hb⟩ := eventually_atTop.1 (h1.eventually (hSc.isOpen_compl.mem_nhds hp))
    exact ⟨b, fun x hx => not_lt.1 fun h => hb x h.le hx.2⟩
  have hpre : ∀ p ∈ closure half ∩ f ⁻¹' S, ∃ x : ℝ, 0 ≤ x ∧ p = realPt (σ.sign * x) := by
    rintro p ⟨hp1, hp2⟩
    obtain ⟨q, hq, e⟩ := hsub hp2
    have e1 := hi (rim_sub σ hq) hp1 e
    rw [← e1]
    rcases rim_cases hq with e2 | ⟨x, hx, e2⟩
    · rw [e2] at e; exact absurd (e ▸ hp2) hp
    · exact ⟨σ.sign * x, hx, by rw [sgn]; exact e2⟩
  have hTp : IsPreconnected T := by
    have h1 := preconn_pre hc hi hS (hsub.trans (image_mono (rim_sub σ)))
    have h2 := h1.image (fun p : Sph => σ.sign * (value p).re) fun p hp => by
      obtain ⟨x, -, rfl⟩ := hpre p hp
      exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
        (N1_1.continuousAt_value _))).continuousWithinAt
    have h3 : (fun p : Sph => σ.sign * (value p).re) '' (closure half ∩ f ⁻¹' S) = T := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hpre p hp
        have h4 : σ.sign * (value (realPt (σ.sign * z))).re = z := sgn σ z
        show σ.sign * (value (realPt (σ.sign * z))).re ∈ T
        rw [h4]
        exact ⟨hz, hp.2⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨realPt (σ.sign * x), ⟨realPt_mem _, hx'⟩, sgn σ x⟩
    rwa [h3] at h2
  refine ⟨sSup T, le_csSup hTb hT0, fun x hx => ⟨fun h => le_csSup hTb ⟨hx, h⟩, fun h => ?_⟩⟩
  exact (hTp.ordConnected.out hT0 (hTc.csSup_mem ⟨0, hT0⟩ hTb) ⟨hx, h⟩).2

theorem exch_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
  rw [N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 hx)]
  push_cast
  ring_nf

theorem exch_bank (σ : Side) {x : ℝ} (hx : 0 < x) :
    exchange (realPt (σ.opp.sign * x)) = realPt (σ.sign * x⁻¹) := by
  rw [exch_real (mul_ne_zero (sign_ne _) hx.ne'), sign_opp]
  congr 1
  cases σ <;> simp [Side.sign]

theorem exch_bank' (σ : Side) {x : ℝ} (hx : 0 < x) :
    exchange (realPt (σ.sign * x)) = realPt (σ.opp.sign * x⁻¹) := by
  have := exch_bank σ.opp hx
  rwa [N9_3Fin.opp_opp] at this

theorem rim_exch (σ : Side) : Rim σ ⊆ exchange '' Rim σ.opp := by
  intro p hp
  refine ⟨exchange p, N9_3Fin.exchange_rim (by rwa [N9_3Fin.opp_opp]), ?_⟩
  exact N3_2.exchange_exchange p

/-- **A connected part of the bank at the pole.** -/
theorem cut_pole (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hSc : IsClosed S)
    (hS : IsPreconnected S) (hsub : S ⊆ f '' Rim σ) (h0 : f (pt 0) ∉ S) (hp : f pole ∈ S)
    (hn : ∃ q ∈ S, q ≠ f pole) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 ≤ x → (f (realPt (σ.sign * x)) ∈ S ↔ x₀ ≤ x) := by
  have hE := N9_3Fin.cht_exchange
  have hmaps : MapsTo exchange (closure half) (closure half) := hE.maps
  obtain ⟨z, hz, h⟩ := cut_zero (f := f ∘ exchange) (σ := σ.opp) (hc.comp hE.cont hmaps)
    (hi.comp hE.inj hmaps) hSc hS (by
      rw [image_comp]
      exact hsub.trans (image_mono (rim_exch σ)))
    (by show f (exchange (pt 0)) ∈ S; rw [N17_2Ends.exchange_pt_zero]; exact hp)
    (by show f (exchange pole) ∉ S; rw [N17_2Ends.exchange_pole]; exact h0)
  have hiff : ∀ x : ℝ, 0 < x → (f (realPt (σ.sign * x)) ∈ S ↔ x⁻¹ ≤ z) := by
    intro x hx
    have h1 := h x⁻¹ (inv_pos.2 hx).le
    rwa [Function.comp_apply, exch_bank σ (inv_pos.2 hx), inv_inv] at h1
  have hz0 : 0 < z := by
    obtain ⟨q, hq, hqp⟩ := hn
    obtain ⟨p, hp', e⟩ := hsub hq
    rcases rim_cases hp' with rfl | ⟨x, hx, rfl⟩
    · exact absurd e.symm hqp
    · rcases hx.eq_or_lt with h1 | h1
      · have : x = 0 := (mul_eq_zero.1 h1.symm).resolve_left (sign_ne _)
        rw [this, realPt_zero] at e
        exact absurd (e ▸ hq) h0
      · have h2 := (hiff _ h1).1 (by rw [sgn, e]; exact hq)
        exact (inv_pos.2 h1).trans_le h2
  refine ⟨z⁻¹, inv_pos.2 hz0, fun x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | h1
  · rw [mul_zero, realPt_zero]
    exact ⟨fun h => absurd h h0, fun h => absurd h (not_le.2 (inv_pos.2 hz0))⟩
  · rw [hiff x h1, inv_le_comm₀ h1 hz0]

/-- The image of the bank under the chart of the retained pocket is the whole arc. -/
theorem side_image {s : Side} {A : Curve} {r : Pocket} (h : Side1 s A r) : r.chart '' Rim s = A.trace := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases rim_cases hp with rfl | ⟨x, hx, rfl⟩
    · rw [h.ends.2, ← h.fin]; exact finish_mem A
    · exact h.right hx
  · intro hq
    by_cases h1 : q = pt 0
    · exact ⟨pt 0, Or.inl rfl, by rw [h.ends.1, h1]⟩
    by_cases h2 : q = pole
    · exact ⟨pole, Or.inr (Or.inl rfl), by rw [h.ends.2, h2]⟩
    have h3 : q ∈ A.openTrace := by
      rw [N9_3Fin.openTrace_simple h.simple, h.walk.start, h.fin]
      exact ⟨hq, by simp [h1, h2]⟩
    rw [← N9_3Fin.S1.bank_opp h] at h3
    obtain ⟨p, hp, e⟩ := h3
    exact ⟨p, Or.inr (Or.inr hp), e⟩

end IGBlueprint.Lib.N10_7Fin
