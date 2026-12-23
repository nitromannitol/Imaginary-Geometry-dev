import IGBlueprint.Lib.N65_3FinBiF

/-!
# Node 65.3, `MatchStep`: clocks

`trk_div'`: `trk_div` with the values of the clock. `clock_cont`: the clock of a continuous family of points of a simple curve is continuous. `trk_of_clock`: a strictly increasing
clock from `J` to `J'` with `Φ (J' (β τ)) = J τ` is a walk of `J` along the image of `J'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Trk)

local notation "I" => unitInterval

/-- The inverse of the clock of a walk. -/
theorem trk_back {F : SphereMap} {c Y : Curve} {a b a' b' : ℝ} {κ : ℝ → ℝ} (h' : Trk F c a b Y a' b' κ) :
    ∃ ψ, ContinuousOn ψ (Icc a' b') ∧ StrictMonoOn ψ (Icc a' b') ∧ (∀ r ∈ Icc a' b', ψ r ∈ Icc a b ∧ κ (ψ r) = r) ∧ ∀ t ∈ Icc a b, ψ (κ t) = t := by
  have hex : ∀ r ∈ Icc a' b', ∃ t ∈ Icc a b, κ t = r := fun r hr => h'.surj hr
  choose! ψ h1 h2 using hex
  have e0 : ∀ t ∈ Icc a b, ψ (κ t) = t := fun t ht => h'.mono.injOn (h1 _ (h'.maps ht)) ht (h2 _ (h'.maps ht))
  refine ⟨ψ, ?_, fun x hx y hy hxy => (h'.lt_iff (h1 x hx) (h1 y hy)).1 (by rw [h2 x hx, h2 y hy]; exact hxy), fun r hr => ⟨h1 r hr, h2 r hr⟩, e0⟩
  refine continuousOn_iff_isClosed.2 fun T hT => ⟨κ '' (Icc a b ∩ T), ((isCompact_Icc.inter_right hT).image_of_continuousOn
    (h'.cont.mono inter_subset_left)).isClosed, ?_⟩
  ext r
  constructor
  · rintro ⟨h3, hr⟩
    exact ⟨⟨ψ r, ⟨h1 r hr, h3⟩, h2 r hr⟩, hr⟩
  · rintro ⟨⟨t, ⟨ht, htT⟩, rfl⟩, hr⟩
    exact ⟨by show ψ (κ t) ∈ T; rwa [e0 t ht], hr⟩

/-- Two images of one walk: the second runs along the image of the first, with the values of the clock. -/
theorem trk_div' {F G Φ : SphereMap} {c X Y : Curve} {a b a' b' a'' b'' : ℝ} {χ κ : ℝ → ℝ} (h : Trk F c a b X a' b' χ) (h' : Trk G c a b Y a'' b'' κ)
    (e : ∀ t ∈ Icc a b, F (c.run t) = Φ (G (c.run t))) : ∃ ρ, Trk Φ Y a'' b'' X a' b' ρ ∧ ∀ t ∈ Icc a b, ρ (κ t) = χ t := by
  obtain ⟨ψ, hc, hm, h1, e0⟩ := trk_back h'
  refine ⟨χ ∘ ψ, ⟨h'.lt', h'.hu', h'.hv', h.hu', h.hv', h.cont.comp hc fun r hr => (h1 r hr).1,
    fun x hx y hy hxy => h.mono (h1 x hx).1 (h1 y hy).1 (hm hx hy hxy), ?_, ?_, fun r hr => ?_⟩, fun t ht => congrArg χ (e0 t ht)⟩
  · rw [Function.comp_apply, ← h'.left, e0 _ h'.mL, h.left]
  · rw [Function.comp_apply, ← h'.right, e0 _ h'.mR, h.right]
  · rw [Function.comp_apply, h.run _ (h1 r hr).1, e _ (h1 r hr).1, ← h'.run _ (h1 r hr).1, (h1 r hr).2]

/-- The clock of a continuous family of points of a simple curve is continuous. -/
theorem clock_cont {J : Curve} (hJ : J.Simple) {E : ℝ → Sph} {β : ℝ → ℝ} {X : Set ℝ} (hE : ContinuousOn E X) (hβ : ∀ τ ∈ X, β τ ∈ I)
    (e : ∀ τ ∈ X, J.run (β τ) = E τ) : ContinuousOn β X := by
  intro τ hτ
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall hβ) fun x hx hc => ?_
  obtain ⟨U, hU, hUx⟩ := mapClusterPt_iff_ultrafilter.1 hc
  have h1 : Tendsto (fun s => J.run (β s)) U (𝓝 (J.run x)) := (N17_2Window.continuous_run J).continuousAt.tendsto.comp hUx
  have h2 : Tendsto (fun s => J.run (β s)) U (𝓝 (E τ)) := ((hE τ hτ).mono_left hU).congr' (hU (eventually_nhdsWithin_of_forall fun s hs => (e s hs).symm))
  exact hJ hx (hβ τ hτ) ((tendsto_nhds_unique h1 h2).trans (e τ hτ).symm)

/-- **A walk from a clock.** -/
theorem trk_of_clock {Φ : SphereMap} {J J' : Curve} (hJ : J.Simple) {β : ℝ → ℝ} {a b : ℝ} (hab : a < b) (ha : a ∈ I) (hb : b ∈ I)
    (hc : ContinuousOn β (Icc a b)) (hm : StrictMonoOn β (Icc a b)) (hβ : ∀ τ ∈ Icc a b, β τ ∈ I) (e : ∀ τ ∈ Icc a b, Φ (J'.run (β τ)) = J.run τ) :
    ∃ ζ, Trk Φ J' (β a) (β b) J a b ζ ∧ ∀ τ ∈ Icc a b, ζ (β τ) = τ := by
  have hsub : ∀ τ ∈ Icc a b, τ ∈ I := fun τ hτ => ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
  let G : SphereMap := fun z => J'.run (β (Function.invFunOn J.run I z))
  have hG : ∀ τ ∈ Icc a b, G (J.run τ) = J'.run (β τ) := fun τ hτ => by
    show J'.run (β (Function.invFunOn J.run I (J.run τ))) = _
    rw [hJ (Function.invFunOn_mem ⟨τ, hsub τ hτ, rfl⟩) (hsub τ hτ) (Function.invFunOn_eq ⟨τ, hsub τ hτ, rfl⟩)]
  have k1 : Trk id J a b J a b id := ⟨hab, ha, hb, ha, hb, continuousOn_id, strictMonoOn_id, rfl, rfl, fun _ _ => rfl⟩
  have k2 : Trk G J a b J' (β a) (β b) β := ⟨hab, ha, hb, hβ a ⟨le_rfl, hab.le⟩, hβ b ⟨hab.le, le_rfl⟩, hc, hm, rfl, rfl, fun τ hτ => (hG τ hτ).symm⟩
  exact trk_div' k1 k2 fun τ hτ => by rw [hG τ hτ, e τ hτ]; rfl

end IGBlueprint.Lib.N65_3Fin
