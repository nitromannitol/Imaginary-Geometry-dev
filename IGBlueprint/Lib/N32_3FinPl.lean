import IGBlueprint.Lib.N32_3FinJo

/-!
# Node 32.3, step `PastStep`: the places of the past seeds in the band about `v`

A seed `u` before `v` has one place `a` in the open strip about `v`. `place_step`: on a disc which misses `v` and contains the contour
between the visits to two seeds, a branch of the logarithm sees the places of both seeds with the same displacement. The reason is
that the lifts of the two rays from the two places end in the same line, so they meet at the merger of the rays.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u w v : ℂ} {d : ℤ}

theorem closed_strip (E : PlaneRay) (n : ℤ) : IsClosed (Strip E n) := isClosed_closure.inter isClosed_closure

/-- The place in the open strip is unique in the closed strip. -/
theorem place_unique (W : World k e e' S) (hv : v ∈ S) {a a' : ℂ} (ha : a ∈ Gap (e v) 0) (ha' : a' ∈ Strip (e v) 0)
    (h : Complex.exp a' + v = Complex.exp a + v) : a' = a := by
  obtain ⟨n, hn⟩ := exists_turn (add_right_cancel h)
  rw [hn, gapOnce _ _ (W.hub hv) 0 a n ha (hn ▸ ha'), turn_zero, add_zero]

/-- A branch of the logarithm along the first part of a ray. -/
theorem branch_ray (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) {b : ℝ → ℂ} (hb : Continuous b)
    (hp : prj v b = pth e u) (hst : ∀ r, b r ∈ Strip (e v) 0) {D : Set ℂ} {ℓ : ℂ → ℂ} (hℓ : ContinuousOn ℓ D)
    (hD : IsOpen D) (hexp : ∀ q ∈ D, Complex.exp (ℓ q) + v = q) {s : ℝ} (hs : ∀ r ≤ s, pth e u r ∈ D) (huD : u ∈ D) {a : ℂ}
    (ha : a ∈ Gap (e v) 0) (hau : Complex.exp a + v = u) : ℓ (pth e u s) - b s = ℓ u - a := by
  have : PreconnectedSpace (Iic s) := Subtype.preconnectedSpace isPreconnected_Iic
  have hx := W.ridge hu
  obtain ⟨n, hn⟩ := lifts_differ (X := Iic s) (f := fun r => ℓ (pth e u r)) (g := fun r => b r)
    (hℓ.comp_continuous (hx.cont.comp continuous_subtype_val) fun r => hs r r.2) (hb.comp continuous_subtype_val)
    (fun r => add_right_cancel (b := v) ((hexp _ (hs r r.2)).trans (congrFun hp r).symm)) ⟨s, self_mem_Iic⟩
  have h1 : Tendsto b atBot (𝓝 (ℓ u - turn n)) := by
    have h2 : Tendsto (fun r => ℓ (pth e u r) - turn n) atBot (𝓝 (ℓ u - turn n)) :=
      ((hℓ.continuousAt (hD.mem_nhds huD)).tendsto.comp hx.bot).sub_const _
    refine h2.congr' ?_
    filter_upwards [eventually_le_atBot s] with r hr
    have : ℓ (pth e u r) = b r + turn n := hn ⟨r, hr⟩
    rw [this, add_sub_cancel_right]
  have h3 : ℓ u - turn n = a := by
    refine place_unique W hv ha ((closed_strip _ _).mem_of_tendsto h1 (Eventually.of_forall hst)) ?_
    have h4 : Complex.exp (ℓ u - turn n) = Complex.exp (ℓ u) := by rw [← exp_turn (ℓ u - turn n) n, sub_add_cancel]
    rw [h4, hexp u huD, hau]
  have h5 : ℓ (pth e u s) = b s + turn n := hn ⟨s, self_mem_Iic⟩
  rw [h5, ← h3]; ring

/-- Lifts which end in the same line meet at the merger. -/
theorem meet_lift (W : World k e e' S) (hu : u ∈ S) (hw : w ∈ S) (hv : v ∈ S) {b b' : ℝ → ℂ} (hb : Continuous b)
    (hp : prj v b = pth e u) (hb' : Continuous b') (hp' : prj v b' = pth e w) {m : ℤ}
    (hF : ∀ s t, Mat (pth e u) (pth e v) s t → ∃ F : Ici s ≃o Ici t, ∀ r : Ici s, b r = line (e v) m (F r))
    (hF' : ∀ s t, Mat (pth e w) (pth e v) s t → ∃ F : Ici s ≃o Ici t, ∀ r : Ici s, b' r = line (e v) m (F r)) {s t : ℝ}
    (hm : Mat (pth e u) (pth e w) s t) : b s = b' t := by
  obtain ⟨G, hG⟩ := hm
  obtain ⟨s₁, t₁, h1⟩ := W.mL u hu v hv
  obtain ⟨s₂, t₂, h2⟩ := W.mL w hw v hv
  obtain ⟨F, hF⟩ := hF s₁ t₁ h1
  obtain ⟨F', hF'⟩ := hF' s₂ t₂ h2
  have : PreconnectedSpace (Ici s) := Subtype.preconnectedSpace isPreconnected_Ici
  obtain ⟨n, hn⟩ := lifts_differ (X := Ici s) (f := fun r => b r) (g := fun r => b' (G r)) (hb.comp continuous_subtype_val)
    (hb'.comp (continuous_subtype_val.comp G.continuous))
    (fun r => add_right_cancel (b := v) ((congrFun hp r).trans ((hG r).symm.trans (congrFun hp' (G r)).symm)))
    ⟨s, self_mem_Ici⟩
  have h0 : n = 0 := by
    by_contra h0
    let z : Ici s := G.symm ⟨max t s₂, mem_Ici.2 (le_max_left _ _)⟩
    set r₀ := max s₁ (z : ℝ) with hr₀
    have h3 : s ≤ r₀ := z.2.trans (le_max_right _ _)
    have h4 : ∀ r (hr : r₀ ≤ r), s₂ ≤ G ⟨r, h3.trans hr⟩ := fun r hr => by
      have : G z ≤ G ⟨r, h3.trans hr⟩ := G.monotone (show (z : ℝ) ≤ r from (le_max_right _ _).trans hr)
      rw [show G z = ⟨max t s₂, mem_Ici.2 (le_max_left _ _)⟩ from G.apply_symm_apply _] at this
      exact (le_max_right t s₂).trans this
    have hs₁ : s₁ ≤ r₀ := le_max_left _ _
    have hs₂ : s₁ ≤ r₀ + 1 := by linarith
    have h5 : ((F ⟨r₀, hs₁⟩ : Ici t₁) : ℝ) < F ⟨r₀ + 1, hs₂⟩ :=
      F.strictMono (show r₀ < r₀ + 1 by linarith)
    refine no_run (W.hub hv) (m := m) (m' := m + n) (by omega) h5 ?_
    rintro _ ⟨x, hx, rfl⟩
    let y : Ici s₁ := F.symm ⟨x, (F ⟨r₀, hs₁⟩).2.trans hx.1⟩
    have hy : (F y : ℝ) = x := by rw [show F y = ⟨x, _⟩ from F.apply_symm_apply _]
    have hy0 : r₀ ≤ y := by
      have : (⟨r₀, hs₁⟩ : Ici s₁) ≤ y := (F.le_symm_apply).2 hx.1
      exact this
    have h6 := hn ⟨y, h3.trans hy0⟩
    have h7 := hF y
    have h8 := hF' ⟨G ⟨y, h3.trans hy0⟩, h4 _ hy0⟩
    rw [hy] at h7
    refine ⟨F' ⟨G ⟨y, h3.trans hy0⟩, h4 _ hy0⟩, ?_⟩
    rw [line_turn, ← h8, ← h7]
    exact h6.symm
  have h6 : b s = b' (G ⟨s, self_mem_Ici⟩) + turn n := hn ⟨s, self_mem_Ici⟩
  rw [h6, h0, turn_zero, add_zero, iso_base]

/-- **Two past seeds have the same displacement.** -/
theorem place_step (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hu : u ∈ S) (hw : w ∈ S) (hv : v ∈ S)
    (h : Lt e u w) (h1 : Lt e u v) (h2 : Lt e w v) {D : Set ℂ} {ℓ : ℂ → ℂ} (hℓ : ContinuousOn ℓ D) (hD : IsOpen D)
    (hexp : ∀ q ∈ D, Complex.exp (ℓ q) + v = q) (hsub : c.η '' Icc (T u) (T w) ⊆ D) {a a' : ℂ} (ha : a ∈ Gap (e v) 0)
    (hau : Complex.exp a + v = u) (ha' : a' ∈ Gap (e v) 0) (hau' : Complex.exp a' + v = w) : ℓ u - a = ℓ w - a' := by
  obtain ⟨s, t, hm, hl⟩ := least W hu hw h.1
  obtain ⟨-, b, hb, hp, hst, -, -, -, hF⟩ := idx_path W hu hv h1.2
  obtain ⟨-, b', hb', hp', hst', -, -, -, hF'⟩ := idx_path W hw hv h2.2
  obtain ⟨j1, j2⟩ := join W hS F hu hw h hl
  have htt := ((F.thru.lt u hu w hw).1 h).le
  have e1 := branch_ray W hu hv hb hp hst hℓ hD hexp (fun r hr => hsub (j1 r hr))
    (hsub ⟨T u, ⟨le_rfl, htt⟩, F.thru.val u hu⟩) ha hau
  have e2 := branch_ray W hw hv hb' hp' hst' hℓ hD hexp (fun r hr => hsub (j2 r hr))
    (hsub ⟨T w, ⟨htt, le_rfl⟩, F.thru.val w hw⟩) ha' hau'
  rw [← e1, ← e2, meet_lift W hu hw hv hb hp hb' hp' hF hF' hm, hm.pos]

end IGBlueprint.Lib.N32_3Fin
