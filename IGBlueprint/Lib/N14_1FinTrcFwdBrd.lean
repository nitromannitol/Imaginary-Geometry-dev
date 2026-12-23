import IGBlueprint.Lib.N14_1FinTrcFwdBrg

/-!
# The bridge

`bridge`: an arc `β` from the ray of the side `s` to the other ray, which meets the two curves `X`, `Z` only in a common final piece `C`, gives the common part
of the two regions beyond a cut (`Brg`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

local notation "I" => unitInterval

/-- **The bridge.** -/
theorem bridge {s : Side} {X Z : Curve} {f f' : SphereMap} (hX : Dom s X f) (hZ : Dom s Z f') {β : ℝ → Sph} (hβ : ContinuousOn β I)
    (hi : InjOn β I) {b : ℝ} (hb : b ∈ s.ray) (h0 : β 0 = realPt b) (h1 : β 1 ∈ s.opp.physicalRay) (hm : ∀ r ∈ Ioo (0 : ℝ) 1, β r ∈ half)
    {C : Set Sph} {τ τ' : ℝ} (hτ : τ ∈ I) (hτ' : τ' ∈ I) (hC : X.run '' Icc τ 1 = C) (hC' : Z.run '' Icc τ' 1 = C)
    (hbC : ∀ r ∈ I, β r ∈ X.trace ∪ Z.trace → β r ∈ C) : ∃ (h e e' : SphereMap) (σ : ℝ), Brg s C β b f f' h e e' σ := by
  have hb0 : β 0 ∈ s.physicalRay := ⟨b, hb, h0.symm⟩
  obtain ⟨t, ht, ht1, ht2, ht3⟩ := hX.first hβ hb0 h1 hm
  have htI : t ∈ I := ⟨ht.1.le, ht.2⟩
  have hCX : C ⊆ X.trace := hC ▸ image_mono (Icc_subset_Icc_left hτ.1)
  have hCZ : C ⊆ Z.trace := hC' ▸ image_mono (Icc_subset_Icc_left hτ'.1)
  obtain ⟨κ, y₁, y₀, hy₁, hy₀, e₁, e₀, hκ, hκβ⟩ := hX.crs hβ hi hb h0 ht ht1 ht3
  obtain ⟨m, s₀, hs₀, hcap, m0, mC, m1, m2, m3, m4⟩ := crosscut_chart hκ
  obtain ⟨w1, w2⟩ := cap_ray hcap m0 hs₀ m1 hy₁ (by cases s <;> exact hy₀) m4
  obtain ⟨v1, -⟩ := cap_ray (i := s) (y₀ := y₁) hcap m0 (s := -s₀) (by rcases hs₀ with h | h <;> simp [h]) m2 hy₀ hy₁
    (fun x hx => by rw [uIcc_comm]; exact m4 x hx)
  -- the time of the end of the cut
  obtain ⟨t₀, ht₀, e₂⟩ : β t ∈ X.run '' Icc τ 1 := hC ▸ hbC t htI (.inl (open_sub X ht1))
  have hcrv : ∀ x : ℝ, 1 ≤ x → f (m (realPt (-s₀ * x))) ∈ C := fun x hx => by
    obtain ⟨y, hy, hle, e⟩ := v1 x hx
    rw [e, ← hC]
    exact image_mono (Icc_subset_Icc_left ht₀.1) (hX.crv_order hy hy₀ ⟨hτ.1.trans ht₀.1, ht₀.2⟩ (e₀.trans e₂.symm) hle)
  have hwall : ∀ x : ℝ, 1 ≤ x → ∃ r ∈ s.ray, f (m (realPt (s₀ * x))) = realPt r ∧ |b| ≤ |r| := fun x hx => by
    obtain ⟨y, hy, hle, e⟩ := w1 x hx
    have h3 : f (realPt y) ∈ s.physicalRay := hX.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨r, hr, e'⟩ := h3
    exact ⟨r, hr, by rw [e, e'], hX.wall_order hy hy₁ e'.symm e₁ hle⟩
  have hwall' : ∀ r ∈ s.ray, |b| ≤ |r| → ∃ x : ℝ, 1 ≤ x ∧ f (m (realPt (s₀ * x))) = realPt r := fun r hr hle => by
    have h3 : realPt r ∈ s.physicalRay := ⟨r, hr, rfl⟩
    rw [← hX.ray] at h3
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h3
    have h4 : |y| ≤ |y₁| := by
      by_contra hn
      have h5 := hX.wall_order hy₁ hy e₁ e (not_le.1 hn).le
      have h6 := ray_eq hb hr (le_antisymm hle h5)
      rw [h6, ← e] at e₁
      have : y₁ = y := by exact_mod_cast OnePoint.coe_injective (hX.cht.inj (real_closed _) (real_closed _) e₁)
      exact hn (this ▸ le_rfl)
    obtain ⟨x, hx, e'⟩ := w2 y hy h4
    exact ⟨x, hx, by rw [e', e]⟩
  have hcut : ∀ q ∈ (f ∘ m) '' Ct, ∃ r ∈ Icc 0 t, q = β r := by
    rintro _ ⟨p, hp, rfl⟩
    have : m p ∈ pt '' (κ '' I) := mC ▸ ⟨p, hp, rfl⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := this
    exact ⟨t * r, ⟨mul_nonneg ht.1.le hr.1, mul_le_of_le_one_right ht.1.le hr.2⟩, by show f (m p) = _; rw [← e, hκβ r hr]⟩
  have hh : Cht (f ∘ m) := hX.cht.comp hcap.cht
  have hWD : (f ∘ m) '' half ⊆ f '' half := by rintro _ ⟨p, hp, rfl⟩; exact ⟨m p, hcap.cht.up hp, rfl⟩
  have hWh : (f ∘ m) '' half ⊆ half := by rintro _ ⟨p, hp, rfl⟩; exact hh.up hp
  have hWc : IsPreconnected ((f ∘ m) '' half) :=
    ((convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _ (hh.cont.mono subset_closure)
  have hcl : IsClosed ((f ∘ m) '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hh.cont).isClosed
  have hpole : (f ∘ m) pole = pole := by show f (m pole) = _; rw [m0, hX.f0]
  -- the points of the boundary
  have hbd : ∀ q ∈ (f ∘ m) '' closure half, q ∈ (f ∘ m) '' half ∨ (∃ r ∈ Icc 0 t, q = β r) ∨ q ∈ C ∨ q ∈ s.physicalRay ∨ q = pole := by
    rintro _ ⟨p, hp, rfl⟩
    rcases half_cases hp with h3 | rfl | ⟨x, rfl⟩
    · exact .inl ⟨p, h3, rfl⟩
    · exact .inr (.inr (.inr (.inr hpole)))
    · by_cases hx : |x| ≤ 1
      · exact .inr (.inl (hcut _ ⟨realPt x, ⟨x, abs_le.1 hx, rfl⟩, rfl⟩))
      · have h4 : ∃ y : ℝ, 1 ≤ y ∧ (x = s₀ * y ∨ x = -s₀ * y) := by
          refine ⟨|x|, (not_le.1 hx).le, ?_⟩
          rcases hs₀ with rfl | rfl <;> rcases abs_choice x with h5 | h5 <;> rw [h5] <;> simp
        obtain ⟨y, hy, rfl | rfl⟩ := h4
        · obtain ⟨r, hr, e, -⟩ := hwall y hy
          exact .inr (.inr (.inr (.inl ⟨r, hr, e.symm⟩)))
        · exact .inr (.inr (.inl (hcrv y hy)))
  -- the exterior part of `Z` misses the common part
  have hZout : ∀ r ∈ Ico 0 τ', Z.run r ∉ (f ∘ m) '' half := by
    have hsm : ∀ r ∈ Ico 0 τ', Z.run r ∉ C := fun r hr h3 => by
      rw [← hC'] at h3
      obtain ⟨r', hr', e⟩ := h3
      have := hZ.simple ⟨hτ'.1.trans hr'.1, hr'.2⟩ ⟨hr.1, hr.2.le.trans hτ'.2⟩ e
      exact absurd hr.2 (not_lt.2 (this ▸ hr'.1))
    have h3 : IsPreconnected (Z.run '' Ico 0 τ') :=
      isPreconnected_Ico.image _ ((N11_3Fin.run_cont Z).mono fun r hr => ⟨hr.1, hr.2.le.trans hτ'.2⟩)
    intro r hr hin
    have h4 := h3.subset_left_of_subset_union hh.isOpen_image hcl.isOpen_compl (disjoint_compl_right.mono_left (image_mono subset_closure))
      (by
        rintro _ ⟨r', hr', rfl⟩
        have hr'I : r' ∈ I := ⟨hr'.1, hr'.2.le.trans hτ'.2⟩
        by_cases h5 : Z.run r' ∈ (f ∘ m) '' closure half
        · left
          rcases hbd _ h5 with h6 | ⟨a, ha, h6⟩ | h6 | h6 | h6
          · exact h6
          · refine absurd ?_ (hsm r' hr')
            rw [h6]
            exact hbC a ⟨ha.1, ha.2.trans ht.2⟩ (.inr (h6 ▸ ⟨r', hr'I, rfl⟩))
          · exact absurd h6 (hsm r' hr')
          · exact absurd ⟨r', hr'I, rfl⟩ (hZ.ray_not h6)
          · refine absurd ?_ (hsm r' hr')
            rw [h6, ← hC', ← hZ.fin]; exact ⟨1, ⟨hτ'.2, le_rfl⟩, rfl⟩
        · exact .inr h5) ⟨Z.run r, mem_image_of_mem _ hr, hin⟩
    have h5 := hWh (h4 ⟨0, ⟨le_rfl, hr.1.trans_lt hr.2⟩, rfl⟩)
    have h6 : Z.run 0 = pt 0 := hZ.st
    rw [h6] at h5
    exact real_not 0 (by simpa [realPt] using h5)
  have hZW : ∀ q ∈ (f ∘ m) '' half, q ∉ Z.trace := by
    rintro q hq ⟨r, hr, rfl⟩
    rcases lt_or_ge r τ' with h3 | h3
    · exact hZout r ⟨hr.1, h3⟩ hq
    · exact hX.miss (hWD hq) (hCX (hC' ▸ ⟨r, ⟨h3, hr.2⟩, rfl⟩))
  -- the common part is in the second region
  have hin := hZ.into hβ hb0 ht (fun r hr => hm r ⟨hr.1, hr.2.trans_le ht.2⟩) fun r hr h4 =>
    ht2 r ⟨hr.1.le, hr.2⟩ (hCX (hbC r ⟨hr.1.le, hr.2.le.trans ht.2⟩ (.inr h4)))
  have hD : (f ∘ m) '' half ⊆ f' '' half := by
    refine hZ.fill hWc hWh hZW ?_
    have h4 : β (t * (1 / 2)) ∈ f' '' half := hin _ ⟨by linarith [ht.1], by linarith [ht.1]⟩
    have h5 : β (t * (1 / 2)) ∈ closure ((f ∘ m) '' half) := by
      have h6 : pt (κ (1 / 2)) ∈ m '' Ct := mC ▸ ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩
      obtain ⟨p, hp, e⟩ := h6
      have h7 : (f ∘ m) p = β (t * (1 / 2)) := by show f (m p) = _; rw [e, hκβ _ ⟨by norm_num, by norm_num⟩]
      exact h7 ▸ hh.cont.image_closure ⟨p, Ct_sub hp, rfl⟩
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 h5 _ hZ.isOpen h4
    exact ⟨q, hq', hq⟩
  obtain ⟨e', he, he'⟩ := N77_3Fin.Sup.factor hZ.ext (cht_ext hh) hD
  have he0 : e' pole = pt 0 := by
    refine hZ.cht.inj (he.maps N17_2Chart.pole_mem) N17_2Chart.pt_zero_mem ?_
    rw [he' _ N17_2Chart.pole_mem, hZ.f0]; exact hpole
  have hinj : InjOn e' (closure half) := fun p hp q hq e => hh.inj hp hq (by rw [← he' p hp, ← he' q hq, e])
  have hbank : ∀ x : ℝ, 1 ≤ |x| → (f ∘ m) (realPt x) ∈ Z.trace ∨ (f ∘ m) (realPt x) ∈ s.physicalRay := fun x hx => by
    have h4 : x = s₀ * |x| ∨ x = -s₀ * |x| := by
      rcases hs₀ with rfl | rfl <;> rcases abs_choice x with h5 | h5 <;> rw [h5] <;> simp
    rcases h4 with h4 | h4 <;> rw [h4]
    · obtain ⟨r, hr, e, -⟩ := hwall _ hx
      exact .inr ⟨r, hr, e.symm⟩
    · exact .inl (hCZ (hcrv _ hx))
  refine ⟨f ∘ m, m, e', -s₀, ⟨by rcases hs₀ with h | h <;> simp [h], hcap, ⟨⟨he.cont, hinj, he.up, he.diff⟩, fun x hx => ?_, fun x hx hin => ?_, ?_⟩,
    fun _ _ => rfl, he', m0, he0, m3, ?_, ?_, hcrv, fun x hx => ?_, fun r hr hle => ?_⟩⟩
  · have h3 : (f ∘ m) (realPt x) ∈ f '' half := ⟨_, hcap.cut x hx, rfl⟩
    obtain ⟨r, hr, e⟩ := hcut _ ⟨realPt x, ⟨x, abs_le.1 hx.le, rfl⟩, rfl⟩
    have h4 : (f ∘ m) (realPt x) ∈ f' '' half := by
      rw [e] at h3 ⊢
      refine hin r ⟨lt_of_le_of_ne hr.1 fun e1 => ?_, lt_of_le_of_ne hr.2 fun e1 => ?_⟩
      · rw [← e1] at h3
        obtain ⟨p, hp, e2⟩ := h3
        exact (ray_pt hb0).2.2 (e2 ▸ hX.up hp)
      · exact hX.miss h3 (e1 ▸ open_sub X ht1)
    obtain ⟨p, hp, e2⟩ := h4
    have := hZ.cht.inj (subset_closure hp) (he.maps (real_closed x)) (by rw [e2, he' _ (real_closed x)])
    exact this ▸ hp
  · have h3 : (f ∘ m) (realPt x) ∈ f' '' half := ⟨_, hin, he' _ (real_closed x)⟩
    rcases hbank x hx with h4 | h4
    · exact hZ.miss h3 h4
    · obtain ⟨p, hp, e⟩ := h3
      exact (ray_pt h4).2.2 (e ▸ hZ.up hp)
  · rw [he0]; exact real_not 0
  · rintro ⟨p, hp, e⟩
    have h3 : (f ∘ m) p = pt 0 := by rw [← he' p hp, e, hZ.f1]
    have h4 : f (m p) = f pole := h3.trans hX.f1.symm
    exact m3 ⟨p, hp, hX.cht.inj (hcap.cht.maps hp) N17_2Chart.pole_mem h4⟩
  · rintro q hq
    obtain ⟨r, hr, rfl⟩ := hcut q hq
    exact ⟨r, ⟨hr.1, hr.2.trans ht.2⟩, rfl⟩
  · rw [neg_mul, neg_neg]; exact hwall x hx
  · obtain ⟨x, hx, e⟩ := hwall' r hr hle
    exact ⟨x, hx, by rw [neg_mul, neg_neg]; exact e⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
