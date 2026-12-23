import IGBlueprint.Lib.N62_6FinFlw

/-!
# Node 62.6: change of clocks

A curve and its translate have different canonical clocks. `Mv κ δ' δ f`: `δ (κ u) = f (δ' u)` for a strictly increasing clock `κ`. Agreements
`Lk` are moved with the clocks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

/-- `δ` is the image of `δ'` under `f`, in the clock `κ`. -/
structure Mv (κ : ℝ → ℝ) (δ' δ : ℝ → Sph) (f : Sph → Sph) : Prop where
  mono : StrictMonoOn κ (Icc 0 1)
  maps : MapsTo κ (Icc 0 1) (Icc 0 1)
  surj : SurjOn κ (Icc 0 1) (Icc 0 1)
  run : ∀ u ∈ Icc (0:ℝ) 1, δ (κ u) = f (δ' u)

variable {κ : ℝ → ℝ} {δ' δ γ : ℝ → Sph} {f : Sph → Sph} {s₀ t₀ s₁ t₁ : ℝ}

theorem h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩

namespace Mv

theorem clk (h : Mv κ δ' δ f) : N62_7Fin.Clk κ := ⟨h.mono.monotoneOn, h.maps, h.surj⟩
theorem zero (h : Mv κ δ' δ f) : κ 0 = 0 := h.clk.zero
theorem one (h : Mv κ δ' δ f) : κ 1 = 1 := h.clk.one

theorem lt_one (h : Mv κ δ' δ f) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : κ u < 1 ↔ u < 1 := by
  have h1 := h.mono.lt_iff_lt hu h11
  rwa [h.one] at h1

theorem pos (h : Mv κ δ' δ f) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 < κ u ↔ 0 < u := by
  have h1 := h.mono.lt_iff_lt h01 hu
  rwa [h.zero] at h1

theorem ioo (h : Mv κ δ' δ f) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : κ u ∈ Ioo (0:ℝ) 1 ↔ u ∈ Ioo (0:ℝ) 1 :=
  and_congr (h.pos hu) (h.lt_one hu)

theorem image (h : Mv κ δ' δ f) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : κ '' Icc a b = Icc (κ a) (κ b) := by
  ext s; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    exact ⟨h.mono.monotoneOn ha hu' hu.1, h.mono.monotoneOn hu' hb hu.2⟩
  · intro hs
    obtain ⟨u, hu, rfl⟩ := h.surj (show s ∈ Icc (0:ℝ) 1 from ⟨(h.maps ha).1.trans hs.1, hs.2.trans (h.maps hb).2⟩)
    exact ⟨u, ⟨(h.mono.le_iff_le ha hu).1 hs.1, (h.mono.le_iff_le hu hb).1 hs.2⟩, rfl⟩

theorem image_run (h : Mv κ δ' δ f) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : δ '' Icc (κ a) (κ b) = f '' (δ' '' Icc a b) := by
  rw [← h.image ha hb, image_image, image_image]
  exact image_congr fun u hu => h.run u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩

/-- **The agreement seen through `f`**, in the second curve. -/
theorem lkR (h : Mv κ δ' δ f) (ht₀ : t₀ ∈ Icc (0:ℝ) 1) (ht₁ : t₁ ∈ Icc (0:ℝ) 1) (hl : Lk γ δ' s₀ t₀ s₁ t₁) : Lk (f ∘ γ) δ s₀ (κ t₀) s₁ (κ t₁) :=
  ⟨hl.les, h.mono.monotoneOn ht₀ ht₁ hl.let_, by rw [h.run _ ht₀]; exact congrArg f hl.bot, by rw [h.run _ ht₁]; exact congrArg f hl.top, by
    rw [h.image_run ht₀ ht₁, image_comp, hl.image]⟩

/-- The same in the first curve. -/
theorem lkL (h : Mv κ δ' δ f) {g : Sph → Sph} (hs₀ : s₀ ∈ Icc (0:ℝ) 1) (hs₁ : s₁ ∈ Icc (0:ℝ) 1) :
    Lk (g ∘ δ) γ (κ s₀) t₀ (κ s₁) t₁ ↔ Lk ((g ∘ f) ∘ δ') γ s₀ t₀ s₁ t₁ := by
  have e : ∀ u ∈ Icc (0:ℝ) 1, (g ∘ δ) (κ u) = ((g ∘ f) ∘ δ') u := fun u hu => congrArg g (h.run u hu)
  have i : (g ∘ δ) '' Icc (κ s₀) (κ s₁) = ((g ∘ f) ∘ δ') '' Icc s₀ s₁ := by
    rw [image_comp, h.image_run hs₀ hs₁, image_comp, image_comp]
  constructor
  · intro hl
    exact ⟨(h.mono.le_iff_le hs₀ hs₁).1 hl.les, hl.let_, (e _ hs₀) ▸ hl.bot, (e _ hs₁) ▸ hl.top, i ▸ hl.image⟩
  · intro hl
    exact ⟨h.mono.monotoneOn hs₀ hs₁ hl.les, hl.let_, (e _ hs₀).trans hl.bot, (e _ hs₁).trans hl.top, i.trans hl.image⟩

end Mv

theorem trn_inv (a : ℂ) (p : Sph) : translate a (translate (-a) p) = p := trn_forth a p

/-- **The clock of a translated simple curve.** -/
theorem exists_mv {c : Curve} (hc : c.Simple) (x : ℂ) : ∃ κ, Mv κ c.run (c.map (translate x)).run (translate x) := by
  obtain ⟨φ, h1, h2⟩ := N62_7Fin.map_clock hc (F := translate x) (N5_2.continuous_translate _).continuousOn
  refine ⟨φ, fun a ha b hb hab => lt_of_le_of_ne (h1.mono ha hb hab.le) fun e => hab.ne ?_, h1.maps, h1.surj, h2⟩
  have h3 := h2 a ha
  rw [e, h2 b hb] at h3
  exact (hc hb ha (N5_2L.translate_injective _ h3)).symm

/-- The clock back. -/
theorem exists_mv' {c : Curve} (hc : c.Simple) (x : ℝ) : ∃ κ, Mv κ (c.map (translate x)).run c.run (translate (-(x:ℂ))) := by
  obtain ⟨κ, h⟩ := exists_mv hc x
  have h1 : (c.map (translate x)).Simple := by
    intro a ha b hb e
    obtain ⟨u, hu, rfl⟩ := h.surj ha
    obtain ⟨v, hv, rfl⟩ := h.surj hb
    rw [h.run u hu, h.run v hv] at e
    rw [hc hu hv (N5_2L.translate_injective _ e)]
  obtain ⟨κ', h'⟩ := exists_mv h1 (-(x:ℂ))
  have h2 : (c.map (translate x)).map (translate (-(x:ℂ))) = c := by
    have := N6_3Fin.map_translate_back c (-x)
    rwa [Complex.ofReal_neg, neg_neg] at this
  rw [h2] at h'
  exact ⟨κ', h'⟩

/-- Extend an agreement and go to a shorter one inside an open set. -/
theorem Lk.short {c V : Curve} {ψ : SphereMap} {s t e v : ℝ} (h : Lk (ψ ∘ c.run) V.run s t e v) (hse : s < e) (hc : ContinuousOn (ψ ∘ c.run) (Icc s e))
    (hi : InjOn (ψ ∘ c.run) (Icc s e)) (hV : V.Simple) (ht : 0 ≤ t) (hv : v ≤ 1) {O : Set Sph} (hO : IsOpen O) (hsO : V.run t ∈ O) :
    ∃ e' ∈ Ioc s e, ∃ v' ∈ Ioc t v, V.run '' Icc t v' ⊆ O ∧ Lk (ψ ∘ c.run) V.run s t e' v' := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 ((run_c V).continuousAt.preimage_mem_nhds (hO.mem_nhds hsO))
  rw [Real.ball_eq_Ioo] at h1
  have iV : InjOn V.run (Icc t v) := InjOn.mono (s₂ := Icc 0 1) (Icc_subset_Icc ht hv) hV
  have htv : t < v := by
    refine lt_of_le_of_ne h.let_ fun e1 => hse.ne (hi ⟨le_rfl, h.les⟩ ⟨h.les, le_rfl⟩ ?_)
    rw [h.bot, h.top, e1]
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := h.symm.sigma (run_c V).continuousOn iV hc hi
  set v' := min v (t + ε/2) with hv'
  have h2 : v' ∈ Ioc t v := ⟨lt_min htv (by linarith), min_le_left _ _⟩
  obtain ⟨e', he', h3, -⟩ := h.symm.cut (run_c V).continuousOn iV hc hi (s := v') ⟨h2.1.le, h2.2⟩
  refine ⟨e', ⟨lt_of_le_of_ne he'.1 fun e1 => ?_, he'.2⟩, v', h2, ?_, h3.symm⟩
  · have h4 := h3.top
    rw [← e1, h.bot] at h4
    exact h2.1.ne' (iV ⟨h2.1.le, h2.2⟩ ⟨le_rfl, htv.le⟩ h4)
  · rintro _ ⟨r, hr, rfl⟩
    exact h1 ⟨by linarith [hr.1], by linarith [hr.2, min_le_right v (t+ε/2)]⟩

end IGBlueprint.Lib.N62_6Fin
