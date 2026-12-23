import IGBlueprint.Lib.N27_4FinFirst

/-!
# Node 27.4: nesting the charts

`Wedge`: a plate whose boundary line runs back along the incoming line to its real root and forward
along the receiving line. `wedge_pocket`: the first-contact chart composed with the pocket chart.
`wedge_landing`: composed further with the zipper at a landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint
open QuantumZipper (Hbar)

variable {e : Side} {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ s₁ t₁ : ℝ≥0} {xa xb : ℝ}

theorem side_sign (e : Side) : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
theorem side_sq (e : Side) : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
theorem side_ne (e : Side) : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
theorem side_abs (e : Side) (t : ℝ) : |e.sign * t| = |t| := by
  rcases side_sign e with h | h <;> rw [h] <;> simp

/-- Small arguments at all far points on one side. -/
def FarTame (e : Side) (W : ℂ → ℂ) (α : ℂ → ℝ) : Prop :=
  ∀ δ > 0, ∃ R : ℝ, ∀ t : ℝ, R < t → Tame W α (e.sign * t) δ

/-- The boundary line of a wedge. -/
def rim (e : Side) (Γ Δ : ℝ≥0 → ℂ) (s t : ℝ≥0) (xb : ℝ) : ℝ → ℂ :=
  glue (back Δ t xb e.sign) (ahead Γ s)

structure Wedge (e : Side) (Γ Δ : ℝ≥0 → ℂ) (xb : ℝ) (W : ℂ → ℂ) (α : ℂ → ℝ) (s t : ℝ≥0) : Prop where
  plate : Plate W α
  bank : Banked W (rim e Γ Δ s t xb)
  tame : FarTame e W α
  avoid : ∀ z ∈ QuantumZipper.H, ∀ u, W z ≠ Γ u
  clock : ∃ V : ℝ ≃o ℝ, V 0 = 0 ∧ ∀ u : ℝ, W ((e.sign * u : ℝ) : ℂ) = rim e Γ Δ s t xb (V u)

theorem real_tendsto {F : ℂ → ℂ} {β : ℂ → ℝ} (hF : Plate F β) (e : Side) :
    Tendsto (fun t : ℝ => ‖F ((e.sign * t : ℝ) : ℂ)‖) atTop atTop := by
  refine hF.far.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun t => real_mem_Hbar _)⟩)
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_abs_atTop_atTop.congr fun t => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, side_abs]

theorem FarTame.comp {G F : ℂ → ℂ} {α β : ℂ → ℝ} (hG : FarTame e G α) (hF : Plate F β)
    (hFt : FarTame e F β) (hs : ∀ᶠ t : ℝ in atTop, ∃ y > 0, F ((e.sign * t : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ)) :
    FarTame e (G ∘ F) (fun z => α (F z) + β z) := by
  intro δ hδ
  obtain ⟨R, hR⟩ := hG (δ / 2) (half_pos hδ)
  obtain ⟨R', hR'⟩ := hFt (δ / 2) (half_pos hδ)
  obtain ⟨R'', h2⟩ := eventually_atTop.1 (hs.and ((real_tendsto hF e).eventually (eventually_gt_atTop R)))
  refine ⟨max R' R'', fun t ht => ?_⟩
  obtain ⟨⟨y, hy, hy'⟩, h3⟩ := h2 t ((le_max_right _ _).trans ht.le)
  rw [hy', Complex.norm_real, Real.norm_eq_abs, side_abs, abs_of_pos hy] at h3
  have h4 := Tame.comp hF (hR' t ((le_max_left _ _).trans_lt ht)) (hR y h3) hy'
  rwa [add_halves] at h4

/-- **Composition with an inner chart.** -/
theorem banked_comp {G F : ℂ → ℂ} {α β : ℂ → ℝ} {σ σ' : ℝ → ℂ} (hG : Plate G α) (hB : Banked G σ)
    (hF : Plate F β) (hl : Continuous σ' ∧ Function.Injective σ' ∧
      Tendsto (fun t => ‖σ' t‖) (cocompact ℝ) atTop) {T : Set ℂ}
    (hT : ∀ z ∈ QuantumZipper.H, F z ∉ T)
    (hoff : ∀ u, ∃ w ∈ Hbar, (w.im = 0 ∨ w ∈ T) ∧ G w = σ' u)
    (hbd : ∀ x : ℝ, G (F x) ∈ range σ') : Banked (G ∘ F) σ' := by
  have hP := hG.comp hF
  refine ⟨hP.cont, hP.hol, hP.inj, hP.far, hl.1, hl.2.1, hl.2.2, ?_, hbd⟩
  rintro z hz ⟨u, hu⟩
  obtain ⟨w, hw, hw', hwu⟩ := hoff u
  have hFz := hF.up hz
  have h1 : F z = w := bank_inj hB (show (0:ℝ) ≤ (F z).im from (show (0:ℝ) < _ from hFz).le) hw
    (by rw [hwu, hu]; rfl)
  rcases hw' with h2 | h2
  · rw [← h1] at h2; exact absurd h2 (show (0:ℝ) < _ from hFz).ne'
  · exact hT z hz (h1 ▸ h2)

theorem le_ahead {s : ℝ≥0} {u : ℝ} (h : 0 ≤ u) : s ≤ ((s : ℝ) + u).toNNReal := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (add_nonneg s.coe_nonneg h)]; linarith

theorem rim_le {s t : ℝ≥0} {u : ℝ} (h : u ≤ 0) :
    rim e Γ Δ s t xb u = Γ ((s : ℝ) + -u).toNNReal := by
  unfold rim
  rw [glue_neg h]; rfl

/-- The rim is a proper simple line. -/
theorem rim_line (hΓc : Continuous Γ) (hΓi : Function.Injective Γ)
    (hΓf : Tendsto (fun t => ‖Γ t‖) atTop atTop) (hΓu : ∀ s ≥ s₁, 0 < (Γ s).im)
    (hΔ0 : Δ 0 = xb) (hΔc : ContinuousOn Δ (Icc 0 t₁)) (hΔi : InjOn Δ (Icc 0 t₁))
    (hΔu : ∀ t ∈ Ioc 0 t₁, 0 < (Δ t).im) (hm : Γ s₁ = Δ t₁)
    (hd : ∀ s ≥ s₁, ∀ t ≤ t₁, Γ s = Δ t → s = s₁ ∧ t = t₁) :
    Continuous (rim e Γ Δ s₁ t₁ xb) ∧ Function.Injective (rim e Γ Δ s₁ t₁ xb) ∧
      Tendsto (fun t => ‖rim e Γ Δ s₁ t₁ xb t‖) (cocompact ℝ) atTop := by
  refine glue_line (ray_back (side_ne e) hΔ0 hΔc hΔi hΔu) (ray_ahead hΓc hΓi hΓf)
    (by rw [back_zero, ahead_zero, hm]) fun s t hs ht hst => ?_
  have hge : s₁ ≤ ((s₁ : ℝ) + t).toNNReal := le_ahead ht
  rcases le_or_gt s t₁ with h1 | h1
  · rw [back_le h1] at hst
    obtain ⟨h2, h3⟩ := hd _ hge _ (by rw [Real.toNNReal_le_iff_le_coe]; linarith) hst.symm
    have h4 := congrArg NNReal.toReal h2
    have h5 := congrArg NNReal.toReal h3
    rw [Real.coe_toNNReal _ (add_nonneg s₁.coe_nonneg ht)] at h4
    rw [Real.coe_toNNReal _ (by linarith)] at h5
    constructor <;> linarith
  · rw [back_ge hΔ0 h1.le] at hst
    have h2 := hΓu _ hge
    rw [show Γ _ = _ from hst.symm, Complex.ofReal_im] at h2
    exact absurd h2 (lt_irrefl _)

theorem rim_neg {s t : ℝ≥0} (u : ℝ≥0) (h : s ≤ u) : rim e Γ Δ s t xb (-(u - s)) = Γ u := by
  unfold rim
  rw [glue_neg (by have : (s:ℝ) ≤ u := h; linarith), neg_neg, ahead_time]

theorem rim_pos {s t : ℝ≥0} (hm : Γ s = Δ t) {u : ℝ} (h : 0 ≤ u) :
    rim e Γ Δ s t xb u = back Δ t xb e.sign u :=
  glue_nonneg (by rw [back_zero, ahead_zero, hm]) h

/-- What the pocket chart of the receiving line does. -/
structure PocketMap (e : Side) (P : ℂ → ℂ) (β : ℂ → ℝ) (T : Set ℂ) : Prop where
  plate : Plate P β
  off : ∀ z ∈ QuantumZipper.H, P z ∉ T
  zero : P 0 = 0
  bank : ∀ t > 0, P ((-(e.sign * t) : ℝ) : ℂ) ∈ T
  base : ∀ t > 0, ∃ y > 0, P ((e.sign * t : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ)
  tame : FarTame e P β

theorem neg_or_pos (e : Side) (x : ℝ) :
    x = 0 ∨ (∃ t > 0, x = e.sign * t) ∨ ∃ t > 0, x = -(e.sign * t) := by
  rcases lt_trichotomy (e.sign * x) 0 with h | h | h
  · refine Or.inr (Or.inr ⟨-(e.sign * x), by linarith, ?_⟩)
    rw [mul_neg, neg_neg, ← mul_assoc, side_sq, one_mul]
  · exact Or.inl ((mul_eq_zero.1 h).resolve_left (side_ne e))
  · refine Or.inr (Or.inl ⟨e.sign * x, h, ?_⟩)
    rw [← mul_assoc, side_sq, one_mul]

/-- **The wedge of the first contact.** -/
theorem wedge_pocket {ψ : ℂ → ℂ} {α : ℂ → ℝ} (hψ : Plate ψ α)
    (hB : Banked ψ (glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign))))
    (hV : ∃ V : ℝ ≃o ℝ, V 0 = 0 ∧ ∀ t : ℝ, ψ ((e.sign * t : ℝ) : ℂ) =
      glue (back Δ t₀ xb e.sign) (back Γ s₀ xa (-e.sign)) (V t)) (hψt : FarTame e ψ α)
    (hψ0 : ψ 0 = Γ s₀) {P : ℂ → ℂ} {β : ℂ → ℝ} {T : Set ℂ} (hP : PocketMap e P β T) (hTb : T ⊆ Hbar)
    (hT1 : ∀ z ∈ T, ∃ s ≥ s₀, ψ z = Γ s) (hT2 : ∀ s ≥ s₀, ∃ z ∈ T, ψ z = Γ s)
    (hΓc : Continuous Γ) (hΓi : Function.Injective Γ)
    (hΓf : Tendsto (fun t => ‖Γ t‖) atTop atTop) (hΓu : ∀ s ≥ s₀, 0 < (Γ s).im)
    (hΔ0 : Δ 0 = xb) (hΔc : ContinuousOn Δ (Icc 0 t₀)) (hΔi : InjOn Δ (Icc 0 t₀))
    (hΔu : ∀ t ∈ Ioc 0 t₀, 0 < (Δ t).im) (hm : Γ s₀ = Δ t₀)
    (hd : ∀ s ≥ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀) :
    Wedge e Γ Δ xb (ψ ∘ P) (fun z => α (P z) + β z) s₀ t₀ := by
  obtain ⟨V, hV0, hV⟩ := hV
  have h0 : back Δ t₀ xb e.sign 0 = back Γ s₀ xa (-e.sign) 0 := by rw [back_zero, back_zero, hm]
  have hVp : ∀ {t : ℝ}, 0 < t → 0 < V t := fun ht => by rw [← hV0]; exact V.strictMono ht
  have hpos : ∀ t > 0, ψ (P ((e.sign * t : ℝ) : ℂ)) ∈ rim e Γ Δ s₀ t₀ xb '' Ioi 0 := by
    intro t ht
    obtain ⟨y, hy, he⟩ := hP.base t ht
    refine ⟨V y, hVp hy, ?_⟩
    rw [he, hV, rim_pos hm (hVp hy).le, glue_nonneg h0 (hVp hy).le]
  have hbank : Banked (ψ ∘ P) (rim e Γ Δ s₀ t₀ xb) := by
    refine banked_comp hψ hB hP.plate
      (rim_line hΓc hΓi hΓf hΓu hΔ0 hΔc hΔi hΔu hm hd) hP.off (fun u => ?_) fun x => ?_
    · rcases le_or_gt u 0 with hu | hu
      · obtain ⟨z, hz, h1⟩ := hT2 ((s₀ : ℝ) + -u).toNNReal (le_ahead (neg_nonneg.2 hu))
        refine ⟨z, hTb hz, Or.inr hz, ?_⟩
        rw [h1, rim_le hu]
      · refine ⟨((e.sign * V.symm u : ℝ) : ℂ), real_mem_Hbar _, Or.inl (Complex.ofReal_im _), ?_⟩
        rw [hV, OrderIso.apply_symm_apply, glue_pos hu, rim_pos hm hu.le]
    · rcases neg_or_pos e x with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · refine ⟨0, ?_⟩
        rw [Complex.ofReal_zero, hP.zero, hψ0, rim_pos hm le_rfl, back_zero, hm]
      · obtain ⟨u, -, hu⟩ := hpos t ht
        exact ⟨u, hu⟩
      · obtain ⟨s, hs, h1⟩ := hT1 _ (hP.bank t ht)
        exact ⟨-(s - s₀), by rw [rim_neg s hs, h1]⟩
  refine ⟨hψ.comp hP.plate, hbank, hψt.comp hP.plate hP.tame ?_, fun z hz s hs => ?_,
    Banked.clock hbank ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hP.base t ht
  · rcases le_or_gt s₀ s with h1 | h1
    · exact hbank.off z hz ⟨-(s - s₀), by rw [rim_neg s h1, hs]⟩
    · have h2 : (s : ℝ) < s₀ := h1
      refine hB.off (P z) (hP.plate.up hz) ⟨-(s₀ - s), ?_⟩
      rw [glue_neg (by linarith), neg_neg, back_time]
      exact hs.symm
  · show ψ (P 0) = _
    rw [hP.zero, hψ0, rim_pos hm le_rfl, back_zero, hm]
  · obtain ⟨u, hu, h1⟩ := hpos 1 one_pos
    exact ⟨1, one_pos, u, hu, h1.symm⟩

/-- What the zipper of the incoming branch `q` at a landing `r` does. -/
structure LandingMap (e : Side) (F : ℂ → ℂ) (β : ℂ → ℝ) (q : ℝ≥0 → ℂ) (r : ℝ≥0) (y₁ : ℝ) : Prop where
  plate : Plate F β
  off : ∀ z ∈ QuantumZipper.H, F z ∉ q '' Icc 0 r
  zero : F 0 = q r
  tip : 0 ≤ y₁ ∧ q r = ((-(e.sign * y₁) : ℝ) : ℂ)
  bank : ∀ t > 0, F ((-(e.sign * t) : ℝ) : ℂ) ∈ q '' Icc 0 r ∨
    ∃ y ≥ y₁, F ((-(e.sign * t) : ℝ) : ℂ) = ((-(e.sign * y) : ℝ) : ℂ)
  base : ∀ t > 0, F ((e.sign * t : ℝ) : ℂ) ∈ q '' Icc 0 r ∨
    ∃ y > 0, F ((e.sign * t : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ)
  record : ∀ τ ≤ r, ∀ y ≥ y₁, q τ = ((-(e.sign * y) : ℝ) : ℂ) → τ = r
  tame : FarTame e F β

/-- **The wedge of a landing.** -/
theorem wedge_landing {G : ℂ → ℂ} {α : ℂ → ℝ} (hG : Wedge e Γ Δ xb G α s₀ t₀) {F : ℂ → ℂ} {β : ℂ → ℝ}
    {q : ℝ≥0 → ℂ} {r : ℝ≥0} {y₁ : ℝ} (hF : LandingMap e F β q r y₁) (hqc : ContinuousOn q (Icc 0 r))
    (hqb : ∀ τ ≤ r, q τ ∈ Hbar) {ρ : ℝ≥0 → ℝ≥0} (hρm : StrictMono ρ) (hρ0 : ρ 0 = t₀)
    (hρs : ∀ t ≥ t₀, ∃ τ, ρ τ = t) (hq : ∀ τ, G (q τ) = Δ (ρ τ))
    (hΓc : Continuous Γ) (hΓi : Function.Injective Γ)
    (hΓf : Tendsto (fun t => ‖Γ t‖) atTop atTop) (hΓu : ∀ s ≥ s₀, 0 < (Γ s).im)
    (hΔ0 : Δ 0 = xb) (hΔc : Continuous Δ) (hΔi : Function.Injective Δ)
    (hΔu : ∀ t > 0, 0 < (Δ t).im) (hm : Γ s₀ = Δ t₀)
    (hd : ∀ s ≥ s₀, ∀ t ≤ t₀, Γ s = Δ t → s = s₀ ∧ t = t₀) :
    ∃ s₁ ≥ s₀, Γ s₁ = Δ (ρ r) ∧ Wedge e Γ Δ xb (G ∘ F) (fun z => α (F z) + β z) s₁ (ρ r) := by
  obtain ⟨V, hV0, hV⟩ := hG.clock
  have hVn : ∀ {y : ℝ}, 0 ≤ y → V (-y) ≤ 0 := fun hy => by
    rw [← hV0]; exact V.monotone (neg_nonpos.2 hy)
  have hVp : ∀ {t : ℝ}, 0 < t → 0 < V t := fun ht => by rw [← hV0]; exact V.strictMono ht
  have ht : t₀ ≤ ρ r := by rw [← hρ0]; exact hρm.monotone bot_le
  -- values of `G` on the receiving side
  have hGn : ∀ {y : ℝ}, 0 ≤ y → G ((-(e.sign * y) : ℝ) : ℂ) = Γ ((s₀ : ℝ) + -V (-y)).toNNReal := by
    intro y hy
    rw [show -(e.sign * y) = e.sign * -y by ring, hV]
    exact glue_neg (hVn hy)
  obtain ⟨s₁, hs₁⟩ : ∃ s : ℝ≥0, s = ((s₀ : ℝ) + -V (-y₁)).toNNReal := ⟨_, rfl⟩
  have hs₁r : (s₁ : ℝ) = s₀ + -V (-y₁) := by
    rw [hs₁]
    exact Real.coe_toNNReal _ (add_nonneg s₀.coe_nonneg (neg_nonneg.2 (hVn hF.tip.1)))
  have hs₁0 : s₀ ≤ s₁ := by rw [← NNReal.coe_le_coe, hs₁r]; linarith [hVn hF.tip.1]
  have hm1 : Γ s₁ = Δ (ρ r) := by rw [← hq, hF.tip.2, hGn hF.tip.1, hs₁]
  have hGi := bank_inj hG.bank
  -- later points of the receiving line come from far points
  have hfar : ∀ s ≥ s₁, ∃ y ≥ y₁, G ((-(e.sign * y) : ℝ) : ℂ) = Γ s := by
    intro s hs
    have hs' : (s₁ : ℝ) ≤ s := hs
    have h1 : V.symm (-(s - s₀)) ≤ -y₁ := by
      rw [OrderIso.symm_apply_le]; linarith
    refine ⟨-V.symm (-(s - s₀)), by linarith, ?_⟩
    rw [hGn (by linarith [hF.tip.1]), neg_neg, OrderIso.apply_symm_apply, neg_neg, add_sub_cancel,
      Real.toNNReal_coe]
  have hd1 : ∀ s ≥ s₁, ∀ t ≤ ρ r, Γ s = Δ t → s = s₁ ∧ t = ρ r := by
    intro s hs t htr hst
    have key : t = ρ r := by
      rcases le_or_gt t₀ t with h1 | h1
      · obtain ⟨τ, rfl⟩ := hρs t h1
        have h2 : τ ≤ r := hρm.le_iff_le.1 htr
        obtain ⟨y, hy, hy'⟩ := hfar s hs
        have h3 := hGi (real_mem_Hbar _) (hqb τ h2) (by rw [hy', hq, hst])
        rw [hF.record τ h2 y hy h3.symm]
      · exact absurd (hd s (hs₁0.trans hs) t h1.le hst).2 h1.ne
    exact ⟨hΓi (by rw [hst, key, hm1]), key⟩
  have hρr : (t₀ : ℝ) ≤ ρ r := ht
  have hbackT : ∀ {u : ℝ}, 0 < u → ∃ v > 0, G ((e.sign * u : ℝ) : ℂ) = rim e Γ Δ s₁ (ρ r) xb v := by
    intro u hu
    have h2 : 0 < V u + (ρ r - t₀) := by linarith [hVp hu]
    refine ⟨V u + (ρ r - t₀), h2, ?_⟩
    rw [hV, rim_pos hm (hVp hu).le, rim_pos hm1 h2.le]
    rcases le_or_gt (V u) t₀ with h1 | h1
    · rw [back_le h1, back_le (by linarith)]
      congr 2; ring
    · rw [back_ge hΔ0 h1.le, back_ge hΔ0 (by linarith)]
      congr 2; ring
  have hbank : Banked (G ∘ F) (rim e Γ Δ s₁ (ρ r) xb) := by
    refine banked_comp hG.plate hG.bank hF.plate (rim_line hΓc hΓi hΓf (fun s hs => hΓu s (hs₁0.trans hs))
      hΔ0 hΔc.continuousOn hΔi.injOn (fun t ht => hΔu t ht.1) hm1 hd1) hF.off (fun u => ?_) fun x => ?_
    · rcases le_or_gt u 0 with hu | hu
      · obtain ⟨y, -, hy⟩ := hfar ((s₁ : ℝ) + -u).toNNReal (le_ahead (neg_nonneg.2 hu))
        exact ⟨_, real_mem_Hbar _, Or.inl (Complex.ofReal_im _), by rw [hy, rim_le hu]⟩
      · rw [rim_pos hm1 hu.le]
        rcases le_or_gt u (ρ r - t₀) with h1 | h1
        · have h2 : u ≤ ρ r := by linarith [t₀.2]
          obtain ⟨τ, hτ⟩ := hρs ((ρ r : ℝ) - u).toNNReal (by
            show t₀ ≤ _
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; linarith)
          have h3 : τ ≤ r := by
            rw [← hρm.le_iff_le, hτ, Real.toNNReal_le_iff_le_coe]; linarith
          exact ⟨q τ, hqb τ h3, Or.inr ⟨τ, ⟨bot_le, h3⟩, rfl⟩, by rw [hq, hτ, back_le h2]⟩
        · have h2 : 0 < u - (ρ r - t₀) := by linarith
          refine ⟨((e.sign * V.symm (u - (ρ r - t₀)) : ℝ) : ℂ), real_mem_Hbar _,
            Or.inl (Complex.ofReal_im _), ?_⟩
          rw [hV, OrderIso.apply_symm_apply, rim_pos hm h2.le]
          rcases le_or_gt (u - (ρ r - t₀)) t₀ with h4 | h4
          · rw [back_le h4, back_le (by linarith)]
            congr 2; ring
          · rw [back_ge hΔ0 h4.le, back_ge hΔ0 (by linarith)]
            congr 2; ring
    · have hq' : ∀ z ∈ q '' Icc 0 r, G z ∈ range (rim e Γ Δ s₁ (ρ r) xb) := by
        rintro _ ⟨τ, hτ, rfl⟩
        have h1 : (ρ τ : ℝ) ≤ ρ r := hρm.monotone hτ.2
        exact ⟨ρ r - ρ τ, by rw [rim_pos hm1 (by linarith), back_time, hq]⟩
      rcases neg_or_pos e x with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [Complex.ofReal_zero, hF.zero]
        exact hq' _ ⟨r, ⟨bot_le, le_rfl⟩, rfl⟩
      · rcases hF.base t ht with h1 | ⟨y, hy, h1⟩
        · exact hq' _ h1
        · obtain ⟨v, -, hv⟩ := hbackT hy
          rw [h1]; exact ⟨v, hv.symm⟩
      · rcases hF.bank t ht with h1 | ⟨y, hy, h1⟩
        · exact hq' _ h1
        · have hy0 : 0 ≤ y := hF.tip.1.trans hy
          rw [h1, hGn hy0]
          have h2 : s₁ ≤ ((s₀ : ℝ) + -V (-y)).toNNReal := by
            rw [← NNReal.coe_le_coe, hs₁r, Real.coe_toNNReal _ (by linarith [hVn hy0, s₀.2])]
            linarith [V.monotone (neg_le_neg hy)]
          exact ⟨_, rim_neg _ h2⟩
  have hev : ∀ᶠ t : ℝ in atTop, ∃ y > 0, F ((e.sign * t : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := r)).exists_bound_of_continuousOn hqc
    filter_upwards [eventually_gt_atTop (0 : ℝ), (real_tendsto hF.plate e).eventually (eventually_gt_atTop C)]
      with t ht h2
    rcases hF.base t ht with ⟨τ, hτ, h3⟩ | h3
    · rw [← h3] at h2
      exact absurd (hC τ hτ) (not_le.2 h2)
    · exact h3
  refine ⟨s₁, hs₁0, hm1, hG.plate.comp hF.plate, hbank, hG.tame.comp hF.plate hF.tame hev,
    fun z hz u => hG.avoid (F z) (hF.plate.up hz) u, Banked.clock hbank ?_ ?_⟩
  · show G (F 0) = _
    rw [hF.zero, hq, rim_pos hm1 le_rfl, back_zero]
  · obtain ⟨t, ⟨y, hy, h1⟩, ht⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
    obtain ⟨v, hv, h2⟩ := hbackT hy
    exact ⟨t, ht, v, hv, by show G (F _) = _; rw [h1, h2]⟩

end IGBlueprint.Lib.N27_4Fin
