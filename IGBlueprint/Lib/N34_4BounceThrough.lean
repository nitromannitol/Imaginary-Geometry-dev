import IGBlueprint.Lib.N34_4BounceSector
import IGBlueprint.Lib.N34_4BounceFlat

/-!
# Node 34.4: corners just before a point at which a path has met a wall again and again

`corner_through`: the path `c` meets the arc `a` at `c sc = a r` and is near `sc` on one side of it. Then one region,
one end time `b > sc` and one length `κ` serve for every contact `c τ = a q` with `τ ∈ (sc - κ, sc)` after which the
path leaves the wall and meets it once more before `sc`: there is a corner for the wall `a ∪ c` up to `τ` whose path
runs to `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2P5 IGBlueprint.Lib.N27_5Fin

theorem corner_through {a c : ℝ → ℂ} (ac : Continuous a) (cc : Continuous c) {s₀ s₁ t₀ t₁ r sc : ℝ}
    (ai : InjOn a (Icc s₀ s₁)) (ci : InjOn c (Icc t₀ t₁)) (hr : r ∈ Ioo s₀ s₁) (hsc : sc ∈ Ioo t₀ t₁)
    (meet : a r = c sc) (G : ℂ ≃ₜ ℂ) (G0 : G (a r) = 0)
    (straight : ∃ N ∈ 𝓝 r, StrictMonoOn (fun t => (G (a t)).re) N ∧ ∀ t ∈ N, (G (a t)).im = 0)
    (side : ∀ᶠ v in 𝓝 sc, 0 ≤ (G (c v)).im) {B : Set ℂ} (Bo : IsOpen B) (hB : c sc ∈ B) :
    ∃ D ∈ regions, D ⊆ B ∧ ∃ b κ : ℝ, b ∈ Ioo sc t₁ ∧ 0 < κ ∧
      ∀ τ ∈ Ioo (sc - κ) sc, ∀ q ∈ Ioo s₀ s₁, a q = c τ →
      (∀ v ∈ Ico t₀ τ, ∀ t ∈ Icc s₀ s₁, a t = c v → t < q) →
      (∃ᶠ v in 𝓝[>] τ, c v ∉ a '' Icc s₀ s₁) → (∃ v ∈ Ioo τ sc, ∃ t ∈ Icc s₀ s₁, q < t ∧ a t = c v) →
      ∃ (E Wc Γ : Set ℂ) (j : ℝ → ℂ), (∀ z ∈ E, 0 < (G z).im) ∧ Corner D Wc Γ E j c τ b ∧
        D \ Wc = D \ (a '' Ioc s₀ s₁ ∪ c '' Ioc t₀ τ) ∧ j '' Ioo (-1) 1 ⊆ a '' Ioc s₀ s₁ ∪ c '' Ioc t₀ τ ∧
        (∃ ξ : ℝ → ℝ, Tendsto ξ (𝓝[<] τ) (𝓝[<] 0) ∧ ∀ᶠ v in 𝓝[<] τ, j (ξ v) = c v) ∧
        ∃ᶠ v in 𝓝[>] τ, c v ∈ E ∧ c v ∉ Wc := by
  have rI : r ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hr
  have scI : sc ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hsc
  have Gsc : G (c sc) = 0 := by rw [← meet, G0]
  -- the straight part of the wall
  obtain ⟨N₀, hN₀, mono, real⟩ := straight
  obtain ⟨η, η0, hη⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN₀ (isOpen_Ioo.mem_nhds hr))
  rw [Real.closedBall_eq_Icc] at hη
  have ηN : Icc (r - η) (r + η) ⊆ N₀ := hη.trans inter_subset_left
  have ηs : Icc (r - η) (r + η) ⊆ Ioo s₀ s₁ := hη.trans inter_subset_right
  set g : ℝ → ℝ := fun t => (G (a t)).re with hg
  have gc : Continuous g := Complex.continuous_re.comp (G.continuous.comp ac)
  have rm0 : r ∈ Icc (r - η) (r + η) := ⟨by linarith, by linarith⟩
  have lm : r - η ∈ Icc (r - η) (r + η) := left_mem_Icc.2 (by linarith)
  have rm : r + η ∈ Icc (r - η) (r + η) := right_mem_Icc.2 (by linarith)
  have gr0 : g r = 0 := by simp [hg, G0]
  have gl : g (r - η) < 0 := gr0 ▸ mono (ηN lm) (ηN rm0) (by linarith)
  have gr : 0 < g (r + η) := gr0 ▸ mono (ηN rm0) (ηN rm) (by linarith)
  have Gr : ∀ t ∈ Icc (r - η) (r + η), G (a t) = (g t : ℂ) := fun t ht =>
    Complex.ext (by simp [hg]) (by simp [real t (ηN ht)])
  have far : ∀ K : Set ℂ, IsCompact K → c sc ∉ K → ∃ d > 0, ∀ z ∈ K, d ≤ ‖G z‖ := by
    intro K Kc hK
    have h0 : (0 : ℂ) ∉ G '' K := by
      rintro ⟨z, hz, e⟩
      exact hK ((G.injective (e.trans Gsc.symm)) ▸ hz)
    obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 (Kc.image G.continuous).isClosed.isOpen_compl 0 h0
    refine ⟨d, d0, fun z hz => not_lt.1 fun h => ?_⟩
    exact hd (mem_ball_zero_iff.2 h) (mem_image_of_mem G hz)
  obtain ⟨da, da0, hda⟩ := far (a '' (Icc s₀ s₁ \ Ioo (r - η) (r + η)))
      ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image ac) (by
    rintro ⟨t, ht, e⟩
    have := ai ht.1 rI (e.trans meet.symm)
    exact ht.2 (this ▸ ⟨by linarith, by linarith⟩))
  have near0 : ∀ e > 0, ∃ h > 0, ∀ v ∈ Icc (sc - h) (sc + h), ‖G (c v)‖ < e := fun e e0 => by
    have h1 : ∀ᶠ v in 𝓝 sc, ‖G (c v)‖ < e :=
      (G.continuous.comp cc).norm.continuousAt.eventually (Iio_mem_nhds (by simp [Gsc, e0]))
    obtain ⟨h, h0, hh⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨h, h0, fun v hv => hh (by rw [Real.closedBall_eq_Icc]; exact hv)⟩
  -- the side
  obtain ⟨η₁, η₁0, hη₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem side (isOpen_Ioo.mem_nhds hsc) : {v | 0 ≤ (G (c v)).im} ∩ Ioo t₀ t₁ ∈ 𝓝 sc)
  have nb : ∀ v ∈ Icc (sc - η₁) (sc + η₁), 0 ≤ (G (c v)).im ∧ v ∈ Ioo t₀ t₁ := fun v hv =>
    hη₁ (by rw [Real.closedBall_eq_Icc]; exact hv)
  have lo : t₀ < sc - η₁ := (nb _ (left_mem_Icc.2 (by linarith))).2.1
  obtain ⟨dc, dc0, hdc⟩ := far (c '' Icc t₀ (sc - η₁)) (isCompact_Icc.image cc) (by
    rintro ⟨t, ht, e⟩
    have := ci ⟨ht.1, by linarith [ht.2, hsc.2]⟩ scI e
    linarith [ht.2])
  -- the radius
  set R := min (min da dc) (min (-g (r - η)) (g (r + η))) / 4 with hR
  have R0 : 0 < R := div_pos (lt_min (lt_min da0 dc0) (lt_min (by linarith) gr)) (by norm_num)
  have R4 : 4 * R = min (min da dc) (min (-g (r - η)) (g (r + η))) := by rw [hR]; ring
  have Rda : 4 * R ≤ da := R4.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have Rdc : 4 * R ≤ dc := R4.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have Rl : 4 * R ≤ -g (r - η) := R4.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have Rr : 4 * R ≤ g (r + η) := R4.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have walls : ∀ t ∈ Icc s₀ s₁, ‖G (a t)‖ < 4 * R → t ∈ Ioo (r - η) (r + η) := fun t ht h => by
    by_contra h'
    exact absurd (hda _ ⟨t, ⟨ht, h'⟩, rfl⟩) (not_le.2 (h.trans_le Rda))
  -- the exit bound and the neighbourhood free of the far past
  obtain ⟨h₄, h₄0, hh₄⟩ := near0 (R / 4) (by linarith)
  set ηe := min h₄ η₁ with hηe
  have ηe0 : 0 < ηe := lt_min h₄0 η₁0
  have ηe1 : ηe ≤ η₁ := min_le_right _ _
  have small4 : ∀ v ∈ Icc (sc - ηe) (sc + ηe), ‖G (c v)‖ < R / 4 := fun v hv => by
    have : ηe ≤ h₄ := min_le_left _ _
    exact hh₄ v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨d₂, d₂0, hd₂⟩ := far (c '' Icc t₀ (sc - ηe)) (isCompact_Icc.image cc) (by
    rintro ⟨t, ht, e⟩
    have := ci ⟨ht.1, by linarith [ht.2, hsc.2]⟩ scI e
    linarith [ht.2])
  set ν := min (R / 4) d₂ with hν
  have ν0 : 0 < ν := lt_min (by linarith) d₂0
  set N : Set ℂ := G ⁻¹' ball 0 ν with hN
  have No : IsOpen N := isOpen_ball.preimage G.continuous
  -- the region
  have as₀ : a s₀ ≠ c sc := fun h => by
    have := ai (left_mem_Icc.2 (hr.1.trans hr.2).le) rI (h.trans meet.symm)
    exact hr.1.ne this
  have ct₀ : c t₀ ≠ c sc := fun h => by
    have := ci (left_mem_Icc.2 (hsc.1.trans hsc.2).le) scI h
    exact hsc.1.ne this
  have U : B ∩ G ⁻¹' ball 0 (R / 4) ∩ {a s₀}ᶜ ∩ {c t₀}ᶜ ∈ 𝓝 (c sc) := by
    refine inter_mem (inter_mem (inter_mem (Bo.mem_nhds hB) ?_) (compl_singleton_mem_nhds as₀.symm))
      (compl_singleton_mem_nhds ct₀.symm)
    refine (isOpen_ball.preimage G.continuous).mem_nhds ?_
    show G (c sc) ∈ ball 0 (R / 4)
    rw [Gsc]
    exact mem_ball_self (by linarith)
  obtain ⟨ρ₀, ρ₀0, hρ₀⟩ := Metric.mem_nhds_iff.1 U
  obtain ⟨D, hD, scD, Dρ⟩ := exists_region (K := {c sc}) (U := ball (c sc) ρ₀) isCompact_singleton
    ((isConnected_compl_singleton_of_one_lt_rank (by simp) (c sc)).isPreconnected) isOpen_ball
    (singleton_subset_iff.2 (mem_ball_self ρ₀0)) isBounded_ball
  have scD' : c sc ∈ D := scD rfl
  have DU := Dρ.trans hρ₀
  have Do := regions_open hD
  -- the small radius about the meeting point
  obtain ⟨ρ₁, ρ₁0, hρ₁⟩ := Metric.isOpen_iff.1 (G.isOpenMap _ (No.inter Do)) 0
    ⟨c sc, ⟨show G (c sc) ∈ ball 0 ν by rw [Gsc]; exact mem_ball_self ν0, scD'⟩, Gsc⟩
  set ρ := min ρ₁ (R / 4) with hρ
  have ρ0 : 0 < ρ := lt_min ρ₁0 (by linarith)
  have ρR : ρ ≤ R / 4 := min_le_right _ _
  have inρ : ∀ z, ‖G z‖ < ρ → z ∈ interior N ∩ D := fun z hz => by
    obtain ⟨w, hw, e⟩ := hρ₁ (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))
    rw [No.interior_eq]
    exact G.injective e ▸ hw
  obtain ⟨h₅, h₅0, hh₅⟩ := near0 ρ ρ0
  set ηρ := min h₅ ηe with hηρ
  have ηρ0 : 0 < ηρ := lt_min h₅0 ηe0
  have ηρe : ηρ ≤ ηe := min_le_right _ _
  have smallρ : ∀ v ∈ Icc (sc - ηρ) (sc + ηρ), ‖G (c v)‖ < ρ := fun v hv => by
    have : ηρ ≤ h₅ := min_le_left _ _
    exact hh₅ v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have L0 : 0 < t₁ - t₀ := by linarith [hsc.1, hsc.2]
  set ε := min (min (ρ / (4 * R)) (ηρ / (2 * (t₁ - t₀)))) (1 / 2) with hε
  have ε0 : 0 < ε := lt_min (lt_min (div_pos ρ0 (by linarith)) (div_pos ηρ0 (by linarith))) (by norm_num)
  have ε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have εR : ε * R ≤ ρ / 4 := by
    have h : ε ≤ ρ / (4 * R) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have εL : ε * (t₁ - t₀) ≤ ηρ / 2 := by
    have h : ε ≤ ηρ / (2 * (t₁ - t₀)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have εR0 : 0 < ε * R := mul_pos ε0 R0
  obtain ⟨h₆, h₆0, hh₆⟩ := near0 (ε * R / 2) (by linarith)
  set κ := min (min h₆ (ηρ / 2)) ((t₁ - sc) / 2) with hκ
  have κ0 : 0 < κ := lt_min (lt_min h₆0 (by linarith)) (by linarith [hsc.2])
  have κ6 : κ ≤ h₆ := (min_le_left _ _).trans (min_le_left _ _)
  have κρ : κ ≤ ηρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have κt : κ ≤ (t₁ - sc) / 2 := min_le_right _ _
  set b := sc + κ with hb
  have bt : b < t₁ := by linarith [hsc.2]
  have tiny : ∀ v ∈ Icc (sc - κ) b, ‖G (c v)‖ < ε * R / 2 := fun v hv =>
    hh₆ v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨D, hD, fun z hz => (DU hz).1.1.1, b, κ, ⟨by linarith, bt⟩, κ0, ?_⟩
  intro τ hτ q hq meetq before leaves later
  set Q := c τ with hQ
  have τsc : τ < sc := hτ.2
  have τb : τ < b := by linarith
  have τI : τ ∈ Icc t₀ t₁ := ⟨by linarith [hτ.1, lo, κρ, ηρe, ηe1], by linarith [hsc.2]⟩
  have qI : q ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hq
  have GQt : ‖G Q‖ < ε * R / 2 := tiny τ ⟨hτ.1.le, τb.le⟩
  have εR1 : ε * R ≤ R := mul_le_of_le_one_left R0.le ε1.le
  have GQR : ‖G Q‖ < R / 4 := by linarith
  have qη : q ∈ Ioo (r - η) (r + η) := walls q qI (by rw [meetq]; linarith)
  have qη' := Ioo_subset_Icc_self qη
  have GQ : G Q = (g q : ℂ) := by rw [← meetq]; exact Gr q qη'
  have gqR : |g q| < R / 4 := by
    rw [GQ, Complex.norm_real, Real.norm_eq_abs] at GQR
    exact GQR
  -- the flat picture centred at the corner
  set F : ℂ ≃ₜ ℂ := G.trans (Homeomorph.addRight (-(G Q))) with hF
  have FG : ∀ z, F z = G z - G Q := fun z => by simp [hF, sub_eq_add_neg]
  have Fim : ∀ z, (F z).im = (G z).im := fun z => by rw [FG, GQ]; simp
  have FQ : F Q = 0 := by rw [FG, sub_self]
  have GF : ∀ z, ‖G z‖ ≤ ‖F z‖ + ‖G Q‖ := fun z => by
    have := norm_add_le (F z) (G Q)
    rwa [show F z + G Q = G z by rw [FG]; ring] at this
  have FG' : ∀ z, ‖F z‖ ≤ ‖G z‖ + ‖G Q‖ := fun z => by rw [FG]; exact norm_sub_le _ _
  have Fa : ∀ t ∈ Icc (r - η) (r + η), F (a t) = ((g t - g q : ℝ) : ℂ) := fun t ht => by
    rw [FG, Gr t ht, GQ, Complex.ofReal_sub]
  have flat_wall : ∀ z : ℂ, z.im = 0 → |z.re| ≤ R → ∃ t ∈ Ioo (r - η) (r + η), F (a t) = z := by
    intro z zi zr
    have h := intermediate_value_Ioo (by linarith : r - η ≤ r + η) gc.continuousOn
    obtain ⟨t, ht, e⟩ := h (show z.re + g q ∈ Ioo (g (r - η)) (g (r + η)) from
      ⟨by linarith [(abs_le.1 zr).1, (abs_lt.1 gqR).1], by linarith [(abs_le.1 zr).2, (abs_lt.1 gqR).2]⟩)
    refine ⟨t, ht, ?_⟩
    rw [Fa t (Ioo_subset_Icc_self ht), e]
    exact Complex.ext (by simp) (by simp [zi])
  -- the past of the path, from the corner back to the circle
  set Z : Set ℝ := Icc (sc - η₁) τ ∩ {x | R ≤ ‖F (c x)‖} with hZ
  have Zc : IsClosed Z := isClosed_Icc.inter (isClosed_le continuous_const (F.continuous.comp cc).norm)
  have τlo : sc - η₁ ≤ τ := by linarith [hτ.1, κρ, ηρe, ηe1]
  have Zne : Z.Nonempty := by
    refine ⟨sc - η₁, left_mem_Icc.2 τlo, ?_⟩
    have h1 := Rdc.trans (hdc _ ⟨_, right_mem_Icc.2 lo.le, rfl⟩)
    have h2 := GF (c (sc - η₁))
    show R ≤ ‖F (c (sc - η₁))‖
    linarith
  have Zb : BddAbove Z := ⟨τ, fun x hx => hx.1.2⟩
  set e := sSup Z with he
  have eZ : e ∈ Z := Zc.csSup_mem Zne Zb
  have eτ : e < τ := lt_of_le_of_ne eZ.1.2 fun h => by
    have h2 : R ≤ ‖F (c e)‖ := eZ.2
    rw [h, ← hQ, FQ, norm_zero] at h2
    linarith
  have inside : ∀ x ∈ Ioc e τ, ‖F (c x)‖ < R := fun x hx => by
    by_contra h
    have : x ≤ e := le_csSup Zb ⟨⟨eZ.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h⟩
    exact absurd this (not_le.2 hx.1)
  have eR : ‖F (c e)‖ = R := by
    refine le_antisymm (not_lt.1 fun h => ?_) eZ.2
    have iv := intermediate_value_Ioo' eτ.le (F.continuous.comp cc).norm.continuousOn
    obtain ⟨x, hx, e'⟩ := iv (show R ∈ Ioo ‖(F ∘ c) τ‖ ‖(F ∘ c) e‖ from ⟨by simp [← hQ, FQ, R0], h⟩)
    exact absurd (inside x ⟨hx.1, hx.2.le⟩) (not_lt.2 (le_of_eq e'.symm))
  have eexit : e < sc - ηe := by
    by_contra h
    have h1 := small4 e ⟨not_lt.1 h, by linarith [eτ, τsc]⟩
    have h2 := FG' (c e)
    linarith
  set α : ℝ → ℂ := fun x => c (τ - x * (τ - e)) with hα
  have αc : Continuous α := cc.comp (by fun_prop)
  have atime : ∀ x ∈ Icc (0 : ℝ) 1, τ - x * (τ - e) ∈ Icc e τ := fun x hx => by
    have h1 := mul_nonneg hx.1 (sub_nonneg.2 eτ.le)
    have h2 := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.2 eτ.le)
    exact ⟨by linarith, by linarith⟩
  have ein : Icc e τ ⊆ Icc t₀ t₁ := fun x hx =>
    ⟨by linarith [hx.1, eZ.1.1], hx.2.trans τI.2⟩
  have αi : InjOn α (Icc 0 1) := fun x hx y hy h => by
    have := ci (ein (atime x hx)) (ein (atime y hy)) h
    exact mul_right_cancel₀ (sub_pos.2 eτ).ne' (by linarith)
  have α0 : α 0 = Q := by simp [hα, hQ]
  have α1 : α 1 = c e := by simp [hα]
  -- the path after the corner
  have after : ∀ v ∈ Icc τ b, ‖F (c v)‖ < R ∧ 0 ≤ (F (c v)).im ∧ v ∈ Icc t₀ t₁ := fun v hv => by
    have h1 : sc - κ ≤ v := by linarith [hτ.1, hv.1]
    have h2 := tiny v ⟨h1, hv.2⟩
    have h3 := FG' (c v)
    have h4 := nb v ⟨by linarith [κρ, ηρe, ηe1], by linarith [hv.2, κρ, ηρe, ηe1]⟩
    exact ⟨by linarith, (Fim _).symm ▸ h4.1, Ioo_subset_Icc_self h4.2⟩
  have bI : b ∈ Icc t₀ t₁ := (after b (right_mem_Icc.2 τb.le)).2.2
  have onwall : ∀ v ∈ Icc τ b, (F (c v)).im = 0 → ∃ t ∈ Icc s₀ s₁, t ∈ Icc (r - η) (r + η) ∧ a t = c v := by
    intro v hv h
    obtain ⟨t, ht, et⟩ := flat_wall _ h ((Complex.abs_re_le_norm _).trans (after v hv).1.le)
    exact ⟨t, Ioo_subset_Icc_self (ηs (Ioo_subset_Icc_self ht)), Ioo_subset_Icc_self ht, F.injective et⟩
  have offwall : ∀ v ∈ Icc τ b, c v ∉ a '' Icc s₀ s₁ → 0 < (F (c v)).im := fun v hv h => by
    refine lt_of_le_of_ne (after v hv).2.1 fun e' => h ?_
    obtain ⟨t, ht, -, et⟩ := onwall v hv e'.symm
    exact ⟨t, ht, et⟩
  have offα : ∀ v ∈ Ioc τ b, c v ∉ α '' Icc 0 1 := by
    rintro v hv ⟨x, hx, e'⟩
    have := ci (ein (atime x hx)) (after v ⟨hv.1.le, hv.2⟩).2.2 e'
    linarith [(atime x hx).2, hv.1]
  set α' : ℝ → ℂ := fun x => F (α x) with hα'
  set c' : ℝ → ℂ := fun v => F (c v) with hc'
  have α'c : ContinuousOn α' (Icc 0 1) := (F.continuous.comp αc).continuousOn
  have c'c : ContinuousOn c' (Icc τ b) := (F.continuous.comp cc).continuousOn
  have α'0 : α' 0 = 0 := by simp only [hα', α0, FQ]
  have α'1 : R ≤ ‖α' 1‖ := by simp only [hα', α1, eR, le_refl]
  have α'u : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (α' x).im := fun x hx => by
    simp only [hα', Fim]
    refine (nb _ ⟨eZ.1.1.trans (atime x hx).1, ?_⟩).1
    linarith [(atime x hx).2]
  have c'R : ∀ v ∈ Ioc τ b, ‖c' v‖ < R := fun v hv => (after v ⟨hv.1.le, hv.2⟩).1
  have c'u : ∀ v ∈ Ioc τ b, 0 ≤ (c' v).im := fun v hv => (after v ⟨hv.1.le, hv.2⟩).2.1
  have c'off : ∀ v ∈ Ioc τ b, c' v ∉ α' '' Icc 0 1 := by
    rintro v hv ⟨x, hx, e'⟩
    exact offα v hv ⟨x, hx, F.injective e'⟩
  have c'nz : ∀ v ∈ Ioc τ b, c' v ≠ 0 := fun v hv h => by
    have := ci (after v ⟨hv.1.le, hv.2⟩).2.2 τI (F.injective (h.trans FQ.symm))
    exact hv.1.ne' this
  have h3 : ∀ᶠ v in 𝓝[>] τ, v ∈ Ioc τ b := Ioc_mem_nhdsGT τb
  obtain ⟨v₀, v₀a, v₀m⟩ := (leaves.and_eventually h3).exists
  have im₀ : 0 < (c' v₀).im := offwall v₀ ⟨v₀m.1.le, v₀m.2⟩ v₀a
  obtain ⟨v₁, v₁I, t₁', ht₁', qt, e₁⟩ := later
  have v₁m : v₁ ∈ Ioc τ b := ⟨v₁I.1, by linarith [v₁I.2]⟩
  have im₁ : (c' v₁).im = 0 := by
    have h1 := (after v₁ ⟨v₁m.1.le, v₁m.2⟩).1
    have h2 := GF (c v₁)
    have h4 := walls t₁' ht₁' (by rw [e₁]; linarith)
    simp only [hc', ← e₁, Fa t₁' (Ioo_subset_Icc_self h4), Complex.ofReal_im]
  obtain ⟨s', hs', onside, nosee⟩ := flat_choice R0 α'c α'0 α'1 α'u c'c c'R c'u c'off v₀m im₀
  have s1 : s' = 1 := by
    rcases hs' with h | h
    · exact h
    have h1 := onside v₁ v₁m im₁
    have h4 := walls t₁' ht₁' (by
      have h5 := (after v₁ ⟨v₁m.1.le, v₁m.2⟩).1
      have h6 := GF (c v₁)
      rw [e₁]; linarith)
    have pos : 0 < (c' v₁).re := by
      simp only [hc', ← e₁, Fa t₁' (Ioo_subset_Icc_self h4), Complex.ofReal_re]
      exact sub_pos.2 (mono (ηN qη') (ηN (Ioo_subset_Icc_self h4)) qt)
    rw [h] at h1
    linarith
  subst s1
  have hs : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have stays := flat_stays hs R0 α'c c'c c'R c'u c'off onside v₀m im₀
  have um : c' v₀ ∈ ball 0 R \ (α' '' Icc 0 1 ∪ halfAxis 1 R '' Icc 0 1) := by
    refine ⟨mem_ball_zero_iff.2 (c'R v₀ v₀m), ?_⟩
    rintro (h | ⟨x, -, e'⟩)
    · exact c'off v₀ v₀m h
    · rw [← e'] at im₀
      simp [halfAxis] at im₀
  set β : ℝ → ℂ := fun x => F.symm (halfAxis 1 R x) with hβ
  have hac : Continuous (halfAxis 1 R) := by unfold halfAxis; fun_prop
  have βc : Continuous β := F.symm.continuous.comp hac
  have βF : ∀ x, F (β x) = halfAxis 1 R x := fun x => F.apply_symm_apply _
  have βn : ∀ x ∈ Icc (0 : ℝ) 1, ‖F (β x)‖ = x * R := fun x hx => by
    rw [βF, halfAxis, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hx.1, abs_of_pos R0]
  have βa : ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ioo (r - η) (r + η), a t = β x ∧ q ≤ t := fun x hx => by
    obtain ⟨t, ht, e'⟩ := flat_wall (halfAxis 1 R x) (by simp [halfAxis]) (by
      have := βn x hx
      rw [βF] at this
      exact (Complex.abs_re_le_norm _).trans (this.le.trans (mul_le_of_le_one_left R0.le hx.2)))
    refine ⟨t, ht, F.injective (e'.trans (βF x).symm), ?_⟩
    have h1 : g t - g q = x * R := by
      rw [Fa t (Ioo_subset_Icc_self ht), halfAxis, one_mul, Complex.ofReal_inj] at e'
      exact e'
    refine not_lt.1 fun h => ?_
    have := mono (ηN (Ioo_subset_Icc_self ht)) (ηN qη') h
    linarith [mul_nonneg hx.1 R0.le]
  have β0 : β 0 = Q := by
    apply F.injective
    rw [βF, FQ]
    simp [halfAxis]
  have βi : InjOn β (Icc 0 1) := fun x _ y _ h => by
    have := congrArg F h
    rw [βF, βF, halfAxis, halfAxis, Complex.ofReal_inj, one_mul, one_mul] at this
    exact mul_right_cancel₀ R0.ne' this
  have αin : ∀ x ∈ Ico (0 : ℝ) 1, α x ∈ F ⁻¹' ball 0 R := fun x hx => by
    refine mem_ball_zero_iff.2 (inside _ ⟨?_, (atime x ⟨hx.1, hx.2.le⟩).2⟩)
    have := mul_lt_mul_of_pos_right hx.2 (sub_pos.2 eτ)
    linarith
  have αs : α 1 ∈ F ⁻¹' sphere 0 R := by
    rw [α1]
    exact mem_sphere_zero_iff_norm.2 eR
  have βin : ∀ x ∈ Ico (0 : ℝ) 1, β x ∈ F ⁻¹' ball 0 R := fun x hx => by
    refine mem_ball_zero_iff.2 ?_
    rw [βn x ⟨hx.1, hx.2.le⟩]
    exact mul_lt_of_lt_one_left R0 hx.2
  have βs : β 1 ∈ F ⁻¹' sphere 0 R := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [βn 1 (right_mem_Icc.2 zero_le_one), one_mul]
  have αβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, α x = β y → x = 0 ∧ y = 0 := by
    intro x hx y hy h
    obtain ⟨t, ht, e', qt⟩ := βa y hy
    have tI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self (ηs (Ioo_subset_Icc_self ht))
    have x0 : x = 0 := by
      by_contra hx0
      have xpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have h3 := mul_pos xpos (sub_pos.2 eτ)
      have vI : τ - x * (τ - e) ∈ Ico t₀ τ := ⟨(ein (atime x hx)).1, by linarith⟩
      exact absurd (before _ vI t tI (e'.trans h.symm)) (not_lt.2 qt)
    refine ⟨x0, βi hy (left_mem_Icc.2 zero_le_one) ?_⟩
    rw [β0, ← h, x0, α0]
  -- the wall
  set P : Set ℂ := a '' Icc s₀ s₁ ∪ c '' Icc t₀ τ with hP
  have Pcl : IsClosed P := ((isCompact_Icc.image ac).union (isCompact_Icc.image cc)).isClosed
  have Pconn : IsPreconnected P :=
    IsPreconnected.union Q ⟨q, qI, meetq⟩ ⟨τ, right_mem_Icc.2 τI.1, rfl⟩
      (isPreconnected_Icc.image a ac.continuousOn) (isPreconnected_Icc.image c cc.continuousOn)
  have αP : α '' Icc 0 1 ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inr ⟨_, ⟨(ein (atime x hx)).1, (atime x hx).2⟩, rfl⟩
  have βP : β '' Icc 0 1 ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, e', -⟩ := βa x hx
    exact Or.inl ⟨t, Ioo_subset_Icc_self (ηs (Ioo_subset_Icc_self ht)), e'⟩
  set E : Set ℂ := F ⁻¹' flatSide R α' 1 (c' v₀) with hE
  have Eup : ∀ z ∈ E, 0 < (G z).im := fun z hz =>
    Fim z ▸ flat_free hs R0 α'c α'0 um im₀ nosee hz
  have Ecomp : E = connectedComponentIn (F ⁻¹' ball 0 R \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) (c v₀) := by
    have img : F.symm '' (ball 0 R \ (α' '' Icc 0 1 ∪ halfAxis 1 R '' Icc 0 1)) =
        F ⁻¹' ball 0 R \ (α '' Icc 0 1 ∪ β '' Icc 0 1) := by
      rw [image_sdiff F.symm.injective, image_union, show F.symm '' (α' '' Icc 0 1) = α '' Icc 0 1 by
        rw [image_image]; simp [hα'], show F.symm '' (halfAxis 1 R '' Icc 0 1) = β '' Icc 0 1 by
        rw [image_image]]
      congr 1
      rw [F.image_symm]
    have h := F.symm.image_connectedComponentIn um
    rw [img, show F.symm (c' v₀) = c v₀ from F.symm_apply_apply _] at h
    rw [← h, hE]
    rw [F.image_symm]
    rfl
  have u₀mem : c v₀ ∈ F ⁻¹' ball 0 R \ (α '' Icc 0 1 ∪ β '' Icc 0 1) := by
    refine ⟨um.1, ?_⟩
    rintro (h | ⟨x, -, e'⟩)
    · exact offα v₀ v₀m h
    · have h : c' v₀ = halfAxis 1 R x := by simp only [hc', ← e', βF]
      rw [h] at im₀
      simp [halfAxis] at im₀
  have DF : D ⊆ F ⁻¹' ball 0 R := fun z hz => by
    have h1 : ‖G z‖ < R / 4 := mem_ball_zero_iff.1 (DU hz).1.1.2
    refine mem_ball_zero_iff.2 ?_
    linarith [FG' z]
  have free : Disjoint N (P ∩ E) := by
    refine disjoint_left.2 fun z hzN hz => ?_
    have zn : ‖G z‖ < ν := mem_ball_zero_iff.1 hzN
    have zR : ν ≤ R / 4 := min_le_left _ _
    have zi := Eup z hz.2
    rcases hz.1 with ⟨t, ht, rfl⟩ | ⟨v, hv, rfl⟩
    · have := walls t ht (by linarith)
      rw [Gr t (Ioo_subset_Icc_self this)] at zi
      simp at zi
    · rcases le_or_gt v e with h | h
      · exact absurd (hd₂ _ ⟨v, ⟨hv.1, h.trans eexit.le⟩, rfl⟩) (not_le.2 (zn.trans_le (min_le_right _ _)))
      · have hz2 := hz.2
        rw [Ecomp] at hz2
        refine (connectedComponentIn_subset _ _ hz2).2 (Or.inl ⟨(τ - v) / (τ - e), ⟨?_, ?_⟩, ?_⟩)
        · exact div_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 eτ.le)
        · exact (div_le_one (sub_pos.2 eτ)).2 (by linarith)
        · simp only [hα]
          rw [div_mul_cancel₀ _ (sub_pos.2 eτ).ne']
          congr 1
          ring
  -- the cuts of the two arcs
  have hsm : ∀ x ∈ Icc (0 : ℝ) ε, α x ∈ interior N ∩ D ∧ β x ∈ interior N ∩ D := fun x hx => by
    have x1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ε1.le⟩
    refine ⟨inρ _ (smallρ _ ⟨?_, ?_⟩), inρ _ ?_⟩
    · have h1 : x * (τ - e) ≤ ε * (t₁ - t₀) :=
        mul_le_mul hx.2 (by linarith [τI.2, (ein (left_mem_Icc.2 eτ.le)).1]) (sub_nonneg.2 eτ.le) ε0.le
      linarith [hτ.1]
    · linarith [(atime x x1).2]
    · have h1 := GF (β x)
      rw [βn x x1] at h1
      have h2 := mul_le_mul_of_nonneg_right hx.2 R0.le
      linarith
  have small : ∀ v ∈ Icc τ b, c v ∈ (interior N ∩ D) ∩ ((α '' Icc ε 1)ᶜ ∩ (β '' Icc ε 1)ᶜ) := by
    intro v hv
    have h1 : sc - κ ≤ v := by linarith [hτ.1, hv.1]
    have h2 := tiny v ⟨h1, hv.2⟩
    refine ⟨inρ _ (by linarith), ?_, ?_⟩
    · rintro ⟨x, hx, e'⟩
      have x1 : x ∈ Icc (0 : ℝ) 1 := ⟨ε0.le.trans hx.1, hx.2⟩
      have := ci (ein (atime x x1)) (after v hv).2.2 e'
      have h3 := mul_pos (ε0.trans_le hx.1) (sub_pos.2 eτ)
      linarith [hv.1]
    · rintro ⟨x, hx, e'⟩
      have x1 : x ∈ Icc (0 : ℝ) 1 := ⟨ε0.le.trans hx.1, hx.2⟩
      have h3 := βn x x1
      rw [e'] at h3
      have h4 := FG' (c v)
      have h5 := mul_le_mul_of_nonneg_right hx.1 R0.le
      linarith
  have offP : ∀ v ∈ Ioc τ b, 0 < (c' v).im → c v ∉ P := by
    rintro v hv im (⟨t, ht, e'⟩ | ⟨w, hw, e'⟩)
    · have hn := (after v ⟨hv.1.le, hv.2⟩).1
      have h2 := GF (c v)
      have := walls t ht (by rw [e']; linarith)
      simp only [hc', ← e', Fa t (Ioo_subset_Icc_self this), Complex.ofReal_im, lt_self_iff_false] at im
    · have := ci ⟨hw.1, hw.2.trans τI.2⟩ (after v ⟨hv.1.le, hv.2⟩).2.2 e'
      linarith [hw.2, hv.1]
  have pm : ∀ v ∈ Ioc τ b, (c v ∈ E ∧ c v ∉ P) ∨ c v ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 := by
    intro v hv
    rcases stays v hv with ⟨h, im⟩ | ⟨x, hx, e'⟩
    · exact Or.inl ⟨h, offP v hv im⟩
    · exact Or.inr (Or.inr ⟨x, hx, F.injective ((βF x).trans e')⟩)
  obtain ⟨Γ, j, hC, hcut, j0, jl, jr⟩ := two_arc_corner_flat F R0 αc.continuousOn αi α0 αin αs βc.continuousOn βi
    β0 βin βs αβ Pcl Pconn αP βP u₀mem Ecomp Do (regions_compl hD) DF free ε0 ε1 hsm τb cc.continuousOn hQ.symm
    pm small
  have cut : D \ P = D \ (a '' Ioc s₀ s₁ ∪ c '' Ioc t₀ τ) := by
    refine Subset.antisymm (sdiff_subset_sdiff_right (union_subset_union (image_mono Ioc_subset_Icc_self)
      (image_mono Ioc_subset_Icc_self))) fun z hz => ⟨hz.1, ?_⟩
    rintro (⟨t, ht, e'⟩ | ⟨v, hv, e'⟩)
    · rcases ht.1.lt_or_eq with h | h
      · exact hz.2 (Or.inl ⟨t, ⟨h, ht.2⟩, e'⟩)
      · exact (DU hz.1).1.2 (by rw [mem_singleton_iff, h, e'])
    · rcases hv.1.lt_or_eq with h | h
      · exact hz.2 (Or.inr ⟨v, ⟨h, hv.2⟩, e'⟩)
      · exact (DU hz.1).2 (by rw [mem_singleton_iff, h, e'])
  refine ⟨E, P ∪ Γ, Γ, j, Eup, hC, hcut.trans cut, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x 0 with h | h
    · rw [jl x h]
      have xI : -x * ε ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (by linarith) ε0.le,
        mul_le_one₀ (by linarith [hx.1]) ε0.le ε1.le⟩
      exact Or.inr ⟨_, ⟨by linarith [(atime _ xI).1, eZ.1.1], (atime _ xI).2⟩, rfl⟩
    · rw [jr x h]
      have xI : x * ε ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg h.le ε0.le, mul_le_one₀ hx.2.le ε0.le ε1.le⟩
      obtain ⟨t, ht, e', -⟩ := βa _ xI
      have := ηs (Ioo_subset_Icc_self ht)
      exact Or.inl ⟨t, ⟨this.1, this.2.le⟩, e'⟩
  · have k0 : 0 < (τ - e) * ε := mul_pos (sub_pos.2 eτ) ε0
    refine ⟨fun v => (v - τ) / ((τ - e) * ε), ?_, ?_⟩
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun v => (v - τ) / ((τ - e) * ε)) (𝓝 τ) (𝓝 ((τ - τ) / ((τ - e) * ε))) :=
          ((continuous_id.sub continuous_const).div_const _).tendsto τ
        rw [sub_self, zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact div_neg_of_neg_of_pos (sub_neg.2 hv) k0
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [jl _ (div_neg_of_neg_of_pos (sub_neg.2 hv) k0).le]
      simp only [hα]
      congr 1
      have := (sub_pos.2 eτ).ne'
      have := ε0.ne'
      field_simp
      ring
  · refine (leaves.and_eventually h3).mono fun v hv => ?_
    obtain ⟨hna, hvI⟩ := hv
    have im : 0 < (c' v).im := offwall v ⟨hvI.1.le, hvI.2⟩ hna
    have vE : c v ∈ E := by
      rcases stays v hvI with ⟨h, -⟩ | ⟨x, -, e'⟩
      · exact h
      · rw [show c' v = halfAxis 1 R x from e'.symm] at im
        simp [halfAxis] at im
    refine ⟨vE, fun h => ?_⟩
    have : c v ∈ D \ P := ⟨(small v ⟨hvI.1.le, hvI.2⟩).1.2, offP v hvI im⟩
    rw [← hcut] at this
    exact this.2 h

end IGBlueprint.Lib.N34_4
