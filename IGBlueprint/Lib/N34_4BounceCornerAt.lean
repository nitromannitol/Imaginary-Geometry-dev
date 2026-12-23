import IGBlueprint.Lib.N34_4BounceSector
import IGBlueprint.Lib.N34_4BounceFlat

/-!
# Node 34.4: the corner at an isolated contact of a path with a wall

`corner_at`: a path `c` meets the arc `a` at `c τ = a q`, not just before `τ`, leaves it after `τ`, and is near `τ`
on one side of it. Then in every small disc there is a corner for the wall `a ∪ c` up to `τ`, with the path `c` after
`τ` in it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2P5 IGBlueprint.Lib.N27_5Fin

theorem corner_at {a c : ℝ → ℂ} (ac : Continuous a) (cc : Continuous c) {s₀ s₁ t₀ t₁ q τ : ℝ}
    (ai : InjOn a (Icc s₀ s₁)) (ci : InjOn c (Icc t₀ t₁)) (hq : q ∈ Ioo s₀ s₁) (hτ : τ ∈ Ioo t₀ t₁)
    (meet : a q = c τ) (G : ℂ ≃ₜ ℂ) (G0 : G (a q) = 0)
    (straight : ∃ N ∈ 𝓝 q, StrictMonoOn (fun t => (G (a t)).re) N ∧ ∀ t ∈ N, (G (a t)).im = 0)
    (side : ∀ᶠ r in 𝓝 τ, 0 ≤ (G (c r)).im)
    (gap : ∃ r < τ, ∀ v ∈ Ioo r τ, c v ∉ a '' Icc s₀ s₁)
    (leaves : ∃ᶠ v in 𝓝[>] τ, c v ∉ a '' Icc s₀ s₁) :
    ∃ E : Set ℂ, (∀ z ∈ E, 0 < (G z).im) ∧ ∀ δ > 0, ∃ D ∈ regions, D ⊆ ball (c τ) δ ∧
      ∃ (b : ℝ) (Wc Γ : Set ℂ) (j : ℝ → ℂ), b ∈ Ioo τ t₁ ∧ Corner D Wc Γ E j c τ b ∧
        D \ Wc = D \ (a '' Ioc s₀ s₁ ∪ c '' Ioc t₀ τ) ∧ j '' Ioo (-1) 1 ⊆ a '' Ioc s₀ s₁ ∪ c '' Ioc t₀ τ ∧
        (∃ ξ : ℝ → ℝ, Tendsto ξ (𝓝[<] τ) (𝓝[<] 0) ∧ ∀ᶠ v in 𝓝[<] τ, j (ξ v) = c v) ∧
        ∃ᶠ v in 𝓝[>] τ, c v ∈ E ∧ c v ∉ Wc := by
  set Q := c τ with hQ
  have qI : q ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hq
  have τI : τ ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hτ
  -- the straight part of the wall
  obtain ⟨N₀, hN₀, mono, real⟩ := straight
  obtain ⟨η, η0, hη⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN₀ (isOpen_Ioo.mem_nhds hq))
  rw [Real.closedBall_eq_Icc] at hη
  have ηN : Icc (q - η) (q + η) ⊆ N₀ := hη.trans inter_subset_left
  have ηs : Icc (q - η) (q + η) ⊆ Ioo s₀ s₁ := hη.trans inter_subset_right
  set g : ℝ → ℝ := fun t => (G (a t)).re with hg
  have gc : Continuous g := Complex.continuous_re.comp (G.continuous.comp ac)
  have qm : q ∈ Icc (q - η) (q + η) := ⟨by linarith, by linarith⟩
  have lm : q - η ∈ Icc (q - η) (q + η) := left_mem_Icc.2 (by linarith)
  have rm : q + η ∈ Icc (q - η) (q + η) := right_mem_Icc.2 (by linarith)
  have gq : g q = 0 := by simp [hg, G0]
  have gl : g (q - η) < 0 := gq ▸ mono (ηN lm) (ηN qm) (by linarith)
  have gr : 0 < g (q + η) := gq ▸ mono (ηN qm) (ηN rm) (by linarith)
  have Gr : ∀ t ∈ Icc (q - η) (q + η), G (a t) = (g t : ℂ) := fun t ht =>
    Complex.ext (by simp [hg]) (by simp [real t (ηN ht)])
  -- the far parts of a set not through the corner stay away in the flat picture
  have far : ∀ K : Set ℂ, IsCompact K → Q ∉ K → ∃ d > 0, ∀ z ∈ K, d ≤ ‖G z‖ := by
    intro K Kc hK
    have h0 : (0 : ℂ) ∉ G '' K := by
      rintro ⟨z, hz, e⟩
      exact hK ((G.injective (e.trans (by rw [← G0, meet]))) ▸ hz)
    obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 (Kc.image G.continuous).isClosed.isOpen_compl 0 h0
    refine ⟨d, d0, fun z hz => not_lt.1 fun h => ?_⟩
    exact hd (mem_ball_zero_iff.2 h) (mem_image_of_mem G hz)
  set Ka := a '' (Icc s₀ s₁ \ Ioo (q - η) (q + η)) with hKa
  obtain ⟨da, da0, hda⟩ := far Ka ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image ac) (by
    rintro ⟨t, ht, e⟩
    have := ai ht.1 qI (e.trans meet.symm)
    exact ht.2 (this ▸ ⟨by linarith, by linarith⟩))
  -- the time of the path near the corner
  obtain ⟨r₀, r₀τ, hgap⟩ := gap
  obtain ⟨η₁, η₁0, hη₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem side (isOpen_Ioo.mem_nhds hτ) : {r | 0 ≤ (G (c r)).im} ∩ Ioo t₀ t₁ ∈ 𝓝 τ)
  set η' := min η₁ ((τ - r₀) / 2) with hη'
  have η'0 : 0 < η' := lt_min η₁0 (by linarith)
  have η'1 : η' ≤ η₁ := min_le_left _ _
  have η'2 : r₀ < τ - η' := by
    have : η' ≤ (τ - r₀) / 2 := min_le_right _ _
    linarith
  have nb : ∀ r ∈ Icc (τ - η') (τ + η'), 0 ≤ (G (c r)).im ∧ r ∈ Ioo t₀ t₁ := fun r hr => by
    refine hη₁ ?_
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have lo : t₀ < τ - η' := (nb _ (left_mem_Icc.2 (by linarith))).2.1
  obtain ⟨dc, dc0, hdc⟩ := far (c '' Icc t₀ (τ - η')) (isCompact_Icc.image cc) (by
    rintro ⟨t, ht, e⟩
    have := ci ⟨ht.1, by linarith [ht.2, hτ.2]⟩ τI e
    linarith [ht.2])
  -- the radius
  set R := min (min da dc) (min (-g (q - η)) (g (q + η))) / 2 with hR
  have R0 : 0 < R := half_pos (lt_min (lt_min da0 dc0) (lt_min (by linarith) gr))
  have Rm : R < min (min da dc) (min (-g (q - η)) (g (q + η))) := half_lt_self
    (lt_min (lt_min da0 dc0) (lt_min (by linarith) gr))
  have Rda : R < da := Rm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have Rdc : R < dc := Rm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have Rl : R < -g (q - η) := Rm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have Rr : R < g (q + η) := Rm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- points of the wall in the disc are on the straight part
  have walls : ∀ t ∈ Icc s₀ s₁, ‖G (a t)‖ < da → t ∈ Ioo (q - η) (q + η) := fun t ht h => by
    by_contra h'
    exact absurd (hda _ ⟨t, ⟨ht, h'⟩, rfl⟩) (not_le.2 h)
  have flat_wall : ∀ z : ℂ, z.im = 0 → |z.re| ≤ R → ∃ t ∈ Ioo (q - η) (q + η), G (a t) = z := by
    intro z zi zr
    have h := intermediate_value_Ioo (by linarith : q - η ≤ q + η) gc.continuousOn
    obtain ⟨t, ht, e⟩ := h (show z.re ∈ Ioo (g (q - η)) (g (q + η)) from
      ⟨by linarith [(abs_le.1 zr).1], by linarith [(abs_le.1 zr).2]⟩)
    refine ⟨t, ht, ?_⟩
    rw [Gr t (Ioo_subset_Icc_self ht), e]
    exact Complex.ext (by simp) (by simp [zi])
  -- the past of the path, from the corner back to the circle
  set Z : Set ℝ := Icc (τ - η') τ ∩ {x | R ≤ ‖G (c x)‖} with hZ
  have Zc : IsClosed Z := isClosed_Icc.inter (isClosed_le continuous_const (G.continuous.comp cc).norm)
  have Zne : Z.Nonempty := ⟨τ - η', left_mem_Icc.2 (by linarith),
    Rdc.le.trans (hdc _ ⟨_, right_mem_Icc.2 lo.le, rfl⟩)⟩
  have Zb : BddAbove Z := ⟨τ, fun x hx => hx.1.2⟩
  set r := sSup Z with hr
  have rZ : r ∈ Z := Zc.csSup_mem Zne Zb
  have Gτ : G (c τ) = 0 := by rw [← hQ, ← meet, G0]
  have rτ : r < τ := lt_of_le_of_ne rZ.1.2 fun h => by
    have h2 : R ≤ ‖G (c r)‖ := rZ.2
    rw [h, Gτ, norm_zero] at h2
    linarith
  have inside : ∀ x ∈ Ioc r τ, ‖G (c x)‖ < R := fun x hx => by
    by_contra h
    have : x ≤ r := le_csSup Zb ⟨⟨rZ.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h⟩
    exact absurd this (not_le.2 hx.1)
  have rR : ‖G (c r)‖ = R := by
    refine le_antisymm (not_lt.1 fun h => ?_) rZ.2
    have iv := intermediate_value_Ioo' rτ.le (G.continuous.comp cc).norm.continuousOn
    obtain ⟨x, hx, e⟩ := iv (show R ∈ Ioo ‖(G ∘ c) τ‖ ‖(G ∘ c) r‖ from ⟨by simp [Gτ, R0], h⟩)
    exact absurd (inside x ⟨hx.1, hx.2.le⟩) (not_lt.2 (le_of_eq e.symm))
  set α : ℝ → ℂ := fun x => c (τ - x * (τ - r)) with hα
  have αc : Continuous α := cc.comp (by fun_prop)
  have atime : ∀ x ∈ Icc (0 : ℝ) 1, τ - x * (τ - r) ∈ Icc r τ := fun x hx => by
    have h1 := mul_nonneg hx.1 (sub_nonneg.2 rτ.le)
    have h2 := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.2 rτ.le)
    exact ⟨by linarith, by linarith⟩
  have rin : Icc r τ ⊆ Icc t₀ t₁ := fun x hx =>
    ⟨by linarith [hx.1, rZ.1.1], hx.2.trans τI.2⟩
  have αi : InjOn α (Icc 0 1) := fun x hx y hy h => by
    have := ci (rin (atime x hx)) (rin (atime y hy)) h
    exact mul_right_cancel₀ (sub_pos.2 rτ).ne' (by linarith)
  have α0 : α 0 = Q := by simp [hα, hQ]
  have α1 : α 1 = c r := by simp [hα]
  -- the path after the corner
  have h1 : ∀ᶠ v in 𝓝 τ, ‖G (c v)‖ < R :=
    (G.continuous.comp cc).norm.continuousAt.eventually (Iio_mem_nhds (by simp [Gτ, R0]))
  obtain ⟨η₂, η₂0, hη₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem h1 (Metric.closedBall_mem_nhds τ η'0))
  have h2 : ∀ᶠ v in 𝓝[>] τ, v ∈ Ioc τ (τ + η₂) := Ioc_mem_nhdsGT (by linarith)
  obtain ⟨v₀, v₀a, v₀I⟩ := (leaves.and_eventually h2).exists
  set b₀ := τ + η₂ with hb₀
  have after : ∀ v ∈ Icc τ b₀, ‖G (c v)‖ < R ∧ 0 ≤ (G (c v)).im ∧ v ∈ Icc t₀ t₁ := fun v hv => by
    have h3 := hη₂ (show v ∈ closedBall τ η₂ by
      rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hv.1], hv.2⟩)
    have h4 := h3.2
    rw [Real.closedBall_eq_Icc] at h4
    exact ⟨h3.1, (nb v h4).1, Ioo_subset_Icc_self (nb v h4).2⟩
  have offwall : ∀ v ∈ Icc τ b₀, c v ∉ a '' Icc s₀ s₁ → 0 < (G (c v)).im := fun v hv h => by
    refine lt_of_le_of_ne (after v hv).2.1 fun e => h ?_
    obtain ⟨t, ht, et⟩ := flat_wall _ e.symm ((Complex.abs_re_le_norm _).trans (after v hv).1.le)
    exact ⟨t, Ioo_subset_Icc_self (ηs (Ioo_subset_Icc_self ht)), G.injective et⟩
  have offα : ∀ v ∈ Ioc τ b₀, c v ∉ α '' Icc 0 1 := by
    rintro v hv ⟨x, hx, e⟩
    have := ci (rin (atime x hx)) (after v ⟨hv.1.le, hv.2⟩).2.2 e
    linarith [(atime x hx).2, hv.1]
  -- the flat picture
  set α' : ℝ → ℂ := fun x => G (α x) with hα'
  set c' : ℝ → ℂ := fun v => G (c v) with hc'
  have α'c : ContinuousOn α' (Icc 0 1) := (G.continuous.comp αc).continuousOn
  have c'c : ContinuousOn c' (Icc τ b₀) := (G.continuous.comp cc).continuousOn
  have α'0 : α' 0 = 0 := by simp only [hα', α0, ← meet, G0]
  have α'1 : R ≤ ‖α' 1‖ := by simp only [hα', α1, rR, le_refl]
  have α'u : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (α' x).im := fun x hx => by
    refine (nb _ ⟨?_, ?_⟩).1
    · exact rZ.1.1.trans (atime x hx).1
    · linarith [(atime x hx).2]
  have c'R : ∀ v ∈ Ioc τ b₀, ‖c' v‖ < R := fun v hv => (after v ⟨hv.1.le, hv.2⟩).1
  have c'u : ∀ v ∈ Ioc τ b₀, 0 ≤ (c' v).im := fun v hv => (after v ⟨hv.1.le, hv.2⟩).2.1
  have c'off : ∀ v ∈ Ioc τ b₀, c' v ∉ α' '' Icc 0 1 := by
    rintro v hv ⟨x, hx, e⟩
    exact offα v hv ⟨x, hx, G.injective e⟩
  have v₀m : v₀ ∈ Ioc τ b₀ := v₀I
  have im₀ : 0 < (c' v₀).im := offwall v₀ ⟨v₀m.1.le, v₀m.2⟩ v₀a
  obtain ⟨s, hs, onside, nosee⟩ := flat_choice R0 α'c α'0 α'1 α'u c'c c'R c'u c'off v₀m im₀
  have stays := flat_stays hs R0 α'c c'c c'R c'u c'off onside v₀m im₀
  have sabs : |s| = 1 := by rcases hs with h | h <;> simp [h]
  have um : c' v₀ ∈ ball 0 R \ (α' '' Icc 0 1 ∪ halfAxis s R '' Icc 0 1) := by
    refine ⟨mem_ball_zero_iff.2 (c'R v₀ v₀m), ?_⟩
    rintro (h | ⟨x, -, e⟩)
    · exact c'off v₀ v₀m h
    · rw [← e] at im₀
      simp [halfAxis] at im₀
  set β : ℝ → ℂ := fun x => G.symm (halfAxis s R x) with hβ
  have hac : Continuous (halfAxis s R) := by unfold halfAxis; fun_prop
  have βc : Continuous β := G.symm.continuous.comp hac
  have βG : ∀ x, G (β x) = halfAxis s R x := fun x => G.apply_symm_apply _
  have βn : ∀ x ∈ Icc (0 : ℝ) 1, ‖G (β x)‖ = x * R := fun x hx => by
    rw [βG, halfAxis, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, sabs, one_mul,
      abs_of_nonneg hx.1, abs_of_pos R0]
  have βa : ∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ioo (q - η) (q + η), a t = β x := fun x hx => by
    obtain ⟨t, ht, e⟩ := flat_wall (halfAxis s R x) (by simp [halfAxis]) (by
      have := βn x hx
      rw [βG] at this
      exact (Complex.abs_re_le_norm _).trans (this.le.trans (mul_le_of_le_one_left R0.le hx.2)))
    exact ⟨t, ht, G.injective (e.trans (βG x).symm)⟩
  have β0 : β 0 = Q := by
    apply G.injective
    rw [βG, ← meet, G0]
    simp [halfAxis]
  have βi : InjOn β (Icc 0 1) := fun x _ y _ h => by
    have := congrArg G h
    rw [βG, βG, halfAxis, halfAxis, Complex.ofReal_inj] at this
    have s0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
    exact mul_left_cancel₀ s0 (mul_right_cancel₀ R0.ne' this)
  have αin : ∀ x ∈ Ico (0 : ℝ) 1, α x ∈ G ⁻¹' ball 0 R := fun x hx => by
    refine mem_ball_zero_iff.2 (inside _ ⟨?_, (atime x ⟨hx.1, hx.2.le⟩).2⟩)
    have := mul_lt_mul_of_pos_right hx.2 (sub_pos.2 rτ)
    linarith
  have αs : α 1 ∈ G ⁻¹' sphere 0 R := by
    rw [α1]
    exact mem_sphere_zero_iff_norm.2 rR
  have βin : ∀ x ∈ Ico (0 : ℝ) 1, β x ∈ G ⁻¹' ball 0 R := fun x hx => by
    refine mem_ball_zero_iff.2 ?_
    rw [βn x ⟨hx.1, hx.2.le⟩]
    exact mul_lt_of_lt_one_left R0 hx.2
  have βs : β 1 ∈ G ⁻¹' sphere 0 R := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [βn 1 (right_mem_Icc.2 zero_le_one), one_mul]
  have αβ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, α x = β y → x = 0 ∧ y = 0 := by
    intro x hx y hy h
    obtain ⟨t, ht, e⟩ := βa y hy
    have tI : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self (ηs (Ioo_subset_Icc_self ht))
    have x0 : x = 0 := by
      by_contra hx0
      have xpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have h3 := mul_pos xpos (sub_pos.2 rτ)
      have h4 : r₀ < τ - x * (τ - r) := η'2.trans_le (rZ.1.1.trans (atime x hx).1)
      exact hgap _ ⟨h4, by linarith⟩ ⟨t, tI, e.trans h.symm⟩
    refine ⟨x0, βi hy (left_mem_Icc.2 zero_le_one) ?_⟩
    rw [β0, ← h, x0, α0]
  -- the wall
  set P : Set ℂ := a '' Icc s₀ s₁ ∪ c '' Icc t₀ τ with hP
  have Pcl : IsClosed P := ((isCompact_Icc.image ac).union (isCompact_Icc.image cc)).isClosed
  have Pconn : IsPreconnected P :=
    IsPreconnected.union Q ⟨q, qI, meet⟩ ⟨τ, right_mem_Icc.2 τI.1, rfl⟩
      (isPreconnected_Icc.image a ac.continuousOn) (isPreconnected_Icc.image c cc.continuousOn)
  have αP : α '' Icc 0 1 ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inr ⟨_, ⟨(rin (atime x hx)).1, (atime x hx).2⟩, rfl⟩
  have βP : β '' Icc 0 1 ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, e⟩ := βa x hx
    exact Or.inl ⟨t, Ioo_subset_Icc_self (ηs (Ioo_subset_Icc_self ht)), e⟩
  -- the side
  set E : Set ℂ := G ⁻¹' flatSide R α' s (c' v₀) with hE
  have Eup : ∀ z ∈ E, 0 < (G z).im := fun z hz => flat_free hs R0 α'c α'0 um im₀ nosee hz
  have Ecomp : E = connectedComponentIn (G ⁻¹' ball 0 R \ (α '' Icc 0 1 ∪ β '' Icc 0 1)) (c v₀) := by
    have img : G.symm '' (ball 0 R \ (α' '' Icc 0 1 ∪ halfAxis s R '' Icc 0 1)) =
        G ⁻¹' ball 0 R \ (α '' Icc 0 1 ∪ β '' Icc 0 1) := by
      rw [image_sdiff G.symm.injective, image_union, show G.symm '' (α' '' Icc 0 1) = α '' Icc 0 1 by
        rw [image_image]; simp [hα'], show G.symm '' (halfAxis s R '' Icc 0 1) = β '' Icc 0 1 by
        rw [image_image]]
      congr 1
      rw [G.image_symm]
    have h := G.symm.image_connectedComponentIn um
    rw [img, show G.symm (c' v₀) = c v₀ from G.symm_apply_apply _] at h
    rw [← h, hE]
    rw [G.image_symm]
    rfl
  have u₀mem : c v₀ ∈ G ⁻¹' ball 0 R \ (α '' Icc 0 1 ∪ β '' Icc 0 1) := by
    refine ⟨um.1, ?_⟩
    rintro (h | ⟨x, -, e⟩)
    · exact offα v₀ v₀m h
    · have h : c' v₀ = halfAxis s R x := by simp only [hc', ← e, βG]
      rw [h] at im₀
      simp [halfAxis] at im₀
  -- away from the far part of the past
  obtain ⟨d₂, d₂0, hd₂⟩ := far (c '' Icc t₀ r) (isCompact_Icc.image cc) (by
    rintro ⟨t, ht, e⟩
    have := ci ⟨ht.1, ht.2.trans (rτ.le.trans τI.2)⟩ τI e
    linarith [ht.2])
  set N : Set ℂ := G ⁻¹' ball 0 (min R d₂) with hN
  have No : IsOpen N := isOpen_ball.preimage G.continuous
  have QN : Q ∈ N := by
    show G Q ∈ ball 0 (min R d₂)
    rw [← meet, G0]
    exact mem_ball_self (lt_min R0 d₂0)
  have free : Disjoint N (P ∩ E) := by
    refine disjoint_left.2 fun z hzN hz => ?_
    have zn : ‖G z‖ < min R d₂ := mem_ball_zero_iff.1 hzN
    have zi := Eup z hz.2
    rcases hz.1 with ⟨t, ht, rfl⟩ | ⟨v, hv, rfl⟩
    · have := walls t ht (zn.trans_le (min_le_left _ _) |>.trans Rda)
      rw [Gr t (Ioo_subset_Icc_self this)] at zi
      simp at zi
    · rcases le_or_gt v r with h | h
      · exact absurd (hd₂ _ ⟨v, ⟨hv.1, h⟩, rfl⟩) (not_le.2 (zn.trans_le (min_le_right _ _)))
      · have hz2 := hz.2
        rw [Ecomp] at hz2
        refine (connectedComponentIn_subset _ _ hz2).2 (Or.inl ⟨(τ - v) / (τ - r), ⟨?_, ?_⟩, ?_⟩)
        · exact div_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 rτ.le)
        · exact (div_le_one (sub_pos.2 rτ)).2 (by linarith)
        · simp only [hα]
          rw [div_mul_cancel₀ _ (sub_pos.2 rτ).ne']
          congr 1
          ring
  refine ⟨E, Eup, fun δ δ0 => ?_⟩
  -- the small disc
  have as₀ : a s₀ ≠ Q := fun h => by
    have := ai (left_mem_Icc.2 (hq.1.trans hq.2).le) qI (h.trans meet.symm)
    exact hq.1.ne this
  have ct₀ : c t₀ ≠ Q := fun h => by
    have := ci (left_mem_Icc.2 (hτ.1.trans hτ.2).le) τI h
    exact hτ.1.ne this
  have U : ball Q δ ∩ G ⁻¹' ball 0 R ∩ {a s₀}ᶜ ∩ {c t₀}ᶜ ∈ 𝓝 Q := by
    refine inter_mem (inter_mem (inter_mem (ball_mem_nhds _ δ0) ?_) (compl_singleton_mem_nhds as₀.symm))
      (compl_singleton_mem_nhds ct₀.symm)
    refine (isOpen_ball.preimage G.continuous).mem_nhds ?_
    show G Q ∈ ball 0 R
    rw [← meet, G0]
    exact mem_ball_self R0
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.1 U
  obtain ⟨D, hD, QD, Dρ⟩ := exists_region (K := {Q}) (U := ball Q ρ) isCompact_singleton
    ((isConnected_compl_singleton_of_one_lt_rank (by simp) Q).isPreconnected) isOpen_ball
    (singleton_subset_iff.2 (mem_ball_self ρ0)) isBounded_ball
  have QD' : Q ∈ D := QD rfl
  have DU := Dρ.trans hρ
  have Do := regions_open hD
  have Dball : D ⊆ ball Q δ := fun z hz => (DU hz).1.1.1
  have DG : D ⊆ G ⁻¹' ball 0 R := fun z hz => (DU hz).1.1.2
  -- the cuts of the two arcs
  have NDn : interior N ∩ D ∈ 𝓝 Q := by
    rw [No.interior_eq]
    exact inter_mem (No.mem_nhds QN) (Do.mem_nhds QD')
  have eα : ∀ᶠ x in 𝓝 (0 : ℝ), α x ∈ interior N ∩ D := αc.continuousAt.eventually (α0.symm ▸ NDn)
  have eβ : ∀ᶠ x in 𝓝 (0 : ℝ), β x ∈ interior N ∩ D := βc.continuousAt.eventually (β0.symm ▸ NDn)
  obtain ⟨ε₀, ε₀0, hε₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (eα.and eβ)
  set ε := min ε₀ (1 / 2) with hε
  have ε0 : 0 < ε := lt_min ε₀0 (by norm_num)
  have ε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsm : ∀ x ∈ Icc (0 : ℝ) ε, α x ∈ interior N ∩ D ∧ β x ∈ interior N ∩ D := fun x hx => by
    refine hε₀ ?_
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hx.1], by linarith [hx.2, min_le_left ε₀ (1 / 2 : ℝ)]⟩
  have Iε : Icc ε 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ε0.le
  have Qα : Q ∉ α '' Icc ε 1 := by
    rintro ⟨x, hx, e⟩
    have := αi (Iε hx) (left_mem_Icc.2 zero_le_one) (e.trans α0.symm)
    linarith [hx.1]
  have Qβ : Q ∉ β '' Icc ε 1 := by
    rintro ⟨x, hx, e⟩
    have := βi (Iε hx) (left_mem_Icc.2 zero_le_one) (e.trans β0.symm)
    linarith [hx.1]
  have near : (interior N ∩ D) ∩ ((α '' Icc ε 1)ᶜ ∩ (β '' Icc ε 1)ᶜ) ∈ 𝓝 Q :=
    inter_mem NDn (inter_mem ((isCompact_Icc.image αc).isClosed.isOpen_compl.mem_nhds Qα)
      ((isCompact_Icc.image βc).isClosed.isOpen_compl.mem_nhds Qβ))
  obtain ⟨η₃, η₃0, hη₃⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (cc.continuousAt.preimage_mem_nhds near)
  set b := min (min b₀ (τ + η₃)) ((τ + t₁) / 2) with hb
  have τb : τ < b := lt_min (lt_min (by linarith) (by linarith)) (by linarith [hτ.2])
  have bt : b < t₁ := (min_le_right _ _).trans_lt (by linarith [hτ.2])
  have bb : b ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
  have small : ∀ v ∈ Icc τ b, c v ∈ (interior N ∩ D) ∩ ((α '' Icc ε 1)ᶜ ∩ (β '' Icc ε 1)ᶜ) := fun v hv => by
    refine hη₃ ?_
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hv.1], hv.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have offP : ∀ v ∈ Ioc τ b, 0 < (c' v).im → c v ∉ P := by
    rintro v hv im (⟨t, ht, e⟩ | ⟨w, hw, e⟩)
    · have hn := (after v ⟨hv.1.le, hv.2.trans bb⟩).1
      rw [← e] at hn
      have := walls t ht (hn.trans Rda)
      simp only [hc', ← e, Gr t (Ioo_subset_Icc_self this)] at im
      simp at im
    · have := ci ⟨hw.1, hw.2.trans τI.2⟩ (after v ⟨hv.1.le, hv.2.trans bb⟩).2.2 e
      linarith [hw.2, hv.1]
  have pm : ∀ v ∈ Ioc τ b, (c v ∈ E ∧ c v ∉ P) ∨ c v ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 := by
    intro v hv
    rcases stays v ⟨hv.1, hv.2.trans bb⟩ with ⟨h, im⟩ | ⟨x, hx, e⟩
    · exact Or.inl ⟨h, offP v hv im⟩
    · exact Or.inr (Or.inr ⟨x, hx, G.injective ((βG x).trans e)⟩)
  obtain ⟨Γ, j, hC, hcut, j0, jl, jr⟩ := two_arc_corner_flat G R0 αc.continuousOn αi α0 αin αs βc.continuousOn βi
    β0 βin βs αβ Pcl Pconn αP βP u₀mem Ecomp Do (regions_compl hD) DG free ε0 ε1 hsm τb cc.continuousOn hQ.symm
    pm small
  have cut : D \ P = D \ (a '' Ioc s₀ s₁ ∪ c '' Ioc t₀ τ) := by
    refine Subset.antisymm (sdiff_subset_sdiff_right (union_subset_union (image_mono Ioc_subset_Icc_self)
      (image_mono Ioc_subset_Icc_self))) fun z hz => ⟨hz.1, ?_⟩
    rintro (⟨t, ht, e⟩ | ⟨v, hv, e⟩)
    · rcases ht.1.lt_or_eq with h | h
      · exact hz.2 (Or.inl ⟨t, ⟨h, ht.2⟩, e⟩)
      · exact (DU hz.1).1.2 (by rw [mem_singleton_iff, h, e])
    · rcases hv.1.lt_or_eq with h | h
      · exact hz.2 (Or.inr ⟨v, ⟨h, hv.2⟩, e⟩)
      · exact (DU hz.1).2 (by rw [mem_singleton_iff, h, e])
  refine ⟨D, hD, Dball, b, P ∪ Γ, Γ, j, ⟨τb, bt⟩, hC, hcut.trans cut, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x 0 with h | h
    · rw [jl x h]
      have xI : -x * ε ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (by linarith) ε0.le,
        mul_le_one₀ (by linarith [hx.1]) ε0.le ε1.le⟩
      exact Or.inr ⟨_, ⟨by linarith [(atime _ xI).1, rZ.1.1], (atime _ xI).2⟩, rfl⟩
    · rw [jr x h]
      have xI : x * ε ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg h.le ε0.le, mul_le_one₀ hx.2.le ε0.le ε1.le⟩
      obtain ⟨t, ht, e⟩ := βa _ xI
      have := ηs (Ioo_subset_Icc_self ht)
      exact Or.inl ⟨t, ⟨this.1, this.2.le⟩, e⟩
  · have k0 : 0 < (τ - r) * ε := mul_pos (sub_pos.2 rτ) ε0
    refine ⟨fun v => (v - τ) / ((τ - r) * ε), ?_, ?_⟩
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun v => (v - τ) / ((τ - r) * ε)) (𝓝 τ) (𝓝 ((τ - τ) / ((τ - r) * ε))) :=
          ((continuous_id.sub continuous_const).div_const _).tendsto τ
        rw [sub_self, zero_div] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact div_neg_of_neg_of_pos (sub_neg.2 hv) k0
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [jl _ (div_neg_of_neg_of_pos (sub_neg.2 hv) k0).le]
      simp only [hα]
      congr 1
      have := (sub_pos.2 rτ).ne'
      have := ε0.ne'
      field_simp
      ring
  · have h3 : ∀ᶠ v in 𝓝[>] τ, v ∈ Ioc τ b := Ioc_mem_nhdsGT τb
    refine (leaves.and_eventually h3).mono fun v hv => ?_
    obtain ⟨hna, hvI⟩ := hv
    have im : 0 < (c' v).im := offwall v ⟨hvI.1.le, hvI.2.trans bb⟩ hna
    have vE : c v ∈ E := by
      rcases stays v ⟨hvI.1, hvI.2.trans bb⟩ with ⟨h, -⟩ | ⟨x, -, e⟩
      · exact h
      · rw [show c' v = halfAxis s R x from e.symm] at im
        simp [halfAxis] at im
    refine ⟨vE, fun h => ?_⟩
    have : c v ∈ D \ P := ⟨(small v ⟨hvI.1.le, hvI.2⟩).1.2, offP v hvI im⟩
    rw [← hcut] at this
    exact this.2 h

end IGBlueprint.Lib.N34_4
