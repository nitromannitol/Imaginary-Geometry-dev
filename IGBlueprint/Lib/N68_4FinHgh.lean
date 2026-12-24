import IGBlueprint.Lib.N68_4FinCol
import IGBlueprint.Lib.N68_4FinReg
import IGBlueprint.Lib.N44_1Fin

/-!
# Node 68.4 for `8 ≤ K`: the filling with complete arms

`exit_circle`: in an open connected set of the plane, a point of the disc is joined inside the closed disc with a point of the circle different from `1`. `bef_angle`,
`aft_angle`: the feet of the two arms of a seed separate the circle into the part next to `-1` and the part next to `1`. `nox_fills`: a curve which visits the seeds in the
order of the arms has no two intervals which wind around each other.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N44_1Fin

theorem ea_surj {p : ℂ} (hp : ‖p‖ = 1) (h1 : p ≠ 1) : ∃ θ ∈ Ioo 0 (2 * π), ea θ = p := by
  have h2 : ea p.arg = p := by
    have := Complex.norm_mul_exp_arg_mul_I p
    rw [hp] at this; simpa [ea] using this
  have hπ := Real.pi_pos
  have b1 := Complex.neg_pi_lt_arg p
  have b2 := Complex.arg_le_pi p
  rcases lt_trichotomy p.arg 0 with h | h | h
  · refine ⟨p.arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    have h3 : ea (p.arg + 2 * π) = ea p.arg := by
      unfold ea; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h3, h2]
  · exact absurd (by rw [← h2, h, ea_zero]) h1
  · exact ⟨p.arg, ⟨h, by linarith⟩, h2⟩

/-- **The first exit from the disc**, not through `1`. -/
theorem exit_circle {T : Set ℂ} (hT : IsOpen T) (hc : IsPreconnected T) {x y : ℂ} (hx : x ∈ T) (hy : y ∈ T) (hx1 : ‖x‖ < 1) (hy1 : ‖y‖ = 1) :
    ∃ (κ : ℝ → ℂ) (θ : ℝ), ContinuousOn κ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖κ t‖ ≤ 1 ∧ κ t ∈ T) ∧ κ 0 = x ∧ κ 1 = ea θ ∧ θ ∈ Ioo 0 (2 * π) := by
  have h1 : IsPathConnected T := (hT.isConnected_iff_isPathConnected).1 ⟨⟨x, hx⟩, hc⟩
  obtain ⟨γ, hγ⟩ := h1.joinedIn x hx y hy
  -- the first time on the circle
  have hcl : IsCompact {t : unitInterval | 1 ≤ ‖γ t‖} := (isClosed_le continuous_const (by fun_prop)).isCompact
  obtain ⟨τ, hτ, hmin⟩ := hcl.exists_isLeast ⟨1, by simp [hy1]⟩
  have low : ∀ t : unitInterval, t < τ → ‖γ t‖ < 1 := fun t ht => not_le.1 fun h => absurd (hmin h) (not_le.2 ht)
  have hle : ∀ t : unitInterval, t ≤ τ → t ≠ τ → ‖γ t‖ ≤ 1 := fun t ht hne => (low t (lt_of_le_of_ne ht hne)).le
  have hτ0 : (0 : ℝ) < τ := by
    refine lt_of_le_of_ne τ.2.1 fun e => ?_
    have e' : τ = 0 := Subtype.ext e.symm
    rw [e'] at hτ; simp only [mem_ofPred_eq, Path.source] at hτ; linarith
  have cγ := γ.continuous_extend
  have low' : ∀ t ∈ Ico (0 : ℝ) τ, ‖γ.extend t‖ < 1 := fun t ht => by
    rw [γ.extend_apply ⟨ht.1, ht.2.le.trans τ.2.2⟩]; exact low _ ht.2
  have hle' : ∀ t ∈ Icc (0 : ℝ) τ, ‖γ.extend t‖ ≤ 1 := by
    intro t ht
    have h2 : Icc (0 : ℝ) τ ⊆ closure (Ico 0 τ) := by rw [closure_Ico hτ0.ne]
    exact closure_minimal (fun s hs => (low' s hs).le) (isClosed_le (f := fun s : ℝ => ‖γ.extend s‖) cγ.norm continuous_const) (h2 ht)
  have eτ : γ.extend τ = γ τ := γ.extend_apply τ.2
  have hp : ‖γ τ‖ = 1 := le_antisymm (eτ ▸ hle' τ ⟨hτ0.le, le_rfl⟩) hτ
  have j1 : JoinedIn (T ∩ closedBall 0 1) x (γ τ) := by
    have hs : IsPathConnected (Icc (0 : ℝ) τ) := (convex_Icc _ _).isPathConnected ⟨0, le_rfl, hτ0.le⟩
    have h3 := ((hs.image cγ).joinedIn _ ⟨0, ⟨le_rfl, hτ0.le⟩, rfl⟩ _ ⟨τ, ⟨hτ0.le, le_rfl⟩, rfl⟩)
    rw [γ.extend_zero, eτ] at h3
    refine h3.mono ?_
    rintro _ ⟨s, hs', rfl⟩
    exact ⟨by rw [γ.extend_apply ⟨hs'.1, hs'.2.trans τ.2.2⟩]; exact hγ _, mem_closedBall_zero_iff.2 (hle' s hs')⟩
  -- move away from the point `1`
  obtain ⟨p, hp1, hp2, j2⟩ : ∃ p : ℂ, ‖p‖ = 1 ∧ p ≠ 1 ∧ JoinedIn (T ∩ closedBall 0 1) x p := by
    by_cases h : γ τ = 1
    · have ho : T ∈ 𝓝 (1 : ℂ) := hT.mem_nhds (h ▸ hγ τ)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ho
      have h3 : Tendsto ea (𝓝 0) (𝓝 1) := by have := ea_cont.tendsto 0; rwa [ea_zero] at this
      obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 (h3 (ball_mem_nhds 1 hε))
      set r := min (δ / 2) 1
      have hr : 0 < r := lt_min (by linarith) one_pos
      have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
      have hrm : ea r ∈ ball (1 : ℂ) ε := hd (by rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.le]; exact hrδ)
      refine ⟨ea r, ea_norm r, fun e => ?_, j1.trans ?_⟩
      · have hπ := Real.pi_gt_three
        have h4 := ea_inj (x := r) (y := 0) ⟨hr, by linarith [min_le_right (δ / 2) 1]⟩ ⟨le_rfl, by linarith⟩ (by rw [e, ea_zero])
        exact hr.ne' h4
      · rw [h]
        have hcv : Convex ℝ (ball (1 : ℂ) ε ∩ closedBall 0 1) := (convex_ball _ _).inter (convex_closedBall _ _)
        have m1 : (1 : ℂ) ∈ ball (1 : ℂ) ε ∩ closedBall 0 1 := ⟨mem_ball_self hε, by simp⟩
        exact ((hcv.isPathConnected ⟨1, m1⟩).joinedIn 1 m1 (ea r)
          ⟨hrm, mem_closedBall_zero_iff.2 (ea_norm r).le⟩).mono (inter_subset_inter_left _ hb)
    · exact ⟨γ τ, hp, h, j1⟩
  obtain ⟨θ, hθ, rfl⟩ := ea_surj hp1 hp2
  obtain ⟨κ, hκ⟩ := j2
  refine ⟨κ.extend, θ, κ.continuous_extend.continuousOn, fun t ht => ?_, κ.extend_zero, κ.extend_one, hθ⟩
  rw [κ.extend_apply ht]
  exact ⟨mem_closedBall_zero_iff.1 (hκ _).2, (hκ _).1⟩

/-! ### The feet of a cut -/

variable {z : SeedList} {a : Side → ℕ → Curve} {c : Curve}

theorem ea_im (θ : ℝ) : (ea θ).im = Real.sin θ := by unfold ea; rw [Complex.exp_ofReal_mul_I_im]

/-- A sector outside the unit circle. -/
theorem sector_pre {A : Set ℝ} (hA : IsPreconnected A) : IsPreconnected ((fun p : ℝ × ℝ => (p.1 : ℂ) * ea p.2) '' (Ioo 1 2 ×ˢ A)) :=
  (isPreconnected_Ioo.prod hA).image _ (by
    have := ea_cont
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * ea p.2).continuousOn)

/-- The angles of the feet: one in the upper half, one in the lower half. -/
theorem feet (L : Legs z a) (m : ℕ) : ∃ φ₁ ∈ Ioo 0 π, ∃ φ₂ ∈ Ioo π (2 * π), ∀ r ∈ Ioo (1 : ℝ) 2, ∀ θ : ℝ,
    ((r : ℂ) * ea θ ∈ cutX a m ↔ ea θ = ea φ₁ ∨ ea θ = ea φ₂) := by
  have key : ∀ s : Side, ∀ r ∈ Ioo (1 : ℝ) 2, ∀ θ : ℝ, ((r : ℂ) * ea θ ∈ ext (a s m) ↔ ea θ = cayley (a s m).finish) := by
    intro s r hr θ
    have hn := norm_shore (L.finish s m)
    constructor
    · rintro (⟨p, ⟨t, ht, rfl⟩, h⟩ | ⟨u, hu, h⟩)
      · have := N5_3Fin.norm_toRound (L.run_cl s m t)
        have h' := congrArg norm h
        rw [ray_norm (by linarith [hr.1])] at h'
        have : ‖cayley ((a s m).run t)‖ ≤ 1 := this
        linarith [hr.1]
      · have h' := congrArg norm h
        rw [ray_norm (by linarith [hr.1])] at h'
        simp only [norm_mul, hn, mul_one, Complex.norm_real] at h'
        rw [Real.norm_of_nonneg (by linarith [hu.1])] at h'
        subst h'
        exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [hr.1])) h).symm
    · intro h; exact Or.inr ⟨r, ⟨hr.1.le, hr.2.le⟩, by rw [h]⟩
  have ang : ∀ s : Side, ∃ φ ∈ Ioo 0 (2 * π), ea φ = cayley (a s m).finish ∧ 0 < -s.sign * Real.sin φ := by
    intro s
    have h1 := im_shore (L.finish s m)
    obtain ⟨φ, hφ, e⟩ := ea_surj (norm_shore (L.finish s m)) fun e => by rw [e] at h1; simp at h1
    exact ⟨φ, hφ, e, by rwa [← e, ea_im] at h1⟩
  obtain ⟨φ, hφ, e1, s1⟩ := ang .left
  obtain ⟨ψ, hψ, e2, s2⟩ := ang .right
  have up : ∀ x ∈ Ioo 0 (2 * π), 0 < Real.sin x → x ∈ Ioo 0 π := fun x hx h => ⟨hx.1, by
    by_contra h'; have h' := not_lt.1 h'
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := x - 2 * π) (by linarith [hx.2]) (by linarith)
    rw [Real.sin_sub_two_pi] at this; linarith⟩
  have dn : ∀ x ∈ Ioo 0 (2 * π), Real.sin x < 0 → x ∈ Ioo π (2 * π) := fun x hx h => ⟨by
    by_contra h'; have h' := not_lt.1 h'
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le h'], hx.2⟩
  simp only [Side.sign] at s1 s2
  have k : ∀ r ∈ Ioo (1 : ℝ) 2, ∀ θ : ℝ, ((r : ℂ) * ea θ ∈ cutX a m ↔ ea θ = ea φ ∨ ea θ = ea ψ) := fun r hr θ => by
    rw [e1, e2, ← key .left r hr θ, ← key .right r hr θ]; rfl
  exact ⟨φ, up φ hφ (by linarith), ψ, dn ψ hψ (by linarith), k⟩

/-- **The two sides on the circle.** -/
theorem side_angles (L : Legs z a) (m : ℕ) : ∃ φ₁ ∈ Ioo 0 π, ∃ φ₂ ∈ Ioo π (2 * π),
    (∀ θ ∈ Ioo 0 (2 * π), ea θ ∈ bef a m → φ₁ < θ ∧ θ < φ₂) ∧ ∀ θ ∈ Ioo 0 (2 * π), ea θ ∈ aft a m → θ < φ₁ ∨ φ₂ < θ := by
  obtain ⟨φ₁, h1, φ₂, h2, hX⟩ := feet L m
  obtain ⟨S, m1, m2⟩ := L.split_all m
  have hπ := Real.pi_pos
  have i1 : φ₁ ∈ Ioo 0 (2 * π) := ⟨h1.1, by linarith [h1.2]⟩
  have i2 : φ₂ ∈ Ioo 0 (2 * π) := ⟨by linarith [h2.1], h2.2⟩
  -- a point of an open side goes out along its ray
  have out : ∀ {T : Set ℂ}, IsOpen T → ∀ θ : ℝ, ea θ ∈ T → ∃ r ∈ Ioo (1 : ℝ) 2, (r : ℂ) * ea θ ∈ T := by
    intro T hT θ hθ
    have h3 : ∀ᶠ r : ℝ in 𝓝 1, (r : ℂ) * ea θ ∈ T := by
      have h4 : ContinuousAt (fun r : ℝ => (r : ℂ) * ea θ) 1 := by fun_prop
      exact h4 (hT.mem_nhds (by simpa using hθ))
    obtain ⟨r, hr, hr'⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (one_lt_two (α := ℝ)))).exists
    exact ⟨r, hr', hr⟩
  have offB : ∀ x, x ∈ bef a m → x ∉ cutX a m := fun x hx => by
    have : x ∈ ball (0 : ℂ) 2 \ cutX a m := S.cover ▸ Or.inl hx
    exact this.2
  have offA : ∀ x, x ∈ aft a m → x ∉ cutX a m := fun x hx => by
    have : x ∈ ball (0 : ℂ) 2 \ cutX a m := S.cover ▸ Or.inr hx
    exact this.2
  have ballS : ∀ A : Set ℝ, (fun p : ℝ × ℝ => (p.1 : ℂ) * ea p.2) '' (Ioo 1 2 ×ˢ A) ⊆ ball 0 2 := by
    rintro A _ ⟨p, hp, rfl⟩
    rw [mem_ball_zero_iff, ray_norm (by linarith [hp.1.1])]; exact hp.1.2
  have disS : ∀ A : Set ℝ, (∀ θ ∈ A, ea θ ≠ ea φ₁ ∧ ea θ ≠ ea φ₂) → Disjoint ((fun p : ℝ × ℝ => (p.1 : ℂ) * ea p.2) '' (Ioo 1 2 ×ˢ A)) (cutX a m) := by
    intro A hA
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ h
    rcases (hX p.1 hp.1 p.2).1 h with e | e
    · exact (hA _ hp.2).1 e
    · exact (hA _ hp.2).2 e
  have secB : ∀ θ ∈ Ioo φ₁ φ₂, ∀ r ∈ Ioo (1 : ℝ) 2, (r : ℂ) * ea θ ∈ bef a m := by
    obtain ⟨r₀, hr₀, hm⟩ := out S.openB π (by rw [ea_pi]; exact m1)
    have := S.sideB (sector_pre isPreconnected_Ioo) (ballS (Ioo φ₁ φ₂)) (disS _ fun θ hθ => ⟨fun e => hθ.1.ne' (ea_inj ⟨h1.1.trans hθ.1, hθ.2.trans h2.2⟩ ⟨i1.1.le, i1.2.le⟩ e),
      fun e => hθ.2.ne (ea_inj ⟨h1.1.trans hθ.1, hθ.2.trans h2.2⟩ ⟨i2.1.le, i2.2.le⟩ e)⟩) (x := (r₀ : ℂ) * ea π) ⟨(r₀, π), ⟨hr₀, h1.2, h2.1⟩, rfl⟩ hm
    exact fun θ hθ r hr => this ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩
  have secA : ∀ A : Set ℝ, IsPreconnected A → (∀ θ ∈ A, ea θ ≠ ea φ₁ ∧ ea θ ≠ ea φ₂) → (∃ θ₀ ∈ A, ea θ₀ = 1) → ∀ θ ∈ A, ∀ r ∈ Ioo (1 : ℝ) 2, (r : ℂ) * ea θ ∈ aft a m := by
    rintro A hA hA' ⟨θ₀, hθ₀, e⟩
    obtain ⟨r₀, hr₀, hm⟩ := out S.openC θ₀ (by rw [e]; exact m2)
    have := S.symm.sideB (sector_pre hA) (ballS A) (disS A hA') (x := (r₀ : ℂ) * ea θ₀) ⟨(r₀, θ₀), ⟨hr₀, hθ₀⟩, rfl⟩ hm
    exact fun θ hθ r hr => this ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩
  have secL : ∀ θ ∈ Ico 0 φ₁, ∀ r ∈ Ioo (1 : ℝ) 2, (r : ℂ) * ea θ ∈ aft a m :=
    secA _ isPreconnected_Ico (fun θ hθ => ⟨fun e => hθ.2.ne' (ea_inj i1 ⟨hθ.1, by linarith [hθ.2, h1.2]⟩ e.symm),
      fun e => by have := ea_inj i2 ⟨hθ.1, by linarith [hθ.2, h1.2]⟩ e.symm; linarith [hθ.2, h1.2, h2.1]⟩) ⟨0, ⟨le_rfl, h1.1⟩, ea_zero⟩
  have secR : ∀ θ ∈ Ioc φ₂ (2 * π), ∀ r ∈ Ioo (1 : ℝ) 2, (r : ℂ) * ea θ ∈ aft a m :=
    secA _ isPreconnected_Ioc (fun θ hθ => ⟨fun e => by have := ea_inj i1 ⟨by linarith [hθ.1, h2.1], hθ.2⟩ e.symm; linarith [hθ.1, h1.2, h2.1],
      fun e => hθ.1.ne (ea_inj i2 ⟨by linarith [hθ.1, h2.1], hθ.2⟩ e.symm)⟩) ⟨2 * π, ⟨h2.2, le_rfl⟩, ea_two⟩
  refine ⟨φ₁, h1, φ₂, h2, fun θ hθ hm => ?_, fun θ hθ hm => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := out S.openB θ hm
    constructor
    · by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | h
      · exact disjoint_left.1 S.disj hr' (secL θ ⟨hθ.1.le, h⟩ r hr)
      · exact offB _ hr' ((hX r hr θ).2 (Or.inl (by rw [h])))
    · by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | h
      · exact disjoint_left.1 S.disj hr' (secR θ ⟨h, hθ.2.le⟩ r hr)
      · exact offB _ hr' ((hX r hr θ).2 (Or.inr (by rw [h])))
  · obtain ⟨r, hr, hr'⟩ := out S.openC θ hm
    by_contra h
    push Not at h
    rcases h.1.lt_or_eq with h3 | h3
    · rcases h.2.lt_or_eq with h4 | h4
      · exact disjoint_left.1 S.disj (secB θ ⟨h3, h4⟩ r hr) hr'
      · exact offA _ hr' ((hX r hr θ).2 (Or.inr (by rw [h4])))
    · exact offA _ hr' ((hX r hr θ).2 (Or.inl (by rw [h3])))

end IGBlueprint.Lib.N68_4Fin
