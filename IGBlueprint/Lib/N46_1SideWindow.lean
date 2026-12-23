import IGBlueprint.Lib.N29_7FinLoc
import IGBlueprint.Lib.N29_6FinTip

/-! # Which side of a simple wall a boundary point of the disk goes to

Part of piece D (`side_value`) of 46.1. A continuous increasing choice of boundary angles which
reads the wall is on one side of the tip, and the side is told by the direction of the times. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay}

/-- The angle of the base point of the wall goes to the base point. -/
theorem inv_base (h : Fine e) (hi : Function.Injective e.η) (s : ℝ) :
    e.inv s (cpt (e.v s)) = pt 0 := by
  have hf : ∀ u < s, e.η u ≠ e.η s := fun u hu he => hu.ne (hi he)
  have hR : Reps e s = ∅ := by
    ext v
    simp only [Reps, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    exact fun _ u hu he => hu.ne (hi he)
  have hb := banks_simple h.good hf hR Side.left
  obtain ⟨p, hp, hpv⟩ := N23_1.prefix_raw_values h.good.gen s
  let q : RawCurve := ⟨fun u : unitInterval => face e s Side.left u,
    (continuous_face h.good.gen s Side.left).comp continuous_subtype_val⟩
  have hq : e.outerArc s Side.left = Curve.ofRaw q := by
    rw [outerArc_eq]
    exact N17_2Chart.ofFun_eq fun u => rfl
  have h0 := congrArg Curve.start (hq.symm.trans (hb.trans hp))
  rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw, hpv] at h0
  have h1 : face e s Side.left 0 = pt 0 := by
    refine h0.trans ?_
    simp [N24_5Ray.arcFun]
  rwa [face_zero] at h1

/-- A visible angle which reads an earlier time is on one of the two sides of the tip. -/
theorem side_window (h : Fine e) (hi : Function.Injective e.η) {s θ τ : ℝ}
    (hv : Vis e s (θ : ℂ)) (hτ : τ < s) (hP : Psi e s (θ : ℂ) = e.tipLog τ) :
    θ + e.U s ∈ Ioo (-(e.X s)) 0 ∨ θ + e.U s ∈ Ioo 0 (2 * π - e.X s) := by
  have hf : ∀ u < s, e.η u ≠ e.η s := fun u hu he => hu.ne (hi he)
  have hX := fresh_X h.good hf
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set k : ℤ := ⌊(θ + e.U s) / (2 * π)⌋ with hk
  set θ' : ℝ := θ - 2 * π * k with hθ'
  have h0 : 0 ≤ θ' + e.U s := by
    have h1 := (le_div_iff₀ h2π).1 (Int.floor_le ((θ + e.U s) / (2 * π)))
    rw [← hk] at h1
    rw [hθ']; linarith
  have h1 : θ' + e.U s < 2 * π := by
    have h2 := (div_lt_iff₀ h2π).1 (Int.lt_floor_add_one ((θ + e.U s) / (2 * π)))
    rw [← hk] at h2
    rw [hθ']; linarith
  have hv' : Vis e s (θ' : ℂ) := by rw [hθ']; exact vis_shift hv k
  have hP' : Psi e s (θ' : ℂ) = deck k (e.tipLog τ) := by
    rw [hθ', psi_shift, hP]
  have hexp : cexp (deck k (e.tipLog τ)) = e.η τ := by
    rw [N29_1.exp_deck, h.exp]
  have hne : τ ≠ s := hτ.ne
  have hdk : deck k (e.tipLog τ) = e.tipLog τ → k = 0 := by
    intro hd
    have h2 : (fullTurn : ℂ) * (k : ℂ) * I = 0 := by
      simpa [deck] using hd
    have h3 : (fullTurn : ℂ) ≠ 0 := by simp [fullTurn, Real.pi_ne_zero]
    simpa [h3, I_ne_zero] using h2
  rcases h0.lt_or_eq with h0' | h0'
  swap
  · have e1 : θ' = -e.U s := by linarith
    rw [e1, Psi_tip] at hP'
    have h2 := congrArg cexp hP'
    rw [hexp, h.exp] at h2
    exact absurd (hi h2) hne.symm
  rcases lt_trichotomy (θ' + e.U s) (2 * π - e.X s) with h2 | h2 | h2
  · obtain ⟨c, _, hc, hc'⟩ := bank_lower h hv' ⟨h0', h2⟩
    rw [hP', hexp] at hc
    have hct : c = τ := hi hc
    rw [hP', hct] at hc'
    have hk0 := hdk hc'
    have e1 : θ' = θ := by simp [hθ', hk0]
    rw [e1] at h0' h2
    exact Or.inr ⟨h0', h2⟩
  · exfalso
    apply hv'.2
    have h4 : pt (cexp (I * (θ' : ℂ))) = cpt (e.v s) := by
      have h6 : cexp ((fracTurn (e.U s) : ℂ) * I) = cexp ((e.U s : ℂ) * I) := by
        have h7 := Complex.norm_mul_exp_arg_mul_I (cis (e.U s))
        have h8 : ‖cis (e.U s)‖ = 1 := by
          unfold cis; exact Complex.norm_exp_ofReal_mul_I _
        rw [h8, Complex.ofReal_one, one_mul] at h7
        exact h7
      have h5 : cexp (I * (θ' : ℂ)) = cexp (I * (e.v s : ℂ)) := by
        have h9 : θ' = 2 * π - e.X s - e.U s := by linarith
        have h10 : e.v s = -fracTurn (e.U s) - e.X s := rfl
        have h11 : I * (θ' : ℂ) = (-(e.X s : ℂ) * I - (e.U s : ℂ) * I) + 2 * π * I := by
          rw [h9]; push_cast; ring
        have h12 : I * (e.v s : ℂ) = -(e.X s : ℂ) * I - (fracTurn (e.U s) : ℂ) * I := by
          rw [h10]; push_cast; ring
        rw [h11, h12, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_sub,
          Complex.exp_sub, h6]
      rw [h5, exp_real]
      rfl
    rw [h4]
    exact inv_base h hi s
  · obtain ⟨c, _, hc, hc'⟩ := bank_upper h hv' ⟨h2, h1⟩
    have h3 : cexp (Psi e s (θ' : ℂ)) = e.η τ := by rw [hP', hexp]
    rw [h3] at hc
    have hct : c = τ := hi hc
    rw [hP', hct] at hc'
    have hk1 : k = -1 := by
      have h4 : (fullTurn : ℂ) * ((k : ℂ) + 1) * I = 0 := by
        have h5 : e.tipLog τ + fullTurn * k * I = e.tipLog τ - 2 * π * I := hc'
        have h6 : (fullTurn : ℂ) = 2 * π := by simp [fullTurn]
        rw [h6] at h5 ⊢
        linear_combination h5
      have h7 : (fullTurn : ℂ) ≠ 0 := by simp [fullTurn, Real.pi_ne_zero]
      have h8 : (k : ℂ) + 1 = 0 := by simpa [h7, I_ne_zero] using h4
      have h9 : k + 1 = 0 := by exact_mod_cast h8
      omega
    have e1 : θ' = θ + 2 * π := by rw [hθ', hk1]; push_cast; ring
    have hX1 := hX.1
    exact Or.inl ⟨by linarith, by linarith⟩

/-- A continuous function on a convex set of reals which is antitone near each point. -/
theorem antitoneOn_of_local {A : Set ℝ} (hA : A.OrdConnected) {τ : ℝ → ℝ} (hτ : ContinuousOn τ A)
    (hloc : ∀ x ∈ A, ∃ δ > 0, AntitoneOn τ (ball x δ ∩ A)) : AntitoneOn τ A := by
  intro a ha b hb hab
  have hI : Icc a b ⊆ A := hA.out ha hb
  have hsub : Icc a b ⊆ {x | τ x ≤ τ a} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (le_refl (τ a)) ?_
    · rw [inter_comm]
      exact (hτ.mono hI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    · rintro x ⟨hx, hax, hxb⟩ y (hxy : x < y)
      have hxA : x ∈ A := hI ⟨hax, hxb.le⟩
      obtain ⟨δ, hδ, hm⟩ := hloc x hxA
      set z := min (min y b) (x + δ / 2) with hz
      have hxz : x < z := lt_min (lt_min hxy hxb) (by linarith)
      have hzb : z ≤ b := (min_le_left _ _).trans (min_le_right _ _)
      have hzA : z ∈ A := hI ⟨hax.trans hxz.le, hzb⟩
      have hzball : z ∈ ball x δ := by
        rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : z ≤ x + δ / 2 := min_le_right _ _
        linarith
      refine ⟨z, ?_, hxz, (min_le_left _ _).trans (min_le_left _ _)⟩
      exact (hm ⟨mem_ball_self hδ, hxA⟩ ⟨hzball, hzA⟩ hxz.le).trans hx
  exact hsub ⟨hab, le_rfl⟩

/-- **The side of the wall.** `x` is the coordinate of a slit chart on its real line, `τ x` the
time of the wall there, `B x` the boundary point of the disk. The times go from `σ₁` at `0` to `σ₂`
at both ends. Inside, the angles are read continuously and increasingly, and a boundary point of
the disk at a given time comes from one `x` only. Then the positive half axis is on the upper side
of the wall and the negative one on the lower side. -/
theorem side_of_slit (h : Fine e) (hi : Function.Injective e.η) {s σ₁ σ₂ : ℝ} (h12 : σ₁ < σ₂)
    (h2s : σ₂ < s) {τ : ℝ → ℝ} {B : ℝ → ℂ} (hτc : Continuous τ) (hτr : ∀ y, τ y ∈ Icc σ₁ σ₂)
    (hτ0 : τ 0 = σ₁)
    (htop : Tendsto τ atTop (𝓝 σ₂)) (hbot : Tendsto τ atBot (𝓝 σ₂))
    (hloc : ∀ x₀ : ℝ, x₀ ≠ 0 → τ x₀ ∈ Ioo σ₁ σ₂ → ∃ δ > 0, ∃ g : ℝ → ℝ,
      ContinuousOn g (ball x₀ δ) ∧ StrictMonoOn g (ball x₀ δ) ∧ ∀ x ∈ ball x₀ δ,
        Vis e s (g x : ℂ) ∧ Psi e s (g x : ℂ) = e.tipLog (τ x) ∧ cexp (I * (g x : ℂ)) = B x)
    (hsep : ∀ x x' : ℝ, x ≠ 0 → x' ≠ 0 → τ x ∈ Ioo σ₁ σ₂ → τ x = τ x' → B x = B x' → x = x')
    {x : ℝ} (hx : x ≠ 0) (hτx : τ x ∈ Ioo σ₁ σ₂) {θ : ℝ} (hv : Vis e s (θ : ℂ))
    (hP : Psi e s (θ : ℂ) = e.tipLog (τ x)) (hB : cexp (I * (θ : ℂ)) = B x) :
    (0 < x → θ + e.U s ∈ Ioo (-(e.X s)) 0) ∧ (x < 0 → θ + e.U s ∈ Ioo 0 (2 * π - e.X s)) := by
  set A : Set ℝ := {y | y ≠ 0 ∧ τ y ∈ Ioo σ₁ σ₂} with hA
  have huniq : ∀ y (θ θ' : ℝ), Psi e s (θ : ℂ) = e.tipLog (τ y) →
      cexp (I * (θ : ℂ)) = B y → Psi e s (θ' : ℂ) = e.tipLog (τ y) →
      cexp (I * (θ' : ℂ)) = B y → θ' = θ := by
    intro y θ θ' h1 h2 h3 h4
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h4.trans h2.symm)
    have h5 : (θ' : ℂ) = θ + 2 * π * m := by
      have h6 : I * ((θ' : ℂ) - θ - 2 * π * m) = 0 := by linear_combination hm
      have h7 := (mul_eq_zero.1 h6).resolve_left I_ne_zero
      linear_combination h7
    have h8 : Psi e s (θ' : ℂ) = Psi e s (θ : ℂ) - 2 * π * m * I := by
      rw [h5]; exact Psi_period e s θ m
    rw [h1, h3] at h8
    have h9 : (2 * π * I : ℂ) * m = 0 := by linear_combination h8
    have h10 : (m : ℂ) = 0 := (mul_eq_zero.1 h9).resolve_left (by simp [Real.pi_ne_zero, I_ne_zero])
    have h11 : (θ' : ℂ) = θ := by rw [h5, h10]; ring
    exact_mod_cast h11
  have hex : ∀ y, ∃ t : ℝ, y ∈ A → Vis e s (t : ℂ) ∧ Psi e s (t : ℂ) = e.tipLog (τ y) ∧
      cexp (I * (t : ℂ)) = B y := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨δ, hδ, g, _, _, hg⟩ := hloc y hy.1 hy.2
      exact ⟨g y, fun _ => hg y (mem_ball_self hδ)⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose φ hφ using hex
  have hAo : IsOpen A := isOpen_compl_singleton.inter (isOpen_Ioo.preimage hτc)
  have hag : ∀ y ∈ A, ∃ δ > 0, ball y δ ⊆ A ∧ ContinuousOn φ (ball y δ) ∧
      StrictMonoOn φ (ball y δ) := by
    intro y hy
    obtain ⟨δ, hδ, g, hgc, hgm, hg⟩ := hloc y hy.1 hy.2
    obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 hAo y hy
    set d := min δ δ' with hd
    have hb : ball y d ⊆ ball y δ := ball_subset_ball (min_le_left _ _)
    have hbA : ball y d ⊆ A := (ball_subset_ball (min_le_right _ _)).trans hsub
    have he : EqOn φ g (ball y d) := fun z hz =>
      huniq z (g z) (φ z) (hg z (hb hz)).2.1 (hg z (hb hz)).2.2 (hφ z (hbA hz)).2.1
        (hφ z (hbA hz)).2.2
    refine ⟨d, lt_min hδ hδ', hbA, (hgc.mono hb).congr he, fun a ha b hb' hab => ?_⟩
    rw [he ha, he hb']
    exact hgm (hb ha) (hb hb') hab
  have hφc : ContinuousOn φ A := by
    intro y hy
    obtain ⟨δ, hδ, _, hc, _⟩ := hag y hy
    exact (hc.continuousAt (ball_mem_nhds y hδ)).continuousWithinAt
  have hside : ∀ y ∈ A, φ y + e.U s ∈ Ioo (-(e.X s)) 0 ∨
      φ y + e.U s ∈ Ioo 0 (2 * π - e.X s) := fun y hy =>
    side_window h hi (hφ y hy).1 (hy.2.2.trans h2s) (hφ y hy).2.1
  have htip : ∀ y ∈ A, e.inv s (cpt (φ y)) = pt (e.η (τ y)) := fun y hy => by
    rw [inv_cpt h.good.gen (hφ y hy).1, (hφ y hy).2.1, h.exp]
  have htr : ∀ y ∈ A, e.η (τ y) ∈ e.trace s := fun y hy =>
    Or.inr ⟨τ y, (hy.2.2.trans h2s).le, rfl⟩
  have hno : ∀ c : ℝ, ∀ u, c < u → u ≤ s → e.η u ≠ e.η c := fun c u hu _ he => hu.ne' (hi he)
  have hcpt : ∀ t : ℝ, cpt (t + 2 * π) = cpt t := fun t => by
    have h5 : cexp (I * ((t + 2 * π : ℝ) : ℂ)) = cexp (I * (t : ℂ)) := by
      push_cast
      rw [mul_add, Complex.exp_add, show I * (2 * (π : ℂ)) = 2 * π * I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [exp_real, exp_real] at h5
    exact congrArg pt h5
  -- the order of the times on each side
  have hup : ∀ a ∈ A, ∀ b ∈ A, φ a + e.U s ∈ Ioo (-(e.X s)) 0 →
      φ b + e.U s ∈ Ioo (-(e.X s)) 0 → φ a < φ b → τ a ≤ τ b := by
    intro a ha b hb hwa hwb hlt
    have hwin : ∀ t : ℝ, t + e.U s ∈ Ioo (-(e.X s)) 0 →
        t + 2 * π + e.U s ∈ Ioo (2 * π - e.X s) (2 * π) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨u, hu, hue⟩ := order_upper h.good (ha.2.2.trans h2s).le
      (θ := φ a + 2 * π) (θ' := φ b + 2 * π) (by linarith) (hwin _ hwa) (hwin _ hwb)
      (by rw [hcpt]; exact htip a ha) (hno _) (by rw [hcpt]; exact htip b hb) (htr b hb)
    have h6 := hi hue
    have := hu.1
    linarith
  have hlo : ∀ a ∈ A, ∀ b ∈ A, φ a + e.U s ∈ Ioo 0 (2 * π - e.X s) →
      φ b + e.U s ∈ Ioo 0 (2 * π - e.X s) → φ a < φ b → τ b ≤ τ a := by
    intro a ha b hb hwa hwb hlt
    obtain ⟨u, hu, hue⟩ := order_lower h.good (hb.2.2.trans h2s).le (θ := φ b) (θ' := φ a) hlt hwb
      hwa (htip b hb) (hno _) (htip a ha) (htr a ha)
    have h6 := hi hue
    have := hu.1
    linarith
  -- an interval of the half axis on which the times run from `σ₁` to `σ₂`
  have hrun : ∀ κ : ℝ, κ = 1 ∨ κ = -1 → ∃ I : Set ℝ, I.OrdConnected ∧
      (∀ t ∈ I, 0 < t ∧ κ * t ∈ A) ∧ ∀ c ∈ Ioo σ₁ σ₂, ∃ t ∈ I, ∃ t' ∈ I, t < t' ∧
        τ (κ * t) < c ∧ c < τ (κ * t') := by
    intro κ hκ
    have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
    set f : ℝ → ℝ := fun t => τ (κ * t) with hf
    have hfc : Continuous f := hτc.comp (continuous_const.mul continuous_id)
    have hf0 : f 0 = σ₁ := by simp [hf, hτ0]
    have hflim : Tendsto f atTop (𝓝 σ₂) := by
      rcases hκ with rfl | rfl
      · simpa [hf] using htop
      · simpa [hf, Function.comp_def] using hbot.comp tendsto_neg_atTop_atBot
    have hmem : ∀ t, 0 < t → f t ≠ σ₁ → f t ≠ σ₂ → 0 < t ∧ κ * t ∈ A := fun t ht h1 h2 =>
      ⟨ht, mul_ne_zero hκ0 ht.ne', lt_of_le_of_ne (hτr _).1 h1.symm, lt_of_le_of_ne (hτr _).2 h2⟩
    -- just after the last time at `σ₁` the times are near `σ₁`
    have hnear : ∀ a c d : ℝ, f a = σ₁ → a < d → σ₁ < c → ∃ t ∈ Ioo a d, f t < c := by
      intro a c d ha had hc
      have h1 : ∀ᶠ t in 𝓝[>] a, f t < c :=
        (hfc.continuousAt.eventually (gt_mem_nhds (ha ▸ hc))).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht, ht'⟩ := (h1.and (Ioo_mem_nhdsGT had)).exists
      exact ⟨t, ht', ht⟩
    by_cases h2 : ∃ t, 0 ≤ t ∧ f t = σ₂
    · set S2 : Set ℝ := Ici 0 ∩ f ⁻¹' {σ₂} with hS2
      have hS2c : IsClosed S2 := isClosed_Ici.inter (isClosed_singleton.preimage hfc)
      have hS2b : BddBelow S2 := ⟨0, fun t ht => ht.1⟩
      set b := sInf S2 with hb
      have hbm : b ∈ S2 := hS2c.csInf_mem h2 hS2b
      set S1 : Set ℝ := Icc 0 b ∩ f ⁻¹' {σ₁} with hS1
      have hS1c : IsClosed S1 := isClosed_Icc.inter (isClosed_singleton.preimage hfc)
      have hS1b : BddAbove S1 := ⟨b, fun t ht => ht.1.2⟩
      set a := sSup S1 with ha
      have ham : a ∈ S1 := hS1c.csSup_mem ⟨0, ⟨le_rfl, hbm.1⟩, hf0⟩ hS1b
      have hab : a < b := by
        refine lt_of_le_of_ne ham.1.2 fun he => h12.ne ?_
        have h3 : f a = σ₁ := ham.2
        rw [he] at h3
        exact h3.symm.trans hbm.2
      refine ⟨Ioo a b, ordConnected_Ioo, fun t ht => ?_, fun c hc => ?_⟩
      · have ht0 : 0 < t := ham.1.1.trans_lt ht.1
        refine hmem t ht0 (fun h3 => ?_) fun h3 => ?_
        · exact absurd (le_csSup hS1b (show t ∈ S1 from ⟨⟨ht0.le, ht.2.le⟩, h3⟩))
            (not_le.2 ht.1)
        · exact absurd (csInf_le hS2b (show t ∈ S2 from ⟨ht0.le, h3⟩)) (not_le.2 ht.2)
      · obtain ⟨t, ht, htc⟩ := hnear a c b ham.2 hab hc.1
        have h4 : ∀ᶠ u in 𝓝[<] b, c < f u :=
          (hfc.continuousAt.eventually (lt_mem_nhds (show c < f b from hbm.2 ▸ hc.2))).filter_mono
            nhdsWithin_le_nhds
        obtain ⟨t', ht'c, ht'⟩ := (h4.and (Ioo_mem_nhdsLT ht.2)).exists
        exact ⟨t, ht, t', ⟨ht.1.trans ht'.1, ht'.2⟩, ht'.1, htc, ht'c⟩
    · set S1 : Set ℝ := Ici 0 ∩ f ⁻¹' {σ₁} with hS1
      have hS1c : IsClosed S1 := isClosed_Ici.inter (isClosed_singleton.preimage hfc)
      have hS1b : BddAbove S1 := by
        obtain ⟨T, hT⟩ := eventually_atTop.1 (hflim.eventually (lt_mem_nhds h12))
        exact ⟨T, fun t ht => le_of_not_ge fun hle => absurd (hT t hle) (by
          have : f t = σ₁ := ht.2
          rw [this]; exact lt_irrefl _)⟩
      set a := sSup S1 with ha
      have ham : a ∈ S1 := hS1c.csSup_mem ⟨0, self_mem_Ici, hf0⟩ hS1b
      refine ⟨Ioi a, ordConnected_Ioi, fun t ht => ?_, fun c hc => ?_⟩
      · have ht0 : 0 < t := (show (0 : ℝ) ≤ a from ham.1).trans_lt ht
        refine hmem t ht0 (fun h3 => ?_) fun h3 => h2 ⟨t, ht0.le, h3⟩
        exact absurd (le_csSup hS1b (show t ∈ S1 from ⟨ht0.le, h3⟩)) (not_le.2 ht)
      · obtain ⟨t, ht, htc⟩ := hnear a c (a + 1) ham.2 (by linarith) hc.1
        obtain ⟨t', ht'c, ht'⟩ :=
          ((hflim.eventually (lt_mem_nhds hc.2)).and (eventually_gt_atTop t)).exists
        exact ⟨t, ht.1, t', show a < t' from ht.1.trans ht', ht', htc, ht'c⟩
  have hmain : ∀ κ : ℝ, κ = 1 ∨ κ = -1 → ∀ y ∈ A,
      (κ = 1 → φ y + e.U s ∈ Ioo (-(e.X s)) 0 → 0 < y) ∧
      (κ = -1 → φ y + e.U s ∈ Ioo 0 (2 * π - e.X s) → y < 0) := by
    intro κ hκ y hy
    obtain ⟨I, hIo, hIA, hIc⟩ := hrun κ hκ
    set J : Set ℝ := (fun t => κ * t) '' I with hJ
    have hJA : J ⊆ A := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hIA t ht).2
    have hJc : IsPreconnected J :=
      hIo.isPreconnected.image _ (continuous_const.mul continuous_id).continuousOn
    have hJo : J.OrdConnected := hJc.ordConnected
    have hmono : StrictMonoOn φ J := by
      have h1 : AntitoneOn (fun z => -φ z) J := by
        refine antitoneOn_of_local hJo (hφc.mono hJA).neg fun z hz => ?_
        obtain ⟨δ, hδ, _, _, hm⟩ := hag z (hJA hz)
        exact ⟨δ, hδ, fun a ha b hb hab => neg_le_neg (hm.monotoneOn ha.1 hb.1 hab)⟩
      intro a ha b hb hab
      refine lt_of_le_of_ne (neg_le_neg_iff.1 (h1 ha hb hab.le)) fun he => ?_
      obtain ⟨δ, hδ, _, _, hm⟩ := hag a (hJA ha)
      set d := min b (a + δ / 2) with hd
      have had : a < d := lt_min hab (by linarith)
      have hdJ : d ∈ J := hJo.out ha hb ⟨had.le, min_le_left _ _⟩
      have hdb : d ∈ ball a δ := by
        rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : d ≤ a + δ / 2 := min_le_right _ _
        linarith
      have h2 := hm (mem_ball_self hδ) hdb had
      have h3 := neg_le_neg_iff.1 (h1 hdJ hb (min_le_left _ _))
      linarith
    have hcover : (fun z => φ z + e.U s) '' J ⊆
        Ioo (-(e.X s)) 0 ∪ Ioo 0 (2 * π - e.X s) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hside z (hJA hz)
    have hdis : Disjoint (Ioo (-(e.X s)) 0) (Ioo 0 (2 * π - e.X s)) :=
      disjoint_left.2 fun _ h1 h2 => absurd h1.2 (not_lt.2 h2.1.le)
    have hW := (hJc.image _ ((hφc.mono hJA).add continuousOn_const)).subset_or_subset isOpen_Ioo
      isOpen_Ioo hdis hcover
    have hc : τ y ∈ Ioo σ₁ σ₂ := hy.2
    obtain ⟨t, ht, t', ht', htt, h1, h2⟩ := hIc (τ y) hc
    have hzJ : κ * t ∈ J := mem_image_of_mem _ ht
    have hzJ' : κ * t' ∈ J := mem_image_of_mem _ ht'
    have hne : ∀ z ∈ A, τ y ≠ τ z → φ y ≠ φ z := by
      intro z hz hτ he
      have h3 := (htip y hy).symm.trans (he ▸ htip z hz)
      exact hτ (hi (OnePoint.coe_injective h3))
    have hfin : φ y ∈ φ '' J → y ∈ J := by
      rintro ⟨w, hw, he⟩
      have hwA := hJA hw
      have h3 := (htip w hwA).symm.trans (he ▸ htip y hy)
      have h4 : τ w = τ y := hi (OnePoint.coe_injective h3)
      have h5 : B w = B y := by rw [← (hφ w hwA).2.2, ← (hφ y hy).2.2, he]
      have h6 := hsep y w hy.1 hwA.1 hy.2 h4.symm h5.symm
      rwa [h6]
    constructor
    · intro h1κ hwy
      have hz : κ * t < κ * t' := by rw [h1κ]; simpa using htt
      have hlt := hmono hzJ hzJ' hz
      have hU : ∀ z ∈ J, φ z + e.U s ∈ Ioo (-(e.X s)) 0 := by
        rcases hW with hW | hW
        · exact fun z hz => hW (mem_image_of_mem _ hz)
        · have h3 := hlo _ (hJA hzJ) _ (hJA hzJ') (hW (mem_image_of_mem _ hzJ))
            (hW (mem_image_of_mem _ hzJ')) hlt
          linarith
      have hl : φ (κ * t) < φ y := by
        rcases lt_trichotomy (φ (κ * t)) (φ y) with h3 | h3 | h3
        · exact h3
        · exact absurd h3.symm (hne _ (hJA hzJ) h1.ne')
        · have := hup y hy _ (hJA hzJ) hwy (hU _ hzJ) h3
          linarith
      have hr : φ y < φ (κ * t') := by
        rcases lt_trichotomy (φ y) (φ (κ * t')) with h3 | h3 | h3
        · exact h3
        · exact absurd h3 (hne _ (hJA hzJ') h2.ne)
        · have := hup _ (hJA hzJ') y hy (hU _ hzJ') hwy h3
          linarith
      have h7 := hfin (hJc.intermediate_value hzJ hzJ' (hφc.mono hJA) ⟨hl.le, hr.le⟩)
      obtain ⟨w, hw, rfl⟩ := h7
      simp only [h1κ, one_mul]
      exact (hIA w hw).1
    · intro h1κ hwy
      have hz : κ * t' < κ * t := by rw [h1κ]; simpa using htt
      have hlt := hmono hzJ' hzJ hz
      have hU : ∀ z ∈ J, φ z + e.U s ∈ Ioo 0 (2 * π - e.X s) := by
        rcases hW with hW | hW
        · have h3 := hup _ (hJA hzJ') _ (hJA hzJ) (hW (mem_image_of_mem _ hzJ'))
            (hW (mem_image_of_mem _ hzJ)) hlt
          linarith
        · exact fun z hz => hW (mem_image_of_mem _ hz)
      have hl : φ (κ * t') < φ y := by
        rcases lt_trichotomy (φ (κ * t')) (φ y) with h3 | h3 | h3
        · exact h3
        · exact absurd h3.symm (hne _ (hJA hzJ') h2.ne)
        · have := hlo y hy _ (hJA hzJ') hwy (hU _ hzJ') h3
          linarith
      have hr : φ y < φ (κ * t) := by
        rcases lt_trichotomy (φ y) (φ (κ * t)) with h3 | h3 | h3
        · exact h3
        · exact absurd h3 (hne _ (hJA hzJ) h1.ne')
        · have := hlo _ (hJA hzJ) y hy (hU _ hzJ) hwy h3
          linarith
      have h7 := hfin (hJc.intermediate_value hzJ' hzJ (hφc.mono hJA) ⟨hl.le, hr.le⟩)
      obtain ⟨w, hw, rfl⟩ := h7
      have := (hIA w hw).1
      simp only [h1κ]; linarith
  have hxA : x ∈ A := ⟨hx, hτx⟩
  have hθφ : θ = φ x := huniq x (φ x) θ (hφ x hxA).2.1 (hφ x hxA).2.2 hP hB
  rw [hθφ]
  constructor
  · intro hx0
    rcases hside x hxA with h1 | h1
    · exact h1
    · exact absurd ((hmain (-1) (Or.inr rfl) x hxA).2 rfl h1) (not_lt.2 hx0.le)
  · intro hx0
    rcases hside x hxA with h1 | h1
    · exact absurd ((hmain 1 (Or.inl rfl) x hxA).1 rfl h1) (not_lt.2 hx0.le)
    · exact h1

end IGBlueprint.Lib.N46_1
