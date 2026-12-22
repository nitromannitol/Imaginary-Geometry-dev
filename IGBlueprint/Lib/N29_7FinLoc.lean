import IGBlueprint.Lib.N29_7FinOld

/-! The place of an arc of the trace on the boundary of the exterior chart. An arc which the
chart traverses forwards lies on the bank before the tip, and an arc one turn higher which is
traversed backwards lies on the bank after the tip. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N28_1Fin
  IGBlueprint.Lib.N23_1Fin

variable {e : PlaneRay}

/-- The last visit up to time `t`. -/
def Last (e : PlaneRay) (t c : ℝ) : Prop := c ≤ t ∧ ∀ s, c < s → s ≤ t → e.η s ≠ e.η c

theorem inv_cpt (hg : e.generated) {t θ : ℝ} (hv : Vis e t (θ : ℂ)) :
    e.inv t (cpt θ) = pt (cexp (Psi e t (θ : ℂ))) := by
  rw [← inv_exp hg hv, exp_real]; rfl

theorem bank_last (h : Fine e) {t θ : ℝ} (hv : Vis e t (θ : ℂ)) :
    ∃ c, Last e t c ∧ e.η c = cexp (Psi e t (θ : ℂ)) := by
  obtain ⟨z, hz, he⟩ := inv_mem_trace h.gen t θ
  rw [inv_cpt h.gen hv] at he
  have he' := OnePoint.coe_injective he
  obtain ⟨c, hc, hcz, hno⟩ := exists_last h.gen hz (by rw [← he']; exact Complex.exp_ne_zero _)
  exact ⟨c, ⟨hc, fun s h1 h2 => by rw [hcz]; exact hno s h1 h2⟩, by rw [hcz, he']⟩

theorem gap_eq (e : PlaneRay) (c : ℝ) (d : ℝ≥0) (θ : ℝ) :
    gapAt (drv e c) d θ 0 = (Gm e c d θ).re + e.U c := by
  unfold gapAt coverStep Gm
  rw [Real.toNNReal_zero, shiftW_zero]
  simp [drv]

/-- The value of the cover map on a bank from the gap at the last visit. -/
theorem bank_val (h : Fine e) {t θ c : ℝ} (hv : Vis e t (θ : ℂ)) (hc : Last e t c)
    (hcz : e.η c = cexp (Psi e t (θ : ℂ))) {k : ℤ}
    (hk : gapAt (drv e c) (t - c).toNNReal θ 0 = 2 * π * k) :
    Psi e t (θ : ℂ) = e.tipLog c - 2 * π * k * I := by
  have hz := inv_cpt h.gen hv
  rw [← hcz] at hz
  have him := win_im h.good hc.1 hz (mem_trace e le_rfl) 0 (left_mem_Icc.2 NNReal.zero_le_coe)
  set d := (t - c).toNNReal with hd
  have hct : c + (d : ℝ) = t := by rw [hd, Real.coe_toNNReal _ (sub_nonneg.2 hc.1)]; ring
  have hG : (Gm e c d θ).im = 0 := by
    unfold coverStep at him
    rw [Real.toNNReal_zero, shiftW_zero, tsub_zero] at him
    exact him
  rw [gap_eq] at hk
  have h1 : Gm e c d θ = ((-e.U c : ℝ) : ℂ) + 2 * π * k := by
    apply Complex.ext
    · simp; linarith
    · simp [hG]
  have hv' : Vis e (c + d) (θ : ℂ) := by rw [hct]; exact hv
  have h2 := Psi_step h.gen c d hv'
  rw [hct, h1, Psi_period, Psi_tip] at h2
  exact h2

theorem gap_int (h : Fine e) {t θ c : ℝ} (hv : Vis e t (θ : ℂ)) (hc : Last e t c)
    (hcz : e.η c = cexp (Psi e t (θ : ℂ))) : ∃ k : ℤ, gapAt (drv e c) (t - c).toNNReal θ 0 = 2 * π * k := by
  have hz := inv_cpt h.gen hv
  rw [← hcz] at hz
  exact (hit_iff h.good hc.1 hz (mem_trace e le_rfl)).2 rfl

theorem bank_lower (h : Fine e) {t θ : ℝ} (hv : Vis e t (θ : ℂ)) (hθ : θ + e.U t ∈ Ioo 0 (2 * π - e.X t)) :
    ∃ c, Last e t c ∧ e.η c = cexp (Psi e t (θ : ℂ)) ∧ Psi e t (θ : ℂ) = e.tipLog c := by
  obtain ⟨c, hc, hcz⟩ := bank_last h hv
  have hz := inv_cpt h.gen hv
  rw [← hcz] at hz
  have h1 := hit_lower h.good hc.1 hz (mem_trace e le_rfl) hc.2 hθ
  obtain ⟨k, hk⟩ := gap_int h hv hc hcz
  have hX := X_mem h.gen c
  rw [hk] at h1
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have a1 : (0 : ℝ) ≤ k := by by_contra hn; nlinarith [h1.1, not_le.1 hn]
    have a2 : (k : ℝ) < 1 := by by_contra hn; nlinarith [h1.2, not_lt.1 hn, hX.1]
    have a3 : 0 ≤ k := by exact_mod_cast a1
    have a4 : k < 1 := by exact_mod_cast a2
    omega
  refine ⟨c, hc, hcz, ?_⟩
  rw [bank_val h hv hc hcz hk, hk0]; simp

theorem bank_upper (h : Fine e) {t θ : ℝ} (hv : Vis e t (θ : ℂ))
    (hθ : θ + e.U t ∈ Ioo (2 * π - e.X t) (2 * π)) :
    ∃ c, Last e t c ∧ e.η c = cexp (Psi e t (θ : ℂ)) ∧ Psi e t (θ : ℂ) = e.tipLog c - 2 * π * I := by
  obtain ⟨c, hc, hcz⟩ := bank_last h hv
  have hz := inv_cpt h.gen hv
  rw [← hcz] at hz
  have h1 := hit_upper h.good hc.1 hz (mem_trace e le_rfl) hc.2 hθ
  obtain ⟨k, hk⟩ := gap_int h hv hc hcz
  have hX := X_mem h.gen c
  rw [hk] at h1
  have hpi := Real.pi_pos
  have hk0 : k = 1 := by
    have a1 : (0 : ℝ) < k := by by_contra hn; nlinarith [h1.1, not_lt.1 hn, hX.2]
    have a2 : (k : ℝ) ≤ 1 := by by_contra hn; nlinarith [h1.2, not_le.1 hn]
    have a3 : 0 < k := by exact_mod_cast a1
    have a4 : k ≤ 1 := by exact_mod_cast a2
    omega
  refine ⟨c, hc, hcz, ?_⟩
  rw [bank_val h hv hc hcz hk, hk0]; simp

/-- Distinct lifts of the trace share no arc. -/
theorem no_deck (h : Fine e) {τ c : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hτ : ContinuousOn τ (Icc a b))
    (hne : τ a ≠ τ b) {j : ℤ} (hj : j ≠ 0) (hc : ∀ x ∈ Icc a b, deck j (e.tipLog (τ x)) = e.tipLog (c x)) :
    False := by
  refine no_runAlong_deck h.gen h.line h.exp hj (min_lt_max.2 hne) ?_
  rintro _ ⟨t, ht, rfl⟩
  have h1 : t ∈ uIcc (τ a) (τ b) := ht
  have hτ' : ContinuousOn τ (uIcc a b) := by rwa [uIcc_of_le hab.le]
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc hτ' h1
  rw [uIcc_of_le hab.le] at hx
  exact ⟨c x, (hc x hx).symm⟩

/-- On which bank, and in which period, the points just after a point lie. -/
theorem side_right (U X y : ℝ) : ∃ (k : ℤ) (δ : ℝ), 0 < δ ∧
    ((∀ v ∈ Ioo y (y + δ), v - 2 * π * k + U ∈ Ioo 0 (2 * π - X)) ∨
      ∀ v ∈ Ioo y (y + δ), v - 2 * π * k + U ∈ Ioo (2 * π - X) (2 * π)) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set k := ⌊(y + U) / (2 * π)⌋ with hk
  have h1 : 2 * π * k ≤ y + U := by
    have := Int.floor_le ((y + U) / (2 * π))
    rw [le_div_iff₀ hpi] at this; rw [hk]; linarith
  have h2 : y + U < 2 * π * k + 2 * π := by
    have := Int.lt_floor_add_one ((y + U) / (2 * π))
    rw [div_lt_iff₀ hpi] at this; rw [hk]; nlinarith
  rcases lt_or_ge (y + U - 2 * π * k) (2 * π - X) with h3 | h3
  · exact ⟨k, 2 * π - X - (y + U - 2 * π * k), by linarith, Or.inl fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  · exact ⟨k, 2 * π - (y + U - 2 * π * k), by linarith, Or.inr fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩

theorem side_left (U X y : ℝ) : ∃ (k : ℤ) (δ : ℝ), 0 < δ ∧
    ((∀ v ∈ Ioo (y - δ) y, v - 2 * π * k + U ∈ Ioo 0 (2 * π - X)) ∨
      ∀ v ∈ Ioo (y - δ) y, v - 2 * π * k + U ∈ Ioo (2 * π - X) (2 * π)) := by
  obtain ⟨k, δ, hδ, h⟩ := side_right (-U) (2 * π - X) (-y)
  refine ⟨-k - 1, δ, hδ, ?_⟩
  rcases h with h | h
  · refine Or.inr fun v hv => ?_
    have := h (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    push_cast
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · refine Or.inl fun v hv => ?_
    have := h (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    push_cast
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- An arc in the chart of time `s`: positions `y`, times `τ`, and height `j` turns. -/
structure Arc (e : PlaneRay) (s : ℝ) (j : ℤ) (a b : ℝ) (y τ : ℝ → ℝ) : Prop where
  pos : ContinuousOn y (Ioo a b)
  mono : StrictMonoOn y (Ioo a b)
  time : ContinuousOn τ (Ioo a b)
  inj : InjOn τ (Ioo a b)
  le : ∀ x ∈ Ioo a b, τ x ≤ s
  vis : ∀ x ∈ Ioo a b, Vis e s (y x : ℂ)
  val : ∀ x ∈ Ioo a b, Psi e s (y x : ℂ) = deck j (e.tipLog (τ x))

theorem deck_zero' (z : ℂ) : deck 0 z = z := by simp [deck]

theorem vis_shift {s y : ℝ} (hv : Vis e s (y : ℂ)) (k : ℤ) : Vis e s ((y - 2 * π * k : ℝ) : ℂ) := by
  have := vis_period hv (-k)
  convert this using 1; push_cast; ring

theorem psi_shift (e : PlaneRay) (s y : ℝ) (k : ℤ) :
    Psi e s ((y - 2 * π * k : ℝ) : ℂ) = deck k (Psi e s (y : ℂ)) := by
  have := Psi_period e s (y : ℂ) (-k)
  have h1 : ((y - 2 * π * k : ℝ) : ℂ) = (y : ℂ) + 2 * π * ((-k : ℤ) : ℂ) := by push_cast; ring
  rw [h1, this]; unfold deck fullTurn; push_cast; ring

theorem deck_deck (i j : ℤ) (z : ℂ) : deck i (deck j z) = deck (i + j) z := by
  unfold deck; push_cast; ring

variable {s a b : ℝ} {j : ℤ} {y τ : ℝ → ℝ}

theorem Arc.lower (h : Fine e) (A : Arc e s j a b y τ) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (h₁ : x₁ ∈ Ioo a b)
    (h₂ : x₂ ∈ Ioo a b) {k : ℤ}
    (hk : ∀ x ∈ Icc x₁ x₂, y x - 2 * π * k + e.U s ∈ Ioo 0 (2 * π - e.X s)) :
    k + j = 0 ∧ ∀ x ∈ Icc x₁ x₂, Last e s (τ x) := by
  have hsub : Icc x₁ x₂ ⊆ Ioo a b := fun x hx' => ⟨h₁.1.trans_le hx'.1, hx'.2.trans_lt h₂.2⟩
  have key : ∀ x ∈ Icc x₁ x₂, ∃ c, Last e s c ∧ deck (k + j) (e.tipLog (τ x)) = e.tipLog c := by
    intro x hx'
    obtain ⟨c, hc, -, hcv⟩ := bank_lower h (vis_shift (A.vis x (hsub hx')) k) (hk x hx')
    rw [psi_shift, A.val x (hsub hx'), deck_deck] at hcv
    exact ⟨c, hc, hcv⟩
  choose! c hc hcv using key
  have hkj : k + j = 0 := by
    by_contra hne
    exact no_deck h hx (A.time.mono hsub) (fun h0 => hx.ne (A.inj h₁ h₂ h0)) hne hcv
  refine ⟨hkj, fun x hx' => ?_⟩
  have h1 := hcv x hx'
  rw [hkj, deck_zero'] at h1
  rw [h.line.inj h1]; exact hc x hx'

theorem Arc.upper (h : Fine e) (A : Arc e s j a b y τ) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (h₁ : x₁ ∈ Ioo a b)
    (h₂ : x₂ ∈ Ioo a b) {k : ℤ}
    (hk : ∀ x ∈ Icc x₁ x₂, y x - 2 * π * k + e.U s ∈ Ioo (2 * π - e.X s) (2 * π)) :
    k + j + 1 = 0 ∧ ∀ x ∈ Icc x₁ x₂, Last e s (τ x) := by
  have hsub : Icc x₁ x₂ ⊆ Ioo a b := fun x hx' => ⟨h₁.1.trans_le hx'.1, hx'.2.trans_lt h₂.2⟩
  have key : ∀ x ∈ Icc x₁ x₂, ∃ c, Last e s c ∧ deck (k + j + 1) (e.tipLog (τ x)) = e.tipLog c := by
    intro x hx'
    obtain ⟨c, hc, -, hcv⟩ := bank_upper h (vis_shift (A.vis x (hsub hx')) k) (hk x hx')
    rw [psi_shift, A.val x (hsub hx'), deck_deck] at hcv
    refine ⟨c, hc, ?_⟩
    have h1 : e.tipLog c = deck (k + j) (e.tipLog (τ x)) + 2 * π * I := by rw [hcv]; ring
    rw [h1]; unfold deck fullTurn; push_cast; ring
  choose! c hc hcv using key
  have hkj : k + j + 1 = 0 := by
    by_contra hne
    exact no_deck h hx (A.time.mono hsub) (fun h0 => hx.ne (A.inj h₁ h₂ h0)) hne hcv
  refine ⟨hkj, fun x hx' => ?_⟩
  have h1 := hcv x hx'
  rw [hkj, deck_zero'] at h1
  rw [h.line.inj h1]; exact hc x hx'

theorem exp_deck' (j : ℤ) (z : ℂ) : cexp (deck j z) = cexp z := by
  unfold deck fullTurn
  rw [show z + ((2 * π : ℝ) : ℂ) * j * I = z + j * (2 * π * I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem Arc.pt (h : Fine e) (A : Arc e s j a b y τ) {x : ℝ} (hx : x ∈ Ioo a b) (k : ℤ) :
    e.inv s (cpt (y x - 2 * π * k)) = pt (e.η (τ x)) := by
  rw [inv_cpt h.gen (vis_shift (A.vis x hx) k), psi_shift, A.val x hx, deck_deck, exp_deck', h.exp]

/-- Along the bank before the tip the times increase. -/
theorem Arc.upper_mono (h : Fine e) (A : Arc e s j a b y τ) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (h₁ : x₁ ∈ Ioo a b)
    (h₂ : x₂ ∈ Ioo a b) {k : ℤ}
    (hk : ∀ x ∈ Icc x₁ x₂, y x - 2 * π * k + e.U s ∈ Ioo (2 * π - e.X s) (2 * π)) : τ x₁ < τ x₂ := by
  have hL := (A.upper h hx h₁ h₂ hk).2
  have m₁ := left_mem_Icc.2 hx.le
  have m₂ := right_mem_Icc.2 hx.le
  obtain ⟨r, hr, hre⟩ := order_upper h.good (hL _ m₁).1 (sub_lt_sub_right (A.mono h₁ h₂ hx) _) (hk _ m₁)
    (hk _ m₂) (A.pt h h₁ k) (hL _ m₁).2 (A.pt h h₂ k) (mem_trace e (hL _ m₂).1)
  have h3 : r ≤ τ x₂ := by
    by_contra hn
    exact (hL _ m₂).2 r (not_le.1 hn) hr.2 hre
  exact lt_of_le_of_ne (hr.1.trans h3) fun h0 => hx.ne (A.inj h₁ h₂ h0)

theorem Arc.lower_anti (h : Fine e) (A : Arc e s j a b y τ) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (h₁ : x₁ ∈ Ioo a b)
    (h₂ : x₂ ∈ Ioo a b) {k : ℤ}
    (hk : ∀ x ∈ Icc x₁ x₂, y x - 2 * π * k + e.U s ∈ Ioo 0 (2 * π - e.X s)) : τ x₂ < τ x₁ := by
  have hL := (A.lower h hx h₁ h₂ hk).2
  have m₁ := left_mem_Icc.2 hx.le
  have m₂ := right_mem_Icc.2 hx.le
  obtain ⟨r, hr, hre⟩ := order_lower h.good (hL _ m₂).1 (sub_lt_sub_right (A.mono h₁ h₂ hx) _) (hk _ m₂)
    (hk _ m₁) (A.pt h h₂ k) (hL _ m₂).2 (A.pt h h₁ k) (mem_trace e (hL _ m₁).1)
  have h3 : r ≤ τ x₁ := by
    by_contra hn
    exact (hL _ m₁).2 r (not_le.1 hn) hr.2 hre
  exact lt_of_le_of_ne (hr.1.trans h3) fun h0 => hx.ne (A.inj h₁ h₂ h0.symm)

theorem Arc.near_right (A : Arc e s j a b y τ) {x : ℝ} (hx : x ∈ Ioo a b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₁ x₂, x₁ < x₂ ∧ x₁ ∈ Ioo a b ∧ x₂ ∈ Ioo a b ∧ ∀ u ∈ Icc x₁ x₂, y u ∈ Ioo (y x) (y x + δ) := by
  have h1 : ∀ᶠ u in 𝓝 x, y u < y x + δ ∧ u ∈ Ioo a b :=
    ((A.pos.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually (gt_mem_nhds (by linarith))).and
      (isOpen_Ioo.mem_nhds hx)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have hd : ∀ u ∈ Icc (x + ε / 3) (x + ε / 2), y u < y x + δ ∧ u ∈ Ioo a b := fun u hu =>
    hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have m₁ : x + ε / 3 ∈ Icc (x + ε / 3) (x + ε / 2) := ⟨le_rfl, by linarith⟩
  have m₂ : x + ε / 2 ∈ Icc (x + ε / 3) (x + ε / 2) := ⟨by linarith, le_rfl⟩
  exact ⟨_, _, by linarith, (hd _ m₁).2, (hd _ m₂).2, fun u hu =>
    ⟨A.mono hx (hd u hu).2 (by linarith [hu.1]), (hd u hu).1⟩⟩

theorem Arc.near_left (A : Arc e s j a b y τ) {x : ℝ} (hx : x ∈ Ioo a b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₁ x₂, x₁ < x₂ ∧ x₁ ∈ Ioo a b ∧ x₂ ∈ Ioo a b ∧ ∀ u ∈ Icc x₁ x₂, y u ∈ Ioo (y x - δ) (y x) := by
  have h1 : ∀ᶠ u in 𝓝 x, y x - δ < y u ∧ u ∈ Ioo a b :=
    ((A.pos.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually (lt_mem_nhds (by linarith))).and
      (isOpen_Ioo.mem_nhds hx)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have hd : ∀ u ∈ Icc (x - ε / 2) (x - ε / 3), y x - δ < y u ∧ u ∈ Ioo a b := fun u hu =>
    hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have m₁ : x - ε / 2 ∈ Icc (x - ε / 2) (x - ε / 3) := ⟨le_rfl, by linarith⟩
  have m₂ : x - ε / 3 ∈ Icc (x - ε / 2) (x - ε / 3) := ⟨by linarith, le_rfl⟩
  exact ⟨_, _, by linarith, (hd _ m₁).2, (hd _ m₂).2, fun u hu =>
    ⟨(hd u hu).1, A.mono (hd u hu).2 hx (by linarith [hu.2])⟩⟩

/-- **The right wall lies on the bank before the tip.** -/
theorem Arc.right (h : Fine e) (A : Arc e s 0 a b y τ) (hτ : StrictMonoOn τ (Ioo a b)) {x : ℝ}
    (hx : x ∈ Ioo a b) : y x ∈ Ioo (-e.V s) (-e.U s) := by
  constructor
  · obtain ⟨k, δ, hδ, hk⟩ := side_left (e.U s) (e.X s) (y x)
    obtain ⟨x₁, x₂, h12, h₁, h₂, hu⟩ := A.near_left hx hδ
    rcases hk with hk | hk
    · exact absurd (hτ h₁ h₂ h12) (not_lt.2 (A.lower_anti h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).le)
    · have h1 := (A.upper h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).1
      have hk1 : k = -1 := by omega
      have h2 := (hk _ (hu x₁ (left_mem_Icc.2 h12.le))).1
      have h3 := (hu x₁ (left_mem_Icc.2 h12.le)).2
      rw [hk1] at h2; push_cast at h2
      unfold PlaneRay.V; linarith
  · obtain ⟨k, δ, hδ, hk⟩ := side_right (e.U s) (e.X s) (y x)
    obtain ⟨x₁, x₂, h12, h₁, h₂, hu⟩ := A.near_right hx hδ
    rcases hk with hk | hk
    · exact absurd (hτ h₁ h₂ h12) (not_lt.2 (A.lower_anti h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).le)
    · have h1 := (A.upper h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).1
      have hk1 : k = -1 := by omega
      have h2 := (hk _ (hu x₁ (left_mem_Icc.2 h12.le))).2
      have h3 := (hu x₁ (left_mem_Icc.2 h12.le)).1
      rw [hk1] at h2; push_cast at h2
      linarith

/-- **The left wall lies on the bank after the tip.** -/
theorem Arc.left (h : Fine e) (A : Arc e s 1 a b y τ) (hτ : StrictAntiOn τ (Ioo a b)) {x : ℝ}
    (hx : x ∈ Ioo a b) : y x ∈ Ioo (-e.U s - 2 * π) (-e.V s) := by
  constructor
  · obtain ⟨k, δ, hδ, hk⟩ := side_left (e.U s) (e.X s) (y x)
    obtain ⟨x₁, x₂, h12, h₁, h₂, hu⟩ := A.near_left hx hδ
    rcases hk with hk | hk
    · have h1 := (A.lower h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).1
      have hk1 : k = -1 := by omega
      have h2 := (hk _ (hu x₁ (left_mem_Icc.2 h12.le))).1
      have h3 := (hu x₁ (left_mem_Icc.2 h12.le)).2
      rw [hk1] at h2; push_cast at h2
      linarith
    · exact absurd (hτ h₁ h₂ h12) (not_lt.2 (A.upper_mono h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).le)
  · obtain ⟨k, δ, hδ, hk⟩ := side_right (e.U s) (e.X s) (y x)
    obtain ⟨x₁, x₂, h12, h₁, h₂, hu⟩ := A.near_right hx hδ
    rcases hk with hk | hk
    · have h1 := (A.lower h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).1
      have hk1 : k = -1 := by omega
      have h2 := (hk _ (hu x₁ (left_mem_Icc.2 h12.le))).2
      have h3 := (hu x₁ (left_mem_Icc.2 h12.le)).1
      rw [hk1] at h2; push_cast at h2
      unfold PlaneRay.V; linarith
    · exact absurd (hτ h₁ h₂ h12) (not_lt.2 (A.upper_mono h h12 h₁ h₂ fun u hu' => hk _ (hu u hu')).le)

end IGBlueprint.Lib.N29_7Fin
