import IGBlueprint.Lib.N79_1FedPtaWnd

/-!
# Part O1a of `LateDoorS` (node 79.1): two curves with a common arc at a real point

`no_between`: two simple curves in the closed upper half-plane start at the real points `a` and `b` and have a common arc around the time at which they are at the real point `Y`. Both go
on to points which see all that came before from outside. Then `Y` is not between `a` and `b`.
Proof: from a point `p` just after `Y` the way from `a` to `b` along the two curves up to the arc turns by about `π`; but from `Y` itself it turns by `-π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPta

open IGBlueprint.Lib.N34_4 (log_upper)

/-- A simple curve in the closed upper half-plane from `a`, which is at `Y` at the time `τ` and ends at a point outside. -/
structure Way (γ : ℝ → ℂ) (τ a Y : ℝ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  im : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (γ t).im
  time : τ ∈ Ioo (0:ℝ) 1
  start : γ 0 = a
  hit : γ τ = Y
  far : Far γ τ a Y (γ 1)

variable {γ : ℝ → ℂ} {τ a Y : ℝ} {p : ℂ}

/-- The piece before the arc, seen from a point near `Y`. -/
theorem Way.early (H : Way γ τ a Y) {t₁ : ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ < τ) {M : ℝ → ℂ} (Mc : ContinuousOn M (Icc 0 τ)) (Me : ∀ t ∈ Icc 0 τ, exp (M t) = p - γ t)
    {ρ : ℝ} (hρ : ∀ t ∈ Icc 0 t₁, ρ ≤ ‖(Y : ℂ) - γ t‖) (hp : ‖p - Y‖ < ρ) :
    M t₁ - M 0 = log (γ t₁ - Y) + log (1 + (p - Y) / (Y - γ t₁)) - (log ((a : ℂ) - Y) + log (1 + (p - Y) / (Y - a))) := by
  have hs : Icc 0 t₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (h1.trans H.time.2).le
  have hρ0 := (norm_nonneg _).trans_lt hp
  have hne : ∀ t ∈ Icc 0 t₁, γ t - Y ≠ 0 := fun t ht e => by
    have := hρ t ht
    rw [← neg_sub, e, neg_zero, norm_zero] at this
    linarith
  obtain ⟨k1, k2⟩ := lift_move (p₀ := (Y : ℂ)) (p := p) (L := fun t => log (γ t - Y) + π * I) (H.cont.mono hs)
    ((log_upper.comp ((H.cont.mono hs).sub continuousOn_const) fun t ht => ⟨by simpa using H.im t (hs ht), hne t ht⟩).add continuousOn_const)
    (fun t ht => by rw [exp_add, exp_log (hne t ht), exp_pi_mul_I]; ring) hρ hp
  have := lift_same h0 (Mc.mono (Icc_subset_Icc_right h1.le)) k1 fun t ht => by rw [Me t ⟨ht.1, ht.2.trans h1.le⟩, k2 t ht]
  rw [this, H.start]; ring

/-- The curve stays away from `Y` before the arc. -/
theorem Way.away (H : Way γ τ a Y) {t₁ : ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ < τ) : ∃ ρ > 0, ∀ t ∈ Icc 0 t₁, ρ ≤ ‖(Y : ℂ) - γ t‖ := by
  have hs : Icc 0 t₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (h1.trans H.time.2).le
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, h0⟩⟩ (continuousOn_const.sub (H.cont.mono hs)).norm (f := fun t => ‖(Y : ℂ) - γ t‖)
  refine ⟨_, norm_pos_iff.2 fun e => ?_, fun t ht => hmin ht⟩
  have := H.inj (hs ht₀) (Ioo_subset_Icc_self H.time) (by rw [H.hit, sub_eq_zero.1 e])
  linarith [ht₀.2]

theorem arg_near {z : ℂ} (h : ‖z‖ < 1) : |arg (1 + z)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos h))

/-- The two turnings differ by a whole turn. -/
theorem turn_ne {b : ℝ} (ha : a < Y) (hb : Y < b) (hpim : 0 ≤ p.im) (da : ‖p - Y‖ < Y - a) (db : ‖p - Y‖ < b - Y)
    (key : log (p - b) - log (p - a) = log ((b:ℂ) - Y) + log (1 + (p - Y) / (Y - b)) - (log ((a:ℂ) - Y) + log (1 + (p - Y) / (Y - a)))) : False := by
  have hre := abs_le.1 (abs_re_le_norm (p - Y))
  rw [sub_re, ofReal_re] at hre
  have ki := congrArg Complex.im key
  simp only [sub_im, add_im, log_im] at ki
  have q1 : arg ((b:ℂ) - Y) = 0 := by rw [← ofReal_sub]; exact arg_ofReal_of_nonneg (by linarith)
  have q2 : arg ((a:ℂ) - Y) = π := by rw [← ofReal_sub]; exact arg_ofReal_of_neg (by linarith)
  have q3 : |arg (1 + (p - Y) / ((Y:ℂ) - a))| < π / 2 := arg_near (by
    rw [norm_div, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]; exact (div_lt_one (by linarith)).2 da)
  have q4 : |arg (1 + (p - Y) / ((Y:ℂ) - b))| < π / 2 := arg_near (by
    rw [norm_div, ← ofReal_sub, norm_real, Real.norm_of_nonpos (by linarith)]; exact (div_lt_one (by linarith)).2 (by linarith))
  have q5 : |arg (p - a)| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by rw [sub_re, ofReal_re]; linarith)
  have q6 : π / 2 ≤ arg (p - b) := by
    have h5 : 0 ≤ arg (p - b) := arg_nonneg_iff.2 (by simpa using hpim)
    by_contra hcon
    have := abs_arg_le_pi_div_two_iff.1 (show |arg (p - b)| ≤ π / 2 by rw [abs_of_nonneg h5]; linarith)
    rw [sub_re, ofReal_re] at this; linarith
  rw [q1, q2] at ki
  linarith [(abs_lt.1 q3).1, (abs_lt.1 q4).2, (abs_le.1 q5).2]

/-- **The real point is not between the two starts.** -/
theorem no_between {γ' : ℝ → ℂ} {τ' b : ℝ} (H : Way γ τ a Y) (H' : Way γ' τ' b Y) {t₁ t₂ : ℝ} {φ : ℝ → ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ < τ) (h2 : τ < t₂) (h3 : t₂ ≤ 1)
    (φc : ContinuousOn φ (Icc t₁ t₂)) (φm : StrictMonoOn φ (Icc t₁ t₂)) (φi : MapsTo φ (Icc t₁ t₂) (Icc 0 1)) (φτ : φ τ = τ')
    (e : ∀ t ∈ Icc t₁ t₂, γ t = γ' (φ t)) (hab : a < Y ∧ Y < b ∨ b < Y ∧ Y < a) : False := by
  have m1 : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, (h1.trans h2).le⟩
  have mτ : τ ∈ Icc t₁ t₂ := ⟨h1.le, h2.le⟩
  have hφ1 : φ t₁ < τ' := φτ ▸ φm m1 mτ h1
  have hφ0 : 0 ≤ φ t₁ := (φi m1).1
  obtain ⟨ρ, ρ0, hρ⟩ := H.away h0 h1
  obtain ⟨ρ', ρ0', hρ'⟩ := H'.away hφ0 hφ1
  -- a point just after `Y`
  have hT : Icc t₁ t₂ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h0 h3
  obtain ⟨η, η0, hη⟩ := Metric.continuousWithinAt_iff.1 (H.cont τ (hT mτ)) (min ρ ρ') (lt_min ρ0 ρ0')
  obtain ⟨s, s1, s2⟩ := exists_between (show τ < min t₂ (τ + η) from lt_min h2 (by linarith))
  have s3 := s2.trans_le (min_le_left _ _)
  have s4 := s2.trans_le (min_le_right _ _)
  have ms : s ∈ Icc t₁ t₂ := ⟨(h1.trans s1).le, s3.le⟩
  have hd := hη (hT ms) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [H.hit, dist_eq_norm] at hd
  set p := γ s with hp
  have hpim : 0 ≤ p.im := H.im s (hT ms)
  have d1 := hd.trans_le (min_le_left _ _)
  have d2 := hd.trans_le (min_le_right _ _)
  have hφs : φ s ∈ Ioc τ' 1 := ⟨φτ ▸ φm mτ ms s1, (φi ms).2⟩
  have r1 := tail_total H.cont H.inj H.im H.time H.start H.hit H.far (s := s) ⟨s1, s3.le.trans h3⟩
  have r2 := tail_total H'.cont H'.inj H'.im H'.time H'.start H'.hit H'.far hφs
  rw [← e s ms, ← hp] at r2
  rw [← hp] at r1
  -- the lifts
  have ne1 : ∀ t ∈ Icc 0 τ, γ t ≠ p := fun t ht h =>
    (ht.2.trans_lt s1).ne (H.inj ⟨ht.1, ht.2.trans H.time.2.le⟩ (hT ms) h)
  have ne2 : ∀ t ∈ Icc 0 τ', γ' t ≠ p := fun t ht h =>
    (ht.2.trans_lt hφs.1).ne (H'.inj ⟨ht.1, ht.2.trans H'.time.2.le⟩ (φi ms) (h.trans (e s ms)))
  obtain ⟨M, Mc, Me⟩ := exists_lift H.time.1 (H.cont.mono (Icc_subset_Icc_right H.time.2.le)) ne1
  obtain ⟨N, Nc, Ne⟩ := exists_lift H'.time.1 (H'.cont.mono (Icc_subset_Icc_right H'.time.2.le)) ne2
  rw [tot_eq H.time.1.le Mc Me] at r1
  rw [tot_eq H'.time.1.le Nc Ne] at r2
  have hsub : Icc t₁ τ ⊆ Icc t₁ t₂ := Icc_subset_Icc_right h2.le
  have hmap : MapsTo φ (Icc t₁ τ) (Icc 0 τ') := fun t ht => ⟨(φi (hsub ht)).1, φτ ▸ φm.monotoneOn (hsub ht) mτ ht.2⟩
  have r3 := lift_same h1.le (L := M) (M := fun t => N (φ t)) (Mc.mono (Icc_subset_Icc_left h0)) (Nc.comp (φc.mono hsub) hmap) fun t ht => by
    rw [Me t ⟨h0.trans ht.1, ht.2⟩, Ne _ (hmap ht), e t (hsub ht)]
  simp only [φτ] at r3
  have r4 := H.early h0 h1 Mc Me hρ d1
  have r5 := H'.early hφ0 hφ1 Nc Ne hρ' d2
  rw [← e t₁ m1] at r5
  -- the start points are far from `p`
  have k0 : (0:ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, h0⟩
  have k0' : (0:ℝ) ∈ Icc 0 (φ t₁) := ⟨le_rfl, hφ0⟩
  have da : ‖p - Y‖ < |Y - a| := by
    have := hρ 0 k0
    rw [H.start, ← ofReal_sub, norm_real, Real.norm_eq_abs] at this
    linarith
  have db : ‖p - Y‖ < |Y - b| := by
    have := hρ' 0 k0'
    rw [H'.start, ← ofReal_sub, norm_real, Real.norm_eq_abs] at this
    linarith
  have key : log (p - b) - log (p - a) = log ((b:ℂ) - Y) + log (1 + (p - Y) / (Y - b)) - (log ((a:ℂ) - Y) + log (1 + (p - Y) / (Y - a))) := by
    linear_combination -r1 + r2 + r3 + r4 - r5
  rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [abs_of_pos (by linarith)] at da
    rw [abs_of_neg (by linarith), neg_sub] at db
    exact turn_ne ha hb hpim da db key
  · rw [abs_of_neg (by linarith), neg_sub] at da
    rw [abs_of_pos (by linarith)] at db
    exact turn_ne hb ha hpim db da (by linear_combination -key)

end IGBlueprint.Lib.N79_1FedPta
