import IGBlueprint.Lib.N11_4TrimSideStmt

/-!
# Node 11.4: just after the far foot of a gate the chart near the side lies in the capped part

The statement `side_on_cap` of `N11_4TrimSideStmt`.  By `SideGate.base` the half of the gate before its crosscut is on the side of the tip, so
the rail from the far foot goes away from the near foot (`half_cross_four`).  Reflecting the gate in that rail gives an injective continuous map
of a disc, so by the invariance of domain in the plane the gate covers a half disc at each point of the rail.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4.SideOn

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-! ### Invariance of domain in the plane -/

/-- Two continuous functions with the same exponential up to a constant factor differ by a constant. -/
private theorem const_of_exp {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℂ} (hg : Continuous g) {c : ℂ}
    (h : ∀ p, exp (g p) = c) (p q : X) : g p = g q :=
  congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := g) (g₂ := fun _ => g q) hg continuous_const
    (funext fun x => Subtype.ext (by simp [h x, h q])) q rfl) p

private theorem lift_exp {H : ℝ × ℝ → ℂ} (hc : Continuous H) (h0 : ∀ p, H p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ p, exp (L p) = H p := by
  let f : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, h0 p⟩, hc.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.log (H 0)) (Subtype.ext (Complex.exp_log (h0 0)))
  exact ⟨F, F.continuous, fun p => by simpa [f] using congrArg Subtype.val (congrFun hF p)⟩

/-- An injective continuous map of a closed disc of the plane covers a neighbourhood of the image of its centre. -/
theorem image_mem_nhds_of_injOn {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn f (closedBall c r))
    (hi : InjOn f (closedBall c r)) : f '' closedBall c r ∈ 𝓝 (f c) := by
  set e : ℝ → ℂ := fun θ => exp (θ * I) with he
  have en : ∀ θ, ‖e θ‖ = 1 := fun θ => norm_exp_ofReal_mul_I θ
  have ec : Continuous e := by fun_prop
  have eper : ∀ θ, e (θ + 2 * Real.pi) = e θ := fun θ => by
    simp only [he]; push_cast; rw [add_mul, exp_periodic]
  have eanti : ∀ θ, e (θ + Real.pi) = -e θ := fun θ => by
    simp only [he]; push_cast; rw [add_mul, exp_add, exp_pi_mul_I, mul_neg_one]
  have mem : ∀ {a : ℝ} (θ : ℝ), 0 ≤ a → a ≤ r → c + a * e θ ∈ closedBall c r := fun θ a0 a1 => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, en, mul_one, Complex.norm_real, Real.norm_of_nonneg a0]
    exact a1
  have mem' : ∀ {a : ℝ} (θ : ℝ), 0 ≤ a → a ≤ r → c - a * e θ ∈ closedBall c r := fun θ a0 a1 => by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, en, mul_one, Complex.norm_real,
      Real.norm_of_nonneg a0]
    exact a1
  have comp : ∀ {m : ℝ × ℝ → ℂ}, Continuous m → (∀ p, m p ∈ closedBall c r) → Continuous fun p => f (m p) :=
    fun hm h => hc.comp_continuous hm h
  set τ : ℝ → ℝ := fun t => max 0 (min 1 t) with hτ
  have τ0 : ∀ t, 0 ≤ τ t := fun t => le_max_left _ _
  have τ1 : ∀ t, τ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have τc : Continuous τ := by fun_prop
  have zτ : τ 0 = 0 := by simp [hτ]
  have oτ : τ 1 = 1 := by simp [hτ]
  have dpos : ∀ t, (0 : ℝ) < 1 + τ t := fun t => by have := τ0 t; linarith
  set a : ℝ → ℝ := fun t => r / (1 + τ t) with ha
  set b : ℝ → ℝ := fun t => r * τ t / (1 + τ t) with hb
  have ac : Continuous a := continuous_const.div (continuous_const.add τc) fun t => (dpos t).ne'
  have bc : Continuous b := (continuous_const.mul τc).div (continuous_const.add τc) fun t => (dpos t).ne'
  have a0 : ∀ t, 0 ≤ a t := fun t => (div_pos hr (dpos t)).le
  have b0 : ∀ t, 0 ≤ b t := fun t => div_nonneg (mul_nonneg hr.le (τ0 t)) (dpos t).le
  have a1 : ∀ t, a t ≤ r := fun t => div_le_self hr.le (by have := τ0 t; linarith)
  have b1 : ∀ t, b t ≤ r := fun t => by
    refine (div_le_iff₀ (dpos t)).2 (mul_le_mul_of_nonneg_left ?_ hr.le)
    linarith
  have ab : ∀ t, a t + b t = r := fun t => by
    simp only [ha, hb]; rw [← add_div, ← mul_one_add, mul_div_assoc, div_self (dpos t).ne', mul_one]
  set F : ℝ × ℝ → ℂ := fun p => f (c + a p.1 * e p.2) - f (c - b p.1 * e p.2) with hF
  have Fc : Continuous F :=
    (comp (by fun_prop) fun p => mem p.2 (a0 _) (a1 _)).sub (comp (by fun_prop) fun p => mem' p.2 (b0 _) (b1 _))
  have F0 : ∀ p, F p ≠ 0 := fun p h => by
    have k := hi (mem p.2 (a0 _) (a1 _)) (mem' p.2 (b0 _) (b1 _)) (sub_eq_zero.1 h)
    have : (r : ℂ) * e p.2 = 0 := by
      rw [← ab p.1]; push_cast; linear_combination k
    exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _) this
  obtain ⟨L, Lc, hL⟩ := lift_exp Fc F0
  -- the winding number of the odd loop is odd
  set d : ℝ → ℂ := fun θ => L (1, θ + Real.pi) - L (1, θ) with hd
  have dexp : ∀ θ, exp (d θ) = -1 := fun θ => by
    have a1' : a 1 = r / 2 := by simp only [ha, oτ]; norm_num
    have b1' : b 1 = r / 2 := by simp only [hb, oτ]; norm_num
    have : F (1, θ + Real.pi) = -F (1, θ) := by
      simp only [hF, a1', b1', eanti, mul_neg, sub_neg_eq_add, neg_sub, ← sub_eq_add_neg]
    rw [hd]; dsimp only
    rw [exp_sub, hL, hL, this, neg_div, div_self (F0 _)]
  have dc : Continuous d := by rw [hd]; fun_prop
  have n0 : L (1, 2 * Real.pi) - L (1, 0) ≠ 0 := by
    have e1 : L (1, 2 * Real.pi) - L (1, 0) = d Real.pi + d 0 := by
      simp only [hd, zero_add, two_mul]; ring
    rw [e1, const_of_exp dc dexp Real.pi 0]
    intro h
    have d0 : d 0 = 0 := by linear_combination h / 2
    have := dexp 0
    rw [d0, exp_zero] at this
    norm_num at this
  -- equal exponentials on two lines give equal winding numbers
  have same : ∀ {L L' : ℝ × ℝ → ℂ}, Continuous L → Continuous L' → ∀ s s' : ℝ, (∀ θ, exp (L (s, θ)) = exp (L' (s', θ))) →
      L (s, 2 * Real.pi) - L (s, 0) = L' (s', 2 * Real.pi) - L' (s', 0) := by
    intro L L' Lc Lc' s s' h
    have := const_of_exp (g := fun θ => L (s, θ) - L' (s', θ)) (by fun_prop) (c := 1)
      (fun θ => by rw [exp_sub, h, div_self (exp_ne_zero _)]) (2 * Real.pi) 0
    linear_combination this
  -- the winding number does not depend on the parameter of a homotopy
  have homot : ∀ {H L : ℝ × ℝ → ℂ}, Continuous L → (∀ p, exp (L p) = H p) → (∀ t θ, H (t, θ + 2 * Real.pi) = H (t, θ)) →
      ∀ s s' : ℝ, L (s, 2 * Real.pi) - L (s, 0) = L (s', 2 * Real.pi) - L (s', 0) := by
    intro H L Lc hL per s s'
    have := const_of_exp (g := fun p : ℝ × ℝ => L (p.1, p.2 + 2 * Real.pi) - L p) (by fun_prop) (c := 1)
      (fun p => by rw [exp_sub, hL, hL, per, ← hL, div_self (exp_ne_zero _)]) (s, 0) (s', 0)
    simpa using this
  have Fper : ∀ t θ, F (t, θ + 2 * Real.pi) = F (t, θ) := fun t θ => by simp only [hF, eper]
  -- points near the image of the centre
  have hsph : IsCompact (f '' sphere c r) := (isCompact_sphere c r).image_of_continuousOn (hc.mono sphere_subset_closedBall)
  have hfc : f c ∉ f '' sphere c r := by
    rintro ⟨z, hz, h⟩
    have := hi (sphere_subset_closedBall hz) (mem_closedBall_self hr.le) h
    rw [this, mem_sphere, dist_self] at hz
    exact hr.ne hz
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 hsph.isClosed.isOpen_compl _ hfc
  refine mem_of_superset (ball_mem_nhds _ δ0) fun w hw => ?_
  by_contra hw'
  set G : ℝ × ℝ → ℂ := fun p => f (c + r * e p.2) - ((1 - τ p.1) * f c + τ p.1 * w) with hG
  have onS : ∀ θ, c + r * e θ ∈ sphere c r := fun θ => by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, en, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have Gc : Continuous G := (comp (by fun_prop) fun p => mem p.2 hr.le le_rfl).sub (by fun_prop)
  have G0 : ∀ p, G p ≠ 0 := fun p h => by
    refine hδ (a := (1 - τ p.1) * f c + τ p.1 * w) ?_ ⟨_, onS p.2, sub_eq_zero.1 h⟩
    rw [mem_ball, dist_eq_norm, show (1 - (τ p.1 : ℂ)) * f c + τ p.1 * w - f c = τ p.1 * (w - f c) by ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (τ0 _)]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (τ1 _)) ?_
    rwa [mem_ball, dist_eq_norm] at hw
  set K : ℝ × ℝ → ℂ := fun p => f (c + (r * τ p.1 : ℝ) * e p.2) - w with hK
  have rτ : ∀ t, r * τ t ≤ r := fun t => mul_le_of_le_one_right hr.le (τ1 t)
  have Kc : Continuous K :=
    (comp (by fun_prop) fun p => mem p.2 (mul_nonneg hr.le (τ0 _)) (rτ _)).sub continuous_const
  have K0 : ∀ p, K p ≠ 0 := fun p h =>
    hw' ⟨_, mem p.2 (mul_nonneg hr.le (τ0 _)) (rτ _), sub_eq_zero.1 h⟩
  obtain ⟨M, Mc, hM⟩ := lift_exp Gc G0
  obtain ⟨N, Nc, hN⟩ := lift_exp Kc K0
  have Gper : ∀ t θ, G (t, θ + 2 * Real.pi) = G (t, θ) := fun t θ => by simp only [hG, eper]
  have Kper : ∀ t θ, K (t, θ + 2 * Real.pi) = K (t, θ) := fun t θ => by simp only [hK, eper]
  have s1 := same Lc Mc 0 0 fun θ => by
    have a0' : a 0 = r := by simp only [ha, zτ]; norm_num
    have b0' : b 0 = 0 := by simp only [hb, zτ]; norm_num
    rw [hL, hM]; simp [hF, hG, a0', b0', zτ]
  have s2 := same Mc Nc 1 1 fun θ => by
    rw [hM, hN]; simp [hG, hK, oτ]
  have s3 : N (0, 2 * Real.pi) - N (0, 0) = 0 := by
    have := const_of_exp (g := fun θ => N (0, θ)) (by fun_prop) (c := f c - w)
      (fun θ => by rw [hN]; simp [hK, zτ]) (2 * Real.pi) 0
    exact sub_eq_zero.2 this
  refine n0 ?_
  rw [homot Lc hL Fper 1 0, s1, homot Mc hM Gper 0 1, s2, homot Nc hN Kper 1 0, s3]

/-! ### A gate covers a half disc at each point of its rails -/

/-- The finite part of a point of the sphere. -/
private def fin (p : Sph) : ℂ := (show Option ℂ from p).getD 0

private theorem rail_nhds {k : ℂ → ℂ} (hc : ContinuousOn k withRails) (hi : InjOn k withRails)
    (up : ∀ z ∈ rect, 0 < (k z).im) (re : ∀ z ∈ withRails \ rect, (k z).im = 0) {u v ρ : ℝ} (hv : v = 0 ∨ v = 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hρu : |u| + ρ < 4) :
    ∀ᶠ w in 𝓝[H] (k ⟨u, v⟩), ∃ z ∈ rect, dist z ⟨u, v⟩ ≤ ρ ∧ k z = w := by
  set q : ℂ := ⟨u, v⟩ with hq
  set σ : ℝ := 2 * v - 1 with hσ
  set R : ℂ → ℂ := fun z => ⟨z.re, 2 * v - z.im⟩ with hR
  set G : ℂ → ℂ := fun z => if σ * (z.im - v) ≤ 0 then k z else (starRingEnd ℂ) (k (R z)) with hG
  have Rc : Continuous R := by
    have : R = fun z => (starRingEnd ℂ) z + (2 * v : ℝ) * I := by
      funext z; apply Complex.ext <;> simp [hR, sub_eq_neg_add]
    rw [this]; fun_prop
  have Rinj : ∀ z z', R z = R z' → z = z' := fun z z' h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [hR] at h1 h2
    exact Complex.ext h1 (by linarith)
  have coords : ∀ z ∈ closedBall q ρ, |z.re| < 4 ∧ |z.im - v| < 1 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := (abs_re_le_norm (z - q)).trans hz
    have h2 := (abs_im_le_norm (z - q)).trans hz
    rw [sub_re] at h1; rw [sub_im] at h2
    refine ⟨?_, lt_of_le_of_lt h2 hρ1⟩
    have := abs_sub_abs_le_abs_sub z.re u
    change |z.re - u| ≤ ρ at h1
    linarith
  -- the three positions of a point of the disc
  have inner : ∀ z ∈ closedBall q ρ, σ * (z.im - v) < 0 → z ∈ rect := fun z hz h => by
    obtain ⟨h1, h2⟩ := coords z hz
    rw [abs_lt] at h2
    refine ⟨h1, ?_⟩
    rcases hv with rfl | rfl <;> simp only [hσ] at h <;> constructor <;> linarith [h2.1, h2.2]
  have closedIn : ∀ z ∈ closedBall q ρ, σ * (z.im - v) ≤ 0 → z ∈ withRails := fun z hz h => by
    obtain ⟨h1, h2⟩ := coords z hz
    rw [abs_lt] at h2
    refine ⟨h1, ?_⟩
    rcases hv with rfl | rfl <;> simp only [hσ] at h <;> constructor <;> linarith [h2.1, h2.2]
  have Rσ : ∀ z, σ * ((R z).im - v) = -(σ * (z.im - v)) := fun z => by simp only [hR]; ring
  have Rcoord : ∀ z ∈ closedBall q ρ, |(R z).re| < 4 ∧ |(R z).im - v| < 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := coords z hz
    refine ⟨h1, ?_⟩
    rw [show (R z).im - v = -(z.im - v) by simp only [hR]; ring, abs_neg]; exact h2
  have Rin : ∀ z ∈ closedBall q ρ, 0 ≤ σ * (z.im - v) → R z ∈ withRails := fun z hz h => by
    obtain ⟨h1, h2⟩ := Rcoord z hz
    rw [abs_lt] at h2
    have h' : σ * ((R z).im - v) ≤ 0 := by rw [Rσ]; linarith
    refine ⟨h1, ?_⟩
    rcases hv with rfl | rfl <;> simp only [hσ] at h' <;> constructor <;> linarith [h2.1, h2.2]
  have Rrect : ∀ z ∈ closedBall q ρ, 0 < σ * (z.im - v) → R z ∈ rect := fun z hz h => by
    obtain ⟨h1, h2⟩ := Rcoord z hz
    rw [abs_lt] at h2
    have h' : σ * ((R z).im - v) < 0 := by rw [Rσ]; linarith
    refine ⟨h1, ?_⟩
    rcases hv with rfl | rfl <;> simp only [hσ] at h' <;> constructor <;> linarith [h2.1, h2.2]
  have online : ∀ z ∈ closedBall q ρ, σ * (z.im - v) = 0 → z ∈ withRails \ rect ∧ R z = z := fun z hz h => by
    have s0 : σ ≠ 0 := by rcases hv with rfl | rfl <;> norm_num [hσ]
    have e : z.im = v := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left s0)
    refine ⟨⟨closedIn z hz h.le, fun m => ?_⟩, Complex.ext rfl (by simp only [hR]; rw [e]; ring)⟩
    have := m.2
    rw [e] at this
    rcases hv with rfl | rfl
    · exact lt_irrefl _ this.1
    · exact lt_irrefl _ this.2
  have sign : ∀ z ∈ closedBall q ρ, (σ * (z.im - v) < 0 → 0 < (G z).im) ∧ (σ * (z.im - v) = 0 → (G z).im = 0) ∧
      (0 < σ * (z.im - v) → (G z).im < 0) := fun z hz => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [hG]; rw [if_pos h.le]; exact up z (inner z hz h)
    · simp only [hG]; rw [if_pos h.le]; exact re z (online z hz h).1
    · simp only [hG]; rw [if_neg (not_le.2 h), conj_im]; exact neg_neg_of_pos (up _ (Rrect z hz h))
  have Gc : ContinuousOn G (closedBall q ρ) := by
    have cl1 : IsClosed {z : ℂ | σ * (z.im - v) ≤ 0} := isClosed_le (by fun_prop) continuous_const
    have cl2 : IsClosed {z : ℂ | 0 ≤ σ * (z.im - v)} := isClosed_le continuous_const (by fun_prop)
    have h1 : ContinuousOn G (closedBall q ρ ∩ {z | σ * (z.im - v) ≤ 0}) :=
      (hc.mono fun z hz => closedIn z hz.1 hz.2).congr fun z hz => by
        have h : σ * (z.im - v) ≤ 0 := hz.2
        simp only [hG]; rw [if_pos h]
    have h2 : ContinuousOn G (closedBall q ρ ∩ {z | 0 ≤ σ * (z.im - v)}) := by
      refine (continuous_conj.comp_continuousOn (hc.comp Rc.continuousOn fun z hz => Rin z hz.1 hz.2)).congr
        fun z hz => ?_
      have h : 0 ≤ σ * (z.im - v) := hz.2
      simp only [hG, Function.comp]
      split_ifs with g
      · obtain ⟨m, e⟩ := online z hz.1 (le_antisymm g h)
        rw [e, conj_eq_iff_im.2 (re z m)]
      · rfl
    refine (h1.union_of_isClosed h2 (isClosed_closedBall.inter cl1) (isClosed_closedBall.inter cl2)).mono fun z hz => ?_
    exact (le_total (σ * (z.im - v)) 0).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  have Gi : InjOn G (closedBall q ρ) := fun z hz z' hz' h => by
    have him := congrArg Complex.im h
    obtain ⟨p1, p2, p3⟩ := sign z hz
    obtain ⟨p1', p2', p3'⟩ := sign z' hz'
    rcases lt_trichotomy (σ * (z.im - v)) 0 with s | s | s <;>
      rcases lt_trichotomy (σ * (z'.im - v)) 0 with s' | s' | s'
    all_goals first
      | (have := p1 s; have := p2' s'; linarith)
      | (have := p1 s; have := p3' s'; linarith)
      | (have := p2 s; have := p1' s'; linarith)
      | (have := p2 s; have := p3' s'; linarith)
      | (have := p3 s; have := p1' s'; linarith)
      | (have := p3 s; have := p2' s'; linarith)
      | skip
    · simp only [hG] at h; rw [if_pos s.le, if_pos s'.le] at h
      exact hi (closedIn z hz s.le) (closedIn z' hz' s'.le) h
    · simp only [hG] at h; rw [if_pos s.le, if_pos s'.le] at h
      exact hi (closedIn z hz s.le) (closedIn z' hz' s'.le) h
    · simp only [hG] at h; rw [if_neg (not_le.2 s), if_neg (not_le.2 s')] at h
      exact Rinj _ _ (hi (Rin z hz s.le) (Rin z' hz' s'.le) ((starRingEnd ℂ).injective h))
  have s0 : σ * (q.im - v) = 0 := by simp [hq]
  have Gq : G q = k q := by simp only [hG]; rw [if_pos s0.le]
  have N := image_mem_nhds_of_injOn hρ Gc Gi
  rw [Gq] at N
  filter_upwards [nhdsWithin_le_nhds N, self_mem_nhdsWithin] with w hw wH
  obtain ⟨z, hz, rfl⟩ := hw
  have wH' : 0 < (G z).im := wH
  obtain ⟨-, p2, p3⟩ := sign z hz
  rcases lt_trichotomy (σ * (z.im - v)) 0 with s | s | s
  · refine ⟨z, inner z hz s, mem_closedBall.1 hz, ?_⟩
    simp only [hG]; rw [if_pos s.le]
  · have := p2 s; linarith
  · have := p3 s; linarith

/-! ### The statement -/

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {i : Fin 2} {g : Gate} {y e₁ e₂ rc : ℝ}

/-- Just after the far foot of the gate the chart near the side lies in the capped part. -/
theorem side_on_cap (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) :
    ∀ᶠ r in 𝓝[>] e₂, ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)),
      midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x := by
  set k : ℂ → ℂ := fun z => fin (g z) with hk
  have hsg : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have off : ∀ z ∈ withRails \ rect, ∃ u : ℝ, g z = pt u ∧ k z = u := fun z hz => by
    obtain ⟨u, hu⟩ := sg.rails z hz
    exact ⟨u, hu, by simp only [hk]; rw [hu]; rfl⟩
  have onR : ∀ z ∈ rect, k z ∈ H ∧ pt (k z) = g z := fun z hz => by
    obtain ⟨a, ha, e⟩ := sg.maps hz
    have : k z = a := by simp only [hk]; rw [← e]; rfl
    exact ⟨this ▸ ha, this ▸ e⟩
  have gk : ∀ z ∈ withRails, pt (k z) = g z := fun z hz => by
    by_cases m : z ∈ rect
    · exact (onR z m).2
    · obtain ⟨u, hu, ku⟩ := off z ⟨hz, m⟩
      rw [ku, hu]
  have kc : ContinuousOn k withRails := by
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.continuousOn_iff.2 ?_
    exact sg.cont.congr fun z hz => gk z hz
  have ki : InjOn k withRails := fun z hz z' hz' e =>
    sg.inj hz hz' (by rw [← gk z hz, ← gk z' hz', e])
  have up : ∀ z ∈ rect, 0 < (k z).im := fun z hz => (onR z hz).1
  have re : ∀ z ∈ withRails \ rect, (k z).im = 0 := fun z hz => by
    obtain ⟨u, -, ku⟩ := off z hz
    rw [ku, ofReal_im]
  have hy : y = 0 ∨ y = 1 := sg.end01
  set v : ℝ := 1 - y with hv
  have hv01 : v = 0 ∨ v = 1 := by rcases hy with e | e <;> simp [hv, e]
  have railW : ∀ u : ℝ, |u| < 4 → (⟨u, v⟩ : ℂ) ∈ withRails \ rect := fun u hu => by
    refine ⟨⟨hu, ?_⟩, fun m => ?_⟩
    · rcases hv01 with e | e <;> rw [e] <;> constructor <;> norm_num
    · have := m.2
      rcases hv01 with e | e <;> rw [e] at this
      · exact lt_irrefl _ this.1
      · exact lt_irrefl _ this.2
  set n : ℝ → ℝ := fun u => s.sign * (k ⟨u, v⟩).re with hn
  have kn : ∀ u : ℝ, |u| < 4 → k ⟨u, v⟩ = (s.sign * n u : ℝ) := fun u hu => by
    obtain ⟨a, -, ka⟩ := off _ (railW u hu)
    simp only [hn]
    rw [← mul_assoc, hsg, one_mul, ka, ofReal_re]
  have kfirst : k ⟨0, y⟩ = (s.sign * e₁ : ℝ) := by simp only [hk]; rw [sg.first]; rfl
  have klast : k ⟨0, v⟩ = (s.sign * e₂ : ℝ) := by simp only [hk]; rw [sg.last]; rfl
  have n0 : n 0 = e₂ := by simp only [hn]; rw [klast, ofReal_re, ← mul_assoc, hsg, one_mul]
  have nc : ContinuousOn n (Icc (-1) 0) := by
    have m : ContinuousOn (fun u : ℝ => (⟨u, v⟩ : ℂ)) (Icc (-1) 0) := by
      have : (fun u : ℝ => (⟨u, v⟩ : ℂ)) = fun u : ℝ => (u : ℂ) + (v : ℂ) * I := by
        funext u; apply Complex.ext <;> simp
      rw [this]; fun_prop
    refine continuousOn_const.mul (continuous_re.comp_continuousOn (kc.comp m fun u hu => (railW u ?_).1))
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have ab4 : ∀ u ∈ Icc (-1 : ℝ) 0, |u| < 4 := fun u hu => by
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  -- the crosscut and the side of the tip
  set T : Set ℂ := k '' transverse with hT
  have trW : transverse ⊆ withRails := fun z hz => hz.1
  have Tc : IsClosed T := by
    have cpt : IsCompact transverse := by
      have : transverse = (fun t : ℝ => (t : ℂ) * I) '' Icc 0 1 := by
        ext z
        constructor
        · rintro ⟨m, z0⟩
          exact ⟨z.im, m.2, Complex.ext (by simp [z0]) (by simp)⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨by simp, by simpa using ht⟩, by simp⟩
      rw [this]
      exact isCompact_Icc.image (by fun_prop)
    exact (cpt.image_of_continuousOn (kc.mono trW)).isClosed
  set τ : ℝ → ℂ := fun t => k ⟨0, |t - y|⟩ with hτ
  have τm : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, |t - y|⟩ : ℂ) ∈ transverse := fun t ht => by
    refine ⟨⟨by simp, ?_⟩, rfl⟩
    refine ⟨abs_nonneg _, ?_⟩
    change |t - y| ≤ 1
    rw [abs_le]
    rcases hy with e | e <;> rw [e] <;> constructor <;> linarith [ht.1, ht.2]
  have τc : ContinuousOn τ (Icc 0 1) := by
    have m : ContinuousOn (fun t : ℝ => (⟨0, |t - y|⟩ : ℂ)) (Icc 0 1) := by
      have : (fun t : ℝ => (⟨0, |t - y|⟩ : ℂ)) = fun t : ℝ => ((|t - y| : ℝ) : ℂ) * I := by
        funext t; apply Complex.ext <;> simp
      rw [this]; fun_prop
    exact kc.comp m fun t ht => trW (τm t ht)
  have τ0 : τ 0 = (s.sign * e₁ : ℝ) := by
    simp only [hτ]
    rw [show |0 - y| = y by rcases hy with e | e <;> simp [e]]
    exact kfirst
  have τ1 : τ 1 = (s.sign * e₂ : ℝ) := by
    simp only [hτ]
    rw [show |1 - y| = v by rcases hy with e | e <;> simp [hv, e]]
    exact klast
  have τup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (τ t).im := fun t ht => by
    refine up _ ⟨by simp, ?_⟩
    change |t - y| ∈ Ioo (0 : ℝ) 1
    rcases hy with e | e <;> rw [e]
    · rw [sub_zero, abs_of_pos ht.1]; exact ht
    · rw [abs_of_neg (by linarith [ht.2])]; constructor <;> linarith [ht.1, ht.2]
  have Tline : ∀ a : ℝ, (a : ℂ) ∈ T → a = s.sign * e₁ ∨ a = s.sign * e₂ := by
    rintro a ⟨z, hz, e⟩
    have z0 : z.re = 0 := hz.2
    have zi : z.im ∈ Icc (0 : ℝ) 1 := hz.1.2
    have notin : z ∉ rect := fun m => by
      have := up z m
      rw [e, ofReal_im] at this
      exact lt_irrefl _ this
    have h01 : z.im = 0 ∨ z.im = 1 := by
      by_contra c
      push Not at c
      exact notin ⟨by rw [z0]; norm_num, lt_of_le_of_ne zi.1 (Ne.symm c.1), lt_of_le_of_ne zi.2 c.2⟩
    have zz : z = ⟨0, y⟩ ∨ z = ⟨0, v⟩ := by
      have : z.im = y ∨ z.im = v := by
        rcases hy with e' | e' <;> rcases h01 with f | f <;> simp [hv, e', f]
      exact this.imp (fun f => Complex.ext z0 f) fun f => Complex.ext z0 f
    rcases zz with rfl | rfl
    · exact Or.inl (ofReal_inj.1 (e.symm.trans kfirst))
    · exact Or.inr (ofReal_inj.1 (e.symm.trans klast))
  have notT : ∀ a : ℝ, a ≠ e₁ → a ≠ e₂ → ((s.sign * a : ℝ) : ℂ) ∉ T := fun a a1 a2 m => by
    have s0 : s.sign ≠ 0 := left_ne_zero_of_mul (hsg ▸ one_ne_zero)
    rcases Tline _ m with e | e
    · exact a1 (mul_left_cancel₀ s0 e)
    · exact a2 (mul_left_cancel₀ s0 e)
  -- the half of the gate before the crosscut
  set Q : Set ℂ := rect ∩ {z | z.re < 0} with hQ
  have Qconv : Convex ℝ Q := by
    have : Q = Complex.reLm ⁻¹' Ioo (-4) 0 ∩ Complex.imLm ⁻¹' Ioo 0 1 := by
      ext z
      simp only [hQ, rect, mem_inter_iff, mem_setOf_eq, mem_preimage, reLm_coe, imLm_coe, mem_Ioo, abs_lt]
      constructor
      · rintro ⟨⟨⟨a, -⟩, b⟩, c⟩; exact ⟨⟨a, c⟩, b⟩
      · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨⟨a, by linarith⟩, b⟩, c⟩
    rw [this]
    exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  have QW : Q ⊆ withRails := fun z hz => ⟨hz.1.1, Ioo_subset_Icc_self hz.1.2⟩
  have m2 : (⟨-2, 1/2⟩ : ℂ) ∈ Q := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show |(-2 : ℝ)| < 4; norm_num
    · show (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1; norm_num
    · show (-2 : ℝ) < 0; norm_num
  have QT : ∀ z ∈ Q, k z ∉ T := fun z hz ⟨z', hz', e⟩ => by
    have := ki (trW hz') (QW hz) e
    have z0 : z'.re = 0 := hz'.2
    have zn : z.re < 0 := hz.2
    rw [this] at z0
    linarith
  obtain ⟨C, Cpre, Chalf, Cdisj, Cm, Cnear⟩ := sg.base
  set D : Set ℂ := pt ⁻¹' C ∪ k '' Q with hD
  have Dsub : D ⊆ H \ T := by
    rintro a (ha | ⟨z, hz, rfl⟩)
    · have aH : a ∈ H := by
        obtain ⟨b, hb, e⟩ := Chalf ha
        rw [← OnePoint.coe_injective e]; exact hb
      refine ⟨aH, fun ⟨z, hz, e⟩ => disjoint_left.1 Cdisj ha ⟨z, hz, ?_⟩⟩
      rw [← gk z (trW hz), e]
    · exact ⟨up z hz.1, QT z hz⟩
  have Dpre : IsPreconnected D := by
    have p1 : IsPreconnected (pt ⁻¹' C) := by
      have hC : C ⊆ range pt := fun c hc => by
        obtain ⟨b, -, e⟩ := Chalf hc
        exact ⟨b, e⟩
      refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.isPreconnected_image.1 ?_
      change IsPreconnected (pt '' (pt ⁻¹' C))
      rwa [image_preimage_eq_of_subset hC]
    have p2 : IsPreconnected (k '' Q) := Qconv.isPreconnected.image _ (kc.mono QW)
    refine p1.union (k ⟨-2, 1/2⟩) ?_ (mem_image_of_mem _ m2) p2
    change pt (k ⟨-2, 1/2⟩) ∈ C
    rw [gk _ (QW m2)]; exact Cm
  have Cnear' : ∀ᶠ a in 𝓝[H] (0 : ℂ), a ∈ D := by
    have e : 𝓝[half] (pt 0) = Filter.map pt (𝓝[H] (0 : ℂ)) :=
      ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.map_nhdsWithin_eq H 0).symm
    rw [e, eventually_map] at Cnear
    exact Cnear.mono fun a ha => Or.inl ha
  have NB : ∀ a : ℝ, (𝓝[H] (a : ℂ)).NeBot := fun a => by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε ε0 => ?_)
    refine ⟨a + (ε / 2 : ℝ) * I, ?_, ?_⟩
    · change 0 < ((a : ℂ) + (ε / 2 : ℝ) * I).im
      simpa using half_pos ε0
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, norm_I, mul_one,
        Real.norm_of_nonneg (half_pos ε0).le]
      linarith
  -- the half disc of the closed half plane at a point of the line off the crosscut
  have half_ball : ∀ a : ℂ, a ∉ T → ∃ ε > 0, ball a ε ∩ {z | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im ∧ z ∉ T} := fun a ha => by
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 Tc.isOpen_compl a ha
    exact ⟨ε, ε0, fun z hz => ⟨hz.2, hε hz.1⟩⟩
  have joinH : ∀ (a b c : ℂ) (ε : ℝ), a ∈ ball c ε ∩ {z | 0 ≤ z.im} → b ∈ ball c ε ∩ {z | 0 ≤ z.im} →
      ball c ε ∩ {z | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im ∧ z ∉ T} → JoinedIn {z | 0 ≤ z.im ∧ z ∉ T} a b := by
    intro a b c ε ha hb sub
    have cv : Convex ℝ (ball c ε ∩ {z : ℂ | 0 ≤ z.im}) :=
      (convex_ball _ _).inter ((convex_Ici (0 : ℝ)).linear_preimage Complex.imLm)
    exact ((cv.isPathConnected ⟨a, ha⟩).joinedIn a ha b hb).mono sub
  -- the rail goes beyond the far foot
  have ninj : InjOn n (Icc (-1) 0) := fun a ha b hb e => by
    have : k ⟨a, v⟩ = k ⟨b, v⟩ := by rw [kn a (ab4 a ha), kn b (ab4 b hb), e]
    exact congrArg Complex.re (ki (railW a (ab4 a ha)).1 (railW b (ab4 b hb)).1 this)
  have beyond : e₂ < n (-1) := by
    have z1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := by norm_num
    have z0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by norm_num
    by_contra hcon
    have lt : n (-1) < n 0 := by
      rw [n0]
      refine lt_of_le_of_ne (not_lt.1 hcon) fun e => ?_
      have := ninj z1 z0 (e.trans n0.symm)
      norm_num at this
    -- a point of the rail inside the crosscut
    have mid : max (n (-1)) e₁ < e₂ := max_lt (n0 ▸ lt) sg.lt
    obtain ⟨a, a1, a2⟩ := exists_between mid
    have a3 : n (-1) < a := lt_of_le_of_lt (le_max_left _ _) a1
    have a4 : e₁ < a := lt_of_le_of_lt (le_max_right _ _) a1
    obtain ⟨u, hu, nu⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) nc ⟨a3, n0.symm ▸ a2⟩
    have hu4 := ab4 u (Ioo_subset_Icc_self hu)
    have caT : ((s.sign * a : ℝ) : ℂ) ∉ T := notT a a4.ne' a2.ne
    have zeroT : (0 : ℂ) ∉ T := by
      have := notT 0 sg.pos.ne (sg.pos.trans sg.lt).ne
      simpa using this
    obtain ⟨ε₀, ε₀0, b0⟩ := half_ball 0 zeroT
    obtain ⟨ε₁, ε₁0, b1⟩ := half_ball _ caT
    haveI := NB 0
    haveI := NB (s.sign * a)
    -- a point near the tip
    have N0 : ∀ᶠ b in 𝓝[H] (0 : ℂ), b ∈ D ∧ b ∈ ball (0 : ℂ) ε₀ ∧ b ∈ H := by
      filter_upwards [Cnear', nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) ε₀0), self_mem_nhdsWithin] with b p q r
      exact ⟨p, q, r⟩
    obtain ⟨c0, c0D, c0b, c0H⟩ := N0.exists
    -- a point near the point of the rail
    have N1 : ∀ᶠ b in 𝓝[H] ((s.sign * a : ℝ) : ℂ), b ∈ D ∧ b ∈ ball ((s.sign * a : ℝ) : ℂ) ε₁ ∧ b ∈ H := by
      have hu0 : 0 < min (-u / 2) (1 / 2) := lt_min (by linarith [hu.2]) (by norm_num)
      have hu1 : |u| + min (-u / 2) (1 / 2) < 4 := by
        have : |u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        linarith [min_le_right (-u / 2) (1 / 2 : ℝ)]
      have R := rail_nhds kc ki up re (u := u) hv01 hu0 (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) hu1
      rw [kn u hu4, nu] at R
      filter_upwards [R, nhdsWithin_le_nhds (ball_mem_nhds _ ε₁0), self_mem_nhdsWithin] with b p q r
      refine ⟨Or.inr ?_, q, r⟩
      obtain ⟨z, zr, zd, rfl⟩ := p
      refine ⟨z, ⟨zr, ?_⟩, rfl⟩
      have h1 : |(z - ⟨u, v⟩ : ℂ).re| ≤ min (-u / 2) (1 / 2) := (abs_re_le_norm _).trans (dist_eq_norm z _ ▸ zd)
      rw [sub_re] at h1
      change |z.re - u| ≤ min (-u / 2) (1 / 2) at h1
      change z.re < 0
      have := (le_abs_self _).trans h1
      linarith [min_le_left (-u / 2) (1 / 2 : ℝ), hu.2]
    obtain ⟨c1, c1D, c1b, c1H⟩ := N1.exists
    -- the path from the tip to the point of the rail off the crosscut
    set U := connectedComponentIn (H \ T) c0 with hU
    have hHT : IsOpen (H \ T) := (isOpen_lt continuous_const continuous_im).sdiff Tc
    have DU : D ⊆ U := Dpre.subset_connectedComponentIn c0D Dsub
    have Uo : IsOpen U := hHT.connectedComponentIn
    have Uc : IsConnected U := isConnected_connectedComponentIn_iff.2 (Dsub c0D)
    have j1 : JoinedIn {z | 0 ≤ z.im ∧ z ∉ T} c0 c1 := by
      refine (((Uo.isConnected_iff_isPathConnected).1 Uc).joinedIn c0 (DU c0D) c1 (DU c1D)).mono fun z hz => ?_
      have := connectedComponentIn_subset _ _ hz
      exact ⟨le_of_lt this.1, this.2⟩
    have j0 : JoinedIn {z | 0 ≤ z.im ∧ z ∉ T} 0 c0 :=
      joinH 0 c0 0 ε₀ ⟨mem_ball_self ε₀0, by simp⟩ ⟨c0b, le_of_lt (show 0 < c0.im from c0H)⟩ b0
    have j2 : JoinedIn {z | 0 ≤ z.im ∧ z ∉ T} c1 ((s.sign * a : ℝ) : ℂ) :=
      joinH c1 _ _ ε₁ ⟨c1b, le_of_lt (show 0 < c1.im from c1H)⟩ ⟨mem_ball_self ε₁0, by simp⟩ b1
    obtain ⟨P, hP⟩ := (j0.trans j1).trans j2
    -- turn the side `s` to the positive half line
    set m : ℂ → ℂ := fun z => ⟨s.sign * z.re, z.im⟩ with hm
    have mc : Continuous m := by
      have : m = fun z => ((s.sign * z.re : ℝ) : ℂ) + (z.im : ℂ) * I := by
        funext z; apply Complex.ext <;> simp [hm]
      rw [this]; fun_prop
    have minj : ∀ z z', m z = m z' → z = z' := fun z z' e => by
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      have s0 : s.sign ≠ 0 := left_ne_zero_of_mul (hsg ▸ one_ne_zero)
      exact Complex.ext (mul_left_cancel₀ s0 e1) e2
    have mreal : ∀ b : ℝ, m ((s.sign * b : ℝ) : ℂ) = (b : ℂ) := fun b => by
      apply Complex.ext
      · show s.sign * ((s.sign * b : ℝ) : ℂ).re = (b : ℂ).re
        rw [ofReal_re, ofReal_re, ← mul_assoc, hsg, one_mul]
      · show ((s.sign * b : ℝ) : ℂ).im = (b : ℂ).im
        rw [ofReal_im, ofReal_im]
    have PF : ∀ t : ℝ, P.extend t ∈ {z : ℂ | 0 ≤ z.im ∧ z ∉ T} := fun t => by
      have : P.extend t ∈ range P := by rw [← P.extend_range]; exact mem_range_self t
      obtain ⟨t', e⟩ := this
      rw [← e]; exact hP t'
    obtain ⟨t1, ht1, t2, ht2, meet⟩ := half_cross_four (γ := m ∘ P.extend) (δ := m ∘ τ) (x := 0) (y := a) (z := e₁) (w := e₂)
      (mc.comp P.continuous_extend).continuousOn (mc.comp_continuousOn τc) (fun t _ => (PF t).1) (fun t ht => τup t ht)
      (by simp only [Function.comp, P.extend_zero]; simpa using mreal 0)
      (by simp only [Function.comp, P.extend_one]; exact mreal a)
      (by simp only [Function.comp]; rw [τ0]; exact mreal e₁)
      (by simp only [Function.comp]; rw [τ1]; exact mreal e₂) sg.pos a4 a2
    refine (PF t1).2 ?_
    rw [minj _ _ meet]
    exact ⟨_, τm t2 ht2, rfl⟩
  -- the conclusion
  filter_upwards [Ioo_mem_nhdsGT beyond] with r hr
  obtain ⟨u, hu, nu⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0) nc (show r ∈ Ioo (n 0) (n (-1)) by rwa [n0])
  have hu4 := ab4 u (Ioo_subset_Icc_self hu)
  have hu0 : 0 < min (-u / 2) (1 / 2) := lt_min (by linarith [hu.2]) (by norm_num)
  have hu1 : |u| + min (-u / 2) (1 / 2) < 4 := by
    have : |u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    linarith [min_le_right (-u / 2) (1 / 2 : ℝ)]
  have Rl := rail_nhds kc ki up re (u := u) hv01 hu0 (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) hu1
  rw [kn u hu4, nu] at Rl
  have e : 𝓝[half] (realPt (s.sign * r)) = Filter.map pt (𝓝[H] ((s.sign * r : ℝ) : ℂ)) :=
    ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.map_nhdsWithin_eq H _).symm
  rw [e, eventually_map]
  refine Rl.mono fun b hb => ?_
  obtain ⟨z, zr, zd, rfl⟩ := hb
  have zn : z.re < 0 := by
    have h1 : |(z - ⟨u, v⟩ : ℂ).re| ≤ min (-u / 2) (1 / 2) := (abs_re_le_norm _).trans (dist_eq_norm z _ ▸ zd)
    rw [sub_re] at h1
    change |z.re - u| ≤ min (-u / 2) (1 / 2) at h1
    have := (le_abs_self _).trans h1
    linarith [min_le_left (-u / 2) (1 / 2 : ℝ), hu.2]
  have zW : z ∈ withRails := ⟨zr.1, Ioo_subset_Icc_self zr.2⟩
  rw [gk z zW, sg.pic z zW]
  exact sg.front z zr zn

end IGBlueprint.Lib.N11_4.SideOn
