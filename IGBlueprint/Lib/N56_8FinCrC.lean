import IGBlueprint.Lib.N56_8FinCrB
import IGBlueprint.Lib.N52_1FinFine
import IGBlueprint.Lib.N27_5FinGateB

/-!
# Node 56.8: the dimension of the contacts of a gate pair, in both orders

`GateDim`: the contacts of the gate lines have at most the dimension `contactDimension k |height|`, and at least this one before
any two times after a contact. `ae_gateDim`: it holds for every valid pair in the range of the rule of 27.5.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin
open InteractingSLE InteractingSLE.Supp9B

/-- The dimension of the contacts of two gate lines. -/
structure GateDim (k : ℝ) (g : GatePair) (h : HField) : Prop where
  up : dimH {z | ∃ q ∈ (g.first k h).gateContacts (g.second k h), (g.first k h).pos q.1 = z} ≤
    ENNReal.ofReal (contactDimension k |g.height k|)
  low : ∀ p ∈ (g.first k h).gateContacts (g.second k h), ∀ u > p.1, ∀ v > p.2,
    ENNReal.ofReal (contactDimension k |g.height k|) ≤
      dimH {z | ∃ q ∈ (g.first k h).gateContacts (g.second k h), q.1 < u ∧ q.2 < v ∧ (g.first k h).pos q.1 = z}

/-- The number of the first contact. -/
def mw (k δ : ℝ) : ℝ := ExtMillerWu.dI k (|δ| * chi k / lam k - 2)

theorem ref_free {b : Steps} {k θ₁ θ₂ x₂ x₁ : ℝ} (hx : x₂ < x₁) :
    FreeAt (refSteps b k θ₁ θ₂ x₂ x₁) k x₂ θ₂ ∧ FreeAt (refSteps b k θ₁ θ₂ x₂ x₁) k x₁ θ₁ := by
  refine ⟨⟨(x₁ - x₂) / 2, by linarith, fun u hu h0 => ?_⟩, ⟨(x₁ - x₂) / 2, by linarith, fun u hu h0 => ?_⟩⟩
  · rw [ref_value (by intro h; exact h0 (by linarith)) (by intro h; linarith [hu.2])]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | (exfalso; linarith [hu.1, hu.2])
  · rw [ref_value (by intro h; linarith [hu.1]) (by intro h; exact h0 (by linarith))]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | (exfalso; linarith [hu.1, hu.2])

/-- What a window says about two lines. -/
def Look (V : Set ℂ) (d : ℝ) (Γ' Δ' Γ Δ : ℝ≥0 → ℂ) (ζ ξ ζ' ξ' : ℝ≥0∞) : Prop :=
  RLC.StoppedAgree V Γ' ζ Γ ζ' ∧ RLC.StoppedAgree V Δ' ξ Δ ξ' ∧
    ((∃ s t : ℝ≥0, (s : ℝ≥0∞) < ζ' ∧ (t : ℝ≥0∞) < ξ' ∧ Γ s = Δ t) → IsProperCurve Γ ∧ IsProperCurve Δ ∧ ∃ s₀ t₀, Dims Γ Δ s₀ t₀ d)

theorem Look.symm {V : Set ℂ} {d : ℝ} {Γ' Δ' Γ Δ : ℝ≥0 → ℂ} {ζ ξ ζ' ξ' : ℝ≥0∞} (h : Look V d Γ' Δ' Γ Δ ζ ξ ζ' ξ') :
    Look V d Δ' Γ' Δ Γ ξ ζ ξ' ζ' := by
  refine ⟨h.2.1, h.1, fun ⟨s, t, h1, h2, h3⟩ => ?_⟩
  obtain ⟨p, q, s₀, t₀, h4⟩ := h.2.2 ⟨t, s, h2, h1, h3.symm⟩
  exact ⟨q, p, t₀, s₀, h4.symm⟩

theorem ref_looks {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {x₂ x₁ θ₂ θ₁ : ℝ} (hx : x₂ < x₁) (hθ : θ₁ ≠ θ₂) (hπ : θ₁ - θ₂ < Real.pi)
    (hc : |θ₁ - θ₂| * chi k / lam k - 2 < k / 2 - 2) (f2 : FreeAt b k x₂ θ₂) (f1 : FreeAt b k x₁ θ₁)
    {F₂ F₁ : HField → ℝ≥0 → ℂ} {U₂ U₁ : HField → ℝ≥0∞} (hF₂ : IsFlowLine k b.value b.changes x₂ θ₂ b.law id F₂ U₂)
    (hF₁ : IsFlowLine k b.value b.changes x₁ θ₁ b.law id F₁ U₁) :
    ∃ ε > 0, ∀ j : ℕ, ∃ (η₂ η₁ : HField → ℝ≥0 → ℂ) (ζ₂ ζ₁ : HField → ℝ≥0∞), ∀ᵐ h ∂b.law,
      Look (N27_4Fin.win ε x₂ x₁ j) (mw k (θ₁ - θ₂)) (F₂ h) (F₁ h) (η₂ h) (η₁ h) (U₂ h) (U₁ h) (ζ₂ h) (ζ₁ h) := by
  obtain ⟨ε, hε, hW⟩ := exists_ref_worlds hk hb hx f2 f1
  refine ⟨ε, hε, fun j => ?_⟩
  obtain ⟨Q, T, hQ, -, hbQ, hT, hgff, hag⟩ := hW j
  have hv : (refSteps b k θ₁ θ₂ x₂ x₁).valid := ref_valid
  obtain ⟨r2, r1⟩ := ref_free (b := b) (k := k) (θ₁ := θ₁) (θ₂ := θ₂) hx
  have w₂ := ready_of_free hk.1 hv r2
  have w₁ := ready_of_free hk.1 hv r1
  obtain ⟨η₂, ζ₂, h₂⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₂) (θ := θ₂) hgff
  obtain ⟨η₁, ζ₁, h₁⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₁) (θ := θ₁) hgff
  have hl2 : ∀ y < x₂, (refSteps b k θ₁ θ₂ x₂ x₁).value y = -lam k - θ₂ * chi k := fun y hy => by
    rw [ref_value hy.ne (hy.trans hx).ne, ite_eq_left hy]
  have hl1 : ∀ y > x₁, (refSteps b k θ₁ θ₂ x₂ x₁).value y = lam k - θ₁ * chi k := fun y hy => by
    have hy' : x₁ < y := hy
    rw [ref_value (hx.trans hy').ne' hy'.ne', ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
  refine ⟨η₂, η₁, ζ₂, ζ₁, ?_⟩
  filter_upwards [hag _ _ _ _ _ _ hF₂ h₂, hag _ _ _ _ _ _ hF₁ h₁,
    hbQ.ae_le (ae_dims' hk hv hx hθ hπ hc hl2 hl1 w₂ w₁ hgff h₁ h₂)] with h b2 b1 h3
  refine ⟨b2, b1, fun ⟨s, t, hs, ht, hst⟩ => ?_⟩
  obtain ⟨p1, p2, s₀, t₀, h4⟩ := h3 ⟨t, s, ht, hs, hst.symm⟩
  exact ⟨p2, p1, t₀, s₀, h4.symm⟩

/-- **The windows of a valid gate pair.** -/
theorem gate_looks {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.valid k) (hs : 0 < e.sign * (g.y - g.x))
    (h0 : g.height k ≠ 0) (h1 : -Real.pi * chi k < e.sign * g.height k) (h2 : |g.height k| < 2 * lp k)
    {Γ' Δ' : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞}
    (hF : IsFlowLine k g.steps.value g.steps.changes g.x g.α g.steps.law id Γ' ζ)
    (hG : IsFlowLine k g.steps.value g.steps.changes g.y g.β g.steps.law id Δ' ξ) :
    ∃ V : ℕ → Set ℂ, (∀ j, IsOpen (V j)) ∧
      (∀ S : Set ℂ, IsCompact S → S ⊆ IGBlueprint.H ∪ {(g.x : ℂ), (g.y : ℂ)} → ∃ j, S ⊆ V j) ∧
      ∀ j, ∃ (Γ Δ : HField → ℝ≥0 → ℂ) (ζ' ξ' : HField → ℝ≥0∞), ∀ᵐ h ∂g.steps.law,
        Look (V j) (mw k (g.α - g.β)) (Γ' h) (Δ' h) (Γ h) (Δ h) (ζ h) (ξ h) (ζ' h) (ξ' h) := by
  have hP := prob_steps hk hg.1
  obtain ⟨hv, -, fa, fb⟩ := hg
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  unfold GatePair.height at h0 h1 h2
  have hne : g.α ≠ g.β := fun h => h0 (by rw [h]; ring)
  have hc : |g.α - g.β| * chi k / lam k - 2 < k / 2 - 2 := by
    rw [abs_mul, abs_of_pos hχ, show 2 * lp k = k / 2 * lam k by linarith [lp_range hk, range_lam hk], ← div_lt_iff₀ hl] at h2
    linarith
  cases e
  · have hx : g.y < g.x := by rw [sign_left'] at hs; linarith
    have hπ : g.α - g.β < Real.pi := by
      rw [sign_left'] at h1
      by_contra h; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) hχ.le]
    obtain ⟨ε, hε, hW⟩ := ref_looks hk hv hx hne hπ hc fb fa hG hF
    refine ⟨N27_4Fin.win ε g.y g.x, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS (by rwa [pair_comm] at h1), fun j => ?_⟩
    obtain ⟨η₂, η₁, ζ₂, ζ₁, hae⟩ := hW j
    exact ⟨η₁, η₂, ζ₁, ζ₂, hae.mono fun h h1 => h1.symm⟩
  · have hx : g.x < g.y := by rw [sign_right'] at hs; linarith
    have hπ : g.β - g.α < Real.pi := by
      rw [sign_right'] at h1
      by_contra h; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) hχ.le]
    rw [abs_sub_comm] at hc
    obtain ⟨ε, hε, hW⟩ := ref_looks hk hv hx hne.symm hπ hc fa fb hF hG
    have e : mw k (g.α - g.β) = mw k (g.β - g.α) := by unfold mw; rw [abs_sub_comm]
    rw [e]
    refine ⟨N27_4Fin.win ε g.x g.y, win_open _ _ _, fun S hS h1 => win_covers hε _ _ hS h1, fun j => ?_⟩
    obtain ⟨η₂, η₁, ζ₂, ζ₁, hae⟩ := hW j
    exact ⟨η₂, η₁, ζ₂, ζ₁, hae⟩

theorem mw_dim (k : ℝ) (hk : flowing k) (g : GatePair) : mw k (g.α - g.β) = contactDimension k |g.height k| := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  unfold mw ExtMillerWu.dI contactDimension GatePair.height
  rw [abs_mul, abs_of_pos hχ]
  simp only
  congr 2
  ring

/-- **Every contact of the gate lines is seen in a window.** -/
theorem contact_looks {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.valid k) (hs : 0 < e.sign * (g.y - g.x))
    (h0 : g.height k ≠ 0) (h1 : -Real.pi * chi k < e.sign * g.height k) (h2 : |g.height k| < 2 * lp k) :
    ∃ Γ Δ : ℕ → HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      ∃ (j : ℕ) (τ ϱ : ℝ → ℝ≥0), ∃ s₁ > p.1, ∃ t₁ > p.2, Ride g.x (g.first k h) (Γ j h) τ s₁ ∧
        Ride g.y (g.second k h) (Δ j h) ϱ t₁ ∧ ∃ s₀ t₀, Dims (Γ j h) (Δ j h) s₀ t₀ (contactDimension k |g.height k|) := by
  have hP := prob_steps hk hg.1
  have hgff := gff_law hg.1
  obtain ⟨Γ', ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hg.1 (x := g.x) (θ := g.α) hgff
  obtain ⟨Δ', ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hg.1 (x := g.y) (θ := g.β) hgff
  have ra := ready_of_free hk.1 hg.1 hg.2.2.1
  have rb := ready_of_free hk.1 hg.1 hg.2.2.2
  obtain ⟨V, op, hcov, hW⟩ := gate_looks hk hg hs h0 h1 h2 hF hG
  rw [mw_dim k hk] at hW
  choose Γ Δ ζ' ξ' hΓ using hW
  refine ⟨Γ, Δ, ?_⟩
  filter_upwards [ae_all_iff.2 hΓ, line_facts hk hg.1 ra hF, line_facts hk hg.1 rb hG, ae_nice hk hg.1 hgff ra hF,
    ae_nice hk hg.1 hgff rb hG] with h h3 ⟨⟨τ, h4⟩, _, _⟩ ⟨⟨ϱ, h4'⟩, _, _⟩ h5 h6 p hp
  obtain ⟨ps, pt', he⟩ := hp
  obtain ⟨S, hS1, hS2, hS3⟩ := Rides.arc_up h4 ps
  obtain ⟨S', hS1', hS2', hS3'⟩ := Rides.arc_up h4' pt'
  have c1 : ContinuousOn (Γ' h) (Icc 0 S) := h5.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2.le
  have c2 : ContinuousOn (Δ' h) (Icc 0 S') := h6.reg.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hS2'.le
  obtain ⟨j, hj⟩ := hcov _ ((isCompact_Icc.image_of_continuousOn c1).union (isCompact_Icc.image_of_continuousOn c2)) (by
    rintro z (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h5.zero]; exact Or.inr (Or.inl rfl)
      · exact Or.inl (hS3 u ⟨h0, hu.2⟩)
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0, h6.zero]; exact Or.inr (Or.inr rfl)
      · exact Or.inl (hS3' u ⟨h0, hu.2⟩))
  obtain ⟨g3, g4, g5⟩ := h3 j
  obtain ⟨q1, q2⟩ := agree_upto (op j) g3 h5.reg.1 hS2 fun u hu => hj (Or.inl ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  obtain ⟨q3, q4⟩ := agree_upto (op j) g4 h6.reg.1 hS2' fun u hu => hj (Or.inr ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  have i1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨ps.1.le, ps.2.1⟩
  have i2 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨pt'.1.le, pt'.2.1⟩
  have he' : Γ j h (τ p.1) = Δ j h (ϱ p.2) := by
    rw [← q2 _ (le_of_lt hS1), ← q4 _ (le_of_lt hS1')]
    exact (h4.pos _ i1).symm.trans (he.trans (h4'.pos _ i2))
  obtain ⟨g1, g2, hD⟩ := g5 ⟨_, _, (ENNReal.coe_lt_coe.2 hS1).trans q1, (ENNReal.coe_lt_coe.2 hS1').trans q3, he'⟩
  obtain ⟨s₁, k1, k2⟩ := Rides.ride h4 ⟨ps.1, ps.2.1⟩ hS1 hS2 hS3 q2 h5.zero g1
  obtain ⟨t₁, k3, k4⟩ := Rides.ride h4' ⟨pt'.1, pt'.2.1⟩ hS1' hS2' hS3' q4 h6.zero g2
  exact ⟨j, τ, ϱ, s₁, k1, t₁, k3, k2, k4, hD⟩

/-- **The contacts of a valid gate pair.** -/
theorem ae_gateDim {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.valid k) (hs : 0 < e.sign * (g.y - g.x))
    (h0 : g.height k ≠ 0) (h1 : -Real.pi * chi k < e.sign * g.height k) (h2 : |g.height k| < 2 * lp k) :
    ∀ᵐ h ∂g.steps.law, GateDim k g h := by
  obtain ⟨Γ, Δ, hL⟩ := contact_looks hk hg hs h0 h1 h2
  have hxy : g.x ≠ g.y := hg.2.1
  filter_upwards [hL] with h hL
  set f := g.first k h with hf
  set b := g.second k h with hb
  set d := contactDimension k |g.height k| with hd
  have conv : ∀ {Γ Δ : ℝ≥0 → ℂ} {τ ϱ : ℝ → ℝ≥0} {s₁ t₁ : ℝ}, Ride g.x f Γ τ s₁ → Ride g.y b Δ ϱ t₁ →
      ∀ q ∈ f.gateContacts b, q.1 ≤ s₁ → q.2 ≤ t₁ → Γ (τ q.1) = Δ (ϱ q.2) := fun R R' q hq h1 h2 => by
    rw [← R.pos _ ⟨hq.1.1.le, h1⟩, ← R'.pos _ ⟨hq.2.1.1.le, h2⟩]; exact hq.2.2
  refine ⟨?_, fun p hp u hu v hv => ?_⟩
  · have h1 : {z | ∃ q ∈ f.gateContacts b, f.pos q.1 = z} ⊆
        ⋃ j ∈ {j | dimH {z | ∃ s t, Γ j h s = z ∧ Δ j h t = z} ≤ ENNReal.ofReal d}, {z | ∃ s t, Γ j h s = z ∧ Δ j h t = z} := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨j, τ, ϱ, s₁, hs, t₁, ht, R, R', s₀, t₀, hD⟩ := hL q hq
      have h2 := conv R R' q hq hs.le ht.le
      refine mem_iUnion₂.2 ⟨j, hD.up, τ q.1, ϱ q.2, (R.pos _ ⟨hq.1.1.le, hs.le⟩).symm, ?_⟩
      rw [← h2]; exact (R.pos _ ⟨hq.1.1.le, hs.le⟩).symm
    refine (dimH_mono h1).trans ?_
    rw [dimH_bUnion (to_countable _)]
    exact iSup₂_le fun j hj => hj
  · obtain ⟨j, τ, ϱ, s₁, hs, t₁, ht, R, R', s₀, t₀, hD⟩ := hL p hp
    obtain ⟨h3, h4⟩ := hD.first _ _ (conv R R' p hp hs.le ht.le)
    have near : ∀ {x : ℝ} {f : Passage} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0} {s₁ w u : ℝ} {s₀ : ℝ≥0}, Ride x f Γ τ s₁ → 0 ≤ w →
        w < s₁ → w < u → s₀ ≤ τ w → ∃ ε > 0, s₀ + ε ≤ τ s₁ ∧ ∀ r ∈ Icc 0 s₁, τ r < s₀ + ε → r < u :=
        fun {x f Γ τ s₁ w u s₀} R h0 hw hu h6 => by
      set m := min u s₁ with hm
      have hwm : w < m := lt_min hu hw
      have hmi : m ∈ Icc 0 s₁ := ⟨h0.trans hwm.le, min_le_right _ _⟩
      have h5 : s₀ < τ m := h6.trans_lt (R.mono ⟨h0, hw.le⟩ hmi hwm)
      refine ⟨τ m - s₀, tsub_pos_of_lt h5, ?_, fun r hr h7 => ?_⟩
      · rw [add_tsub_cancel_of_le h5.le]; exact R.mono.monotoneOn hmi ⟨R.pos₁.le, le_rfl⟩ hmi.2
      · rw [add_tsub_cancel_of_le h5.le] at h7
        exact ((R.mono.lt_iff_lt hr hmi).1 h7).trans_le (min_le_left _ _)
    obtain ⟨ε₁, hε₁, k1, k2⟩ := near R hp.1.1.le hs hu h3
    obtain ⟨ε₂, hε₂, k3, k4⟩ := near R' hp.2.1.1.le ht hv h4
    refine (hD.low (min ε₁ ε₂) (lt_min hε₁ hε₂)).trans (dimH_mono ?_)
    rintro z ⟨s, t, l1, l2, l3, l4⟩
    have l1' : s < s₀ + ε₁ := l1.trans_le (add_le_add_right (min_le_left _ _) _)
    have l2' : t < t₀ + ε₂ := l2.trans_le (add_le_add_right (min_le_right _ _) _)
    obtain ⟨-, -, u', hu', v', hv', eu', ev', huv'⟩ := R.contact R' hxy (l1'.le.trans k1) (l2'.le.trans k3) (l3.trans l4.symm)
    refine ⟨(u', v'), huv', k2 u' ⟨hu'.1.le, hu'.2⟩ (by rw [eu']; exact l1'), k4 v' ⟨hv'.1.le, hv'.2⟩ (by rw [ev']; exact l2'), ?_⟩
    rw [R.pos u' ⟨hu'.1.le, hu'.2⟩, eu', l3]

end IGBlueprint.Lib.N56_8Fin
