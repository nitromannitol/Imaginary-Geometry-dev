import IGBlueprint.Lib.N67_1FinSam

/-!
# Node 67.1: the turn at a common landing, same sides

`same_turn`: two walks land together, up to the exchange, both on the side `σ` of their roots. Then the angles differ by the exchange only (`n = 0`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh LocalRead)
open IGBlueprint.Lib.N33_1Fin (exchange_pt)
open QuantumZipper (Hbar)

variable {A B S S' : Curve} {a b t v y r r' ρ k : ℝ} {σ : Side} {gA gB : HField} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ}

theorem opp_ray {x : ℝ} : x ∈ σ.opp.ray ↔ σ.sign * x < 0 := by
  cases σ
  · show (0 : ℝ) < 1 * x ↔ -1 * x < 0
    constructor <;> intro h <;> linarith
  · show (0 : ℝ) < -1 * x ↔ 1 * x < 0
    constructor <;> intro h <;> linarith

/-- The image of a piece in the half-plane does not reach infinity. -/
theorem image_fin (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h : A.part a t = (B.part b v).map exchange) (hop : ∀ s ∈ Ioo a t, A.run s ∈ half) (hy : A.run t = realPt y) (hy0 : y ≠ 0) :
    B.run v = realPt (-y⁻¹) ∧ (∀ s ∈ Ioc a t, A.run s ≠ pole) ∧ ∀ s ∈ Ioc b v, B.run s ≠ pole := by
  obtain ⟨-, h2, -, h4⟩ := arc_ex hA hB ha hat ht hb hbv hv h
  have h5 : B.run v = realPt (-y⁻¹) := by
    have h6 := congrArg exchange h2
    rw [N3_2.exchange_exchange, hy] at h6
    rw [← h6]; show exchange (pt y) = pt _
    rw [exchange_pt (Complex.ofReal_ne_zero.2 hy0)]; push_cast; rfl
  refine ⟨h5, fun s hs => ?_, fun s hs => ?_⟩
  · rcases hs.2.eq_or_lt with e | e
    · rw [e, hy]; exact OnePoint.coe_ne_infty _
    · exact (half_ne (hop s ⟨hs.1, e⟩)).1
  · rcases hs.2.eq_or_lt with e | e
    · rw [e, h5]; exact OnePoint.coe_ne_infty _
    · obtain ⟨s₁, h6, h7⟩ := h4 s ⟨hs.1, e⟩
      intro h8
      rw [h8] at h7
      refine (half_ne (hop s₁ h6)).2 ?_
      rw [h7, ← N33_1Fin.exchange_zero, N3_2.exchange_exchange]

/-- **The same sides.** -/
theorem same_turn (hk : chi k ≠ 0) (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (ha : a ∈ Ico (0 : ℝ) t) (hb : b ∈ Ico (0 : ℝ) v)
    (h : A.part a t = (B.part b v).map exchange) (hop : ∀ s ∈ Ioo a t, A.run s ∈ half) (hy : A.run t = realPt y) (hρ : 0 < ρ) (hyρ : ρ < |y|)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ exchange (pt z) ∉ S'.trace ∧ exchange (pt z) ∉ B.run '' Icc 0 b)
    (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r) ∧ 0 < σ.sign * (-w⁻¹ - r')) (tA : Tip r σ (seen S A t) y fA θA)
    (cA : ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k gA r σ S A a t u fA θA h η Φ ϕ Z Y) (tB : Tip r' σ (seen S' B v) (-y⁻¹) fB θB)
    (cB : ∀ t₀ < v, ∃ u ∈ Ioo b v, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k gB r' σ S' B b v u fB θB h η Φ ϕ Z Y) {n : ℤ}
    (hg : gA = shift (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi k) gB) (2 * π * n * chi k)) : n = 0 := by
  have hy0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hyρ; linarith
  obtain ⟨-, hpA, hpB⟩ := image_fin hA hB ha.1 ha.2 ht hb.1 hb.2 hv h hop hy hy0
  obtain ⟨-, -, harc, -⟩ := arc_ex hA hB ha.1 ha.2 ht hb.1 hb.2 hv h
  have hx : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  obtain ⟨P, hP⟩ := exists_cross tA tB hρ hyρ hx (fun z hz => seen_ex ha.1 ha.2.le ht hb.1 hb.2.le hv h (ball_ne hyρ hz) (hfar z hz)) fun w hw => (hside w hw).2
  have hUo : IsOpen (zone fA y ρ) := zone_open tA.plate
  have h0U : (0 : ℂ) ∈ zone fA y ρ := zone_zero (by rw [tA.tip]; exact hx)
  -- a small disc at the tip
  obtain ⟨δ₁, hδ₁, hb₁⟩ : ∃ δ₁ > 0, ∀ z ∈ ball (0 : ℂ) δ₁, z ∈ zone fA y ρ ∧ 0 < (deriv P z).re := by
    refine Metric.eventually_nhds_iff_ball.1 ((hUo.eventually_mem h0U).and ?_)
    have h2 : ContinuousAt (fun z => (deriv P z).re) 0 :=
      Complex.continuous_re.continuousAt.comp ((hP.diff.deriv hUo).continuousOn.continuousAt (hUo.mem_nhds h0U))
    exact h2.eventually (lt_mem_nhds (Complex.lt_def.1 hP.pos).1)
  have L : Link fA fB (ball 0 δ₁) P := hP.link hUo (fun z hz => (hb₁ z hz).1) fun z hz => (hb₁ z hz).2
  have h00 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ₁ := by rw [Complex.ofReal_zero]; exact mem_ball_self hδ₁
  obtain ⟨m, δ₂, hδ₂, hb₂, -, hlim⟩ := lift_const isOpen_ball L.diff L.real (link_lift hy0 tA.plate tB.plate isOpen_ball L) h00
  have hb₃ : ∀ x : ℝ, |x| < δ₂ → (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ₂ := fun x hx => by rw [ball_real, sub_zero]; exact hx
  -- a free point
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = σ.sign * (δ₂ / 2) := ⟨_, rfl⟩
  have hwσ : w ∈ σ.ray := hw ▸ ray_of σ (by positivity)
  have hw2 : |w| < δ₂ := by rw [hw, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul, abs_of_pos (by positivity)]; linarith
  have := neBot_real w
  have hm : (m : ℝ) * (2 * π) = 0 := tendsto_nhds_unique (hlim w (hb₃ w hw2))
    (cross_flat tA tB hyρ hUo hP (fun z hz hz' => zone_up hz hz') hwσ (hb₁ _ (hb₂ (hb₃ w hw2))).1)
  -- a point on the bank side
  obtain ⟨x, hx1, hx2, s, hs, hxs⟩ := bank_point ha.2.le ha.1 ht hy tA (fun z hz => (hfar z hz).1) (fun w hw => (hside w hw).1) hδ₂
    fun x hx => zone_up (hb₁ _ (hb₂ (hb₃ x hx))).1 (real_mem x)
  have hxU := hb₂ (hb₃ x hx2)
  obtain ⟨s', hs', hss⟩ := harc s hs
  obtain ⟨e1, e2⟩ := L.eq _ hxU (real_mem x)
  have hPx := real_of (L.real x hxU).1
  have hxs' : pt (fB ((P x).re : ℝ)) = B.run s' := by
    rw [← hPx, e2, ← exchange_pt e1, hxs, hss, N3_2.exchange_exchange]
  have hneg : σ.sign * (P x).re < 0 := by
    have h1 := N59_2Fin.strictMono_re (G := P) (p := 0) (r := δ₁) ⟨by rw [Complex.ofReal_zero]; exact L.diff, fun x hx => (L.real x (by rwa [Complex.ofReal_zero] at hx)).1⟩
      fun z hz => (hb₁ z (by rwa [Complex.ofReal_zero] at hz)).2
    have h2 : ∀ {x : ℝ}, (x : ℂ) ∈ ball (0 : ℂ) δ₁ → x ∈ Ioo (0 - δ₁) (0 + δ₁) := fun {x} hx => by
      rw [← Complex.ofReal_zero, ball_real, sub_zero, abs_lt] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : (P ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hP.zero, Complex.zero_re]
    cases σ <;> simp only [Side.sign] at hx1 ⊢
    · have h4 := h1 (h2 h00) (h2 hxU) (show (0 : ℝ) < x by linarith)
      simp only [h3] at h4; linarith
    · have h4 := h1 (h2 hxU) (h2 h00) (show x < (0 : ℝ) by linarith)
      simp only [h3] at h4; linarith
  -- the heights
  obtain ⟨u, hu, hsu, _, _, _, _, _, _, C₁⟩ := cA s hs.2
  obtain ⟨u', hu', hsu', _, _, _, _, _, _, C₂⟩ := cB s' hs'.2
  obtain ⟨ε₁, hε₁, R₁⟩ := read_side C₁ tA.plate hA ha.1 ht hpA hu.2.le ⟨hs.1, hsu⟩ (opp_ray.2 hx1) hxs
  obtain ⟨ε₂, hε₂, R₂⟩ := read_side C₂ tB.plate hB hb.1 hv hpB hu'.2.le ⟨hs'.1, hsu'⟩ (opp_ray.2 hneg) hxs'
  have := neBot_real x
  have h5 := tendsto_nhds_unique (hlim x (hb₃ x hx2)) (link_read hy0 tA.plate tB.plate isOpen_ball L hk hg hxU hε₁ hε₂ R₁ R₂)
  rw [hm] at h5
  have h6 : (n : ℝ) = 0 := by
    rcases mul_eq_zero.1 h5.symm with h7 | h7
    · exact absurd h7 (by positivity)
    · exact h7
  exact_mod_cast h6

end IGBlueprint.Lib.N67_1Fin
