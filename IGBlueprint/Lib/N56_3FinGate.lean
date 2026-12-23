import IGBlueprint.Lib.N56_3FinPane
import IGBlueprint.Lib.N52_1FinFine

/-!
# Node 56.3, step 2: the contacts of a gate pair in the charts of either line

`rimGates`: step 2, `RimGates k`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin InteractingSLE InteractingSLE.Supp9B

/-- **Every finite part of the gate lines is seen in a window.** -/
theorem exists_rim_looks {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e)
    (hc : gateM g k e < k / 2 - 2) : ∃ Γ Δ : ℕ → HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law, ∀ s t,
      (g.first k h).gateArc s → (g.second k h).gateArc t →
        ∃ (j : ℕ) (τ σ : ℝ → ℝ≥0), ∃ s₁ > s, ∃ t₁ > t, Ride g.x (g.first k h) (Γ j h) τ s₁ ∧
          Ride g.y (g.second k h) (Δ j h) σ t₁ ∧ ((∃ s t, Γ j h s = Δ j h t) → ∃ s₀ t₀,
            RimPane e (gateM g k e) (realDim k (gateM g k e)) g.x g.y (Γ j h) (Δ j h) s₀ t₀) := by
  have hP := prob_steps hk hg.1.1
  obtain ⟨Γ', Δ', ζ, ξ, H⟩ := exists_orderedLines hk hg
  obtain ⟨V, op, hcov, hW⟩ := exists_rim_panes hk hg hc H
  have n₁ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.1) H.first
  have n₂ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.2) H.second
  choose Γ Δ hΓ using hW
  refine ⟨Γ, Δ, ?_⟩
  filter_upwards [ae_all_iff.2 hΓ, H.rides, n₁, n₂] with h h3 ⟨⟨τ, h4⟩, σ, h4'⟩ h5 h6
  intro s t ps pt'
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
  obtain ⟨g1, g2, g3, g4, g5⟩ := h3 j
  obtain ⟨-, q2⟩ := agree_upto (op j) g3 h5.reg.1 hS2 fun u hu => hj (Or.inl ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  obtain ⟨-, q4⟩ := agree_upto (op j) g4 h6.reg.1 hS2' fun u hu => hj (Or.inr ⟨u, ⟨bot_le, hu⟩, rfl⟩)
  obtain ⟨s₁, k1, k2⟩ := Rides.ride h4 ⟨ps.1, ps.2.1⟩ hS1 hS2 hS3 q2 h5.zero g1
  obtain ⟨t₁, k3, k4⟩ := Rides.ride h4' ⟨pt'.1, pt'.2.1⟩ hS1' hS2' hS3' q4 h6.zero g2
  exact ⟨j, τ, σ, s₁, k1, t₁, k3, k2, k4, g5⟩

theorem realDim_gate (k : ℝ) (e : Side) (g : GatePair) : realDim k (gateM g k e) = gateDim k e g := by
  unfold realDim gateDim oneSidedDimension gateM
  congr 2
  ring

theorem near_swap {C : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {δ : ℝ} (h : q ∈ Near (Prod.swap '' C) p.swap δ) : q.swap ∈ Near C p δ := by
  obtain ⟨⟨z, hz, rfl⟩, h1, h2⟩ := h
  exact ⟨by rw [Prod.swap_swap]; exact hz, h2, h1⟩

/-- **Step 2.** -/
theorem rimGates {k : ℝ} (hk : flowing k) : RimGates k := by
  intro e g hg hlt
  obtain ⟨Γ, Δ, hL⟩ := exists_rim_looks hk hg (gateM_lt hk hlt)
  have hxy : g.x ≠ g.y := hg.1.2.1
  rw [realDim_gate] at hL
  filter_upwards [hL] with h hL
  set f := g.first k h with hf
  set b := g.second k h with hb
  -- a gate contact in the range of a ride is a contact of the curves
  have conv : ∀ {Γ Δ : ℝ≥0 → ℂ} {τ σ : ℝ → ℝ≥0} {s₁ t₁ : ℝ}, Ride g.x f Γ τ s₁ → Ride g.y b Δ σ t₁ →
      ∀ q ∈ f.gateContacts b, q.1 ≤ s₁ → q.2 ≤ t₁ → Γ (τ q.1) = Δ (σ q.2) := fun R R' q hq h1 h2 => by
    rw [← R.pos _ ⟨hq.1.1.le, h1⟩, ← R'.pos _ ⟨hq.2.1.1.le, h2⟩]; exact hq.2.2
  -- behind an earlier contact
  have later : ∀ p ∈ f.gateContacts b, (∃ q ∈ f.gateContacts b, q.1 < p.1) →
      SeenLe (gateDim k e g) (f.gateContacts b) f.pos b.pos p ∧
        SeenLe (gateDim k e g) (b.gateContacts f) b.pos f.pos p.swap := fun p hp ⟨q, hq, hqp⟩ => by
    have a2 : b.gateArc (max p.2 q.2) := by
      rcases max_choice p.2 q.2 with h1 | h1 <;> rw [h1]
      exacts [hp.2.1, hq.2.1]
    obtain ⟨j, τ, σ, s₁, hs, t₁, ht, R, R', hD⟩ := hL p.1 _ hp.1 a2
    have ht' : p.2 < t₁ := (le_max_left _ _).trans_lt ht
    have h2 := conv R R' p hp hs.le ht'.le
    have h2' := conv R R' q hq (hqp.trans hs).le ((le_max_right _ _).trans ht.le)
    obtain ⟨s₀, t₀, hP⟩ := hD ⟨_, _, h2⟩
    have i1 : p.1 ∈ Icc 0 s₁ := ⟨hp.1.1.le, hs.le⟩
    have i2 : p.2 ∈ Icc 0 t₁ := ⟨hp.2.1.1.le, ht'.le⟩
    have h3 : s₀ < τ p.1 := (hP.first _ _ h2').1.trans_lt
      (R.mono ⟨hq.1.1.le, (hqp.trans hs).le⟩ i1 hqp)
    have h4 : t₀ < σ p.2 := lt_of_le_of_ne (hP.first _ _ h2).2 fun e => by
      rw [← e, ← hP.meet] at h2
      exact h3.ne' (R.proper.2.1 h2)
    have u1 : ∀ s ∈ Ioc 0 s₀, 0 < (Γ j h s).im := fun s hs' => R.upΓ hs'.1
      (hs'.2.trans (h3.le.trans (R.mono.monotoneOn i1 ⟨R.pos₁.le, le_rfl⟩ hs.le)))
    have u2 : ∀ s ∈ Ioc 0 t₀, 0 < (Δ j h s).im := fun s hs' => R'.upΓ hs'.1
      (hs'.2.trans (h4.le.trans (R'.mono.monotoneOn i2 ⟨R'.pos₁.le, le_rfl⟩ ht'.le)))
    exact ⟨ride_le R R' (hP.one u1 u2) ⟨hp.1.1, hs⟩ ⟨hp.2.1.1, ht'⟩ h3 h4,
      ride_le (p := p.swap) R' R (hP.two u1 u2) ⟨hp.2.1.1, ht'⟩ ⟨hp.1.1, hs⟩ h4 h3⟩
  -- near the first contact
  have early : ∀ p ∈ f.gateContacts b, (∀ q ∈ f.gateContacts b, p.1 ≤ q.1) → ∀ D < gateDim k e g, ∀ δ > 0,
      (∃ p' ∈ Near (f.gateContacts b) p δ, SeenGe D (f.gateContacts b) f.pos b.pos p') ∧
        ∃ p' ∈ Near (b.gateContacts f) p.swap δ, SeenGe D (b.gateContacts f) b.pos f.pos p' := fun p hp hmin D hDlt δ hδ => by
    obtain ⟨j, τ, σ, s₁, hs, t₁, ht, R, R', hD⟩ := hL p.1 p.2 hp.1 hp.2.1
    have h2 := conv R R' p hp hs.le ht.le
    obtain ⟨s₀, t₀, hP⟩ := hD ⟨_, _, h2⟩
    obtain ⟨h3, h4⟩ := hP.first _ _ h2
    have i1 : p.1 ∈ Icc 0 s₁ := ⟨hp.1.1.le, hs.le⟩
    have i2 : p.2 ∈ Icc 0 t₁ := ⟨hp.2.1.1.le, ht.le⟩
    have j1 : s₁ ∈ Icc 0 s₁ := ⟨R.pos₁.le, le_rfl⟩
    have j2 : t₁ ∈ Icc 0 t₁ := ⟨R'.pos₁.le, le_rfl⟩
    obtain ⟨-, -, u, hu, v, hv, eu, ev, huv⟩ := R.contact R' hxy (h3.trans (R.mono.monotoneOn i1 j1 hs.le))
      (h4.trans (R'.mono.monotoneOn i2 j2 ht.le)) hP.meet
    have e1 : u = p.1 := le_antisymm ((R.mono.le_iff_le ⟨hu.1.le, hu.2⟩ i1).1 (eu ▸ h3)) (hmin _ huv)
    subst e1
    have e2 : t₀ = σ p.2 := R'.proper.2.1 (by rw [← hP.meet, ← eu, h2])
    have u1 : ∀ s ∈ Ioc 0 s₀, 0 < (Γ j h s).im := fun s hs' => R.upΓ hs'.1
      (hs'.2.trans (h3.trans (R.mono.monotoneOn i1 j1 hs.le)))
    have u2 : ∀ s ∈ Ioc 0 t₀, 0 < (Δ j h s).im := fun s hs' => R'.upΓ hs'.1
      (hs'.2.trans (h4.trans (R'.mono.monotoneOn i2 j2 ht.le)))
    exact ⟨ride_ge R R' (hP.one u1 u2) ⟨hp.1.1, hs⟩ ⟨hp.2.1.1, ht⟩ eu.symm e2 hDlt hδ,
      ride_ge (p := p.swap) R' R (hP.two u1 u2) ⟨hp.2.1.1, ht⟩ ⟨hp.1.1, hs⟩ e2 eu.symm hDlt hδ⟩
  refine ⟨fun p hp hq => (later p hp hq).1, fun p hp hq => ?_, fun p hp hmin D hD δ hδ => (early p hp hmin D hD δ hδ).1,
    fun p hp hmin D hD δ hδ => ?_⟩
  · rw [swap_contacts]; exact (later p hp hq).2
  · obtain ⟨p', hp', h1⟩ := (early p hp hmin D hD δ hδ).2
    rw [← swap_contacts] at hp' h1
    exact ⟨p'.swap, near_swap hp', by rw [Prod.swap_swap]; exact h1⟩

end IGBlueprint.Lib.N56_3Fin
