import IGBlueprint.Lib.N52_1FinPane
import IGBlueprint.Lib.N52_1FinBlind

/-!
# Node 52.1: gate passages followed by curves of a window

`Ride`: a passage follows a proper curve up to a time. `Ride.first`: the first contact of the curves is a gate contact.
`blind_ride`: a contact which is not the first one is blind.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin InteractingSLE InteractingSLE.Supp9B
open QuantumZipper (Hbar)

/-- The passage `f` follows the curve `Γ` from `x` up to the time `s₁`. -/
structure Ride (x : ℝ) (f : Passage) (Γ : ℝ≥0 → ℂ) (τ : ℝ → ℝ≥0) (s₁ : ℝ) : Prop where
  pos₁ : 0 < s₁
  lt₁ : s₁ < 1
  mono : StrictMonoOn τ (Icc 0 s₁)
  cont : ContinuousOn τ (Icc 0 s₁)
  zero : τ 0 = 0
  pos : ∀ u ∈ Icc 0 s₁, f.pos u = Γ (τ u)
  up : ∀ u ∈ Ioc 0 s₁, 0 < (f.pos u).im
  start : Γ 0 = x
  proper : IsProperCurve Γ

variable {x y : ℝ} {f g : Passage} {Γ Δ : ℝ≥0 → ℂ} {τ σ : ℝ → ℝ≥0} {s₁ t₁ : ℝ}

theorem Ride.surj (h : Ride x f Γ τ s₁) {r : ℝ≥0} (hr : r ≤ τ s₁) : ∃ u ∈ Icc 0 s₁, τ u = r := by
  have h1 := intermediate_value_Icc h.pos₁.le h.cont
  rw [h.zero] at h1
  obtain ⟨u, hu, e⟩ := h1 ⟨bot_le, hr⟩
  exact ⟨u, hu, e⟩

theorem Ride.posC (h : Ride x f Γ τ s₁) : ContinuousOn f.pos (Icc 0 s₁) :=
  (h.proper.1.comp_continuousOn h.cont).congr fun u hu => h.pos u hu

theorem Ride.arc (h : Ride x f Γ τ s₁) {u : ℝ} (hu : u ∈ Ioc 0 s₁) : f.gateArc u := by
  have hs : Icc 0 u ⊆ Icc 0 s₁ := Icc_subset_Icc_right hu.2
  refine ⟨hu.1, hu.2.trans_lt h.lt₁, fun a ha b hb hab => ?_, fun a ha => h.up a ⟨ha.1, ha.2.trans hu.2⟩⟩
  rw [h.pos a (hs ha), h.pos b (hs hb)] at hab
  exact h.mono.injOn (hs ha) (hs hb) (h.proper.2.1 hab)

theorem Ride.im0 (h : Ride x f Γ τ s₁) : (Γ 0).im = 0 := by rw [h.start, Complex.ofReal_im]

theorem Ride.upΓ (h : Ride x f Γ τ s₁) {r : ℝ≥0} (h0 : 0 < r) (hr : r ≤ τ s₁) : 0 < (Γ r).im := by
  obtain ⟨u, hu, rfl⟩ := h.surj hr
  rw [← h.pos u hu]
  refine h.up u ⟨lt_of_le_of_ne hu.1 fun e => ?_, hu.2⟩
  rw [← e, h.zero] at h0
  exact lt_irrefl _ h0

/-- Contacts of the curves in the box are gate contacts. -/
theorem Ride.contact (h : Ride x f Γ τ s₁) (h' : Ride y g Δ σ t₁) (hxy : x ≠ y) {r r' : ℝ≥0} (hr : r ≤ τ s₁)
    (hr' : r' ≤ σ t₁) (e : Γ r = Δ r') : 0 < r ∧ 0 < r' ∧
      ∃ u ∈ Ioc 0 s₁, ∃ v ∈ Ioc 0 t₁, τ u = r ∧ σ v = r' ∧ (u, v) ∈ f.gateContacts g := by
  have h1 : 0 < r ∧ 0 < r' := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ r) with h0 | h0 <;> rcases eq_or_lt_of_le (bot_le : 0 ≤ r') with h0' | h0'
    · exfalso
      rw [← h0, ← h0', show Γ ⊥ = x from h.start, show Δ ⊥ = y from h'.start] at e
      exact hxy (by exact_mod_cast e)
    · exfalso
      have h2 := h'.upΓ h0' hr'
      rw [← e, ← h0] at h2
      exact h2.ne' h.im0
    · exfalso
      have h2 := h.upΓ h0 hr
      rw [e, ← h0'] at h2
      exact h2.ne' h'.im0
    · exact ⟨h0, h0'⟩
  obtain ⟨u, hu, eu⟩ := h.surj hr
  obtain ⟨v, hv, ev⟩ := h'.surj hr'
  have hu' : u ∈ Ioc 0 s₁ := ⟨lt_of_le_of_ne hu.1 fun e0 => by
    rw [← e0, h.zero] at eu; exact h1.1.ne eu, hu.2⟩
  have hv' : v ∈ Ioc 0 t₁ := ⟨lt_of_le_of_ne hv.1 fun e0 => by
    rw [← e0, h'.zero] at ev; exact h1.2.ne ev, hv.2⟩
  refine ⟨h1.1, h1.2, u, hu', v, hv', eu, ev, h.arc hu', h'.arc hv', ?_⟩
  show f.pos u = g.pos v
  rw [h.pos u hu, h'.pos v hv, eu, ev, e]

/-- The rim of a pocket comes near a point only near its parameter. -/
theorem rim_near {W : ℂ → ℂ} {β : ℝ → ℂ} (h : Banked W β) (w : ℝ) {N : Set ℝ} (hN : N ∈ 𝓝 w) :
    ∃ r > 0, range β ∩ ball (β w) r ⊆ β '' N := by
  have hemb : Topology.IsClosedEmbedding β := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap h.line h.simple ?_
    refine (isProperMap_iff_tendsto_cocompact.2 ⟨h.line, ?_⟩).isClosedMap
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact tendsto_norm_atTop_iff_cobounded.1 h.proper
  rw [hemb.isInducing.nhds_eq_comap, Filter.mem_comap] at hN
  obtain ⟨V, hV, h2⟩ := hN
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨⟨u, rfl⟩, hu⟩
  exact ⟨u, h2 (h3 hu), rfl⟩

theorem blind_ride {e : Side} {m : ℝ} {s₀ t₀ : ℝ≥0} {p : ℝ × ℝ} (h : Ride x f Γ τ s₁) (h' : Ride y g Δ σ t₁)
    (hP : Pocket₁ e m Γ Δ y s₀ t₀) (h1 : p.1 ∈ Ioo 0 s₁) (h2 : p.2 ∈ Ioo 0 t₁) (h3 : s₀ < τ p.1) (h4 : t₀ < σ p.2) :
    Blind (f.gateContacts g) f.pos g.pos p := by
  obtain ⟨W, α, a, ρ, hS, hN⟩ := hP
  have hB := hS.wedge.bank
  -- the box
  have m1 : ∀ {u v}, u ∈ Icc 0 s₁ → v ∈ Icc 0 s₁ → (τ u < τ v ↔ u < v) := fun hu hv => h.mono.lt_iff_lt hu hv
  have m2 : ∀ {u v}, u ∈ Icc 0 t₁ → v ∈ Icc 0 t₁ → (σ u < σ v ↔ u < v) := fun hu hv => h'.mono.lt_iff_lt hu hv
  have i1 : p.1 ∈ Icc 0 s₁ := ⟨h1.1.le, h1.2.le⟩
  have i2 : p.2 ∈ Icc 0 t₁ := ⟨h2.1.le, h2.2.le⟩
  obtain ⟨u₀, hu₀, eu⟩ := h.surj (h3.le.trans (h.mono.monotoneOn i1 ⟨h.pos₁.le, le_rfl⟩ h1.2.le))
  obtain ⟨v₀, hv₀, ev⟩ := h'.surj (h4.le.trans (h'.mono.monotoneOn i2 ⟨h'.pos₁.le, le_rfl⟩ h2.2.le))
  rw [← eu, m1 hu₀ i1] at h3
  rw [← ev, m2 hv₀ i2] at h4
  obtain ⟨δ₀, hδ₀, k1, k2, k3, k4⟩ : ∃ δ₀ > 0, u₀ < p.1 - δ₀ ∧ p.1 + δ₀ < s₁ ∧ v₀ < p.2 - δ₀ ∧ p.2 + δ₀ < t₁ := by
    have q1 := sub_pos.2 h3
    have q2 := sub_pos.2 h4
    have q3 := sub_pos.2 h1.2
    have q4 := sub_pos.2 h2.2
    refine ⟨min (min (p.1 - u₀) (p.2 - v₀)) (min (s₁ - p.1) (t₁ - p.2)) / 2, by positivity, ?_, ?_, ?_, ?_⟩
    · have := (min_le_left (min (p.1 - u₀) (p.2 - v₀)) (min (s₁ - p.1) (t₁ - p.2))).trans (min_le_left _ _); linarith
    · have := (min_le_right (min (p.1 - u₀) (p.2 - v₀)) (min (s₁ - p.1) (t₁ - p.2))).trans (min_le_left _ _); linarith
    · have := (min_le_left (min (p.1 - u₀) (p.2 - v₀)) (min (s₁ - p.1) (t₁ - p.2))).trans (min_le_right _ _); linarith
    · have := (min_le_right (min (p.1 - u₀) (p.2 - v₀)) (min (s₁ - p.1) (t₁ - p.2))).trans (min_le_right _ _); linarith
  have b1 : ∀ u, |u - p.1| ≤ δ₀ → u ∈ Ioc u₀ s₁ := fun u hu => by
    have := abs_le.1 hu; exact ⟨by linarith, by linarith⟩
  have b2 : ∀ v, |v - p.2| ≤ δ₀ → v ∈ Ioc v₀ t₁ := fun u hu => by
    have := abs_le.1 hu; exact ⟨by linarith, by linarith⟩
  have c1 : ∀ {u}, u ∈ Ioc u₀ s₁ → u ∈ Icc 0 s₁ := fun hu => ⟨hu₀.1.trans hu.1.le, hu.2⟩
  have c2 : ∀ {v}, v ∈ Ioc v₀ t₁ → v ∈ Icc 0 t₁ := fun hu => ⟨hv₀.1.trans hu.1.le, hu.2⟩
  have rimΓ : ∀ u ∈ Ioc u₀ s₁, rim e Γ Δ s₀ t₀ y (-(τ u - s₀ : ℝ)) = f.pos u := fun u hu => by
    rw [rim_neg (τ u) (by rw [← eu]; exact ((m1 hu₀ (c1 hu)).2 hu.1).le), h.pos u (c1 hu)]
  have rd : ∀ v ∈ Ioc v₀ t₁, ∃ r, W (a.η r) = g.pos v ∧ a.η r ∈ Hbar := fun v hv => by
    obtain ⟨r, hr⟩ := hS.onto (σ v) (by rw [← ev]; exact ((m2 hv₀ (c2 hv)).2 hv.1).le)
    exact ⟨r, by rw [hS.read, hr, h'.pos v (c2 hv)], reg_bar hS.reg hS.life r⟩
  refine blind_of_bank (N := {x : ℝ | ∃ s : ℝ≥0, a.η s = (x : ℂ)}) hB hN hδ₀ (fun δ hδ hδ' => ?_) (fun v hv => ?_) ?_ ?_ (fun q q1 q2 => ?_)
    fun q hq q1 q2 => ?_
  · -- the rim near the contact
    have j1 : p.1 - δ / 2 ∈ Ioc u₀ s₁ := ⟨by linarith, by linarith⟩
    have j2 : p.1 + δ / 2 ∈ Ioc u₀ s₁ := ⟨by linarith, by linarith⟩
    have j0 : p.1 ∈ Ioc u₀ s₁ := ⟨h3, h1.2.le⟩
    have n1 : (τ (p.1 - δ / 2) : ℝ) < τ p.1 := (m1 (c1 j1) i1).2 (by linarith)
    have n2 : (τ p.1 : ℝ) < τ (p.1 + δ / 2) := (m1 i1 (c1 j2)).2 (by linarith)
    obtain ⟨r, hr, h5⟩ := rim_near hB (-(τ p.1 - s₀ : ℝ))
      (N := Ioo (-(τ (p.1 + δ / 2) - s₀ : ℝ)) (-(τ (p.1 - δ / 2) - s₀ : ℝ))) (Ioo_mem_nhds (by linarith) (by linarith))
    rw [rimΓ _ j0] at h5
    refine ⟨r, hr, h5.trans ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h6 : (0 : ℝ) ≤ s₀ - w := by
      have : (s₀ : ℝ) ≤ τ (p.1 - δ / 2) := by rw [← eu]; exact ((m1 hu₀ (c1 j1)).2 j1.1).le
      linarith [hw.2, s₀.2]
    obtain ⟨u, hu, e1⟩ := h.surj (r := ⟨s₀ - w, h6⟩) (by
      refine le_trans ?_ (h.mono.monotoneOn (c1 j2) ⟨h.pos₁.le, le_rfl⟩ j2.2)
      show (s₀ - w : ℝ) ≤ τ (p.1 + δ / 2)
      linarith [hw.1])
    have e2 : (τ u : ℝ) = s₀ - w := congrArg NNReal.toReal e1
    have l1 : p.1 - δ / 2 < u := (m1 (c1 j1) hu).1 (show (τ (p.1 - δ / 2) : ℝ) < τ u by rw [e2]; linarith [hw.2])
    have l2 : u < p.1 + δ / 2 := (m1 hu (c1 j2)).1 (show (τ u : ℝ) < τ (p.1 + δ / 2) by rw [e2]; linarith [hw.1])
    refine ⟨u, (show |u - p.1| < δ from abs_lt.2 ⟨by linarith, by linarith⟩), ?_⟩
    rw [← rimΓ u ⟨j1.1.trans l1, hu.2⟩, e2]
    congr 1; ring
  · obtain ⟨r, h5, h6⟩ := rd v (b2 v hv.le)
    exact ⟨_, h6, h5⟩
  · exact h.posC.mono fun u hu => c1 (b1 u hu)
  · exact h'.posC.mono fun u hu => c2 (b2 u hu)
  · constructor
    · exact fun h5 => h5.2.2
    · have o1 := b1 _ q1
      have o2 := b2 _ q2
      exact fun h5 => ⟨h.arc ⟨hu₀.1.trans_lt o1.1, o1.2⟩, h'.arc ⟨hv₀.1.trans_lt o2.1, o2.2⟩, h5⟩
  · obtain ⟨r, h5, h6⟩ := rd _ (b2 _ q2)
    have h7 : f.pos q.1 = W (a.η r) := hq.2.2.trans h5.symm
    have h8 : a.η r ∉ QuantumZipper.H := fun h9 => hB.off _ h9 (h7 ▸ rimΓ _ (b1 _ q1) ▸ mem_range_self _)
    have h9 := ball_inter_half h6 h8
    exact ⟨_, ⟨r, h9⟩, by rw [← h9]; exact h7⟩

end IGBlueprint.Lib.N52_1Fin
