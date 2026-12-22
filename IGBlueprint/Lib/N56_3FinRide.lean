import IGBlueprint.Lib.N56_3FinBank
import IGBlueprint.Lib.N52_1FinRide

/-!
# Node 56.3: gate passages followed by curves of a window

`ride_le`: a contact which is not the first one has dimension at most `D` in a chart of the side of the pocket. `ride_ge`: near
the first contact there are contacts at which the dimension in such a chart is as large as the one of the strand of the pocket.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin InteractingSLE InteractingSLE.Supp9B
open QuantumZipper (Hbar)

/-- The pocket behind the first contact, seen from the first line, and the dimension of the real points of its strand. -/
def Pocket (e : Side) (m : ℝ) (D : ℝ≥0∞) (Γ Δ : ℝ≥0 → ℂ) (y : ℝ) (s₀ t₀ : ℝ≥0) : Prop :=
  ∃ (W : ℂ → ℂ) (α : ℂ → ℝ) (a : Stage) (ρ : ℝ≥0 → ℝ≥0), Scene e Γ Δ y W α s₀ t₀ (Word.one e.opp 0 m) a ρ ∧
    HitDim e.opp D (hits a)

theorem SeenLe.mono {D D' : ℝ≥0∞} {C : Set (ℝ × ℝ)} {c d : ℝ → ℂ} {p : ℝ × ℝ} (h : SeenLe D C c d p) (hD : D ≤ D') :
    SeenLe D' C c d p := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨ε, hε, h2⟩ := h1 δ hδ hδ'
  exact ⟨ε, hε, fun M q x₀ r hF => (h2 M q x₀ r hF).trans hD⟩

theorem bar_real (y : ℝ) : ((y : ℝ) : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im; simp

variable {x y : ℝ} {f g : Passage} {Γ Δ : ℝ≥0 → ℂ} {τ σ : ℝ → ℝ≥0} {s₁ t₁ : ℝ} {e : Side} {W : ℂ → ℂ} {α : ℂ → ℝ} {a : Stage}
  {ρ : ℝ≥0 → ℝ≥0} {s₀ t₀ : ℝ≥0} {w : Word} {p : ℝ × ℝ}

/-- The box around a later contact. -/
theorem ride_rim (h : Ride x f Γ τ s₁) (h' : Ride y g Δ σ t₁) (hS : Scene e Γ Δ y W α s₀ t₀ w a ρ)
    (h1 : p.1 ∈ Ioo 0 s₁) (h2 : p.2 ∈ Ioo 0 t₁) (h3 : s₀ < τ p.1) (h4 : t₀ < σ p.2) :
    ∃ δ₀ > 0, (∀ u, |u - p.1| < δ₀ → u ∈ Ioo 0 s₁ ∧ s₀ < τ u) ∧ (∀ v, |v - p.2| < δ₀ → v ∈ Ioo 0 t₁ ∧ t₀ < σ v) ∧
      ∀ δ, 0 < δ → δ < δ₀ → ∃ ε > 0, range (rim e Γ Δ s₀ t₀ y) ∩ ball (f.pos p.1) ε ⊆ f.pos '' {u | |u - p.1| < δ} := by
  have hB := hS.wedge.bank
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
  have b1 : ∀ u, |u - p.1| < δ₀ → u ∈ Ioo 0 s₁ ∧ s₀ < τ u := fun u hu => by
    have := abs_lt.1 hu
    have h5 : u ∈ Ioo 0 s₁ := ⟨by linarith [hu₀.1], by linarith⟩
    exact ⟨h5, by rw [← eu]; exact (m1 hu₀ ⟨h5.1.le, h5.2.le⟩).2 (by linarith)⟩
  have b2 : ∀ v, |v - p.2| < δ₀ → v ∈ Ioo 0 t₁ ∧ t₀ < σ v := fun u hu => by
    have := abs_lt.1 hu
    have h5 : u ∈ Ioo 0 t₁ := ⟨by linarith [hv₀.1], by linarith⟩
    exact ⟨h5, by rw [← ev]; exact (m2 hv₀ ⟨h5.1.le, h5.2.le⟩).2 (by linarith)⟩
  refine ⟨δ₀, hδ₀, b1, b2, fun δ hδ hδ' => ?_⟩
  have rimΓ : ∀ u, |u - p.1| < δ₀ → rim e Γ Δ s₀ t₀ y (-(τ u - s₀ : ℝ)) = f.pos u := fun u hu => by
    obtain ⟨h5, h6⟩ := b1 u hu
    rw [rim_neg (τ u) h6.le, h.pos u ⟨h5.1.le, h5.2.le⟩]
  have a1 : |p.1 - δ / 2 - p.1| < δ₀ := by rw [abs_lt]; constructor <;> linarith
  have a2 : |p.1 + δ / 2 - p.1| < δ₀ := by rw [abs_lt]; constructor <;> linarith
  have a0 : |p.1 - p.1| < δ₀ := by rw [sub_self, abs_zero]; exact hδ₀
  obtain ⟨j1, l1⟩ := b1 _ a1
  obtain ⟨j2, l2⟩ := b1 _ a2
  have j1' := Ioo_subset_Icc_self j1
  have j2' := Ioo_subset_Icc_self j2
  have n1 : (τ (p.1 - δ / 2) : ℝ) < τ p.1 := (m1 j1' i1).2 (by linarith)
  have n2 : (τ p.1 : ℝ) < τ (p.1 + δ / 2) := (m1 i1 j2').2 (by linarith)
  obtain ⟨r, hr, h5⟩ := rim_near hB (-(τ p.1 - s₀ : ℝ))
    (N := Ioo (-(τ (p.1 + δ / 2) - s₀ : ℝ)) (-(τ (p.1 - δ / 2) - s₀ : ℝ))) (Ioo_mem_nhds (by linarith) (by linarith))
  rw [rimΓ _ a0] at h5
  refine ⟨r, hr, h5.trans ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have l1' : (s₀ : ℝ) < τ (p.1 - δ / 2) := l1
  have h6 : (0 : ℝ) ≤ s₀ - w := by linarith [hw.2, s₀.2]
  obtain ⟨u, hu, e1⟩ := h.surj (r := ⟨s₀ - w, h6⟩) (by
    refine le_trans ?_ (h.mono.monotoneOn j2' ⟨h.pos₁.le, le_rfl⟩ j2.2.le)
    show (s₀ - w : ℝ) ≤ τ (p.1 + δ / 2)
    linarith [hw.1])
  have e2 : (τ u : ℝ) = s₀ - w := congrArg NNReal.toReal e1
  have g1 : p.1 - δ / 2 < u := (m1 j1' hu).1 (show (τ (p.1 - δ / 2) : ℝ) < τ u by rw [e2]; linarith [hw.2])
  have g2 : u < p.1 + δ / 2 := (m1 hu j2').1 (show (τ u : ℝ) < τ (p.1 + δ / 2) by rw [e2]; linarith [hw.1])
  have g3 : |u - p.1| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨u, g3, ?_⟩
  rw [← rimΓ u (g3.trans hδ'), e2]
  congr 1; ring

theorem rim_real (hS : Scene e Γ Δ y W α s₀ t₀ w a ρ) (u : ℝ) : ∃ z : ℝ, W z = rim e Γ Δ s₀ t₀ y u := by
  obtain ⟨V, -, hV⟩ := hS.wedge.clock
  exact ⟨e.sign * V.symm u, by rw [hV, OrderIso.apply_symm_apply]⟩

/-- The second line is the image of the strand. -/
theorem strand_read (h' : Ride y g Δ σ t₁) (hS : Scene e Γ Δ y W α s₀ t₀ w a ρ) {v : ℝ} (hv : v ∈ Ioo 0 t₁) (hv' : t₀ < σ v) :
    ∃ r, W (a.η r) = g.pos v ∧ a.η r ∈ Hbar := by
  obtain ⟨r, hr⟩ := hS.onto (σ v) hv'.le
  exact ⟨r, by rw [hS.read, hr, h'.pos v ⟨hv.1.le, hv.2.le⟩], reg_bar hS.reg hS.life r⟩

/-- The rim contains the first line. -/
theorem rim_read (h : Ride x f Γ τ s₁) {u : ℝ} (hu : u ∈ Ioo 0 s₁) (hu' : s₀ < τ u) : f.pos u ∈ range (rim e Γ Δ s₀ t₀ y) :=
  ⟨_, by rw [rim_neg (τ u) hu'.le, h.pos u ⟨hu.1.le, hu.2.le⟩]⟩

/-- A point of both lines is a real point of the strand. -/
theorem contact_hit (hS : Scene e Γ Δ y W α s₀ t₀ w a ρ) (h : Ride x f Γ τ s₁) (h' : Ride y g Δ σ t₁) {u v : ℝ}
    (hu : u ∈ Ioo 0 s₁) (hu' : s₀ < τ u) (hv : v ∈ Ioo 0 t₁) (hv' : t₀ < σ v) (huv : f.pos u = g.pos v) :
    ∃ z ∈ hits a, f.pos u = W ((z : ℝ) : ℂ) := by
  obtain ⟨r, h5, h6⟩ := strand_read h' hS hv hv'
  have h7 : f.pos u = W (a.η r) := huv.trans h5.symm
  have h8 : a.η r ∉ QuantumZipper.H := fun h9 => hS.wedge.bank.off _ h9 (h7 ▸ rim_read h hu hu')
  have h9 := ball_inter_half h6 h8
  exact ⟨_, ⟨r, h9⟩, by rw [← h9]; exact h7⟩

theorem hits_le {D : ℝ≥0∞} (hS : Scene e Γ Δ y W α s₀ t₀ w a ρ) (hN : HitDim e.opp D (hits a)) : dimH (hits a) ≤ D := by
  have h1 : hits a ⊆ {0} ∪ (hits a ∩ e.opp.ray) := by
    rintro z ⟨s, hs⟩
    rcases neg_or_pos e z with h | ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · exact Or.inl h
    · refine absurd hs (hS.miss s z ?_)
      show 0 < e.sign * z
      rw [h, ← mul_assoc, side_sq, one_mul]; exact ht
    · refine Or.inr ⟨⟨s, hs⟩, ?_⟩
      show 0 < e.opp.sign * z
      have : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
      rw [h, this, neg_mul_neg, ← mul_assoc, side_sq, one_mul]; exact ht
  refine (dimH_mono h1).trans ?_
  rw [dimH_union, dimH_singleton, max_eq_right zero_le]
  exact hN.up

/-- **A later contact, from above.** -/
theorem ride_le {m : ℝ} {D : ℝ≥0∞} (h : Ride x f Γ τ s₁) (h' : Ride y g Δ σ t₁) (hP : Pocket e m D Γ Δ y s₀ t₀)
    (h1 : p.1 ∈ Ioo 0 s₁) (h2 : p.2 ∈ Ioo 0 t₁) (h3 : s₀ < τ p.1) (h4 : t₀ < σ p.2) :
    SeenLe D (f.gateContacts g) f.pos g.pos p := by
  obtain ⟨W, α, a, ρ, hS, hN⟩ := hP
  obtain ⟨δ₀, hδ₀, b1, b2, b3⟩ := ride_rim h h' hS h1 h2 h3 h4
  refine (seenLe_bank (N := hits a) hS.wedge.bank (rim_real hS) hδ₀ b3 (fun v hv => ?_) (fun u hu => ?_)
    fun q hq q1 q2 => ?_).mono (hits_le hS hN)
  · obtain ⟨r, h5, h6⟩ := strand_read h' hS (b2 v hv).1 (b2 v hv).2
    exact ⟨_, h6, h5⟩
  · exact rim_read h (b1 u hu).1 (b1 u hu).2
  · exact contact_hit hS h h' (b1 _ q1).1 (b1 _ q1).2 (b2 _ q2).1 (b2 _ q2).2 hq.2.2

/-- **Contacts near the first one, from below.** -/
theorem ride_ge {m : ℝ} {D : ℝ≥0∞} (h : Ride x f Γ τ s₁) (h' : Ride y g Δ σ t₁) (hP : Pocket e m D Γ Δ y s₀ t₀)
    (h1 : p.1 ∈ Ioo 0 s₁) (h2 : p.2 ∈ Ioo 0 t₁) (h3 : s₀ = τ p.1) (h4 : t₀ = σ p.2) {D' : ℝ≥0∞} (hD : D' < D) {δ : ℝ}
    (hδ : 0 < δ) : ∃ p' ∈ Near (f.gateContacts g) p δ, SeenGe D' (f.gateContacts g) f.pos g.pos p' := by
  obtain ⟨W, α, a, ρ, hS, hN⟩ := hP
  have hB := hS.wedge.bank
  obtain ⟨V, hV0, hV⟩ := hS.wedge.clock
  have i1 : p.1 ∈ Icc 0 s₁ := ⟨h1.1.le, h1.2.le⟩
  have i2 : p.2 ∈ Icc 0 t₁ := ⟨h2.1.le, h2.2.le⟩
  have hopp : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
  -- times near the first contact
  have near : ∀ {x : ℝ} {f : Passage} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0} {s₁ u₀ : ℝ}, Ride x f Γ τ s₁ → u₀ ∈ Ioo 0 s₁ →
      ∃ ε > 0, ∀ s, τ u₀ < s → dist (Γ s) (Γ (τ u₀)) < ε → ∃ u ∈ Ioo 0 s₁, |u - u₀| < δ ∧ τ u = s := fun {x f Γ τ s₁ u₀} R h0 => by
    set m := min (u₀ + δ) s₁ with hm
    have hwm : u₀ < m := lt_min (by linarith) h0.2
    have hmi : m ∈ Icc 0 s₁ := ⟨h0.1.le.trans hwm.le, min_le_right _ _⟩
    have h0' := Ioo_subset_Icc_self h0
    obtain ⟨ε, hε, h5⟩ := proper_near R.proper (τ u₀) (isOpen_Iio.mem_nhds (R.mono h0' hmi hwm) : Iio (τ m) ∈ 𝓝 (τ u₀))
    refine ⟨ε, hε, fun s hs hd => ?_⟩
    have h6 : s < τ m := h5 s hd
    obtain ⟨u, hu, rfl⟩ := R.surj (h6.le.trans (R.mono.monotoneOn hmi ⟨R.pos₁.le, le_rfl⟩ hmi.2))
    have h7 := (R.mono.lt_iff_lt h0' hu).1 hs
    have h8 := (R.mono.lt_iff_lt hu hmi).1 h6
    have h9 := min_le_left (u₀ + δ) s₁
    exact ⟨u, ⟨h0.1.trans h7, h8.trans_le (min_le_right _ _)⟩, abs_lt.2 ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨ε₁, hε₁, k1⟩ := near h h1
  obtain ⟨ε₂, hε₂, k2⟩ := near h' h2
  have hW0 : W ((0 : ℝ) : ℂ) = Γ s₀ := by
    have h5 := hV 0
    rw [mul_zero, hV0, rim_le le_rfl] at h5
    rw [h5]; simp
  obtain ⟨r, hr, k3⟩ := Metric.continuousWithinAt_iff.1 (hB.cont _ (bar_real 0)) (min ε₁ ε₂) (lt_min hε₁ hε₂)
  obtain ⟨y₀, ⟨⟨hy₀, hray⟩, hyr⟩, hdim⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH (hD.trans_le (hN.low r hr))
  obtain ⟨s, hs⟩ := id hy₀
  have hd0 : dist (W y₀) (Γ s₀) < min ε₁ ε₂ := by
    rw [← hW0]
    refine k3 (bar_real y₀) ?_
    rw [Complex.isometry_ofReal.dist_eq]; exact hyr
  -- the two times of the contact
  have hz : e.sign * y₀ < 0 := by
    have h5 : 0 < e.opp.sign * y₀ := hray
    rw [hopp] at h5; linarith
  have hVz : V (e.sign * y₀) < 0 := by rw [← hV0]; exact V.strictMono hz
  have e1 : W y₀ = Γ ((s₀ : ℝ) + -V (e.sign * y₀)).toNNReal := by
    have h5 := hV (e.sign * y₀)
    rw [← mul_assoc, side_sq, one_mul, rim_le hVz.le] at h5
    exact h5
  set s' := ((s₀ : ℝ) + -V (e.sign * y₀)).toNNReal with hs'
  have hs0 : s₀ < s' := by
    rw [hs', Real.lt_toNNReal_iff_coe_lt]; linarith
  have e2 : W y₀ = Δ (ρ s) := by rw [← hs, hS.read]
  have ht0 : t₀ < ρ s := by
    refine lt_of_le_of_ne (by rw [← hS.start]; exact hS.mono.monotone bot_le) fun h5 => ?_
    rw [← h5, ← hS.meet, e1] at e2
    exact hs0.ne' (hS.Γi e2)
  obtain ⟨u', hu', du, eu⟩ := k1 s' (by rw [← h3]; exact hs0) (by
    rw [← h3, ← e1]; exact hd0.trans_le (min_le_left _ _))
  obtain ⟨v', hv', dv, ev⟩ := k2 (ρ s) (by rw [← h4]; exact ht0) (by
    rw [← h4, ← e2, ← hS.meet]; exact hd0.trans_le (min_le_right _ _))
  have hfu : f.pos u' = W y₀ := by rw [h.pos u' ⟨hu'.1.le, hu'.2.le⟩, eu, e1]
  have hgv : g.pos v' = W y₀ := by rw [h'.pos v' ⟨hv'.1.le, hv'.2.le⟩, ev, e2]
  refine ⟨(u', v'), ⟨⟨h.arc ⟨hu'.1, hu'.2.le⟩, h'.arc ⟨hv'.1, hv'.2.le⟩, hfu.trans hgv.symm⟩, du, dv⟩, ?_⟩
  obtain ⟨δ₀, hδ₀, b1, b2, b3⟩ := ride_rim (p := (u', v')) h h' hS hu' hv' (by show s₀ < τ u'; rw [eu]; exact hs0)
    (by show t₀ < σ v'; rw [ev]; exact ht0)
  refine seenGe_bank (N := hits a) hB (rim_real hS) hδ₀ b3 (fun v hv => ?_) (fun u hu => ?_) (y₀ := y₀) hfu.symm
    (fun η hη => ?_) fun δ₁ hδ₁ hδ₁' => ?_
  · obtain ⟨r, h5, h6⟩ := strand_read h' hS (b2 v hv).1 (b2 v hv).2
    exact ⟨_, h6, h5⟩
  · exact rim_read h (b1 u hu).1 (b1 u hu).2
  · refine (hdim (hits a ∩ e.opp.ray ∩ ball 0 r ∩ ball y₀ η) (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hη)))).le.trans (dimH_mono ?_)
    exact fun z hz => ⟨hz.1.1.1, hz.2⟩
  · -- contacts close to this one
    obtain ⟨ε, hε, hsub⟩ := b3 δ₁ hδ₁ hδ₁'
    have a1 : |v' - δ₁ - v'| ≤ δ₁ := by rw [abs_le]; constructor <;> linarith
    have a2 : |v' + δ₁ - v'| ≤ δ₁ := by rw [abs_le]; constructor <;> linarith
    have j1 := (b2 _ (a1.trans_lt hδ₁')).1
    have j2 := (b2 _ (a2.trans_lt hδ₁')).1
    have hvI := Ioo_subset_Icc_self hv'
    have j1' := Ioo_subset_Icc_self j1
    have j2' := Ioo_subset_Icc_self j2
    obtain ⟨ε₃, hε₃, k4⟩ := proper_near h'.proper (σ v') (N := Ioo (σ (v' - δ₁)) (σ (v' + δ₁)))
      (Ioo_mem_nhds (h'.mono j1' hvI (by linarith)) (h'.mono hvI j2' (by linarith)))
    obtain ⟨η, hη, k5⟩ := Metric.continuousWithinAt_iff.1 (hB.cont _ (bar_real y₀)) (min ε ε₃) (lt_min hε hε₃)
    refine ⟨η, hη, fun z hzN hzη => ?_⟩
    have h5 : dist (W z) (W y₀) < min ε ε₃ := k5 (bar_real z) (by
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]; exact hzη)
    obtain ⟨u, hu, hu2⟩ := hsub ⟨hB.bd z, by
      rw [mem_ball]; show dist (W z) (f.pos u') < ε; rw [hfu]; exact h5.trans_le (min_le_left _ _)⟩
    obtain ⟨s₂, hs₂⟩ := id hzN
    have h6 : W z = Δ (ρ s₂) := by rw [← hs₂, hS.read]
    have h7 := k4 (ρ s₂) (by rw [← h6, ev, ← e2]; exact h5.trans_le (min_le_right _ _))
    obtain ⟨v, hv, ev2⟩ := h'.surj (h7.2.le.trans (h'.mono.monotoneOn j2' ⟨h'.pos₁.le, le_rfl⟩ j2'.2))
    rw [← ev2] at h7
    have g1 := (h'.mono.lt_iff_lt j1' hv).1 h7.1
    have g2 := (h'.mono.lt_iff_lt hv j2').1 h7.2
    have g3 : |v - v'| < δ₁ := abs_lt.2 ⟨by linarith, by linarith⟩
    have g4 := (b2 v (g3.trans hδ₁')).1
    have g5 := (b1 u (lt_trans hu hδ₁')).1
    refine ⟨(u, v), ⟨⟨h.arc ⟨g5.1, g5.2.le⟩, h'.arc ⟨g4.1, g4.2.le⟩, ?_⟩, hu, g3⟩, hu2⟩
    show f.pos u = g.pos v
    rw [hu2, h6, h'.pos v hv, ev2]

end IGBlueprint.Lib.N56_3Fin
