import IGBlueprint.Lib.N52_1FinRide
import IGBlueprint.Lib.N27_4Fin

/-!
# Node 52.1: the contacts of a gate pair

`fineGates`: step 1, `FineGates k`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin InteractingSLE InteractingSLE.Supp9B

/-- A passage follows the curve of a window up to a later time. -/
theorem Rides.ride {x : ℝ} {f : Passage} {Γ' Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides f Γ' ζ τ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {S : ℝ≥0} (h1 : τ s < S) (h2 : (S : ℝ≥0∞) < ζ) (h3 : ∀ u ∈ Ioc 0 S, 0 < (Γ' u).im)
    (h4 : ∀ u ≤ S, Γ' u = Γ u) (h5 : Γ' 0 = x) (h6 : IsProperCurve Γ) : ∃ s₁ > s, Ride x f Γ τ s₁ := by
  obtain ⟨s₁, hs₁, e⟩ := h.surj S h2
  have h7 : s < s₁ := (h.mono.lt_iff_lt ⟨hs.1.le, hs.2⟩ hs₁).1 (by rw [e]; exact h1)
  have hsub : Icc 0 s₁ ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hs₁.2⟩
  have hle : ∀ u ∈ Icc 0 s₁, τ u ≤ S := fun u hu => by
    rw [← e]; exact h.mono.monotoneOn (hsub hu) hs₁ hu.2
  refine ⟨s₁, h7, hs.1.trans h7, hs₁.2, h.mono.mono hsub, h.cont.mono hsub, h.zero, fun u hu => ?_, fun u hu => ?_, ?_, h6⟩
  · rw [h.pos u (hsub hu), h4 _ (hle u hu)]
  · have hu' : u ∈ Icc 0 s₁ := ⟨hu.1.le, hu.2⟩
    rw [h.pos u (hsub hu')]
    refine h3 _ ⟨?_, hle u hu'⟩
    rw [← h.zero]
    exact h.mono ⟨le_rfl, one_pos⟩ (hsub hu') hu.1
  · rw [← h4 0 bot_le, h5]

/-- A gate arc can be continued. -/
theorem Rides.arc_long {f : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides f Γ ζ τ) {s : ℝ}
    (hs : f.gateArc s) : ∃ s₁ > s, f.gateArc s₁ := by
  obtain ⟨S, h1, h2, h3⟩ := Rides.arc_up h hs
  obtain ⟨s₁, hs₁, e⟩ := h.surj S h2
  have h7 : s < s₁ := (h.mono.lt_iff_lt ⟨hs.1.le, hs.2.1⟩ hs₁).1 (by rw [e]; exact h1)
  have hsub : Icc 0 s₁ ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hs₁.2⟩
  refine ⟨s₁, h7, hs.1.trans h7, hs₁.2, fun a ha b hb hab => ?_, fun u hu => ?_⟩
  · rw [h.pos a (hsub ha), h.pos b (hsub hb)] at hab
    exact h.mono.injOn (hsub ha) (hsub hb) (h.inj (h.lt a (hsub ha)) (h.lt b (hsub hb)) hab)
  · have hu' : u ∈ Icc 0 s₁ := ⟨hu.1.le, hu.2⟩
    show 0 < (f.pos u).im
    rw [h.pos u (hsub hu')]
    refine h3 _ ⟨?_, ?_⟩
    · rw [← h.zero]
      exact h.mono ⟨le_rfl, one_pos⟩ (hsub hu') hu.1
    · rw [← e]; exact h.mono.monotoneOn (hsub hu') hs₁ hu'.2

/-- **Every finite part of the gate lines is seen in a window.** -/
theorem exists_looks {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (hg : g.ordered k e)
    (hc : gateM g k e < k / 2 - 2) : ∃ Γ Δ : ℕ → HField → ℝ≥0 → ℂ, ∀ᵐ h ∂g.steps.law,
      (∀ u, (g.first k h).gateArc u → ∃ u' > u, (g.first k h).gateArc u') ∧
      (∀ u, (g.second k h).gateArc u → ∃ u' > u, (g.second k h).gateArc u') ∧ ∀ s t,
      (g.first k h).gateArc s → (g.second k h).gateArc t →
        ∃ (j : ℕ) (τ σ : ℝ → ℝ≥0), ∃ s₁ > s, ∃ t₁ > t, Ride g.x (g.first k h) (Γ j h) τ s₁ ∧
          Ride g.y (g.second k h) (Δ j h) σ t₁ ∧ ((∃ s t, Γ j h s = Δ j h t) → ∃ s₀ t₀,
            Pane e (gateM g k e) (ExtMillerWu.dI k (gateM g k e)) g.x g.y (Γ j h) (Δ j h) s₀ t₀) := by
  have hP := prob_steps hk hg.1.1
  obtain ⟨Γ', Δ', ζ, ξ, H⟩ := exists_orderedLines hk hg
  obtain ⟨V, op, hcov, hW⟩ := exists_panes hk hg hc H
  have n₁ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.1) H.first
  have n₂ := ae_nice hk hg.1.1 (gff_law hg.1.1) (ready_of_free hk.1 hg.1.1 hg.1.2.2.2) H.second
  choose Γ Δ hΓ using hW
  refine ⟨Γ, Δ, ?_⟩
  filter_upwards [ae_all_iff.2 hΓ, H.rides, n₁, n₂] with h h3 ⟨⟨τ, h4⟩, σ, h4'⟩ h5 h6
  refine ⟨fun u hu => Rides.arc_long h4 hu, fun u hu => Rides.arc_long h4' hu, fun s t ps pt' => ?_⟩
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

theorem gateM_dim (k : ℝ) (e : Side) (g : GatePair) :
    ExtMillerWu.dI k (gateM g k e) = contactDimension k (e.sign * g.height k) := by
  unfold ExtMillerWu.dI contactDimension gateM
  simp only
  congr 2
  ring

theorem gateM_lt {k : ℝ} (hk : flowing k) {e : Side} {g : GatePair} (h : e.sign * g.height k < 2 * lp k) :
    gateM g k e < k / 2 - 2 := by
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  have h1 : 2 * lp k = k / 2 * lam k := by
    rw [← lp_range hk]
    unfold lam chi InteractingSLE.sleLambda QuantumZipper.chiC
    field_simp
    nlinarith
  unfold gateM
  have : e.sign * g.height k / lam k < k / 2 := by rw [div_lt_iff₀ hl, ← h1]; exact h
  linarith

theorem swap_contacts (f g : Passage) : Prod.swap '' f.gateContacts g = g.gateContacts f := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨⟨a, b⟩, h, e⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h.2.1, h.1, h.2.2.symm⟩
  · exact fun h => ⟨(t, s), ⟨h.2.1, h.1, h.2.2.symm⟩, rfl⟩

/-- **Step 1.** -/
theorem fineGates {k : ℝ} (hk : flowing k) : FineGates k := by
  intro e g hg hlt
  obtain ⟨Γ, Δ, hL⟩ := exists_looks hk hg (gateM_lt hk hlt)
  have hxy : g.x ≠ g.y := hg.1.2.1
  rw [gateM_dim] at hL
  filter_upwards [hL] with h ⟨hL1, hL2, hL⟩
  set f := g.first k h with hf
  set b := g.second k h with hb
  set d := contactDimension k (e.sign * g.height k) with hd
  -- a gate contact in the range of a ride is a contact of the curves
  have conv : ∀ {Γ Δ : ℝ≥0 → ℂ} {τ σ : ℝ → ℝ≥0} {s₁ t₁ : ℝ}, Ride g.x f Γ τ s₁ → Ride g.y b Δ σ t₁ →
      ∀ q ∈ f.gateContacts b, q.1 ≤ s₁ → q.2 ≤ t₁ → Γ (τ q.1) = Δ (σ q.2) := fun R R' q hq h1 h2 => by
    rw [← R.pos _ ⟨hq.1.1.le, h1⟩, ← R'.pos _ ⟨hq.2.1.1.le, h2⟩]; exact hq.2.2
  -- what is needed behind an earlier contact
  have later : ∀ p ∈ f.gateContacts b, (∃ q ∈ f.gateContacts b, q.1 < p.1) →
      Blind (f.gateContacts b) f.pos b.pos p ∧ Blind (b.gateContacts f) b.pos f.pos p.swap := fun p hp ⟨q, hq, hqp⟩ => by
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
    have h3 : s₀ < τ p.1 := (hP.dims.first _ _ h2').1.trans_lt
      (R.mono ⟨hq.1.1.le, (hqp.trans hs).le⟩ i1 hqp)
    have h4 : t₀ < σ p.2 := lt_of_le_of_ne (hP.dims.first _ _ h2).2 fun e => by
      rw [← e, ← hP.dims.meet] at h2
      exact h3.ne' (R.proper.2.1 h2)
    have u1 : ∀ s ∈ Ioc 0 s₀, 0 < (Γ j h s).im := fun s hs' => R.upΓ hs'.1
      (hs'.2.trans (h3.le.trans (R.mono.monotoneOn i1 ⟨R.pos₁.le, le_rfl⟩ hs.le)))
    have u2 : ∀ s ∈ Ioc 0 t₀, 0 < (Δ j h s).im := fun s hs' => R'.upΓ hs'.1
      (hs'.2.trans (h4.le.trans (R'.mono.monotoneOn i2 ⟨R'.pos₁.le, le_rfl⟩ ht'.le)))
    exact ⟨blind_ride R R' (hP.one u1 u2) ⟨hp.1.1, hs⟩ ⟨hp.2.1.1, ht'⟩ h3 h4,
      blind_ride (p := p.swap) R' R (hP.two u1 u2) ⟨hp.2.1.1, ht'⟩ ⟨hp.1.1, hs⟩ h4 h3⟩
  refine ⟨hL1, hL2, ?_, fun p hp hmin δ hδ => ?_, fun p hp hq => (later p hp hq).1, fun p hp hq => ?_⟩
  · have h1 : f.pos '' (Prod.fst '' f.gateContacts b) ⊆
        ⋃ j ∈ {j | dimH {z | ∃ s t, Γ j h s = z ∧ Δ j h t = z} ≤ ENNReal.ofReal d}, {z | ∃ s t, Γ j h s = z ∧ Δ j h t = z} := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨j, τ, σ, s₁, hs, t₁, ht, R, R', hD⟩ := hL q.1 q.2 hq.1 hq.2.1
      have h2 := conv R R' q hq hs.le ht.le
      obtain ⟨s₀, t₀, hP⟩ := hD ⟨_, _, h2⟩
      refine mem_iUnion₂.2 ⟨j, hP.dims.up, τ q.1, σ q.2, (R.pos _ ⟨hq.1.1.le, hs.le⟩).symm, ?_⟩
      rw [← h2]; exact (R.pos _ ⟨hq.1.1.le, hs.le⟩).symm
    refine (dimH_mono h1).trans ?_
    rw [dimH_bUnion (to_countable _)]
    exact iSup₂_le fun j hj => hj
  · obtain ⟨j, τ, σ, s₁, hs, t₁, ht, R, R', hD⟩ := hL p.1 p.2 hp.1 hp.2.1
    have h2 := conv R R' p hp hs.le ht.le
    obtain ⟨s₀, t₀, hP⟩ := hD ⟨_, _, h2⟩
    obtain ⟨h3, h4⟩ := hP.dims.first _ _ h2
    have i1 : p.1 ∈ Icc 0 s₁ := ⟨hp.1.1.le, hs.le⟩
    have i2 : p.2 ∈ Icc 0 t₁ := ⟨hp.2.1.1.le, ht.le⟩
    have j1 : s₁ ∈ Icc 0 s₁ := ⟨R.pos₁.le, le_rfl⟩
    have j2 : t₁ ∈ Icc 0 t₁ := ⟨R'.pos₁.le, le_rfl⟩
    obtain ⟨-, -, u, hu, v, hv, eu, ev, huv⟩ := R.contact R' hxy (h3.trans (R.mono.monotoneOn i1 j1 hs.le))
      (h4.trans (R'.mono.monotoneOn i2 j2 ht.le)) hP.dims.meet
    have e1 : u = p.1 := le_antisymm ((R.mono.le_iff_le ⟨hu.1.le, hu.2⟩ i1).1 (eu ▸ h3)) (hmin _ huv)
    subst e1
    have e2 : t₀ = σ p.2 := R'.proper.2.1 (by rw [← hP.dims.meet, ← eu, h2])
    -- times near the first contact
    have near : ∀ {x : ℝ} {f : Passage} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0} {s₁ w : ℝ}, Ride x f Γ τ s₁ → 0 ≤ w → w < s₁ →
        ∃ ε > 0, τ w + ε ≤ τ s₁ ∧ ∀ u ∈ Icc 0 s₁, τ u < τ w + ε → u < w + δ := fun {x f Γ τ s₁ w} R h0 hw => by
      set m := min (w + δ) s₁ with hm
      have hwm : w < m := lt_min (by linarith) hw
      have hmi : m ∈ Icc 0 s₁ := ⟨h0.trans hwm.le, min_le_right _ _⟩
      have h5 : τ w < τ m := R.mono ⟨h0, hw.le⟩ hmi hwm
      refine ⟨τ m - τ w, tsub_pos_of_lt h5, ?_, fun u hu h6 => ?_⟩
      · rw [add_tsub_cancel_of_le h5.le]; exact R.mono.monotoneOn hmi ⟨R.pos₁.le, le_rfl⟩ hmi.2
      · rw [add_tsub_cancel_of_le h5.le] at h6
        exact ((R.mono.lt_iff_lt hu hmi).1 h6).trans_le (min_le_left _ _)
    obtain ⟨ε₁, hε₁, k1, k2⟩ := near R hp.1.1.le hs
    obtain ⟨ε₂, hε₂, k3, k4⟩ := near R' hp.2.1.1.le ht
    refine (hP.dims.low (min ε₁ ε₂) (lt_min hε₁ hε₂)).trans (dimH_mono ?_)
    rintro z ⟨s, t, l1, l2, l3, l4⟩
    rw [← eu] at l1
    rw [e2] at l2
    have l1' : s < τ p.1 + ε₁ := l1.trans_le (add_le_add_right (min_le_left _ _) _)
    have l2' : t < σ p.2 + ε₂ := l2.trans_le (add_le_add_right (min_le_right _ _) _)
    obtain ⟨-, -, u', hu', v', hv', eu', ev', huv'⟩ := R.contact R' hxy (l1'.le.trans k1) (l2'.le.trans k3) (l3.trans l4.symm)
    obtain ⟨l5, l6⟩ := hP.dims.first _ _ (l3.trans l4.symm)
    refine ⟨u', ⟨(u', v'), ⟨huv', ?_, ?_⟩, rfl⟩, by rw [R.pos u' ⟨hu'.1.le, hu'.2⟩, eu', l3]⟩
    · have l7 := k2 u' ⟨hu'.1.le, hu'.2⟩ (by rw [eu']; exact l1')
      have l8 := hmin _ huv'
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have l7 := k4 v' ⟨hv'.1.le, hv'.2⟩ (by rw [ev']; exact l2')
      have l8 : p.2 ≤ v' := (R'.mono.le_iff_le i2 ⟨hv'.1.le, hv'.2⟩).1 (by rw [ev', ← e2]; exact l6)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [swap_contacts]; exact (later p hp hq).2

end IGBlueprint.Lib.N52_1Fin
