import IGBlueprint.Lib.N14_1FinTrcCorBox

/-!
# The corridor in the plane

**`plane_corr`**: the arc from the left wall (`im = π`) through the line `re = t` of the box to the right wall (`im = 0`), in the
logarithmic coordinate. The two pieces outside the box are in different components (`Path0.cross`), so they are disjoint and come
to the box from different sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcCor
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcInn

variable {g : ℝ → ℂ} {a τ₁ τ₂ θ : ℝ} {φ : ℂ → ℂ} {A : Set ℂ} {x y p : ℂ}

theorem JArc.join_mem (h : JArc A x y) (hp : p ∈ A) : JoinedIn A x p := by
  have hx := h.left
  rcases h with ⟨rfl, rfl⟩ | ⟨β, hc, -, -, -, rfl⟩
  · rw [mem_singleton_iff.1 hp]; exact JoinedIn.refl rfl
  · exact (((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, i0⟩).image' hc).joinedIn _ hx _ hp

/-- The two segments of the end of the corridor. -/
def tail (h : ℂ) (θ ℓ : ℝ) : Set ℂ := segment ℝ h ⟨ℓ, 3 * θ / 2⟩ ∪ segment ℝ (⟨ℓ, 3 * θ / 2⟩ : ℂ) ⟨ℓ, 0⟩

theorem tail_spec {h : ℂ} {ℓ b : ℝ} (hθ : 0 < θ) (hi : h.im = 7 * θ / 4) (hb : |h.re| < b) (hℓ : |ℓ| < b) :
    JArc (tail h θ ℓ) h ⟨ℓ, 0⟩ ∧ ∀ p ∈ tail h θ ℓ, |p.re| < b ∧ 0 ≤ p.im ∧ p.im ≤ 7 * θ / 4 ∧ (p.im ≤ 3 * θ / 2 → p.re = ℓ) ∧
      (p.im = 0 → p = ⟨ℓ, 0⟩) := by
  have hb' := abs_lt.1 hb
  have hℓ' := abs_lt.1 hℓ
  have s1 : ∀ p ∈ segment ℝ h ⟨ℓ, 3 * θ / 2⟩, |p.re| < b ∧ 3 * θ / 2 ≤ p.im ∧ p.im ≤ 7 * θ / 4 ∧ (p.im ≤ 3 * θ / 2 → p.re = ℓ) := by
    rintro p ⟨c, d, hc, hd, hcd, rfl⟩
    have e1 : (c • h + d • (⟨ℓ, 3 * θ / 2⟩ : ℂ)).re = c * h.re + d * ℓ := by simp
    have e2 : (c • h + d • (⟨ℓ, 3 * θ / 2⟩ : ℂ)).im = c * h.im + d * (3 * θ / 2) := by simp
    have e4 : d = 1 - c := by linarith
    rw [e1, e2, hi, e4]
    refine ⟨?_, by nlinarith, by nlinarith, fun h1 => ?_⟩
    · exact abs_lt.2 ((convex_Ioo (-b) b) hb' hℓ' hc (by linarith) (by ring))
    · have : c = 0 := by nlinarith
      rw [this]; ring
  have s2 : ∀ p ∈ segment ℝ (⟨ℓ, 3 * θ / 2⟩ : ℂ) ⟨ℓ, 0⟩, p.re = ℓ ∧ 0 ≤ p.im ∧ p.im ≤ 3 * θ / 2 := by
    rintro p ⟨c, d, hc, hd, hcd, rfl⟩
    have e1 : (c • (⟨ℓ, 3 * θ / 2⟩ : ℂ) + d • (⟨ℓ, 0⟩ : ℂ)).re = c * ℓ + d * ℓ := by simp
    have e2 : (c • (⟨ℓ, 3 * θ / 2⟩ : ℂ) + d • (⟨ℓ, 0⟩ : ℂ)).im = c * (3 * θ / 2) := by simp
    have e4 : d = 1 - c := by linarith
    rw [e1, e2, e4]
    exact ⟨by ring, by positivity, by nlinarith⟩
  refine ⟨(jarc_seg _ _).union (jarc_seg _ _) ?_, ?_⟩
  · rintro p ⟨h1, h2⟩
    exact Complex.ext (s2 p h2).1 (le_antisymm (s2 p h2).2.2 (s1 p h1).2.1)
  · rintro p (h1 | h1)
    · obtain ⟨k1, k2, k3, k4⟩ := s1 p h1
      exact ⟨k1, by linarith, k3, k4, fun k => by linarith⟩
    · obtain ⟨k1, k2, k3⟩ := s2 p h1
      exact ⟨k1 ▸ hℓ, k2, by linarith, fun _ => k1, fun k => Complex.ext k1 k⟩

/-- The open part of the box which the two pieces outside do not meet. -/
def Inn : Set ℂ := {z | (-(15 / 4) < z.re ∧ z.re < 19 / 4) ∧ |z.im| < 3}

theorem inn_rct : Inn ⊆ Rct := fun _ hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩

theorem inn_bdr {z : ℂ} (h : z ∈ Inn) (h' : z ∈ Bdr) : False := by
  rcases h'.2 with h1 | h1 | h1
  · exact h.1.1.ne' h1
  · exact h.1.2.ne h1
  · exact h.2.ne h1

/-- **The corridor in the plane.** -/
theorem plane_corr (h : Path0 g a τ₁ τ₂) (P : PBox φ g a τ₁ τ₂) (hθ : 0 < θ) (hθ' : 7 * θ / 4 < Real.pi)
    (clr : ∀ z : ℂ, z.im ≤ 7 * θ / 4 → z ∉ g '' Icc 0 1) (box : ∀ z ∈ Rct, 7 * θ / 4 < (φ z).im ∧ (φ z).im < Real.pi) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Icc (-3 : ℝ) 4, ∀ ℓ : ℝ, |ℓ| ≤ a → ∃ β : ℝ → ℂ,
      ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧ (β 0).im = Real.pi ∧ β 1 = ⟨ℓ, 0⟩ ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (β s).im ∧ (β s).im < Real.pi) ∧ (∀ s ∈ Icc (0 : ℝ) 1, |(β s).re| < 17 * a / 16) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (β s).im ≤ 3 * θ / 2 → (β s).re = ℓ) ∧
      (∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4), β s = φ ⟨t, ε * (3 - 6 * (4 * s - 2))⟩) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Ioo (1 / 2 : ℝ) (3 / 4) → β s ∉ g '' Icc 0 1 ∧ β s ∉ φ '' Inn := by
  have ha := h.pos
  let y₁ : ℂ := ⟨0, Real.pi + 1⟩
  have boxn : ∀ z : ℂ, z.im ≤ 7 * θ / 4 → z ∉ φ '' Rct := by
    rintro _ hz ⟨w, hw, rfl⟩; exact (box w hw).1.not_ge hz
  have low : ∀ p : ℂ, |p.re| < 17 * a / 16 → p.im ≤ 7 * θ / 4 → JoinedIn (Free g a) 0 p := fun p hp hi => by
    refine (jarc_seg 0 p).joined.mono fun w hw => ?_
    have hc : Convex ℝ {w : ℂ | w.im ≤ 7 * θ / 4} := convex_halfSpace_im_le _
    have hc' : Convex ℝ ({w : ℂ | -(17 * a / 16) < w.re} ∩ {w : ℂ | w.re < 17 * a / 16}) := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
    have h1 := hc.segment_subset (show (0 : ℂ).im ≤ _ by simp; positivity) hi hw
    have h2 := hc'.segment_subset (show (0 : ℂ) ∈ _ from ⟨by show _ < (0 : ℂ).re; simp; positivity, by show (0 : ℂ).re < _; simp; positivity⟩)
      (show p ∈ _ from ⟨(abs_lt.1 hp).1, (abs_lt.1 hp).2⟩) hw
    exact ⟨abs_lt.2 ⟨h2.1, h2.2⟩, clr w h1⟩
  have high : ∀ p ∈ Free g a, Real.pi ≤ p.im → JoinedIn (Free g a) p y₁ := fun p hp hi => by
    refine (jarc_seg p y₁).joined.mono ?_
    rintro w ⟨c, d, hc, hd, hcd, rfl⟩
    have e1 : (c • p + d • y₁).re = c * p.re := by simp [y₁]
    have e2 : (c • p + d • y₁).im = c * p.im + d * (Real.pi + 1) := by simp [y₁]
    have hc1 : c ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · show |(c • p + d • y₁).re| < _
      rw [e1, abs_mul, abs_of_nonneg hc]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans_lt hp.1
    · rcases hd.eq_or_lt with h0 | h0
      · have : c = 1 := by linarith
        rw [← h0, this, one_smul, zero_smul, add_zero]; exact hp.2
      · rintro ⟨s, hs, e⟩
        have h1 := (h.im s hs).2
        rw [e, e2] at h1
        have : c * Real.pi ≤ c * p.im := mul_le_mul_of_nonneg_left hi hc
        have e4 : c = 1 - d := by linarith
        rw [e4] at h1 this
        nlinarith
  have hy₁ : ¬ JoinedIn (Free g a) 0 y₁ := h.cross (by simp) (by show Real.pi ≤ Real.pi + 1; linarith)
  obtain ⟨σ₀, hσ₀, r₀⟩ := reach h P (y := 0) (by simp; positivity) (clr 0 (by simp; positivity)) (boxn 0 (by simp; positivity))
  obtain ⟨ε, hε, r₁⟩ := reach h P (y := y₁) (by simp [y₁]; positivity) (by
      rintro ⟨s, hs, e⟩
      have h1 := (h.im s hs).2
      rw [e] at h1; have h1 : Real.pi + 1 ≤ Real.pi := h1; linarith) (by
      rintro ⟨w, hw, e⟩
      have h1 := (box w hw).2
      rw [e] at h1; have h1 : Real.pi + 1 < Real.pi := h1; linarith)
  have hσε : σ₀ = -ε := by
    have hne : σ₀ ≠ ε := by
      rintro rfl
      obtain ⟨A, hA, hA', -⟩ := r₀ 0 ⟨by norm_num, by norm_num⟩
      obtain ⟨B, hB, hB', -⟩ := r₁ 0 ⟨by norm_num, by norm_num⟩
      exact hy₁ ((hA.joined.mono hA').trans (hB.joined.mono hB').symm)
    rcases hσ₀ with rfl | rfl <;> rcases hε with rfl | rfl <;> first | exact absurd rfl hne | norm_num
  subst hσε
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨ε, hε, fun t ht ℓ hℓ => ?_⟩
  have hℓb : |ℓ| < 17 * a / 16 := by linarith
  have tR : t ∈ Icc (-(15 / 4) : ℝ) (19 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have mR : ∀ c ∈ Icc (-3 : ℝ) 3, (⟨t, ε * c⟩ : ℂ) ∈ Rct := fun c hc => ⟨tR, by
    show |ε * c| ≤ 3; rw [abs_mul, hεa, one_mul]; exact abs_le.2 hc⟩
  have mB : ∀ c ∈ Icc (-3 : ℝ) 3, (⟨t, ε * c⟩ : ℂ) ∈ Bdr → |c| = 3 := fun c _ h1 => by
    rcases h1.2 with h2 | h2 | h2
    · have h2 : t = _ := h2; linarith [ht.1]
    · have h2 : t = _ := h2; linarith [ht.2]
    · have h2 : |ε * c| = 3 := h2; rwa [abs_mul, hεa, one_mul] at h2
  -- the left piece
  obtain ⟨A₁, hA₁, fA₁, bA₁⟩ := r₁ t ht
  obtain ⟨h₁, k₁, A₁', sA₁, jA₁, uA₁⟩ := hA₁.symm.first (isClosed_le continuous_const Complex.continuous_im)
    (show Real.pi ≤ y₁.im by show Real.pi ≤ Real.pi + 1; linarith)
  have e3 : (3 : ℝ) * ε = ε * 3 := mul_comm _ _
  have im1 : (φ ⟨t, 3 * ε⟩).im < Real.pi := by rw [e3]; exact (box _ (mR 3 ⟨by norm_num, le_rfl⟩)).2
  have n₁ : φ ⟨t, 3 * ε⟩ ≠ h₁ := fun e => by rw [e] at im1; exact im1.not_ge k₁
  have v₁ : h₁.im = Real.pi := by
    refine le_antisymm (closure_minimal (t := {z : ℂ | z.im ≤ Real.pi}) ?_ (isClosed_le Complex.continuous_im continuous_const) (jA₁.acc n₁)) k₁
    exact fun w hw => show w.im ≤ Real.pi from le_of_lt (not_le.1 fun h2 => hw.2 (uA₁ ⟨hw.1, h2⟩))
  -- the right piece
  obtain ⟨A₀, hA₀, fA₀, bA₀⟩ := r₀ t ht
  obtain ⟨h₀, k₀, A₀', sA₀, jA₀, uA₀⟩ := hA₀.symm.first (isClosed_le Complex.continuous_im continuous_const)
    (show (0 : ℂ).im ≤ 7 * θ / 4 by simp; positivity)
  have e3' : (3 : ℝ) * -ε = ε * -3 := by ring
  have im0 : 7 * θ / 4 < (φ ⟨t, 3 * -ε⟩).im := by rw [e3']; exact (box _ (mR (-3) ⟨le_rfl, by norm_num⟩)).1
  have n₀ : φ ⟨t, 3 * -ε⟩ ≠ h₀ := fun e => by rw [e] at im0; exact im0.not_ge k₀
  have v₀ : h₀.im = 7 * θ / 4 := by
    refine le_antisymm k₀ (closure_minimal (t := {z : ℂ | 7 * θ / 4 ≤ z.im}) ?_ (isClosed_le continuous_const Complex.continuous_im) (jA₀.acc n₀))
    exact fun w hw => show 7 * θ / 4 ≤ w.im from le_of_lt (not_le.1 fun h2 => hw.2 (uA₀ ⟨hw.1, h2⟩))
  obtain ⟨jT, sT⟩ := tail_spec (ℓ := ℓ) hθ v₀ (fA₀ (sA₀ jA₀.right)).1 hℓb
  have jR : JArc (A₀' ∪ tail h₀ θ ℓ) (φ ⟨t, 3 * -ε⟩) ⟨ℓ, 0⟩ := jA₀.union jT fun p hp => uA₀ ⟨hp.1, (sT p hp.2).2.2.1⟩
  -- facts on the two pieces
  have L₀ : ∀ p ∈ A₀' ∪ tail h₀ θ ℓ, JoinedIn (Free g a) 0 p := by
    rintro p (hp | hp)
    · exact (hA₀.join_mem (sA₀ hp)).mono fA₀
    · exact low p (sT p hp).1 (sT p hp).2.2.1
  have L₁ : ∀ p ∈ A₁', JoinedIn (Free g a) y₁ p := fun p hp => (hA₁.join_mem (sA₁ hp)).mono fA₁
  have dis : ∀ p ∈ A₁', p ∉ A₀' ∪ tail h₀ θ ℓ := fun p h1 h2 => hy₁ ((L₀ p h2).trans (L₁ p h1).symm)
  have im₁ : ∀ p ∈ A₁', 7 * θ / 4 < p.im := fun p hp => not_le.1 fun h1 =>
    hy₁ ((low p (fA₁ (sA₁ hp)).1 h1).trans (L₁ p hp).symm)
  have im₀ : ∀ p ∈ A₀' ∪ tail h₀ θ ℓ, p.im < Real.pi := fun p hp => not_le.1 fun h1 =>
    hy₁ ((L₀ p hp).trans (high p (L₀ p hp).target_mem h1))
  have in₁ : ∀ p ∈ A₁', p ∉ φ '' Inn := by
    rintro _ hp ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := bA₁ ⟨sA₁ hp, z, inn_rct hz, rfl⟩
    exact inn_bdr hz (P.inj (rct_ins hw.1.1) (rct_ins (inn_rct hz)) e ▸ hw.1)
  have in₀ : ∀ p ∈ A₀' ∪ tail h₀ θ ℓ, p ∉ φ '' Inn := by
    rintro _ (hp | hp) ⟨z, hz, rfl⟩
    · obtain ⟨w, hw, e⟩ := bA₀ ⟨sA₀ hp, z, inn_rct hz, rfl⟩
      exact inn_bdr hz (P.inj (rct_ins hw.1.1) (rct_ins (inn_rct hz)) e ▸ hw.1)
    · exact boxn _ (sT _ hp).2.2.1 ⟨z, inn_rct hz, rfl⟩
  -- the gate
  let G : ℝ → ℂ := fun u => φ ⟨t, ε * (3 - 6 * u)⟩
  have c3 : ∀ u ∈ Icc (0 : ℝ) 1, 3 - 6 * u ∈ Icc (-3 : ℝ) 3 := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have Gm : MapsTo (fun u : ℝ => (⟨t, ε * (3 - 6 * u)⟩ : ℂ)) (Icc 0 1) ins := fun u hu => rct_ins (mR _ (c3 u hu))
  have Gc : ContinuousOn G (Icc 0 1) := by
    refine P.cont.comp (Continuous.continuousOn ?_) Gm
    have : (fun u : ℝ => (⟨t, ε * (3 - 6 * u)⟩ : ℂ)) = fun u : ℝ => (t : ℂ) + ((ε * (3 - 6 * u) : ℝ) : ℂ) * Complex.I := by
      funext u; exact Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have Gi : InjOn G (Icc 0 1) := fun u hu v hv e => by
    have h1 : ε * (3 - 6 * u) = ε * (3 - 6 * v) := congrArg Complex.im (P.inj (Gm hu) (Gm hv) e)
    have h2 := mul_left_cancel₀ (show ε ≠ 0 by rintro rfl; norm_num at hεa) h1
    linarith
  have Gb : ∀ (σ : ℝ) (w : ℂ), w ∈ Bdr → 0 < σ * w.im → ∀ u ∈ Icc (0 : ℝ) 1, φ w = G u → |3 - 6 * u| = 3 ∧ 0 < σ * (ε * (3 - 6 * u)) :=
    fun σ w hw h0 u hu e => by
      have h1 := P.inj (rct_ins hw.1) (Gm hu) e
      subst h1
      exact ⟨mB _ (c3 u hu) hw, h0⟩
  -- the three parametrizations
  obtain ⟨r, rc, ri, r0, r1, rr⟩ := jR.resolve_left fun h1 => by
    have := congrArg Complex.im h1.1
    have h2 : (φ ⟨t, 3 * -ε⟩).im = 0 := this
    rw [h2] at im0; linarith
  obtain ⟨f, fc, fi, f0, f1, fr⟩ := jA₁.symm.resolve_left fun h1 => n₁ h1.1.symm
  obtain ⟨g', gc, gi, g1, g2⟩ := cat Gc rc Gi ri (by rw [r0]; show φ _ = φ _; congr 2; ring) (by
    rintro _ ⟨⟨u, hu, rfl⟩, hp⟩
    rw [rr] at hp
    rcases hp with hp | hp
    · obtain ⟨w, hw, e⟩ := bA₀ ⟨sA₀ hp, _, mR _ (c3 u hu), rfl⟩
      obtain ⟨h1, h2⟩ := Gb _ w hw.1 hw.2 u hu e
      have h3 : -ε * (ε * (3 - 6 * u)) = -(3 - 6 * u) := by linear_combination -(3 - 6 * u) * hε2
      rw [h3] at h2
      rw [abs_of_neg (by linarith)] at h1
      rw [show u = 1 by linarith]; rfl
    · exact absurd ⟨_, mR _ (c3 u hu), rfl⟩ (boxn _ (sT _ hp).2.2.1))
  have g'm : ∀ s ∈ Icc (0 : ℝ) 1, (∃ u ∈ Icc (0 : ℝ) 1, g' s = G u) ∨ g' s ∈ A₀' ∪ tail h₀ θ ℓ := fun s hs => by
    rcases le_total s (1 / 2) with h1 | h1
    · exact Or.inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, g1 s ⟨hs.1, h1⟩⟩
    · exact Or.inr (by rw [g2 s ⟨h1, hs.2⟩, ← rr]; exact ⟨_, ⟨by linarith, by linarith [hs.2]⟩, rfl⟩)
  have g'0 : g' 0 = G 0 := by rw [g1 0 ⟨le_rfl, by norm_num⟩, mul_zero]
  obtain ⟨β, bc, bi, b1, b2⟩ := cat fc gc fi gi (by rw [f1, g'0]; show φ _ = φ _; congr 2; ring) (by
    rintro _ ⟨hp, ⟨s, hs, rfl⟩⟩
    rw [fr] at hp
    rcases g'm s hs with ⟨u, hu, e⟩ | h1
    · rw [e] at hp ⊢
      obtain ⟨w, hw, e'⟩ := bA₁ ⟨sA₁ hp, _, mR _ (c3 u hu), rfl⟩
      obtain ⟨h1, h2⟩ := Gb _ w hw.1 hw.2 u hu e'
      have h3 : ε * (ε * (3 - 6 * u)) = 3 - 6 * u := by linear_combination (3 - 6 * u) * hε2
      rw [h3] at h2
      rw [abs_of_pos h2] at h1
      rw [f1, show u = 0 by linarith]; show φ _ = φ _; congr 2; ring
    · exact absurd h1 (dis _ hp))
  have q1 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), β s ∈ A₁' := fun s hs => by
    rw [b1 s hs, ← fr]; exact ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have q2 : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4), β s = φ ⟨t, ε * (3 - 6 * (4 * s - 2))⟩ := fun s hs => by
    rw [b2 s ⟨hs.1, by linarith [hs.2]⟩, g1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    show φ _ = φ _; congr 3; ring
  have q3 : ∀ s ∈ Icc (3 / 4 : ℝ) 1, β s ∈ A₀' ∪ tail h₀ θ ℓ := fun s hs => by
    rw [b2 s ⟨by linarith [hs.1], hs.2⟩, g2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, ← rr]
    exact ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have e0 : β 0 = h₁ := by rw [b1 0 ⟨le_rfl, by norm_num⟩, mul_zero, f0]
  have e1 : β 1 = ⟨ℓ, 0⟩ := by
    rw [b2 1 ⟨by norm_num, le_rfl⟩, g2 _ ⟨by norm_num, by norm_num⟩]; norm_num; exact r1
  have cases3 : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) (1 / 2) ∨ s ∈ Icc (1 / 2 : ℝ) (3 / 4) ∨ s ∈ Icc (3 / 4 : ℝ) 1 := fun s hs => by
    rcases le_total s (1 / 2) with h1 | h1
    · exact Or.inl ⟨hs.1, h1⟩
    rcases le_total s (3 / 4) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h2, hs.2⟩)
  have gm : ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4), ∃ w ∈ Rct, β s = φ w := fun s hs =>
    ⟨_, mR _ (c3 (4 * s - 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩), q2 s hs⟩
  refine ⟨β, bc, bi, by rw [e0, v₁], e1, fun s hs => ?_, fun s hs => ?_, fun s hs hi => ?_, q2, fun s hs hn => ?_⟩
  · have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    rcases cases3 s hs' with h1 | h1 | h1
    · refine ⟨lt_trans (by positivity) (im₁ _ (q1 s h1)), not_le.1 fun h2 => hs.1.ne ?_⟩
      exact bi i0 hs' (by rw [e0]; exact (uA₁ ⟨q1 s h1, h2⟩).symm)
    · obtain ⟨w, hw, e⟩ := gm s h1
      rw [e]; exact ⟨lt_trans (by positivity) (box w hw).1, (box w hw).2⟩
    · refine ⟨not_le.1 fun h2 => ?_, im₀ _ (q3 s h1)⟩
      rcases q3 s h1 with h3 | h3
      · have h4 := uA₀ ⟨h3, h2.trans (by positivity)⟩
        rw [h4, v₀] at h2; linarith
      · exact hs.2.ne (bi hs' i1 (by rw [e1]; exact (sT _ h3).2.2.2.2 (le_antisymm h2 (sT _ h3).2.1)))
  · rcases cases3 s hs with h1 | h1 | h1
    · exact (fA₁ (sA₁ (q1 s h1))).1
    · obtain ⟨w, hw, e⟩ := gm s h1
      rw [e]; linarith [P.lev w hw]
    · exact (L₀ _ (q3 s h1)).target_mem.1
  · rcases cases3 s hs with h1 | h1 | h1
    · linarith [im₁ _ (q1 s h1)]
    · obtain ⟨w, hw, e⟩ := gm s h1
      rw [e] at hi; linarith [(box w hw).1]
    · rcases q3 s h1 with h3 | h3
      · have h4 := uA₀ ⟨h3, show (β s).im ≤ 7 * θ / 4 by linarith⟩
        rw [h4, v₀] at hi; linarith
      · exact (sT _ h3).2.2.2.1 hi
  · rcases cases3 s hs with h1 | h1 | h1
    · exact ⟨(fA₁ (sA₁ (q1 s h1))).2, in₁ _ (q1 s h1)⟩
    · have : s = 1 / 2 ∨ s = 3 / 4 := by
        by_contra hc
        push Not at hc
        exact hn ⟨lt_of_le_of_ne h1.1 (Ne.symm hc.1), lt_of_le_of_ne h1.2 hc.2⟩
      rcases this with rfl | rfl
      · exact ⟨(fA₁ (sA₁ (q1 _ ⟨by norm_num, le_rfl⟩))).2, in₁ _ (q1 _ ⟨by norm_num, le_rfl⟩)⟩
      · exact ⟨(L₀ _ (q3 _ ⟨le_rfl, by norm_num⟩)).target_mem.2, in₀ _ (q3 _ ⟨le_rfl, by norm_num⟩)⟩
    · exact ⟨(L₀ _ (q3 s h1)).target_mem.2, in₀ _ (q3 s h1)⟩

end IGBlueprint.Lib.N14_1FinTrcCor
