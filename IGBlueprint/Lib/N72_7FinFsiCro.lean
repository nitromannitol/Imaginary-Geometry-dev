import IGBlueprint.Lib.N72_7FinFsiThe
import IGBlueprint.Lib.N72_7FinFsiNea

/-!
# Node 72.7, `SideStep`: crosscuts, and the theta curve in the half-plane

`cross`: a chart of the half-plane gives an arc in its image between two points of its bank. `two_sides`: `theta_free` for subsets of the half-plane
in the sphere, with charts. `open_arc`: an open arc of a simple curve is open in the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve
open IGBlueprint.Lib.N72_5Fin (fr turn_fr)

/-- The frame as a homeomorphism. -/
def frH (x : ℝ) : Sph ≃ₜ Sph where
  toFun := fr x
  invFun := fun z => translate (-x : ℂ) (exchange z)
  left_inv z := by
    show translate (-x : ℂ) (exchange (exchange (translate (x : ℂ) z))) = z
    rw [N3_2.exchange_exchange, N49_2Fin.translate_neg]
  right_inv z := by
    show exchange (translate (x : ℂ) (translate (-x : ℂ) (exchange z))) = z
    have := N49_2Fin.translate_neg (-x : ℂ) (exchange z)
    rw [neg_neg] at this
    rw [this, N3_2.exchange_exchange]
  continuous_toFun := (turn_fr x).cont
  continuous_invFun := (N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange

theorem frH_apply (x : ℝ) (z : Sph) : frH x z = fr x z := rfl

theorem pt_val {z : Sph} (h : z ∈ half) : pt (value z) = z ∧ 0 < (value z).im := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨rfl, hw⟩

theorem val_inj : InjOn value half := fun a ha b hb e => by rw [← (pt_val ha).1, ← (pt_val hb).1, e]

theorem half_ne {z : Sph} (h : z ∈ half) : z ≠ pole := by
  rintro rfl; exact N17_2Comp.pole_not_mem_half h

/-- The half circle over two points of the line. -/
def arch (r₁ r₂ t : ℝ) : ℂ := (((r₁ + r₂) / 2 + (r₁ - r₂) / 2 * Real.cos (π * t) : ℝ) : ℂ) + ((|r₁ - r₂| / 2 * Real.sin (π * t) : ℝ) : ℂ) * Complex.I

theorem arch_cont (r₁ r₂ : ℝ) : Continuous (arch r₁ r₂) := by unfold arch; fun_prop

theorem arch_re (r₁ r₂ t : ℝ) : (arch r₁ r₂ t).re = (r₁ + r₂) / 2 + (r₁ - r₂) / 2 * Real.cos (π * t) := by
  rw [arch, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem arch_im (r₁ r₂ t : ℝ) : (arch r₁ r₂ t).im = |r₁ - r₂| / 2 * Real.sin (π * t) := by
  rw [arch, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

theorem arch_zero (r₁ r₂ : ℝ) : arch r₁ r₂ 0 = r₁ := by
  apply Complex.ext
  · rw [arch_re]; simp; ring
  · rw [arch_im]; simp

theorem arch_one (r₁ r₂ : ℝ) : arch r₁ r₂ 1 = r₂ := by
  apply Complex.ext
  · rw [arch_re]; simp; ring
  · rw [arch_im]; simp

/-- **A crosscut of the image of a chart.** -/
theorem cross {F : SphereMap} {U : Region} (hc : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hm : MapsTo F half U) (hU : U ⊆ half)
    {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) (ha : F (realPt r₁) ∈ half) (hb : F (realPt r₂) ∈ half) :
    ∃ α, IsArcFrom α (value (F (realPt r₁))) (value (F (realPt r₂))) ∧ arcInt α ⊆ value '' U := by
  have hd : 0 < |r₁ - r₂| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hr); linarith
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, pt (arch r₁ r₂ t) ∈ closure half := fun t ht => StrongMarkov.pt_mem_closure_half' (by
    rw [arch_im]
    exact mul_nonneg hd.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1) (by nlinarith [Real.pi_pos, ht.2])))
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, pt (arch r₁ r₂ t) ∈ half := fun t ht => ⟨_, by
    show 0 < (arch r₁ r₂ t).im
    rw [arch_im]
    exact mul_pos hd (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])), rfl⟩
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, F (pt (arch r₁ r₂ t)) ∈ half := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, arch_zero]; exact ha
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', arch_one]; exact hb
    · exact hU (hm (h1 t ⟨h, h'⟩))
  refine ⟨fun t => value (F (pt (arch r₁ r₂ t))), ⟨fun t ht => ?_, fun s hs t ht e => ?_, ?_, ?_⟩, ?_⟩
  · have e1 : ContinuousWithinAt (fun t => F (pt (arch r₁ r₂ t))) (Icc 0 1) t :=
      ContinuousWithinAt.comp (f := fun t => pt (arch r₁ r₂ t)) (hc _ (h0 t ht)) (OnePoint.continuous_coe.comp (arch_cont r₁ r₂)).continuousWithinAt h0
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => F (pt (arch r₁ r₂ t))) (N4_5.continuousAt_value (half_ne (h2 t ht))) e1
  · have e1 := congrArg Complex.re (OnePoint.coe_injective (hi (h0 s hs) (h0 t ht) (val_inj (h2 s hs) (h2 t ht) e)))
    rw [arch_re, arch_re] at e1
    have e2 : Real.cos (π * s) = Real.cos (π * t) := mul_left_cancel₀ (div_ne_zero (sub_ne_zero.2 hr) two_ne_zero) (add_left_cancel e1)
    have hI : ∀ u ∈ Icc (0 : ℝ) 1, π * u ∈ Icc 0 π := fun u hu => ⟨mul_nonneg Real.pi_pos.le hu.1, by nlinarith [Real.pi_pos, hu.2]⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hI s hs) (hI t ht) e2)
  · show value (F (pt (arch r₁ r₂ 0))) = _; rw [arch_zero]; rfl
  · show value (F (pt (arch r₁ r₂ 1))) = _; rw [arch_one]; rfl
  · rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem _ (hm (h1 t ht))

/-- A set in the half-plane, seen in the plane. -/
theorem val_facts {S : Region} (hS : S ⊆ half) (hc : IsPreconnected S) {y : ℝ} (hy : realPt y ∈ closure S) :
    IsPreconnected (value '' S) ∧ (closure (value '' S) ∩ The.Low).Nonempty := by
  refine ⟨hc.image _ fun z hz => (N4_5.continuousAt_value (half_ne (hS hz))).continuousWithinAt, (y : ℂ), ?_, by simp [The.Low]⟩
  exact ((N4_5.continuousAt_value (N42_1Fin.realPt_ne_pole y)).continuousWithinAt (s := S)).mem_closure_image hy

theorem val_low {S : Region} (hS : S ⊆ half) : Disjoint (value '' S) The.Low := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h
  exact absurd (pt_val (hS hz)).2 (not_lt.2 h)

theorem val_disj {S T : Region} (hS : S ⊆ half) (hT : T ⊆ half) (h : Disjoint S T) : Disjoint (value '' S) (value '' T) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  exact disjoint_left.1 h hz (val_inj (hT hw) (hS hz) e ▸ hw)

/-- **An arc in the half-plane has two sides.** Two charts have the ends of a stretch of the curve `M` on their banks; a third connected set does not accumulate at
the open stretch. -/
theorem two_sides {P Q D : Region} {F G : SphereMap} {M : ℝ → Sph} {t₁ t₂ r₁ r₂ s₁ s₂ q : ℝ} (ht : t₁ < t₂)
    (uP : P ⊆ half) (uQ : Q ⊆ half) (uD : D ⊆ half) (kP : IsPreconnected P) (kQ : IsPreconnected Q) (kD : IsPreconnected D)
    (cP : realPt q ∈ closure P) (cQ : realPt q ∈ closure Q) {y : ℝ} (cD : realPt y ∈ closure D)
    (hPQ : Disjoint P Q) (hPD : Disjoint P D) (hQD : Disjoint Q D)
    (hM : ContinuousOn M (Icc t₁ t₂)) (iM : InjOn M (Icc t₁ t₂)) (uM : ∀ t ∈ Icc t₁ t₂, M t ∈ half)
    (gP : Disjoint P (M '' Icc t₁ t₂)) (gQ : Disjoint Q (M '' Icc t₁ t₂)) (gD : Disjoint D (M '' Icc t₁ t₂))
    (hF : ContinuousOn F (closure half)) (iF : InjOn F (closure half)) (mF : MapsTo F half P)
    (hG : ContinuousOn G (closure half)) (iG : InjOn G (closure half)) (mG : MapsTo G half Q)
    (e1 : F (realPt r₁) = M t₁) (e2 : F (realPt r₂) = M t₂) (e3 : G (realPt s₁) = M t₁) (e4 : G (realPt s₂) = M t₂) :
    ∀ t ∈ Ioo t₁ t₂, M t ∉ closure D := by
  have m1 : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht.le⟩
  have m2 : t₂ ∈ Icc t₁ t₂ := ⟨ht.le, le_rfl⟩
  have hne : M t₁ ≠ M t₂ := fun e => ht.ne (iM m1 m2 e)
  obtain ⟨α, hα, iα⟩ := cross hF iF mF uP (r₁ := r₁) (r₂ := r₂) (by rintro rfl; exact hne (e1.symm.trans e2)) (e1 ▸ uM _ m1) (e2 ▸ uM _ m2)
  obtain ⟨β, hβ, iβ⟩ := cross hG iG mG uQ (r₁ := s₁) (r₂ := s₂) (by rintro rfl; exact hne (e3.symm.trans e4)) (e3 ▸ uM _ m1) (e4 ▸ uM _ m2)
  rw [e1, e2] at hα
  rw [e3, e4] at hβ
  set a : ℝ → ℝ := fun u => t₁ + (t₂ - t₁) * u with ha
  have hd : 0 < t₂ - t₁ := by linarith
  have haI : MapsTo a (Icc 0 1) (Icc t₁ t₂) := fun u hu => ⟨by simp only [ha]; nlinarith [hu.1], by simp only [ha]; nlinarith [hu.2]⟩
  have hγ : IsArcFrom (fun u => value (M (a u))) (value (M t₁)) (value (M t₂)) := by
    refine ⟨fun u hu => ?_, fun u hu v hv e => ?_, by simp [ha], by simp [ha]⟩
    · have hac : Continuous a := by simp only [ha]; fun_prop
      exact ContinuousAt.comp_continuousWithinAt (f := fun u => M (a u)) (N4_5.continuousAt_value (half_ne (uM _ (haI hu))))
        (ContinuousWithinAt.comp (f := a) (hM _ (haI hu)) hac.continuousWithinAt haI)
    · have h1 : t₁ + (t₂ - t₁) * u = t₁ + (t₂ - t₁) * v := iM (haI hu) (haI hv) (val_inj (uM _ (haI hu)) (uM _ (haI hv)) e)
      exact mul_left_cancel₀ hd.ne' (add_left_cancel h1)
  have uS : M '' Icc t₁ t₂ ⊆ half := image_subset_iff.2 uM
  have sγ : arc (fun u => value (M (a u))) ⊆ value '' (M '' Icc t₁ t₂) := by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_image_of_mem _ (mem_image_of_mem _ (haI hu))
  have fP := val_facts uP kP cP
  have fQ := val_facts uQ kQ cQ
  have fD := val_facts uD kD cD
  have key := The.theta_free fP.1 fQ.1 fD.1 fP.2 fQ.2 fD.2 (val_low uP) (val_low uQ) ((val_low uS).mono_left sγ)
    (val_disj uP uQ hPQ) (val_disj uP uD hPD) (val_disj uQ uD hQD) ((val_disj uP uS gP).mono_right sγ) ((val_disj uQ uS gQ).mono_right sγ)
    ((val_disj uD uS gD).mono_right sγ) hα hβ hγ iα iβ
  intro t htt hc
  refine key (value (M t)) ⟨(t - t₁) / (t₂ - t₁), ⟨div_pos (by linarith [htt.1]) hd, (div_lt_one hd).2 (by linarith [htt.2])⟩, ?_⟩ ?_
  · show value (M (t₁ + (t₂ - t₁) * ((t - t₁) / (t₂ - t₁)))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · exact ((N4_5.continuousAt_value (half_ne (uM t ⟨htt.1.le, htt.2.le⟩))).continuousWithinAt (s := D)).mem_closure_image hc

/-- **An open arc of a simple curve is open in the curve.** -/
theorem open_arc {c : Curve} (hc : c.Simple) {a b z : Sph} (h : c.precedes a b) (hab : a ≠ b) (hz : z ∈ (c.between a b).openTrace) :
    ∃ O : Set Sph, IsOpen O ∧ z ∈ O ∧ O ∩ c.trace ⊆ (c.between a b).openTrace := by
  obtain ⟨s, hs, t, ht, hst, rfl, rfl⟩ := N15_8Fin.order_times hc h hab
  have e : (c.between (c.run s) (c.run t)).openTrace = c.run '' Ioo s t := by
    unfold Curve.between
    rw [N15_1.firstTime_run hc hs, N15_1.firstTime_run hc ht, N15_1.openTrace_part' hc hs.1 hst ht.2]
  rw [e] at hz ⊢
  have h1 : IsClosed (c.run '' (Icc 0 s ∪ Icc t 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run c)).isClosed
  refine ⟨_, h1.isOpen_compl, ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hz
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩
    rintro ⟨v, hv | hv, e⟩
    · have := hc ⟨hv.1, hv.2.trans hs.2⟩ huI e; linarith [hv.2, hu.1]
    · have := hc ⟨ht.1.trans hv.1, hv.2⟩ huI e; linarith [hv.1, hu.2]
  · rintro _ ⟨h2, u, hu, rfl⟩
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · by_contra h3; push Not at h3; exact h2 ⟨u, Or.inl ⟨hu.1, h3⟩, rfl⟩
    · by_contra h3; push Not at h3; exact h2 ⟨u, Or.inr ⟨h3, hu.2⟩, rfl⟩

end IGBlueprint.Lib.N72_7Fin.Fot
