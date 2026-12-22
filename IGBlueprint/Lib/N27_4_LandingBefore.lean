import IGBlueprint.Lib.N27_4_PocketReturn

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

theorem landing_before {e : Side} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ}
    {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (h : PocketCut e.opp.sign Q P f a b X φ s₁ t₀)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo t₀ 1) (he : a s = b t)
    {l m : ℝ} (hl : l < s) (hm : m < t) :
    ∃ u ∈ Ioc (max m t₀) t, ∃ v ∈ Ioc (max l s₁) s,
      a v = b u ∧ NewRecord Q e.opp (φ u) ∧
        ∃ r, r < φ u ∧ ∀ w ∈ Ioo r (φ u), (Q.η w).im ≠ 0 := by
  obtain ⟨hs', hXs⟩ := h.at_contact hs ht he
  obtain ⟨hrect, hdens⟩ := pocket_return h (h.φ_pos ht) (h.im_eq_zero hs ht he)
  obtain ⟨s', hs'1, hs'2⟩ := exists_between (max_lt hl hs'.1)
  obtain ⟨t', ht'1, ht'2⟩ := exists_between (max_lt hm ht.1)
  have hs'm : s' ∈ Ioo s₁ 1 := ⟨(le_max_right _ _).trans_lt hs'1, hs'2.trans hs.2⟩
  have ht'0 : t₀ < t' := (le_max_right _ _).trans_lt ht'1
  have ht'm : t' ∈ Ico t₀ 1 := ⟨ht'0.le, ht'2.trans ht.2⟩
  have htm : t ∈ Ico t₀ 1 := ⟨ht.1.le, ht.2⟩
  have hX : e.opp.sign * X s' < e.opp.sign * (Q.η (φ t)).re := by
    have := h.X_mono hs'm hs' hs'2
    change e.opp.sign * X s' < e.opp.sign * X s at this
    rwa [hXs] at this
  have hc : Continuous (fun r => e.opp.sign * (Q.η r).re) :=
    continuous_const.mul (Complex.continuous_re.comp (N2_5.continuous_eta_of_generated h.gen))
  have hev : ∀ᶠ r in 𝓝[<] (φ t), e.opp.sign * X s' < e.opp.sign * (Q.η r).re ∧
      ((Q.η r).im = 0 → ∃ v ∈ Ioo (0 : ℝ) 1, P (Q.η r) = f (a v)) :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hc.continuousAt.eventually_const_lt hX)).and (h.near_receiver hs ht he)
  obtain ⟨r₀, hr₀, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (h.φ_pos ht)).1 hev
  have hr₁ : max r₀ (φ t') < φ t := max_lt hr₀ (h.φ_mono ht'm htm ht'2)
  obtain ⟨r, hr, hrec, hgap⟩ := hdens _ hr₁
  rcases hr.2.eq_or_lt with heq | hlt
  · subst heq
    exact ⟨t, ⟨max_lt hm ht.1, le_rfl⟩, s, ⟨max_lt hl hs'.1, le_rfl⟩, he, hrec, hgap⟩
  have hIcc : Icc t' t ⊆ Ico t₀ 1 := fun x hx => ⟨ht'0.le.trans hx.1, hx.2.trans_lt ht.2⟩
  obtain ⟨u, hu, hφu⟩ := intermediate_value_Ioc ht'2.le (h.φ_cont.mono hIcc)
    (show r ∈ Ioc (φ t') (φ t) from ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩)
  have hu' : u ∈ Ioo t₀ 1 := ⟨ht'0.trans hu.1, hu.2.trans_lt ht.2⟩
  obtain ⟨hXr, hnear⟩ := hsub (show r ∈ Ioo r₀ (φ t) from ⟨(le_max_left _ _).trans_lt hr.1, hlt⟩)
  obtain ⟨v, hv, hPv⟩ := hnear hrec.1
  have hav : a v = b u := by
    refine h.f_inj (h.a_H v hv) (h.b_H u ⟨h.t_mem.1.trans_lt hu'.1, hu'.2⟩) ?_
    rw [h.φ_eq u hu', hφu]
    exact hPv.symm
  obtain ⟨hv', hXv⟩ := h.at_contact hv hu' hav
  rw [hφu] at hXv
  have h1 : s' < v := by
    refine (h.X_mono.lt_iff_lt hs'm hv').1 ?_
    change e.opp.sign * X s' < e.opp.sign * X v
    rw [hXv]; exact hXr
  have h2 : v < s := by
    refine (h.X_mono.lt_iff_lt hv' hs').1 ?_
    change e.opp.sign * X v < e.opp.sign * X s
    rw [hXv, hXs]
    exact hrect.2.2 r hlt hrec.1
  refine ⟨u, ⟨ht'1.trans hu.1, hu.2⟩, v, ⟨hs'1.trans h1, h2.le⟩, hav, ?_⟩
  rw [hφu]
  exact ⟨hrec, hgap⟩

end IGBlueprint.Lib.N27_4
