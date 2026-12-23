import IGBlueprint.Lib.N65_4FinFlw

/-!
# Node 65.4: the landings of a walk which may touch the stem

`Flow0.cut_both`, `Flow0.land_both`: `Flow.cut_both` and `Flow.land_both` (node 67.1, after node 59.1) for `Flow0`. The walk is off the stem during the last
excursion. The proofs are adapted from `N67_1FinBnk`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg turnW)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads later)
open QuantumZipper (Hbar)

variable {k : ℝ} {C : Set Sample} {b : Steps} {α : ℝ} {r : ℝ} {g : HField} {S A : Curve} {t₀ t₁ t : ℝ} {F : SphereMap}
  {T : Set Sph} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {y : ℝ}

namespace Flow0

variable (h : Flow0 k C b α r g S A t₀ t₁ F T w l f θ X κ)
include h

/-- The walk in the chart at the start. -/
theorem run_eq {s : ℝ} (hs : s ∈ Icc t₀ t₁) (hs1 : s < 1) : A.run s = pt (f (X.η (κ s))) := by
  rw [h.clk.run s hs hs1]
  refine (h.pos.eq _ ?_).symm
  rcases hs.1.eq_or_lt with e | e
  · have h1 := h.clk.zero
    rw [← e, h1, h.test.reg.gen.1.1]; show (0 : ℝ) ≤ (0 : ℂ).im; simp
  · exact h.im_nonneg ⟨e, hs.2⟩ hs1

/-- When the walk is in the open half-plane and off the stem, the strand is in the open half-plane. -/
theorem up_of {s : ℝ} (hs : s ∈ Ioc t₀ t₁) (hs1 : s < 1) (hn : ¬ Hid S A t₀ s) (hh : A.run s ∈ half) : 0 < (X.η (κ s)).im := by
  refine lt_of_le_of_ne (h.im_nonneg hs hs1) fun e => ?_
  obtain ⟨-, x, -, y, -, h6, -⟩ := h.hit_real hs hs1 hn e.symm
  exact real_not_half y (h6 ▸ hh)

theorem cut_both {u a : ℝ} (ha : t₀ ≤ a) (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y)
    (hσ : 0 < σ.sign * (y - r)) (hup : ∀ s ∈ Ioo a t, A.run s ∈ half) (hfr : ∀ s ∈ Ioc a t, ¬ Hid S A t₀ s) (hu : u ∈ Ioo a t) {j : ℚ} (hj : κ u = (j : ℝ).toNNReal) :
    ∃ h' η Φ ϕ Z Y, CutBoth k g r σ S A a t u (f ∘ zipMap X (κ t)) (fun z => θ (zipMap X (κ t) z) + zipArg X (κ t) z) h' η Φ ϕ Z Y := by
  have hX := h.test.reg
  have hu0 : t₀ < u := ha.trans_lt hu.1
  have huI : u ∈ Ioc t₀ t₁ := ⟨hu0, hu.2.le.trans ht.2⟩
  have hu1 : u < 1 := hu.2.trans ht1
  have htl := h.time_le ht ht1
  have hU0 := h.clk.pos huI hu1
  have hUt : κ u < κ t := h.clk.mono u ⟨hu0.le, huI.2⟩ t ⟨ht.1.le, ht.2⟩ hu.2 ht1
  have hUl : (κ u : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 hUt).trans_le htl
  set v := turnW k w (α - l) with hv
  have hrat := h.test.rat j
  rw [← hj] at hrat
  obtain ⟨R, hRo, hR, hRd⟩ := hrat hU0 hUl
  set L := later X v (κ u) with hL
  obtain ⟨n, hn⟩ : ∃ n, κ u + n = κ t := ⟨κ t - κ u, add_tsub_cancel_of_le hUt.le⟩
  have hn0 : 0 < n := by
    by_contra hc
    rw [not_lt, nonpos_iff_eq_zero] at hc
    rw [hc, add_zero] at hn; exact hUt.ne hn
  have hnl : (n : ℝ≥0∞) ≤ L.life := later_le R (by rw [hn]; exact htl)
  -- the strand is in the open half-plane between
  have hin : ∀ T : ℝ≥0, κ a < T → T < κ t → 0 < (X.η T).im ∧ ∃ s ∈ Ioo a t, κ s = T := fun T h1 h2 => by
    obtain ⟨s, hs, rfl⟩ := h.clk.surj T ((ENNReal.coe_lt_coe.2 h2).trans_le htl)
    have hs1 : s < 1 := hs.2.trans_le h.clk.le_one
    have h3 : a < s := h.clk.inv ⟨ha, (hu.1.trans hu.2).le.trans ht.2⟩ ⟨hs.1, hs.2.le⟩ ((hu.1.trans hu.2).trans ht1) h1
    have h4 : s < t := h.clk.inv ⟨hs.1, hs.2.le⟩ ⟨ht.1.le, ht.2⟩ hs1 h2
    exact ⟨h.up_of ⟨ha.trans_lt h3, hs.2.le⟩ hs1 (hfr s ⟨h3, h4.le⟩) (hup s ⟨h3, h4⟩), s, ⟨h3, h4⟩, rfl⟩
  have hκa : κ a < κ u := h.clk.mono a ⟨ha, (hu.1.trans hu.2).le.trans ht.2⟩ u ⟨hu0.le, huI.2⟩ hu.1 hu1
  -- the real point in the later strand
  obtain ⟨x, hx, h1, -, -⟩ := h.hit ht ht1 hy hσ (hfr t ⟨hu.1.trans hu.2, le_rfl⟩)
  have hch := zip_chart hX hU0 hUl.le
  have htip : zipMap X (κ u) (L.η n) = (x : ℂ) := by rw [later_tip R n, hn, h1]
  have hLr : (L.η n).im = 0 := by
    by_contra hc
    have h2 : 0 < (zipMap X (κ u) (L.η n)).im := hch.plate.up (show L.η n ∈ QuantumZipper.H from
      lt_of_le_of_ne (R.gb.2.1 n hnl) (Ne.symm hc))
    rw [htip, Complex.ofReal_im] at h2; exact lt_irrefl _ h2
  have hYe := real_of hLr
  set Y := (L.η n).re with hY
  have hxn : zipMap X (κ u) (Y : ℂ) ∉ X.η '' Icc 0 (κ u) := by
    rw [← hYe, later_tip R n]; exact off_past hX hn0 (by rw [hn]; exact htl)
  have hYσ : Y ∈ σ.ray := by
    obtain ⟨h2, -, h3⟩ := hch.slit.free_real hxn
    obtain ⟨s, hs⟩ := N19_2.exists_side h2
    have h4 := ((hch.bd hs).resolve_left hxn).2
    rw [← hYe, htip, Complex.ofReal_re, sub_zero] at h4
    have hx' : 0 < σ.sign * x := hx
    obtain rfl : s = σ := by
      cases s <;> cases σ <;> simp only [Side.sign] at h4 hx' <;> first | rfl | (exfalso; linarith)
    exact hs
  have hcL := zip_chart hR hn0 hnl
  have hbR : ∀ s ∈ Ioo a u, ∀ x' : ℝ, 0 < x' → (f ∘ zipMap X (κ u)) x' = value (A.run s) →
      ReadAt k g (f ∘ zipMap X (κ u)) (fun z => θ (zipMap X (κ u) z) + zipArg X (κ u) z) x' (lam k) := by
    intro s hs x' hx' he
    have hs1 : s < 1 := (hs.2.trans hu.2).trans ht1
    have hsI : s ∈ Ioc t₀ t₁ := ⟨ha.trans_lt hs.1, (hs.2.trans hu.2).le.trans ht.2⟩
    have hκ1 : κ a < κ s := h.clk.mono a ⟨ha, (hu.1.trans hu.2).le.trans ht.2⟩ s ⟨hsI.1.le, hsI.2⟩ hs.1 hs1
    have hκ2 : κ s < κ u := h.clk.mono s ⟨hsI.1.le, hsI.2⟩ u ⟨hu0.le, huI.2⟩ hs.2 hu1
    obtain ⟨j', hT1, hT2⟩ := N62_8Fin.rat_between hκ1
    have hrat' := h.test.rat j'
    set T := (j' : ℝ).toNNReal
    have hT0 : 0 < T := bot_le.trans_lt hT1
    have hTl : (T : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 (hT2.trans hκ2)).trans hUl
    obtain ⟨R', hRo', hR', -⟩ := hrat' hT0 hTl
    obtain ⟨m, hm⟩ : ∃ m, T + m = κ u := ⟨κ u - T, add_tsub_cancel_of_le (hT2.trans hκ2).le⟩
    obtain ⟨p, hp⟩ : ∃ p, T + p = κ s := ⟨κ s - T, add_tsub_cancel_of_le hT2.le⟩
    have hp0 : 0 < p := by
      by_contra hc
      rw [not_lt, nonpos_iff_eq_zero] at hc
      rw [hc, add_zero] at hp; exact hT2.ne hp
    have hpm : p < m := by rw [← hp, ← hm] at hκ2; exact lt_of_add_lt_add_left hκ2
    have h2 := h.up_of hsI hs1 (hfr s ⟨hs.1, (hs.2.trans hu.2).le⟩) (hup s ⟨hs.1, hs.2.trans hu.2⟩)
    have h3 : zipMap X (κ u) x' = X.η (κ s) := by
      have h4 : f (zipMap X (κ u) x') = f (X.η (κ s)) := by
        have h5 := h.run_eq ⟨hsI.1.le, hsI.2⟩ hs1
        rw [h5] at he; exact he
      refine h.pos.slit.single (hch.plate.maps (real_mem x')) (show (0 : ℝ) ≤ _ from h2.le) h4 ?_
      rw [h4]; exact h.pos.slit.disj _ h2
    obtain ⟨J, hJ, hxJ, h6⟩ := later_bank (k := k) (g := coordField hWin f θ (chi k) g) hX R' hR' (hp0.trans hpm)
      (later_le R' (by rw [hm]; exact hUl.le)) hRo' rfl (fun s' hs' => (hin _ (hT1.trans_le le_self_add)
        (by calc T + s' ≤ T + m := by gcongr; exact hs'.2
              _ = κ u := hm
              _ < κ t := hUt)).1) (by rw [hm]; exact hRd) ⟨hp0, hpm⟩ hx' (by rw [hm, hp]; exact h3)
    rw [hm] at h6
    refine ⟨J, hJ, hxJ, ?_⟩
    rw [← N27_4Fin.active_pocket hX hUl.le h.pos.plate k g]; exact h6
  have hbL : ∀ s ∈ Ioo a u, ∀ x' : ℝ, x' < 0 → (f ∘ zipMap X (κ u)) x' = value (A.run s) →
      ReadAt k g (f ∘ zipMap X (κ u)) (fun z => θ (zipMap X (κ u) z) + zipArg X (κ u) z) x' (-lam k) := by
    intro s hs x' hx' he
    have hs1 : s < 1 := (hs.2.trans hu.2).trans ht1
    have hsI : s ∈ Ioc t₀ t₁ := ⟨ha.trans_lt hs.1, (hs.2.trans hu.2).le.trans ht.2⟩
    have hκ1 : κ a < κ s := h.clk.mono a ⟨ha, (hu.1.trans hu.2).le.trans ht.2⟩ s ⟨hsI.1.le, hsI.2⟩ hs.1 hs1
    have hκ2 : κ s < κ u := h.clk.mono s ⟨hsI.1.le, hsI.2⟩ u ⟨hu0.le, huI.2⟩ hs.2 hu1
    obtain ⟨j', hT1, hT2⟩ := N62_8Fin.rat_between hκ1
    have hrat' := h.test.rat j'
    set T := (j' : ℝ).toNNReal
    have hT0 : 0 < T := bot_le.trans_lt hT1
    have hTl : (T : ℝ≥0∞) < X.life := (ENNReal.coe_lt_coe.2 (hT2.trans hκ2)).trans hUl
    obtain ⟨R', hRo', hR', -⟩ := hrat' hT0 hTl
    obtain ⟨m, hm⟩ : ∃ m, T + m = κ u := ⟨κ u - T, add_tsub_cancel_of_le (hT2.trans hκ2).le⟩
    obtain ⟨p, hp⟩ : ∃ p, T + p = κ s := ⟨κ s - T, add_tsub_cancel_of_le hT2.le⟩
    have hp0 : 0 < p := by
      by_contra hc
      rw [not_lt, nonpos_iff_eq_zero] at hc
      rw [hc, add_zero] at hp; exact hT2.ne hp
    have hpm : p < m := by rw [← hp, ← hm] at hκ2; exact lt_of_add_lt_add_left hκ2
    have h2 := h.up_of hsI hs1 (hfr s ⟨hs.1, (hs.2.trans hu.2).le⟩) (hup s ⟨hs.1, hs.2.trans hu.2⟩)
    have h3 : zipMap X (κ u) x' = X.η (κ s) := by
      have h4 : f (zipMap X (κ u) x') = f (X.η (κ s)) := by
        have h5 := h.run_eq ⟨hsI.1.le, hsI.2⟩ hs1
        rw [h5] at he; exact he
      refine h.pos.slit.single (hch.plate.maps (real_mem x')) (show (0 : ℝ) ≤ _ from h2.le) h4 ?_
      rw [h4]; exact h.pos.slit.disj _ h2
    obtain ⟨J, hJ, hxJ, h6⟩ := later_left (k := k) (g := coordField hWin f θ (chi k) g) hX R' hR' (hp0.trans hpm)
      (later_le R' (by rw [hm]; exact hUl.le)) hRo' rfl (fun s' hs' => (hin _ (hT1.trans_le le_self_add)
        (by calc T + s' ≤ T + m := by gcongr; exact hs'.2
              _ = κ u := hm
              _ < κ t := hUt)).1) (by rw [hm]; exact hRd) ⟨hp0, hpm⟩ hx' (by rw [hm, hp]; exact h3)
    rw [hm] at h6
    refine ⟨J, hJ, hxJ, ?_⟩
    rw [← N27_4Fin.active_pocket hX hUl.le h.pos.plate k g]; exact h6
  refine ⟨f ∘ zipMap X (κ u), fun z => θ (zipMap X (κ u) z) + zipArg X (κ u) z, zipMap L n, zipArg L n, L.η '' Icc 0 n, Y,
    ⟨(h.at_ huI hu1).slit, hbR, ?_, isCompact_Icc.image hR.cont, fun z hz => ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩, hbL⟩
  · -- the tip
    refine hcL.tip (by rw [zip_zero hR hn0 hnl]; exact hYe) (by rw [sub_zero]; exact hYσ) (record_free hR hn0 hnl hYσ hYe)
  · obtain ⟨s, hs, he⟩ := hz
    rcases hs.1.eq_or_lt with e | e
    · left
      rw [← e, R.gb.1.1] at he
      exact (Complex.ofReal_eq_zero.1 he.symm)
    rcases hs.2.eq_or_lt with e' | e'
    · right; rw [e', hYe] at he; exact (Complex.ofReal_injective he).symm
    exfalso
    have h2 := later_up hX R e (by
      refine (ENNReal.coe_le_coe.2 ?_).trans htl; rw [← hn]; gcongr) (hin (κ u + s) (hκa.trans_le le_self_add)
      (by rw [← hn]; gcongr)).1
    rw [he, Complex.ofReal_im] at h2; exact lt_irrefl _ h2
  · rintro _ ⟨s, hs, rfl⟩
    show ∃ s' ∈ Icc u t, f (zipMap X (κ u) (L.η s)) = _
    rw [later_tip R s]
    have h2 : ∃ s' ∈ Icc u t, κ s' = κ u + s := by
      rcases hs.2.eq_or_lt with e' | e'
      · exact ⟨t, ⟨hu.2.le, le_rfl⟩, by rw [e', hn]⟩
      rcases hs.1.eq_or_lt with e | e
      · exact ⟨u, ⟨le_rfl, hu.2.le⟩, by rw [← e, add_zero]⟩
      obtain ⟨-, s', hs', h3⟩ := hin (κ u + s) (hκa.trans_le le_self_add) (by rw [← hn]; gcongr)
      refine ⟨s', ⟨(h.clk.inv ⟨hu0.le, huI.2⟩ ⟨(ha.trans hs'.1.le), hs'.2.le.trans ht.2⟩ hu1 ?_).le, hs'.2.le⟩, h3⟩
      rw [h3]; exact lt_add_of_pos_right _ e
    obtain ⟨s', hs', h3⟩ := h2
    refine ⟨s', hs', ?_⟩
    rw [← h3, h.run_eq ⟨hu0.le.trans hs'.1, hs'.2.trans ht.2⟩ (hs'.2.trans_lt ht1)]; rfl
  · show f (zipMap X (κ t) z) = f (zipMap X (κ u) (zipMap L n z))
    rw [← hn]; exact congrArg f (zip_comp hX R hR hn0 hnl z hz)
  · obtain ⟨h2, h3⟩ := comp_aux hX R hR hnl z hz
    rw [hn] at h2 h3
    show θ (zipMap X (κ t) z) + zipArg X (κ t) z = θ (zipMap X (κ u) (zipMap L n z)) + zipArg X (κ u) (zipMap L n z) + zipArg L n z
    rw [h2, h3]; ring

/-- **The walk before a landing.** -/
theorem land_both (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) {a : ℝ} (ha0 : t₀ ≤ a) (hat : a < t)
    (hup' : ∀ s ∈ Ioo a t, A.run s ∈ half) (hfr : ∀ s ∈ Ioc a t, ¬ Hid S A t₀ s) :
    ∃ f' θ', Tip r σ (seen S A t) y f' θ' ∧ ∀ s₀ < t, ∃ u ∈ Ioo a t, s₀ < u ∧ ∃ h' η Φ ϕ Z Y, CutBoth k g r σ S A a t u f' θ' h' η Φ ϕ Z Y := by
  refine ⟨_, _, h.tip ht ht1 hy hσ (hfr t ⟨hat, le_rfl⟩), fun s₀ hs₀ => ?_⟩
  have h1 : max a s₀ < t := max_lt hat hs₀
  have h2 : t₀ ≤ max a s₀ := ha0.trans (le_max_left _ _)
  have h3 := h.clk.mono (max a s₀) ⟨h2, h1.le.trans ht.2⟩ t ⟨ht.1.le, ht.2⟩ h1 ht1
  obtain ⟨j, hT1, hT2⟩ := N62_8Fin.rat_between h3
  obtain ⟨u, hu, hj⟩ := h.clk.surj _ ((ENNReal.coe_lt_coe.2 hT2).trans_le (h.time_le ht ht1))
  rw [← hj] at hT1 hT2
  have hu1 : u < 1 := hu.2.trans_le h.clk.le_one
  have h4 := h.clk.inv ⟨h2, h1.le.trans ht.2⟩ ⟨hu.1, hu.2.le⟩ (h1.trans ht1) hT1
  have h5 := h.clk.inv ⟨hu.1, hu.2.le⟩ ⟨ht.1.le, ht.2⟩ hu1 hT2
  have h6 : u ∈ Ioo a t := ⟨(le_max_left _ _).trans_lt h4, h5⟩
  exact ⟨u, h6, (le_max_right _ _).trans_lt h4, h.cut_both ha0 ht ht1 hy hσ hup' hfr h6 hj⟩

end Flow0

end IGBlueprint.Lib.N65_4Fin
