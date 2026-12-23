import IGBlueprint.Lib.N14_1FinTrcChnArcSep

/-!
# A cut in the chart of a slit

`κ` is a crosscut of the half plane whose first end is on the ray of the side `j`, beyond the slit; `κ τ` is its first point on the slit.
`lift_cut`: read in the chart of the slit the part up to `τ` is a crosscut with both ends on the ray of the side `j`. The foot is on the right bank
since `0` and `∞` are joined off the cut (`Q`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not half_cases isOpen_half half_conn pole_not)

local notation "I" => unitInterval

variable {Z : SphereMap} {S : ℝ → Sph} {κ : ℝ → ℂ} {y₁ y₀ : ℝ} {j : Side}

theorem Slt.closedS (h : Slt Z S) : IsClosed (S '' I) := (isCompact_Icc.image_of_continuousOn h.scont).isClosed

/-- Near a free value of the bank all points of the half plane are in the domain. -/
theorem Slt.near (h : Slt Z S) {i : Side} {x y : ℝ} (_ : x ∈ i.ray) (e : Z (realPt x) = realPt y) (hn : realPt y ∉ S '' I) :
    ∀ᶠ p in 𝓝 (realPt y), p ∈ half → p ∈ Z '' half := by
  obtain ⟨V, hV, hyV, hVO, hVc⟩ := half_conn (realPt y) h.closedS.isOpen_compl hn
  have h2 : ContinuousWithinAt Z half (realPt x) := (h.zp.cont _ (real_closed x)).mono subset_closure
  have h3 : ∀ᶠ p in 𝓝[half] (realPt x), Z p ∈ V := h2.eventually (by rw [e]; exact hV.mem_nhds hyV)
  have : (𝓝[half] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closed x)
  obtain ⟨p, hp, hpH⟩ := (h3.and self_mem_nhdsWithin).exists
  have h4 := h.fill (V ∩ half) hVc inter_subset_right (fun q hq => hVO hq.1) ⟨Z p, ⟨hp, h.zp.up hpH⟩, p, hpH, rfl⟩
  filter_upwards [hV.mem_nhds hyV] with q hq hq' using h4 ⟨hq, hq'⟩

theorem side_ne {i j : Side} (h : i ≠ j) : i = j.opp := by cases i <;> cases j <;> simp_all [Side.opp]

theorem opp_zero {i : Side} {b c : ℝ} (hb : b ∈ i.ray) (hc : c ∈ i.opp.ray) : (0 : ℝ) ∈ uIoo b c := by
  have e : (0 : ℝ) ∈ uIoo b c ↔ min b c < 0 ∧ 0 < max b c := Iff.rfl
  rw [e, min_lt_iff, lt_max_iff]
  cases i <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hb hc
  · exact ⟨.inl (by linarith), .inr (by linarith)⟩
  · exact ⟨.inr (by linarith), .inl (by linarith)⟩

theorem lift_cut (hZ : Slt Z S) (h : Cx κ y₁ y₀) (hy : y₁ ∈ j.ray) (hfree : ∀ y' ∈ j.ray, |y₁| ≤ |y'| → realPt y' ∉ S '' I) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hhit : pt (κ τ) ∈ S '' I) (hno : ∀ r ∈ Ico 0 τ, pt (κ r) ∉ S '' I) (htip : pt (κ τ) ≠ S 1)
    (hQ : ∃ Q : Set Sph, IsPreconnected Q ∧ Q ⊆ closure half ∧ pt 0 ∈ Q ∧ pole ∈ Q ∧ ∀ p ∈ Q, ∀ t ∈ I, Z p ≠ pt (κ t)) :
    ∃ (κ' : ℝ → ℂ) (b c : ℝ), Sct j κ' b c ∧ (∀ t ∈ I, Z (pt (κ' t)) = pt (κ (τ * t))) ∧ Z (realPt b) = realPt y₁ := by
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hm : MapsTo (fun t : ℝ => τ * t) I I := fun t ht => ⟨mul_nonneg hτ.1.le ht.1, by nlinarith [hτ.1, hτ.2, ht.1, ht.2]⟩
  have hγ : ContinuousOn (fun t => pt (κ (τ * t))) I := OnePoint.continuous_coe.comp_continuousOn (h.cont.comp (by fun_prop) hm)
  have hup : ∀ t ∈ Ioo (0 : ℝ) 1, pt (κ (τ * t)) ∈ half := fun t ht =>
    ⟨_, h.up _ ⟨mul_pos hτ.1 ht.1, by nlinarith [hτ.1, hτ.2, ht.1, ht.2]⟩, rfl⟩
  have e0 : pt (κ (τ * 0)) = realPt y₁ := by rw [mul_zero, h.zero]; rfl
  have hn₁ := hfree y₁ hy le_rfl
  obtain ⟨x, hx, ex⟩ := hZ.att j y₁ hy hfree
  -- the open part is in the domain
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, pt (κ (τ * t)) ∈ Z '' half := by
    have h1 := hZ.fill ((fun t => pt (κ (τ * t))) '' Ioo 0 1) (isPreconnected_Ioo.image _ (hγ.mono Ioo_subset_Icc_self)) (by
      rintro _ ⟨t, ht, rfl⟩; exact hup t ht) (by
      rintro _ ⟨t, ht, rfl⟩; exact hno _ ⟨mul_nonneg hτ.1.le ht.1.le, by nlinarith [hτ.1, ht.2]⟩) (by
      have h2 : Tendsto (fun t => pt (κ (τ * t))) (𝓝[Ioo 0 1] 0) (𝓝 (realPt y₁)) := by
        have := (hγ 0 i0).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
        rw [← e0]; exact this
      have h3 := h2.eventually (hZ.near hx ex hn₁)
      have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact i0
      obtain ⟨t, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
      exact ⟨_, ⟨t, h5, rfl⟩, h4 (hup t h5)⟩)
    exact fun t ht => h1 ⟨t, ht, rfl⟩
  obtain ⟨β, bc, bv, bh⟩ := hZ.zp.lift zero_lt_one hγ hin
  -- the ends are real
  have hend : ∀ t ∈ I, pt (κ (τ * t)) ∉ Z '' half → ∃ (i : Side) (r : ℝ), r ∈ i.ray ∧ β t = realPt r := fun t ht hn => by
    obtain ⟨h1, h2⟩ := bv t ht
    rcases half_cases h1 with h3 | h3 | ⟨r, h3⟩
    · exact absurd ⟨_, h3, h2⟩ hn
    · rw [h3, hZ.inf] at h2; exact absurd h2.symm (OnePoint.coe_ne_infty _)
    · rcases N14_1FinTrcFwd.ray_or r .left with rfl | h4 | h4
      · rw [h3, show (realPt 0 : Sph) = pt 0 by simp [realPt], hZ.tip] at h2
        have h5 : pt (κ (τ * t)) ∈ S '' I := h2 ▸ ⟨1, i1, rfl⟩
        rcases ht.2.eq_or_lt with rfl | h6
        · rw [mul_one] at h2; exact absurd h2.symm htip
        · exact absurd h5 (hno _ ⟨mul_nonneg hτ.1.le ht.1, by nlinarith [hτ.1]⟩)
      · exact ⟨_, r, h4, h3⟩
      · exact ⟨_, r, h4, h3⟩
  obtain ⟨i, b, hb, eb⟩ := hend 0 i0 (by rw [e0]; rintro ⟨p, hp, e⟩; exact real_not y₁ (e ▸ hZ.zp.up hp))
  obtain ⟨i', c, hc, ec⟩ := hend 1 i1 (by rw [mul_one]; rintro ⟨p, hp, e⟩; exact hZ.off p hp (e ▸ hhit))
  have vb : Z (realPt b) = realPt y₁ := by rw [← eb, (bv 0 i0).2, e0]
  have vc : Z (realPt c) = pt (κ τ) := by rw [← ec, (bv 1 i1).2, mul_one]
  have hij : i = j := by
    rcases hZ.bd i b hb with h1 | ⟨y, h1, h2, -⟩
    · exact absurd (vb ▸ h1) hn₁
    · rw [← N7_3Fin.realPt_inj (vb.symm.trans h2)] at h1
      by_contra hne
      rw [side_ne hne] at h1
      have := N14_1FinTrcFwd.ray_mul hy h1
      nlinarith [mul_self_nonneg y₁]
  subst hij
  have hnp : ∀ t ∈ I, β t ≠ pole := fun t ht e => by
    have h2 := (bv t ht).2; rw [e, hZ.inf] at h2; exact absurd h2.symm (OnePoint.coe_ne_infty _)
  have hpv : ∀ t ∈ I, pt (value (β t)) = β t := fun t ht => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hnp t ht); rw [← hz]; rfl
  have hCx : Cx (fun t => value (β t)) b c := by
    refine ⟨(N10_8Fin.Wc.value_cont (K := {pole}ᶜ) (by simp)).comp bc fun t ht => hnp t ht, fun s hs t ht e => ?_, ?_, ?_, fun t ht => ?_⟩
    · have h2 : β s = β t := by rw [← hpv s hs, ← hpv t ht]; exact congrArg pt e
      have h3 := (bv s hs).2.symm.trans ((congrArg Z h2).trans (bv t ht).2)
      exact mul_left_cancel₀ hτ.1.ne' (h.inj (hm hs) (hm ht) (OnePoint.coe_injective h3))
    · show value (β 0) = _; rw [eb]; rfl
    · show value (β 1) = _; rw [ec]; rfl
    · have h2 := bh t ht
      rw [← hpv t ⟨ht.1.le, ht.2.le⟩] at h2
      exact N17_2Chart.mem_half.1 h2
  have hval : ∀ t ∈ I, Z (pt (value (β t))) = pt (κ (τ * t)) := fun t ht => by rw [hpv t ht]; exact (bv t ht).2
  -- the foot is on the same bank
  have hci : i' = i := by
    by_contra hne
    rw [side_ne hne] at hc
    obtain ⟨Q, q1, q2, q3, q4, q5⟩ := hQ
    refine (sep_real hCx (opp_zero hb hc) q1 q2 ?_ (by rwa [show (realPt 0 : Sph) = pt 0 by simp [realPt]])).1 q4
    rintro p hp ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact q5 _ hp _ (hm ht) (hval t ht)
  subst hci
  refine ⟨_, b, c, ⟨hCx.cont, hCx.inj, hCx.zero, hCx.one, hCx.up, hb, hc, ?_⟩, hval, vb⟩
  by_contra hle
  obtain ⟨u, hu, e⟩ := hhit
  obtain ⟨u', hu', e'⟩ := hZ.ord i' c b hc hb (not_lt.1 hle) u hu (vc.trans e.symm)
  exact hn₁ (by rw [← vb, e']; exact ⟨u', ⟨hu.1.trans hu'.1, hu'.2⟩, rfl⟩)

end IGBlueprint.Lib.N14_1FinTrc
