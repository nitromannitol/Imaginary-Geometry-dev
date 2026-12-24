import IGBlueprint.Lib.N78_MvqGlu

/-!
# Node 78.1, `CornerStep`: the chart on the right side runs along the line `L`

`along`: near the merge point the chart `F` runs backward along `L`; to the right this is seen by the chart `φ` of the cusp, to the left by the window at the
right bank of `Y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem close_mono {g : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Icc a b)) (hm : StrictMonoOn g (Ioo a b)) : StrictMonoOn g (Icc a b) := by
  have h1 : ∀ x ∈ Icc a b, ∀ z ∈ Ioo a b, x < z → g x ≤ g z := fun x hx z hz h => by
    have hnb : (𝓝[Ioo x z] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo h.ne]; exact ⟨le_rfl, h.le⟩)
    refine le_of_tendsto ((hc x hx).mono_left (nhdsWithin_mono _ fun w (hw : w ∈ Ioo x z) => ⟨hx.1.trans hw.1.le, hw.2.le.trans hz.2.le⟩)) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (hm ⟨hx.1.trans_lt hw.1, hw.2.trans hz.2⟩ hz hw.2).le
  have h2 : ∀ x ∈ Icc a b, ∀ z ∈ Ioo a b, z < x → g z ≤ g x := fun x hx z hz h => by
    have hnb : (𝓝[Ioo z x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo h.ne]; exact ⟨h.le, le_rfl⟩)
    refine ge_of_tendsto ((hc x hx).mono_left (nhdsWithin_mono _ fun w (hw : w ∈ Ioo z x) => ⟨hz.1.le.trans hw.1.le, hw.2.le.trans hx.2⟩)) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (hm hz ⟨hz.1.trans hw.1, hw.2.trans_le hx.2⟩ hw.1).le
  intro x hx y hy h
  obtain ⟨x', h3, h4⟩ := exists_between h
  obtain ⟨y', h5, h6⟩ := exists_between h4
  have hx' : x' ∈ Ioo a b := ⟨hx.1.trans_lt h3, h4.trans_le hy.2⟩
  have hy' : y' ∈ Ioo a b := ⟨hx'.1.trans h5, h6.trans_le hy.2⟩
  exact (h1 x hx x' hx' h3).trans_lt ((hm hx' hy' h5).trans_le (h2 y hy y' hy' h6))

theorem run_inv {c : Curve} {a b : ℝ} (hi : InjOn c.run (Icc a b)) :
    ∃ G : Sph → ℝ, ContinuousOn G (c.run '' Icc a b) ∧ (∀ v ∈ Icc a b, G (c.run v) = v) ∧ ∀ z ∈ c.run '' Icc a b, G z ∈ Icc a b ∧ c.run (G z) = z := by
  have hl : ∀ v ∈ Icc a b, Function.invFunOn c.run (Icc a b) (c.run v) = v := fun v hv => hi.leftInvOn_invFunOn hv
  refine ⟨Function.invFunOn c.run (Icc a b), continuousOn_iff_isClosed.2 fun B hB => ⟨c.run '' (Icc a b ∩ B), ?_, ?_⟩, hl,
    fun z hz => ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩⟩
  · exact ((isCompact_Icc.inter_right hB).image (N17_2Window.continuous_run c)).isClosed
  · ext x
    constructor
    · rintro ⟨h1, v, hv, rfl⟩
      exact ⟨⟨v, ⟨hv, by rw [mem_preimage, hl v hv] at h1; exact h1⟩, rfl⟩, ⟨v, hv, rfl⟩⟩
    · rintro ⟨⟨v, hv, rfl⟩, h2⟩
      exact ⟨by rw [mem_preimage, hl v hv.1]; exact hv.2, h2⟩

variable {L : Curve} {F φ ψ₂ : ℂ → ℂ} {Tμ Tκ : ℝ → ℂ} {τ' : ℝ → ℝ} {t x₀ y w₀ δ η : ℝ}

/-- **The chart on the right side runs backward along `L` near the merge point.** -/
theorem along (hinj : InjOn L.run (Icc t 1)) (ht : 0 ≤ t) (hδ : 0 < δ) (hη : 0 < η)
    (a1 : Tμ x₀ = y) (a2 : ContinuousOn Tμ (Ioo (x₀ - δ) (x₀ + δ))) (a3 : StrictMonoOn (fun x => (Tμ x).re) (Ioo x₀ (x₀ + δ)))
    (a4 : ∀ x ∈ Ioo x₀ (x₀ + δ), (Tμ x).im = 0) (a5 : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), φ x = F (Tμ x))
    (a6 : ContinuousOn τ' (Ioo x₀ (x₀ + δ))) (a7 : StrictAntiOn τ' (Ioo x₀ (x₀ + δ))) (a8 : ∀ x ∈ Ioo x₀ (x₀ + δ), τ' x ∈ I ∧ pt (φ x) = L.run (τ' x))
    (a9 : Tendsto τ' (𝓝[>] x₀) (𝓝 t))
    (b1 : Tκ w₀ = y) (b2 : ContinuousOn Tκ (Ioo (w₀ - η) (w₀ + η))) (b3 : StrictMonoOn (fun x => (Tκ x).re) (Ioo (w₀ - η) w₀))
    (b4 : ∀ x ∈ Ioo (w₀ - η) w₀, (Tκ x).im = 0) (b5 : ∀ x ∈ Ioo (w₀ - η) (w₀ + η), ψ₂ x = F (Tκ x))
    (b6 : ∀ x ∈ Ioo (w₀ - η) w₀, pt (ψ₂ x) ∈ L.run '' Icc t 1) (b7 : InjOn (fun x : ℝ => ψ₂ x) (Ioc (w₀ - η) w₀))
    (b8 : ContinuousOn (fun x : ℝ => ψ₂ x) (Ioo (w₀ - η) (w₀ + η))) (b9 : pt (ψ₂ w₀) = L.run t) (ht1 : t ≤ 1) :
    ∃ r > 0, ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo (y - r) (y + r)) ∧ StrictAntiOn τ (Ioo (y - r) (y + r)) ∧
      ∀ x ∈ Ioo (y - r) (y + r), τ x ∈ I ∧ pt (F x) = L.run (τ x) := by
  have ofR : ∀ {w : ℂ}, w.im = 0 → ((w.re : ℝ) : ℂ) = w := fun h => Complex.ext (by simp) (by simp [h])
  -- to the right
  have hab : x₀ < x₀ + δ / 2 := by linarith
  have s1 : Icc x₀ (x₀ + δ / 2) ⊆ Ioo (x₀ - δ) (x₀ + δ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have s2 : Ioc x₀ (x₀ + δ / 2) ⊆ Ioo x₀ (x₀ + δ) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have k2 : ContinuousOn (fun x => (Tμ x).re) (Icc x₀ (x₀ + δ / 2)) := Complex.continuous_re.comp_continuousOn (a2.mono s1)
  have k1 := close_mono k2 (a3.mono (Ioo_subset_Ioc_self.trans s2))
  obtain ⟨T₀, c1, c2, c3, c4⟩ := end_mono (m := fun x => -τ' x) (a := x₀) (b := x₀ + δ / 2) (y := -t) (fun x hx z hz h => neg_lt_neg (a7 (s2 hx) (s2 hz) h))
    (a6.mono s2).neg a9.neg hab
  have k5 : ∀ x ∈ Icc x₀ (x₀ + δ / 2), -T₀ x ∈ I ∧ pt (F (((Tμ x).re : ℝ) : ℂ)) = L.run (-T₀ x) := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · subst h
      have : φ x₀ = F y := by rw [a5 x₀ (s1 hx), a1]
      have h2 : ψ₂ w₀ = F y := by rw [b5 w₀ ⟨by linarith, by linarith⟩, b1]
      rw [c1, neg_neg, a1, Complex.ofReal_re, ← h2]
      exact ⟨⟨ht, ht1⟩, b9⟩
    · have hx' : x ∈ Ioc x₀ (x₀ + δ / 2) := ⟨h, hx.2⟩
      rw [c2 x hx', neg_neg, ofR (a4 x (s2 hx')), ← a5 x (s1 hx)]
      exact a8 x (s2 hx')
  -- to the left
  have hab' : w₀ - η / 2 < w₀ := by linarith
  have s3 : Icc (w₀ - η / 2) w₀ ⊆ Ioo (w₀ - η) (w₀ + η) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have s4 : Icc (w₀ - η / 2) w₀ ⊆ Ioc (w₀ - η) w₀ := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have j2 : ContinuousOn (fun x => (Tκ x).re) (Icc (w₀ - η / 2) w₀) := Complex.continuous_re.comp_continuousOn (b2.mono s3)
  have j1 := close_mono j2 (b3.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  obtain ⟨G, g1, g2, g3⟩ := run_inv hinj
  have hmem : MapsTo (fun x : ℝ => pt (ψ₂ x)) (Icc (w₀ - η / 2) w₀) (L.run '' Icc t 1) := fun x hx => by
    rcases hx.2.eq_or_lt with h | h
    · subst h; exact ⟨t, ⟨le_rfl, ht1⟩, b9.symm⟩
    · exact b6 x ⟨by linarith [hx.1], h⟩
  have j4 : ContinuousOn (fun x : ℝ => G (pt (ψ₂ x))) (Icc (w₀ - η / 2) w₀) := g1.comp (OnePoint.continuous_coe.comp_continuousOn (b8.mono s3)) hmem
  have e4 : G (pt (ψ₂ w₀)) = t := by rw [b9]; exact g2 t ⟨le_rfl, ht1⟩
  have j3 : StrictAntiOn (fun x : ℝ => G (pt (ψ₂ x))) (Icc (w₀ - η / 2) w₀) := by
    have hi : InjOn (fun x : ℝ => G (pt (ψ₂ x))) (Icc (w₀ - η / 2) w₀) := fun x hx z hz h => b7 (s4 hx) (s4 hz) (OnePoint.coe_injective (by
      have h1 := (g3 _ (hmem hx)).2
      have h2 := (g3 _ (hmem hz)).2
      simp only at h
      exact h1.symm.trans (h ▸ h2)))
    rcases j4.strictMonoOn_of_injOn_Icc' hab'.le hi with h | h
    · have h3 := h ⟨le_rfl, hab'.le⟩ ⟨hab'.le, le_rfl⟩ hab'
      simp only [e4] at h3
      exact absurd (g3 _ (hmem ⟨le_rfl, hab'.le⟩)).1.1 (not_le.2 h3)
    · exact h
  have j5 : ∀ x ∈ Icc (w₀ - η / 2) w₀, G (pt (ψ₂ x)) ∈ I ∧ pt (F (((Tκ x).re : ℝ) : ℂ)) = L.run (G (pt (ψ₂ x))) := fun x hx => by
    obtain ⟨h1, h2⟩ := g3 _ (hmem hx)
    refine ⟨⟨ht.trans h1.1, h1.2⟩, ?_⟩
    rw [h2]
    have h3 : (Tκ x).im = 0 := by
      rcases hx.2.eq_or_lt with h | h
      · subst h; rw [b1]; simp
      · exact b4 x ⟨by linarith [hx.1], h⟩
    rw [ofR h3, ← b5 x (s3 hx)]
  obtain ⟨h1, h2, τ, h3, h4, h5⟩ := glue (f := fun x : ℝ => pt (F x)) (T₁ := fun x => -T₀ x) (t := t) (y := y) hab hab' k1 k2
    (fun x hx z hz h => neg_lt_neg (c3 hx hz h)) c4.neg k5 (by simp [a1]) (by simp [c1]) j1 j2 j3 j4 j5 (by simp [b1]) e4
  set A := (Tκ (w₀ - η / 2)).re
  set B := (Tμ (x₀ + δ / 2)).re
  have hs : Ioo (y - min (y - A) (B - y)) (y + min (y - A) (B - y)) ⊆ Icc A B := fun x hx => by
    have m1 := min_le_left (y - A) (B - y)
    have m2 := min_le_right (y - A) (B - y)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨min (y - A) (B - y), lt_min (by linarith) (by linarith), τ, h3.mono hs, h4.mono hs, fun x hx => h5 x (hs hx)⟩

end IGBlueprint.Lib.N78_Mvq
