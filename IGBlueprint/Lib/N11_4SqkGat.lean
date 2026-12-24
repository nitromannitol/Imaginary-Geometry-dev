import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.N11_4TfhRom

/-! # Node 11.4, the middle of a walk, `RoomStep`: the gate of a disc in a chart with four corners

`ext`: the outer part of the line. `good_gate`: a disc which keeps off the outer part and whose inner half disc holds `[q₁, q₂]` gives a good gate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Sqk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N11_4Rga (lsph)
open IGBlueprint.Lib.N11_4Avg (Dsc rgate inr clear_flip)
open IGBlueprint.Lib.N11_4Tfh (nul nul_marks lf rt rr rr_mem line_mono line_eq lsph_real real_ball gate_mem arch_of ray_conn)

variable {N C : Set Sph} {a b : Curve} {g : SphereMap} {O : Region} {p₁ q₁ q₂ p₂ : ℝ}

theorem cut_half (h : O ⊆ (cutOf N C a b)ᶜ) : O ⊆ half := fun p hp => by
  by_contra hn
  exact h hp (Or.inl (Or.inl (Or.inl (Or.inl hn))))

/-- The chart as a chord. -/
theorem ch_good (hO : O ⊆ half) (hg : Extended g half O) : (⟨nul, g⟩ : ChordData).good := by
  have e : g '' half = O := hg.1.2.2.1.image_eq
  refine ⟨N4_6.ready_one Side.right (by norm_num), ?_, ?_⟩
  · show Extended g half (g '' half)
    rw [e]; exact hg
  · show g '' half ⊆ half
    rw [e]; exact hO

theorem ch_zp (hO : O ⊆ half) (hg : Extended g half O) : Zp g := N11_4Rga.zp_of_good (ch_good hO hg)

/-- The outer part of the line. -/
def outS (p₁ p₂ : ℝ) : Set Sph := insert pole (realPt '' {y | y ≤ p₁ ∨ p₂ ≤ y})

theorem out_pole : pole ∈ outS p₁ p₂ := mem_insert _ _
theorem out_real {y : ℝ} (h : y ≤ p₁ ∨ p₂ ≤ y) : realPt y ∈ outS p₁ p₂ := Or.inr ⟨y, h, rfl⟩

theorem out_half : outS p₁ p₂ ⊆ closure half := by
  rintro _ (rfl | ⟨y, -, rfl⟩)
  · exact N17_2Chart.pole_mem
  · exact N7_3Fin.realPt_mem y

theorem out_conn : IsPreconnected (outS p₁ p₂) := by
  have h := (ray_conn (-1) p₁ (Or.inr rfl)).union pole (mem_insert _ _) (mem_insert _ _) (ray_conn 1 p₂ (Or.inl rfl))
  have e : outS p₁ p₂ = insert pole ((fun x : ℝ => realPt (p₁ + -1 * x)) '' Ici 0) ∪ insert pole ((fun x : ℝ => realPt (p₂ + 1 * x)) '' Ici 0) := by
    ext r
    constructor
    · rintro (rfl | ⟨y, h | h, rfl⟩)
      · exact Or.inl (mem_insert _ _)
      · exact Or.inl (Or.inr ⟨p₁ - y, mem_Ici.2 (by linarith), by show realPt (p₁ + -1 * (p₁ - y)) = _; congr 1; ring⟩)
      · exact Or.inr (Or.inr ⟨y - p₂, mem_Ici.2 (by linarith), by show realPt (p₂ + 1 * (y - p₂)) = _; congr 1; ring⟩)
    · rintro ((rfl | ⟨x, hx, rfl⟩) | (rfl | ⟨x, hx, rfl⟩))
      · exact out_pole
      · exact out_real (Or.inl (by have := mem_Ici.1 hx; linarith))
      · exact out_pole
      · exact out_real (Or.inr (by have := mem_Ici.1 hx; linarith))
  rw [e]; exact h

/-- **The gate of a disc is good.** -/
theorem good_gate (F : Face N C a b) (hO : O ⊆ (cutOf N C a b)ᶜ) (hg : Extended g half O) (Q : Quad N C a b g p₁ q₁ q₂ p₂) (hp : 0 ≤ p₁)
    {L : ℂ → ℂ} {ρ α δ : ℝ} (D : Dsc L) (hρ : 0 < ρ) (hα : 0 < α) (hα1 : α ≤ 1) (hout : ρ * Real.exp (4 * Real.pi * α) < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hoff : Disjoint (outS p₁ p₂) (lsph L '' ball 0 1)) (hold : ∀ y ∈ Icc q₁ q₂, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ < inr ρ α ∧ lsph L w = realPt y) (hw : δ ≤ α)
    (hd : δ ≤ ‖deriv (localCoord g) (L (ρ * I))‖ * (‖deriv L (ρ * I)‖ * (ρ * Real.pi)) / ‖localCoord g (L (ρ * I))‖) :
    Good N C a b δ (g ∘ rgate L ρ α) := by
  have hin := fun t ht => rr_mem (t := t) hρ hα hout ht
  have m1 : ∀ t ∈ Icc (-4 : ℝ) 4, -rr ρ α t ∈ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [(hin t ht).2.1], by linarith [(hin t ht).1]⟩
  have m2 : ∀ t ∈ Icc (-4 : ℝ) 4, rr ρ α t ∈ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [(hin t ht).1], (hin t ht).2.1⟩
  have hρ1 : ρ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hρ.le (Real.one_le_exp (by positivity))) hout
  have mono := line_mono D
  have hOh := cut_half hO
  have good := ch_good hOh hg
  have zp := ch_zp hOh hg
  have ar := arch_of D hρ hα hout
  have notW : ∀ x ∈ Ioo (-1 : ℝ) 1, p₁ < (L x).re ∧ (L x).re < p₂ := fun x hx => by
    have h1 : realPt (L x).re ∉ outS p₁ p₂ := fun h => disjoint_left.1 hoff h ⟨x, real_ball hx, lsph_real D hx⟩
    exact ⟨not_le.1 fun h => h1 (out_real (Or.inl h)), not_le.1 fun h => h1 (out_real (Or.inr h))⟩
  have held : ∀ y ∈ Icc q₁ q₂, ∃ x : ℝ, |x| < inr ρ α ∧ x ∈ Ioo (-1 : ℝ) 1 ∧ (L x).re = y := fun y hy => by
    obtain ⟨w, h1, h2, h3⟩ := hold y hy
    have h4 : ‖w‖ < 1 := h2.trans ((N11_4Avg.inr_lt hρ hα).trans hρ1)
    have e : L w = (y : ℂ) := OnePoint.coe_injective h3
    have h5 : w.im = 0 := le_antisymm (not_lt.1 fun h => by
      have := (D.up w (mem_ball_zero_iff.2 h4)).2 h
      rw [e, ofReal_im] at this
      exact lt_irrefl _ this) h1
    have e1 : w = (w.re : ℂ) := Complex.ext rfl (by rw [h5, ofReal_im])
    rw [e1, norm_real, Real.norm_eq_abs] at h2 h4
    exact ⟨w.re, h2, abs_lt.1 h4, by rw [← e1, e, ofReal_re]⟩
  have aL : ∀ t ∈ Icc (-4 : ℝ) 4, lf L ρ α t ∈ Ioo p₁ q₁ := fun t ht => by
    obtain ⟨x, h1, h2, h3⟩ := held q₁ ⟨le_rfl, Q.le⟩
    refine ⟨(notW _ (m1 t ht)).1, ?_⟩
    rw [← h3]
    exact mono (m1 t ht) h2 (by linarith [(abs_lt.1 h1).1, (hin t ht).2.2])
  have bR : ∀ t ∈ Icc (-4 : ℝ) 4, rt L ρ α t ∈ Ioo q₂ p₂ := fun t ht => by
    obtain ⟨x, h1, h2, h3⟩ := held q₂ ⟨Q.le, le_rfl⟩
    refine ⟨?_, (notW _ (m2 t ht)).2⟩
    rw [← h3]
    exact mono h2 (m2 t ht) (by linarith [(abs_lt.1 h1).2, (hin t ht).2.2])
  have clr : ∀ z ∈ long, rgate L ρ α z ∈ closure half := fun z hz => by
    obtain ⟨w, e, h1, h2⟩ := gate_mem (L := L) hρ hα hout hz
    rw [e]; exact D.scl h2 h1
  have h0 : pt 0 ∉ lsph L '' ball 0 1 := disjoint_left.1 hoff (by
    rw [← N7_3Fin.realPt_zero]; exact out_real (Or.inl hp))
  have cw : clearW (rgate L ρ α) ⟨nul, g⟩ δ := by
    refine clear_flip (D.clear hρ hρ1 hα hα1 hout good h0 (fun w _ _ hw x e hx => h0 ⟨w, mem_ball_zero_iff.2 hw, ?_⟩) (by rwa [min_eq_left hδ1]) hd)
    show pt (L w) = _
    rw [e, nul_marks hx, ofReal_zero]
  obtain ⟨-, -, c3, -, e, he, c5, c6⟩ := cw
  obtain ⟨s₀, s₁, hs, A, A1, A2, A3⟩ := Q.left
  obtain ⟨t₀, t₁, ht, B, B1, B2, B3⟩ := Q.right
  have mid : ∀ z ∈ long, z.im ∈ Ioo (0 : ℝ) 1 → rgate L ρ α z ∈ half := fun z hz h => ar.maps z hz h
  have low : ∀ z ∈ long, z.im = 0 → rgate L ρ α z = realPt (lf L ρ α z.re) := fun z hz h => by
    have : z = ⟨z.re, 0⟩ := Complex.ext rfl h
    rw [this]; exact ar.left _ (abs_le.1 hz.1)
  have upp : ∀ z ∈ long, z.im = 1 → rgate L ρ α z = realPt (rt L ρ α z.re) := fun z hz h => by
    have : z = ⟨z.re, 1⟩ := Complex.ext rfl h
    rw [this]; exact ar.right _ (abs_le.1 hz.1)
  have sI : ∀ x ∈ Ioo p₁ q₁, A x ∈ unitInterval := fun x hx => ⟨hs.lo.trans (A2 hx).1.le, (A2 hx).2.le.trans hs.hi⟩
  have tI : ∀ x ∈ Ioo q₂ p₂, B x ∈ unitInterval := fun x hx => ⟨ht.lo.trans (B2 hx).1.le, (B2 hx).2.le.trans ht.hi⟩
  have ne : ∀ x ∈ Ioo p₁ q₁, ∀ x' ∈ Ioo q₂ p₂, g (realPt x) ≠ g (realPt x') := fun x hx x' hx' e => by
    have h1 : g (realPt x) ∈ a.trace := by rw [A3 x hx]; exact mem_image_of_mem _ (sI x hx)
    have h2 : g (realPt x) ∈ b.trace := by rw [e, B3 x' hx']; exact mem_image_of_mem _ (tI x' hx')
    have h3 := F.meet ⟨h1, h2⟩
    rw [A3 x hx] at h3
    exact hs.off _ (A2 hx) (Or.inr h3)
  have hcase : ∀ z ∈ long, z.im = 0 ∨ z.im = 1 ∨ z.im ∈ Ioo (0 : ℝ) 1 := fun z hz => by
    rcases hz.2.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hz.2.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have key : ∀ z ∈ long, ∀ w ∈ long, g (rgate L ρ α z) = g (rgate L ρ α w) → rgate L ρ α z = rgate L ρ α w := fun z hz w hw e => by
    have hz4 : z.re ∈ Icc (-4 : ℝ) 4 := abs_le.1 hz.1
    have hw4 : w.re ∈ Icc (-4 : ℝ) 4 := abs_le.1 hw.1
    rcases hcase w hw with h | h | h
    · rcases hcase z hz with h' | h' | h'
      · rw [low z hz h', low w hw h] at e ⊢
        rw [A3 _ (aL _ hz4), A3 _ (aL _ hw4)] at e
        rw [A1.injOn (aL _ hz4) (aL _ hw4) (F.arc₁.simple (sI _ (aL _ hz4)) (sI _ (aL _ hw4)) e)]
      · rw [upp z hz h', low w hw h] at e
        exact absurd e.symm (ne _ (aL _ hw4) _ (bR _ hz4))
      · exact (zp.uni _ (clr w hw) _ (mid z hz h') e.symm).symm
    · rcases hcase z hz with h' | h' | h'
      · rw [low z hz h', upp w hw h] at e
        exact absurd e (ne _ (aL _ hz4) _ (bR _ hw4))
      · rw [upp z hz h', upp w hw h] at e ⊢
        rw [B3 _ (bR _ hz4), B3 _ (bR _ hw4)] at e
        rw [B1.injOn (bR _ hz4) (bR _ hw4) (F.arc₂.simple (tI _ (bR _ hz4)) (tI _ (bR _ hw4)) e)]
      · exact (zp.uni _ (clr w hw) _ (mid z hz h') e.symm).symm
    · exact zp.uni _ (clr z hz) _ (mid w hw h) e
  have he0 : 0 < e := by
    have := he.1; rw [min_eq_left hδ1] at this; linarith
  have hst : ∀ z : ℂ, |z.re| < 4 * e ∧ z.im ∈ Ioo (0 : ℝ) 1 → N11_4.stretch e z ∈ rect := fun z hz => ⟨by
    show |z.re / e| < 4
    rw [abs_div, abs_of_pos he0, div_lt_iff₀ he0]; exact hz.1, hz.2⟩
  refine ⟨zp.cont.comp ar.cont clr, fun z hz w hw e => ar.inj hz hw (key z hz w hw e), fun z hz h => hO (hg.1.2.2.1.mapsTo (mid z hz h)), ?_, e, he, ?_, c6⟩
  · refine ⟨s₀, s₁, t₀, t₁, hs, ht, A ∘ lf L ρ α, B ∘ rt L ρ α, fun x hx x' hx' h => A1 (aL x hx) (aL x' hx') (ar.monoL hx hx' h),
      fun x hx => A2 (aL x hx), fun t ht => ?_, fun x hx x' hx' h => B1 (bR x' hx') (bR x hx) (ar.monoR hx hx' h), fun x hx => B2 (bR x hx), fun t ht => ?_⟩
    · show g (rgate L ρ α ⟨t, 0⟩) = _
      rw [ar.left t ht]; exact A3 _ (aL t ht)
    · show g (rgate L ρ α ⟨t, 1⟩) = _
      rw [ar.right t ht]; exact B3 _ (bR t ht)
  · have e1 : EqOn (value ∘ (g ∘ rgate L ρ α) ∘ N11_4.stretch e) (localCoord g ∘ (value ∘ rgate L ρ α ∘ N11_4.stretch e))
        {z : ℂ | |z.re| < 4 * e ∧ z.im ∈ Ioo 0 1} := fun z hz => by
      show value (g (rgate L ρ α (N11_4.stretch e z))) = value (g (pt (value (rgate L ρ α (N11_4.stretch e z)))))
      obtain ⟨v, -, ev⟩ := c3 (hst z hz)
      rw [← ev]; rfl
    refine DifferentiableOn.congr ?_ e1
    refine zp.diff.comp c5 fun z hz => ?_
    obtain ⟨v, hv, ev⟩ := c3 (hst z hz)
    show value (rgate L ρ α (N11_4.stretch e z)) ∈ _
    rw [← ev]; exact hv

end IGBlueprint.Lib.N11_4Sqk
