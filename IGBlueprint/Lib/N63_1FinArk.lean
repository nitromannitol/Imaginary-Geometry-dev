import IGBlueprint.Lib.N62_6FinLnk
import IGBlueprint.Lib.N64_2FinTai
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 63.1: an arc which consists of a path and an arc

`loc_inj`: a continuous real function which is injective on short intervals is injective. `split_arc`: if the points of a simple curve are those of a
locally injective path and of a simple curve which goes on from its end, then the simple curve is the path followed by the second curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open Function (invFunOn invFunOn_mem invFunOn_eq)

local notation "I" => unitInterval

theorem loc_inj {b : ℝ → ℝ} {a c δ : ℝ} (hb : ContinuousOn b (Icc a c)) (hδ : 0 < δ)
    (h : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |x - y| < δ → b x = b y → x = y) : InjOn b (Icc a c) := by
  -- two points with one value are at distance at least `δ`
  have far : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x < y → b x = b y → x + δ ≤ y := fun x hx y hy hxy e => by
    by_contra hn
    exact hxy.ne (h x hx y hy (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxy)]; linarith) e)
  by_contra hcon
  obtain ⟨p, hp, q, hq, hpq, e⟩ : ∃ p ∈ Icc a c, ∃ q ∈ Icc a c, p < q ∧ b p = b q := by
    unfold InjOn at hcon
    push Not at hcon
    obtain ⟨p, hp, q, hq, e, hne⟩ := hcon
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨p, hp, q, hq, h1, e⟩
    · exact ⟨q, hq, p, hp, h1, e.symm⟩
  set K : Set (ℝ × ℝ) := (Icc a c ×ˢ Icc a c) ∩ ({z | z.1 + δ ≤ z.2} ∩ {z | b z.1 = b z.2}) with hK
  have hKc : IsCompact K := by
    have h0 : IsCompact (Icc a c ×ˢ Icc a c) := isCompact_Icc.prod isCompact_Icc
    have h1 : IsClosed ((Icc a c ×ˢ Icc a c) ∩ {z : ℝ × ℝ | b z.1 = b z.2}) := by
      have h2 : ContinuousOn (fun z : ℝ × ℝ => b z.1 - b z.2) (Icc a c ×ˢ Icc a c) :=
        (hb.comp continuousOn_fst fun z hz => hz.1).sub (hb.comp continuousOn_snd fun z hz => hz.2)
      have h3 := h2.preimage_isClosed_of_isClosed h0.isClosed (isClosed_singleton (x := (0 : ℝ)))
      have h4 : (Icc a c ×ˢ Icc a c) ∩ {z : ℝ × ℝ | b z.1 = b z.2} = (Icc a c ×ˢ Icc a c) ∩ (fun z : ℝ × ℝ => b z.1 - b z.2) ⁻¹' {0} := by
        ext z; exact and_congr_right fun _ => (sub_eq_zero (a := b z.1) (b := b z.2)).symm
      rw [h4]; exact h3
    have h5 : K = ((Icc a c ×ˢ Icc a c) ∩ {z : ℝ × ℝ | b z.1 = b z.2}) ∩ {z | z.1 + δ ≤ z.2} := by
      rw [hK, inter_assoc]; congr 1; exact inter_comm _ _
    rw [h5]
    exact (h0.of_isClosed_subset h1 inter_subset_left).inter_right (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
  obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy, hbxy⟩, hmin⟩ := hKc.exists_isMinOn ⟨(p, q), ⟨hp, hq⟩, far p hp q hq hpq e, e⟩
    ((continuous_snd.sub continuous_fst).continuousOn (s := K))
  have hx : x ∈ Icc a c := hx
  have hy : y ∈ Icc a c := hy
  have hxy : x + δ ≤ y := hxy
  have hbxy : b x = b y := hbxy
  have key : ∀ x' y', x < x' → x' < y' → y' < y → b x' ≠ b y' := fun x' y' h1 h2 h3 h4 => by
    have m1 : x' ∈ Icc a c := ⟨hx.1.trans h1.le, (h2.le.trans h3.le).trans hy.2⟩
    have m2 : y' ∈ Icc a c := ⟨(hx.1.trans h1.le).trans h2.le, h3.le.trans hy.2⟩
    have h5 : y - x ≤ y' - x' := hmin (show (x', y') ∈ K from ⟨⟨m1, m2⟩, far x' m1 y' m2 h2 h4, h4⟩)
    linarith
  set m := x + δ / 2 with hm
  have m1 : x < m := by linarith
  have m2 : m < y := by linarith
  have mI : m ∈ Icc a c := ⟨hx.1.trans m1.le, m2.le.trans hy.2⟩
  have hne : b x ≠ b m := fun e => m1.ne (h x hx m mI (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 m1)]; linarith) e)
  have c1 : ContinuousOn b (Icc x m) := hb.mono (Icc_subset_Icc hx.1 mI.2)
  have c2 : ContinuousOn b (Icc m y) := hb.mono (Icc_subset_Icc mI.1 hy.2)
  rcases lt_or_gt_of_ne hne with h1 | h1
  · obtain ⟨x', h2, h3⟩ := intermediate_value_Ioo m1.le c1 (show (b x + b m) / 2 ∈ Ioo (b x) (b m) from ⟨by linarith, by linarith⟩)
    obtain ⟨y', h4, h5⟩ := intermediate_value_Ioo' m2.le c2 (show (b x + b m) / 2 ∈ Ioo (b y) (b m) from ⟨by linarith, by linarith⟩)
    exact key x' y' h2.1 (h2.2.trans h4.1) h4.2 (h3.trans h5.symm)
  · obtain ⟨x', h2, h3⟩ := intermediate_value_Ioo' m1.le c1 (show (b x + b m) / 2 ∈ Ioo (b m) (b x) from ⟨by linarith, by linarith⟩)
    obtain ⟨y', h4, h5⟩ := intermediate_value_Ioo m2.le c2 (show (b x + b m) / 2 ∈ Ioo (b m) (b y) from ⟨by linarith, by linarith⟩)
    exact key x' y' h2.1 (h2.2.trans h4.1) h4.2 (h3.trans h5.symm)

/-- **A path followed by an arc.** -/
theorem split_arc {c m : Curve} (hc : c.Simple) (hm : m.Simple) {β : ℝ → Sph} {y₁ : ℝ} (hy : 0 < y₁) (hβ : ContinuousOn β (Icc 0 y₁))
    (h0 : β 0 = c.start) (h1 : β y₁ = m.start) (h2 : m.finish = c.finish) (ht : c.trace = m.trace ∪ β '' Icc 0 y₁)
    (hn : ∀ y ∈ Ioc 0 y₁, β y ≠ β 0) (hl : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Icc ε y₁, ∀ y' ∈ Icc ε y₁, |y - y'| < δ → β y = β y' → y = y') :
    ∃ τ ∈ I, c.part 0 τ = Curve.ofFun (fun r => β (y₁ * r)) ∧ c.part τ 1 = m := by
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hcc := N17_2Window.continuous_run c
  have hmc := N17_2Window.continuous_run m
  have hκ : ContinuousOn (invFunOn c.run I) c.trace := N62_6Fin.cont_invFunOn isCompact_Icc hcc.continuousOn hc
  have k1 : ∀ p ∈ c.trace, invFunOn c.run I p ∈ I ∧ c.run (invFunOn c.run I p) = p := fun p hp => ⟨invFunOn_mem hp, invFunOn_eq hp⟩
  have k2 : ∀ t ∈ I, invFunOn c.run I (c.run t) = t := fun t ht => hc (k1 _ ⟨t, ht, rfl⟩).1 ht (k1 _ ⟨t, ht, rfl⟩).2
  have k3 : InjOn (invFunOn c.run I) c.trace := fun p hp q hq e => by rw [← (k1 p hp).2, ← (k1 q hq).2, e]
  have tβ : ∀ y ∈ Icc 0 y₁, β y ∈ c.trace := fun y hy => by rw [ht]; exact Or.inr ⟨y, hy, rfl⟩
  have tm : ∀ v ∈ I, m.run v ∈ c.trace := fun v hv => by rw [ht]; exact Or.inl ⟨v, hv, rfl⟩
  -- the arc
  set g : ℝ → ℝ := fun v => invFunOn c.run I (m.run v) with hg
  have g1 : ContinuousOn g I := hκ.comp hmc.continuousOn tm
  have g2 : InjOn g I := fun v hv w hw e => hm hv hw (k3 (tm v hv) (tm w hw) e)
  have g3 : g 1 = 1 := by show invFunOn c.run I m.finish = 1; rw [h2]; exact k2 1 z1
  have g4 : StrictMonoOn g I := by
    rcases g1.strictMonoOn_of_injOn_Icc' zero_le_one g2 with h | h
    · exact h
    · have h3 := h z0 z1 zero_lt_one
      rw [g3] at h3
      exact absurd (k1 _ (tm 0 z0)).1.2 (not_le.2 h3)
  -- the path
  have m0 : (0 : ℝ) ∈ Icc 0 y₁ := ⟨le_rfl, hy.le⟩
  have m1 : y₁ ∈ Icc 0 y₁ := ⟨hy.le, le_rfl⟩
  set b : ℝ → ℝ := fun y => invFunOn c.run I (β y) with hb
  have b1 : ContinuousOn b (Icc 0 y₁) := hκ.comp hβ tβ
  have b0 : b 0 = 0 := by show invFunOn c.run I (β 0) = 0; rw [h0]; exact k2 0 z0
  have b2 : InjOn b (Icc 0 y₁) := by
    have h3 : ∀ y ∈ Ioc 0 y₁, b y ≠ b 0 := fun y hy' e => hn y hy' (k3 (tβ y ⟨hy'.1.le, hy'.2⟩) (tβ 0 m0) e)
    have h4 : ∀ x ∈ Ioc 0 y₁, ∀ y ∈ Ioc 0 y₁, b x = b y → x = y := fun x hx y hy' e => by
      have hε : 0 < min x y := lt_min hx.1 hy'.1
      obtain ⟨δ, hδ, hD⟩ := hl _ hε
      exact loc_inj (b1.mono (Icc_subset_Icc_left hε.le)) hδ (fun u hu v hv huv e => hD u hu v hv huv
        (k3 (tβ u ⟨hε.le.trans hu.1, hu.2⟩) (tβ v ⟨hε.le.trans hv.1, hv.2⟩) e)) ⟨min_le_left _ _, hx.2⟩ ⟨min_le_right _ _, hy'.2⟩ e
    intro x hx y hy' e
    rcases hx.1.eq_or_lt with rfl | hx0
    · rcases hy'.1.eq_or_lt with h5 | h5
      · exact h5
      · exact absurd e.symm (h3 y ⟨h5, hy'.2⟩)
    · rcases hy'.1.eq_or_lt with rfl | h5
      · exact absurd e (h3 x ⟨hx0, hx.2⟩)
      · exact h4 x ⟨hx0, hx.2⟩ y ⟨h5, hy'.2⟩ e
  have b4 : StrictMonoOn b (Icc 0 y₁) := by
    rcases b1.strictMonoOn_of_injOn_Icc' hy.le b2 with h | h
    · exact h
    · have h3 := h m0 m1 hy
      rw [b0] at h3
      exact absurd (k1 _ (tβ y₁ m1)).1.1 (not_le.2 h3)
  have hbg : b y₁ = g 0 := by show invFunOn c.run I (β y₁) = invFunOn c.run I (m.run 0); rw [h1]; rfl
  set τ := b y₁ with hτ
  have τ0 : 0 < τ := by rw [← b0]; exact b4 m0 m1 hy
  have τ1 : 0 < 1 - τ := by have := g4 z0 z1 zero_lt_one; rw [g3, ← hbg] at this; linarith
  refine ⟨τ, ⟨τ0.le, by linarith⟩, ?_, ?_⟩
  · have hs : ∀ r ∈ I, y₁ * r ∈ Icc 0 y₁ := fun r hr => ⟨mul_nonneg hy.le hr.1, by nlinarith [hr.2]⟩
    have hF : ContinuousOn (fun r : ℝ => c.run (0 + (τ - 0) * r)) I := (hcc.comp (by fun_prop)).continuousOn
    have h3 := N5_2.ofFun_comp hF (φ := fun r => b (y₁ * r) / τ)
      (fun r hr => ⟨div_nonneg (k1 _ (tβ _ (hs r hr))).1.1 τ0.le, (div_le_one τ0).2 (b4.monotoneOn (hs r hr) m1 (hs r hr).2)⟩)
      ((b1.comp (by fun_prop) hs).div_const _)
      (fun r hr r' hr' hrr => div_le_div_of_nonneg_right (b4.monotoneOn (hs r hr) (hs r' hr') (mul_le_mul_of_nonneg_left hrr hy.le)) τ0.le)
      (by show b (y₁ * 0) / τ = 0; rw [mul_zero, b0, zero_div]) (by show b (y₁ * 1) / τ = 1; rw [mul_one]; exact div_self τ0.ne')
    show Curve.ofFun (fun r : ℝ => c.run (0 + (τ - 0) * r)) = _
    rw [← h3]
    refine N1_2.ofFun_congr fun r hr => ?_
    show c.run (0 + (τ - 0) * (b (y₁ * r) / τ)) = β (y₁ * r)
    rw [zero_add, sub_zero, mul_div_cancel₀ _ τ0.ne']
    exact (k1 _ (tβ _ (hs r hr))).2
  · have hF : ContinuousOn (fun r : ℝ => c.run (τ + (1 - τ) * r)) I := (hcc.comp (by fun_prop)).continuousOn
    have h3 := N5_2.ofFun_comp hF (φ := fun r => (g r - τ) / (1 - τ))
      (fun r hr => ⟨div_nonneg (sub_nonneg.2 (hbg ▸ g4.monotoneOn z0 hr hr.1)) τ1.le,
        (div_le_one τ1).2 (sub_le_sub_right (k1 _ (tm r hr)).1.2 _)⟩)
      ((g1.sub continuousOn_const).div_const _)
      (fun r hr r' hr' hrr => div_le_div_of_nonneg_right (sub_le_sub_right (g4.monotoneOn hr hr' hrr) _) τ1.le)
      (by show (g 0 - τ) / (1 - τ) = 0; rw [← hbg, sub_self, zero_div]) (by show (g 1 - τ) / (1 - τ) = 1; rw [g3]; exact div_self τ1.ne')
    show Curve.ofFun (fun r : ℝ => c.run (τ + (1 - τ) * r)) = _
    rw [← h3, ← N62_7Fin.ofFun_run m]
    refine N1_2.ofFun_congr fun r hr => ?_
    show c.run (τ + (1 - τ) * ((g r - τ) / (1 - τ))) = m.run r
    rw [mul_div_cancel₀ _ τ1.ne', add_sub_cancel]
    exact (k1 _ (tm r hr)).2

end IGBlueprint.Lib.N63_1Fin
