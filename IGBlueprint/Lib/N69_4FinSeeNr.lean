import IGBlueprint.Lib.N69_4FinSeePok
import IGBlueprint.Lib.N62_6FinBal

/-!
# Node 69.4, `SeedStep`: the beginnings of the two banks in the chart

`arc_param`: a simple arc on a simple curve from its start is its beginning. `chain`: curves which run along each other near `0`. `small`: the early points
of a simple curve. `nr_of`: the data `Nr`; `Nr.dil`: they are the same at every scale.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (Lk Together cont_invFunOn)

variable {Z : BankPair} {Θ : SphereMap} {A X X' Y : Curve} {T : ℝ} {σR σL : ℝ → ℝ}

theorem crv_cont (Y : Curve) : Continuous Y.run := N17_2Window.continuous_run Y

/-- **A simple arc on a simple curve from its start is a beginning of the curve.** -/
theorem arc_param (hY : Y.Simple) {φ : ℝ → Sph} {ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn φ (Icc 0 ε)) (hi : InjOn φ (Icc 0 ε)) (hs : ∀ y ∈ Icc 0 ε, φ y ∈ Y.trace)
    (h0 : φ 0 = Y.run 0) : ∃ T ∈ Ioc (0:ℝ) 1, ∃ σ : ℝ → ℝ, StrictMonoOn σ (Icc 0 T) ∧ σ 0 = 0 ∧ ContinuousOn σ (Icc 0 T) ∧ σ T = ε ∧
      ∀ t ∈ Icc 0 T, φ (σ t) = Y.run t := by
  have hYi : InjOn Y.run (Icc 0 1) := hY
  set g : ℝ → ℝ := Function.invFunOn Y.run (Icc 0 1) ∘ φ with hg
  have g1 : ∀ y ∈ Icc 0 ε, g y ∈ Icc (0:ℝ) 1 ∧ Y.run (g y) = φ y := fun y hy =>
    ⟨Function.invFunOn_mem (hs y hy), Function.invFunOn_eq (hs y hy)⟩
  have gc : ContinuousOn g (Icc 0 ε) := (cont_invFunOn isCompact_Icc (crv_cont Y).continuousOn hYi).comp hc fun y hy => hs y hy
  have m0 : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have m1 : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  have g0 : g 0 = 0 := hYi (g1 0 m0).1 ⟨le_rfl, zero_le_one⟩ ((g1 0 m0).2.trans h0)
  have gi : InjOn g (Icc 0 ε) := fun x hx y hy h => hi hx hy (by rw [← (g1 x hx).2, ← (g1 y hy).2, h])
  have gm : StrictMonoOn g (Icc 0 ε) := ContinuousOn.strictMonoOn_of_injOn_Icc hε.le (by rw [g0]; exact (g1 ε m1).1.1) gc gi
  have hT : 0 < g ε := g0 ▸ gm m0 m1 hε
  have hL : Lk Y.run φ 0 0 (g ε) ε := by
    refine ⟨hT.le, hε.le, h0.symm, (g1 ε m1).2, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hε.le gc (g0.symm ▸ ht)
      exact ⟨y, hy, (g1 y hy).2.symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨g y, ⟨(g1 y hy).1.1, gm.monotoneOn hy m1 hy.2⟩, (g1 y hy).2⟩
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := hL.sigma (crv_cont Y).continuousOn (hYi.mono (Icc_subset_Icc_right (g1 ε m1).1.2)) hc hi
  exact ⟨g ε, ⟨hT, (g1 ε m1).1.2⟩, σ, s2, s3, s1, s4, fun t ht => (s5 t ht).2⟩

/-- **Curves which run along each other near `0`.** -/
theorem chain {B : Set ℂ} (hB : B ∈ 𝓝 (0:ℂ)) (h : Together B X X') (hX : X.Simple) (hX' : X'.Simple) (h0 : X'.run 0 = pt 0)
    (hag : Y.initialAgreement X) : ∃ ε ∈ Ioc (0:ℝ) 1, ∀ v ∈ Icc 0 ε, X'.run v ∈ Y.trace := by
  obtain ⟨b, h1, h2, s, hs, h3⟩ := hag
  have hbt : b.trace = X.run '' Icc 0 s := by rw [← h3, N15_1.trace_part X le_rfl hs.1 hs.2]
  have hs0 : 0 < s := hs.1.lt_of_ne fun e => by
    rw [← e, Icc_self, image_singleton] at hbt
    exact not_nontrivial_singleton (hbt ▸ (show b.trace.Nontrivial from h1))
  have hbY : X.run '' Icc 0 s ⊆ Y.trace := hbt ▸ N49_3Fin.trace_prefix h2
  have hO : pt '' B ∈ 𝓝 (X'.run 0) := by rw [h0]; exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hB
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 ((crv_cont X').continuousAt.preimage_mem_nhds hO)
  set u := min (δ / 2) (1 / 2) with hu
  have hu0 : 0 < u := lt_min (by linarith) (by norm_num)
  have hu1 : u < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨u', hu', hL⟩ := h.2 u ⟨hu0.le, hu1⟩ (by
    rintro _ ⟨t, ht, rfl⟩
    refine hd ?_
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    linarith [ht.2, min_le_left (δ / 2) (1 / 2)])
  have hXi : InjOn X.run (Icc 0 1) := hX
  have hXi' : InjOn X'.run (Icc 0 1) := hX'
  have h00 : X.run 0 = pt 0 := hL.bot.symm.trans h0
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu'0 : 0 < u' := hu'.1.lt_of_ne fun e => by
    have h4 := hL.top
    rw [← e, h00, ← h0] at h4
    exact hu0.ne' (hXi' ⟨hu0.le, hu1.le⟩ m0 h4)
  obtain ⟨t, ht, h5, -⟩ := hL.symm.cut (crv_cont X).continuousOn (hXi.mono (Icc_subset_Icc_right hu'.2.le)) (crv_cont X').continuousOn
    (hXi'.mono (Icc_subset_Icc_right hu1.le)) (s := min s u') ⟨le_min hs0.le hu'0.le, min_le_right _ _⟩
  have hm : 0 < min s u' := lt_min hs0 hu'0
  have ht0 : 0 < t := ht.1.lt_of_ne fun e => by
    have h4 := h5.top
    rw [← e, h0, ← h00] at h4
    exact hm.ne' (hXi ⟨hm.le, (min_le_left _ _).trans hs.2⟩ m0 h4)
  refine ⟨t, ⟨ht0, ht.2.trans hu1.le⟩, fun v hv => hbY ?_⟩
  have h6 : X'.run v ∈ X.run '' Icc 0 (min s u') := h5.image ▸ mem_image_of_mem _ hv
  exact image_mono (Icc_subset_Icc_right (min_le_left _ _)) h6

/-- **The points of a simple curve near its start are early.** -/
theorem small (hX : X.Simple) (h0 : X.run 0 = pt 0) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ v ∈ Icc (0:ℝ) 1, ∀ z : ℂ, X.run v = pt z → ‖z‖ < δ → v ≤ ε := by
  have hk : IsClosed (X.run '' Icc ε 1) := (isCompact_Icc.image (crv_cont X)).isClosed
  have h1 : pt 0 ∈ (X.run '' Icc ε 1)ᶜ := by
    rintro ⟨t, ht, e⟩
    exact (hε.trans_le ht.1).ne' (hX ⟨hε.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hk.isOpen_compl.mem_nhds h1))
  refine ⟨δ, hδ, fun v hv z e hz => ?_⟩
  by_contra hn
  exact h2 (mem_ball_zero_iff.2 hz) ⟨v, ⟨(not_le.1 hn).le, hv.2⟩, e⟩

/-- **The two banks in the chart.** -/
theorem nr_of (hΘ : Up Θ) (hs : ∀ s, (Z s).Simple) (h0 : ∀ s, (Z s).run 0 = Θ (pt 0)) (hA : N5_3Fin.Good A) {ε ε' : ℝ} (hε : 0 < ε) (hε' : ε' ∈ Ioc (0:ℝ) 1)
    (hR : ∀ y ∈ Icc 0 ε, Θ (realPt y) ∈ (Z .right).trace) (hL : ∀ v ∈ Icc 0 ε', Θ (A.run v) ∈ (Z .left).trace) :
    ∃ T σR σL, Nr Z Θ A T σR σL := by
  have hAc : ∀ v ∈ Icc (0:ℝ) 1, A.run v ∈ closure half := fun v hv => hA.2.2.2 ⟨v, hv, rfl⟩
  have hsub : Icc 0 ε' ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hε'.2
  have hr : ∀ x : ℝ, realPt x ∈ closure half := fun x => N9_8.realPt_mem_closure_half x
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  obtain ⟨T₁, hT₁, σ₁, a1, a2, a3, a4, a5⟩ := arc_param (hs .right) (φ := fun y => Θ (realPt y)) hε (hΘ.cont.comp hrc.continuousOn fun y _ => hr y)
    (fun x _ y _ h => N7_3Fin.realPt_inj (hΘ.inj (hr x) (hr y) h)) hR (by show Θ (realPt 0) = _; rw [N7_3Fin.realPt_zero, h0])
  obtain ⟨T₂, hT₂, σ₂, b1, b2, b3, b4, b5⟩ := arc_param (hs .left) (φ := fun v => Θ (A.run v)) hε'.1
    (hΘ.cont.comp (crv_cont A).continuousOn fun v hv => hAc v (hsub hv))
    (fun x hx y hy h => hA.1 (hsub hx) (hsub hy) (hΘ.inj (hAc x (hsub hx)) (hAc y (hsub hy)) h)) hL (by show Θ (A.run 0) = _; rw [show A.run 0 = pt 0 from hA.2.1, h0])
  have hT : 0 < min T₁ T₂ := lt_min hT₁.1 hT₂.1
  have s1 : Icc 0 (min T₁ T₂) ⊆ Icc 0 T₁ := Icc_subset_Icc_right (min_le_left _ _)
  have s2 : Icc 0 (min T₁ T₂) ⊆ Icc 0 T₂ := Icc_subset_Icc_right (min_le_right _ _)
  refine ⟨min T₁ T₂, σ₁, σ₂, hT, (min_le_left _ _).trans hT₁.2, a1.mono s1, a2, a3.mono s1, fun t ht => a5 t (s1 ht), b1.mono s2, b2, b3.mono s2, ?_, fun t ht => b5 t (s2 ht)⟩
  have h1 := b1.monotoneOn (s2 ⟨hT.le, le_rfl⟩) ⟨hT₂.1.le, le_rfl⟩ (min_le_right _ _)
  rw [b4] at h1; exact h1.trans hε'.2

theorem Nr.mono (N : Nr Z Θ A T σR σL) {T' : ℝ} (h0 : 0 < T') (h : T' ≤ T) : Nr Z Θ A T' σR σL := by
  have s1 : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right h
  exact ⟨h0, h.trans N.T1, N.mR.mono s1, N.zR, N.cR.mono s1, fun t ht => N.rR t (s1 ht), N.mL.mono s1, N.zL, N.cL.mono s1,
    (N.mL.monotoneOn (s1 ⟨h0.le, le_rfl⟩) ⟨N.T0.le, le_rfl⟩ h).trans N.oL, fun t ht => N.rL t (s1 ht)⟩

theorem dil_pt (y : ℝ) (z : ℂ) : dilation y (pt z) = pt ((y : ℂ) * z) := rfl

theorem dil_inv {y : ℝ} (hy : 0 < y) (q : Sph) : dilation y (dilation y⁻¹ q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((y : ℂ) * (((y⁻¹ : ℝ) : ℂ) * z)) = pt z
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ this]

theorem dil_inj {y : ℝ} (hy : 0 < y) : Function.Injective (dilation y) := fun p q h => by
  have h1 := congrArg (dilation y⁻¹) h
  have h2 := dil_inv (inv_pos.2 hy)
  simp only [inv_inv] at h2
  rwa [h2, h2] at h1

/-- **The same data at another scale.** -/
theorem Nr.dil (N : Nr Z Θ A T σR σL) (hA : A.Simple) {y : ℝ} (hy : 0 < y) :
    ∃ σL', Nr Z (Θ ∘ dilation y) (A.map (dilation y⁻¹)) T (fun t => σR t / y) σL' := by
  have hD : Continuous (dilation y⁻¹) := N17_2Rev.continuous_dilation (inv_pos.2 hy)
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun s => dilation y⁻¹ (A.run s)) (hD.comp (crv_cont A)).continuousOn
  have hinj : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, dilation y⁻¹ (A.run a) = dilation y⁻¹ (A.run b) → a = b := fun a ha b hb h =>
    hA ha hb (dil_inj (inv_pos.2 hy) h)
  have hst : StrictMonoOn κ (Icc 0 1) := hκ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne' (hinj b ⟨ha.trans hab.le, hb⟩ a ⟨ha, hab.le.trans hb⟩ h)⟩
  have T0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, N.T0.le⟩
  have TT : T ∈ Icc 0 T := ⟨N.T0.le, le_rfl⟩
  have mI : MapsTo σL (Icc 0 T) (Icc 0 1) := fun t ht => ⟨by have := N.mL.monotoneOn T0 ht ht.1; rwa [N.zL] at this,
    (N.mL.monotoneOn ht TT ht.2).trans N.oL⟩
  refine ⟨κ ∘ σL, N.T0, N.T1, fun a ha b hb hab => div_lt_div_of_pos_right (N.mR ha hb hab) hy, by show σR 0 / y = 0; rw [N.zR, zero_div],
    N.cR.div_const y, fun t ht => ?_, hst.comp N.mL mI, by show κ (σL 0) = 0; rw [N.zL, hκ.zero], hκ.cont.comp N.cL mI, (hκ.maps (mI TT)).2, fun t ht => ?_⟩
  · rw [← N.rR t ht]
    show Θ (pt ((y : ℂ) * ((σR t / y : ℝ) : ℂ))) = Θ (pt ((σR t : ℝ) : ℂ))
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    rw [Complex.ofReal_div, mul_div_cancel₀ _ this]
  · rw [← N.rL t ht]
    show Θ (dilation y ((A.map (dilation y⁻¹)).run (κ (σL t)))) = _
    have h1 : (A.map (dilation y⁻¹)).run (κ (σL t)) = dilation y⁻¹ (A.run (σL t)) := hκ.run _ (mI ht)
    rw [h1, dil_inv hy]

end IGBlueprint.Lib.N69_4Fin
