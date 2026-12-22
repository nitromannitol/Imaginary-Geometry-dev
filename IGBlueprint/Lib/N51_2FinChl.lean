import IGBlueprint.Lib.N51_2FinStp
import IGBlueprint.Lib.N8_1FinGiv

/-!
# Node 51.2: the exit after the first visit of the left part of a gap

`Gap ψ d₁ d₂ r p`: the real Moebius map `ψ` sends infinity to `p` and the two rays `(-∞, -d₁]`, `[d₂, ∞)` into `(p, r]` and `[-r, p)`.
`chart_left`: after the first visit of a closed part `E` of the left ray, and after a visit of the right ray, the chord leaves the disc of
radius `M r` with conditional probability at most `1/4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N16_1Fin (First ell Mob)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The chart of a target: `ψ` sends infinity to the coordinate `p` of the target and the two rays to its two sides. -/
structure Gap (ψ : SphereMap) (d₁ d₂ r p : ℝ) : Prop where
  mob : Mob ψ
  h1 : 0 ≤ d₁
  h2 : 0 ≤ d₂
  hp : p ∈ Icc (-r) r
  pole : ψ pole = realPt p
  left : ∀ s ≤ -d₁, ∃ y, p < y ∧ y ≤ r ∧ ψ (realPt s) = realPt y
  right : ∀ s, d₂ ≤ s → ∃ y, -r ≤ y ∧ y < p ∧ ψ (realPt s) = realPt y

/-- The outside of the disc in the chart. -/
def exitSet (ψ : SphereMap) (R : ℝ) : Set Sph := ψ ⁻¹' (pt '' Metric.ball (0 : ℂ) R)ᶜ

theorem isClosed_exit {ψ : SphereMap} (h : Continuous ψ) (R : ℝ) : IsClosed (exitSet ψ R) :=
  ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl).preimage h

theorem flat_tip {ψ : SphereMap} {d₁ d₂ r p : ℝ} (hG : Gap ψ d₁ d₂ r p) {a : Stage} {t : ℝ≥0} {x y : ℝ} (h : First a t x)
    (hx : d₁ ≤ x) (hs : Seen a t y) (hy : d₂ ≤ y) : FlatL (ψ ∘ segChart (a.segment t)) (ell a t) r := by
  obtain ⟨U, hU, hc⟩ := segChart_chord h.good h.pos
  have hUh : U ⊆ half := by
    obtain ⟨z, -, rfl⟩ := hU
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have h1 := hG.mob.post hUh hc.1
  have h2 : ψ '' U ⊆ half := by rintro _ ⟨q, hq, rfl⟩; exact hG.mob.half.mapsTo (hUh hq)
  have h3 : MapsTo (ψ ∘ segChart (a.segment t)) half half := fun q hq => h2 (h1.1.2.2.1.mapsTo hq)
  refine ⟨h1.2, h3, h1.1.2.2.1.injOn, fun z hz => h1.1.2.2.2.2 z (N6_6.pt_mem_half hz) ?_, fun s hsD => ?_, ?_⟩
  · exact N16_1Fin.half_ne_pole (h3 (N6_6.pt_mem_half hz))
  · show ∃ y ∈ Icc (-r) r, ψ (segChart (a.segment t) (realPt s)) = realPt y
    rcases hsD with hsD | hsD
    · obtain ⟨u, hu, e⟩ := left_far h hsD
      obtain ⟨y, h4, h5, h6⟩ := hG.left u (by linarith)
      exact ⟨y, ⟨by linarith [hG.hp.1], h5⟩, by rw [e, h6]⟩
    · obtain ⟨u, hu, e⟩ := hs.right_far h.good h.pos hsD
      obtain ⟨y, h4, h5, h6⟩ := hG.right u (hy.trans hu)
      exact ⟨y, ⟨h4, by linarith [hG.hp.2]⟩, by rw [e, h6]⟩
  · refine ⟨p, hG.hp, ?_⟩
    show ψ (segChart (a.segment t) pole) = _
    rw [hc.2.2, hG.pole]

/-- The restart data at a cut. -/
def Data (K : ℝ) (ψ : SphereMap) (d₂ r : ℝ) (b a : ℝ) (f : SphereMap) (ν : Measure Curve) : Prop :=
  ∃ D, 0 < D ∧ FlatL (ψ ∘ f) D r ∧ ContinuousOn f (closure half) ∧ (∀ u, D ≤ u → f (realPt u) ∈ rayR d₂) ∧ f pole = pole ∧
    ν = chordal K (gapW b D a)

theorem data_bound (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ M : ℝ, 1 < M ∧ ∀ (ψ : SphereMap) (d₂ r b a : ℝ) (f : SphereMap)
    (ν κ : Measure Curve), Continuous ψ → 0 < r → -2 < a → -2 < b → a + b = K - 6 → Data K ψ d₂ r b a f ν → HasLawOn ν (fun d => d.map f) κ →
    κ (visitBefore (exitSet ψ (M * r)) (rayR d₂)) ≤ ENNReal.ofReal (1 / 4) := by
  obtain ⟨C, hC1, hC⟩ := local_left h35 hK
  have hK0 : 0 < K := by linarith [hK.1]
  have hCM : C < Real.exp (4 * C) := by linarith [Real.add_one_le_exp (4 * C)]
  refine ⟨Real.exp (4 * C), by linarith, ?_⟩
  intro ψ d₂ r b a f ν κ hψ hr ha hb hab ⟨D, hD, hF, hfc, hray, hpole, hν⟩ hκ
  set P := exitSet ψ (Real.exp (4 * C) * r) with hP
  have hPc : IsClosed P := isClosed_exit hψ _
  have hP' : IsClosed (closure half ∩ f ⁻¹' P) := hfc.preimage_isClosed_of_isClosed isClosed_closure hPc
  have h1 := hC a b D r (Real.exp (4 * C) * r) (ψ ∘ f) _ ha hb hab hD hr hF (mul_lt_mul_of_pos_right hCM hr) hP' (fun q hq => hq.2)
  rw [mul_div_cancel_right₀ _ hr.ne', Real.log_exp, show C / (4 * C) = 1 / 4 by field_simp] at h1
  rw [← hκ.2, Measure.map_apply_of_aemeasurable hκ.1 (measurable_visitBefore hPc (isClosed_rayR _)), hν]
  refine le_trans (measure_mono_ae ?_) h1
  have hl := (gap_branching hK ha hb hab hD).1
  filter_upwards [chord_side hK0 hl] with d hd h2
  obtain ⟨t, ht, h3, h4⟩ := (vb_map hfc hd.2.2).1 (show d.map f ∈ visitBefore P (rayR d₂) from h2)
  refine ⟨t, ht, fun s hs h5 => h3 s hs ?_, hd.2.2 ⟨t, ht, rfl⟩, h4⟩
  rcases h5 with h5 | ⟨u, hu, h5⟩
  · rw [h5, hpole]; exact mem_insert _ _
  · rw [← h5]; exact hray u hu

/-- The event that the path visits `E`, with a cut in `A`. -/
def cutIn (E : Set Sph) (A : Set Curve) : Set Curve := {c | c ∈ (setStop E).hits ∧ (setStop E).cut c ∈ A}

/-- The path leaves through `P` after its first visit of `E`, with a cut in `A`. -/
def exitIn (E : Set Sph) (A : Set Curve) (P : Set Sph) : Set Curve := {c | c ∈ cutIn E A ∧ ∃ t ∈ Icc (c.firstTime E) 1, c.run t ∈ P}

theorem chart_left (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ M : ℝ, 1 < M ∧ ∀ (v : Word) (ψ : SphereMap) (d₁ d₂ r p : ℝ) (E : Set Sph)
    (A : Set Curve), v.legal → v.total .left + v.total .right = K - 6 → -2 < v.total .left → -2 < v.total .right → 0 < r →
    Gap ψ d₁ d₂ r p → (∀ i, -d₁ ≤ v.xL i) → (∀ j, v.xR j ≤ d₂) → IsClosed E → E ⊆ realPt '' Iic (-d₁) → pt 0 ∉ E →
    MeasurableSet A → (∀ q ∈ A, ∃ y, d₂ ≤ y ∧ realPt y ∈ q.trace) →
    chordal K v (exitIn E A (exitSet ψ (M * r))) ≤ ENNReal.ofReal (1 / 4) * chordal K v (cutIn E A) := by
  obtain ⟨M, hM1, hM⟩ := data_bound h35 hK
  have hK0 : 0 < K := by linarith [hK.1]
  refine ⟨M, hM1, ?_⟩
  intro v ψ d₁ d₂ r p E A hv hsum hL2 hR2 hr hG hvL hvR hE hEd h0 hA hAy
  have hneg : E ⊆ realPt '' Iic 0 := hEd.trans (image_mono (Iic_subset_Iic.2 (by linarith [hG.h1])))
  set S := setStop E with hS
  have hSv : S.Valid := setStop_valid hE
  have hrR : r < M * r := by nlinarith
  set P := exitSet ψ (M * r) with hP
  have hpE : pole ∉ E := fun h => by
    obtain ⟨u, -, h1⟩ := hEd h
    exact OnePoint.coe_ne_infty _ h1
  obtain ⟨κ, hGiv, hκ⟩ := restart_legal hK0 hv hSv (c0_not h0)
    (R := fun c f ν => c ∈ A → Data K ψ d₂ r (v.total .left) (v.total .right) f ν) (by
    filter_upwards [N6_5Fin.ae_goodSt_legal hK0 hv, N6_4Fin.ae_fine hK0 hv, N6_5Fin.ae_wordM_legal hK0 hv] with a ha hf hm hp hcA
    obtain ⟨t, x, h1, h2, h3⟩ := tip_of_live hE hneg h0 ha hp
    obtain ⟨y, hy, hyt⟩ := hAy _ hcA
    rw [← h2] at hyt ⊢
    have hy0 : 0 ≤ y := hG.h2.trans hy
    have hs := seen_of_trace ha h1.pos hy0 hyt
    have hx : d₁ ≤ x := by
      obtain ⟨u, hu, h4⟩ := hEd h3
      have h5 : u = -x := Complex.ofReal_injective (OnePoint.coe_injective h4)
      have h6 : u ≤ -d₁ := hu
      linarith
    obtain ⟨U, hU, hc⟩ := segChart_chord ha h1.pos
    refine ⟨ell a t, h1.ell_pos, flat_tip hG h1 hx hs hy, hc.1.2, fun u hu => ?_, hc.2.2, ?_⟩
    · obtain ⟨u', hu', e⟩ := hs.right_far ha h1.pos hu
      rw [e]; exact mem_insert_of_mem _ ⟨u', hy.trans hu', rfl⟩
    · rw [← reword_eq_segWord _ ha hm h1.pos]
      exact reword_chord hK0 hf h1 hs hv.1 (fun i => by linarith [hvL i]) fun j => (hvR j).trans hy)
  -- the live curves
  set μ := chordal K v with hμ
  have hside := chord_side hK0 hv
  have hrun : ∀ᵐ c ∂μ, N51_1Fin.Tre.Runs c pole := by
    filter_upwards [N36_2Fin.chord_end hK0 hv, N6_3.ae_finish_legal hK0 hv, N16_1Fin.ae_nice hK0 hv.1] with c h0 h1 h2
    obtain ⟨a, ha, rfl⟩ := h2 h1
    exact ⟨h0, N51_1Fin.Tre.nice_fwd ha⟩
  have hlive : ∀ᵐ c ∂μ, c ∈ S.hits → c ∈ S.live := by
    filter_upwards [hside] with c hc h
    exact live_of_hits hE h (by rw [hc.2.1]; exact hpE)
  have hlm : MeasurableSet S.live := measurableSet_live hSv
  have hPc : IsClosed P := isClosed_exit hG.mob.cont _
  set V := visitBefore P (rayR d₂) with hV
  have hVm : MeasurableSet V := measurable_visitBefore hPc (isClosed_rayR _)
  have hinR : ∀ y : ℝ, -r ≤ y → y ≤ r → realPt y ∈ pt '' Metric.ball (0 : ℂ) (M * r) := fun y h1 h2 =>
    ⟨y, by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.2 ⟨h1, h2⟩).trans_lt hrR, rfl⟩
  have h1 : μ (exitIn E A P) ≤ (μ.restrict S.live) {c | S.cut c ∈ A ∧ S.tail c ∈ V} := by
    rw [Measure.restrict_apply' hlm]
    refine measure_mono_ae ?_
    filter_upwards [hside, hrun, hlive] with c h1 h2 h3 h4
    obtain ⟨⟨h5, h6⟩, t, ht, h7⟩ := (show c ∈ exitIn E A P from h4)
    refine ⟨⟨h6, ?_⟩, h3 h5⟩
    set σ := c.firstTime E with hσ
    have hσI : σ ∈ I := ft_mem E c
    have hσE : c.run σ ∈ E := by
      obtain ⟨t', ht'⟩ := h5
      exact run_ft hE ⟨t', t'.2, by rw [N17_2Chart.run_coe]; exact ht'⟩
    have hLc : 0 < N1_1.Lc c := by
      refine lt_of_le_of_ne (N1_1.Lc_nonneg c) fun h8 => h0 ?_
      rw [← h1.1, show c.start = c.run σ from N10_9Fin.run_const h8.symm 0 σ]
      exact hσE
    refine (vb_tail hLc).2 ?_
    have hrc := N17_2Window.continuous_run c
    obtain ⟨t₀, ⟨ht₀, ht₀P⟩, hmin⟩ : ∃ t₀, IsLeast (Icc σ 1 ∩ c.run ⁻¹' P) t₀ :=
      (isCompact_Icc.inter_right (hPc.preimage hrc)).exists_isLeast ⟨t, ht, h7⟩
    refine ⟨t₀, ht₀, fun s hs hsQ => ?_, ht₀P⟩
    rcases hsQ with hsQ | ⟨u, hu, hsQ⟩
    · have hs1 : s = 1 := h2.1.2 s ⟨hσI.1.trans hs.1, hs.2.trans ht₀.2⟩ hsQ
      have h8 : t₀ = 1 := le_antisymm ht₀.2 (hs1 ▸ hs.2)
      refine ht₀P ?_
      show ψ (c.run t₀) ∈ _
      rw [h8, ← hs1, hsQ, hG.pole]
      exact hinR p hG.hp.1 hG.hp.2
    · obtain ⟨y₂, h8, h9, h10⟩ := hG.right u hu
      obtain ⟨u₁, hu₁, h11⟩ := hEd hσE
      obtain ⟨y₁, h12, h13, h14⟩ := hG.left u₁ hu₁
      rw [hsQ] at h10
      have hst : s < t₀ := by
        refine lt_of_le_of_ne hs.2 fun h => ht₀P ?_
        show ψ (c.run t₀) ∈ _
        rw [← h, h10]
        exact hinR y₂ h8 (by linarith [hG.hp.2])
      have hs0 : 0 ≤ s := hσI.1.trans hs.1
      refine ht₀P (trap_curve h2.2 h1.2.2 hG.mob hG.pole h9 h12 (s₀ := s) (s₁ := σ) (m := s) ⟨hs0, le_rfl⟩ ⟨hσI.1, hs.1⟩
        ⟨hs0, hst.trans_le ht₀.2⟩ ⟨hst.le, ht₀.2⟩ h10 (by rw [← h11, h14]) (fun s' hs' => ?_) fun s' hs' => ?_)
      · rw [uIcc_of_ge hs.1] at hs'
        by_contra hn
        exact absurd (hmin ⟨⟨hs'.1, hs'.2.trans (hs.2.trans ht₀.2)⟩, hn⟩) (not_le.2 (hs'.2.trans_lt hst))
      · rw [uIcc_of_ge hs.1] at hs'
        have h15 : s' < 1 := (hs'.2.trans_lt hst).trans_le ht₀.2
        exact fun h => h15.ne (h2.1.2 s' ⟨hσI.1.trans hs'.1, h15.le⟩ h)
  refine h1.trans ?_
  rw [hGiv.2.2.2.2 A V hA hVm]
  have h2 : ∀ᵐ c ∂(μ.restrict S.live).restrict (S.cut ⁻¹' A), κ (S.cut c) V ≤ ENNReal.ofReal (1 / 4) := by
    refine (ae_restrict_iff' (hSv.2.1 hA)).2 ?_
    filter_upwards [ae_of_ae_map hGiv.1 hκ] with c hc hcA
    obtain ⟨U, f, ν, -, -, h3, h4⟩ := hc
    exact hM ψ d₂ r _ _ f ν _ hG.mob.cont hr hR2 hL2 (by linarith) (h3 hcA) h4
  refine (lintegral_mono_ae h2).trans ?_
  rw [setLIntegral_const, Measure.restrict_apply (hSv.2.1 hA)]
  gcongr
  exact fun c hc => ⟨hc.2.1, hc.1⟩

end IGBlueprint.Lib.N51_2Fin
