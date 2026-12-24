import IGBlueprint.Lib.N69_2FinResD

/-!
# Node 69.2: the walk after its landing and the marked continuation

`place_go`: a walk along the positive ray, seen from the chosen corner. `flow_go`: two flow lines of the same field after the landing agree at the start.
`land_disc`: near the landing point the past of the walk is the stem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N59_1Fin (Tip seen seen_iff arc_image)
open IGBlueprint.Lib.N59_2Fin (hf)
open QuantumZipper (Hbar)

variable {a : Arrival}

/-- A walk along the positive ray is seen from the corner `σ` as a walk along the line from the landing point. -/
theorem place_go (S : Slit a.stem a.z a.x a.port a.seam) (σ : Side) {D : Curve} (hD : D.Simple) (h0 : D.start = pt 0) (hsub : D.trace ⊆ closure half)
    (ht : ∀ p ∈ D.trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ x) {y' : ℝ} (hy' : 0 < σ.sign * (y' - a.x)) :
    ∃ x, 0 < σ.sign * (x - a.x) ∧ 0 ≤ σ.sign * (y' - x) ∧ (linePiece a.x x).Prefix (D.map (a.place σ)) := by
  obtain ⟨p1, p2, -, p4⟩ := N62_7Fin.place_facts S σ
  have hm := S.mid
  have hr0 : realPt 0 = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
  have hw : 0 < a.width := sub_pos.2 (hm.1.trans hm.2)
  have hK : realPt '' Ici 0 ⊆ closure half := by rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x
  have hn : ∀ y < 0, realPt y ∉ realPt '' Ici 0 := by
    rintro y hy ⟨x, hx, e⟩
    rw [N43_3Fin.realPt_injective e] at hx; exact absurd (show 0 ≤ y from hx) (not_le.2 hy)
  set g : ℝ → ℝ := fun t => (hf a.stem ((a.port σ + σ.sign * t : ℝ) : ℂ)).re with hgd
  have hpl : ∀ t : ℝ, a.place σ (realPt t) = pt (hf a.stem ((a.port σ + σ.sign * t : ℝ) : ℂ)) := fun t => by
    show a.stem.hydroChart (a.entry σ (realPt t)) = _
    rw [N62_7Fin.entry_real, S.f_real]
  have hg0 : g 0 = a.x := by
    have h1 := hpl 0
    rw [hr0, p2] at h1
    have h2 : ((a.x : ℝ) : ℂ) = _ := OnePoint.coe_injective h1
    show (hf a.stem ((a.port σ + σ.sign * 0 : ℝ) : ℂ)).re = _
    rw [← h2, Complex.ofReal_re]
  have hout : ∀ t : ℝ, 0 < t → a.place σ (realPt t) = realPt (g t) ∧ 0 < σ.sign * (g t - a.x) := fun t ht => by
    have h1 : a.port σ + σ.sign * t ∉ Icc (a.port .left) (a.port .right) := by
      cases σ
      · exact fun h => absurd h.1 (not_le.2 (show a.port .left + (-1) * t < a.port .left by linarith))
      · exact fun h => absurd h.2 (not_le.2 (show a.port .right < a.port .right + 1 * t by linarith))
    refine ⟨by rw [hpl]; exact congrArg pt (S.out_real h1).2, ?_⟩
    cases σ
    · have h2 : g t < a.x := S.re_out.1 (show a.port .left + (-1) * t < a.port .left by linarith)
      show 0 < (-1:ℝ) * _; linarith
    · have h2 : a.x < g t := S.re_out.2 (show a.port .right < a.port .right + 1 * t by linarith)
      show 0 < (1:ℝ) * _; linarith
  have hgc : ContinuousOn g (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ => hf a.stem ((a.port σ + σ.sign * t : ℝ) : ℂ)) (Ici 0) :=
      S.cont.comp (by fun_prop) fun t _ => (Complex.ofReal_im _).ge
    exact Complex.continuous_re.comp_continuousOn h1
  have := line_go hD h0 hsub ht p1 (p4 _ hK (fun y hy => hn y hy.2) (Or.inr (hn _ (neg_lt_zero.2 hw)))) (g := g) (σ := σ)
    (fun t ht => by
      rcases ht.eq_or_lt with h | h
      · rw [← h, hr0, p2, hg0]
      · exact (hout t h).1) (fun t ht => by rw [hg0]; exact (hout t ht).2) hgc (y' := y') (by rwa [hg0])
  rwa [hg0] at this

/-- **Two flow lines after the landing.** -/
theorem flow_go (S : Slit a.stem a.z a.x a.port a.seam) (hk : 0 < a.k) {C : Set Sample} (hR : Rigid a.k C) (hC : ∀ p ∈ C, Reads a.k p.1 p.2.2) {φ : ℝ}
    (htie : a.chosen.opp.sign * lam a.k - φ = arriveHeight a.k a.index a.chosen - a.θ * chi a.k)
    {r ρ : ℝ} {T : Set ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ} (tA : Tip r a.chosen T a.x f θ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hT : ∀ z ∈ ball (a.x : ℂ) ρ, z ∈ T ∪ wall a.chosen a.x ↔ z ∈ a.stem.finiteTrace ∪ wall a.chosen a.x)
    {w₁ w₂ : Word} {c₁ c₂ : Curve} (h₁ : (w₁, (c₁, coordField hWin f θ (chi a.k) (shift a.h φ))) ∈ bothOf C) (h₂ : (w₂, (c₂, sngU a a.unzipped)) ∈ bothOf C)
    (hc0 : c₁.start = pt 0) (hs₁ : c₁.trace ⊆ closure half) (hs₂ : c₂.trace ⊆ closure half) {F : SphereMap} (hF : ∀ z ∈ Hbar, F (pt z) = pt (f z))
    (hFc : ContinuousOn F (closure half)) (hi : InjOn F c₁.trace) : (c₁.map F).initialAgreement (c₂.map (a.place a.chosen)) := by
  have tB := port_tip S a.chosen
  have hfe := field_eq S htie
  set σ := a.chosen with hσ
  set G := coordField hWin (fun v => hf a.stem (a.port σ + v)) (fun v => a.stem.hydroArg (a.port σ + v)) (chi a.k) (shift a.h φ) with hG
  have hfe : sngU a a.unzipped = σ.select (N43_3Fin.flip G) G := hfe
  have hmir := N1_1.iso_toRight σ
  have hmc : ContinuousOn σ.toRight (closure half) := hmir.continuous.continuousOn
  have hTn : N47_2Fin.Turn (a.entry σ) := N62_7Fin.turn_entry a σ
  have hmaps : MapsTo σ.toRight (closure half) (closure half) := by
    have h1 : MapsTo σ.toRight half half := by
      rintro _ ⟨z, hz, rfl⟩
      cases σ
      · exact ⟨-(star z), by show 0 < (-(star z)).im; simpa using (show 0 < z.im from hz), rfl⟩
      · exact ⟨z, hz, rfl⟩
    exact h1.closure hmir.continuous
  -- the second sample in the chart of the corner
  obtain ⟨w₃, h₃⟩ : ∃ w₃, (w₃, (c₂.map σ.toRight, G)) ∈ C := by
    rw [hfe] at h₂
    cases h : σ
    · rw [h] at h₂
      refine ⟨w₂.swap, ?_⟩
      have h3 := h₂.2
      have h4 : (w₂.swap, (c₂.map mirror, N43_3Fin.flip (N43_3Fin.flip G))) ∈ C := h3
      rw [N43_3Fin.flip_flip] at h4; exact h4
    · rw [h] at h₂
      refine ⟨w₂, ?_⟩
      show (w₂, (c₂.map id, G)) ∈ C
      rw [N1_1.map_id]; exact h₂.1
  have hs₃ : (c₂.map σ.toRight).trace ⊆ closure half := by
    rw [N19_2.trace_map_eq hs₂ hmc]; rintro _ ⟨p, hp, rfl⟩; exact hmaps (hs₂ hp)
  have htr : MapsTo (translate (a.port σ : ℂ)) (closure half) (closure half) := (N47_2Fin.turn_translate (a.port σ)).maps'
  have hFB : ContinuousOn (a.stem.hydroChart ∘ translate (a.port σ : ℂ)) (closure half) :=
    S.contF.comp (N47_2Fin.turn_translate (a.port σ)).cont.continuousOn htr
  have hr : ∀ v : ℝ, (v : ℂ) ∈ ball (a.x : ℂ) ρ → 0 < σ.sign * (v - (a.x - σ.sign)) := fun v hv => by
    rw [N67_1Fin.ball_real, abs_lt] at hv
    cases σ <;> simp only [Side.sign] <;> linarith [hv.1, hv.2]
  have key := rigid_tips hk hR hC (widen tA) tB hρ hT hr h₁.1 h₃ hc0 hs₁ hs₃ hF (F₂ := a.stem.hydroChart ∘ translate (a.port σ : ℂ)) (fun z hz => by
    show a.stem.hydroChart (translate _ (pt z)) = _
    have hz : 0 ≤ z.im := hz
    show a.stem.hydroChart (pt (z + (a.port σ : ℂ))) = _
    rw [S.f_pt (by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz), add_comm]) hFc hFB hi
  rwa [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hs₂ hmc hmaps hFB] at key

/-- **Near the landing point the past of the walk is the stem.** -/
theorem land_disc {p : ℝ} (S : Slit a.stem a.z a.x a.port p) {W A : Curve} {b t c : ℝ} (hA : A.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) t)
    (hc : c ∈ Ico (0 : ℝ) 1) (h : A.part b t = a.stem.part c 1) (hy : A.run t = realPt a.x) (hoff : realPt a.x ∉ W.trace) (σ : Side) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ z ∈ ball (a.x : ℂ) ρ, z ∈ seen W A t ∪ wall σ a.x ↔ z ∈ a.stem.finiteTrace ∪ wall σ a.x := by
  set y := a.x with hyx
  have hrun : ∀ s ∈ Ico (0 : ℝ) 1, a.stem.run s ∈ half := fun s hs => S.run_half hs
  have himg : A.run '' Icc b t = a.stem.run '' Icc c 1 := arc_image hb.1 hb.2.le ht.2.le hc.1 hc.2.le le_rfl h
  have hcl : IsClosed ((W.trace ∪ A.run '' Icc 0 b) ∪ a.stem.run '' Icc 0 c) :=
    ((N4_1.isCompact_trace W).isClosed.union (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed).union
      (isCompact_Icc.image (N17_2Window.continuous_run a.stem)).isClosed
  have hyn : pt (y : ℂ) ∉ (W.trace ∪ A.run '' Icc 0 b) ∪ a.stem.run '' Icc 0 c := by
    rintro ((h1 | ⟨v, hv, h1⟩) | ⟨v, hv, h1⟩)
    · exact hoff h1
    · rw [show pt (y : ℂ) = A.run t from hy.symm] at h1
      have := hA ⟨hv.1, hv.2.trans (hb.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ h1
      linarith [hv.2, hb.2]
    · have h2 := hrun v ⟨hv.1, hv.2.trans_lt hc.2⟩
      rw [h1] at h2
      exact N62_7Fin.Slit.real_notMem_half y h2
  have h1 : ∀ᶠ z in 𝓝 (y : ℂ), pt z ∉ (W.trace ∪ A.run '' Icc 0 b) ∪ a.stem.run '' Icc 0 c :=
    (OnePoint.continuous_coe (X := ℂ)).continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds hyn)
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun z hz => ?_⟩
  have h4 := h3 z (ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨n0, n3⟩ := not_or.1 h4
  obtain ⟨n1, n2⟩ := not_or.1 n0
  refine or_congr ?_ Iff.rfl
  rw [seen_iff ht.1.le ht.2.le]
  show _ ↔ pt z ∈ a.stem.run '' Icc 0 1
  rw [← Icc_union_Icc_eq_Icc hb.1 hb.2.le, ← Icc_union_Icc_eq_Icc hc.1 hc.2.le, image_union, image_union, himg]
  constructor
  · rintro (h2 | h2 | h2)
    · exact absurd h2 n1
    · exact absurd h2 n2
    · exact Or.inr h2
  · rintro (h2 | h2)
    · exact absurd h2 n3
    · exact Or.inr (Or.inr h2)

end IGBlueprint.Lib.N69_2Fin
