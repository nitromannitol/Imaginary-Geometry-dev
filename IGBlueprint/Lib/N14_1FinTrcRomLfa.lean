import IGBlueprint.Lib.N14_1FinTrcRomGen
import IGBlueprint.Lib.N14_1FinTrcRinRay
import IGBlueprint.Lib.N14_1FinTrcLfiCst
import IGBlueprint.Lib.N14_1FinTrcCorSli
import IGBlueprint.Lib.N14_1FinTrcCorFn
import IGBlueprint.Lib.N14_1FinTrcTrfTst

/-!
# Node 14.1, room at a tip: the constants of the left curve

* `ray_good`: a right curve which passes the test has only angles below `9 θ / 8` between the levels `-3 a / 2` and `3 a / 2`.
* `axis_pt`: the model in its box, by the coordinate on the axis.
* `lft_cst`: for a small `σ` the exterior part of the model and the middle of the line `v` are off the closure of the region of the record.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinTrcInn

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ σ : ℝ} {G : EndBox} {Γ X γ : Curve}

/-- **A right curve of the test** stays near the ray. -/
theorem ray_good (hθ : 0 < θ) (hθ' : θ < π / 8) (hX : (rayT a θ).good X) {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ π)
    (h2 : |ζ.re| < 3 * a / 2) (hp : logPoint ζ ∈ X.trace) : ζ.im < 9 * θ / 8 := by
  have hpi := Real.pi_pos
  have hE : (rayT a θ).E.valid := rayBox_valid hθ hθ'
  obtain ⟨hP, hR⟩ := hX
  have hP0 := hP
  rw [seg_run X] at hP0
  obtain ⟨S, T, hc⟩ := exists_cross hE (N17_2Window.continuous_run X) hP0
  have ht := tim_of_cross hE hc
  rw [ht.recW] at hR
  obtain ⟨-, b2, b3, b4, -⟩ := hc.pieces hE (run_cont X) le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at b2 b3 b4
  have hS : S ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  have hT : T ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  have h2 := abs_lt.1 h2
  have key : ∀ ξ : ℂ, |ξ.im - θ| < θ / 8 → logPoint ζ = logPoint ξ → ζ.im < 9 * θ / 8 := fun ξ h3 e => by
    have h3 := abs_lt.1 h3
    have := N14_1FinTrcCor.exp_inj h0 h1 (by linarith) (by linarith) (OnePoint.coe_injective e)
    rw [this]; linarith
  obtain ⟨r, hr, e⟩ := hp
  rcases le_total r S with h3 | h3
  · have : logPoint ζ ∈ rext a θ := hP.out (by
      rw [b3, seg_trace (run_cont X) I0 hS, uIcc_of_le hS.1]; exact ⟨r, ⟨hr.1, h3⟩, e⟩)
    rcases this with h4 | ⟨ξ, h4, e'⟩
    · have := (N14_1FinOvl.low_log _ _).1 h4; linarith
    · exact key ξ h4.2 e'.symm
  rcases le_total r T with h4 | h4
  · obtain ⟨z, hz, e'⟩ := hP.mid (by
      rw [b2, seg_trace (run_cont X) hS hT, uIcc_of_le hc.ST]; exact ⟨r, ⟨h3, h4⟩, e⟩ : logPoint ζ ∈ _)
    have e2 : logPoint ⟨θ / 32 * z.re, θ / 32 * z.im + θ⟩ = logPoint ζ := by rw [← e', ← ray_arg]; rfl
    refine key _ ?_ e2.symm
    have h5 := abs_le.1 hz.2.1
    show |θ / 32 * z.im + θ - θ| < θ / 8
    rw [add_sub_cancel_right]; exact abs_lt.2 ⟨by nlinarith [h5.1], by nlinarith [h5.2]⟩
  · have : logPoint ζ ∈ rrec a θ := hR (by
      rw [b4, seg_trace (run_cont X) hT I1, uIcc_of_le hT.2]; exact ⟨r, ⟨h4, hr.2⟩, e⟩)
    rcases this with h4 | ⟨ξ, h4, e'⟩
    · have := (N14_1FinOvl.high_log _ _).1 h4; linarith
    · exact key ξ h4.2 e'.symm

/-- **The model in its box.** `c` is the time of the coordinate `-3/16`. -/
theorem axis_pt (hf : Fits a θ G Γ) (hs : Γ.Simple) : ∃ c c0 c2 : ℝ, 0 ≤ c ∧ c ≤ c0 ∧ c0 < c2 ∧ c2 ≤ 1 ∧
    Γ.run c = G.F ⟨-(3 / 16), 0⟩ ∧ (G.toV Γ).trace = Γ.run '' Icc 0 c0 ∧ (G.fromW Γ).trace = Γ.run '' Icc c2 1 ∧
    ∀ r ∈ I, ∀ z ∈ EndBox.frame, Γ.run r = G.F z → (r ≤ c → z.re ≤ -(3 / 16)) ∧ (c2 ≤ r → 2 ≤ z.re) := by
  obtain ⟨u, v, q, hu, huv, hv, hm, hqc, qu, qv, hq, ho⟩ := axis_coord hf hs
  have hsub : Icc u v ⊆ I := fun r hr => ⟨hu.trans hr.1, hr.2.trans hv⟩
  have key : ∀ r ∈ I, ∀ z ∈ EndBox.frame, Γ.run r = G.F z → r ∈ Icc u v ∧ q r = z.re := fun r hr z hz e => by
    have h1 : r ∈ Icc u v := by
      by_contra hn
      exact ho r hr hn ⟨z, hz, e.symm⟩
    refine ⟨h1, ?_⟩
    have := hf.valid.2.1 (ofReal_frame (hq r h1).1) hz ((hq r h1).2.symm.trans e)
    simpa using congrArg Complex.re this
  obtain ⟨c, jc, fc⟩ : -(3 / 16) ∈ q '' Icc u v := intermediate_value_Icc huv.le hqc (by rw [qu, qv]; norm_num)
  obtain ⟨c0, c2, hc, h02, -⟩ := N14_1FinTrcCor.model_cross hf hs
  have i0 : c0 ∈ I := ⟨hc.S0, hc.ST.trans hc.T1⟩
  have i2 : c2 ∈ I := ⟨hc.S0.trans hc.ST, hc.T1⟩
  obtain ⟨z0, hz0, e0⟩ := hc.v
  obtain ⟨z2, hz2, e2⟩ := hc.w
  obtain ⟨j0, f0⟩ := key c0 i0 z0 hz0.1 e0.symm
  obtain ⟨j2, f2⟩ := key c2 i2 z2 hz2.1 e2.symm
  rw [show z0.re = 0 from hz0.2] at f0
  rw [show z2.re = 2 from hz2.2] at f2
  obtain ⟨-, -, tv, tw, -⟩ := hc.pieces hf.valid (run_cont Γ) le_rfl hc.S0 hc.T1 le_rfl
  rw [← seg_run] at tv tw
  refine ⟨c, c0, c2, (hsub jc).1, ((hm.lt_iff_lt jc j0).1 (by rw [fc, f0]; norm_num)).le, (hm.lt_iff_lt j0 j2).1 (by rw [f0, f2]; norm_num),
    hc.T1, ?_, ?_, ?_, fun r hr z hz e => ?_⟩
  · rw [(hq c jc).2, fc]; congr 1
  · rw [tv, seg_trace (run_cont Γ) I0 i0, uIcc_of_le i0.1]
  · rw [tw, seg_trace (run_cont Γ) i2 I1, uIcc_of_le i2.2]
  · obtain ⟨j, f⟩ := key r hr z hz e
    exact ⟨fun h => by rw [← f, ← fc]; exact hm.monotoneOn j jc h, fun h => by rw [← f, ← f2]; exact hm.monotoneOn j2 j h⟩

/-- A point far from a curve is off the closure of a small neighbourhood. -/
theorem off_cl {K : Set Sph} {c : Curve} {ρ : ℝ} (h : ∀ p ∈ K, ∀ y, sdist p y < ρ → y ∉ c.trace) (hσ : 0 < σ) (h2 : 2 * σ ≤ ρ) :
    ∀ p ∈ K, p ∉ closure (nbr σ c) := fun p hp hn => by
  have ho : IsOpen {q | sdist p q < σ} := isOpen_lt (N19_2.continuous_sdist_right p) continuous_const
  obtain ⟨q, h3, y, hy, h4⟩ := mem_closure_iff.1 hn _ ho (by show sdist p p < σ; rw [CurveBorel.sdist_self]; exact hσ)
  refine h p hp y ?_ hy
  have h3 : sdist p q < σ := h3
  rw [CurveBorel.sdist_comm] at h4
  linarith [CurveBorel.sdist_triangle p q y]

/-- **The constants.** -/
theorem lft_cst (ha : 1 ≤ a) (hθ : 0 < θ) (hθ' : θ < π / 8) (e : End) (hγ : ModelIn a θ γ) (hf : Fits a θ G (turn e γ)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ →
      (∀ p, p ∈ (G.toV (turn e γ)).trace ∨ p ∈ G.F '' {z ∈ EndBox.frame | -1 / 4 ≤ z.re ∧ z.re ≤ 7 / 16 ∧ |z.im| ≤ 1} ∨ low (-(17 * a / 16)) p →
        p ∉ closure (nbr σ (G.fromW (turn e γ)))) ∧
      (∀ p ∈ lrec σ a (turn e γ) G, ¬ low (-(33 * a / 32)) p) ∧
      ∀ p ∈ (G.toV (turn e γ)).trace, low (17 * a / 16) p := by
  have ha0 : 0 < a := by linarith
  have hs := (N14_1FinTrc.arm_turn hγ.toModel e).simple
  obtain ⟨σ₁, s1, g1⟩ := N14_1FinTrcLfi.consts ⟨ha, hθ, hθ', hf.valid, hf.low, hf.off⟩ hγ e
  obtain ⟨σ₂, s2, g2⟩ := N14_1FinTrcCor.slices a θ ha hθ hθ' e γ hγ G hf
  have hpt := (N14_1FinTrc.arm_turn hγ.toModel e).pts
  set Γ := turn e γ
  obtain ⟨c, c0, c2, c00, cc, c02, c21, -, tv, tw, hb⟩ := axis_pt hf hs
  have cp : ∀ α β : ℝ, IsCompact (Γ.run '' Icc α β) := fun α β => isCompact_Icc.image (N17_2Window.continuous_run Γ)
  have hK : IsCompact ((G.toV Γ).trace ∪ G.F '' {z ∈ EndBox.frame | -1 / 4 ≤ z.re ∧ z.re ≤ 7 / 16 ∧ |z.im| ≤ 1}) := by
    rw [tv]
    refine (cp _ _).union ((frame_compact.of_isClosed_subset ?_ fun _ hz => hz.1).image_of_continuousOn (hf.valid.1.mono fun _ hz => hz.1))
    exact frame_compact.isClosed.inter ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)))
  obtain ⟨ρ, hρ, g3⟩ := N14_1FinTrcLfi.gap hK (N14_1FinTrcLfi.trace_closed (G.fromW Γ)) (by
    rw [disjoint_left, tw, tv]
    rintro _ (⟨r, hr, rfl⟩ | ⟨z, hz, e⟩) ⟨r', hr', e'⟩
    · have := hs ⟨by linarith [hr'.1], hr'.2⟩ ⟨hr.1, by linarith [hr.2]⟩ e'
      linarith [hr.2, hr'.1]
    · have := (hb r' ⟨by linarith [hr'.1], hr'.2⟩ z hz.1 (e'.trans e.symm)).2 hr'.1
      linarith [hz.2.2.1])
  refine ⟨min σ₁ (min σ₂ (ρ / 2)), by positivity, fun σ i0 i1 => ?_⟩
  have i2 : σ ≤ σ₁ := i1.trans (min_le_left _ _)
  have i3 : σ ≤ σ₂ := i1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have i4 : σ ≤ ρ / 2 := i1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have g1 := (g1 σ i2).2.2
  refine ⟨fun p hp => ?_, fun p hp => (g1 p hp).1, fun p hp => ?_⟩
  · rcases hp with h | h | h
    · exact off_cl g3 i0 (by linarith) p (.inl h)
    · exact off_cl g3 i0 (by linarith) p (.inr h)
    · refine disjoint_left.1 (Disjoint.closure_right (disjoint_left.2 fun q h1 h2 => ?_) (N14_1.isOpen_low (-(17 * a / 16)))) h
      exact (g1 q (.inr (.inl h2))).1 (N10_8Fin.low_mono (by linarith) h1)
  · obtain ⟨ζ, -, -, -, rfl⟩ := hpt p (toV_sub hf.valid Γ hp)
    rw [N14_1FinOvl.low_log]
    by_contra h
    exact (g2 ζ).1 (not_lt.1 h) ⟨_, hp, by rw [CurveBorel.sdist_self]; exact s2⟩

end IGBlueprint.Lib.N14_1FinTrcRom
