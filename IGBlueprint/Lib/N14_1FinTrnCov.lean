import IGBlueprint.Lib.N14_1FinTrn
import IGBlueprint.Lib.N14_1FinTstArc
import IGBlueprint.Lib.N10_9FinMd
import IGBlueprint.Lib.N13_4FinBan

/-!
# Node 14.1, uniqueness: the cover by models without returns

`coverIn_of`: a cover by compact families of models gives a cover by models without returns, as soon as the left curve
itself has no returns at the ends of the inner windows (`InnerOk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint
open IGBlueprint.Lib.N10_9Fin (Rt Occ dl sh_rt isOpen_Rt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The curves without a given return form a closed set. -/
theorem isClosed_noReturn (b : ℝ) {d : ℝ} (hd : 0 ≤ d) : IsClosed {c : Curve | noReturn b d c} := by
  have e : {c : Curve | noReturn b d c} = {c : Curve | Occ c.rep (Rt b d)}ᶜ := ext fun c => noReturn_iff hd
  rw [e]
  exact (N10_9Fin.Ts.isOpen_occ (isOpen_Rt b d)).isClosed_compl

theorem noReturn_move {h b d : ℝ} (hd : 0 ≤ d) {c : Curve} (hc : noReturn (h + b) d c) : noReturn b d (moveHeight h c) := by
  rw [noReturn_iff hd] at hc ⊢
  intro ho
  refine hc ?_
  have h1 : Occ (dl h ∘ c.rep) (Rt b d) :=
    (N10_9Fin.Ts.occ_image (show Continuous (dl h) from N17_2Rev.continuous_dilation (Real.exp_pos _)) c _).1 ho
  rw [← sh_rt]
  exact h1

/-- A window of a curve has only the returns of the curve. -/
theorem noReturn_arc {h b d A : ℝ} (hA : 0 < A) (hd : 0 ≤ d) {c : Curve} (hc : halfChord c)
    (hr : noReturn (h + b) d c) : noReturn b d (arc A (moveHeight h c)) := by
  obtain ⟨u, t, hu, hut, ht, -, -, -, -, -, e⟩ := arc_eq_part (N13_4Fin.half_move h hc) hA
  have h1 := noReturn_move hd hr
  rw [e]
  rw [noReturn_iff hd] at h1 ⊢
  exact fun ho => h1 (N10_9Fin.Ts.occ_part hu hut.le ht ho)

/-- No returns at the ends of the two inner windows. -/
def InnerOk (a : ℝ) (n : ℕ) : Set Curve :=
  {x | ∀ e, noReturn (lev n e + 15 * a / 16) (a / 16) x ∧ noReturn (lev n e - 15 * a / 16) (a / 16) x}

/-- **The cover by models without returns.** -/
theorem coverIn_of {k : ℝ} {w : Word}
    (h : ∀ a₀ : ℝ, 0 < a₀ → ∃ a, a₀ ≤ a ∧ ∃ θ, 0 < θ ∧ θ < Real.pi / 8 ∧ ∃ K : End → Set Curve,
      (∀ e, IsCompact (K e) ∧ ∀ γ ∈ K e, Model a θ γ) ∧
      ∀ σ, Bichord k w σ → ∃ N : ℕ, ∀ n, N ≤ n → 1 / 2 ≤ (σ.map Prod.fst) (InK a n K ∩ InnerOk a n)) :
    CoverIn k w := by
  intro a₀ h0
  obtain ⟨a, ha, θ, h1, h2, K, hK, hc⟩ := h a₀ h0
  have ha0 : 0 < a := h0.trans_le ha
  have hd : 0 ≤ a / 16 := by positivity
  refine ⟨a, ha, θ, h1, h2, fun e => K e ∩ ({c | noReturn (15 * a / 16) (a / 16) c} ∩
    {c | noReturn (-(15 * a / 16)) (a / 16) c}), fun e => ⟨(hK e).1.inter_right
      ((isClosed_noReturn _ hd).inter (isClosed_noReturn _ hd)),
      fun γ hγ => { (hK e).2 γ hγ.1 with up := hγ.2.1, down := hγ.2.2 }⟩, fun σ hσ => ?_⟩
  obtain ⟨N, hN⟩ := hc σ hσ
  refine ⟨N, fun n hn => (hN n hn).trans (measure_mono_ae ?_)⟩
  have hl : ∀ᵐ x ∂σ.map Prod.fst, Lft x := (ae_map_iff measurable_fst.aemeasurable measurableSet_lft).2
    (hσ.2.1.mono fun z hz => ⟨hz.1.1, hz.1.2.2.1, hz.2.2.1⟩)
  filter_upwards [hl] with x hx h3
  intro e
  refine ⟨⟨(h3.1 e).1, noReturn_arc (by positivity) hd hx.chord (h3.2 e).1,
    noReturn_arc (by positivity) hd hx.chord ?_⟩, (h3.1 e).2⟩
  have h4 := (h3.2 e).2
  rwa [sub_eq_add_neg] at h4

end IGBlueprint.Lib.N14_1FinTst
