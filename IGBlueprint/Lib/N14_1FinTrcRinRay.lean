import IGBlueprint.Lib.N14_1FinTrcInn
import IGBlueprint.Lib.N11_3FinStp

/-!
# The step `RightIn`, second part: the straight ray in its box

`fits_ray`: the ray box fits the straight ray, except that the angle of the free sector is replaced by a negative number: `core`
does not use the free sector. `near_ext`, `near_rec`: the points near the two parts of the ray are in the regions of `RightT`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcRin
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinTrcInn

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {a θ : ℝ}

/-- The path of the straight ray. -/
def rp (a θ t : ℝ) : Sph := logPoint ⟨-(2 * a) + 4 * a * t, θ⟩

theorem rp_cont : Continuous (rp a θ) := by
  have h : Continuous fun t : ℝ => (⟨-(2 * a) + 4 * a * t, θ⟩ : ℂ) := by
    have e : (fun t : ℝ => (⟨-(2 * a) + 4 * a * t, θ⟩ : ℂ)) =
        fun t : ℝ => ((-(2 * a) + 4 * a * t : ℝ) : ℂ) + (θ : ℂ) * Complex.I := funext fun t => Complex.ext (by simp) (by simp)
    rw [e]; fun_prop
  exact continuous_logPoint.comp h

theorem radial_seg : N14_1FinTst.radial a θ = seg (rp a θ) 0 1 := (seg_all _).symm

theorem turn_radial (e : End) : turn e (N14_1FinTst.radial a θ) = N14_1FinTst.radial a θ := by
  cases e
  · rfl
  show ((N14_1FinTst.radial a θ).map antiExchange).rev = _
  rw [radial_seg, map_seg continuous_anti rp_cont.continuousOn I0 I1,
    seg_rev (continuous_anti.comp rp_cont).continuousOn I0 I1]
  refine N17_2Chart.ofFun_congr fun u => ?_
  show antiExchange (logPoint _) = logPoint _
  rw [anti_log]
  congr 1
  refine Complex.ext ?_ ?_
  · simp; ring
  · simp

theorem log_eq {ζ ζ' : ℂ} (h1 : 0 < ζ.im) (h2 : ζ.im < Real.pi) (h1' : 0 < ζ'.im) (h2' : ζ'.im < Real.pi)
    (h : logPoint ζ = logPoint ζ') : ζ = ζ' :=
  Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) h2.le (by linarith) h2'.le (OnePoint.coe_injective h)

variable (ha : 1 ≤ a) (h0 : 0 < θ) (h1 : θ < Real.pi / 8)

include h0 h1 in
/-- A point of the ray in the box is on the axis. -/
theorem rp_box {t : ℝ} {z : ℂ} (hz : z ∈ EndBox.frame) (h : (rayBox θ).F z = rp a θ t) :
    z.im = 0 ∧ θ / 32 * z.re = -(2 * a) + 4 * a * t := by
  have h : logPoint _ = logPoint _ := h
  rw [ray_arg] at h
  obtain ⟨h2, h3⟩ := abs_le.1 hz.2
  have hp := Real.pi_pos
  have h4 := log_eq (by show 0 < θ / 32 * z.im + θ; nlinarith) (by show θ / 32 * z.im + θ < Real.pi; nlinarith) h0
    (by show θ < Real.pi; linarith) h
  have h5 := congrArg Complex.re h4
  have h6 := congrArg Complex.im h4
  dsimp only at h5 h6
  exact ⟨by have : θ / 32 * z.im = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left (by positivity), h5⟩

theorem box_rp {t c : ℝ} (h : θ / 32 * c = -(2 * a) + 4 * a * t) : (rayBox θ).F (c : ℂ) = rp a θ t := by
  show logPoint _ = logPoint _
  rw [ray_arg]
  refine congrArg _ (Complex.ext ?_ ?_)
  · simpa using h
  · simp

include h0 h1 in
theorem line_rp {t c : ℝ} (hc : c ∈ Icc (-4 : ℝ) 5) : rp a θ t ∈ (rayBox θ).line c ↔ θ / 32 * c = -(2 * a) + 4 * a * t := by
  constructor
  · rintro ⟨z, ⟨hz, rfl⟩, e⟩
    exact (rp_box h0 h1 hz e).2
  · exact fun h => ⟨c, ⟨ofReal_frame hc, by simp⟩, box_rp h⟩

include ha in
theorem time_eq {x : ℝ} : -(2 * a) + 4 * a * (1 / 2 + x / (4 * a)) = x := by
  have : a ≠ 0 := by positivity
  field_simp; ring

include ha h0 h1 in
/-- **The ray crosses its box.** -/
theorem cross_ray : Cross (rayBox θ) (rp a θ) (1 / 2) (1 / 2 + θ / 16 / (4 * a)) := by
  have hp := Real.pi_lt_four
  have ha0 : 0 < a := by linarith
  have h5 : θ / 16 / (4 * a) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h6 : 0 < θ / 16 / (4 * a) := by positivity
  have e2 := time_eq ha (x := θ / 16)
  have e0 : -(2 * a) + 4 * a * (1 / 2) = 0 := by ring
  refine ⟨by norm_num, by linarith, by linarith, ?_, fun s hs h => ?_, ?_, fun s hs h => ?_⟩
  · exact (line_rp h0 h1 (by norm_num)).2 (by rw [e2]; ring)
  · have := (line_rp h0 h1 (by norm_num)).1 h
    nlinarith [hs.2]
  · exact (line_rp h0 h1 (by norm_num)).2 (by rw [e0]; ring)
  · have := (line_rp h0 h1 (by norm_num)).1 h
    nlinarith [hs.1]

include h0 h1 in
theorem radial_simple (ha : 0 < a) : (N14_1FinTst.radial a θ).Simple := by
  refine simple_ofFun rp_cont.continuousOn fun s _ t _ h => ?_
  have hp := Real.pi_pos
  have h2 := congrArg Complex.re (log_eq h0 (show θ < Real.pi by linarith) h0 (show θ < Real.pi by linarith) h)
  dsimp only at h2
  exact mul_left_cancel₀ (show 4 * a ≠ 0 by positivity) (by linarith)

include ha h0 h1 in
/-- **The ray box fits the straight ray**, without the free sector. -/
theorem fits_ray : Fits (a / 2) (-1) (rayBox θ) (N14_1FinTst.radial a θ) := by
  have hp := Real.pi_lt_four
  have ha0 : 0 < a := by linarith
  have hF : ContinuousOn (rp a θ) I := rp_cont.continuousOn
  refine ⟨rayBox_valid h0 h1, ?_, fun ζ h2 h3 => by linarith, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    show logPoint _ ∈ _
    rw [ray_arg, N14_1FinTrcBox.band_log, abs_le]
    have := hz.1.1
    have := hz.1.2
    constructor <;> dsimp only <;> nlinarith
  · rintro p ⟨hp1, z, hz, rfl⟩
    rw [radial_seg, seg_trace hF I0 I1] at hp1
    obtain ⟨t, -, e⟩ := hp1
    exact ⟨z, ⟨hz, (rp_box h0 h1 hz e.symm).1⟩, rfl⟩
  · obtain ⟨φ, g1, g2, g3, g4, g4', g5, g6⟩ := N11_1FinFin.clock_exists hF
    set u := 1 / 2 + θ / 32 * (-4) / (4 * a) with hu
    set v := 1 / 2 + θ / 32 * 5 / (4 * a) with hv
    have eu := time_eq ha (x := θ / 32 * (-4))
    have ev := time_eq ha (x := θ / 32 * 5)
    rw [← hu] at eu; rw [← hv] at ev
    have iu : 0 ≤ u := by nlinarith
    have huv : u < v := by nlinarith
    have iv : v ≤ 1 := by nlinarith
    have mu : u ∈ I := ⟨iu, huv.le.trans iv⟩
    have mv : v ∈ I := ⟨iu.trans huv.le, iv⟩
    have fu : (N14_1FinTst.radial a θ).run (φ u) = (rayBox θ).F (-4) := by
      have := box_rp (a := a) (t := u) (c := -4) eu.symm
      push_cast at this
      exact (g6 u mu).trans this.symm
    have fv : (N14_1FinTst.radial a θ).run (φ v) = (rayBox θ).F 5 := by
      have := box_rp (a := a) (t := v) (c := 5) ev.symm
      push_cast at this
      exact (g6 v mv).trans this.symm
    have hlt : φ u < φ v := by
      refine lt_of_le_of_ne (g1 mu mv huv.le) fun e => ?_
      rw [e] at fu
      have h7 := (rayBox_valid h0 h1).2.1 (show (-4 : ℂ) ∈ EndBox.frame by constructor <;> norm_num)
        (show (5 : ℂ) ∈ EndBox.frame by constructor <;> norm_num) (fu.symm.trans fv)
      norm_num at h7
    refine ⟨φ u, φ v, (g3 mu).1, hlt, (g3 mv).2, fu, fv, ?_⟩
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨s, hs, rfl⟩ := g5 r ⟨(g3 mu).1.trans hr.1, hr.2.trans (g3 mv).2⟩
      have key : ∃ s' ∈ Icc u v, φ s' = φ s := by
        rcases lt_or_ge s u with h | h
        · exact ⟨u, ⟨le_rfl, huv.le⟩, le_antisymm hr.1 (g1 hs mu h.le)⟩
        rcases lt_or_ge v s with h' | h'
        · exact ⟨v, ⟨huv.le, le_rfl⟩, le_antisymm (g1 mv hs h'.le) hr.2⟩
        · exact ⟨s, ⟨h, h'⟩, rfl⟩
      obtain ⟨s', hs', e⟩ := key
      rw [← e]
      have e2 : -(2 * a) + 4 * a * s' = θ / 32 * ((-(2 * a) + 4 * a * s') / (θ / 32)) := by field_simp
      refine ⟨(((-(2 * a) + 4 * a * s') / (θ / 32) : ℝ) : ℂ), ⟨ofReal_frame ⟨?_, ?_⟩, Complex.ofReal_im _⟩, ?_⟩
      · rw [le_div_iff₀ (by positivity)]; nlinarith [hs'.1]
      · rw [div_le_iff₀ (by positivity)]; nlinarith [hs'.2]
      · exact (box_rp e2.symm).trans (g6 s' ⟨iu.trans hs'.1, hs'.2.trans iv⟩).symm
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      have e2 := time_eq ha (x := θ / 32 * z.re)
      have h8 : 1 / 2 + θ / 32 * z.re / (4 * a) ∈ Icc u v := by
        constructor
        · by_contra h; nlinarith [hz.1.1, not_le.1 h]
        · by_contra h; nlinarith [hz.1.2, not_le.1 h]
      have h9 : 1 / 2 + θ / 32 * z.re / (4 * a) ∈ I := ⟨iu.trans h8.1, h8.2.trans iv⟩
      refine ⟨φ _, ⟨g1 mu h9 h8.1, g1 h9 mv h8.2⟩, ?_⟩
      have e3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz0])
      rw [e3]
      exact (g6 _ h9).trans (box_rp e2.symm).symm

/-- A neighborhood of a part of the ray in an open region. -/
theorem near_part {V : Set ℂ} (hV : IsOpen V) {c d : ℝ} (hc : c ∈ I) (hd : d ∈ I) (hcd : c ≤ d)
    (h : ∀ t ∈ Icc c d, (⟨-(2 * a) + 4 * a * t, θ⟩ : ℂ) ∈ V) :
    ∃ σ : ℝ, 0 < σ ∧ nbr σ (seg (rp a θ) c d) ⊆ logPoint '' V := by
  have hK : IsCompact (rp a θ '' Icc c d) := isCompact_Icc.image rp_cont
  obtain ⟨σ, hσ, h2⟩ := gap hK (isOpen_log hV).isClosed_compl (disjoint_left.2 (by
    rintro _ ⟨t, ht, rfl⟩ hn; exact hn ⟨_, h t ht, rfl⟩))
  refine ⟨σ, hσ, fun q ⟨p, hp, hd'⟩ => not_not.1 (h2 p ?_ q ((CurveBorel.dist_le_sdist _ _).trans_lt hd'))⟩
  rwa [seg_trace rp_cont.continuousOn hc hd, uIcc_of_le hcd] at hp

include ha h0 h1 in
/-- **Near the two parts of the ray** the curve is in the regions of the right test. -/
theorem near_regions : ∃ σ : ℝ, 0 < σ ∧ nbr σ ((rayBox θ).toV (N14_1FinTst.radial a θ)) ⊆ rext a θ ∧
    nbr σ ((rayBox θ).fromW (N14_1FinTst.radial a θ)) ⊆ rrec a θ := by
  have hX := cross_ray ha h0 h1
  have ha0 : 0 < a := by linarith
  have e2 := time_eq ha (x := θ / 16)
  obtain ⟨-, -, e3, e4, -⟩ := hX.pieces (rayBox_valid h0 h1) rp_cont.continuousOn le_rfl hX.S0 hX.T1 le_rfl
  rw [← radial_seg] at e3 e4
  have im : IsOpen {ζ : ℂ | |ζ.im - θ| < θ / 8} :=
    isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const
  have h8 : |θ - θ| < θ / 8 := by rw [sub_self, abs_zero]; positivity
  have iT : 1 / 2 + θ / 16 / (4 * a) ∈ I := ⟨hX.S0.trans hX.ST, hX.T1⟩
  obtain ⟨σ₁, s1, n1⟩ := near_part (a := a) (θ := θ) ((isOpen_lt Complex.continuous_re continuous_const).inter im)
    (V := {ζ : ℂ | ζ.re < θ / 64} ∩ _) I0 (d := 1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
    fun t ht => ⟨by show -(2 * a) + 4 * a * t < θ / 64; nlinarith [ht.2], h8⟩
  obtain ⟨σ₂, s2, n2⟩ := near_part (a := a) (θ := θ) ((isOpen_lt continuous_const Complex.continuous_re).inter im)
    (V := {ζ : ℂ | θ / 32 < ζ.re} ∩ _) iT I1 hX.T1
    fun t ht => ⟨by show θ / 32 < -(2 * a) + 4 * a * t; nlinarith [ht.1], h8⟩
  refine ⟨min σ₁ σ₂, lt_min s1 s2, ?_, ?_⟩
  · rw [e3]
    exact fun q ⟨p, hp, h⟩ => Or.inr (n1 ⟨p, hp, h.trans_le (min_le_left _ _)⟩)
  · rw [e4]
    exact fun q ⟨p, hp, h⟩ => Or.inr (n2 ⟨p, hp, h.trans_le (min_le_right _ _)⟩)

end IGBlueprint.Lib.N14_1FinTrcRin
