import IGBlueprint.Lib.N34_3Defs
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6CompactInverse
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.CurveBorel

/-! The traversal of the wide disk is read from the disk's chart code and its field
(Node 34.3, piece 15). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- The chart code of a lens. -/
private abbrev LensCode := Window × (Sph → Sph) × ℝ

/-! ### The packed strip -/

private theorem squeeze_continuous : Continuous squeeze := by
  unfold squeeze
  exact (continuous_const.mul Real.continuous_arctan).div_const _

private theorem squeeze_injective : Injective squeeze := by
  intro a b h
  unfold squeeze at h
  have h' := (div_left_inj' Real.pi_ne_zero).1 h
  exact Real.arctan_injective (mul_left_cancel₀ two_ne_zero h')

private theorem abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 := by
  unfold squeeze
  rw [abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos, abs_mul, abs_two]
  have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  linarith

private theorem packed_injective : Injective packed := by
  intro a b h
  have h' := OnePoint.coe_injective h
  have hre : squeeze a.re = squeeze b.re := by
    simpa using congrArg Complex.re h'
  have him : (1 - |squeeze a.re|) * squeeze a.im = (1 - |squeeze b.re|) * squeeze b.im := by
    have := congrArg Complex.im h'
    simpa using this
  rw [hre] at him
  have h1 : (1 - |squeeze b.re|) ≠ 0 := (sub_pos.2 (abs_squeeze_lt _)).ne'
  exact Complex.ext (squeeze_injective hre) (squeeze_injective (mul_left_cancel₀ h1 him))

private theorem packed_continuous : Continuous packed := by
  unfold packed
  refine N1_1.continuous_pt.comp ?_
  have h1 : Continuous fun z : ℂ => squeeze z.re := squeeze_continuous.comp Complex.continuous_re
  have h2 : Continuous fun z : ℂ => squeeze z.im := squeeze_continuous.comp Complex.continuous_im
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)

private theorem unpack_packed (y : ℂ) : unpack (packed y) = y :=
  packed_injective (Classical.epsilon_spec (p := fun z => packed z = packed y) ⟨y, rfl⟩)

private theorem measurable_unpack : Measurable unpack := by
  have he : MeasurableEmbedding packed := packed_continuous.measurableEmbedding packed_injective
  have h : unpack = extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [packed_injective.extend_apply, unpack_packed]
      rfl
    · rw [extend_apply' _ _ _ hx]
      unfold unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

private theorem measurable_expPacked : Measurable expPacked := by
  unfold expPacked
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact N1_1.continuous_pt.measurable.comp (Complex.measurable_exp.comp measurable_unpack)

private theorem expPacked_packed (y : ℂ) : expPacked (packed y) = pt (Complex.exp y) := by
  have h : ∀ c : ℝ, |c| = 1 → packed y ≠ pt (c : ℂ) := by
    intro c hc h
    have h' := congrArg Complex.re (OnePoint.coe_injective h)
    have h'' : squeeze y.re = c := by simpa using h'
    have := abs_squeeze_lt y.re
    rw [h'', hc] at this
    exact lt_irrefl _ this
  have h1 : packed y ≠ pt (-1) := by simpa using h (-1) (by simp)
  have h2 : packed y ≠ pt 1 := by simpa using h 1 (by simp)
  unfold expPacked
  rw [if_neg h1, if_neg h2, unpack_packed]

private theorem measurable_translate (z : ℂ) : Measurable (translate z) := by
  have h : translate z = ⇑((Homeomorph.addRight z).onePointCongr) := by
    funext x
    cases x <;> rfl
  rw [h]
  exact (Homeomorph.continuous _).measurable

/-! ### Charts of a valid lens -/

private theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

private theorem pt_mem_half {w : ℂ} (hw : w ∈ H) : pt w ∈ half := mem_image_of_mem _ hw

private theorem chart_pt {l : Lens} (hv : l.valid) {w : ℂ} (hw : w ∈ H) :
    l.chart (pt w) = packed (l.liftMap w) ∧ l.liftMap w ∈ points l.dom := by
  obtain ⟨y, hy, e⟩ := hv.2.1 (pt_mem_half hw)
  have h : l.liftMap w = y := by
    change unpack (l.chart (pt w)) = y
    rw [← e, unpack_packed]
  rw [h]
  exact ⟨e.symm, hy⟩

private theorem liftMap_differentiableOn {l : Lens} (hv : l.valid) :
    DifferentiableOn ℂ l.liftMap H := by
  intro w hw
  have h := hv.1.2.2.2.2 w (pt_mem_half hw) (by exact OnePoint.coe_ne_infty _)
  exact h.differentiableWithinAt

private theorem liftMap_injOn {l : Lens} (hv : l.valid) : InjOn l.liftMap H := by
  intro a ha b hb h
  have h' : l.chart (pt a) = l.chart (pt b) := by
    rw [(chart_pt hv ha).1, (chart_pt hv hb).1, h]
  have := hv.2.2.2.1.injOn (subset_closure (pt_mem_half ha)) (subset_closure (pt_mem_half hb)) h'
  exact OnePoint.coe_injective this

private theorem chartAt_pt {l : Lens} (hv : l.valid) (z : ℂ) {w : ℂ} (hw : w ∈ H) :
    l.chartAt z (pt w) = pt (Complex.exp (l.liftMap w) + z) := by
  change translate z (expPacked (l.chart (pt w))) = _
  rw [(chart_pt hv hw).1, expPacked_packed]
  rfl

/-- The chart of the disk in the plane. -/
private def diskMap (l : Lens) (z w : ℂ) : ℂ := Complex.exp (l.liftMap w) + z

private theorem diskMap_differentiableOn {l : Lens} (hv : l.valid) (z : ℂ) :
    DifferentiableOn ℂ (diskMap l z) H :=
  ((liftMap_differentiableOn hv).cexp).add_const z

section Disk

variable {l : Lens} {z : ℂ} {V : Window}

private theorem diskMap_injOn (hv : l.valid)
    (hS : StripChart (l.chartAt z) (onSphere V) (pt z) pole) : InjOn (diskMap l z) H := by
  intro a ha b hb h
  have h' : l.chartAt z (pt a) = l.chartAt z (pt b) := by
    rw [chartAt_pt hv z ha, chartAt_pt hv z hb]
    exact congrArg pt h
  exact OnePoint.coe_injective (hS.1.1.1.2.2.1.injOn (pt_mem_half ha) (pt_mem_half hb) h')

private theorem diskMap_image (hv : l.valid)
    (hS : StripChart (l.chartAt z) (onSphere V) (pt z) pole) : diskMap l z '' H = points V := by
  have hb := hS.1.1.1.2.2.1
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := hb.mapsTo (pt_mem_half hw)
    rw [chartAt_pt hv z hw] at h
    obtain ⟨y, hy, e⟩ := h
    rw [show diskMap l z w = y from (OnePoint.coe_injective e).symm]
    exact hy
  · intro hv'
    obtain ⟨p, ⟨w, hw, rfl⟩, e⟩ := hb.surjOn (mem_image_of_mem pt hv')
    rw [chartAt_pt hv z hw] at e
    exact ⟨w, hw, OnePoint.coe_injective e⟩

end Disk

/-! ### The lift of the derivative -/

private theorem const_of_cis {S : Set ℂ} (hS : IsPreconnected S) {e : ℂ → ℝ}
    (hc : ContinuousOn e S) (h1 : ∀ x ∈ S, cis (e x) = 1) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    e a = e b := by
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ e a < e b := by
    intro a ha b hb hlt
    have hd : cis (e b - e a) = 1 := by
      have h : cis (e b - e a) * cis (e a) = cis (e b) := by
        unfold cis
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h1 a ha, h1 b hb, mul_one] at h
      exact h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hd
    have hn' : e b - e a = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hn1 : (1 : ℤ) ≤ n := by
      by_contra h
      have h0 : n ≤ 0 := by omega
      have : (n : ℝ) ≤ 0 := by exact_mod_cast h0
      nlinarith [Real.pi_pos]
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hm : e a + π ∈ Icc (e a) (e b) :=
      ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    obtain ⟨x, hx, hex⟩ := hS.intermediate_value ha hb hc hm
    have h3 := h1 x hx
    have h4 : cis (e x) = -cis (e a) := by
      rw [hex]
      unfold cis
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [h4, h1 a ha] at h3
    norm_num at h3
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

private theorem isPreconnected_punctured (a : ℂ) (ρ : ℝ) :
    IsPreconnected (ball a ρ \ {a}) := by
  have h : ball a ρ \ {a}
      = (fun p : ℝ × ℝ => a + p.1 * cis p.2) '' (Ioo 0 ρ ×ˢ univ) := by
    ext b
    constructor
    · rintro ⟨hb, hne⟩
      have hne' : b - a ≠ 0 := sub_ne_zero.2 hne
      refine ⟨(‖b - a‖, (b - a).arg), ⟨⟨norm_pos_iff.2 hne', ?_⟩, mem_univ _⟩, ?_⟩
      · rwa [← dist_eq_norm]
      · simp only [cis]
        rw [Complex.norm_mul_exp_arg_mul_I]
        ring
    · rintro ⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩
      have hn : ‖(t : ℂ) * cis s‖ = t := by
        rw [norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
        exact ht.2
      · intro he
        have h0 : (t : ℂ) * cis s = 0 := by
          have := congrArg (fun x => x - a) (mem_singleton_iff.1 he)
          simpa using this
        rw [h0, norm_zero] at hn
        exact ht.1.ne hn
  rw [h]
  refine ((convex_Ioo 0 ρ).isPreconnected.prod isPreconnected_univ).image _ ?_
  have hc : Continuous fun p : ℝ × ℝ => a + p.1 * cis p.2 := by
    unfold cis
    fun_prop
  exact hc.continuousOn

private theorem argument_spec {l : Lens} (hv : l.valid) :
    ContinuousOn l.argument H ∧ ∀ w ∈ H, ArgOf (l.argument w) (deriv l.liftMap w) := by
  have hd := liftMap_differentiableOn hv
  have hdne : ∀ w ∈ H, deriv l.liftMap w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H' hd (liftMap_injOn hv) hw
  have hdc : ContinuousOn (deriv l.liftMap) H := (hd.deriv isOpen_H').continuousOn
  have hsub : H ⊆ closure H \ {0} := by
    intro w hw
    refine ⟨subset_closure hw, fun h => ?_⟩
    have h' : w = 0 := h
    have hw' : 0 < w.im := hw
    rw [h'] at hw'
    exact lt_irrefl _ hw'
  have key : ∀ z ∈ H, ContinuousAt l.argument z ∧ ArgOf (l.argument z) (deriv l.liftMap z) := by
    intro z hz
    set f := l.liftMap with hf
    set D := deriv f z with hD
    have hD0 : D ≠ 0 := hdne z hz
    have hs : HasStrictDerivAt f D z :=
      ((hd.analyticOnNhd isOpen_H') z hz).hasStrictDerivAt
    let q : ℂ → ℂ → ℂ := fun a b => (f b - f a) / (b - a)
    have hε : (0 : ℝ) < ‖D‖ / 2 := by
      have := norm_pos_iff.2 hD0
      linarith
    have hev := hs.hasStrictFDerivAt.isLittleO.def hε
    obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨r2, hr2, h2⟩ := Metric.isOpen_iff.1 isOpen_H' z hz
    obtain ⟨r, hr, hrr1, hrr2⟩ : ∃ r > 0, r ≤ r1 ∧ r ≤ r2 :=
      ⟨min r1 r2, lt_min hr1 hr2, min_le_left _ _, min_le_right _ _⟩
    have hball : ball z r ⊆ H := (ball_subset_ball hrr2).trans h2
    have hq : ∀ a ∈ ball z r, ∀ b ∈ ball z r, a ≠ b → ‖q a b / D - 1‖ ≤ 1 / 2 := by
      intro a ha b hb hab
      have hp : dist (b, a) (z, z) < r1 := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le hb hrr1) (lt_of_lt_of_le ha hrr1)
      have h3 := h1 hp
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h3
      have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
      have h4 : q a b / D - 1 = (f b - f a - (b - a) * D) / ((b - a) * D) := by
        simp only [q]
        field_simp
      rw [h4, norm_div, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.2 hba) (norm_pos_iff.2 hD0))]
      calc ‖f b - f a - (b - a) * D‖ ≤ ‖D‖ / 2 * ‖b - a‖ := h3
        _ = 1 / 2 * (‖b - a‖ * ‖D‖) := by ring
    have hre : ∀ x : ℂ, ‖x - 1‖ ≤ 1 / 2 → x ∈ Complex.slitPlane ∧ x ≠ 0 := by
      intro x hx
      have h5 : |(x - 1).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hx
      rw [Complex.sub_re, Complex.one_re, abs_le] at h5
      have h6 : 0 < x.re := by linarith [h5.1]
      refine ⟨Complex.mem_slitPlane_iff.2 (Or.inl h6), fun h => ?_⟩
      rw [h] at h6
      exact lt_irrefl _ h6
    set θ := D.arg with hθ
    let e : ℂ → ℂ → ℝ := fun a b => l.turn a b - (q a b / D).arg - θ
    have hturn := hv.2.2.2.2
    have hcis : ∀ a ∈ ball z r, ∀ b ∈ ball z r, a ≠ b → cis (e a b) = 1 := by
      intro a ha b hb hab
      have h7 := (hturn.2 a (hsub (hball ha)) b (hsub (hball hb)) hab).1
      have h8 : q a b = (‖q a b‖ : ℂ) * cis (l.turn a b) := h7.2
      have hq0 : q a b ≠ 0 := h7.1
      have hqD : q a b / D ≠ 0 := div_ne_zero hq0 hD0
      have h9 : cis (l.turn a b) = cis (e a b) * cis ((q a b / D).arg) * cis θ := by
        unfold cis
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [e]
        push_cast
        ring
      have h10 : ((‖q a b / D‖ : ℝ) : ℂ) * cis ((q a b / D).arg) = q a b / D :=
        Complex.norm_mul_exp_arg_mul_I _
      have h11 : (‖D‖ : ℂ) * cis θ = D := Complex.norm_mul_exp_arg_mul_I _
      have hn : ‖q a b / D‖ * ‖D‖ = ‖q a b‖ := by
        rw [norm_div (q a b) D, div_mul_cancel₀ _ (norm_pos_iff.2 hD0).ne']
      have h12 : q a b = cis (e a b) * q a b := by
        calc q a b = (‖q a b‖ : ℂ) * cis (l.turn a b) := h8
          _ = cis (e a b) * (((‖q a b / D‖ : ℝ) : ℂ) * cis ((q a b / D).arg)) *
                ((‖D‖ : ℂ) * cis θ) := by
              rw [h9, ← hn]
              push_cast
              ring
          _ = cis (e a b) * q a b := by
              rw [h10, h11, mul_assoc, div_mul_cancel₀ _ hD0]
      have := mul_right_cancel₀ hq0 (show cis (e a b) * q a b = 1 * q a b by rw [one_mul]; exact h12.symm)
      exact this
    have hρ : ∀ a ∈ ball z (r / 2), ball a (r / 2) ⊆ ball z r := by
      intro a ha
      refine ball_subset_ball' ?_
      have := mem_ball.1 ha
      linarith
    have hhalf : ball z (r / 2) ⊆ ball z r := ball_subset_ball (by linarith)
    have hconst : ∀ a ∈ ball z (r / 2), ∀ b ∈ ball a (r / 2) \ {a}, ∀ b' ∈ ball a (r / 2) \ {a},
        e a b = e a b' := by
      intro a ha b hb b' hb'
      refine const_of_cis (isPreconnected_punctured a (r / 2)) ?_ ?_ hb hb'
      · intro x hx
        have hxz : x ∈ ball z r := hρ a ha hx.1
        have hax : a ≠ x := fun h => hx.2 h.symm
        have hqc : ContinuousWithinAt (fun x => q a x / D) (ball a (r / 2) \ {a}) x := by
          have hfx : ContinuousAt f x := hd.continuousOn.continuousAt (isOpen_H'.mem_nhds (hball hxz))
          have h29 := ((hfx.sub (continuousAt_const (y := f a))).div
            (continuousAt_id.sub (continuousAt_const (y := a)))
            (sub_ne_zero.2 hax.symm)).div_const D
          exact h29.continuousWithinAt
        have htc : ContinuousWithinAt (fun x => l.turn a x) (ball a (r / 2) \ {a}) x := by
          have h13 := hturn.1 (a, x) ⟨hsub (hball (hhalf ha)), hsub (hball hxz), hax⟩
          have hm : MapsTo (fun x : ℂ => (a, x)) (ball a (r / 2) \ {a})
              {p : ℂ × ℂ | p.1 ∈ closure H \ {0} ∧ p.2 ∈ closure H \ {0} ∧ p.1 ≠ p.2} :=
            fun y hy => ⟨hsub (hball (hhalf ha)), hsub (hball (hρ a ha hy.1)), fun h => hy.2 h.symm⟩
          exact h13.comp (Continuous.prodMk_right a).continuousWithinAt hm
        have hac : ContinuousWithinAt (fun x => (q a x / D).arg) (ball a (r / 2) \ {a}) x :=
          ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun x => q a x / D)
            (Complex.continuousAt_arg (hre _ (hq a (hhalf ha) x hxz hax)).1) hqc
        exact (htc.sub hac).sub continuousWithinAt_const
      · intro x hx
        exact hcis a (hhalf ha) x (hρ a ha hx.1) (fun h => hx.2 h.symm)
    have hsymm : ∀ a ∈ ball z r, ∀ b ∈ ball z r, a ≠ b → e a b = e b a := by
      intro a ha b hb hab
      have h14 := (hturn.2 a (hsub (hball ha)) b (hsub (hball hb)) hab).2
      have h15 : q a b = q b a := by
        simp only [q]
        rw [← neg_sub (f a), ← neg_sub a, neg_div_neg_eq]
      simp only [e, h14, h15]
    have hr8 : (0 : ℝ) < r / 8 := by linarith
    set z1 : ℂ := z + (r / 8 : ℝ) with hz1
    have hz1d : dist z1 z = r / 8 := by
      rw [hz1, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr8.le]
    have hz1ne : z1 ≠ z := by
      intro h
      rw [h, dist_self] at hz1d
      exact hr8.ne hz1d
    have hz4 : z ∈ ball z (r / 4) := mem_ball_self (by linarith)
    have hz14 : z1 ∈ ball z (r / 4) := by
      rw [mem_ball, hz1d]
      linarith
    have h42 : ball z (r / 4) ⊆ ball z (r / 2) := ball_subset_ball (by linarith)
    have hnear : ∀ a ∈ ball z (r / 4), ∀ b ∈ ball z (r / 4), b ∈ ball a (r / 2) := by
      intro a ha b hb
      rw [mem_ball] at ha hb ⊢
      have := dist_triangle_right b a z
      linarith
    set M := e z z1 with hM
    have hzM : ∀ a ∈ ball z (r / 4), ∀ b ∈ ball a (r / 2) \ {a}, e a b = M := by
      intro a ha b hb
      by_cases haz : a = z
      · subst haz
        exact hconst a (h42 ha) b hb z1 ⟨hnear a ha z1 hz14, hz1ne⟩
      · have h16 : a ∈ ball z (r / 2) \ {z} := ⟨h42 ha, haz⟩
        have h17 : z ∈ ball a (r / 2) \ {a} := ⟨hnear a ha z hz4, Ne.symm haz⟩
        rw [hconst a (h42 ha) b hb z h17,
          hsymm a (hhalf (h42 ha)) z (hhalf (h42 hz4)) haz,
          hconst z (h42 hz4) a h16 z1 ⟨hnear z hz4 z1 hz14, hz1ne⟩]
    have hform : ∀ a ∈ ball z (r / 4),
        l.argument a = θ + (deriv f a / D).arg + M ∧ deriv f a / D ∈ Complex.slitPlane := by
      intro a ha
      have haz : a ∈ ball z r := hhalf (h42 ha)
      have haH : a ∈ H := hball haz
      have hlim : Tendsto (fun b => q a b) (𝓝[≠] a) (𝓝 (deriv f a)) := by
        have h18 := ((hd a haH).differentiableAt (isOpen_H'.mem_nhds haH)).hasDerivAt
        have h19 := h18.tendsto_slope
        refine h19.congr fun b => ?_
        rw [slope_def_field]
      have hevb : ∀ᶠ b in 𝓝[≠] a, b ∈ ball a (r / 2) \ {a} := by
        have h20 : ∀ᶠ b in 𝓝[≠] a, b ∈ ball a (r / 2) :=
          mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (by linarith))
        filter_upwards [h20, self_mem_nhdsWithin] with b hb1 hb2
        exact ⟨hb1, hb2⟩
      have hbound : ‖deriv f a / D - 1‖ ≤ 1 / 2 := by
        have h21 : Tendsto (fun b => ‖q a b / D - 1‖) (𝓝[≠] a) (𝓝 ‖deriv f a / D - 1‖) :=
          ((hlim.div_const D).sub_const 1).norm
        refine le_of_tendsto h21 ?_
        filter_upwards [hevb] with b hb
        exact hq a haz b (hρ a (h42 ha) hb.1) (fun h => hb.2 h.symm)
      have hsp := (hre _ hbound).1
      refine ⟨?_, hsp⟩
      have h22 : Tendsto (fun b => (q a b / D).arg + θ + M) (𝓝[≠] a)
          (𝓝 ((deriv f a / D).arg + θ + M)) :=
        ((((Complex.continuousAt_arg hsp).tendsto.comp (hlim.div_const D)).add_const θ).add_const M)
      have h23 : Tendsto (l.turn a) (𝓝[≠] a) (𝓝 ((deriv f a / D).arg + θ + M)) := by
        refine h22.congr' ?_
        filter_upwards [hevb] with b hb
        have := hzM a ha b hb
        simp only [e] at this
        linarith
      rw [Lens.argument, h23.limUnder_eq]
      ring
    have h4n : ball z (r / 4) ∈ 𝓝 z := ball_mem_nhds z (by linarith)
    constructor
    · have h24 : ContinuousAt (fun a => θ + (deriv f a / D).arg + M) z := by
        have h25 : ContinuousAt (fun a => deriv f a / D) z :=
          (hdc.continuousAt (isOpen_H'.mem_nhds hz)).div_const D
        have h25' : ContinuousAt (fun a => (deriv f a / D).arg) z :=
          ContinuousAt.comp (g := Complex.arg) (f := fun a => deriv f a / D)
            (Complex.continuousAt_arg (hform z hz4).2) h25
        exact (continuousAt_const.add h25').add continuousAt_const
      refine h24.congr ?_
      filter_upwards [h4n] with a ha
      exact (hform a ha).1.symm
    · refine ⟨hD0, ?_⟩
      have h26 := (hform z hz4).1
      rw [← hD, div_self hD0, Complex.arg_one, add_zero] at h26
      have h27 : cis M = 1 := hcis z (hhalf (h42 hz4)) z1 (hhalf (h42 hz14)) hz1ne.symm
      have h28 : cis (l.argument z) = cis θ := by
        rw [h26]
        unfold cis at h27 ⊢
        push_cast
        rw [add_mul, Complex.exp_add, h27, mul_one]
      rw [h28]
      exact (Complex.norm_mul_exp_arg_mul_I D).symm
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2⟩

/-! ### Measurability of the chart data -/

private theorem measurable_argLift {X : Type} [MeasurableSpace X] (α : X → ℂ → ℝ)
    (d : X → ℂ → ℂ) (hα : ∀ x, ContinuousOn (α x) H) (had : ∀ x, ∀ w ∈ H, ArgOf (α x w) (d x w))
    (hd : ∀ w ∈ H, Measurable fun x => d x w) (h0 : Measurable fun x => α x Complex.I) :
    ∀ w ∈ H, Measurable fun x => α x w := by
  intro w hw
  let γ : ℝ → ℂ := fun t => Complex.I + t * (w - Complex.I)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ H := by
    intro t ht
    have hw' : 0 < w.im := hw
    change 0 < (γ t).im
    have : (γ t).im = (1 - t) + t * w.im := by
      simp [γ]
      ring
    rw [this]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h hw'
      linarith [ht.2]
  have hmem : ∀ n j : ℕ, j ≤ n → 0 < n → ((j : ℝ) / n) ∈ Icc (0 : ℝ) 1 := by
    intro n j hj hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hj)⟩
  let S : ℕ → X → ℝ := fun n x => α x Complex.I +
    ∑ j ∈ Finset.range (n + 1),
      (d x (γ (((j + 1 : ℕ) : ℝ) / (n + 1 : ℕ))) / d x (γ ((j : ℝ) / (n + 1 : ℕ)))).arg
  have hS : ∀ n, Measurable (S n) := by
    intro n
    refine h0.add (Finset.measurable_sum _ fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    exact Complex.measurable_arg.comp
      ((hd _ (hγ _ (hmem (n + 1) (j + 1) (by omega) (by omega)))).div
        (hd _ (hγ _ (hmem (n + 1) j (by omega) (by omega)))))
  refine measurable_of_tendsto_metrizable hS (tendsto_pi_nhds.2 fun x => ?_)
  have hγc : Continuous γ := by
    simp only [γ]
    fun_prop
  have huc : UniformContinuousOn (fun t => α x (γ t)) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous ((hα x).comp hγc.continuousOn hγ)
  obtain ⟨δ, hδ, huc'⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
  have hev : ∀ᶠ n : ℕ in atTop, S n x = α x w := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ
    filter_upwards [h1] with n hn
    set g : ℕ → ℝ := fun j => α x (γ ((j : ℝ) / (n + 1 : ℕ))) with hg
    have hstep : ∀ j ∈ Finset.range (n + 1),
        (d x (γ (((j + 1 : ℕ) : ℝ) / (n + 1 : ℕ))) / d x (γ ((j : ℝ) / (n + 1 : ℕ)))).arg
          = g (j + 1) - g j := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have m1 := hmem (n + 1) (j + 1) (by omega) (by omega)
      have m0 := hmem (n + 1) j (by omega) (by omega)
      have a1 := had x _ (hγ _ m1)
      have a0 := had x _ (hγ _ m0)
      have hdist : dist (((j + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) ((j : ℝ) / (n + 1 : ℕ)) < δ := by
        have : (((j + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) - ((j : ℝ) / (n + 1 : ℕ)) = 1 / ((n : ℝ) + 1) := by
          push_cast
          ring
        rw [Real.dist_eq, this, abs_of_pos (by positivity)]
        exact hn
      have hlt := huc' _ m1 _ m0 hdist
      rw [Real.dist_eq, abs_lt] at hlt
      set u := d x (γ (((j + 1 : ℕ) : ℝ) / (n + 1 : ℕ)))
      set v := d x (γ ((j : ℝ) / (n + 1 : ℕ)))
      have hu : 0 < ‖u‖ := norm_pos_iff.2 a1.1
      have hv : 0 < ‖v‖ := norm_pos_iff.2 a0.1
      have hq : u / v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) *
          (Complex.cos ((g (j + 1) - g j : ℝ) : ℂ) +
            Complex.sin ((g (j + 1) - g j : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_mul_I]
        have e1 : u = (‖u‖ : ℂ) * cis (g (j + 1)) := a1.2
        have e0 : v = (‖v‖ : ℂ) * cis (g j) := a0.2
        have hc : cis (g (j + 1)) / cis (g j)
            = Complex.exp (((g (j + 1) - g j : ℝ) : ℂ) * Complex.I) := by
          unfold cis
          rw [← Complex.exp_sub]
          congr 1
          push_cast
          ring
        calc u / v = ((‖u‖ : ℂ) * cis (g (j + 1))) / ((‖v‖ : ℂ) * cis (g j)) := by rw [← e1, ← e0]
          _ = _ := by
              rw [mul_div_mul_comm, hc]
              push_cast
              ring
      rw [hq]
      exact Complex.arg_mul_cos_add_sin_mul_I (div_pos hu hv) ⟨hlt.1, hlt.2.le⟩
    change α x Complex.I + _ = α x w
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub g]
    have h0' : g 0 = α x Complex.I := by simp [g, γ]
    have h1' : g (n + 1) = α x w := by
      have : (((n + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) = 1 := div_self (by positivity)
      simp only [g, this]
      simp [γ]
    rw [h0', h1']
    ring
  exact tendsto_const_nhds.congr' (hev.mono fun n h => h.symm)

private theorem lens_measurable {X : Type} [MeasurableSpace X] (l : X → Lens)
    (hv : ∀ x, (l x).valid) (B : X → LensCode) (hB : Measurable B)
    (he : ∀ x, (l x).chartCode = B x) :
    (∀ y ∈ closure half, Measurable fun x => (l x).chart y) ∧
    (∀ w ∈ H, Measurable fun x => (l x).liftMap w) ∧
    (∀ w ∈ H, Measurable fun x => (l x).argument w) := by
  have hchart : ∀ y ∈ closure half, Measurable fun x => (l x).chart y := by
    intro y hy
    have h : (fun x => (l x).chart y) = fun x => (B x).2.1 y := by
      funext x
      rw [← he x]
      exact (if_pos hy).symm
    rw [h]
    exact (measurable_pi_apply y).comp (measurable_fst.comp (measurable_snd.comp hB))
  have hlift : ∀ w ∈ H, Measurable fun x => (l x).liftMap w := fun w hw =>
    measurable_unpack.comp (hchart _ (subset_closure (pt_mem_half hw)))
  refine ⟨hchart, hlift, ?_⟩
  have hIH : Complex.I ∈ H := by change (0 : ℝ) < Complex.I.im; simp
  have hdm : ∀ w ∈ H, Measurable fun x => deriv (l x).liftMap w := by
    intro w hw
    let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hsm : ∀ n, w + (s n : ℂ) ∈ H := by
      intro n
      have hw' : 0 < w.im := hw
      change 0 < (w + (s n : ℂ)).im
      simpa using hw'
    have hs0 : Tendsto (fun n => w + (s n : ℂ)) atTop (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1.const_add w
      · have hsn : (s n : ℂ) ≠ 0 := by
          have : 0 < s n := by positivity
          exact_mod_cast this.ne'
        simp [hsn]
    refine measurable_of_tendsto_metrizable
      (f := fun n x => slope (l x).liftMap w (w + (s n : ℂ))) (fun n => ?_)
      (tendsto_pi_nhds.2 fun x => ?_)
    · simp only [slope_def_field]
      exact ((hlift _ (hsm n)).sub (hlift w hw)).div_const _
    · have h2 := ((liftMap_differentiableOn (hv x) w hw).differentiableAt
        (isOpen_H'.mem_nhds hw)).hasDerivAt
      exact h2.tendsto_slope.comp hs0
  refine measurable_argLift (fun x => (l x).argument) (fun x => deriv (l x).liftMap)
    (fun x => (argument_spec (hv x)).1) (fun x => (argument_spec (hv x)).2) hdm ?_
  have h : (fun x => (l x).argument Complex.I) = fun x => (B x).2.2 := by
    funext x
    rw [← he x]
    rfl
  rw [h]
  exact measurable_snd.comp (measurable_snd.comp hB)

/-! ### The field of the disk -/

private def fieldWeight (p : Seed) (l : Lens) (w : ℂ) : ℝ :=
  0 * p.σ - (p.A + p.σ) * (l.liftMap w).im - p.b * (l.liftMap w).re - p.σ * l.argument w

private theorem fieldWeight_continuousOn (p : Seed) {l : Lens} (hv : l.valid) :
    ContinuousOn (fieldWeight p l) H := by
  have hc := (liftMap_differentiableOn hv).continuousOn
  exact ((continuousOn_const.sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hc))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc))).sub
    (continuousOn_const.mul (argument_spec hv).1)

private theorem fieldWeight_measurable {X : Type} [MeasurableSpace X] (p : Seed) (l : X → Lens)
    (w : ℂ) (h1 : Measurable fun x => (l x).liftMap w)
    (h2 : Measurable fun x => (l x).argument w) :
    Measurable fun x => fieldWeight p (l x) w :=
  ((measurable_const.sub (measurable_const.mul (Complex.measurable_im.comp h1))).sub
    (measurable_const.mul (Complex.measurable_re.comp h1))).sub (measurable_const.mul h2)

private theorem points_hWin : points hWin = H := rfl

private theorem points_top : points (⊤ : Window) = univ := rfl

private theorem field_eq {l : Lens} {z : ℂ} {V : Window} (hv : l.valid)
    (hS : StripChart (l.chartAt z) (onSphere V) (pt z) pole) (p : Seed) (G : PlaneField) :
    l.field p 0 (moveField ⊤ z 0 G)
      = pullAdd hWin (diskMap l z) (fieldWeight p l) G := by
  have hf := diskMap_injOn hv hS
  have h := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := hWin)
    (f := fun w => w + z) (g := l.project) (a := fun _ => 0) (b := fieldWeight p l)
    (differentiable_id.add_const z).differentiableOn
    (fun a _ b _ h => add_right_cancel h) (fun _ _ => mem_univ _) continuousOn_const
    (by
      rw [points_hWin]
      exact (liftMap_differentiableOn hv).cexp)
    (by
      rw [points_hWin]
      intro a ha b hb h
      exact hf ha hb (congrArg (· + z) h))
    (fun _ _ => mem_univ _)
    (by rw [points_hWin]; exact fieldWeight_continuousOn p hv) G
  refine h.trans ?_
  have e : (fun w : ℂ => (0 : ℝ) + fieldWeight p l (w)) = fieldWeight p l := by
    funext w
    rw [zero_add]
  exact congrArg (fun b => pullAdd hWin (diskMap l z) b G) (by funext w; exact zero_add _)

private theorem measurable_pullAdd_along {Y : Type} [MeasurableSpace Y] (f : Y → ℂ → ℂ)
    (g : Y → ℂ → ℝ) (G : Y → PlaneField) (hG : Measurable G)
    (hf : ∀ y, DifferentiableOn ℂ (f y) H) (hi : ∀ y, InjOn (f y) H)
    (hfm : ∀ v ∈ H, Measurable fun y => f y v) (hg : ∀ y, ContinuousOn (g y) H)
    (hgm : ∀ v ∈ H, Measurable fun y => g y v) :
    Measurable fun y => pullAdd hWin (f y) (g y) (G y) :=
  (N29_2.measurable_pullAdd_chartFamily (U := ⊤) (V := hWin) f g hf hi (fun _ _ _ => mem_univ _)
    hfm hg hgm).comp (hG.prodMk measurable_id)

/-! ### Reading the field back -/

private def rationalUnion (s : Finset (ℕ × ℕ)) : Window :=
  ⟨⋃ i ∈ s, ball (TopologicalSpace.denseSeq ℂ i.1) (1 / ((i.2 : ℝ) + 1)),
    isOpen_biUnion fun _ _ => isOpen_ball⟩

private theorem exists_rationalUnion {K : Set ℂ} (hK : IsCompact K) {V : Set ℂ} (hV : IsOpen V)
    (hKV : K ⊆ V) : ∃ s, K ⊆ points (rationalUnion s) ∧ points (rationalUnion s) ⊆ V := by
  let b : ℕ × ℕ → Set ℂ := fun i => ball (TopologicalSpace.denseSeq ℂ i.1) (1 / ((i.2 : ℝ) + 1))
  have hcover : K ⊆ ⋃ i : {i : ℕ × ℕ // b i ⊆ V}, b i.1 := by
    intro x hx
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x (hKV hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt x
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have hbV : b (m, n) ⊆ V := by
      refine (ball_subset_ball' ?_).trans hrV
      change 1 / ((n : ℝ) + 1) + dist (TopologicalSpace.denseSeq ℂ m) x ≤ r
      rw [dist_comm]
      linarith
    exact mem_iUnion.2 ⟨⟨(m, n), hbV⟩, hm⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : {i : ℕ × ℕ // b i ⊆ V} => b i.1)
    (fun _ => isOpen_ball) hcover
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨i.1, Finset.mem_image_of_mem _ hi, hxi⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    exact j.2 hxi

private theorem measurableSet_window_superset {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {V : Window | U ⊆ points V} := by
  have h : {V : Window | U ⊆ points V} = {V : Window | (U \ points V).Nonempty}ᶜ := by
    ext V
    change U ⊆ points V ↔ ¬ (U \ points V).Nonempty
    rw [diff_nonempty, not_not]
  have h1 : MeasurableSet {V : Window | (U \ points V).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩
  rw [h]
  exact h1.compl

private theorem measurableSet_window_mem (w : ℂ) : MeasurableSet {V : Window | w ∈ points V} := by
  have h : {V : Window | w ∈ points V}
      = ⋃ n : ℕ, {V : Window | ball w (1 / ((n : ℝ) + 1)) ⊆ points V} := by
    ext V
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hw
      obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 V.isOpen w hw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact ⟨n, (ball_subset_ball hn.le).trans hrV⟩
    · rintro ⟨n, hn⟩
      exact hn (mem_ball_self (by positivity))
  rw [h]
  exact MeasurableSet.iUnion fun n => measurableSet_window_superset isOpen_ball

section Inverse

private theorem inv_spec {f : ℂ → ℂ} {v : ℂ} (hv : v ∈ f '' H) :
    invFunOn f H v ∈ H ∧ f (invFunOn f H v) = v :=
  ⟨invFunOn_mem hv, invFunOn_eq hv⟩

private theorem inv_differentiableAt {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    {v : ℂ} (hv : v ∈ f '' H) : DifferentiableAt ℂ (invFunOn f H) v := by
  obtain ⟨y, hy, rfl⟩ := hv
  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H' hd hi hy
  have hs : HasStrictDerivAt f (deriv f y) y :=
    ((hd.analyticOnNhd isOpen_H') y hy).hasStrictDerivAt
  have hsf := hs.hasStrictFDerivAt_equiv hne
  have h1 := hsf.to_localInverse
  have hmem : ∀ᶠ u in 𝓝 (f y), hsf.localInverse f _ y u ∈ H := by
    have h2 := hsf.localInverse_tendsto
    exact h2.eventually (isOpen_H'.mem_nhds hy)
  have heq : invFunOn f H =ᶠ[𝓝 (f y)] hsf.localInverse f _ y := by
    filter_upwards [hmem, hsf.eventually_right_inverse] with u hu1 hu2
    have hu : u ∈ f '' H := ⟨_, hu1, hu2⟩
    exact hi (inv_spec hu).1 hu1 ((inv_spec hu).2.trans hu2.symm)
  exact h1.hasFDerivAt.differentiableAt.congr_of_eventuallyEq heq

end Inverse

/-- The continuous inverses of the disk charts depend measurably on the lens. -/
private theorem inverse_measurable {X : Type} [MeasurableSpace X] (l : X → Lens) (z : ℂ)
    (V : X → Window) (hv : ∀ x, (l x).valid)
    (hS : ∀ x, StripChart ((l x).chartAt z) (onSphere (V x)) (pt z) pole)
    (hc : ∀ y ∈ closure half, Measurable fun x => (l x).chart y) :
    ∃ C : X → C(N42_1ChartRead.K, Sph), Measurable C ∧
      (∀ x (y : N42_1ChartRead.K), C x y = (l x).chartAt z y) ∧
      (∀ x, Injective (C x)) ∧
      ∀ v, Measurable fun x : {x // v ∈ points (V x)} => invFunOn (diskMap (l x.1) z) H v := by
  haveI : Nonempty Sph := ⟨pole⟩
  have hF : ∀ y : N42_1ChartRead.K, Measurable fun x => (l x).chartAt z y := fun y =>
    (measurable_translate z).comp (measurable_expPacked.comp (hc y.1 y.2))
  obtain ⟨C, hC, hCe⟩ := N4_6ChartCode.exists_continuous_code
    (F := fun x (y : N42_1ChartRead.K) => (l x).chartAt z y) hF
  have hCe' : ∀ x (y : N42_1ChartRead.K), C x y = (l x).chartAt z y := fun x y =>
    hCe x ((hS x).1.1.2.restrict) y
  have hinj : ∀ x, Injective (C x) := by
    intro x a b h
    rw [hCe', hCe'] at h
    exact Subtype.ext ((hS x).2 a.2 b.2 h)
  refine ⟨C, hC, hCe', hinj, fun v => ?_⟩
  obtain ⟨R, hR, hRe⟩ := N4_6CompactInverse.exists_measurable_compact_inverse
    (X := N42_1ChartRead.K) (Y := Sph)
  have h : (fun x : {x // v ∈ points (V x)} => invFunOn (diskMap (l x.1) z) H v)
      = fun x => value (R (C x.1, pt v)).1 := by
    funext x
    have hmem : v ∈ diskMap (l x.1) z '' H := by
      rw [diskMap_image (hv x.1) (hS x.1)]
      exact x.2
    obtain ⟨h1, h2⟩ := inv_spec hmem
    have h3 : C x.1 ⟨pt (invFunOn (diskMap (l x.1) z) H v), subset_closure (pt_mem_half h1)⟩
        = pt v := by
      rw [hCe']
      exact (chartAt_pt (hv x.1) z h1).trans (congrArg pt h2)
    rw [← h3, hRe _ (hinj x.1)]
    rfl
  rw [h]
  exact N1_1.measurable_value.comp (measurable_subtype_coe.comp
    (hR.comp ((hC.comp measurable_subtype_coe).prodMk measurable_const)))

set_option maxHeartbeats 1000000 in
/-- The traversal in chart coordinates is a measurable function of anything from which the
chart code and the disk field are measurable. -/
private theorem traversal_measurable {X : Type} [MeasurableSpace X] (l : X → Lens) (z : ℂ)
    (p : Seed) (V : X → Window) (G : X → PlaneField) (a : X → Curve) (B : X → LensCode)
    (F : X → Fld hWin) (hv : ∀ x, (l x).valid)
    (hS : ∀ x, StripChart ((l x).chartAt z) (onSphere (V x)) (pt z) pole)
    (hB : Measurable B) (hF : Measurable F) (he : ∀ x, (l x).chartCode = B x)
    (hFe : ∀ x, F x = pullAdd hWin (diskMap (l x) z) (fieldWeight p (l x)) (G x))
    (hob : ∀ x, (l x).orderedBlock z (a x)) (hblk : ∀ x, (l x).block z (a x) = a x)
    (d : X → Walls) (hd : Measurable d) (hVm : Measurable V)
    (fa : Walls × Patch → Curve) (hfa : Measurable fa)
    (hfae : ∀ x, fa (d x, ⟨V x, restrictField (V x) (G x)⟩) = a x) :
    Measurable fun x => (l x).traversalOf z (a x) := by
  obtain ⟨hchart, hlift, harg⟩ := lens_measurable l hv B hB he
  obtain ⟨C, hC, hCe, hCinj, hfinv⟩ := inverse_measurable l z V hv hS hchart
  -- the patch of the field on the open side
  have hGφ : ∀ φ : PlaneTest, Measurable fun x =>
      if tsupport (φ : ℂ → ℝ) ⊆ points (V x) then G x φ else 0 := by
    intro φ
    have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
    let I := {s : Finset (ℕ × ℕ) // tsupport (φ : ℂ → ℝ) ⊆ points (rationalUnion s)}
    let E : I → Set X := fun s => {x | points (rationalUnion s.1) ⊆ points (V x)}
    have hE : ∀ s, MeasurableSet (E s) := fun s =>
      hVm (measurableSet_window_superset (rationalUnion s.1).isOpen)
    have hon : ∀ s : I, Measurable fun x : E s => G x.1 φ := by
      intro s
      set W := rationalUnion s.1 with hW
      let φs : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, s.2⟩
      let finv : E s → ℂ → ℂ := fun x => invFunOn (diskMap (l x.1) z) H
      have himg : ∀ x : E s, ∀ v ∈ points W, v ∈ diskMap (l x.1) z '' H := by
        intro x v hv'
        rw [diskMap_image (hv x.1) (hS x.1)]
        exact x.2 hv'
      have hfd : ∀ x : E s, DifferentiableOn ℂ (finv x) (points W) := fun x v hv' =>
        (inv_differentiableAt (diskMap_differentiableOn (hv x.1) z) (diskMap_injOn (hv x.1) (hS x.1))
          (himg x v hv')).differentiableWithinAt
      have hfi : ∀ x : E s, InjOn (finv x) (points W) := by
        intro x u hu v hv' h
        rw [← (inv_spec (himg x u hu)).2, ← (inv_spec (himg x v hv')).2]
        exact congrArg _ h
      have hfm : ∀ x : E s, MapsTo (finv x) (points W) (points hWin) := fun x v hv' =>
        (inv_spec (himg x v hv')).1
      have hfmeas : ∀ v ∈ points W, Measurable fun x : E s => finv x v := by
        intro v hv'
        let j : E s → {x // v ∈ points (V x)} := fun x => ⟨x.1, x.2 hv'⟩
        have hj : Measurable j := measurable_subtype_coe.subtype_mk
        exact (hfinv v).comp hj
      let g : E s → ℂ → ℝ := fun x v => -(fieldWeight p (l x.1) (finv x v))
      have hgc : ∀ x, ContinuousOn (g x) (points W) := fun x =>
        ((fieldWeight_continuousOn p (hv x.1)).comp (hfd x).continuousOn (hfm x)).neg
      have hgm : ∀ v ∈ points W, Measurable fun x => g x v := by
        intro v hv'
        have hu : StronglyMeasurable
            (uncurry fun (w : H) (x : E s) => fieldWeight p (l x.1) w.1) := by
          refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
            (fun x => (fieldWeight_continuousOn p (hv x.1)).restrict) fun w => ?_
          exact ((fieldWeight_measurable p l w.1 (hlift _ w.2) (harg _ w.2)).comp
            measurable_subtype_coe).stronglyMeasurable
        have hpt : Measurable fun x : E s => ((⟨finv x v, hfm x hv'⟩ : H), x) :=
          ((hfmeas v hv').subtype_mk).prodMk measurable_id
        exact (hu.measurable.comp hpt).neg
      have hm := N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := W) finv g hfd hfi hfm
        hfmeas hgc hgm
      have hval : ∀ x : E s, pullAdd W (finv x) (g x) (F x.1) φs = G x.1 φ := by
        intro x
        have hcomp := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := W)
          (f := diskMap (l x.1) z) (g := finv x) (a := fieldWeight p (l x.1)) (b := g x)
          (diskMap_differentiableOn (hv x.1) z) (diskMap_injOn (hv x.1) (hS x.1))
          (fun _ _ => mem_univ _) (fieldWeight_continuousOn p (hv x.1)) (hfd x) (hfi x) (hfm x)
          (hgc x) (G x.1)
        rw [hFe, hcomp]
        have hid : ∀ v ∈ points W, (diskMap (l x.1) z ∘ finv x) v = v := fun v hv' =>
          (inv_spec (himg x v hv')).2
        have hb0 : (fun v => fieldWeight p (l x.1) (finv x v) + g x v) = fun _ => (0 : ℝ) := by
          funext v
          exact add_neg_cancel _
        rw [hb0]
        obtain ⟨P, hPs, hPa, -, hPd⟩ := N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := W)
          (f := diskMap (l x.1) z ∘ finv x) (b := fun _ => (0 : ℝ))
          (differentiableOn_id.congr hid)
          (fun u hu v hv' h => by rwa [hid u hu, hid v hv'] at h)
          (fun _ _ => mem_univ _) continuousOn_const
        rw [hPa]
        have hP : P φs = φ := by
          refine DFunLike.ext _ _ fun u => ?_
          by_cases hu : u ∈ points W
          · have h1 := hPd φs u hu
            have h2 : deriv (diskMap (l x.1) z ∘ finv x) u = 1 := by
              have : (diskMap (l x.1) z ∘ finv x) =ᶠ[𝓝 u] id := by
                filter_upwards [W.isOpen.mem_nhds hu] with v hv' using hid v hv'
              rw [this.deriv_eq, deriv_id]
            rw [hid u hu, h2, norm_one, one_pow, mul_one] at h1
            exact h1
          · have h3 : u ∉ tsupport (P φs : ℂ → ℝ) := by
              intro h
              obtain ⟨v, hv', e⟩ := hPs φs h
              rw [hid v hv'] at e
              exact hu (e ▸ hv')
            have h4 : u ∉ tsupport (φ : ℂ → ℝ) := fun h => hu (s.2 h)
            rw [image_eq_zero_of_notMem_tsupport h3, image_eq_zero_of_notMem_tsupport h4]
        rw [hP]
        simp
      have hpair : Measurable fun x : E s => (F x.1, x) :=
        (hF.comp measurable_subtype_coe).prodMk measurable_id
      have hev : Measurable fun k : Fld W => k φs := by
        exact LQGMetric.measurable_distOn_apply φs
      have h := hev.comp (hm.comp hpair)
      exact (funext hval) ▸ h
    intro A hA
    have hcover : (fun x => if tsupport (φ : ℂ → ℝ) ⊆ points (V x) then G x φ else 0) ⁻¹' A
        = (⋃ s : I, Subtype.val '' ((fun x : E s => G x.1 φ) ⁻¹' A)) ∪
          ({x | tsupport (φ : ℂ → ℝ) ⊆ points (V x)}ᶜ ∩ {_x | (0 : ℝ) ∈ A}) := by
      ext x
      by_cases hx : tsupport (φ : ℂ → ℝ) ⊆ points (V x)
      · obtain ⟨s, hs1, hs2⟩ := exists_rationalUnion hK (V x).isOpen hx
        constructor
        · intro h
          rw [mem_preimage, if_pos hx] at h
          exact Or.inl (mem_iUnion.2 ⟨⟨s, hs1⟩, ⟨x, hs2⟩, h, rfl⟩)
        · rintro (h | h)
          · obtain ⟨t, y, hy, rfl⟩ := mem_iUnion.1 h
            rw [mem_preimage, if_pos hx]
            exact hy
          · exact absurd hx h.1
      · constructor
        · intro h
          rw [mem_preimage, if_neg hx] at h
          exact Or.inr ⟨hx, h⟩
        · rintro (h | h)
          · obtain ⟨t, y, _, rfl⟩ := mem_iUnion.1 h
            exact absurd (t.2.trans y.2) hx
          · rw [mem_preimage, if_neg hx]
            exact h.2
    rw [hcover]
    have hEm : MeasurableSet {x | tsupport (φ : ℂ → ℝ) ⊆ points (V x)} := by
      have h : {x | tsupport (φ : ℂ → ℝ) ⊆ points (V x)} = ⋃ s : I, E s := by
        ext x
        constructor
        · intro hx
          obtain ⟨s, hs1, hs2⟩ := exists_rationalUnion hK (V x).isOpen hx
          exact mem_iUnion.2 ⟨⟨s, hs1⟩, hs2⟩
        · intro hx
          obtain ⟨s, hs⟩ := mem_iUnion.1 hx
          exact s.2.trans hs
      rw [h]
      exact MeasurableSet.iUnion hE
    refine MeasurableSet.union (MeasurableSet.iUnion fun s => ?_)
      (hEm.compl.inter (MeasurableSet.const _))
    exact (hE s).subtype_image (hon s hA)
  have hpatch : Measurable fun x => (⟨V x, restrictField (V x) (G x)⟩ : Patch) := by
    have hr : Measurable fun x => Patch.read ⟨V x, restrictField (V x) (G x)⟩ := by
     refine measurable_pi_iff.2 fun φ => ?_
     have h : (fun x => Patch.read ⟨V x, restrictField (V x) (G x)⟩ φ)
         = fun x => if tsupport (φ : ℂ → ℝ) ⊆ points (V x) then G x φ else 0 := by
       funext x
       unfold Patch.read
       split_ifs with hs
       · change restrictField (V x) (G x) (asTest (V x) φ) = G x φ
         rw [N2_3R.restrictField_apply le_top]
         congr 1
         refine DFunLike.ext _ _ fun u => ?_
         rw [N4_7.asTest_apply le_top,
           N4_7Inv.asTest_apply_of (V := V x) φ φ.contDiff φ.hasCompactSupport hs]
       · rfl
     change Measurable fun x => Patch.read ⟨V x, restrictField (V x) (G x)⟩ φ
     rw [h]
     exact hGφ φ
    exact measurable_comap_iff.2 (hVm.prodMk hr)
  have ha : Measurable a := by
    have h : a = fun x => fa (d x, ⟨V x, restrictField (V x) (G x)⟩) := funext fun x => (hfae x).symm
    rw [h]
    exact hfa.comp (hd.prodMk hpatch)
  -- the traversal from the chart and the block
  let T : X → Curve := fun x => (l x).traversalOf z (a x)
  have hT : ∀ x, (T x).trace = closure half ∧ (T x).map ((l x).chartAt z) = a x := by
    intro x
    have h := Classical.epsilon_spec ((hob x).2.2.2.exists)
    exact ⟨h.2.2.1, h.2.2.2.trans (hblk x)⟩
  let Good : Set (C(N42_1ChartRead.K, Sph) × Curve) :=
    {q | Injective q.1 ∧ q.2.trace ⊆ closure half}
  have hGood : MeasurableSet Good := by
    refine MeasurableSet.inter (measurable_fst N4_6CompactInverse.measurableSet_injective) ?_
    exact measurable_snd (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  let Ψ : Good → C(N42_1ChartRead.K, Sph) × Curve := fun q =>
    (q.1.1, N42_1RecordOperations.mapCurve q.1.1 q.1.2)
  have hΨ : Measurable Ψ :=
    (measurable_fst.comp measurable_subtype_coe).prodMk
      (N42_1RecordOperations.measurable_mapCurve.comp measurable_subtype_coe)
  have hΨi : Injective Ψ := by
    rintro ⟨⟨g, c⟩, hg, hc⟩ ⟨⟨g', c'⟩, hg', hc'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change g = g' at h1
    subst h1
    change N42_1RecordOperations.mapCurve g c = N42_1RecordOperations.mapCurve g c' at h2
    let F0 : SphereMap := fun y => if hy : y ∈ closure half then g ⟨y, hy⟩ else pole
    have hF0e : ∀ y : N42_1ChartRead.K, g y = F0 y := fun y => by
      simp only [F0, dif_pos y.2]
    have hF0c : ContinuousOn F0 (closure half) := by
      rw [continuousOn_iff_continuous_restrict]
      exact g.continuous.congr hF0e
    have hF0i : InjOn F0 (closure half) := by
      intro u hu v hv' e
      have : g ⟨u, hu⟩ = g ⟨v, hv'⟩ := by rw [hF0e, hF0e]; exact e
      exact congrArg Subtype.val (hg this)
    have hInv : ContinuousOn (invFunOn F0 (closure half)) (F0 '' closure half) := by
      rw [continuousOn_iff_continuous_restrict]
      haveI : CompactSpace (closure half : Set Sph) :=
        isCompact_iff_compactSpace.1 isClosed_closure.isCompact
      let e := Equiv.Set.imageOfInjOn F0 (closure half) hF0i
      have hec : Continuous e := Continuous.subtype_mk hF0c.restrict _
      have hsymm := hec.continuous_symm_of_equiv_compact_to_t2
      have key : ∀ y : F0 '' closure half, invFunOn F0 (closure half) y.1 = (e.symm y).1 := by
        intro y
        have hy := (e.symm y).2
        have hye : F0 (e.symm y).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
        rw [← hye]
        exact hF0i.leftInvOn_invFunOn hy
      exact (continuous_subtype_val.comp hsymm).congr fun y => (key y).symm
    have back : ∀ c : Curve, c.trace ⊆ closure half →
        (c.map F0).map (invFunOn F0 (closure half)) = c := by
      intro c hc
      rw [N17_2Chart.map_map (K := closure half) (L := F0 '' closure half)
        isClosed_closure.isCompact (isClosed_closure.isCompact.image_of_continuousOn hF0c) hc hF0c
        (mapsTo_image _ _) hInv]
      refine N1_2.map_eq_self (N4_3Rep.hasRep c) fun u hu => ?_
      exact hF0i.leftInvOn_invFunOn (hc ⟨u, hu, rfl⟩)
    have h3 : c.map F0 = c'.map F0 := by
      rw [← N42_1RecordOperations.mapCurve_eq hF0c hF0e hc,
        ← N42_1RecordOperations.mapCurve_eq hF0c hF0e hc']
      exact h2
    have h4 : c = c' := by rw [← back c hc, ← back c' hc', h3]
    subst h4
    rfl
  haveI : StandardBorelSpace C(N42_1ChartRead.K, Sph) := inferInstance
  haveI : StandardBorelSpace Good := hGood.standardBorel
  have hemb : MeasurableEmbedding Ψ := hΨ.measurableEmbedding hΨi
  let τ : X → Good := fun x => ⟨(C x, T x), hCinj x, (hT x).1.subset⟩
  have hτ : Measurable τ := by
    refine hemb.measurable_comp_iff.1 ?_
    have h : Ψ ∘ τ = fun x => (C x, a x) := by
      funext x
      refine Prod.ext rfl ?_
      change N42_1RecordOperations.mapCurve (C x) (T x) = a x
      rw [N42_1RecordOperations.mapCurve_eq (hS x).1.1.2 (hCe x) (hT x).1.subset]
      exact (hT x).2
    rw [h]
    exact hC.prodMk ha
  exact measurable_snd.comp (measurable_subtype_coe.comp hτ)

/-! ### The node -/

variable {Ω : Type} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
theorem wideOrder (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B ∧ Recovers J B d) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    let T := fun x => (l x).traversalOf z ((c x).side z .right)
    Recovers J (fun x => (B x,F x)) T := by
  intro c d J l B F T
  obtain ⟨⟨_, fB, hfB, hfBe⟩, ⟨hBm, fd, hfd, hfde⟩⟩ := hb
  change AEMeasurable B J at hBm
  change ∀ᵐ x ∂J, fd (B x) = d x at hfde
  set V : Ω → Window := fun x => (c x).openSide z .right with hVdef
  set a : Ω → Curve := fun x => (c x).side z .right with hadef
  set G : Ω → PlaneField := fun x => wallSection k L h x with hGdef
  have hJP : J ≤ P := Measure.restrict_le_self
  have haeJ : ∀ {q : Ω → Prop}, (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂J, q x := fun hq => ae_mono hJP hq
  obtain ⟨-, fV, hfV, hfVe⟩ := hs.1 .right
  change ∀ᵐ x ∂P, fV (d x) = V x at hfVe
  obtain ⟨M, -, -, hside⟩ := hs.2
  obtain ⟨⟨-, fa, hfa, hfae⟩, -⟩ := hside .right
  change ∀ᵐ x ∂P, fa (d x, (⟨V x, restrictField (V x) (G x)⟩ : Patch)) = a x at hfae
  -- the field is measurable
  have hdm : AEMeasurable d J := ⟨fun x => fd (hBm.mk B x), hfd.comp hBm.measurable_mk, by
    filter_upwards [hfde, hBm.ae_eq_mk] with x h1 h2
    rw [← h1, h2]⟩
  have hhm : AEMeasurable h J := hl.2.1.1.mono_measure hJP
  have hRm : AEMeasurable R J := hr.2.2.2.1.mono_measure hJP
  set r := (Seed.flow k 0 0).r with hrdef
  have hGm : AEMeasurable G J := by
    have hU : Measurable fun e : PlaneRay => e.U 0 :=
      (measurable_pi_apply 0).comp (measurable_fst.comp (comap_measurable _))
    have h1 : AEMeasurable (fun x => ((d x).2 0).U 0) J :=
      (show Measurable fun q : Ray × Ray => (q.2 0).U 0 from
        hU.comp ((measurable_pi_apply 0).comp measurable_snd)).comp_aemeasurable hdm
    have h2 : AEMeasurable (fun x => (R x 0).U 0) J :=
      (show Measurable fun q : Ray => (q 0).U 0 from
        hU.comp (measurable_pi_apply 0)).comp_aemeasurable hRm
    have h3 : AEMeasurable (fun x => ((((d x).2 0).U 0 - (R x 0).U 0) / fullTurn) * r) J :=
      ((h1.sub h2).div_const _).mul_const _
    have h4 := (N21_2.measurable_shift_eval (U := ⊤)).comp_aemeasurable (h3.prodMk hhm)
    refine h4.congr (Eventually.of_forall fun x => ?_)
    change shift (h x) ((((d x).2 0).U 0 - (R x 0).U 0) / fullTurn * r)
      = shift (h x) (((L x).groundIndex : ℝ) * r)
    have h5 : ((d x).2 0).U 0 = (R x 0).U 0 + ((L x).groundIndex : ℝ) * fullTurn := rfl
    have hft : fullTurn ≠ 0 := by
      unfold fullTurn
      positivity
    rw [h5, add_sub_cancel_left, mul_div_cancel_right₀ _ hft]
  -- the good set
  have hwV : ∀ᵐ x ∂J, w ∈ points (V x) := by
    have hm : NullMeasurableSet {x | w ∈ points (V x)} P := by
      have hdP : AEMeasurable d P := (hs.1 .right).1
      have h1 : NullMeasurableSet {x | w ∈ points (fV (d x))} P :=
        (hfV.comp_aemeasurable hdP).nullMeasurableSet_preimage (measurableSet_window_mem w)
      refine h1.congr ?_
      filter_upwards [hfVe] with x hx
      change (w ∈ points (fV (d x))) = (w ∈ points (V x))
      rw [hx]
    exact ae_restrict_mem₀ hm
  set B' := hBm.mk B with hB'
  set G' := hGm.mk G with hG'
  have hgood : ∀ᵐ x ∂J, (c x).singleDisk k (d x) z ∧ w ∈ points (V x) ∧ B x = B' x ∧
      G x = G' x ∧ fd (B x) = d x ∧ fV (d x) = V x ∧
      fa (d x, (⟨V x, restrictField (V x) (G x)⟩ : Patch)) = a x := by
    filter_upwards [haeJ hg, hwV, hBm.ae_eq_mk, hGm.ae_eq_mk, hfde, haeJ hfVe, haeJ hfae]
      with x h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  set S : Set Ω := Nᶜ with hSdef
  have hSm : MeasurableSet S := hNm.compl
  have hSae : ∀ᵐ x ∂J, x ∈ S := compl_mem_ae_iff.2 hN0
  have hSp : ∀ x ∈ S, (c x).singleDisk k (d x) z ∧ w ∈ points (V x) ∧ B x = B' x ∧
      G x = G' x ∧ fd (B x) = d x ∧ fV (d x) = V x ∧
      fa (d x, (⟨V x, restrictField (V x) (G x)⟩ : Patch)) = a x := by
    intro x hx
    by_contra hc'
    exact hx (hsub hc')
  -- the lens on the good set
  have hlens : ∀ x ∈ S, (l x).valid ∧ StripChart ((l x).chartAt z) (onSphere (V x)) (pt z) pole ∧
      (l x).orderedBlock z (a x) ∧ (l x).block z (a x) = a x := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hSp x hx
    obtain ⟨j, hj1, hj2⟩ := h1.1
    have hjw := (h1.2 j hj1).1
    have hw' : w - z ∈ j.physical := by
      change w ∈ points ((c x).openSide z .right) at h2
      rw [← hjw] at h2
      obtain ⟨y, hy, e⟩ := interior_subset h2
      have : w - z = y := by
        rw [← e]
        simp
      rw [this]
      exact hy
    have hspec : (l x).atWalls k (d x) .right ∧ (l x).scaled ∧ w - z ∈ (l x).physical :=
      Classical.epsilon_spec (p := fun m : Lens => m.atWalls k (d x) .right ∧ m.scaled ∧
        w - z ∈ m.physical) ⟨j, hj1, hj2, hw'⟩
    have h3 := h1.2 (l x) hspec.1
    exact ⟨hspec.1.1.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩
  -- the field of the disk
  let p := Seed.flow k 0 0
  have hFeq : ∀ x ∈ S, F x = pullAdd hWin (diskMap (l x) z) (fieldWeight p (l x)) (G x) := by
    intro x hx
    obtain ⟨hv, hS', -⟩ := hlens x hx
    exact field_eq hv hS' p (G x)
  have hBS : Measurable fun y : S => B' y.1 := hBm.measurable_mk.comp measurable_subtype_coe
  have hBe : ∀ y : S, (l y.1).chartCode = B' y.1 := fun y => (hSp y.1 y.2).2.2.1
  obtain ⟨hchart, hlift, harg⟩ := lens_measurable (fun y : S => l y.1)
    (fun y => (hlens y.1 y.2).1) (fun y => B' y.1) hBS hBe
  let fS : S → ℂ → ℂ := fun y => diskMap (l y.1) z
  let gS : S → ℂ → ℝ := fun y => fieldWeight p (l y.1)
  have hFS : Measurable fun y : S => pullAdd hWin (fS y) (gS y) (G' y.1) :=
    measurable_pullAdd_along fS gS (fun y : S => G' y.1)
      (hGm.measurable_mk.comp measurable_subtype_coe)
      (fun y => diskMap_differentiableOn (hlens y.1 y.2).1 z)
      (fun y => diskMap_injOn (hlens y.1 y.2).1 (hlens y.1 y.2).2.1)
      (fun v hv => (Complex.measurable_exp.comp (hlift v hv)).add_const z)
      (fun y => fieldWeight_continuousOn p (hlens y.1 y.2).1)
      (fun v hv => fieldWeight_measurable p (fun y : S => l y.1) v (hlift v hv) (harg v hv))
  let F' : Ω → Fld hWin := fun x =>
    if hx : x ∈ S then pullAdd hWin (fS ⟨x, hx⟩) (gS ⟨x, hx⟩) (G' x) else 0
  have hF'm : Measurable F' := by
    refine measurable_of_restrict_of_restrict_compl hSm ?_ ?_
    · change Measurable fun y : S => F' y.1
      have e : (fun y : S => F' y.1) = fun y : S => pullAdd hWin (fS y) (gS y) (G' y.1) := by
        funext y
        exact dif_pos y.2
      rw [e]
      exact hFS
    · change Measurable fun y : (Sᶜ : Set Ω) => F' y.1
      have e : (fun y : (Sᶜ : Set Ω) => F' y.1) = fun _ => 0 := by
        funext y
        exact dif_neg y.2
      rw [e]
      exact measurable_const
  have hF'e : ∀ x ∈ S, F' x = F x := by
    intro x hx
    simp only [F', dif_pos hx]
    rw [hFeq x hx, (hSp x hx).2.2.2.1]
  have hFm : AEMeasurable F J := ⟨F', hF'm, hSae.mono fun x hx => (hF'e x hx).symm⟩
  -- the traversal
  let Q : S → LensCode × Fld hWin := fun y => (B' y.1, F' y.1)
  have hQ : Measurable Q := hBS.prodMk (hF'm.comp measurable_subtype_coe)
  have hTm : Measurable[MeasurableSpace.comap Q inferInstance] fun y : S => T y.1 := by
    letI : MeasurableSpace S := MeasurableSpace.comap Q inferInstance
    have hQ' : Measurable Q := comap_measurable Q
    have hB1 : Measurable fun y : S => B' y.1 := measurable_fst.comp hQ'
    have hd1 : Measurable fun y : S => d y.1 := by
      have e : (fun y : S => d y.1) = fun y => fd (B' y.1) := by
        funext y
        rw [← (hSp y.1 y.2).2.2.1]
        exact (hSp y.1 y.2).2.2.2.2.1.symm
      rw [e]
      exact hfd.comp hB1
    have hV1 : Measurable fun y : S => V y.1 := by
      have e : (fun y : S => V y.1) = fun y => fV (d y.1) :=
        funext fun y => (hSp y.1 y.2).2.2.2.2.2.1.symm
      rw [e]
      exact hfV.comp hd1
    exact traversal_measurable (fun y : S => l y.1) z p (fun y => V y.1) (fun y => G y.1)
      (fun y => a y.1) (fun y => B' y.1) (fun y => F' y.1) (fun y => (hlens y.1 y.2).1)
      (fun y => (hlens y.1 y.2).2.1) hB1 (measurable_snd.comp hQ') (fun y => (hSp y.1 y.2).2.2.1)
      (fun y => (hF'e y.1 y.2).trans (hFeq y.1 y.2)) (fun y => (hlens y.1 y.2).2.2.1)
      (fun y => (hlens y.1 y.2).2.2.2) (fun y => d y.1) hd1 hV1 fa hfa
      (fun y => (hSp y.1 y.2).2.2.2.2.2.2)
  haveI : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨f, hf, hfe⟩ := Measurable.exists_eq_measurable_comp hTm
  refine ⟨hBm.prodMk hFm, f, hf, ?_⟩
  filter_upwards [hSae] with x hx
  have h1 := congrFun hfe ⟨x, hx⟩
  change T x = f (B' x, F' x) at h1
  rw [h1, hF'e x hx, ← (hSp x hx).2.2.1]

end IGBlueprint.Lib.N34_3
