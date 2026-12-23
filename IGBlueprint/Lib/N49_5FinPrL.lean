import IGBlueprint.Lib.N49_5FinSec
import IGBlueprint.Lib.N59_2FinCovA
import IGBlueprint.Lib.N57_2FinTrn
import IGBlueprint.Lib.N27_1FinIdx

/-!
# Node 49.5, `ProdStep`: the angle of the comparison map

`Cmp u v η`: the comparison map is close to the identity on `Reg η`, with its divided differences. `dd_lim`: the angle of the divided differences has the
angle of the derivative as its limit. `angle_eq`: **the angle of the derivative is the difference of the two cover angles**, without a full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up)
open IGBlueprint.Lib.N59_2Fin (ex wc)

variable {u v : ℂ} {η : ℝ}

/-- The comparison map in the plane. -/
abbrev gm (u v : ℂ) : ℂ → ℂ := localCoord (mv u v)

/-- The comparison map is close to the identity on `Reg η`. -/
structure Cmp (u v : ℂ) (η : ℝ) : Prop where
  hu : u ∈ H
  hv : v ∈ H
  near : Near u v η
  lt : η < 1
  fin : ∀ x ∈ Reg η, x ≠ pole → mv u v x ≠ pole
  dd : ∀ x ∈ Reg η, ∀ y ∈ Reg η, x ≠ pole → y ≠ pole → x ≠ y → ‖(value (mv u v y) - value (mv u v x)) / (value y - value x) - 1‖ ≤ 1 / 2

theorem cmp_ev {v : ℕ → ℂ} (hu : u ∈ H) (hvH : ∀ n, v n ∈ H) (hv : Tendsto v atTop (𝓝 u)) (hη : 0 < η) (h1 : η < 1) : ∀ᶠ n in atTop, Cmp u (v n) η := by
  filter_upwards [near_ev hu hv hη h1.le, dd_near hu hvH hv hη h1.le (ε := 1 / 2) (by norm_num)] with n h2 h3
  exact ⟨hu, hvH n, h2.1, h1, fun x hx hp => (h3.1 x hx hp).1, h3.2⟩

theorem slit_half {w : ℂ} (h : ‖w - 1‖ ≤ 1 / 2) : w ∈ Complex.slitPlane ∧ |w.arg| ≤ 3 / 4 := by
  have := arg_small h; rwa [add_sub_cancel] at this

theorem argOf_self {w : ℂ} (h : w ≠ 0) : ArgOf w.arg w := ⟨h, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I w).symm⟩

/-- The open part of the half-plane. -/
def So (η : ℝ) : Set ℂ := {z ∈ H | η < ‖ex (pt z)‖}

theorem so_eq (hη : 0 < η) : So η = (fun w : ℂ => -w⁻¹) '' ({w : ℂ | 0 < w.im} ∩ {w | w.im < -Real.log η}) := by
  have key : ∀ z ∈ H, ‖ex (pt z)‖ = Real.exp (-(-z⁻¹).im) := fun z hz => by
    have h0 := N59_2Fin.ne_zero_of_H hz
    rw [N59_2Fin.ex_pt h0, Complex.norm_exp]
    congr 1
    have : coverTurn z = Complex.I * -z⁻¹ := by unfold coverTurn; field_simp
    rw [this]; simp
  have k2 : ∀ z ∈ H, η < ‖ex (pt z)‖ ↔ (-z⁻¹).im < -Real.log η := fun z hz => by
    rw [key z hz, ← Real.log_lt_iff_lt_exp hη]; constructor <;> intro h <;> linarith
  ext z
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨-z⁻¹, ⟨N57_2Fin.neg_inv_mem hz, (k2 z hz).1 h⟩, N57_2Fin.neg_inv_inv z⟩
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    have hw' : -w⁻¹ ∈ H := N57_2Fin.neg_inv_mem hw
    refine ⟨hw', (k2 _ hw').2 ?_⟩
    rw [show -(-w⁻¹)⁻¹ = w from N57_2Fin.neg_inv_inv w]; exact h

theorem so_conn (hη : 0 < η) : IsPreconnected (So η) := by
  rw [so_eq hη]
  refine ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt _)).isPreconnected.image _ fun w hw => ?_
  exact ((continuousAt_inv₀ (N59_2Fin.ne_zero_of_H hw.1)).neg).continuousWithinAt

theorem so_reg {z : ℂ} (hz : z ∈ So η) : pt z ∈ Reg η := ⟨subset_closure ⟨z, hz.1, rfl⟩, N59_2Fin.pt_ne (N59_2Fin.ne_zero_of_H hz.1), hz.2.le⟩

theorem ex_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt (fun w : ℂ => ‖ex (pt w)‖) z := by
  have h1 : ContinuousAt (fun w : ℂ => ‖Complex.exp (coverTurn w)‖) z := by
    have : ContinuousAt coverTurn z := by unfold coverTurn; exact continuousAt_const.div continuousAt_id hz
    exact this.cexp.norm
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  rw [N59_2Fin.ex_pt hw]

theorem so_open : IsOpen (So η) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz.1, (ex_cont (N59_2Fin.ne_zero_of_H hz.1)).eventually (lt_mem_nhds hz.2)] with w h1 h2 using ⟨h1, h2⟩

namespace Cmp

variable (h : Cmp u v η)
include h

theorem pos : 0 < η := h.near.1

theorem dq {z w : ℂ} (hz : pt z ∈ Reg η) (hw : pt w ∈ Reg η) (hzw : z ≠ w) : ‖(gm u v w - gm u v z) / (w - z) - 1‖ ≤ 1 / 2 :=
  h.dd _ hz _ hw (OnePoint.coe_ne_infty z) (OnePoint.coe_ne_infty w) fun e => hzw (OnePoint.coe_injective e)

theorem argOf {z w : ℂ} (hz : pt z ∈ Reg η) (hw : pt w ∈ Reg η) (hzw : z ≠ w) :
    ArgOf (ddArg (mv u v) (pt z) (pt w)) ((gm u v w - gm u v z) / (w - z)) :=
  argOf_self (Complex.slitPlane_ne_zero (slit_half (h.dq hz hw hzw)).1)

omit h in
theorem _root_.IGBlueprint.Lib.N49_5Fin.ddArg_symm (F : SphereMap) (x y : Sph) : ddArg F x y = ddArg F y x := by
  unfold ddArg; rw [← neg_sub (value (F y)), ← neg_sub (value y), neg_div_neg_eq]

theorem gm_cont : ContinuousOn (gm u v) {z | pt z ∈ Reg η} := fun z hz => by
  have h1 : ContinuousWithinAt (mv u v) (Reg η) (pt z) := mv_cont h.hu h.near _ hz
  have h2 : ContinuousWithinAt (fun w : ℂ => mv u v (pt w)) {z | pt z ∈ Reg η} z :=
    h1.comp OnePoint.continuous_coe.continuousWithinAt fun w hw => hw
  have h3 : ContinuousAt value (mv u v (pt z)) := by
    obtain ⟨y, e⟩ := OnePoint.ne_infty_iff_exists.1 (h.fin _ hz (OnePoint.coe_ne_infty z))
    rw [← e]; exact N59_2Fin.continuousAt_value
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => mv u v (pt w)) h3 h2

theorem dd_cont : ContinuousOn (fun p : ℂ × ℂ => ddArg (mv u v) (pt p.1) (pt p.2)) {p | pt p.1 ∈ Reg η ∧ pt p.2 ∈ Reg η ∧ p.1 ≠ p.2} := by
  intro p hp
  have hq : ContinuousWithinAt (fun p : ℂ × ℂ => (gm u v p.2 - gm u v p.1) / (p.2 - p.1)) {p | pt p.1 ∈ Reg η ∧ pt p.2 ∈ Reg η ∧ p.1 ≠ p.2} p := by
    have c1 : ContinuousWithinAt (fun p : ℂ × ℂ => gm u v p.1) {p | pt p.1 ∈ Reg η ∧ pt p.2 ∈ Reg η ∧ p.1 ≠ p.2} p :=
      (h.gm_cont _ hp.1).comp continuousWithinAt_fst fun q hq => hq.1
    have c2 : ContinuousWithinAt (fun p : ℂ × ℂ => gm u v p.2) {p | pt p.1 ∈ Reg η ∧ pt p.2 ∈ Reg η ∧ p.1 ≠ p.2} p :=
      (h.gm_cont _ hp.2.1).comp continuousWithinAt_snd fun q hq => hq.2.1
    exact (c2.sub c1).div (continuousWithinAt_snd.sub continuousWithinAt_fst) (sub_ne_zero.2 (Ne.symm hp.2.2))
  exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun p : ℂ × ℂ => (gm u v p.2 - gm u v p.1) / (p.2 - p.1))
    (Complex.continuousAt_arg (slit_half (h.dq hp.1 hp.2.1 hp.2.2)).1) hq

theorem deriv_lim {z : ℂ} (hz : z ∈ So η) : Tendsto (fun w => (gm u v w - gm u v z) / (w - z)) (𝓝[≠] z) (𝓝 (deriv (gm u v) z)) := by
  have h1 := (mv_diff h.hu h.hv h.near (so_reg hz) hz.1).2.hasDerivAt.tendsto_slope
  refine h1.congr fun w => ?_
  rw [slope_def_field]

/-- **The derivative.** -/
theorem dd_lim {z : ℂ} (hz : z ∈ So η) : ‖deriv (gm u v) z - 1‖ ≤ 1 / 2 ∧
    Tendsto (fun w => ddArg (mv u v) (pt z) (pt w)) (𝓝[≠] z) (𝓝 (deriv (gm u v) z).arg) := by
  have h1 := h.deriv_lim hz
  have h2 : ‖deriv (gm u v) z - 1‖ ≤ 1 / 2 := by
    refine le_of_tendsto (h1.sub_const 1).norm ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (so_open.mem_nhds hz)] with w hw hw'
    exact h.dq (so_reg hz) (so_reg hw') (Ne.symm hw)
  exact ⟨h2, ((Complex.continuousAt_arg (slit_half h2).1).tendsto.comp h1)⟩

theorem gm_mem {z : ℂ} (hz : z ∈ So η) : gm u v z ∈ H ∧ pt (gm u v z) = mv u v (pt z) := by
  obtain ⟨y, hy, e⟩ := (mv_half h.hu h.hv h.near (so_reg hz)).2 ⟨z, hz.1, rfl⟩
  have : gm u v z = y := by show value (mv u v (pt z)) = y; rw [← e]; exact N59_2Fin.value_pt y
  rw [this]; exact ⟨hy, e⟩

/-- **The angle of the derivative is the difference of the cover angles.** -/
theorem angle_eq {z : ℂ} (hz : z ∈ So η) : (deriv (gm u v) z).arg = coverArgument z - coverArgument (gm u v z) := by
  have hdiff : ∀ z ∈ So η, DifferentiableAt ℂ (gm u v) z := fun z hz => (mv_diff h.hu h.hv h.near (so_reg hz) hz.1).2
  have hca : ContinuousOn coverArgument H := (N59_2Fin.lift_cover h.hu).1
  have hgc : ContinuousOn (gm u v) (So η) := fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
  -- the two covers
  have hchain : ∀ z ∈ So η, deriv (localCoord (coverOut u)) z = deriv (localCoord (coverOut v)) (gm u v z) * deriv (gm u v) z := fun z hz => by
    have e : localCoord (coverOut u) =ᶠ[𝓝 z] localCoord (coverOut v) ∘ gm u v := by
      filter_upwards [so_open.mem_nhds hz] with w hw
      show value (coverOut u (pt w)) = value (coverOut v (pt (gm u v w)))
      rw [(h.gm_mem hw).2, cover_mv h.hu h.hv h.near (so_reg hw)]
    rw [e.deriv_eq, deriv_comp z ?_ (hdiff z hz)]
    by_contra hn
    exact ((N59_2Fin.lift_cover h.hv).2 _ (h.gm_mem hz).1).1 (deriv_zero_of_not_differentiableAt hn)
  have harg : ∀ z ∈ So η, ArgOf (coverArgument z - coverArgument (gm u v z)) (deriv (gm u v) z) := fun z hz => by
    have h1 := (N59_2Fin.lift_cover h.hu).2 z hz.1
    have h2 := (N59_2Fin.lift_cover h.hv).2 _ (h.gm_mem hz).1
    have h3 := N27_1Fin.argOf_div h1 h2 h2.1
    rwa [hchain z hz, mul_div_cancel_left₀ _ h2.1] at h3
  -- a point near the boundary where both are small
  obtain ⟨p, hp, hp1, hp2⟩ : ∃ p ∈ So η, |coverArgument p| < 1 ∧ |coverArgument (gm u v p)| < 1 := by
    have hreal : ∀ x : ℝ, x ≠ 0 → pt (x : ℂ) ∈ Reg η := fun x hx => by
      have h1 : pt (x : ℂ) ∈ closure half := pt_cl (by simp)
      have h2 : pt (x : ℂ) ≠ pt 0 := N59_2Fin.pt_ne (Complex.ofReal_ne_zero.2 hx)
      exact ⟨h1, h2, by rw [ex_norm_one h1 h2 (N7_3Fin.realPt_not_half x)]; exact h.lt.le⟩
    obtain ⟨q, hq⟩ := exists_gt (max 2 (2 * ‖gm u v ((2 : ℝ) : ℂ)‖ + 10))
    have hq1 : 2 < q := (le_max_left _ _).trans_lt hq
    have hq2 : 2 * ‖gm u v ((2 : ℝ) : ℂ)‖ + 10 < q := (le_max_right _ _).trans_lt hq
    have hqR := hreal q (by linarith)
    have h2R := hreal 2 (by norm_num)
    have hne : ((2 : ℝ) : ℂ) ≠ q := fun e => by have := Complex.ofReal_injective e; linarith
    have h3 := h.dq h2R hqR hne
    -- the image of `q` is real and large
    have h4 : mv u v (pt q) ∉ half := fun hh => N7_3Fin.realPt_not_half q ((mv_half h.hu h.hv h.near hqR).1 hh)
    have h5 := mv_mem h.hu h.hv h.near hqR
    obtain ⟨q', hq'⟩ : ∃ q' : ℝ, mv u v (pt q) = pt (q' : ℂ) := by
      rcases N5_2Fin.closure_half_cases' h5 with ⟨w, hw, e⟩ | e | ⟨t, e⟩
      · exact absurd ⟨w, hw, e⟩ h4
      · exact absurd e (h.fin _ hqR (OnePoint.coe_ne_infty _))
      · exact ⟨t, e⟩
    have h6 : gm u v q = q' := by show value (mv u v (pt q)) = _; rw [hq']; exact N59_2Fin.value_pt _
    have h7 : 1 < q' := by
      set r := (gm u v q - gm u v ((2 : ℝ) : ℂ)) / (q - ((2 : ℝ) : ℂ)) with hr
      have h8 : 1 / 2 ≤ r.re := by
        have := (Complex.abs_re_le_norm (r - 1)).trans h3
        rw [Complex.sub_re, Complex.one_re] at this
        linarith [(abs_le.1 this).1]
      have h9 : gm u v q = gm u v ((2 : ℝ) : ℂ) + ((q - 2 : ℝ) : ℂ) * r := by
        have h12 : (q : ℂ) - ((2 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        rw [hr, Complex.ofReal_sub, mul_div_cancel₀ _ h12, add_sub_cancel]
      have h10 := congrArg Complex.re h9
      rw [h6, Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul] at h10
      have h11 := (abs_le.1 (Complex.abs_re_le_norm (gm u v ((2 : ℝ) : ℂ)))).1
      nlinarith
    have t1 := N59_2Fin.tendsto_coverArgument (show 1 < q by linarith)
    have t2 := N59_2Fin.tendsto_coverArgument h7
    have hSo : ∀ᶠ z in 𝓝[H] (q : ℂ), z ∈ So η := by
      have := (ex_cont (Complex.ofReal_ne_zero.2 (show q ≠ 0 by linarith))).eventually (lt_mem_nhds (show η < ‖ex (pt (q : ℂ))‖ by
        rw [ex_norm_one hqR.1 hqR.2.1 (N7_3Fin.realPt_not_half q)]; exact h.lt))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with z a b using ⟨a, b⟩
    have hnb : (𝓝[H] (q : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [show H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; simp)
    have t3 : Tendsto (gm u v) (𝓝[H] (q : ℂ)) (𝓝 (q' : ℂ)) := by
      have h12 := h.gm_cont (q : ℂ) hqR
      rw [ContinuousWithinAt, h6] at h12
      refine h12.mono_left (le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 ?_))
      exact hSo.mono fun z hz => so_reg hz
    have a1 := (t1.mono_left (nhdsWithin_le_nhds (s := H))).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
    have a2 := (t2.comp t3).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
    obtain ⟨p, h13, h14, h15⟩ := (hSo.and (a1.and a2)).exists
    exact ⟨p, h13, h14, h15⟩
  have hcon : ContinuousOn (fun z => (deriv (gm u v) z).arg) (So η) := fun z hz => by
    have hd : DifferentiableOn ℂ (gm u v) (So η) := fun z hz => (hdiff z hz).differentiableWithinAt
    exact (Complex.continuousAt_arg (slit_half (h.dd_lim hz).1).1).comp_continuousWithinAt ((hd.deriv so_open).continuousOn z hz)
  refine two_args (so_conn h.pos) hcon ((hca.mono fun z hz => hz.1).sub (hca.comp hgc fun z hz => (h.gm_mem hz).1))
    (fun z hz => argOf_self (Complex.slitPlane_ne_zero (slit_half (h.dd_lim hz).1).1)) harg hp ?_ hz
  have b1 := abs_le.1 (slit_half (h.dd_lim hp).1).2
  have b2 := abs_lt.1 hp1
  have b3 := abs_lt.1 hp2
  have b4 := Real.pi_gt_three
  show |(deriv (gm u v) p).arg - (coverArgument p - coverArgument (gm u v p))| < 2 * π
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end Cmp

end IGBlueprint.Lib.N49_5Fin
