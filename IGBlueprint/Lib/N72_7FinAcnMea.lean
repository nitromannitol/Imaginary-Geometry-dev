import IGBlueprint.Lib.N72_7FinAcnMap
import IGBlueprint.Lib.N72_7FinAbsTri
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N64_3FinMea
import IGBlueprint.Lib.N21_2FinPull

/-!
# Node 72.7, `AbsNear`: measurability in the point and the field

`ct`: the parameter, replaced by `0` where the tip is on the closed arc. `rd`: the outward field in the coordinate of `kh`. `wide_begin`: the set where the curve read from
this field begins the walk from the target is `Wide`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_cont)
open IGBlueprint.Lib.N40_1Fin (fk)

variable {ρ τ k : ℝ}

theorem gt_zero (ρ : ℝ) : Gt ρ 0 := fun s _ => by simp

theorem gt_meas (ρ : ℝ) : MeasurableSet {τ | Gt ρ τ} := by
  refine Set.OrdConnected.measurableSet ⟨fun a ha b hb c hc s hs => ?_⟩
  have h1 := ha s hs
  have h2 := hb s hs
  rcases le_total 0 (Real.tan (ρ * s / 2)) with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hc.2 h]
  · nlinarith [mul_le_mul_of_nonpos_right hc.1 h]

/-- The parameter, made good. -/
def ct (ρ τ : ℝ) : ℝ := if Gt ρ τ then τ else 0

theorem ct_good (ρ τ : ℝ) : Gt ρ (ct ρ τ) := by
  unfold ct; split_ifs with h
  exacts [h, gt_zero ρ]

theorem ct_eq (h : Gt ρ τ) : ct ρ τ = τ := ite_eq_left h

theorem ct_meas (ρ : ℝ) : Measurable (ct ρ) := Measurable.ite (gt_meas ρ) measurable_id measurable_const

theorem cap_pts : points cap = halfDisk (1 / 4) := points_hCap (1 / 4)

theorem cap_sub : points cap ⊆ ball (0 : ℂ) (1 / 2) := by
  rw [cap_pts]; exact inter_subset_right.trans (ball_subset_ball (by norm_num))

theorem cap_im {z : ℂ} (h : z ∈ points cap) : 0 < z.im := by rw [cap_pts] at h; exact h.1

/-- The field `g` in the coordinate `et`. -/
def rd (k ρ τ : ℝ) (g : HField) : Fld cap := coordField cap (et ρ (ct ρ τ)) (ea ρ (ct ρ τ)) (chi k) g

theorem rd_meas (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℝ) : Measurable fun q : HField × ℝ => rd k ρ q.2 q.1 := by
  have hs := fun τ => et_sym h0 h1 (ct_good ρ τ)
  have hl := fun τ => ea_lift h0 h1 (ct_good ρ τ)
  have hC : Measurable fun τ : ℝ => ((ct ρ τ : ℝ) : ℂ) := Complex.measurable_ofReal.comp (ct_meas ρ)
  refine N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := cap) (fun τ => et ρ (ct ρ τ)) (fun τ z => -chi k * ea ρ (ct ρ τ) z)
    (fun τ => (hs τ).diff.mono cap_sub) (fun τ => (hs τ).inj.mono cap_sub) (fun τ z hz => (hs τ).up z (cap_sub hz) (cap_im hz)) (fun z _ => ?_)
    (fun τ => continuousOn_const.mul ((hl τ).1.mono cap_sub)) fun z _ => ?_
  · exact measurable_const.div (measurable_const.sub (hC.mul_const _))
  · refine measurable_const.mul (measurable_const.sub (measurable_const.mul (Complex.measurable_arg.comp (measurable_const.sub (hC.mul_const _)))))

/-! ### The map `kh` -/

theorem kh_den (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {z : Sph} (hz : z ∈ closure half) : Complex.cos (ρ * mE z / 2) ≠ 0 ∧ 1 - τ * Complex.tan (ρ * mE z / 2) ≠ 0 := by
  obtain ⟨m1, m2⟩ := mE_mem hz
  set m := mE z
  have hb : ‖(ρ : ℂ) * m / 2‖ < 1/2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]; norm_num
    nlinarith [norm_nonneg m]
  have hc := cos_ne hb
  refine ⟨hc, fun e => ?_⟩
  by_cases hi : m.im = 0
  · have h3 : m = ((m.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have h4 : |m.re| ≤ 1 := (Complex.abs_re_le_norm m).trans m2
    have h5 := hτ m.re (abs_le.1 h4)
    rw [h3, show (ρ : ℂ) * ((m.re : ℝ) : ℂ) / 2 = ((ρ * m.re / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_tan, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.ofReal_eq_zero] at e
    linarith
  · have h6 : 0 < (Complex.tan ((ρ : ℂ) * m / 2)).im := by
      rw [tan_im]
      have h7 : 0 < ((ρ : ℂ) * m / 2).im := by
        rw [show (ρ : ℂ) * m / 2 = ((ρ / 2 : ℝ) : ℂ) * m by push_cast; ring, Complex.im_ofReal_mul]
        exact mul_pos (by linarith) (lt_of_le_of_ne m1 (Ne.symm hi))
      exact div_pos (div_pos (Real.sinh_pos_iff.2 (by linarith)) two_pos) (Complex.normSq_pos.2 hc)
    have h8 := congrArg Complex.im e
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.one_im, Complex.zero_im, zero_sub, neg_eq_zero, mul_eq_zero] at h8
    rcases h8 with h8 | h8
    · rw [h8] at e; simp at e
    · exact h6.ne' h8

theorem kh_cont (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : ContinuousOn (kh ρ τ) (closure half) := by
  have h2 : ContinuousOn (fun z => Complex.tan ((ρ : ℂ) * mE z / 2)) (closure half) := fun z hz =>
    (Complex.continuousAt_tan.2 (kh_den h0 h1 hτ hz).1).comp_continuousWithinAt (f := fun z => (ρ : ℂ) * mE z / 2) (((continuousOn_const.mul mE_cont).div_const _) z hz)
  exact OnePoint.continuous_coe.comp_continuousOn (h2.div (continuousOn_const.sub (continuousOn_const.mul h2)) fun z hz => (kh_den h0 h1 hτ hz).2)

section Curves

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem kh_meas (ρ : ℝ) (z : Sph) : Measurable fun τ : ℝ => kh ρ (ct ρ τ) z := by
  have hC : Measurable fun τ : ℝ => ((ct ρ τ : ℝ) : ℂ) := Complex.measurable_ofReal.comp (ct_meas ρ)
  exact OnePoint.continuous_coe.measurable.comp (measurable_const.div (measurable_const.sub (hC.mul_const _)))

end Curves

section Top

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem half_meas : MeasurableSet {c : Curve | c.trace ⊆ closure half} := (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet

end Top

theorem shift_meas {U : Window} (c : ℝ) : Measurable fun h : Fld U => shift h c := N25_2.measurable_add_fld _


/-- The curve `G` read from the field, after the turn `c₀`, in the coordinate of the walk. -/
def zc (K c₀ ρ : ℝ) (G : Fld cap → Curve) (q : (Word × ℝ) × HField) : Curve := G (shift (rd (dual K) ρ q.1.2 (centeredOut (dual K) q.2)) c₀)

theorem zc_meas {K : ℝ} (c₀ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) {G : Fld cap → Curve} (hG : Measurable G) : Measurable (zc K c₀ ρ G) := by
  have a1 : Measurable fun q : (Word × ℝ) × HField => (centeredOut (dual K) q.2, q.1.2) :=
    ((N56_9Fin.meas_out (dual K)).comp measurable_snd).prodMk measurable_fst.snd
  have a2 := (rd_meas h0 h1 (dual K)).comp a1
  exact hG.comp ((shift_meas c₀).comp a2)

/-- The curve which is read begins the walk from the target. -/
def Beg (K c₀ ρ : ℝ) (G : Fld cap → Curve) : Set ((Word × ℝ) × HField) :=
  {q | Gt ρ q.1.2 → (zc K c₀ ρ G q).trace ⊆ closure half ∧ ((zc K c₀ ρ G q).map (kh ρ q.1.2)).Prefix (twk K .left q)}

/-- A curve in the closed half-plane, or a constant. -/
def zz (Z : Curve) : Curve := if Z.trace ⊆ closure half then Z else Curve.const pole

theorem zz_sub (Z : Curve) : (zz Z).trace ⊆ closure half := by
  unfold zz; split_ifs with h
  · exact h
  · rintro _ ⟨t, ht, rfl⟩
    rw [show (Curve.const pole).run t = pole from N5_2Fin.run_const (q := pole) (F := fun _ => pole) (fun _ => rfl) t ht]
    exact N1_1.pole_mem_closure_half

theorem zz_meas : Measurable zz := Measurable.ite half_meas measurable_id measurable_const

theorem beg_eq (K c₀ ρ : ℝ) (G : Fld cap → Curve) : Beg K c₀ ρ G = {q : (Word × ℝ) × HField | Gt ρ q.1.2}ᶜ ∪
    ({q | (zc K c₀ ρ G q).trace ⊆ closure half} ∩ {q | ((zz (zc K c₀ ρ G q)).map (kh ρ (ct ρ q.1.2))).Prefix (twk K .left q)}) := by
  ext q
  show (Gt ρ q.1.2 → _ ∧ _) ↔ (¬ Gt ρ q.1.2 ∨ (_ ∧ ((zz (zc K c₀ ρ G q)).map (kh ρ (ct ρ q.1.2))).Prefix _))
  by_cases h : Gt ρ q.1.2
  · by_cases h2 : (zc K c₀ ρ G q).trace ⊆ closure half
    · have h3 : zz (zc K c₀ ρ G q) = zc K c₀ ρ G q := ite_eq_left h2
      rw [h3, ct_eq h]
      exact ⟨fun h4 => Or.inr (h4 h), fun h4 _ => h4.resolve_left (not_not.2 h)⟩
    · exact ⟨fun h4 => absurd (h4 h).1 h2, fun h4 => absurd (h4.resolve_left (not_not.2 h)).1 h2⟩
  · exact ⟨fun _ => Or.inl h, fun _ h4 => absurd h4 h⟩

theorem map_aem (h0 : 0 < ρ) (h1 : ρ < 1) {M : Measure ((Word × ℝ) × HField)} {Z : (Word × ℝ) × HField → Curve} (hZ : Measurable Z) :
    AEMeasurable (fun q => (zz (Z q)).map (kh ρ (ct ρ q.1.2))) M :=
  N42_1Fin.aemeasurable_mapCurve (F := fun q : (Word × ℝ) × HField => kh ρ (ct ρ q.1.2)) (ae_of_all _ fun q => kh_cont h0 h1 (ct_good ρ q.1.2))
    (fun z _ => ((kh_meas ρ z).comp measurable_fst.snd).aemeasurable) (zz_meas.comp hZ).aemeasurable (ae_of_all _ fun q => zz_sub _)

theorem wide_begin {K : ℝ} (hK : 4 < K) (c₀ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) {G : Fld cap → Curve} (hG : Measurable G) : Wide K (Beg K c₀ ρ G) := by
  intro μ _ hμ
  have m1 := zc_meas (K := K) c₀ h0 h1 hG
  have m5 := map_aem (M := μ ⊗ₘ fk K Prod.fst measurable_fst) h0 h1 m1
  have m6 := (m5.prodMk (wide_walk hK .left hμ)).nullMeasurableSet_preimage N64_3Fin.measurableSet_prefix
  have m7 : MeasurableSet {q : (Word × ℝ) × HField | Gt ρ q.1.2} := measurable_fst.snd (gt_meas ρ)
  rw [beg_eq]
  exact m7.compl.nullMeasurableSet.union ((m1 half_meas).nullMeasurableSet.inter m6)

end IGBlueprint.Lib.N72_7Fin.Acn
