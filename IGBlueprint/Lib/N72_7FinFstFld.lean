import IGBlueprint.Lib.N72_7FinFstCht
import IGBlueprint.Lib.N72_7FinFnrDefs
import IGBlueprint.Lib.N72_5FinFeq
import IGBlueprint.Lib.N72_0FinJrd

/-!
# Node 72.7, `StartStep`: the field

`cal_eq`: the constant of the opening, for a word with the total weight of the profile. `start_field`: the clause `field` of `Start`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N72_5Fin IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_0Fin.Loj (op op_im lc Fit)
open IGBlueprint.Lib.N72_7Fin.Fnr (rootField)

variable {U : CircleWord} {x R : ℝ} {y : ℂ} {p : ConeProfile}

/-- **The constant.** -/
theorem cal_eq (hK : 4 < p.K) (h : Fit U x R) (ht : U.total = p.c) (ho : ∀ i, U.offset i = 0) (b : ℝ) :
    (op U x R).calibration p.K b p.C = 2 * π * chi (dual p.K) := by
  set o := op U x R with hod
  have hz : 0 < o.z.im := z0 U x R
  have hz0 := z_ne hz
  have hK0 : 0 < p.K := by linarith
  have hw : o.a.w = 0 := h.zero
  obtain ⟨he, hp⟩ := pivot_spec o hz
  set e := o.pivot with hed
  have hth : th0 o = e := by rw [th0, hw, zero_add]
  rw [hth] at hp
  have h1 : o.z / conj o.z = cis (-e) := by
    have h2 : cis (-e) = (o.poleImage)⁻¹ := by
      rw [← hp]; unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h2]
    unfold Opening.poleImage
    rw [hw, show cis 0 = 1 by simp [cis], one_mul, inv_div]
    rfl
  have h2 : (1 - o.z / conj o.z).arg = Real.pi / 2 - e / 2 := by
    have h3 : 1 - o.z / conj o.z = ((2 * Real.sin (e / 2) : ℝ) : ℂ) * (Complex.cos ((Real.pi / 2 - e / 2 : ℝ) : ℂ) + Complex.sin ((Real.pi / 2 - e / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      unfold cis
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      have h4 : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
        rw [show e = 2 * (e / 2) by ring, Real.cos_two_mul, show 2 * (e / 2) / 2 = e / 2 by ring]
        linarith [Real.sin_sq_add_cos_sq (e / 2)]
      have h5 : Real.sin e = 2 * Real.sin (e / 2) * Real.cos (e / 2) := by
        rw [show e = 2 * (e / 2) by ring, Real.sin_two_mul, show 2 * (e / 2) / 2 = e / 2 by ring]
      rw [h4, h5]
      push_cast
      ring
    rw [h3]
    exact Complex.arg_mul_cos_add_sin_mul_I (by
      have := Real.sin_pos_of_pos_of_lt_pi (x := e / 2) (by linarith [he.1]) (by linarith [he.2])
      positivity) ⟨by linarith [he.2, Real.pi_pos], by linarith [he.1, Real.pi_pos]⟩
  have h4 : ∑ i, o.a.ρ i * o.a.offset i = 0 := Finset.sum_eq_zero fun i _ => by rw [show o.a.offset i = 0 from ho i, mul_zero]
  have h5 : ∑ i, o.a.ρ i = p.c := ht
  have hs := Real.sqrt_pos.2 hK0
  have h8 : period (dual p.K) = 2 * π * chi (dual p.K) := rfl
  have h10 : chi p.K = 2 / Real.sqrt p.K - Real.sqrt p.K / 2 := rfl
  have h11 : Real.sqrt p.K * Real.sqrt p.K = p.K := Real.mul_self_sqrt hK0.le
  rw [calibration_eq h.valid]
  unfold calC
  rw [h2, hth, h4, h5, hw, ConeProfile.C, h8, N7_3Fin.lam_eq, chi_dual' hK0]
  field_simp
  ring

/-- The turn of the chart. -/
def eT (x R : ℝ) (b : ℂ → ℝ) (y : ℂ) : ℝ := aT x (R * zt 0 y) - b (zt 0 y) - 2 * y.arg

theorem mm_zt (x R : ℝ) (y : ℂ) : localCoord (mm x R ∘ exchange) y = tT x (R * zt 0 y) := by
  unfold localCoord mm zt
  simp only [Function.comp_apply, Complex.ofReal_zero, add_zero]
  rfl

variable {b : ℂ → ℝ}

section
variable (hR : 0 < R) (hR1 : 8 * R < 1)
include hR hR1

theorem zt_ball (hy : 0 < y.im) : 0 < (R * zt 0 y : ℂ).im ∧ (R * zt 0 y : ℂ) ∈ ball (0 : ℂ) 1 ∧ ‖(R * zt 0 y : ℂ)‖ < 3 * R := by
  obtain ⟨h1, h2⟩ := zt_up (x := 0) hy
  have h3 := scl_le hR h2.le
  exact ⟨by rw [Complex.im_ofReal_mul]; exact mul_pos hR h1, mem_ball_zero_iff.2 (h3.trans_lt (by linarith)), by linarith⟩

/-- **The clause `field` of `Start`.** -/
theorem start_field (hK : 4 < p.K) (h : Fit U x R) (ht : U.total = p.c) (ho : ∀ i, U.offset i = 0) (lb : Lift (ball 0 1) sE b) {k g : HField} {u : DiskField}
    (h1 : restrictField (hCap (2 * R)) k = lc U x R p.K (-p.b) p.C u)
    (h2 : (lau .bare (fun ζ => R * ζ) (fun _ => 0)).localField (nn 0) p.K k = (lau .bare sE b).localField (nn 0) p.K g) :
    restrictField (Vw 0 0) (centeredOut (dual p.K) g) = restrictField (Vw 0 0) (rootField p 0 u (localCoord (mm x R ∘ exchange)) (eT x R b)) := by
  have hK0 : 0 < p.K := by linarith
  set o := op U x R with hod
  have hz : 0 < o.z.im := z0 U x R
  have hzb : 8 * o.R < o.z.im := by rw [hod, op_im]; exact hR1
  set V := Vw 0 0 with hVd
  set N := (nn 0).middle.inside with hN
  have hV : ∀ y ∈ points V, 0 < y.im := fun y hy => by rw [points_Vw] at hy; exact hy.1
  have hle : V ≤ hWin := fun y hy => by show y ∈ points hWin; rw [ptsH]; exact hV y hy
  have hH : ∀ y : ℂ, 0 < y.im → y ∈ points hWin := fun y hy => by rw [ptsH]; exact hy
  have hH' : ∀ y ∈ points hWin, 0 < y.im := fun y hy => by rw [ptsH] at hy; exact hy
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  -- the coordinate
  have qd : DifferentiableOn ℂ (zt 0) (points V) := fun y hy => (zt_diff (hV y hy)).differentiableWithinAt
  have qi : InjOn (zt 0) (points V) := zt_inj.mono hV
  have qm : MapsTo (zt 0) (points V) (points N) := fun y hy => by
    rw [points_mid]; rw [points_Vw] at hy; exact ⟨(zt_up hy.1).1, hy.2⟩
  have Nb : ∀ ζ ∈ points N, ζ ∈ ball (0 : ℂ) 1 ∧ 0 < ζ.im := fun ζ hζ => by
    rw [points_mid] at hζ; exact ⟨mem_ball_zero_iff.2 (hζ.2.trans (r2_lt 0).2), hζ.1⟩
  have rd : ∀ s : Set ℂ, DifferentiableOn ℂ (fun ζ : ℂ => (R : ℂ) * ζ) s := fun s => by fun_prop
  have ri : ∀ s : Set ℂ, InjOn (fun ζ : ℂ => (R : ℂ) * ζ) s := fun s a _ b _ e => mul_left_cancel₀ hRc e
  have e1 := pa_pull (V := V) (M := N) qd qi qm (f := fun ζ => R * ζ) (f' := sE) (U := hWin) (U' := hWin) (rd _) (ri _)
    (fun ζ hζ => hH _ (by rw [Complex.im_ofReal_mul]; exact mul_pos hR (Nb ζ hζ).2)) (b := fun z => -chi p.K * (fun _ => (0 : ℝ)) z) (c := fun z => -chi p.K * b z)
    (continuousOn_const.mul continuousOn_const) (sym_sE.diff.mono fun ζ hζ => (Nb ζ hζ).1) (sym_sE.inj.mono fun ζ hζ => (Nb ζ hζ).1)
    (fun ζ hζ => hH _ (sym_sE.up ζ (Nb ζ hζ).1 (Nb ζ hζ).2)) (continuousOn_const.mul (lb.1.mono fun ζ hζ => (Nb ζ hζ).1)) (h := k) (k := g) h2
  -- the opening
  set cc : ℂ → ℝ := fun z => o.correction p.K (-p.b) z - o.calibration p.K (-p.b) p.C with hcc
  have m2 : MapsTo ((fun ζ : ℂ => (R : ℂ) * ζ) ∘ zt 0) (points V) (points (hCap (2 * R))) := fun y hy => by
    have h3 := zt_up (x := 0) (hV y hy)
    exact mem_hCap.2 ⟨by show 0 < (R * zt 0 y : ℂ).im; rw [Complex.im_ofReal_mul]; exact mul_pos hR h3.1, (scl_le hR h3.2.le).trans_lt (by linarith)⟩
  have fd := (fbij hz).1.mono (hCap_le (2 * R))
  have fi := (fbij hz).2.injOn.mono (hCap_le (2 * R))
  have fm : MapsTo o.f (points (hCap (2 * R))) (points dWin) := fun y hy => (fbij hz).2.mapsTo (hCap_le _ hy)
  have hb3 : ∀ y ∈ points (hCap (2 * R)), ‖y‖ < 3 * o.R := fun y hy => (mem_hCap.1 hy).2.trans (by show _ < 3 * R; linarith)
  have corr : ∀ y : ℂ, ‖y‖ < 3 * R → cc y = p.circular.strength p.K * (2 * π * (tT x y).re) + p.b * (2 * π * (tT x y).im) +
      chi (dual p.K) * (aT x y + 2 * π * (tT x y).re + π / 2) - 2 * π * chi (dual p.K) := fun y hy => by
    have hs : o.a.strength p.K = p.circular.strength p.K := by
      unfold CircleWord.strength; rw [N72_2Fin.Fo.circ_total, show o.a.total = p.c from ht]
    have hl : o.lift y = lT x y := by
      rw [lift_eq o hzb hR hy, show o.a.w = 0 from h.zero]; simp; rfl
    have hd := dlift_eq o hzb hR hy
    have hr : (lT x y).im = 2 * π * (tT x y).re ∧ (lT x y).re = -(2 * π * (tT x y).im) := by
      rw [← tT_mul]; constructor <;> simp [Complex.mul_re, Complex.mul_im]
    have hdi : (o.dlift y).im = aT x y + 2 * π * (tT x y).re + π / 2 := by
      rw [hd, ← hr.1, show o.a.w = 0 from h.zero]
      show _ = -(poleLog (zP x) y + poleLog (conj (zP x)) y).im + (poleLog (zP x) y - poleLog (conj (zP x)) y).im + π / 2
      rw [show conj o.z = conj (zP x) from rfl]
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_zero, zero_add, Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    rw [hcc]
    dsimp only
    rw [cal_eq hK h ht ho, Opening.correction, hs, hl, hr.1, hr.2, hdi, chi_dual' hK0]
    ring
  have tc : ContinuousOn (tT x) (ball 0 1) := (tT_diff x).continuousOn
  have hb1 : ∀ y ∈ points (hCap (2 * R)), y ∈ ball (0 : ℂ) 1 := fun y hy => mem_ball_zero_iff.2 ((mem_hCap.1 hy).2.trans (by linarith))
  have ccc : ContinuousOn cc (points (hCap (2 * R))) := by
    have c1 := Complex.continuous_re.comp_continuousOn (tc.mono hb1)
    have c2 := Complex.continuous_im.comp_continuousOn (tc.mono hb1)
    have c3 := (aT_cont x).mono hb1
    refine ContinuousOn.congr ?_ fun y hy => corr y (hb3 y hy)
    exact (((continuousOn_const.mul (continuousOn_const.mul c1)).add (continuousOn_const.mul (continuousOn_const.mul c2))).add
      (continuousOn_const.mul ((c3.add (continuousOn_const.mul c1)).add continuousOn_const))).sub continuousOn_const
  have e2 : pullAdd V ((fun ζ : ℂ => (R : ℂ) * ζ) ∘ zt 0) (fun _ => 0) k = pullAdd V (o.f ∘ ((fun ζ : ℂ => (R : ℂ) * ζ) ∘ zt 0)) (fun y => cc (R * zt 0 y)) u := by
    have d2 : DifferentiableOn ℂ ((fun ζ : ℂ => (R : ℂ) * ζ) ∘ zt 0) (points V) := (rd univ).comp qd fun _ _ => mem_univ _
    have i2 : InjOn ((fun ζ : ℂ => (R : ℂ) * ζ) ∘ zt 0) (points V) := (ri univ).comp qi fun _ _ => mem_univ _
    rw [N37_4Fin.pull_restrict d2 i2 continuousOn_const (hCap_le (2 * R)) m2, h1]
    refine (N4_6FieldCompose.pullAdd_comp fd fi fm ccc d2 i2 m2 continuousOn_const u).trans ?_
    exact N14_1.pullAdd_congrOn (fun y _ => rfl) (fun y _ => add_zero _) _
  have e3 : pullAdd V (sE ∘ zt 0) (fun y => -chi p.K * b (zt 0 y)) g = pullAdd V (o.f ∘ ((fun ζ : ℂ => (R : ℂ) * ζ) ∘ zt 0)) (fun y => cc (R * zt 0 y)) u := by
    rw [← e2]
    refine e1.symm.trans (N14_1.pullAdd_congrOn (fun y _ => rfl) (fun y _ => ?_) _)
    show -chi p.K * 0 = 0
    rw [mul_zero]
  -- continuity on the half-plane
  have cz : ContinuousOn (zt 0) {y | 0 < y.im} := fun y hy => (zt_diff hy).continuousAt.continuousWithinAt
  have czR : ContinuousOn (fun y => tT x (R * zt 0 y)) {y | 0 < y.im} := tc.comp (continuousOn_const.mul cz) fun y hy => (zt_ball hR hR1 hy).2.1
  have caR : ContinuousOn (fun y => aT x (R * zt 0 y)) {y | 0 < y.im} := (aT_cont x).comp (continuousOn_const.mul cz) fun y hy => (zt_ball hR hR1 hy).2.1
  have cb : ContinuousOn (fun y => b (zt 0 y)) {y | 0 < y.im} := lb.1.comp cz fun y hy => mem_ball_zero_iff.2 (zt_up hy).2
  have cg : ContinuousOn (fun y : ℂ => y.arg) {y | 0 < y.im} := fun y hy => (Complex.continuousAt_arg (Or.inr (ne_of_gt hy))).continuousWithinAt
  have ce : ContinuousOn (eT x R b) {y | 0 < y.im} := (caR.sub cb).sub (continuousOn_const.mul cg)
  set γ : ℂ → ℝ := fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + p.circular.strength p.K) * (0 + 2 * π * (tT x (R * zt 0 y)).re) -
    p.b * (2 * π * (tT x (R * zt 0 y)).im) - chi (dual p.K) * eT x R b y with hγ
  have cγ : ContinuousOn γ {y | 0 < y.im} :=
    ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn czR))))).sub
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn czR)))).sub (continuousOn_const.mul ce)
  -- the left side
  have hn : ∀ y : ℂ, 0 < y.im → y ≠ 0 := fun y hy e => by rw [e] at hy; simp at hy
  have hL : restrictField V (centeredOut (dual p.K) g) = pullAdd V (sE ∘ zt 0) (fun y => chi (dual p.K) * (2 * y.arg - π)) (-g) := by
    unfold centeredOut
    refine (N27_5FinHR.restrict_pull (f := fun z : ℂ => -z⁻¹) (b := fun z : ℂ => chi (dual p.K) * (2 * z.arg - π)) hle (fun z hz => ((differentiableAt_inv (hn z (hH' z hz))).neg).differentiableWithinAt)
      (fun z _ w _ h => inv_injective (neg_injective h)) (fun z hz => hH _ (by
        show 0 < (-z⁻¹).im
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]; exact div_pos (hH' z hz) (Complex.normSq_pos.2 (hn z (hH' z hz)))))
      (continuousOn_const.mul ((continuousOn_const.mul (cg.mono hH')).sub continuousOn_const)) _).trans ?_
    refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y _ => rfl) _
    have := (zt_sE (x := 0) (hV y hy)).1
    rw [Complex.ofReal_zero, add_zero] at this
    exact this.symm
  -- the right side
  have d3 : DifferentiableOn ℂ (fun y => o.f (R * zt 0 y)) (points hWin) :=
    (fbij hz).1.comp (fun y hy => ((zt_diff (hH' y hy)).const_mul (R : ℂ)).differentiableWithinAt) fun y hy => hH _ (zt_ball hR hR1 (hH' y hy)).1
  have i3 : InjOn (fun y => o.f (R * zt 0 y)) (points hWin) := fun y hy y' hy' he =>
    zt_inj (hH' y hy) (hH' y' hy') (mul_left_cancel₀ hRc ((fbij hz).2.injOn (hH _ (zt_ball hR hR1 (hH' y hy)).1) (hH _ (zt_ball hR hR1 (hH' y' hy')).1) he))
  have m3 : MapsTo (fun y => o.f (R * zt 0 y)) (points hWin) (points dWin) := fun y hy => (fbij hz).2.mapsTo (hH _ (zt_ball hR hR1 (hH' y hy)).1)
  have hRt : restrictField V (rootField p 0 u (localCoord (mm x R ∘ exchange)) (eT x R b)) = pullAdd V (fun y => o.f (R * zt 0 y)) γ (-u) := by
    have k0 : rootField p 0 u (localCoord (mm x R ∘ exchange)) (eT x R b) = pullAdd hWin (fun y => o.f (R * zt 0 y)) γ (-u) := by
      unfold rootField
      refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y _ => ?_) _
      · rw [mm_zt, show cis 0 = 1 by simp [cis], one_mul]
        exact tT_exp h.zero (mem_ball_zero_iff.1 (zt_ball hR hR1 (hH' y hy)).2.1)
      · simp only [mm_zt, hγ]
    rw [k0]
    exact N27_5FinHR.restrict_pull hle d3 i3 m3 (cγ.mono hH') _
  rw [hL, hRt]
  refine pa_neg (sym_sE.diff.comp qd fun y hy => (Nb _ (qm hy)).1) (sym_sE.inj.comp qi fun y hy => (Nb _ (qm hy)).1)
    (fun y hy => hH _ (sym_sE.up _ (Nb _ (qm hy)).1 (Nb _ (qm hy)).2)) (continuousOn_const.mul (cb.mono hV))
    (continuousOn_const.mul ((continuousOn_const.mul (cg.mono hV)).sub continuousOn_const)) (d3.mono hle) (i3.mono hle) (m3.mono_left hle)
    (ccc.comp ((continuousOn_const.mul cz).mono hV) m2) (cγ.mono hV) e3 fun y hy => ?_
  show -chi p.K * b (zt 0 y) + chi (dual p.K) * (2 * y.arg - π) = cc (R * zt 0 y) + γ y
  rw [corr _ (zt_ball hR hR1 (hV y hy)).2.2, hγ]
  dsimp only
  unfold eT
  rw [chi_dual' hK0]
  ring

end

end IGBlueprint.Lib.N72_7Fin.Fst
