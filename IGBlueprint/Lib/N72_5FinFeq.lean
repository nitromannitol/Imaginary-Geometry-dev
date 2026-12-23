import IGBlueprint.Lib.N72_5FinFid
import IGBlueprint.Lib.N17_1FinWord

/-!
# Node 72.5, the walks: the field identity

`Pic.field_eq`: on the window `Vw` the field of the candidate is the passage field of the pair in the chart of the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate NNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N47_2Fin (slitField)

variable {p : ConeProfile} {S : WalkTests} {t : ℝ≥0} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
  {g : HField} {d : Candidate} {σ : ℝ}

theorem ptsH : points hWin = {y | 0 < y.im} := rfl

/-- The walk's field in the coordinate of the chord. -/
theorem slit_read {d : Candidate} (he : d.e = pole) (K : ℝ) (g : HField) (n : ℕ) :
    restrictField (Vw n d.x) (slitField d K g) =
      pullAdd (Vw n d.x) (sE ∘ zt d.x) (fun y => chi (dual K) * (2 * (y + d.x).arg - π)) (-g) := by
  have hV : ∀ y ∈ points (Vw n d.x), 0 < y.im := fun y hy => by rw [points_Vw] at hy; exact hy.1
  have hle : Vw n d.x ≤ hWin := fun y hy => by
    show y ∈ points hWin
    rw [ptsH]; exact hV y hy
  have hx : ∀ y : ℂ, 0 < y.im → 0 < (y + d.x).im := fun y hy => by simpa using hy
  have hn : ∀ y : ℂ, 0 < y.im → y ≠ 0 := fun y hy e => by rw [e] at hy; simp at hy
  unfold slitField
  rw [ite_eq_left he, ← N27_3Fin.pullAdd_self hle]
  unfold moveField centeredOut
  have hH : ∀ y ∈ points hWin, 0 < y.im := fun y hy => by rw [ptsH] at hy; exact hy
  have hmem : ∀ y : ℂ, 0 < y.im → y ∈ points hWin := fun y hy => by rw [ptsH]; exact hy
  have d1 : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) (points hWin) := fun z hz => ((differentiableAt_inv (hn z (hH z hz))).neg).differentiableWithinAt
  have i1 : InjOn (fun z : ℂ => -z⁻¹) (points hWin) := fun z _ w _ h => inv_injective (neg_injective h)
  have m1 : MapsTo (fun z : ℂ => -z⁻¹) (points hWin) (points hWin) := fun z hz => hmem _ (by
    show 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos (hH z hz) (Complex.normSq_pos.2 (hn z (hH z hz))))
  have c1 : ContinuousOn (fun z : ℂ => chi (dual K) * (2 * z.arg - π)) (points hWin) := fun z hz =>
    (continuousAt_const.mul (((Complex.continuousAt_arg (Or.inr (hH z hz).ne')).const_mul 2).sub continuousAt_const)).continuousWithinAt
  have d2 : DifferentiableOn ℂ (fun w : ℂ => w + (d.x : ℂ)) (points hWin) := by fun_prop
  have i2 : InjOn (fun w : ℂ => w + (d.x : ℂ)) (points hWin) := fun z _ w _ h => add_right_cancel h
  have m2 : MapsTo (fun w : ℂ => w + (d.x : ℂ)) (points hWin) (points hWin) := fun z hz => hmem _ (hx z (hH z hz))
  rw [N4_6FieldCompose.pullAdd_comp d1 i1 m1 c1 d2 i2 m2 continuousOn_const]
  have d3 := d1.comp d2 m2
  refine (N4_6FieldCompose.pullAdd_comp (V := hWin) (W := Vw n d.x) (g := fun z => z) (a := fun z => chi (dual K) * (2 * (z + d.x).arg - π) + 0) (b := fun _ => (0 : ℝ))
    d3 (i1.comp i2 m2) (m1.comp m2) ((c1.comp d2.continuousOn m2).add continuousOn_const) differentiableOn_id (injOn_id _) hle continuousOn_const _).trans ?_
  refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
  · exact (zt_sE (hV y hy)).1.symm
  · show chi (dual K) * (2 * (y + d.x).arg - π) + 0 + 0 = _
    ring

theorem mid_le (n : ℕ) : (nn n).middle.inside ≤ hWin := fun y hy => by
  have h1 : y ∈ points (nn n).middle.inside := hy
  rw [points_mid] at h1
  show y ∈ points hWin
  rw [ptsH]; exact h1.1

theorem chi_dual' {K : ℝ} (hK : 0 < K) : chi (dual K) = -chi K := by
  have h1 := N17_1Fin.chi_crit hK
  have h2 := N17_1Fin.chi_eq (N17_1Fin.dual_pos' hK)
  have h3 : dual (dual K) = K := by unfold dual; field_simp
  rw [h3] at h2
  have h4 : π * (chi (dual K) + chi K) = 0 := by
    show π * (QuantumZipper.chiC (dual K) + QuantumZipper.chiC K) = 0
    rw [mul_add, h1, h2]; unfold crit; ring
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h Real.pi_ne_zero
  · linarith

theorem Pic.field_eq {x : DiskPair} (h : Pic p S x t e l M c n a b g d σ) {A : ℂ × ℂ → ℝ} (hA : ContinuousOn A (ball 0 1 ×ˢ ball 0 1))
    (hA1 : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ζ' ≠ 0 → ζ ≠ ζ' →
      ArgOf (A (ζ, ζ')) ((-Complex.I / el e l n ζ' - -Complex.I / el e l n ζ) / (-(sE ζ')⁻¹ - -(sE ζ)⁻¹)))
    (hA3 : ∀ t : ℝ, |t| < 1 → A (t, t) = 0) :
    restrictField (Vw n d.x) (slitField d p.K g) =
      restrictField (Vw n d.x) (passageField p x (fc (el e l n) d.x) fun y => A (zt d.x y, zt d.x y)) := by
  have hF := h.frm
  have hs := hF.slt
  have hz : 0 < (op p e l M c).z.im := hF.pw.z_pos
  set V := Vw n d.x with hVd
  set N := (nn n).middle.inside with hN
  set W := ovw (op p e l M c) with hW
  set hX : HField := XF hF.tie.geo p.K (-p.b) p.C x.2 with hXd
  have hV : ∀ y ∈ points V, 0 < y.im := fun y hy => by rw [points_Vw] at hy; exact hy.1
  have hle : V ≤ hWin := fun y hy => by show y ∈ points hWin; rw [ptsH]; exact hV y hy
  -- the coordinate
  have qd : DifferentiableOn ℂ (zt d.x) (points V) := fun y hy => (zt_diff (hV y hy)).differentiableWithinAt
  have qi : InjOn (zt d.x) (points V) := zt_inj.mono hV
  have qm : MapsTo (zt d.x) (points V) (points N) := fun y hy => by
    rw [points_mid]; rw [points_Vw] at hy; exact ⟨(zt_up hy.1).1, hy.2⟩
  have qc : ∀ y ∈ points V, zt d.x y ∈ cdisk 1 ∧ 0 < (zt d.x y).im ∧ ‖zt d.x y‖ < 1 := fun y hy =>
    ⟨zt_mem (hV y hy).le, zt_up (hV y hy)⟩
  have Nb : ∀ ζ ∈ points N, ζ ∈ ball (0 : ℂ) 1 ∧ 0 < ζ.im := fun ζ hζ => by
    rw [points_mid] at hζ; exact ⟨mem_ball_zero_iff.2 (hζ.2.trans (r2_lt n).2), hζ.1⟩
  have hH : ∀ y : ℂ, 0 < y.im → y ∈ points hWin := fun y hy => by rw [ptsH]; exact hy
  have b1 := ball_subset_ball (x := (0 : ℂ)) (one_lt_rn n).le
  -- the two coordinates on the half disc
  have e1 := pa_pull (V := V) (M := N) qd qi qm (f := Qm (ze e) l n) (f' := sE) (U := hWin) (U' := hWin)
    (hF.sym.diff.mono fun ζ hζ => b1 (Nb ζ hζ).1) (hF.sym.inj.mono fun ζ hζ => b1 (Nb ζ hζ).1) (fun ζ hζ => hH _ (hF.sym.up ζ (b1 (Nb ζ hζ).1) (Nb ζ hζ).2))
    (b := fun z => -chi p.K * a z) (c := fun z => -chi p.K * b z) (continuousOn_const.mul (h.la.1.mono fun ζ hζ => (Nb ζ hζ).1))
    (sym_sE.diff.mono fun ζ hζ => (Nb ζ hζ).1) (sym_sE.inj.mono fun ζ hζ => (Nb ζ hζ).1) (fun ζ hζ => hH _ (sym_sE.up ζ (Nb ζ hζ).1 (Nb ζ hζ).2))
    (continuousOn_const.mul (h.lb.1.mono fun ζ hζ => (Nb ζ hζ).1)) (h := hX) (k := g) h.fld
  -- the disc
  have hG := frm_good hF.good hF.low hF.tie
  obtain ⟨ω, w1, w2, w3, w4⟩ := hG.read
  have hWle : W ≤ dWin := hG.sub
  have hWn : ∀ v ∈ points W, v ≠ 0 := fun v hv => (w2 v hv).1
  have mc : ContinuousOn (fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖) (points W) :=
    (continuousOn_const.mul w1).sub (continuousOn_const.mul (Real.continuousOn_log.comp continuous_norm.continuousOn fun v hv => by simpa using hWn v hv))
  have w5 := (w4 x.2).trans (pa_reg hWle mc x.2)
  have qH : ∀ y : ℂ, 0 < y.im → zt d.x y ∈ cdisk 1 ∧ 0 < (zt d.x y).im ∧ ‖zt d.x y‖ < 1 := fun y hy => ⟨zt_mem hy.le, zt_up hy⟩
  have zdH : DifferentiableOn ℂ (fun y => zz p e l M c n d.x y) (points hWin) := fun y hy' => by
    have hy : 0 < y.im := by rw [ptsH] at hy'; exact hy'
    have k1 := qH y hy
    have k2 : DifferentiableAt ℂ (fun y => Complex.exp (el e l n (zt d.x y))) y :=
      ((hs.diff.differentiableAt (isOpen_ball.mem_nhds (b1 (mem_ball_zero_iff.2 k1.2.2)))).comp y (zt_diff hy)).cexp
    refine (k2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [N1_1.isOpen_H.mem_nhds hy] with v hv
    exact (exp_el_f hF (b1 (mem_ball_zero_iff.2 (qH v hv).2.2))).symm
  have ziH : InjOn (fun y => zz p e l M c n d.x y) (points hWin) := fun y hy y' hy' he => by
    rw [ptsH] at hy hy'
    refine zt_inj hy hy' (hs.inj (b1 (mem_ball_zero_iff.2 (qH y hy).2.2)) (b1 (mem_ball_zero_iff.2 (qH y' hy').2.2)) ?_)
    show Complex.exp _ = Complex.exp _
    rw [exp_el_f hF (b1 (mem_ball_zero_iff.2 (qH y hy).2.2)), exp_el_f hF (b1 (mem_ball_zero_iff.2 (qH y' hy').2.2))]
    exact he
  have zd := zdH.mono hle
  have zi := ziH.mono hle
  have zm : MapsTo (fun y => zz p e l M c n d.x y) (points V) (points W) := fun y hy => (hF.mem_ov (qc y hy).1 (qc y hy).2.1).1
  obtain ⟨g1, g2, g3⟩ := hG.hol
  have Fm : MapsTo (localCoord (InverseOn (N72_2Fin.Fo.frm p e hF.tie.geo).chart (closure half))) (points W) (points hWin) := fun v hv => by
    obtain ⟨z, hz1, hz2⟩ := hG.window.2.2 ⟨v, hv, rfl⟩
    show value (InverseOn _ _ (pt v)) ∈ _
    rw [← hz2]; exact hH _ hz1
  have e2 := pa_pull (V := V) (M := W) (U := hWin) (U' := dWin) zd zi zm g1 g2 Fm (b := fun z => -chi p.K * (N72_2Fin.Fo.frm p e hF.tie.geo).θ z)
    (continuousOn_const.mul g3.1) (f' := fun z => z) differentiableOn_id (injOn_id _) hWle mc (h := hX) (k := x.2) w5
  have e2' : pullAdd V (Qm (ze e) l n ∘ zt d.x) (fun y => -chi p.K * (3 * π / 2 + 2 * (pl e l n (zt d.x y)).im)) hX =
      pullAdd V (fun y => zz p e l M c n d.x y) (fun y => p.circular.strength p.K * (el e l n (zt d.x y)).im - p.b * (el e l n (zt d.x y)).re) x.2 := by
    refine (N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _).trans (e2.trans (N14_1.pullAdd_congrOn (fun y hy => rfl) (fun y hy => ?_) _))
    · have k1 := qc y hy
      have k2 := loc_inverse (o := op p e l M c) hz (N24_1Fin.f_mem_D (o := (op p e l M c).toOpening) hz (hF.sym.up _ (b1 (mem_ball_zero_iff.2 k1.2.2)) k1.2.1))
      exact ((hF.mem_ov k1.1 k1.2.1).2.symm.trans k2.symm)
    · have k1 := qc y hy
      show _ = -chi p.K * thw (op p e l M c) ((op p e l M c).f _)
      rw [thw_eq hF k1.1 k1.2.1]
    · have k1 := qc y hy
      show p.circular.strength p.K * ω ((op p e l M c).f _) - p.b * Real.log ‖(op p e l M c).f _‖ = _
      rw [ang_eq hF w1 w2 w3 k1.2.1 k1.2.2, ← exp_el_f hF (b1 (mem_ball_zero_iff.2 k1.2.2)), Complex.norm_exp, Real.log_exp]
  -- the arguments on the half-plane
  have cz : ContinuousOn (zt d.x) {y | 0 < y.im} := fun y hy => (zt_diff hy).continuousAt.continuousWithinAt
  have ca : ContinuousOn (fun y => a (zt d.x y)) (points V) := h.la.1.comp (cz.mono hV) fun y hy => mem_ball_zero_iff.2 (qc y hy).2.2
  have cb : ContinuousOn (fun y => b (zt d.x y)) (points V) := h.lb.1.comp (cz.mono hV) fun y hy => mem_ball_zero_iff.2 (qc y hy).2.2
  have cl : ContinuousOn (fun y => el e l n (zt d.x y)) {y | 0 < y.im} := hs.diff.continuousOn.comp cz fun y hy => b1 (mem_ball_zero_iff.2 (qH y hy).2.2)
  have cp : ContinuousOn (fun y => (pl e l n (zt d.x y)).im) (points V) := fun y hy => by
    have h2 : ContinuousAt (Qm (ze e) l n) (zt d.x y) := (hF.sym.hasDerivAt (b1 (mem_ball_zero_iff.2 (qc y hy).2.2))).continuousAt
    have h3 := ContinuousAt.comp (contAt_poleLog hF.tie.geo (hF.im_nonneg (qc y hy).1)) h2
    exact (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp h3 (zt_diff (hV y hy)).continuousAt)).continuousWithinAt
  have cx : ContinuousOn (fun y : ℂ => (y + d.x).arg) (points V) := fun y hy =>
    (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inr (by have := hV y hy; simp; exact this.ne'))) (by fun_prop)).continuousWithinAt
  have hup : ∀ y : ℂ, 0 < y.im → 0 < (-Complex.I / el e l n (zt d.x y)).im := fun y hy => by
    have h4 := hs.up _ (b1 (mem_ball_zero_iff.2 (qH y hy).2.2)) (qH y hy).2.1
    have h6 : el e l n (zt d.x y) ≠ 0 := fun e => by rw [e] at h4; simp at h4
    rw [Complex.div_im]; simp
    exact div_pos (neg_pos.2 h4) (Complex.normSq_pos.2 h6)
  have cf : ContinuousOn (fun y => (-Complex.I / el e l n (zt d.x y)).arg) {y | 0 < y.im} := fun y hy =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (Or.inr (hup y hy).ne'))
      ((continuousOn_const.div cl fun y hy => hs.ne_zero (mem_ball_zero_iff.2 (qH y hy).2.2) (zt_ne (le_of_lt hy))) y hy)
  have cA := (hs.fc_lift d.x hA hA1).1
  set γ : ℂ → ℝ := fun y => period (dual p.K)/2 - chi (dual p.K)*(π/2 - 2 * (-Complex.I / el e l n (zt d.x y)).arg + (el e l n (zt d.x y)).im + A (zt d.x y, zt d.x y)) -
      p.circular.strength p.K * (el e l n (zt d.x y)).im + p.b * (el e l n (zt d.x y)).re with hγ
  have cγ : ContinuousOn γ {y | 0 < y.im} :=
    ((continuousOn_const.sub (continuousOn_const.mul (((continuousOn_const.sub (cf.const_mul 2)).add (Complex.continuous_im.comp_continuousOn cl)).add cA))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cl))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cl))
  -- the two sides
  have hL := slit_read h.chd.e p.K g n
  have hR : restrictField V (passageField p x (fc (el e l n) d.x) fun y => A (zt d.x y, zt d.x y)) =
      pullAdd V (fun y => zz p e l M c n d.x y) γ (-x.2) := by
    have k0 : passageField p x (fc (el e l n) d.x) (fun y => A (zt d.x y, zt d.x y)) = pullAdd hWin (fun y => zz p e l M c n d.x y) γ (-x.2) := by
      refine N14_1.pullAdd_congrOn (fun y hy => ?_) (fun y hy => ?_) _
      · have hy' : 0 < y.im := by rw [ptsH] at hy; exact hy
        show value (coneProjection (Lc (el e l n) _)) = _
        rw [Slt.cone]
        exact exp_el_f hF (b1 (mem_ball_zero_iff.2 (qH y hy').2.2))
      · have hy' : 0 < y.im := by rw [ptsH] at hy; exact hy
        have k1 : coverTurn (-Complex.I / el e l n (zt d.x y)) = el e l n (zt d.x y) := by
          have := hs.ne_zero (mem_ball_zero_iff.2 (qH y hy').2.2) (zt_ne (x := d.x) hy'.le)
          unfold coverTurn; field_simp
        simp only [hs.fc_loc d.x hy', k1, hγ]
    have zmH : MapsTo (fun y => zz p e l M c n d.x y) (points hWin) (points dWin) := fun y hy => by
      have hy' : 0 < y.im := by rw [ptsH] at hy; exact hy
      exact hWle (hF.mem_ov (qH y hy').1 (qH y hy').2.1).1
    have k2 := N4_6FieldCompose.pullAdd_comp (V := hWin) (W := V) (g := fun z => z) (a := γ) (b := fun _ => (0 : ℝ))
      zdH ziH zmH (by rw [ptsH]; exact cγ) differentiableOn_id (injOn_id _) hle continuousOn_const (-x.2)
    rw [← N27_3Fin.pullAdd_self hle, k0]
    refine k2.trans (N14_1.pullAdd_congrOn (fun y _ => rfl) (fun y _ => ?_) _)
    show γ y + 0 = γ y
    rw [add_zero]
  have hχ : chi (dual p.K) = -chi p.K := chi_dual' (by have : 4 < p.K := hF.good.1; linarith)
  rw [hL, hR]
  have fd : DifferentiableOn ℂ (sE ∘ zt d.x) (points V) := sym_sE.diff.comp qd fun y hy => mem_ball_zero_iff.2 (qc y hy).2.2
  have fi : InjOn (sE ∘ zt d.x) (points V) := sym_sE.inj.comp qi fun y hy => mem_ball_zero_iff.2 (qc y hy).2.2
  have fm : MapsTo (sE ∘ zt d.x) (points V) (points hWin) := fun y hy => hH _ (sym_sE.up _ (mem_ball_zero_iff.2 (qc y hy).2.2) (qc y hy).2.1)
  have Qd : DifferentiableOn ℂ (Qm (ze e) l n ∘ zt d.x) (points V) := hF.sym.diff.comp qd fun y hy => b1 (mem_ball_zero_iff.2 (qc y hy).2.2)
  have Qi : InjOn (Qm (ze e) l n ∘ zt d.x) (points V) := hF.sym.inj.comp qi fun y hy => b1 (mem_ball_zero_iff.2 (qc y hy).2.2)
  have Qm' : MapsTo (Qm (ze e) l n ∘ zt d.x) (points V) (points hWin) := fun y hy => hH _ (hF.sym.up _ (b1 (mem_ball_zero_iff.2 (qc y hy).2.2)) (qc y hy).2.1)
  have cβ : ContinuousOn (fun y : ℂ => chi (dual p.K) * (2 * (y + d.x).arg - π)) (points V) := continuousOn_const.mul ((cx.const_mul 2).sub continuousOn_const)
  have cκ : ContinuousOn (fun y : ℂ => chi p.K * (a (zt d.x y) - b (zt d.x y)) + chi (dual p.K) * (2 * (y + d.x).arg - π)) (points V) :=
    (continuousOn_const.mul (ca.sub cb)).add cβ
  have s1 := pa_neg fd fi fm (b := fun y => -chi p.K * b (zt d.x y)) (b' := fun y : ℂ => chi (dual p.K) * (2 * (y + d.x).arg - π)) (continuousOn_const.mul cb) cβ
    Qd Qi Qm' (c := fun y => -chi p.K * a (zt d.x y)) (c' := fun y : ℂ => chi p.K * (a (zt d.x y) - b (zt d.x y)) + chi (dual p.K) * (2 * (y + d.x).arg - π))
    (continuousOn_const.mul ca) cκ e1.symm fun y _ => by ring
  have s2 := pa_neg Qd Qi Qm' (continuousOn_const.mul (continuousOn_const.add (cp.const_mul 2))) cκ zd zi (zm.mono_right hWle)
    (c' := γ) ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (cl.mono hV))).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (cl.mono hV))))
    (cγ.mono hV) e2' fun y hy => by
      have k1 := qc y hy
      have k2 := turn_eq hF h.la h.la0 h.lb h.lb0 hA hA1 hA3 k1.2.1 k1.2.2
      rw [(zt_sE (hV y hy)).2] at k2
      show -chi p.K * (3 * π / 2 + 2 * (pl e l n (zt d.x y)).im) + (chi p.K * (a (zt d.x y) - b (zt d.x y)) + chi (dual p.K) * (2 * (y + d.x).arg - π)) =
        p.circular.strength p.K * (el e l n (zt d.x y)).im - p.b * (el e l n (zt d.x y)).re + γ y
      simp only [hγ, k2, hχ, period]
      ring
  exact s1.trans s2

end IGBlueprint.Lib.N72_5Fin
