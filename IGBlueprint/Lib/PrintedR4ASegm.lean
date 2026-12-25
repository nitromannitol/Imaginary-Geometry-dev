import IGBlueprint.Lib.PrintedR4ASegmDisc
import IGBlueprint.Lib.PrintedR4ASegmSide

/-!
# The continued line is a segment of ordinary lines

In a rational disc off the singular point, for each branch of the logarithm, the continued line is near each of its
times a segment of the lines of the ordinary field of that branch. The premise is that lines of dyadic points merge
into a line near each of its points (`IGBlueprint.Lib.RingStrands.LocalJoin`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N25_1Fin (Rg)

namespace IGBlueprint.PrintedIV.R4A

/-- **The segment half.** If `G` gives the lines of every coupling up to the exit from the disc and there is one
coupling, then almost surely the line off the singular point is, near each time at which it is in the disc with the
branch `j`, a segment of the lines `G` of the sheet field of that branch. -/
theorem segm_half (hJ : IGBlueprint.Lib.RingStrands.LocalJoin)
    (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z))
    (o : ℂ) (ρ ρ' ρ'' : ℝ) (hor : ratPoint o) (hq : ∃ q : ℚ, ρ = q) (h0 : 0 < ρ) (h1 : ρ < ρ') (h2 : ρ' < ρ'')
    (ho : ρ'' < ‖o‖) (hU : closedBall o ρ'' ⊆ points (around hWin z))
    (w : ℕ → ℂ) (G : ℕ → Fld (ballWin o ρ') → ℝ → ℂ)
    (hw : ∀ i, w i ∈ points (ballWin o ρ)) (hw' : dyadicSeeds (ballWin o ρ) ⊆ range w)
    (hC : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → Fld (ballWin o ρ'')) (γ : Ω → ℕ → Ray),
        SameField (.proper (ballWin o ρ'') 0) k P w (fun _ => θ) h γ)
    (hG : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld (ballWin o ρ'')) (γ : Ω → ℕ → Ray),
        SameField (.proper (ballWin o ρ'') 0) k P w (fun _ => θ) h γ →
        ∀ᵐ x ∂P, ∀ i, IGBlueprint.Lib.RingStrands.SameTo (G i (restrictField (ballWin o ρ') (h x)))
          (Ray.atPoint (ballWin o ρ'') (w i) (γ x i)) (points (ballWin o ρ))) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ g ∂moved.law,
      let a := offGraph moved (.flow k α β) u (θ * chi k) g
      ∀ (j : ℤ) (q : ℝ), 0 < q → a.pos q ∈ ball o ρ →
        a.u q = logBranch o (a.pos q) + (j : ℂ) * (2 * Real.pi * Complex.I) →
        IGBlueprint.Lib.RingStrands.Segm (ballWin o ρ) w
          (fun i => G i ((branchSheet o j).field (ballWin o ρ') (Seed.flow k α β) g)) a.pos q := by
  intro moved
  obtain ⟨hPG, ⟨F, hF⟩, -⟩ := graph28_3 Lib.N27_5Closed.n27_5 Lib.N28_2Proof.n28_2 hk
  have hpts : ∀ (c : ℂ) (r : ℝ), points (ballWin c r) = ball c r := fun c r => Lib.N25_2.points_ballWin c r
  have hside := segm_side k α β θ z hk hα hz b hb o ρ ρ' ρ'' h0 h1 h2 ho hU w G hPG hC hG
  have htravel := fun e : (ℚ × ℚ × ℚ) × (ℚ × ℚ) × ℤ =>
    segm_disc hJ k α β θ z hk hα hz b hb o ρ ρ' ρ'' h0 h1 h2 ho hU w G hPG hF hside
      ⟨e.1.1 + e.1.2.1 * Complex.I, e.1.2.2⟩ (e.2.1.1 + e.2.1.2 * Complex.I) e.2.2
  -- the assembly
  have hall := ae_all_iff.2 htravel
  filter_upwards [hall, (offGraph_moved k α β θ z u hk hα hz b hb hu).2] with g hg hoff
  intro a j q hq0 hqball hau
  have hcont := hoff.1
  obtain ⟨⟨hac, -, -, harc, -⟩, -, h3c⟩ := hcont
  obtain ⟨d, l, zz, hal, hzr, hzz, hl0, hlov, s, r, i1, i2, hs0, hsq, hqr, hm, hi0, hij, hj1, hpiece⟩ := h3c q hq0
  change ∀ m ∈ Icc s r, a.pos m ∈ points d.inside ∧ l.log (a.pos m) = a.u m at hm
  have hal' := hal
  obtain ⟨hr0, ⟨dx, dy, hdz⟩, ⟨dr, hdr⟩, hcl⟩ := hal'
  obtain ⟨zx, zy, hzq⟩ := hzr
  have h3r : 0 < 3 * d.r := by positivity
  have h3n : 3 * d.r < ‖d.z‖ := by
    by_contra hle
    push Not at hle
    rw [show points d.outer = ball d.z (3 * d.r) from hpts _ _, closure_ball d.z h3r.ne'] at hcl
    exact (hcl (show (0 : ℂ) ∈ closedBall d.z (3 * d.r) by rw [mem_closedBall, dist_zero_left]; exact hle)).2 rfl
  have hcoll : points d.collar = ball d.z (2 * d.r) := hpts _ _
  have h2n : ∀ y ∈ ball d.z (2 * d.r), ‖y - d.z‖ ≤ 3 * d.r := fun y hy =>
    (mem_ball_iff_norm.1 hy).le.trans (by linarith)
  have hbr : ∀ (c : ℂ) (R : ℝ), R < ‖c‖ → ∀ y, ‖y - c‖ ≤ R → ContinuousAt (logBranch c) y := by
    intro c R hR y hy
    exact ((differentiableAt_const _).add ((differentiableAt_id.div_const c).clog (branch_slit hR hy))).continuousAt
  have hex1 : ∀ (c : ℂ) (R : ℝ), R < ‖c‖ → ∀ (m : ℤ) y, ‖y - c‖ ≤ R →
      Complex.exp ((branchSheet c m).log y) = y := by
    intro c R hR m y hy
    show Complex.exp (logBranch c y + (m : ℂ) * (2 * π * Complex.I)) = y
    rw [Complex.exp_add, exp_logBranch hR hy, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- the logarithm of the travel disc is a branch
  have hz0 : d.z ∈ ball d.z (2 * d.r) := mem_ball_self (by positivity)
  obtain ⟨m, hmm⟩ := log_diff (S := ball d.z (2 * d.r)) (convex_ball _ _).isPreconnected
    (f := l.log) (g := logBranch d.z) (by rw [← hcoll]; exact hlov.1.continuousOn)
    (fun y hy => (hbr d.z _ h3n y (h2n y hy)).continuousWithinAt)
    (fun y hy => by
      rw [hlov.2 y (by rw [hcoll]; exact hy), exp_logBranch h3n (h2n y hy), hl0, sub_zero]) hz0
  have hlcong : ∀ y ∈ points d.collar, l.log y = (branchSheet d.z m).log y := fun y hy =>
    hmm y (by rwa [hcoll] at hy)
  have hread : d.read (Seed.flow k α β) zz (θ * chi k) l g =
      d.read (Seed.flow k α β) zz (θ * chi k) (branchSheet d.z m) g := by
    unfold TravelDisk.read
    rw [field_congr hlcong (Seed.flow k α β) g]
  have hzz' : zz = (zx : ℂ) + zy * Complex.I := hzq
  have hdd : (⟨(dx : ℂ) + dy * Complex.I, (dr : ℝ)⟩ : TravelDisk) = d := by
    rw [← hdz, ← hdr]
  have hgd := hg ((dx, dy, dr), (zx, zy), m)
  simp only [hdd, ← hzz'] at hgd
  rw [← hdz] at hgd
  obtain ⟨gs, hR, hn, hmesh, hloc, hiv⟩ := hgd hal hzz
  -- a small disc about the point
  have hqm := hm q ⟨hsq.le, hqr.le⟩
  have hqin : a.pos q ∈ ball d.z d.r := by
    have := hqm.1
    rwa [show points d.inside = ball d.z d.r from hpts _ _] at this
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_ball) (a.pos q)
    (show a.pos q ∈ ball o ρ ∩ ball d.z d.r from ⟨hqball, hqin⟩)
  obtain ⟨sq, hsq1, hsq2⟩ := exists_rat_btwn (show δ / 16 < δ / 8 by linarith)
  have hsq0 : (0 : ℝ) < sq := lt_trans (by positivity) hsq1
  obtain ⟨ox, hox1, hox2⟩ := exists_rat_btwn (show (a.pos q).re - sq / 4 < (a.pos q).re + sq / 4 by linarith)
  obtain ⟨oy, hoy1, hoy2⟩ := exists_rat_btwn (show (a.pos q).im - sq / 4 < (a.pos q).im + sq / 4 by linarith)
  set o' : ℂ := (ox : ℂ) + oy * Complex.I with ho'
  have hoa : dist (a.pos q) o' < sq / 2 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have e1 : (a.pos q - o').re = (a.pos q).re - ox := by simp [ho']
    have e2 : (a.pos q - o').im = (a.pos q).im - oy := by simp [ho']
    have a1 : |(a.pos q).re - ox| < sq / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    have a2 : |(a.pos q).im - oy| < sq / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [e1, e2]; linarith
  have h6 : closedBall o' (6 * sq) ⊆ ball o ρ ∩ ball d.z d.r := by
    refine Subset.trans (fun y hy => ?_) hδs
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have := dist_triangle y o' (a.pos q)
    rw [dist_comm o'] at this
    linarith
  have hgood : IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' sq := by
    refine ⟨⟨ox, oy, rfl⟩, ⟨sq, rfl⟩, hsq0, ?_⟩
    unfold insideCompactly
    rw [hpts, hpts, closure_ball o' (show (6 : ℝ) * sq ≠ 0 by positivity)]
    exact ⟨isCompact_closedBall _ _, h6.trans inter_subset_left⟩
  have hqo : a.pos q ∈ ball o' sq := by rw [mem_ball]; linarith
  have h6in : ball o' (6 * sq) ⊆ ball o ρ ∩ ball d.z d.r := ball_subset_closedBall.trans h6
  have h65 : ball o' (5 * (sq : ℝ)) ⊆ ball o' (6 * sq) := ball_subset_ball (by linarith)
  have hρo : ∀ y ∈ ball o' (6 * (sq : ℝ)), ‖y - o‖ ≤ ρ'' := fun y hy =>
    (mem_ball_iff_norm.1 (h6in hy).1).le.trans (h1.trans h2).le
  have hdn : ∀ y ∈ ball o' (6 * (sq : ℝ)), ‖y - d.z‖ ≤ 3 * d.r := fun y hy =>
    (mem_ball_iff_norm.1 (h6in hy).2).le.trans (by linarith)
  have hqo6 : a.pos q ∈ ball o' (6 * (sq : ℝ)) := ball_subset_ball (by linarith) hqo
  obtain ⟨n0, hn0⟩ := log_diff (S := ball o' (6 * sq)) (convex_ball _ _).isPreconnected
    (f := (branchSheet d.z m).log) (g := (branchSheet o j).log)
    (fun y hy => ((hbr d.z _ h3n y (hdn y hy)).add continuousAt_const).continuousWithinAt)
    (fun y hy => ((hbr o _ ho y (hρo y hy)).add continuousAt_const).continuousWithinAt)
    (fun y hy => by rw [hex1 d.z _ h3n m y (hdn y hy), hex1 o _ ho j y (hρo y hy)]) hqo6
  have heq0 : (branchSheet d.z m).log (a.pos q) = (branchSheet o j).log (a.pos q) := by
    rw [← hlcong (a.pos q) (by
      rw [hcoll]; exact ball_subset_ball (by linarith) hqin), hqm.2, hau]
    rfl
  have hn00 : (n0 : ℂ) * (2 * π * Complex.I) = 0 := by
    have := hn0 _ hqo6
    rw [heq0] at this
    exact left_eq_add.1 this
  have hlog : ∀ y ∈ ball o' (5 * (sq : ℝ)), (branchSheet d.z m).log y = (branchSheet o j).log y := by
    intro y hy
    rw [hn0 y (h65 hy), hn00, add_zero]
  have hsame : ∀ i, w i ∈ ball o' (4 * (sq : ℝ)) →
      IGBlueprint.Lib.RingStrands.SameTo (G i ((branchSheet o j).field (ballWin o ρ') (Seed.flow k α β) g))
        (fun t => ln F θ (w i) gs t) (ball o' (4 * sq)) := by
    intro i hi
    exact hiv (ox, oy, sq) j hgood (by
      rw [show points d.inside = ball d.z d.r from hpts _ _]
      exact h6in.trans inter_subset_right) hlog i hi
  -- the continued line follows the line of `zz`
  have hgeo := (hn.full.can.2 ((ray F θ zz gs).exitTime (around d.inside zz))).1
  have hrc : d.read (Seed.flow k α β) zz (θ * chi k) l g =
      (Curve.ofRaw (Lib.N26_1Fin.raw hgeo)).map (translate zz) := by
    rw [hread, hR, ← Lib.N26_1Fin.prefix_eq_raw hgeo]
    rfl
  have hac' : Continuous a.pos := Complex.continuous_exp.comp hac
  obtain ⟨τ, hτ⟩ := fol_of_part (A := a.pos) (L := fun t => ln F θ zz gs t) (z' := zz)
    (T := (ray F θ zz gs).exitTime (around d.inside zz)) (rC := Lib.N26_1Fin.raw hgeo)
    (fun v hv => by
      rw [Lib.N26_1Fin.raw_pos hgeo hv]
      show _ = pt ((ray F θ zz gs).η _ + zz - zz)
      rw [add_sub_cancel_right])
    (Lib.N26_1Fin.raw_zero hgeo (le_refl _))
    (hn.cont.add continuous_const)
    (fun t => by
      obtain ⟨d0, hd0, -, hi⟩ := Lib.N34_4.locArc_ray hn zz t
      exact ⟨d0, hd0, hi⟩)
    hac'
    (fun t ht => by
      obtain ⟨d0, hd0, -, hi⟩ := locArc_of (harc t ht)
      exact ⟨d0, hd0, hi⟩)
    hs0 (hsq.trans hqr) hi0 hij hj1 (hpiece.trans (by rw [hrc]))
  exact segm_det (L := fun v t => ln F θ v gs t) (z' := zz) hw' hsq hqr hτ hac' hloc
    (fun l' p hp => by
      have hg0 := ((hmesh l' p hp).full.can.2 0).1.1
      have := hg0.add_const p
      rwa [zero_add] at this)
    hgood hqo hsame

end IGBlueprint.PrintedIV.R4A
