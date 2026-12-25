import IGBlueprint.Lib.PrintedR4ASegmRead

/-!
# One travel disc
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N25_1Fin (Rg)

namespace IGBlueprint.PrintedIV.R4A

/-- **One travel disc.** For almost every field of the half-plane there is a plane field whose lines give the
reading of the travel disc and, in every small disc, the lines `G` of the sheet field. -/
lemma segm_disc (hJ : IGBlueprint.Lib.RingStrands.LocalJoin) (k α β θ : ℝ) (z : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid)
    (o : ℂ) (ρ ρ' ρ'' : ℝ) (h0 : 0 < ρ) (h1 : ρ < ρ') (h2 : ρ' < ρ'')
    (ho : ρ'' < ‖o‖) (hU : closedBall o ρ'' ⊆ points (around hWin z))
    (w : ℕ → ℂ) (G : ℕ → Fld (ballWin o ρ') → ℝ → ℂ)
    (hPG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    (hside : let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
      ∀ᵐ g ∂moved.law, ∀ j : ℤ, ∃ (f0 : Fld (ballWin o ρ'')) (g0 : ℕ → Ray),
      restrictField (ballWin o ρ') f0 = (branchSheet o j).field (ballWin o ρ') (Seed.flow k α β) g ∧
      (∀ i, IGBlueprint.Lib.RingStrands.SameTo (G i (restrictField (ballWin o ρ') f0))
        (Ray.atPoint (ballWin o ρ'') (w i) (g0 i)) (points (ballWin o ρ))) ∧
      ∀ (e : ℚ × ℚ × ℚ) (i : ℕ), let o' : ℂ := e.1 + e.2.1 * Complex.I
        let s' : ℝ := e.2.2
        IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s' → w i ∈ ball o' (4 * s') →
        Rg (sd k) (around (ballWin o ρ'') (w i)) (g0 i) ∧
        lg hk hPG (around (ballWin o' (4 * s')) (w i)) (around (ballWin o' (5 * s')) (w i))
          (reduceField (sd k).r (moveField (around (ballWin o' (5 * s')) (w i)) (w i) (θ * (sd k).σ)
            (restrictField (ballWin o' (5 * s')) f0))) =
          (Ray.stop (around (ballWin o ρ'') (w i)) (around (ballWin o' (4 * s')) (w i)) (g0 i)).exitPath
            (around (ballWin o' (4 * s')) (w i)))
    (d : TravelDisk) (zz : ℂ) (m : ℤ) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ g ∂moved.law, d.allowed (around hWin z) → zz ∈ points d.inside → ∃ gs : PlaneField,
        d.read (Seed.flow k α β) zz (θ * chi k) (branchSheet d.z m) g =
          ((ray F θ zz gs).exitPath (around d.inside zz)).map (translate zz) ∧
        Nice (ray F θ zz gs) ∧ (∀ l : ℕ, ∀ p ∈ mesh l, Nice (ray F θ p gs)) ∧
        IGBlueprint.Lib.RingStrands.LocAt (fun v => ln F θ v gs) zz ∧
        ∀ (e' : ℚ × ℚ × ℚ) (j : ℤ), let o' : ℂ := e'.1 + e'.2.1 * Complex.I
          let s' : ℝ := e'.2.2
          IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s' → ball o' (6 * s') ⊆ points d.inside →
          (∀ x ∈ ball o' (5 * s'), (branchSheet d.z m).log x = (branchSheet o j).log x) →
          ∀ i, w i ∈ ball o' (4 * s') →
            IGBlueprint.Lib.RingStrands.SameTo (G i ((branchSheet o j).field (ballWin o ρ') (Seed.flow k α β) g))
              (fun t => ln F θ (w i) gs t) (ball o' (4 * s')) := by
  intro moved
  have hr := N21_2.seed_r_pos (good hk)
  have hpts : ∀ (c : ℂ) (r : ℝ), points (ballWin c r) = ball c r := fun c r => Lib.N25_2.points_ballWin c r
  have hinB : ∀ (c : ℂ) {s t : ℝ}, s < t → 0 < s → insideCompactly (ballWin c s) (ballWin c t) := by
    intro c s t hst hs
    unfold insideCompactly
    rw [hpts, hpts, closure_ball c hs.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball hst⟩
  have hconn : ∀ (c : ℂ) {s : ℝ}, 0 < s → IsConnected (points (ballWin c s)) := fun c s hs =>
    (Lib.N79_1Clo.ball_facts c hs).2.1
  have h0' : 0 < ρ' := h0.trans h1
  have h0'' : 0 < ρ'' := h0'.trans h2
  obtain ⟨hG'', hc'', ht''⟩ := Lib.N79_1Clo.ball_facts o h0''
  have hρ'U : insideCompactly (ballWin o ρ'') (around hWin z) := by
    unfold insideCompactly
    rw [hpts, closure_ball o h0''.ne']
    exact ⟨isCompact_closedBall _ _, hU⟩
  have h00 : ∀ {s : ℝ}, 0 < s → s ≤ ρ'' → (0 : ℂ) ∉ closure (points (ballWin o s)) := by
    intro s hs hs'
    rw [hpts, closure_ball o hs.ne']
    intro h
    rw [mem_closedBall, dist_zero_left] at h
    linarith
  by_cases hal : d.allowed (around hWin z)
  swap
  · exact ae_of_all _ fun _ h => absurd h hal
  by_cases hzz : zz ∈ points d.inside
  swap
  · exact ae_of_all _ fun _ _ h => absurd h hzz
  have hdisc : ∀ (o' : ℂ) (s' : ℝ), IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s' →
      closedBall o' (6 * s') ⊆ ball o ρ := by
    intro o' s' hg
    have h6 := hg.2.2.2.2
    rw [hpts, hpts, closure_ball o' (by have := hg.2.2.1; positivity)] at h6
    exact h6
  obtain ⟨hr0, -, -, hcl⟩ := hal
  have hzd : points d.inside = ball d.z d.r := hpts _ _
  have h2r : 0 < 2 * d.r := by positivity
  have h3r : 0 < 3 * d.r := by positivity
  have hcl' : closedBall d.z (3 * d.r) ⊆ points (around hWin z) \ {0} := by
    rw [← closure_ball d.z h3r.ne', ← hpts]; exact hcl
  have h3n : 3 * d.r < ‖d.z‖ := by
    by_contra hle
    push Not at hle
    exact (hcl' (show (0 : ℂ) ∈ closedBall d.z (3 * d.r) by
      rw [mem_closedBall, dist_zero_left]; exact hle)).2 rfl
  have hIC : insideCompactly d.inside d.collar := hinB d.z (by linarith) hr0
  have hCO : insideCompactly d.collar d.outer := hinB d.z (by linarith) h2r
  have hOU : insideCompactly d.outer (around hWin z) := by
    refine ⟨?_, hcl.trans sdiff_subset⟩
    show IsCompact (closure (points (ballWin d.z (3 * d.r))))
    rw [hpts, closure_ball d.z h3r.ne']
    exact isCompact_closedBall _ _
  have hcconn : IsConnected (points d.collar) := hconn d.z h2r
  obtain ⟨hGo, hco, hto⟩ := Lib.N79_1Clo.ball_facts d.z h3r
  have hCOle : d.collar ≤ d.outer := subset_closure.trans hCO.2
  have hCne : (points d.collar).Nonempty := hcconn.nonempty
  have hzc : zz ∈ points d.collar := hIC.2 (subset_closure hzz)
  have hlov : (branchSheet d.z m).«over» d.outer := by
    have hb' : ∀ x ∈ points d.outer, ‖x - d.z‖ ≤ 3 * d.r := fun x hx => by
      rw [show points d.outer = ball d.z (3 * d.r) from hpts _ _] at hx
      exact mem_ball_iff_norm.1 hx |>.le
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h3 := branch_slit h3n (hb' x hx)
      exact ((differentiableAt_const _).add ((differentiableAt_id.div_const d.z).clog h3)
        |>.add_const _).differentiableWithinAt
    · show Complex.exp (logBranch d.z x + (m : ℂ) * (2 * π * Complex.I)) = x - 0
      rw [Complex.exp_add, exp_logBranch h3n (hb' x hx), Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_zero]
  have hlovC : (branchSheet d.z m).«over» d.collar := ⟨hlov.1.mono hCOle, fun x hx => hlov.2 x (hCOle hx)⟩
  have hread := segm_reader k θ hk hPG hF d zz hr0 hzz
  set Gd := d.graph k zz with hGd
  set Qp : Set PlaneField := {gs | Nice (ray F θ zz gs) ∧ (∀ l : ℕ, ∀ p ∈ mesh l, Nice (ray F θ p gs)) ∧
    IGBlueprint.Lib.RingStrands.LocAt (fun v => ln F θ v gs) zz ∧ (∀ i, Nice (ray F θ (w i) gs)) ∧
    Gd (reduceField (sd k).r (moveField (around d.collar zz) zz (θ * (sd k).σ) (restrictField d.collar gs))) =
      (ray F θ zz gs).exitPath (around d.inside zz) ∧
    ∀ (e' : ℚ × ℚ × ℚ) (i : ℕ), let o' : ℂ := e'.1 + e'.2.1 * Complex.I
      let s' : ℝ := e'.2.2
      IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s' → w i ∈ ball o' (4 * s') →
      lg hk hPG (around (ballWin o' (4 * s')) (w i)) (around (ballWin o' (5 * s')) (w i))
        (reduceField (sd k).r (moveField (around (ballWin o' (5 * s')) (w i)) (w i) (θ * (sd k).σ)
          (restrictField (ballWin o' (5 * s')) gs))) =
        (ray F θ (w i) gs).exitPath (around (ballWin o' (4 * s')) (w i))} with hQp
  have hQpae : ∀ᵐ gs ∂plaw (sd k), gs ∈ Qp := by
    have hmesh : ∀ᵐ gs ∂plaw (sd k), ∀ l : ℕ, ∀ p ∈ mesh l, Nice (ray F θ p gs) := by
      refine ae_all_iff.2 fun l => ?_
      have hc : (mesh l).Countable := by
        refine (countable_range fun a : ℤ × ℤ => ((a.1 : ℂ) + a.2 * Complex.I) / 2 ^ l).mono ?_
        rintro p ⟨a1, a2, hp⟩
        exact ⟨(a1, a2), hp.symm⟩
      exact (ae_ball_iff hc).2 fun p _ => ae_ray hk hF θ p
    have hlg : ∀ᵐ gs ∂plaw (sd k), ∀ (e' : ℚ × ℚ × ℚ) (i : ℕ), let o' : ℂ := e'.1 + e'.2.1 * Complex.I
        let s' : ℝ := e'.2.2
        IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s' → w i ∈ ball o' (4 * s') →
        lg hk hPG (around (ballWin o' (4 * s')) (w i)) (around (ballWin o' (5 * s')) (w i))
          (reduceField (sd k).r (moveField (around (ballWin o' (5 * s')) (w i)) (w i) (θ * (sd k).σ)
            (restrictField (ballWin o' (5 * s')) gs))) =
          (ray F θ (w i) gs).exitPath (around (ballWin o' (4 * s')) (w i)) := by
      refine ae_all_iff.2 fun e' => ae_all_iff.2 fun i => ?_
      set o' : ℂ := e'.1 + e'.2.1 * Complex.I with ho'
      set s' : ℝ := (e'.2.2 : ℝ) with hs'
      by_cases hg : IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s'
      swap
      · exact ae_of_all _ fun _ h => absurd h hg
      by_cases hi : w i ∈ ball o' (4 * s')
      swap
      · exact ae_of_all _ fun _ _ h => absurd h hi
      have hs0 := hg.2.2.1
      have hP' : Pr (around (ballWin o' (4 * s')) (w i)) (around (ballWin o' (5 * s')) (w i)) :=
        Win.windows_around (by rw [hpts]; exact hi) (hconn o' (by positivity)) (hconn o' (by positivity))
          (hinB o' (by linarith) (by positivity))
          (by rw [hpts, closure_ball o' (show (5 : ℝ) * s' ≠ 0 by positivity)]
              exact isCompact_closedBall _ _)
      exact (Win.ae_plane_window hk hPG hF θ hP').mono fun _ a _ _ => a
    filter_upwards [ae_ray hk hF θ zz, hmesh, hJ hk hF θ zz, hread, hlg,
      ae_all_iff.2 fun i => ae_ray hk hF θ (w i)] with gs a1 a2 a3 a4 a6 a7
    exact ⟨a1, a2, a3, a7, a4, a6⟩
  let Gz : Gauge := .turns (sd k).r
  have hGp : Gz.plane := hr
  have hpin : Measurable (Gz.pin : Fld d.collar → Fld d.collar) := Lib.N25_2Pin.measurable_pin hCne hGp
  have hLp : Measurable (Gz.localize d.collar : PlaneField → Fld d.collar) :=
    hpin.comp (Lib.N2_3R.measurable_restrictField le_top)
  have := isProb_plaw (good hk)
  have i2 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have i3 : StandardBorelSpace (Fld d.collar) := LQGMetric.standardBorelSpace_distOn _
  have h4 := exists_loc_lift hLp hQpae
  have hac := sheet_field_ac k α β z hk hα hz b hb d.collar d.outer hcconn hco hCO hOU
    (fun h => (hcl h).2 rfl) (branchSheet d.z m) rfl hlov
  have h7 : (plaw (sd k)).map (Gz.localize d.collar) = Gz.planeLaw d.collar := by
    unfold plaw
    rw [Lib.N28_3.plane_background_law (good hk), Measure.map_map hLp (N21_2.measurable_rep hr)]
    rfl
  have hfm : Measurable fun g : Fld moved.U =>
      (branchSheet d.z m).field d.collar (Seed.flow k α β) g := by
    have hle : d.collar ≤ moved.U :=
      subset_closure.trans (hCO.2.trans (subset_closure.trans (hcl.trans sdiff_subset)))
    exact (Lib.N25_2.measurable_add_fld _).comp (Lib.N2_3R.measurable_restrictField hle)
  have h8 : moved.law.map (fun g => Gz.pin ((branchSheet d.z m).field d.collar (Seed.flow k α β) g)) ≪
      (plaw (sd k)).map (Gz.localize d.collar) := by
    have h9 := hac.map hpin
    rw [Measure.map_map hpin hfm] at h9
    have hlaw3 : (Background.proper d.outer (0 : ℂ → ℝ)).law = gffLaw d.outer 0 := ite_eq_right hto
    rw [hlaw3] at h9
    have h12 : Measure.map Gz.pin (Measure.map (restrictField d.collar) (gffLaw d.outer 0))
        = (gffLaw d.outer 0).map (Gz.localize d.collar) :=
      Measure.map_map hpin (Lib.N2_3R.measurable_restrictField hCOle)
    have h13 : moved.law.map (fun g => Gz.pin ((branchSheet d.z m).field d.collar (Seed.flow k α β) g)) ≪
        Measure.map Gz.pin (Measure.map (restrictField d.collar) (gffLaw d.outer 0)) := h9
    rw [h12] at h13
    refine h13.trans ?_
    rw [h7]
    exact (Lib.N25_2.clause_one (g := Gz) hGp hGo (fun _ _ => InnerProductSpace.harmonicAt_const 0) hCO).1
  have h11 := ae_of_ae_map (hpin.comp hfm).aemeasurable (h8.ae_le h4)
  have hside' : ∀ᵐ g ∂moved.law, _ := hside
  refine (h11.and hside').mono fun g ⟨⟨gs, hgs, hpinEq⟩, hsd⟩ _ _ => ?_
  obtain ⟨a1, a2, a3, a7, a4, a5⟩ := hgs
  set f := (branchSheet d.z m).field d.collar (Seed.flow k α β) g with hf
  have hshift : ∃ n : ℤ, restrictField d.collar gs = shift f (n * (sd k).r) := by
    obtain ⟨n1, h1'⟩ := Lib.N25_1Fin.pin_congr hCne hr (restrictField d.collar gs)
    obtain ⟨n2, h2'⟩ := Lib.N25_1Fin.pin_congr hCne hr f
    have h3' : shift (restrictField d.collar gs) (n1 * (sd k).r) = shift f (n2 * (sd k).r) := by
      rw [← h1', ← h2']; exact hpinEq
    refine ⟨n2 - n1, Lib.N25_2.fld_ext fun φ => ?_⟩
    have h4' := congrArg (fun T : Fld d.collar => T φ) h3'
    simp only [Lib.N25_2Pin.shift_apply] at h4' ⊢
    push_cast
    linear_combination h4'
  obtain ⟨n, hn⟩ := hshift
  refine ⟨gs, ?_, a1, a2, a3, fun e' j => ?_⟩
  · have hmv : ∀ x ∈ points (around d.collar zz), x + zz ∈ points d.collar := around_maps
    have hrd : reduceField (sd k).r (moveField (around d.collar zz) zz (θ * chi k) f) =
        reduceField (sd k).r (moveField (around d.collar zz) zz (θ * (sd k).σ)
          (restrictField d.collar gs)) := by
      rw [hn, reduce_move_shift hmv]; rfl
    show (Gd (reduceField (sd k).r (moveField (around d.collar zz) zz (θ * chi k) f))).map (translate zz) = _
    rw [hrd, a4]
  intro o' s' hg hsub hlog i hi
  have hs0 := hg.2.2.1
  have hE4 : ball o' (4 * s') ⊆ ball o' (6 * s') := ball_subset_ball (by linarith)
  have hE5 : ball o' (5 * s') ⊆ ball o' (6 * s') := ball_subset_ball (by linarith)
  have h5ρ : ballWin o' (5 * s') ≤ ballWin o ρ' := by
    change points (ballWin o' (5 * s')) ⊆ points (ballWin o ρ')
    rw [hpts, hpts]
    exact hE5.trans (ball_subset_closedBall.trans ((hdisc o' s' hg).trans (ball_subset_ball h1.le)))
  have h5C : ballWin o' (5 * s') ≤ d.collar := by
    change points (ballWin o' (5 * s')) ⊆ points d.collar
    rw [hpts]
    exact (hE5.trans hsub).trans (subset_closure.trans hIC.2)
  obtain ⟨f0, g0, hxf, hxS, hxl⟩ := hsd j
  obtain ⟨hRg, hlgx⟩ := hxl e' i hg hi
  have hE4ρ : closure (ball o' (4 * s')) ⊆ ball o ρ := by
    rw [closure_ball o' (show (4 : ℝ) * s' ≠ 0 by positivity)]
    exact (closedBall_subset_closedBall (by linarith)).trans (hdisc o' s' hg)
  have hW4c : IsCompact (closure (points (ballWin o' (4 * s')))) := by
    rw [hpts, closure_ball o' (show (4 : ℝ) * s' ≠ 0 by positivity)]
    exact isCompact_closedBall _ _
  have hwW : w i ∈ points (ballWin o' (4 * s')) := by rw [hpts]; exact hi
  have hρ'ρ'' : ballWin o ρ' ≤ ballWin o ρ'' := subset_closure.trans (hinB o h2 h0').2
  have hov : (branchSheet o j).«over» (ballWin o ρ') := by
    have hb' : ∀ y ∈ points (ballWin o ρ'), ‖y - o‖ ≤ ρ'' := fun y hy => by
      rw [hpts] at hy; exact (mem_ball_iff_norm.1 hy).le.trans h2.le
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have h3 := branch_slit ho (hb' y hy)
      exact ((differentiableAt_const _).add ((differentiableAt_id.div_const o).clog h3)
        |>.add_const _).differentiableWithinAt
    · show Complex.exp (logBranch o y + (j : ℂ) * (2 * π * Complex.I)) = y - 0
      rw [Complex.exp_add, exp_logBranch ho (hb' y hy), Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_zero]
  have h5U : ballWin o' (5 * s') ≤ moved.U := h5ρ.trans (hρ'ρ''.trans (subset_closure.trans hρ'U.2))
  have h1' : restrictField (ballWin o' (5 * s')) f0 =
      (branchSheet o j).field (ballWin o' (5 * s')) (Seed.flow k α β) g := by
    rw [← Lib.N21_2.restrictField_trans h5ρ hρ'ρ'' f0, hxf]
    exact Lib.N27_5.restrict_sheet (branchSheet o j) (Seed.flow k α β) hov
      (hρ'ρ''.trans (subset_closure.trans hρ'U.2)) h5ρ g
  have h2' : restrictField (ballWin o' (5 * s')) f =
      (branchSheet o j).field (ballWin o' (5 * s')) (Seed.flow k α β) g := by
    rw [hf]
    exact (Lib.N27_5.restrict_sheet (branchSheet d.z m) (Seed.flow k α β) hlovC
      (hCO.2.trans (subset_closure.trans (hcl.trans sdiff_subset)) |> subset_closure.trans) h5C g).trans
      (field_congr (fun y hy => hlog y (by rw [hpts] at hy; exact hy)) _ _)
  have h3' : restrictField (ballWin o' (5 * s')) gs =
      shift (restrictField (ballWin o' (5 * s')) f0) (n * (sd k).r) := by
    rw [← Lib.N21_2.restrictField_trans h5C le_top gs, hn, restrict_shift f _ h5C, h2', h1']
  have h4' : reduceField (sd k).r (moveField (around (ballWin o' (5 * s')) (w i)) (w i) (θ * (sd k).σ)
        (restrictField (ballWin o' (5 * s')) gs)) =
      reduceField (sd k).r (moveField (around (ballWin o' (5 * s')) (w i)) (w i) (θ * (sd k).σ)
        (restrictField (ballWin o' (5 * s')) f0)) := by
    rw [h3']
    exact reduce_move_shift around_maps n _
  have hex : (Ray.stop (around (ballWin o ρ'') (w i)) (around (ballWin o' (4 * s')) (w i)) (g0 i)).exitPath
        (around (ballWin o' (4 * s')) (w i)) =
      (ray F θ (w i) gs).exitPath (around (ballWin o' (4 * s')) (w i)) := by
    rw [← hlgx, ← h4']
    exact a5 e' i hg hi
  have hn' := a7 i
  have hfol := Win.follows_of_match (U := ballWin o ρ'') (z := w i) hRg hn'
    (Lib.N25_1Fin.mem_around.2 (show (0 : ℂ) + w i ∈ points (ballWin o' (4 * s')) by
      rw [zero_add]; exact hwW))
    (Win.inside_around_of (show insideCompactly (ballWin o' (4 * s')) (ballWin o ρ'') by
      unfold insideCompactly
      rw [hpts, hpts]
      refine ⟨by rw [← hpts]; exact hW4c, hE4ρ.trans (ball_subset_ball (h1.trans h2).le)⟩)) hex
  obtain ⟨hout, hins⟩ := Win.leaves_window hn' hwW hW4c
  have hxSi := hxS i
  rw [hxf] at hxSi
  refine sameTo_cut (t := (ray F θ (w i) gs).exitTime (around (ballWin o' (4 * s')) (w i))) hxSi
    (hn'.cont.add continuous_const) ?_ ?_ ?_ (by rw [hpts]; exact hE4ρ)
  · rw [← hpts]; exact hout
  · intro r hr'; rw [← hpts]; exact hins r hr'
  · intro r hr'; exact (hfol r hr').2
end IGBlueprint.PrintedIV.R4A
