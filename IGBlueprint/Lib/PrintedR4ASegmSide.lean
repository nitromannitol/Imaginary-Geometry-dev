import IGBlueprint.Lib.PrintedR4ASegmHelp

/-!
# The side of the coupling
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N25_1Fin (Rg)

namespace IGBlueprint.PrintedIV.R4A

/-- For almost every field of the half-plane and every branch, the field of the sheet on the disc is the restriction
of the field of one good point of the coupling. -/
lemma segm_side (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid)
    (o : ℂ) (ρ ρ' ρ'' : ℝ) (h0 : 0 < ρ) (h1 : ρ < ρ') (h2 : ρ' < ρ'')
    (ho : ρ'' < ‖o‖) (hU : closedBall o ρ'' ⊆ points (around hWin z))
    (w : ℕ → ℂ) (G : ℕ → Fld (ballWin o ρ') → ℝ → ℂ)
    (hPG : PlaneGraph (sd k))
    (hC : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → Fld (ballWin o ρ'')) (γ : Ω → ℕ → Ray),
        SameField (.proper (ballWin o ρ'') 0) k P w (fun _ => θ) h γ)
    (hG : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld (ballWin o ρ'')) (γ : Ω → ℕ → Ray),
        SameField (.proper (ballWin o ρ'') 0) k P w (fun _ => θ) h γ →
        ∀ᵐ x ∂P, ∀ i, IGBlueprint.Lib.RingStrands.SameTo (G i (restrictField (ballWin o ρ') (h x)))
          (Ray.atPoint (ballWin o ρ'') (w i) (γ x i)) (points (ballWin o ρ))) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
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
            (around (ballWin o' (4 * s')) (w i)) := by
  intro moved
  have hpts : ∀ (c : ℂ) (r : ℝ), points (ballWin c r) = ball c r := fun c r => Lib.N25_2.points_ballWin c r
  have hinB : ∀ (c : ℂ) {s t : ℝ}, s < t → 0 < s → insideCompactly (ballWin c s) (ballWin c t) := by
    intro c s t hst hs
    unfold insideCompactly
    rw [hpts, hpts, closure_ball c hs.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball hst⟩
  have hconn : ∀ (c : ℂ) {s : ℝ}, 0 < s → IsConnected (points (ballWin c s)) := fun c s hs =>
    (Lib.N79_1Clo.ball_facts c hs).2.1
  -- the windows of the disc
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
  -- the one coupling
  obtain ⟨Ω, _, _, P, _, h, γ, hsf⟩ := hC
  have hGx := hG P h γ hsf
  have hsf' := hsf
  obtain ⟨-, -, -, hh, hs⟩ := hsf'
  have hlaw : (Background.proper (ballWin o ρ'') (0 : ℂ → ℝ)).law = gffLaw (ballWin o ρ'') 0 := ite_eq_right ht''
  have hhm : AEMeasurable h P := hh.1
  have hmap : P.map (hhm.mk h) = gffLaw (ballWin o ρ'') 0 :=
    (Measure.map_congr hhm.ae_eq_mk).symm.trans (hh.2.trans hlaw)
  -- good points of the coupling
  set Qo : Set Ω := {x | hhm.mk h x = h x ∧
      (∀ i, IGBlueprint.Lib.RingStrands.SameTo (G i (restrictField (ballWin o ρ') (h x)))
        (Ray.atPoint (ballWin o ρ'') (w i) (γ x i)) (points (ballWin o ρ))) ∧
      ∀ (e : ℚ × ℚ × ℚ) (i : ℕ), let o' : ℂ := e.1 + e.2.1 * Complex.I
        let s' : ℝ := e.2.2
        IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s' → w i ∈ ball o' (4 * s') →
        Rg (sd k) (around (ballWin o ρ'') (w i)) (γ x i) ∧
        lg hk hPG (around (ballWin o' (4 * s')) (w i)) (around (ballWin o' (5 * s')) (w i))
          (reduceField (sd k).r (moveField (around (ballWin o' (5 * s')) (w i)) (w i) (θ * (sd k).σ)
            (restrictField (ballWin o' (5 * s')) (h x)))) =
          (Ray.stop (around (ballWin o ρ'') (w i)) (around (ballWin o' (4 * s')) (w i)) (γ x i)).exitPath
            (around (ballWin o' (4 * s')) (w i))} with hQo
  have hdisc : ∀ (o' : ℂ) (s' : ℝ), IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s' →
      closedBall o' (6 * s') ⊆ ball o ρ := by
    intro o' s' hg
    have h6 := hg.2.2.2.2
    rw [hpts, hpts, closure_ball o' (by have := hg.2.2.1; positivity)] at h6
    exact h6
  have hQoae : ∀ᵐ x ∂P, x ∈ Qo := by
    refine hhm.ae_eq_mk.mono (fun x hx => hx.symm) |>.and (hGx.and (ae_all_iff.2 fun e =>
      ae_all_iff.2 fun i => ?_))
    set o' : ℂ := e.1 + e.2.1 * Complex.I with ho'
    set s' : ℝ := (e.2.2 : ℝ) with hs'
    by_cases hg : IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s'
    swap
    · exact ae_of_all _ fun _ h => absurd h hg
    by_cases hi : w i ∈ ball o' (4 * s')
    swap
    · exact ae_of_all _ fun _ _ h => absurd h hi
    have hs0 := hg.2.2.1
    have hOU : insideCompactly (ballWin o' (5 * s')) (ballWin o ρ'') := by
      unfold insideCompactly
      rw [hpts, hpts, closure_ball o' (by positivity)]
      refine ⟨isCompact_closedBall _ _, ?_⟩
      exact (closedBall_subset_closedBall (by linarith)).trans
        ((hdisc o' s' hg).trans (ball_subset_ball (h1.trans h2).le))
    have := Win.ae_proper_window (P := P) (U := ballWin o ρ'') (m := 0) hk hPG ht'' hG''
      (fun _ _ => InnerProductSpace.harmonicAt_const 0) hc'' θ (hs i)
      (W := ballWin o' (4 * s')) (O := ballWin o' (5 * s')) (by rw [hpts]; exact hi)
      (hconn o' (by positivity)) (hconn o' (by positivity)) (hinB o' (by linarith) (by positivity)) hOU
    exact this.mono fun x a _ _ => a
  have i1 : StandardBorelSpace (Fld (ballWin o ρ')) := LQGMetric.standardBorelSpace_distOn _
  have hres : Measurable (restrictField (ballWin o ρ') : Fld (ballWin o ρ'') → Fld (ballWin o ρ')) :=
    Lib.N2_3R.measurable_restrictField (subset_closure.trans (hinB o h2 h0').2)
  have hcoup := exists_loc_lift (hres.comp hhm.measurable_mk) hQoae
  -- the field of a sheet on `ρ'` has the law of the field of the coupling there
  have hside : ∀ (j : ℤ), ∀ᵐ g ∂moved.law, ∃ x ∈ Qo, restrictField (ballWin o ρ') (hhm.mk h x) =
      (branchSheet o j).field (ballWin o ρ') (Seed.flow k α β) g := by
    intro j
    have hlov : (branchSheet o j).«over» (ballWin o ρ'') := by
      have hb' : ∀ x ∈ points (ballWin o ρ''), ‖x - o‖ ≤ ρ'' := fun x hx => by
        rw [hpts] at hx; exact mem_ball_iff_norm.1 hx |>.le
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have h3 := branch_slit ho (hb' x hx)
        exact ((differentiableAt_const _).add ((differentiableAt_id.div_const o).clog h3)
          |>.add_const _).differentiableWithinAt
      · show Complex.exp (logBranch o x + (j : ℂ) * (2 * π * Complex.I)) = x - 0
        rw [Complex.exp_add, exp_logBranch ho (hb' x hx), Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_zero]
    have hac := sheet_field_ac k α β z hk hα hz b hb (ballWin o ρ') (ballWin o ρ'') (hconn o h0') hc''
      (hinB o h2 h0') hρ'U (h00 h0'' le_rfl) (branchSheet o j) rfl hlov
    have hlaw2 : (Background.proper (ballWin o ρ'') (0 : ℂ → ℝ)).law.map (restrictField (ballWin o ρ'))
        = P.map ((restrictField (ballWin o ρ')) ∘ hhm.mk h) := by
      rw [hlaw, ← hmap]; exact Measure.map_map hres hhm.measurable_mk
    rw [hlaw2] at hac
    have hfm : Measurable fun g : Fld moved.U => (branchSheet o j).field (ballWin o ρ') (Seed.flow k α β) g := by
      have hle : ballWin o ρ' ≤ moved.U :=
        subset_closure.trans ((hinB o h2 h0').2.trans (subset_closure.trans hρ'U.2))
      exact (Lib.N25_2.measurable_add_fld _).comp (Lib.N2_3R.measurable_restrictField hle)
    exact ae_of_ae_map hfm.aemeasurable (hac.ae_le hcoup)
  refine ae_all_iff.2 fun j => (hside j).mono fun g ⟨x, ⟨hxm, hxS, hxl⟩, hxf⟩ => ?_
  rw [hxm] at hxf
  exact ⟨h x, γ x, hxf, hxS, hxl⟩

end IGBlueprint.PrintedIV.R4A
