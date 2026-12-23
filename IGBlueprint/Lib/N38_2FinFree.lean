import IGBlueprint.Lib.N38_2FinDefs

/-!
# Node 38.2: the induction on the level

`freeStep`, as `N38_1Fin.goodStep`: a small domain has no double visit at the scale `ε`; in a large one a cut point far from
both ends is taken to `-1`. A path moves by `ε / 32` only finitely often, so it has no double visit in the null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Vis vis_trace exists_shift shift_real)
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N19_1Rep (ccl wph fill_wph nonneg_wph inChart_comp mirror_maps)
open IGBlueprint.Lib.N19_3Fin (Nice nice_cont nice_shift shift_cont shift_maps chord_shift far_point nice_id inChart_id)

attribute [-instance] curveTopology

variable {K ε : ℝ} {m : ℕ} {w : Word} {g : SphereMap} {c : Curve} {N : Set ℝ}

local notation "cl" => closure (half : Set Sph)

/-- A path in a small set has no double visit at the scale `ε`. -/
theorem free_small {T : Set Sph} (hc : c.trace ⊆ T) (hT : sDiam T < ε) : Free ε g N c := fun x _ hv => by
  have h1 := hc (vis_trace hv (by omega))
  obtain ⟨t, -, -, h3⟩ := hv
  have h4 := h3 0 (by omega)
  have h5 := N17_2Far.sdist_le_sDiam h1 (hc (N17_2Chart.rep_mem_trace c (t (2 * 0 + 1))))
  linarith

/-- **The refinement at an arbitrary cut point.** -/
theorem cut_at (cut : CutStep) (hK : 8 ≤ K) (hε : 0 < ε) (hL : Level K ε m) (hw : w.filling K)
    (hl : w.nonneg) (hg : Nice g) (hN : volume N = 0) {t : ℝ} (ht : t ≠ 0)
    (f1 : ε / 32 ≤ sdist (g (realPt t)) (g (pt 0))) (f2 : ε / 32 ≤ sdist (g (realPt t)) (g pole)) :
    ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) (m + 1) ∨ Free ε g N c := by
  have hK0 : 0 < K := by linarith
  obtain ⟨s, a, ha, e1⟩ := exists_shift ht
  have e2 : N19_3Fin.shift s a (pt 0) = pt 0 := by rw [N17_1Fin.pt_zero_real, shift_real]; congr 1; ring
  have e3 : N19_3Fin.shift s a pole = pole := by cases s <;> rfl
  have hw' := fill_wph (s := s) ha hw
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hs0 : -s.sign * a ≠ 0 := mul_ne_zero (neg_ne_zero.2 fun h => by rw [h] at hs; norm_num at hs) ha.ne'
  have h := cut K hK ε hε m hL _ hw' (nonneg_wph ha hl) _ (nice_shift s ha hg) (by
      show ε / 32 ≤ sdist (g (N19_3Fin.shift s a _)) (g (N19_3Fin.shift s a _)); rw [e1, e2]; exact f1) (by
      show ε / 32 ≤ sdist (g (N19_3Fin.shift s a _)) (g (N19_3Fin.shift s a _)); rw [e1, e3]; exact f2)
      ((-s.sign * a * ·) ⁻¹' N) (by rw [Real.volume_preimage_mul_left hs0, hN, mul_zero])
  rw [← inChart_comp (N3_2.ae_trace hK0 hw'.1.1) (shift_cont s ha).continuousOn (shift_maps s ha) (nice_cont hg),
    ← chord_shift s ha hK0 hw.1.1] at h
  refine h.mono fun c hc => hc.imp_right fun k x hx hv => ?_
  have e4 : -s.sign * a * (x / (-s.sign * a)) = x := mul_div_cancel₀ _ hs0
  refine k (x / (-s.sign * a)) (by show -s.sign * a * (x / (-s.sign * a)) ∈ N; rw [e4]; exact hx) ?_
  show Vis c ε 2 (g (N19_3Fin.shift s a (realPt _)))
  rw [shift_real, ← mul_assoc, e4]
  exact hv

/-- **One more level.** -/
theorem level_step (cut : CutStep) (hK : 8 ≤ K) (hε : 0 < ε) (hL : Level K ε m) : Level K ε (m + 1) := by
  intro w hw hl g hg N hN
  have hK0 : 0 < K := by linarith
  have hgc := nice_cont hg
  have ht := N3_2.ae_trace hK0 hw.1.1
  have hgm : ∀ z, (g ∘ mirror) (mirror z) = g z := fun z => congrArg g (N1_1.mirror_mirror z)
  have small : ∀ U : Region, MapsTo g cl (closure U) → sDiam (closure U) < ε →
      ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) (m + 1) ∨ Free ε g N c := fun U h1 h2 =>
    (N17_2Big.ae_trace_in hgc isClosed_closure h1 ht).mono fun c hc => Or.inr (free_small hc h2)
  obtain ⟨U, x, y, hU, h | h⟩ := id hg
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · exact small U (fun z hz => N19_2.image_closure_subset h ⟨z, hz, rfl⟩) hs
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      exact cut_at cut hK hε hL hw hl hg hN h0 f1 f2
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · refine small U (fun z hz => ?_) hs
      rw [← hgm z]; exact N19_2.image_closure_subset h ⟨_, mirror_maps hz, rfl⟩
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      refine cut_at cut hK hε hL hw hl hg hN (t := -t) (neg_ne_zero.2 h0) ?_ ?_
      · rw [← N5_4.mirror_realPt]
        have e : g (pt 0) = (g ∘ mirror) (pt 0) := (congrArg g N5_4.mirror_pt_zero).symm
        rw [e]; exact f1
      · rw [← N5_4.mirror_realPt]; exact f2

/-- **No double visits at any scale.** -/
theorem freeStep : FreeStep := by
  intro cut K hK w hw hl N hN ε hε
  have hall : ∀ m, Level K ε m := fun m => by
    induction m with
    | zero => exact fun w _ _ g _ _ _ => Eventually.of_forall fun c => Or.inl (N17_2Moves.moves_zero _ _)
    | succ m ih => exact level_step cut hK hε ih
  have h : ∀ᵐ c ∂chordal K w, ∀ m, Moves c (ε / 32) m ∨ Free ε id N c := ae_all_iff.2 fun m => by
    have h1 := hall m w hw hl id nice_id N hN
    rwa [inChart_id] at h1
  filter_upwards [h] with c hc
  obtain ⟨m, hm⟩ := N17_2Moves.exists_not_Moves c (show 0 < ε / 32 by positivity)
  exact (hc m).resolve_left hm

end IGBlueprint.Lib.N38_2Fin
