import IGBlueprint.Lib.N38_1FinRef

/-!
# Node 38.1: the counts at every scale

`level_step`: from level `m` to level `m + 1`; a small domain has no visits at the scale `ε`, in a large one a cut point far
from both ends is taken to `-1`. `goodStep`: a path moves by `ε / 32` only finitely often, so the counts hold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N19_1Rep (ccl wph fill_wph nonneg_wph inChart_comp mirror_maps)
open IGBlueprint.Lib.N19_3Fin (Nice nice_cont nice_shift shift_cont shift_maps chord_shift far_point nice_id inChart_id)

attribute [-instance] curveTopology

variable {K ε : ℝ} {m : ℕ} {w : Word} {g : SphereMap} {c : Curve}

local notation "cl" => closure (half : Set Sph)

theorem Good.mono {B B' : Set Sph} (h : Good ε B c) (hB : B' ⊆ B) : Good ε B' c :=
  ⟨fun z hz => h.edge z (hB hz), h.edgeFin.subset fun _ hz => ⟨hB hz.1, hz.2⟩, h.all, h.allFin⟩

/-- A path in a small set has no visits at the scale `ε`. -/
theorem good_small {T B : Set Sph} (hc : c.trace ⊆ T) (hT : sDiam T < ε) : Good ε B c := by
  have h : ∀ k, 2 ≤ k → ∀ z, ¬ Vis c ε k z := fun k hk z hv => by
    have h1 := hc (vis_trace hv (by omega))
    obtain ⟨t, -, -, h3⟩ := hv
    have h4 := h3 0 (by omega)
    have h5 := N17_2Far.sdist_le_sDiam h1 (hc (N17_2Chart.rep_mem_trace c (t (2 * 0 + 1))))
    linarith
  refine ⟨fun z _ => h 3 (by omega) z, ?_, h 4 (by omega), ?_⟩
  · convert finite_empty (α := Sph) using 1
    exact eq_empty_of_forall_notMem fun z hz => h 2 le_rfl z hz.2
  · convert finite_empty (α := Sph) using 1
    exact eq_empty_of_forall_notMem fun z hz => h 3 (by omega) z hz

theorem shift_real (s : Side) (a r : ℝ) : N19_3Fin.shift s a (realPt r) = realPt (-s.sign * (a * r)) := by
  cases s
  · show dilation a (realPt r) = realPt (-(-1) * (a * r))
    rw [N61_1.dilation_realPt]; congr 1; ring
  · show mirror (dilation a (realPt r)) = realPt (-1 * (a * r))
    rw [N61_1.dilation_realPt, N5_4.mirror_realPt]; congr 1; ring

theorem shift_front (s : Side) {a : ℝ} (ha : 0 < a) : frontier half ⊆ N19_3Fin.shift s a '' frontier half := by
  intro z hz
  rcases N17_2Far.frontier_half_cases hz with rfl | ⟨x, hx⟩
  · exact ⟨pole, hz, by cases s <;> rfl⟩
  · refine ⟨realPt (-s.sign * (x / a)), N17_2Far.pt_real_mem _, ?_⟩
    rw [shift_real, show z = realPt x from hx]
    congr 1
    have h1 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    field_simp
    linear_combination x * h1

/-- **The refinement at an arbitrary cut point.** -/
theorem cut_at (cut : CutStep) (hS : SingleStep) (hK : 8 ≤ K) (hε : 0 < ε) (hL : Level K ε m) (hw : w.filling K)
    (hl : w.nonneg) (hg : Nice g) {t : ℝ} (ht : t ≠ 0) (f1 : ε / 32 ≤ sdist (g (realPt t)) (g (pt 0)))
    (f2 : ε / 32 ≤ sdist (g (realPt t)) (g pole)) :
    ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) (m + 1) ∨ Good ε (g '' frontier half) c := by
  have hK0 : 0 < K := by linarith
  obtain ⟨s, a, ha, e1⟩ := exists_shift ht
  have e2 : N19_3Fin.shift s a (pt 0) = pt 0 := by rw [N17_1Fin.pt_zero_real, shift_real]; congr 1; ring
  have e3 : N19_3Fin.shift s a pole = pole := by cases s <;> rfl
  have hw' := fill_wph (s := s) ha hw
  have h := cut hS K hK ε hε m hL _ hw' (nonneg_wph ha hl) _ (nice_shift s ha hg) (by
      show ε / 32 ≤ sdist (g (N19_3Fin.shift s a _)) (g (N19_3Fin.shift s a _)); rw [e1, e2]; exact f1) (by
      show ε / 32 ≤ sdist (g (N19_3Fin.shift s a _)) (g (N19_3Fin.shift s a _)); rw [e1, e3]; exact f2)
  rw [← inChart_comp (N3_2.ae_trace hK0 hw'.1.1) (shift_cont s ha).continuousOn (shift_maps s ha) (nice_cont hg),
    ← chord_shift s ha hK0 hw.1.1] at h
  refine h.mono fun c hc => hc.imp_right fun k => k.mono ?_
  rw [image_comp]
  exact image_mono (shift_front s ha)

/-- **One more level.** -/
theorem level_step (cut : CutStep) (hS : SingleStep) (hK : 8 ≤ K) (hε : 0 < ε) (hL : Level K ε m) :
    Level K ε (m + 1) := by
  intro w hw hl g hg
  have hK0 : 0 < K := by linarith
  have hgc := nice_cont hg
  have ht := N3_2.ae_trace hK0 hw.1.1
  have hgm : ∀ z, (g ∘ mirror) (mirror z) = g z := fun z => congrArg g (N1_1.mirror_mirror z)
  have small : ∀ U : Region, MapsTo g cl (closure U) → sDiam (closure U) < ε →
      ∀ᵐ c ∂inChart g (chordal K w), Moves c (ε / 32) (m + 1) ∨ Good ε (g '' frontier half) c := fun U h1 h2 =>
    (N17_2Big.ae_trace_in hgc isClosed_closure h1 ht).mono fun c hc => Or.inr (good_small hc h2)
  obtain ⟨U, x, y, hU, h | h⟩ := id hg
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · exact small U (fun z hz => N19_2.image_closure_subset h ⟨z, hz, rfl⟩) hs
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      exact cut_at cut hS hK hε hL hw hl hg h0 f1 f2
  · rcases lt_or_ge (sDiam (closure U)) ε with hs | hs
    · refine small U (fun z hz => ?_) hs
      rw [← hgm z]; exact N19_2.image_closure_subset h ⟨_, mirror_maps hz, rfl⟩
    · obtain ⟨t, h0, f1, f2⟩ := far_point h hU hε hs
      refine cut_at cut hS hK hε hL hw hl hg (t := -t) (neg_ne_zero.2 h0) ?_ ?_
      · rw [← N5_4.mirror_realPt]
        have e : g (pt 0) = (g ∘ mirror) (pt 0) := (congrArg g N5_4.mirror_pt_zero).symm
        rw [e]; exact f1
      · rw [← N5_4.mirror_realPt]; exact f2

/-- **The counts at every scale.** -/
theorem goodStep : GoodStep := by
  intro cut hS K hK w hw hl ε hε
  have hall : ∀ m, Level K ε m := fun m => by
    induction m with
    | zero => exact fun w _ _ g _ => Eventually.of_forall fun c => Or.inl (N17_2Moves.moves_zero _ _)
    | succ m ih => exact level_step cut hS hK hε ih
  have h : ∀ᵐ c ∂chordal K w, ∀ m, Moves c (ε / 32) m ∨ Good ε (frontier half) c := ae_all_iff.2 fun m => by
    have h1 := hall m w hw hl id nice_id
    rwa [inChart_id, image_id] at h1
  filter_upwards [h] with c hc
  obtain ⟨m, hm⟩ := N17_2Moves.exists_not_Moves c (show 0 < ε / 32 by positivity)
  exact (hc m).resolve_left hm

end IGBlueprint.Lib.N38_1Fin
