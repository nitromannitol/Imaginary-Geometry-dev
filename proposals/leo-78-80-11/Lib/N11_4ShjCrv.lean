import IGBlueprint.Lib.N11_4ShjFol
import IGBlueprint.Lib.N11_4ShgWay
import IGBlueprint.Lib.N6_6Rec
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N11_4RdnCore
import IGBlueprint.Lib.N6_4Retime

/-! # Node 11.4, the walk stroke by stroke: a piece of the wall in a chord

`along`: a simple chord which is at a point of the wall and contains the points of the wall from there up to a further one runs along the wall between them.
`pull`: a beginning of the picture of a curve is the picture of a beginning. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shj
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_3Fin (seg seg_ends simple_ofFun)
open IGBlueprint.Lib.N11_4Rdn (seg_mem)
open IGBlueprint.Lib.N11_1FinFin (upTo prefix_iff map_upTo map_path)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj)

local notation "I" => unitInterval

variable {c a : Curve} {s : Side} {ρ ρ' : ℝ}

theorem bp_seg (s : Side) (ρ ρ' : ℝ) : linePiece (s.sign * ρ) (s.sign * ρ') = Curve.ofFun fun u => bp s (ρ + u * (ρ' - ρ)) := by
  unfold linePiece bp; congr 1; funext u; congr 1; ring

theorem along (hs : c.Simple) (hc : halfChord c) (h0 : 0 ≤ ρ) (h1 : ρ ≤ ρ') (ha : a.Prefix c) (e : a.finish = bp s ρ)
    (hm : ∀ z ∈ Icc ρ ρ', bp s z ∈ c.trace) : (a.join (linePiece (s.sign * ρ) (s.sign * ρ'))).Prefix c := by
  obtain ⟨T, hT, rfl⟩ := ha
  rw [N1_1J.part_finish] at e
  have cr := N11_3Fin.run_cont c
  have ls : ∀ u, (fun u => bp s (ρ + u * (ρ' - ρ))) u = bp s (ρ + u * (ρ' - ρ)) := fun _ => rfl
  have lc : ContinuousOn (fun u => bp s (ρ + u * (ρ' - ρ))) I := ((bp_cont s).comp (by fun_prop)).continuousOn
  suffices h : ∃ T' ∈ Icc T 1, c.part T T' = linePiece (s.sign * ρ) (s.sign * ρ') by
    obtain ⟨T', hT', e'⟩ := h
    exact ⟨T', ⟨hT.1.trans hT'.1, hT'.2⟩, by rw [← e', N60_4Fin.join_adj c hT.1 hT'.1]⟩
  rcases h1.eq_or_lt with rfl | hlt
  · refine ⟨T, ⟨le_rfl, hT.2⟩, ?_⟩
    rw [N7_4.part_self_eq_const, e, bp_seg]
    simp only [sub_self, mul_zero, add_zero]
    rfl
  set τ : ℝ → ℝ := fun z => Function.invFunOn c.run I (bp s z) with hτ
  have τI : ∀ z ∈ Icc ρ ρ', τ z ∈ I := fun z hz => Function.invFunOn_mem (hm z hz)
  have τe : ∀ z ∈ Icc ρ ρ', c.run (τ z) = bp s z := fun z hz => Function.invFunOn_eq (hm z hz)
  have τc : ContinuousOn τ (Icc ρ ρ') := (N11_4Sdj.inv_cont cr hs).comp (bp_cont s).continuousOn hm
  have τ0 : τ ρ = T := hs (τI ρ ⟨le_rfl, h1⟩) hT ((τe ρ ⟨le_rfl, h1⟩).trans e.symm)
  have hrec := N6_6Rec.rec_of_simple hs hc.1 hc.2.1 hc.2.2
  have τm : ∀ z ∈ Icc ρ ρ', ∀ z' ∈ Icc ρ ρ', z < z' → τ z < τ z' := fun z hz z' hz' h => by
    refine N4_5D.times_lt hs hc.1 hc.2.1 hrec (τI z hz) (τI z' hz') (τe z hz) (τe z' hz') ?_ ?_
    · rw [N10_7Fin.abs_sgn, N10_7Fin.abs_sgn, abs_of_nonneg (h0.trans hz.1), abs_of_nonneg (h0.trans hz'.1)]; exact h
    · rw [show s.sign * z * (s.sign * z') = (s.sign * s.sign) * (z * z') by ring, N7_3Fin.sign_sq, one_mul]
      exact mul_nonneg (h0.trans hz.1) (h0.trans hz'.1)
  have m0 : ρ ∈ Icc ρ ρ' := ⟨le_rfl, h1⟩
  have m1 : ρ' ∈ Icc ρ ρ' := ⟨h1, le_rfl⟩
  have hTT : T < τ ρ' := τ0 ▸ τm ρ m0 ρ' m1 hlt
  have hle : ∀ z ∈ Icc ρ ρ', T ≤ τ z ∧ τ z ≤ τ ρ' := fun z hz => by
    refine ⟨?_, ?_⟩
    · rcases hz.1.eq_or_lt with h | h
      · rw [← h, τ0]
      · rw [← τ0]; exact (τm ρ m0 z hz h).le
    · rcases hz.2.eq_or_lt with h | h
      · rw [h]
      · exact (τm z hz ρ' m1 h).le
  refine ⟨τ ρ', ⟨hTT.le, (τI ρ' m1).2⟩, ?_⟩
  have ep : c.part T (τ ρ') = seg c.run T (τ ρ') := rfl
  have li : InjOn (fun u => bp s (ρ + u * (ρ' - ρ))) I := fun u _ v _ h => by
    have := bp_inj _ h
    exact mul_right_cancel₀ (sub_pos.2 hlt).ne' (add_left_cancel this)
  have F := N5_2.trace_ofFun lc
  have E := N17_3Fin.clocked_fun lc
  rw [ep, bp_seg]
  refine N6_4.eq_of_trace (N11_4Shg.seg_part_simple cr hs hT (τI ρ' m1) hTT) (simple_ofFun lc li) ?_ ?_ ?_
  rotate_left
  · rw [(seg_ends cr hT (τI ρ' m1)).1, e, E.choose_spec.ends.1]
    show bp s ρ = bp s (ρ + 0 * (ρ' - ρ))
    rw [zero_mul, add_zero]
  · rw [(seg_ends cr hT (τI ρ' m1)).2, τe ρ' m1, E.choose_spec.ends.2]
    show bp s ρ' = bp s (ρ + 1 * (ρ' - ρ))
    rw [one_mul, add_sub_cancel]
  · rw [F]
    ext q
    rw [seg_mem cr hT (τI ρ' m1) hTT.le]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, hz, ez⟩ := intermediate_value_Icc h1 τc (by rw [τ0]; exact hu)
      refine ⟨(z - ρ) / (ρ' - ρ), ⟨div_nonneg (sub_nonneg.2 hz.1) (sub_pos.2 hlt).le, (div_le_one (sub_pos.2 hlt)).2 (by linarith [hz.2])⟩, ?_⟩
      show bp s (ρ + (z - ρ) / (ρ' - ρ) * (ρ' - ρ)) = _
      rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel, ← ez, τe z hz]
    · rintro ⟨u, hu, rfl⟩
      have hz : ρ + u * (ρ' - ρ) ∈ Icc ρ ρ' := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      exact ⟨_, hle _ hz, τe _ hz⟩

/-- **A beginning of the picture is the picture of a beginning.** -/
theorem pull {f : Sph → Sph} (hf : ContinuousOn f c.trace) {P : Curve} (h : P.Prefix (c.map f)) : ∃ b : Curve, b.Prefix c ∧ b.map f = P := by
  have hc := N1_2.continuousOn_run c
  have e := N42_1Fin.ofFun_run c
  rw [← e, map_path hc hf] at h
  obtain ⟨t, ht, rfl⟩ := (prefix_iff (hf.comp hc (mapsTo_image _ _))).1 h
  refine ⟨upTo c.run t, ?_, map_upTo ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) (hf.mono (image_mono (Icc_subset_Icc_right ht.2)))⟩
  have := (prefix_iff hc).2 ⟨t, ht, rfl⟩
  rwa [e] at this

end IGBlueprint.Lib.N11_4Shj
