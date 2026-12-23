import IGBlueprint.Lib.N61_3FinCnd

/-!
# Node 61.3: the path and the shape of the comparison field at the cut

`ae_of_bare`: what holds for almost every field of the bare word holds for the comparison field at the cut. `cut_shape`: if the path stays in the
cap, the bare path of the comparison field is the turned rest of the path and has the proper shape.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Pst)
open IGBlueprint.Lib.N49_2Fin (rK)

variable {K : ℝ} {w : Word} {u : ℂ} {a : CircleWord} {t : ℝ≥0} {p : Pst} {Y : Pst → ℝ}

theorem ae_of_bare (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) (hY : Measurable Y) {Q : HField → Prop}
    (hQ : ∀ᵐ h ∂Word.bare.field K, Q h) :
    ∀ᵐ g ∂w.field K, ∀ c : Chc, (radialTarget K w u g).past t ∈ SS (w.circular K u) t Y c →
      Q (HH K (w.circular K u) t Y (fun _ => c) ((radialTarget K w u g).past t, rst K w u t g)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  obtain ⟨hGiv, hGp⟩ := given_past h35 hK hw hu t
  have hF : Measurable fun g => (radialTarget K w u g).past t := (N20_1Z.measurable_past t).comp (meas_rt hK0 w hu)
  obtain ⟨N, hN1, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  refine ae_all_iff.2 fun c => ?_
  have hm := meas_HH (K := K) (a := w.circular K u) (t := t) hY hn (ch := fun _ => c) measurable_const
  have h1 := N49_1Fin.giv_ae hGiv hF (meas_SS hY c) (hm hN.compl) (hGp.mono fun g hg hS => by
    have h2 := (fib_good h35 hK hoff htot hn hg (ch := fun _ => c) hS).1 hN0
    have hm' : Measurable fun x => HH K (w.circular K u) t Y (fun _ => c) ((radialTarget K w u g).past t, x) := hm.comp measurable_prodMk_left
    rw [Measure.map_apply hm' hN] at h2
    exact measure_eq_zero_iff_ae_notMem.1 h2)
  filter_upwards [h1] with g h1 hS
  by_contra h3
  exact h1 hS (hN1 h3)

/-- The bare path of the comparison field is the turned rest. -/
theorem path_cut (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) (hY : Measurable Y) :
    ∀ᵐ g ∂w.field K, ∀ c : Chc, (radialTarget K w u g).past t ∈ SS (w.circular K u) t Y c →
      (∃ s, t ≤ s ∧ (radialTarget K w u g).allFused (w.circular K u) s) → ∀ ρ : ℝ, 0 ≤ ρ → ρ < c.2.2.2.1 →
      Inn c.1 c.2 ρ (bw (w.circular K u) t ((radialTarget K w u g).past t)) ((radialTarget K w u g).rest t) →
      ∀ ch : Pst → Chc, ch ((radialTarget K w u g).past t) = c →
        radialPath K .bare (vY (Y ((radialTarget K w u g).past t))) (HH K (w.circular K u) t Y ch ((radialTarget K w u g).past t, rst K w u t g)) =
          ((radialTarget K w u g).rest t).path.map (trn (tY t Y ((radialTarget K w u g).past t))) := by
  filter_upwards [cut_cmp h35 hK hw hu t hY, N51_1Fin.Tre.start_ae h35 hK hw hu] with g h1 h2 c hS hf ρ hρ0 hρ hin ch hch
  exact path_turn (N61_2Fin.whole_rest h2.1.whole h2.1.gen t) (h1 c hS hf ρ hρ0 hρ hin ch hch)

theorem two_arg {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) : 2 * (vY y).arg = 2 * π - y := by rw [(vY_mem hy).2]; ring

/-- **The shape at the cut.** -/
theorem cut_shape (h35 : Open35_3) (h50 : Used50_2) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : ℝ≥0) :
    ∀ᵐ g ∂w.field K, ∀ c : Chc, (radialTarget K w u g).past t ∈ SS (w.circular K u) t (Ym (w.circular K u) t) c →
      (∃ s, t ≤ s ∧ (radialTarget K w u g).allFused (w.circular K u) s) → ∀ ρ : ℝ, 0 ≤ ρ → ρ < c.2.2.2.1 →
      Inn c.1 c.2 ρ (bw (w.circular K u) t ((radialTarget K w u g).past t)) ((radialTarget K w u g).rest t) →
      ∀ ch : Pst → Chc, ch ((radialTarget K w u g).past t) = c →
        let v := vY (Ym (w.circular K u) t ((radialTarget K w u g).past t))
        let h := HH K (w.circular K u) t (Ym (w.circular K u) t) ch ((radialTarget K w u g).past t, rst K w u t g)
        radialPath K .bare v h = ((radialTarget K w u g).rest t).path.map (trn (tY t (Ym (w.circular K u) t) ((radialTarget K w u g).past t))) ∧
          properShape K .bare v h (geometricBanks K .bare v h) := by
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  have hpos := List.length_pos_of_ne_nil hn
  have h1 : ∀ x : ℚ, ∀ᵐ g ∂w.field K, ∀ c : Chc, (radialTarget K w u g).past t ∈ SS (w.circular K u) t (fun _ => (x : ℝ)) c →
      ∃ Z, properShape K .bare (vY x) (HH K (w.circular K u) t (fun _ => (x : ℝ)) (fun _ => c) ((radialTarget K w u g).past t, rst K w u t g)) Z := by
    intro x
    by_cases hx : (x : ℝ) ∈ Ioo 0 (2 * π)
    · have h2 := (h50 K (vY x) hK (vY_mem hx).1).2.2
      exact ae_of_bare h35 hK hw hu t (Y := fun _ => (x : ℝ)) measurable_const (Q := fun h => ∃ Z, properShape K .bare (vY x) h Z)
        (h2.mono fun h h3 => ⟨_, h3.1⟩)
    · refine Eventually.of_forall fun g c hS => absurd ?_ hx
      have h3 : gp t _ 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ gp t _ (lst (w.circular K u)) := hS.2.2.2.2.1
      exact ⟨(hS.1 0 hpos).1.trans_le h3.1, h3.2.trans_lt (hS.1 (lst _) (by unfold lst; omega)).2⟩
  have h2 := ae_all_iff.2 h1
  have h3 := ae_all_iff.2 fun x : ℚ => path_cut h35 hK hw hu t (Y := fun _ => (x : ℝ)) measurable_const
  filter_upwards [h2, h3, path_cut h35 hK hw hu t (Y := Ym (w.circular K u) t) meas_ym] with g h2 h3 h4 c hS hf ρ hρ0 hρ hin ch hch
  have e1 := h4 c hS hf ρ hρ0 hρ hin ch hch
  refine ⟨e1, ?_⟩
  set P := (radialTarget K w u g).past t with hP
  obtain ⟨hC, hS1, hS2, hS3, hS4, hS5, hq⟩ := hS
  have hYm : Ym (w.circular K u) t P ∈ Ioo 0 (2 * π) :=
    ⟨(hC 0 hpos).1.trans_le hS4.1, hS4.2.trans_lt (hC (lst _) (by unfold lst; omega)).2⟩
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hS1
  have hSx : P ∈ SS (w.circular K u) t (fun _ => (x : ℝ)) c := ⟨hC, hS1, hS2, hS3, ⟨hx1.le, (hx2.trans hS2).le⟩, hx2.ne, hq⟩
  have hx : (x : ℝ) ∈ Ioo 0 (2 * π) := ⟨(hC 0 hpos).1.trans hx1, (hx2.trans hS2).trans (hC (lst _) (by unfold lst; omega)).2⟩
  obtain ⟨Z, hZ⟩ := h2 x c hSx
  have e2 := h3 x c hSx hf ρ hρ0 hρ hin (fun _ => c) rfl
  refine Classical.epsilon_spec (p := properShape K .bare _ _) ⟨Z, shape_turn (δ := x - Ym (w.circular K u) t P) ?_ ?_ hZ⟩
  · rw [two_arg hYm, two_arg hx, ← N36_2Fin.Rad.cis_add]; congr 1; ring
  · rw [e1]
    show _ = (radialPath K .bare (vY ((fun _ : Pst => (x : ℝ)) P)) _).map _
    rw [e2, N60_4Fin.map_comp (trn_cont _).continuousOn (trn_cont _).continuousOn]
    refine N60_4Fin.map_congr fun z _ => ?_
    show _ = trn _ (trn _ z)
    rw [trn_trn]; congr 1; unfold tY; ring

end IGBlueprint.Lib.N61_3Fin
