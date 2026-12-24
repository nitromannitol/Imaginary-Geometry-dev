import IGBlueprint.Lib.N72_8FinOryAt
import IGBlueprint.Lib.N72_8FinOryTrn
import IGBlueprint.Lib.N72_5FinWlk
import IGBlueprint.Lib.N72_2FinSpa
import IGBlueprint.Lib.N72_2Fin

/-!
# Node 72.8: `OldRay` (R1)

`oldRay`: along the old right side, at each inner time over the open disc, a listed ray of a frame of a countable list runs on both sides, for each right angle of the list. The only
input is 42.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (Chd tp WalkTests DenseB Full late_tail rec_old)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N72_3Fin (T)
open Ory

/-- **`OldRay`** (R1), from 42.2. -/
theorem oldRay (h42 : N47_2Fin.Open42_2) : OldRay := by
  intro p hp
  have hL := N72_2Fin.legal_of_42 h42
  have hK : 4 < p.K := hp.1.1
  have hc := N72_3Fin.low hp
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨E, hE, hEg, hfol⟩ := N72_2Fin.Fo.Ory.followStep' p hp.1 hc
  refine ⟨E, hE, fun e he => (hEg e he).1, fun z hz S hS => ?_⟩
  have k5 : ∀ᵐ x ∂markedLaw p, ∀ e ∈ E, e.path p.K x.2 = graphPath p.K e.word (e.field x.2) ∧ (graphPath p.K e.word (e.field x.2)).trace ⊆ closure half ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ d, (Chd p.K (fun _ _ => univ) e.word (e.field x.2) d ∧ Rds p.K z e.word (e.field x.2) d) ∧
        (graphPath p.K e.word (e.field x.2)).firstTime {tp d p.K e.word (e.field x.2)} ∈ Ioo a b) ∧
      ∀ i, ∀ n : ℤ, Xr (dual p.K) (Side.right.θ + 2 * π * n) (dat p e) (z i) (out p e x) = Xr (dual p.K) Side.right.θ (dat p e) (z i) (out p e x) ∧
        Lv (dual p.K) (Side.right.θ + 2 * π * n) (dat p e) (z i) (out p e x) = Lv (dual p.K) Side.right.θ (dat p e) (z i) (out p e x) := by
    refine (ae_ball_iff hE).2 fun e he => ?_
    have hg := (hEg e he).1
    have r1 : ∀ᵐ g ∂e.word.field p.K, ∀ i, ∀ n : ℤ,
        Xr (dual p.K) (Side.right.θ + 2 * π * n) (dat p e) (z i) (centeredOut (dual p.K) g) = Xr (dual p.K) Side.right.θ (dat p e) (z i) (centeredOut (dual p.K) g) ∧
        Lv (dual p.K) (Side.right.θ + 2 * π * n) (dat p e) (z i) (centeredOut (dual p.K) g) = Lv (dual p.K) Side.right.θ (dat p e) (z i) (centeredOut (dual p.K) g) := by
      refine ae_all_iff.2 fun i => ae_of_ae_map (N56_9Fin.meas_out (dual p.K)).aemeasurable (f := centeredOut (dual p.K)) (p := fun h => ∀ n : ℤ,
        Xr (dual p.K) (Side.right.θ + 2 * π * n) (dat p e) (z i) h = Xr (dual p.K) Side.right.θ (dat p e) (z i) h ∧
        Lv (dual p.K) (Side.right.θ + 2 * π * n) (dat p e) (z i) h = Lv (dual p.K) Side.right.θ (dat p e) (z i) h) ?_
      rw [N56_9Fin.out_law]
      exact ray_turns hk (N47_2Fin.outerSteps_valid p.K e.word) (hz.1 (mem_range_self i)) _
    have r2 := ((N72_2Fin.Ch.graphs_eq (by linarith) hg.legal.1).and ((cho_ae hL hK hg.legal hz).and r1))
    filter_upwards [ae_of_ae_map hg.meas (hg.law.ae_le r2)] with x ⟨q1, ⟨_, q2, q3⟩, q4⟩
    refine ⟨q1, q2, fun a b h1 h2 h3 => ?_, q4⟩
    obtain ⟨d, m1, m2, m3⟩ := q3 a b h1 h2 h3
    exact ⟨d, ⟨m1, m2⟩, m3⟩
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), N72_5Fin.walkStep hL p hp S hS, N72_2Fin.spanStep p hp.1 hc, N72_2Fin.lifeStep p hp.1 hc, hfol, k5]
    with x hx hlate hspan hlife hf hch hfull _ d hd u hu hud
  have hG := hx hfull
  have hB : DenseB p x.1 := fun a b hab hb => by
    obtain ⟨v, hv, X, W, h1, h2⟩ := hlate a b hab hb
    exact ⟨v, hv, X, W, h1, h2.1⟩
  have hZ := (rec_old hG hd.rcd).1
  obtain ⟨t₀, ht₀, hlt⟩ := late_tail hG hB hZ .right (θ := u/2) ⟨by linarith [hu.1], by linarith [hu.1, hu.2]⟩
  obtain ⟨t, ht1, ht2⟩ := exists_between ht₀
  have htf : (t : ℝ≥0∞) < N72_3Fin.fusionTime p x.1 := by
    rw [← ENNReal.coe_toNNReal hG.sound.fuse.ne]; exact ENNReal.coe_lt_coe.2 ht2
  obtain ⟨e, he, f1, f2, -, τ, hτ, f4⟩ := hf t (hspan t (N72_2Fin.before_of_lt htf))
  obtain ⟨c1, c2, c3, c4⟩ := hch e he
  obtain ⟨hg, ω, hω⟩ := hEg e he
  rw [c1] at f4
  have hw := hlife.1
  obtain ⟨v, hv, d', ⟨m1, m2⟩, m3⟩ := late_cand hw hg c2 (Q := fun d => Chd p.K (fun _ _ => univ) e.word (e.field x.2) d ∧ Rds p.K z e.word (e.field x.2) d)
    (τ' := fun d => (graphPath p.K e.word (e.field x.2)).firstTime {tp d p.K e.word (e.field x.2)}) c3 ht1 hτ f4
  have hmon : (x.1.arc v).trace ⊆ (x.1.arc t).trace := by
    rw [hw.arc_trace, hw.arc_trace]; exact image_mono (N72_2Fin.trace_mono hv.2.le)
  obtain ⟨g1, ⟨i, g2⟩, g3, g4⟩ := old_front hG hg hω hZ (z := z) hu hlt ⟨hv.1, hv.2.trans ht2⟩ (hmon.trans f1)
    ((inter_subset_inter_left _ (N47_2Fin.fill_mono hmon)).trans f2) hw c2 m1 m2 m3 hud
  refine ⟨e, he, g1, fun m n hcal => ⟨i, ?_⟩⟩
  obtain ⟨P, hP, hPe⟩ := g3
  rw [← hPe] at g4 hcal g1 hud
  have hPo : localCoord coneProjection P ∈ points e.overlap := by
    have h1 : coneProjection (pt P) ∈ onSphere e.overlap := by rw [hg.inter]; exact ⟨g1, hud⟩
    obtain ⟨y, hy, hye⟩ := h1
    have h2 : localCoord coneProjection P = y := by show value (coneProjection (pt P)) = y; rw [← hye]; rfl
    rwa [h2]
  have h0 := cal_read hp hg hω.reads x .right hP hPo (j₀ := 0) (by rw [Int.cast_zero, mul_zero, add_zero]; exact g4)
  obtain ⟨k, hk'⟩ := cal_uniq (N69_4Use.consts hK).2.2.2.2 h0 hcal
  have hθ : ang p .right 0 0 = Side.right.θ := by unfold ang; simp
  rw [hθ] at hk'
  obtain ⟨τ', h1, h2⟩ := g2
  rw [hk']
  exact ⟨τ', by rw [(c4 i k).2]; exact h1, by rw [(c4 i k).1]; exact h2⟩

end IGBlueprint.Lib.N72_8Fin
