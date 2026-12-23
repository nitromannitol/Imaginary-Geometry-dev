import IGBlueprint.Lib.N68_4FinFwa
import IGBlueprint.Lib.N68_4FinTrp
import IGBlueprint.Lib.N68_4FinPlb

/-!
# Node 68.4: below eight

`two_of`: the record `Twd` for a filling and its reversal. `low_ae`: the filling of 68.3 has no two intervals which wind around each other, from the inputs of 68.3 and 34.2, 34.3,
34.4. This replaces the steps `FarStep` and `NearStep` of `N68_4FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound)
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)
open IGBlueprint.Lib.N49_2Fin (rootFillN)

variable {A A' : Curve} {z z' : SeedList} {s l s' l' : ℝ → ℝ}

/-- **The two directions.** -/
theorem two_of (hA : N36_2Fin.Shape A) (hd : A.denseVisits z) (hd' : A'.denseVisits z') (hz : ∀ i, exchange (pt (z i)) = pt (z' i)) (hr : A.rev.map exchange = A')
    (X : Fw (crv A) (range (tm A z)) s l) (Y : Fw (crv A') (range (tm A' z')) s' l') :
    ∃ S'' s'' l'', Twd (crv A) (range (tm A z)) s l S'' s'' l'' := by
  obtain ⟨e, he⟩ := N48_3Fin.pair_run (K := 0) (G := fun _ => A) (g := 0) hA
  have hBe : N48_1Fin.pairG 0 (fun _ => A) (0 : HField) = A.rev.map exchange := N48_1Fin.rev_exchange A
  rw [hBe, hr] at he
  obtain ⟨Φ, f1, f0, f2⟩ := ext_iso e
  have hrun : ∀ t ∈ unitInterval, A'.run (Φ t) = exchange (A.run (1 - t)) := fun t ht => by
    rw [show Φ t = e ⟨t, ht⟩ from f1 ⟨t, ht⟩]; exact he ⟨t, ht⟩
  have hq : (fun t => crv A' (Φ t)) = rv (crv A) := by
    have h01 : ∀ t ∈ unitInterval, crv A' (Φ t) = rv (crv A) t := fun t ht => by
      show toRound _ = -toRound _
      rw [hrun t ht]; exact N44_1Fin.Cod.cayley_exchange _
    funext t
    by_cases h : t ∈ unitInterval
    · exact h01 t h
    · have low : ∀ (B : Curve) (t : ℝ), t < 0 → B.run t = B.run 0 := fun B t ht => by
        unfold Curve.run
        rw [dif_neg (fun h => absurd h.1 (not_le.2 ht)), ite_eq_left ht, dif_pos ⟨le_rfl, zero_le_one⟩]; rfl
      have high : ∀ (B : Curve) (t : ℝ), 1 < t → B.run t = B.run 1 := fun B t ht => by
        unfold Curve.run
        rw [dif_neg (fun h => absurd h.2 (not_le.2 ht)), ite_eq_right (by linarith), dif_pos ⟨zero_le_one, le_rfl⟩]; rfl
      by_cases h0 : t < 0
      · have := h01 0 ⟨le_rfl, zero_le_one⟩
        rw [f0 0 le_rfl] at this
        rw [f0 t h0.le]
        change toRound (A'.run 0) = -toRound (A.run (1 - 0)) at this
        change toRound (A'.run t) = -toRound (A.run (1 - t))
        rw [low _ t h0, high _ (1 - t) (by linarith), this, sub_zero]
      · have h1 : 1 < t := by
          by_contra h1; exact h ⟨not_lt.1 h0, not_lt.1 h1⟩
        have := h01 1 ⟨zero_le_one, le_rfl⟩
        rw [f2 1 le_rfl] at this
        rw [f2 t h1.le]
        change toRound (A'.run 1) = -toRound (A.run (1 - 1)) at this
        change toRound (A'.run t) = -toRound (A.run (1 - t))
        rw [high _ t h1, low _ (1 - t) (by linarith), this, sub_self]
  have Y' := Y.clk f0 f2
  rw [hq] at Y'
  refine ⟨_, _, _, X, Y', fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    have h1 : t ∈ unitInterval := (clk_mem f0 f2).1 (hi ▸ N44_1Fin.Cod.visit_mem A' _)
    have h2 := hrun t h1
    rw [← hi, N44_1Fin.Cod.visit_run hd' i, ← hz i] at h2
    have h3 := congrArg exchange h2
    rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at h3
    exact ⟨i, (N44_1Fin.Cod.visit_only hd ⟨by linarith [h1.2], by linarith [h1.1]⟩ h3.symm).symm⟩
  · rintro ⟨i, hi⟩
    have h1 : 1 - t ∈ unitInterval := hi ▸ N44_1Fin.Cod.visit_mem A _
    have h1' : t ∈ unitInterval := ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have h2 := hrun t h1'
    rw [← hi, N44_1Fin.Cod.visit_run hd i, hz i] at h2
    exact ⟨i, (N44_1Fin.Cod.visit_only hd' ((clk_mem f0 f2).2 h1') h2).symm⟩

variable {K : ℝ} {w : Word}

/-- **Below eight the filling has no two intervals which wind around each other.** -/
theorem low_ae (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h : N68_3Fin.Inp rootFillN) (hK : narrow K) (hw : w.stoppedProfile K) :
    ∀ᵐ g ∂w.field K, (N68_3Fin.treeFill rootFillN K w g).trace ⊆ closure half ∧ Nox (crv (N68_3Fin.treeFill rootFillN K w g)) := by
  obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have ez : (fun i => localCoord exchange (z i)) = fun i => -(z i)⁻¹ := funext fun i => N68_3Fin.exch_point (hzH i)
  have hz' : inHalf fun i => localCoord exchange (z i) := by rw [ez]; exact N48_2Fin.inHalf_inv hz
  have hx : ∀ i, exchange (pt (z i)) = pt (localCoord exchange (z i)) := fun i => by
    rw [N68_3Fin.exch_point (hzH i)]; exact N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H (hzH i))
  have hw' : (w.complement K).stoppedProfile K := N67_1Fin.compl_stopped (N56_9Fin.twoEnded_of hw)
  have h68 := N68_3Fin.statement_of h
  obtain ⟨⟨⟨h1, -⟩, -⟩, -, ⟨hm, hl⟩, hrev⟩ := h68 K w hK hw
  obtain ⟨⟨⟨h1', -⟩, -⟩, -⟩ := h68 K _ hK hw'
  have hroot : ∀ s, ∀ᵐ f ∂s.rootLaw K, Rtd (rootFillN K s f) := fun s =>
    rtd_ae h2 h3 h4 h.h35 (rootStep h2 h3 h4 h.h35 (plainStep h2 h3 h4 h.h35)) K s hK
  have hS := h1'.2.2.1
  have hR := ae_all_iff.2 fun i => N57_2Fin.avg_ae h.h35 hK (N56_9Fin.branching_of hK.1 hw') (hz'.1.1 (mem_range_self i)) hroot
  rw [← hl] at hS hR
  filter_upwards [h1.2.2.1, N68_3Fin.pair_ae h hK hw hz, hrev, ae_of_ae_map hm hS, ae_of_ae_map hm hR,
    ae_all_iff.2 fun i => N57_2Fin.avg_ae h.h35 hK (N56_9Fin.branching_of hK.1 hw) (hzH i) hroot] with g a1 ⟨e, e', s1, s2, s3, s4⟩ a3 a4 a5 a6
  have X := fw_sit s1 (occ_early hK s1 s2 s3 s4) a1 a6
  have Y := fw_sit s2 (occ_early' hK s1 s2 s3 s4) a4 a5
  obtain ⟨S'', s'', l'', T⟩ := two_of a1 s1.dense s2.dense hx a3 X Y
  exact ⟨a1.2.2.2.1.le, nox_seeds a1 s1.dense fun i j hij => T.two_zero ⟨i, rfl⟩ ⟨j, rfl⟩ hij⟩

end IGBlueprint.Lib.N68_4Fin
