import IGBlueprint.Lib.N8_2FinRst
import IGBlueprint.Lib.N4_6Lifted

/-!
# Node 50.2: the path of a full stage splits at each positive time

`split_path`: the path of a full generated stage is the segment up to `t`, followed by the lifted future in the chart at `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N8_2Fin (phiC phiC_mem phiC_low phiC_high phiC_mono continuous_phiC cont_path fromTime_low fromTime_high segment_raw)

local notation "I" => unitInterval

/-- **The path of a full stage splits at each positive time.** -/
theorem split_path {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    a.path = (a.segment t).join ((a.liftedFuture t).map (a.zipChart t)) ∧ (a.liftedFuture t).trace ⊆ closure half ∧
      a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole := by
  obtain ⟨e, he, heW, key⟩ := N8_2Fin.exists_rest ha ht
  obtain ⟨hZc, hZm, hZi⟩ := N8_2Fin.zip_facts ha ht
  have hl : a.life = ⊤ := ha.2.1
  have hle : e.life = ⊤ := he.2.1
  have hE : a.liftedFuture t = e.path := by
    refine N4_6Lifted.liftedFuture_eq ha.1 he.1 ha.2.2.1.1 he.2.2.1.1 ha.2.2.2 he.2.2.2 ht (by rw [hl]; exact ENNReal.coe_lt_top)
      (by rw [hl, hle]; exact ENNReal.top_sub_coe.symm) fun s _ => ?_
    rw [heW]; rfl
  have hηc := N2_5.continuous_eta_of_generated ha.1
  have hd0 : e.η 0 = 0 := he.1.1.1
  have hZ0 : a.zipChart t (pt 0) = pt (a.η t) := by
    rw [← hd0, ← key 0, add_zero]
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  rw [hE]
  refine ⟨?_, (cont_path he.1).1, hZ0, hZi⟩
  have hF := N4_3Start.fromTime_continuousOn ha.1
  have hG := N4_3Start.fromTime_continuousOn he.1
  have hdr : e.path = Curve.ofRaw (N1_1.rawOf hG) := N1_1.ofFun_eq_rawOf hG
  have hin : ∀ u, N1_1.rawOf hG u ∈ closure half := fun u => (cont_path he.1).1 (by
    rw [hdr, N19_2.trace_ofRaw]
    exact ⟨u, rfl⟩)
  have hφ : ContinuousOn (a.fromTime ∘ phiC t) I :=
    hF.comp (continuous_phiC ht').continuousOn fun u hu => phiC_mem ht' hu
  have h0 : phiC t 0 = 0 := by rw [phiC_low le_rfl (by norm_num)]; simp
  have h1 : phiC t 1 = 1 := by rw [phiC_high ht' (by norm_num) le_rfl]; norm_num
  have e1 : a.path = Curve.ofRaw (N1_1.rawOf hφ) := by
    rw [← N1_1.ofFun_eq_rawOf hφ]
    exact (StrongMarkov.ofFun_comp' hF (fun u hu => phiC_mem ht' hu) (continuous_phiC ht').continuousOn
      (phiC_mono ht') h0 h1).symm
  rw [e1, hdr, N17_2Chart.map_ofRaw isClosed_closure.isCompact hin hZc, segment_raw hηc]
  refine (N8_2Fin.join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_).symm
  · show pt (a.η ((t : ℝ) * ((1 : I) : ℝ)).toNNReal) = a.zipChart t (e.fromTime ((0 : I) : ℝ))
    rw [Icc.coe_one, mul_one, Real.toNNReal_coe, Icc.coe_zero]
    unfold Stage.fromTime
    rw [ite_eq_left (by norm_num), show ((0 : ℝ) / (1 - 0)).toNNReal = 0 by simp, hd0, hZ0]
  · have hm2 : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
    rw [projIcc_of_mem _ hm2]
    exact fromTime_low u.2.1 hu
  · have hm2 : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
    rw [projIcc_of_mem _ hm2]
    show a.fromTime (phiC t u) = a.zipChart t (e.fromTime (2 * (u : ℝ) - 1))
    rcases u.2.2.eq_or_lt with h | h
    · rw [h, h1, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
      unfold Stage.fromTime
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      unfold Stage.endPoint
      rw [ite_eq_left hl, ite_eq_left hle, hZi]
    · rw [fromTime_high ht hu h, key]
      unfold Stage.fromTime
      rw [ite_eq_left (by linarith)]

end IGBlueprint.Lib.N50_2Fin
