import IGBlueprint.Lib.N61_3FinDsc
import IGBlueprint.Lib.N61_2FinTrn
import IGBlueprint.Lib.N58_1FinRea

/-!
# Node 61.3, `LocStep` on the disc

`loc_disc`: if the path of the word `b` stays in the cap up to its first full fusion, the path of the word `b'`, read from the comparison field,
has the same driver at all times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N49_3Fin (Free Run toH cut_trace)
open IGBlueprint.Lib.N51_1Fin (unsg rechart_read)
open IGBlueprint.Lib.N51_1Fin.Tre (Av)
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N57_2Fin (rI)
open IGBlueprint.Lib.N37_3Mu (pNest)
open IGBlueprint.Lib.N49_2Fin (rK)

variable {K g m M : ℝ} {p : Prm} {b b' : CircleWord}

/-- A free point turns with the driver. -/
theorem free_rot {W : Angle} {c x y : ℝ} (hA : AllGen W) (h : cis y = cis c * cis x) {t : ℝ≥0} (hf : Free W t x) :
    Free (fun s => W s + c) t y := by
  have e : (fun s => W s + c) = fun s => c + W s := funext fun s => add_comm _ _
  have hn : cis c ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero)
  refine ⟨fun s hs h1 => hf.1 s hs ?_, ?_⟩
  · rw [e, N61_2Fin.tip_rot hA.cont (hA.gen0 s) c, h] at h1
    exact mul_left_cancel₀ hn h1
  · rw [h]
    have hc : Continuous fun z : ℂ => cis c * z := by fun_prop
    refine map_mem_closure hc hf.2 fun z hz => ?_
    refine (N36_2Fin.Rad.dom_turn W t c _).2 ?_
    rwa [← mul_assoc, N36_2Fin.Rad.cis_neg_mul, one_mul]

/-- **The path in the half-plane** keeps the pole with the target and misses the edge. -/
theorem half_path {r r₁ : Radial} {a₁ : CircleWord} (hb : Wd K b) (he : Ends b m M) (hr : Rn b r) (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π)
    (hp : Ok g m M p) {ρ : ℝ} (hρ : ρ < p.2.2.1) (hin : Inn g p ρ b r) (h₁ : Run a₁ r₁) (hW : ∀ t, r₁.W t = r.W t + spin b g)
    {t : ℝ≥0} (ht : t < r.firstFull b) :
    Av pole (pt (up g)) ((r₁.arc t).map (diskToHalf (up g))) ∧
      Disjoint ((r₁.arc t).map (diskToHalf (up g))).trace (pNest p).inner.edge.trace := by
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  have hu := up_mem hg'
  have hB := cut_trace h₁.whole hu t
  have eW : r₁.W = fun s => r.W s + spin b g := funext hW
  constructor
  · have hf := Inn.free hb he hr hg hm hM hp hρ.le hin ht (x := b.w + g) ⟨by linarith [hg.1], by linarith [hg.2]⟩
    have hf' : Free r₁.W t 0 := by
      rw [eW]
      refine free_rot hr.gen ?_ hf
      rw [cis_spin, N36_2Fin.Rad.cis_neg_mul, N36_2Fin.Rad.cis_zero]
    have h1 := N58_1Fin.av_of_free h₁.gen hu hB hf'
    have e : toH (up g) (cis 0) = pole := by
      rw [N36_2Fin.Rad.cis_zero]; show diskToHalf (up g) (pt 1) = pole; simp [diskToHalf, pt]
    rwa [e] at h1
  · rw [hB, disjoint_left]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hin s (hs.2.trans ht.le)
    have h1 : radialTip r₁.W s = cis (-(b.w + g)) * chO g (b.w + g) w := by
      rw [eW, show (fun s => r.W s + spin b g) = fun s => spin b g + r.W s from funext fun s => add_comm _ _,
        N61_2Fin.tip_rot hr.gen.cont (hr.gen.gen0 s), cis_spin, hw']; rfl
    rw [h1, toH_chO hg' hw.1]
    exact not_edge hp hρ hw

/-- **The comparison on the disc.** -/
theorem loc_disc (h35 : Open35_3) (hK : narrow K) (hb : Wd K b) (hb' : Wd K b') (hw : b'.w = b.w) (he : Ends b m M)
    (hmem' : ∀ i, b'.gap i ∈ Icc m M) (hn' : b'.data ≠ []) (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) (hne : ∀ i, b.gap i ≠ g)
    (hne' : ∀ i, b'.gap i ≠ g) (hp : Ok g m M p) :
    ∀ᵐ y ∂mg K b, ∀ ρ : ℝ, 0 ≤ ρ → ρ < p.2.2.1 → Inn g p ρ b (JD K b y) → ∀ t, (JD K b' (cmpF K g b b' p y)).W t = (JD K b y).W t := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  have hu := up_mem hg'
  have hn : b.data ≠ [] := by
    obtain ⟨i, -⟩ := he.fst
    exact List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i.2)
  obtain ⟨w, h⟩ := exists_wp hK hb hg' hne
  obtain ⟨w', h'⟩ := exists_wp hK hb' hg' hne'
  have hcm : Measurable (cmpF K g b b' p) := N25_2.measurable_sub_fld (W := dWin) _
  obtain ⟨l1, l2⟩ := up_law h35 hK hb h hg'
  obtain ⟨-, l2'⟩ := up_law h35 hK hb' h' hg'
  have hac := (cmp_equiv h35 hK hb hb' hw hg hm hM he.mem hmem' hne hne' hp).1
  have a1 := ae_of_ae_map (meas_up hg').aemeasurable (l1.symm ▸ loc_half h35 hK h.br h'.br (h.bw hg hm hM he.mem) (h'.bw hg hm hM hmem') hp hu)
  have a2 := ae_of_ae_map (meas_up hg').aemeasurable (l1.symm ▸ N51_1Fin.Tre.start_ae h35 hK h.br hu)
  have a3 := ae_of_ae_map hcm.aemeasurable (hac.ae_le l2')
  have a4 := mg_ae hK0 hb.legal ((ae_rn' hK hb (rK K)).and (fuse_rest h35 hK hb hn))
  have a5 := ae_of_ae_map hcm.aemeasurable (hac.ae_le (mg_ae hK0 hb'.legal ((ae_rn' hK hb' (rK K)).and (fuse_rest h35 hK hb' hn'))))
  filter_upwards [a1, l2, a2, a3, a4, a5] with y a1 l2 a2 a3 a4 a5 ρ hρ0 hρ hin
  obtain ⟨hr, f1⟩ := a4
  obtain ⟨hr', f2⟩ := a5
  have hr : Rn b (JD K b y) := hr
  have hr' : Rn b' (JD K b' (cmpF K g b b' p y)) := hr'
  set r := JD K b y with hrd
  set y' := cmpF K g b b' p y with hyd
  set r' := JD K b' y' with hrd'
  have hW₁ : ∀ s ≤ r.firstFull b, r.W s = r'.W s := fun s hs => by
    have h1 := a1 (r.firstFull b) (fun t ht => (half_path hb he hr hg hm hM hp hρ hin a2.1 l2 ht).1)
      (fun t ht => (half_path hb he hr hg hm hM hp hρ hin a2.1 l2 ht).2) s hs
    have e0 : Up K g b' = Up K g b := by unfold Up; rw [spin_eq hw]
    have h2 := a3 s
    rw [e0, up_cmp hK0 hb hb' hw h h' hg' hp, ← h1, l2 s, spin_eq hw] at h2
    linarith
  obtain ⟨hT, hS⟩ := Inn.time hb he hr hg hm hM hp hρ.le hin hb' hr' hn' hw hmem' hW₁
  set T := r.firstFull b with hTd
  have hinv : r.inv T = r'.inv T := by
    show radialInv r.W T = radialInv r'.W T
    exact N23_1.radialInv_eq_of_prefix fun s hs => hW₁ s hs
  have hrec : r.rechart 0 (chi K) 0 T y = r'.rechart 0 (chi K) 0 T y' := by
    refine rechart_read hr.tame.cset hinv _ fun ψ hψ => ?_
    have hc : ContinuousOn (dlt K g b b' p) (points dWin) := by rw [N33_1Fin.points_dWin]; exact dlt_cont hg' hp
    show _ = y ψ - regular dWin (dlt K g b b' p) ψ
    rw [N25_2.regular_apply (hc.locallyIntegrableOn dWin.isOpen.measurableSet)]
    have h0 : ∀ z, dlt K g b b' p z * ψ z = 0 := fun z => by
      by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
      · obtain ⟨v, ⟨hv, hv'⟩, rfl⟩ := Inn.cell hb he hr hg hm hM hp hρ.le hin hρ0 (hψ hz)
        have h1 : dh (up g) (cis (-(b.w + g)) * chO g (b.w + g) v) = v := dh_chO hg' hv.1
        unfold dlt
        rw [h1, psi_one (by linarith [hv.2]), sub_self, zero_mul, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    simp only [h0, integral_zero, sub_zero]
  intro t
  rcases le_total t T with h1 | h1
  · exact (hW₁ t h1).symm
  · obtain ⟨s, rfl⟩ := exists_add_of_le h1
    have g1 := f1 s
    have g2 := f2 s
    have g1 : r.W (T + s) - r.W T = (rI K (r.fusionSide b) (unsg K (r.W T) (r.rechart 0 (chi K) 0 T y))).W s - π := g1
    have g2 : r'.W (r'.firstFull b' + s) - r'.W (r'.firstFull b') =
      (rI K (r'.fusionSide b') (unsg K (r'.W (r'.firstFull b')) (r'.rechart 0 (chi K) 0 (r'.firstFull b') y'))).W s - π := g2
    rw [hT, hS, ← hW₁ T le_rfl, ← hrec, ← g1] at g2
    linarith

end IGBlueprint.Lib.N61_3Fin
