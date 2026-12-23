import IGBlueprint.Lib.N48_5FinRes
import IGBlueprint.Lib.N48_5FinOrd
import IGBlueprint.Lib.N48_5FinTou
import IGBlueprint.Lib.N48_5FinPai
import IGBlueprint.Lib.N57_2FinInC
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 48.5: the step `CellStep`

`cell_fix`: for almost every field, the rule gives the order of `v` and almost every point of its fused cell. The curve in the cell is the rooted filling of the
unsigned field; its order at `i` is `Rot.rooted_order`; the rule goes through the chart by `Res.rule_res`.
`cellStep`: exchange of the two null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Fine Cts RT RTm meas_RTm RTm_eq dW dW_eq meas_enc_W crd_of crd_eq pt_inj gp i1 gap_i1)
open IGBlueprint.Lib.N49_2Fin (FineR RuleR RR Loop ae_fwd1 img_eq)
open IGBlueprint.Lib.N57_2Fin (avg_ae fused_rest rI)

variable {K : ℝ} {v : ℂ}

theorem gap_of {r : Radial} {α K c : ℝ} {T : ℝ≥0} : ∀ {a : CircleWord}, a = N36_2Fin.Rad.cw α K → (∀ i : a.Idx, r.gap a i T = c) → r.V 1 T - r.W T = c := by
  rintro _ rfl h
  exact (congrFun (gap_i1 r α K) T).symm.trans (h _)

theorem exch_I : exchange (pt Complex.I) = pt Complex.I := by
  rw [N6_3.exchange_pt Complex.I_ne_zero, Complex.inv_I, neg_neg]

theorem map_back {F : Curve} {f : SphereMap} (h : (F.map exchange).trace = closure half) (hf : ContinuousOn f (closure half)) :
    (F.map exchange).map (f ∘ exchange) = F.map f := by
  have hc : IsCompact (closure half) := isClosed_closure.isCompact
  have hx := N17_2Rev.continuous_exchange
  have h1 : F.trace ⊆ closure half := fun x hx' => by
    have h2 : exchange x ∈ (F.map exchange).trace := by
      rw [N30_2Trace.trace_map F hx]; exact ⟨x, hx', rfl⟩
    rw [h] at h2
    have := N3_2.mapsTo_exchange h2
    rwa [N3_2.exchange_exchange] at this
  rw [N17_2Chart.map_map hc hc h1 hx.continuousOn N3_2.mapsTo_exchange (hf.comp hx.continuousOn N3_2.mapsTo_exchange)]
  congr 1
  funext x
  show f (exchange (exchange x)) = f x
  rw [N3_2.exchange_exchange]

/-- **The order in the cell of `v`**, for one field. -/
theorem cell_fix (S6 : N36_2Fin.Steps) (hK : narrow K) {G : HGraph} (hv : v ∈ H)
    (h : ∀ᵐ g ∂Word.bare.field K, N67_2Fin.inserted RF (fusedAt K .bare g v) (G g) ∧ (G g).trace = closure half ∧ N36_2Fin.Once (G g) v) :
    ∀ᵐ g ∂Word.bare.field K, ∀ᵐ w ∂HA, pt w ∈ Fusion.cell (fusedAt K .bare g v) → (Prior (G g) w v ↔ Rule K v w g) := by
  have S := N49_2Fin.steps_of S6
  have hb := N36_2Fin.bare_branching (K := K) hK.1
  filter_upwards [h, avg_ae S.h35 hK hb hv (fun s => Rot.rooted_order S6 hK s), fused_rest S.h35 hK hb hv, N51_1Fin.Tre.cut_ae S.h35 hK hb hv,
    N49_1Fin.fineStep S.h35 K hK v hv] with g ⟨⟨hm, hs, hi, _, _⟩, htr, _⟩ ⟨hL, ho⟩ ⟨hF', hW⟩ ⟨hR, _, _⟩ hF
  set d := fusedAt K .bare g v with hd
  set A := (RF K (Fusion.side d) (Fusion.unsigned d)).map exchange with hA
  have hU : Fusion.cell d ⊆ half := fun x hx => (connectedComponentIn_subset _ _ hx).1
  have hφ : Extended (Fusion.chart d ∘ exchange) half (Fusion.cell d) := Res.ext_exch hm.2.1
  have hbl : (G g).inBlock (Fusion.cell d) = A.map (Fusion.chart d ∘ exchange) := by
    rw [hi, hA, map_back hL.2.2.1 hm.2.1.2]; rfl
  have eI : localCoord (Fusion.chart d ∘ exchange) Complex.I = v := by
    show value (Fusion.chart d (exchange (pt Complex.I))) = v
    rw [exch_I, hm.2.2.2.1]; rfl
  have hg : (Fusion.r d).V 1 (Fusion.time d) - (Fusion.r d).W (Fusion.time d) = (Fusion.side d).select (2*π) 0 :=
    gap_of (N36_2Fin.Rad.circ_eq K v) hm.2.2.2.2.2.2
  have key : ∀ᵐ w ∂HA, w ∈ localCoord (Fusion.chart d ∘ exchange) '' H → (Prior (G g) w v ↔ Rule K v w g) := by
    refine ae_fwd1 (p := fun w => Prior (G g) w v ↔ Rule K v w g) (crd_of hφ hU) ?_
    filter_upwards [ho, N36_2Fin.Fub.HA_mem] with w h1 hw
    have h2 := Res.ord_loop htr hL.2.2.1 hL.2.2.2 hφ hU hs hbl N51_1Fin.Tre.I_mem hw
    rw [eI] at h2
    have h3 := Res.rule_res (K := K) (s := Fusion.side d) (g := g) (g' := rootSigned K 0 (Fusion.unsigned d)) (r := Fusion.r d) (T := Fusion.time d) rfl rfl hv
      ⟨hv, hR.gen.cont, hR.gen.gen0 _⟩ hF hF' hg hW hw (crd_eq hφ hU hw).1
    exact h2.trans (h1.trans h3.symm)
  filter_upwards [key] with w h1 hw
  exact h1 (img_eq hφ hU hw)

/-- The fused cell in the disk. -/
theorem cell_dom (hv : v ∈ H) {g : HField} (hR : N49_3Fin.Run (Word.bare.circular K v) (N33_1Rep.radialTarget K .bare v g)) {w : ℂ} (hw : w ∈ H) :
    pt w ∈ Fusion.cell (fusedAt K .bare g v) ↔ N33_1Fin.hd v w ∈ (RT K v g).dom (Fusion.time (fusedAt K .bare g v)) := by
  refine Tou.mem_cell (r := RT K v g) hR.gen hv ?_ (Tou.Q_trace hR.whole hv _)
  have h0 : ‖N33_1Fin.hd v w‖ < 1 := N47_2Fin.norm_hd_lt hv hw
  show diskToHalf v (pt _) = pt w
  rw [N33_1Fin.diskToHalf_pt fun e => by rw [e, norm_one] at h0; exact lt_irrefl _ h0,
    N33_1Fin.dh_hd hv (N33_1Fin.sub_star_ne' hv (subset_closure hw))]

/-- **The step `CellStep`.** -/
theorem cellStep : CellStep := by
  intro S6 K hK G hG v hv h
  have hK0 : 0 < K := by linarith [hK.1]
  have S := N49_2Fin.steps_of S6
  have hb := N36_2Fin.bare_branching (K := K) hK.1
  have h1 := cell_fix S6 hK hv h
  have hT := N51_1Fin.Tre.meas_time S.h35 hK hb hv
  set τ := hT.mk _ with hτ
  have hτm : Measurable τ := hT.measurable_mk
  have hm : MeasurableSet (Rst K) := (S.measP K hK).2
  have hr : Measurable fun q : HField × ℂ => RTm K (v, q.1) := (meas_RTm hK0).comp (measurable_const.prodMk measurable_fst)
  have hh : Measurable fun q : HField × ℂ => N33_1Fin.hd v q.2 := by
    unfold N33_1Fin.hd; exact (measurable_snd.sub_const _).div (measurable_snd.sub_const _)
  have hd : MeasurableSet {q : HField × ℂ | N33_1Fin.hd v q.2 ∈ radialDomain (dW (RTm K (v, q.1))) (τ q.1)} :=
    N21_1Pair.measurableSet_diskSurvives.preimage ((meas_enc_W.comp hr).prodMk ((hτm.comp measurable_fst).prodMk hh))
  have hp : MeasurableSet {q : HField × ℂ | Prior (G q.1) q.2 v} :=
    ((hG.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)) N49_2Fin.meas_prior
  have hq : MeasurableSet {q : HField × ℂ | ((v, q.2), q.1) ∈ Rst K} :=
    ((measurable_const.prodMk measurable_snd).prodMk measurable_fst) hm
  have hM := hd.compl.union (hp.iff hq)
  have hcts := cts_ae S hK hv
  have hR := N51_1Fin.Tre.cut_ae S.h35 hK hb hv
  have conv : ∀ᵐ g ∂Word.bare.field K, ∀ w ∈ H, (g, w) ∈ {q : HField × ℂ | N33_1Fin.hd v q.2 ∈ radialDomain (dW (RTm K (v, q.1))) (τ q.1)}ᶜ ∪
      {q | Prior (G q.1) q.2 v ↔ ((v, q.2), q.1) ∈ Rst K} ↔ (pt w ∈ Fusion.cell (fusedAt K .bare g v) → (Prior (G g) w v ↔ Rule K v w g)) := by
    filter_upwards [hcts, hR, hT.ae_eq_mk] with g a b c w hw
    have e1 : (N33_1Fin.hd v w ∈ radialDomain (dW (RTm K (v, g))) (τ g)) ↔ pt w ∈ Fusion.cell (fusedAt K .bare g v) := by
      rw [cell_dom hv b.1 hw, RTm_eq hv, dW_eq a, hτ, ← c]; exact Iff.rfl
    have e2 : ((v, w), g) ∈ Rst K ↔ Rule K v w g := mem_Rst hv hw a
    refine Iff.trans (b := ¬ pt w ∈ Fusion.cell (fusedAt K .bare g v) ∨ (Prior (G g) w v ↔ Rule K v w g)) (or_congr (not_congr e1) (iff_congr Iff.rfl e2)) ?_
    exact imp_iff_not_or.symm
  have h2 : ∀ᵐ g ∂Word.bare.field K, ∀ᵐ w ∂HA, (g, w) ∈ {q : HField × ℂ | N33_1Fin.hd v q.2 ∈ radialDomain (dW (RTm K (v, q.1))) (τ q.1)}ᶜ ∪
      {q | Prior (G q.1) q.2 v ↔ ((v, q.2), q.1) ∈ Rst K} := by
    filter_upwards [h1, conv] with g a b
    filter_upwards [a, N36_2Fin.Fub.HA_mem] with w c hw using (b w hw).2 c
  have h3 := (Measure.ae_ae_comm (p := fun g w => (g, w) ∈ {q : HField × ℂ | N33_1Fin.hd v q.2 ∈ radialDomain (dW (RTm K (v, q.1))) (τ q.1)}ᶜ ∪
      {q | Prior (G q.1) q.2 v ↔ ((v, q.2), q.1) ∈ Rst K}) hM).1 h2
  filter_upwards [h3, N36_2Fin.Fub.HA_mem] with w a hw
  filter_upwards [a, conv] with g b c using (c w hw).1 b

end IGBlueprint.Lib.N48_5Fin
