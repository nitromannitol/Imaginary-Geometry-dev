import IGBlueprint.Lib.N72_6FinPstA
import IGBlueprint.Lib.N72_6FinPstB
import IGBlueprint.Lib.N66_3FinJnt
import IGBlueprint.Lib.CurveBorel

/-!
# Node 72.6, `PastStep`

`Fp`: the record of the past of the turned path at the time `t`: its code and its curve in the half-plane. `past_kern`: the kernel of the field given this record.
`pastFree`: the text of `PastStep` for every good `p` with `-2 < p.c`, so also for `avoid p.K ≤ p.c` (node 72.1). **`pastStep : PastStep`.**
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Pth rad)
open IGBlueprint.Lib.N43_5Fin (Mean)
open IGBlueprint.Lib.N24_2Fin (cod pc pd measurable_pc measurable_pd measurable_cod decode_cod code_record)
open IGBlueprint.Lib.N33_1Fin (dh)
open IGBlueprint.Lib.N51_1Fin (arc_stp)
open IGBlueprint.Lib.N66_3Fin (Sr arcH sr_off sr_meas conn_sr)
open IGBlueprint.Lib.N21_1Pair (RadialCode)

variable {p : ConeProfile}

namespace Pst

/-- The record of the past. -/
def Fp (t : ℝ≥0) (y : Cp) : RadialCode × Curve := (cod t (tr (rc y)), arcH Complex.I t (tr (rc y)))

/-- The set which the past removes. -/
def Sp (y : RadialCode × Curve) : Set ℂ := Sr (y, (0 : HField))

theorem sp_off {y : Cp} (h : Pth (rc y)) (t : ℝ≥0) : H \ Sp (Fp t y) = Or (rc y) t :=
  sr_off I_H (tr_pth h).whole t _ _

theorem sp_meas {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {y | Disjoint (Sp y) O} :=
  (measurable_id.prodMk measurable_const) (sr_meas hO)

theorem sp_rem {y : Cp} (h : Pth (rc y)) (t : ℝ≥0) : Rem (H \ Sp (Fp t y)) := by
  have h1 := tr_pth h
  exact conn_sr I_H h1.whole (by rw [show (tr (rc y)).tip 0 = cis ((tr (rc y)).W 0) from N49_3Fin.tip_zero h1.gen, N36_2Fin.Rad.norm_cis]) t _ _

theorem tr_code_meas (t : ℝ≥0) : Measurable fun y : Cp => cod t (tr (rc y)) :=
  (measurable_cod t).comp ((meas_trr π).comp rc_meas)

/-- The curve of the past is a random curve. -/
theorem arc_meas (hp : p.good) (hc : -2 < p.c) (t : ℝ≥0) : AEMeasurable (fun y : Cp => arcH Complex.I t (tr (rc y))) (Pc p) := by
  have hm : Measurable fun y : Cp => tr (rc y) := (meas_trr π).comp rc_meas
  have h1 : ∀ᵐ r ∂rad p, Pth (tr r) := (path_ae hp hc).mono fun r h => tr_pth h.toPth
  have h2 : ∀ᵐ y ∂Pc p, Pth (tr (rc y)) := rc_ae hp hc h1
  have h3 : AEMeasurable (fun y : Cp => Curve.ofFun fun v => diskToHalf Complex.I (pt ((tr (rc y)).tip ((t : ℝ) * v).toNNReal))) (Pc p) := by
    have hb : BorelSpace Sph := PathMeasurable.sph_borel
    refine N28_2P3.aemeas_curve (E := fun (v : ℝ) (y : Cp) => diskToHalf Complex.I (pt ((tr (rc y)).tip ((t : ℝ) * v).toNNReal))) (fun u => ?_) ?_
    · have h3 := N28_2P3.aemeas_tip (P := Pc p) (R := fun y : Cp => tr (rc y)) hm.aemeasurable (t := fun _ => ((t : ℝ) * u).toNNReal) aemeasurable_const (by
        filter_upwards [h2] with x hx
        exact ⟨hx.gen.cont, hx.whole.tip_cont.continuousOn, fun v _ => hx.gen.gen0 v⟩)
      exact (N59_2Fin.continuous_diskToHalf _ I_H).measurable.comp_aemeasurable (PathMeasurable.measurable_pt.comp_aemeasurable h3)
    · filter_upwards [h2] with x hx
      exact (N49_3Fin.cut_cont hx.whole I_H t).comp_continuous continuous_subtype_val fun u => u.2
  refine h3.congr ?_
  filter_upwards [h2] with x hx
  exact (N49_3Fin.cut_eq hx.whole I_H t).symm

/-- **The record is the past.** -/
theorem read_eq (hp : p.good) (hc : -2 < p.c) (t : ℝ≥0) :
    readSigma (Pc p) (Fp t) = readSigma (Pc p) fun y => (pd y).1.record (markedWord p) t := by
  have := pc_prob' hp
  have hn : ∀ᵐ y ∂Pc p, Pth (rc y) := rc_ae hp hc ((path_ae hp hc).mono fun r h => h.toPth)
  set P := Pc p with hP
  set c : Cp → RadialCode := fun y => cod t (tr (rc y)) with hcd
  have hcm : Measurable c := tr_code_meas t
  have hA := arc_meas hp hc t
  -- the code determines the curve
  have hR := N40_4Fin.rd_of_det (P := P) hcm hA.measurable_mk (E := univ) MeasurableSet.univ
    (q := fun y => Pth (tr (rc y)) ∧ arcH Complex.I t (tr (rc y)) = hA.mk _ y)
    (by filter_upwards [hn, hA.ae_eq_mk] with y h1 h2 using ⟨tr_pth h1, h2⟩) (fun y y' h1 h2 _ e => ⟨mem_univ _, by
      have e2 := congrArg N21_1Pair.decodeRadial e
      change N21_1Pair.decodeRadial (cod t _) = N21_1Pair.decodeRadial (cod t _) at e2
      rw [decode_cod h1.1.tame.cset h1.1.tame.life, decode_cod h2.1.tame.cset h2.1.tame.life] at e2
      rw [← h1.2, ← h2.2]
      unfold arcH
      rw [← arc_stp t (tr (rc y)), e2, arc_stp]⟩)
  have hle := N42_1Fin.readSigma_le (P := P) c
  have s1 : readSigma P (Fp t) ≤ readSigma P c := by
    refine N30_5FinMk.readSigma_le_of_evt (F := c) le_rfl hle ?_
    have m1 : Measurable[(eventuallyMeasurableSpace (readSigma P c) (ae P))] c := fun B hB =>
      ⟨c ⁻¹' B, N22_1Fin.mem_readSigma.2 ⟨hcm hB, B, hB, ae_of_all _ fun _ => Iff.rfl⟩, ae_eq_refl _⟩
    have m2 : Measurable[(eventuallyMeasurableSpace (readSigma P c) (ae P))] fun y => arcH Complex.I t (tr (rc y)) := fun B hB =>
      ⟨_, hR B hB, hA.ae_eq_mk.mono fun y hy => propext (by
        rw [univ_inter]
        have hy' : arcH Complex.I t (tr (rc y)) = hA.mk _ y := hy
        show arcH Complex.I t (tr (rc y)) ∈ B ↔ hA.mk _ y ∈ B
        rw [← hy'])⟩
    exact @Measurable.prodMk Cp (eventuallyMeasurableSpace (readSigma P c) (ae P)) _ _ _ _ _ _ m1 m2
  have s2 : readSigma P c ≤ readSigma P fun y => (pd y).1.record (markedWord p) t :=
    N26_1Fin.readSigma_mono (f := fun z => gt π (N21_1Pair.recordCode z).2) ((gt_meas π).comp (measurable_snd.comp N21_1Pair.measurable_recordCode)) (by
      filter_upwards [hn] with y hy
      have e0 : (N21_1Pair.recordCode ((pd y).1.record (markedWord p) t)).2 = cod t (rc y) := code_record hy.tame.cset _ t
      exact (congrArg (gt π) e0).trans (cod_trr π hy.tame.cset hy.tame.life t).symm)
  have s3 : (readSigma P fun y => (pd y).1.record (markedWord p) t) ≤ readSigma P (Fp t) :=
    N26_1Fin.readSigma_mono (f := fun y : RadialCode × Curve => N21_1Pair.decodeRecordCode (markedWord p) (t, gt (-π) y.1))
      ((N21_1Pair.measurable_decodeRecordCode _).comp (measurable_const.prodMk ((gt_meas (-π)).comp measurable_fst))) (by
      filter_upwards [hn] with y hy
      have e1 : gt (-π) (cod t (tr (rc y))) = cod t (rc y) := by
        have e0 := cod_trr (-π) (trr_cset π hy.tame.cset) (show (trr π (rc y)).life = ⊤ from hy.tame.life) t
        rw [trr_back] at e0
        exact e0.symm
      show N21_1Pair.decodeRecordCode (markedWord p) (t, gt (-π) (cod t (tr (rc y)))) = _
      rw [e1, ← code_record hy.tame.cset (markedWord p) t]
      exact N21_1Pair.decodeRecordCode_record hy.tame.cset _)
  exact le_antisymm (s1.trans s2) s3

/-- **The kernel given the past at a fixed time.** -/
theorem past_kern (hp : p.good) (hc : -2 < p.c) {N : Radial → ℝ≥0 → DiskField}
    (hN : N21_2Fin.KernelData p.K (-p.b) p.C (diskK p.K (-p.b) p.C) (markedWord p) N) (t : ℝ≥0) :
    KernO (Pc p) (fun y => Eh p.K y.2) (Fp t) Sp fun y => Eh p.K (N (rc y) t) := by
  have hn : ∀ᵐ y ∂Pc p, Pth (rc y) := rc_ae hp hc ((path_ae hp hc).mono fun r h => h.toPth)
  have hm : ∀ᵐ y ∂Pc p, (rc y).sealedMeans (markedWord p) p.K (-p.b) p.C (N (rc y)) := rc_ae hp hc hN.means
  have hres : ∀ᵐ y ∂Pc p, IsOpen ((rc y).residual t) := hn.mono fun y hy =>
    Metric.isOpen_ball.sdiff (isCompact_Icc.image hy.tame.tip).isClosed
  -- the record is measurable
  have hF : AEMeasurable (fun x : DiskPair => x.1.record (markedWord p) t) (markedLaw p) := by
    have hgp := N24_2Fin.ae_gp (μ := -p.b / Real.sqrt p.K) (hK0' hp) (N72_2Fin.marked_legal hp hc) ((path_ae hp hc).mono fun r hr => hr.whole.life)
    obtain ⟨R, hRm, hR⟩ := N24_2Fin.exists_rm (τ := fun _ => t) hgp aemeasurable_const
    exact ⟨fun x => R x.1, hRm.comp measurable_fst, (pair_ae hp hR).mono fun x hx => hx.symm⟩
  have g1 := N30_2FinA2.green_pull measurable_pd.aemeasurable (pc_law' hp hc) hF (hN.green (fun _ => t) (N21_2Fin.recordStop_const t))
  rw [← read_eq hp hc t] at g1
  have hO : ∀ᵐ y ∂Pc p, H \ Sp (Fp t y) = dh Complex.I '' Tu ((rc y).residual t) := by
    filter_upwards [hn] with y hy
    rw [sp_off hy]
    unfold Or Tu
    rw [tr_res hy.gen]
  have g2 := N66_3Fin.green_aff (A' := fun y => H \ Sp (Fp t y)) g1 (eh_meas' p.K) (T := Te) (c := fun φ => -N51_1Fin.tcs p.K (N51_1Fin.dt I_H φ)) (eh_val p.K) (by
    filter_upwards [hres, hO] with y h1 h2 φ
    rw [h2]; exact eh_cov h1 sdiff_subset φ)
  refine ⟨(tr_code_meas t).aemeasurable.prodMk (arc_meas hp hc t), fun O hO _ => sp_meas hO, ?_, g2, ?_⟩
  · filter_upwards [hres, hO] with y h1 h2
    rw [h2]; exact N66_3Fin.ed_open I_H (tu_open h1) inter_subset_left
  · filter_upwards [hres, hO, hm, hn] with y h1 h2 h3 h4
    rw [h2]
    exact eh_harm p.K h1 (h3 t (by rw [h4.tame.life]; exact ENNReal.coe_lt_top)).2.1

/-- **`PastStep` without the condition `p.c < avoid p.K`.** -/
def FreeStep : Prop := ∀ p : ConeProfile, p.good → -2 < p.c → (∃ m, Mean m ∧ GFF (Pc p) (fun y => Eh p.K y.2) m) ∧
  ∃ (N : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0), Function.Injective s ∧ DenseRange s ∧ (∀ᵐ y ∂Pc p, Past p N (rc y)) ∧
    (∀ i, ∀ᵐ y ∂Pc p, ∀ k : (markedWord p).Idx, (rc y).gap (markedWord p) k (s i) ∈ Ioo 0 (2 * π)) ∧
    ∀ t, ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (F : Cp → Y) (S : Y → Set ℂ) (e : Y → N21_1Pair.RadialCode), Measurable e ∧
      KernO (Pc p) (fun y => Eh p.K y.2) F S (fun y => Eh p.K (N (rc y) t)) ∧
      ∀ᵐ y ∂Pc p, e (F y) = cod t (tr (rc y)) ∧ H \ S (F y) = Or (rc y) t ∧ Rem (H \ S (F y))

theorem freeStep : FreeStep := by
  intro p hp hc
  have hK := hK0' hp
  have hnic := path_ae hp hc
  refine ⟨⟨mh p, mh_mean p, ?_⟩, ?_⟩
  · have h1 := Lcl.fld_gff hp hc
    have hl := N24_3Fin.harm_loc (Lcl.mn_harm p)
    have h2 : GFF (Pc p) (fun y : Cp => y.2) (Lcl.mn p) := by
      have := pc_prob' hp
      refine N22_1Fin.gff_map hl h1 this measurable_snd ?_
      rw [← pc_law' hp hc, Measure.map_map measurable_snd measurable_pd]; rfl
    exact eh_gff h2
  · obtain ⟨N, hN⟩ := N35_2Fin.exists_data (N35_2Fin.diskK_spec p.K (-p.b) p.C hK) (N72_2Fin.marked_ordered hp) (hnic.mono fun r h => h.whole.life)
    obtain ⟨s, s1, s2, s3⟩ := times_ae hp hc
    refine ⟨N, s, s1, s2, ?_, fun i => rc_ae hp hc (s3 i), fun t => ?_⟩
    · filter_upwards [rc_ae hp hc hnic, rc_ae hp hc hN.means] with y h1 h2 using ⟨h1.tame, h1.force, h1.start, h2⟩
    · refine ⟨RadialCode × Curve, inferInstance, inferInstance, Fp t, Sp, Prod.fst, measurable_fst, past_kern hp hc hN t, ?_⟩
      filter_upwards [rc_ae hp hc hnic] with y hy using ⟨rfl, sp_off hy.toPth t, sp_rem hy.toPth t⟩

/-- The threshold `p.a₀ ≤ p.r` gives `-2 < p.c`. -/
theorem low_of (hp : p.good) (hr : p.a₀ ≤ p.r) : -2 < p.c := by
  have hl : 0 < lam p.K := N17_1Fin.lam_pos (hK0' hp)
  unfold ConeProfile.c
  have h4 : 0 < p.a₀ := by
    unfold ConeProfile.a₀
    rw [N72_3Fin.period_eq (hK0' hp)]
    have := hp.1
    nlinarith
  have := div_pos (h4.trans_le hr) hl
  linarith

end Pst

/-- **`PastStep`.** -/
theorem pastStep : PastStep := fun p hp => Pst.freeStep p hp.1 (Pst.low_of hp.1 hp.2.1)

end IGBlueprint.Lib.N72_6Fin.Gra
