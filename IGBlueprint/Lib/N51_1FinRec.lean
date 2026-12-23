import IGBlueprint.Lib.N51_1FinOff
import IGBlueprint.Lib.N24_2FinRm
import IGBlueprint.Lib.N34_5FinPrjRec
import IGBlueprint.Lib.N35_2FinLast

/-!
# Node 51.1: the coded record of the radial path at a stop, with its windows

`cut_pack`: at a stop there is a standard Borel record `Z` with the conditional law of the rest of the path and of the field.
`dW` is the domain of the target, `oW` the disc off its closure, `rW` the disc off the trace. `rec_spl`: the splitting used in
`given_off`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N32_3Fin (Parts)

/-- The coded record: the time and the code of the stopped path. -/
abbrev Rcd := RadialRecordCode

def dW (z : Rcd) : Window := win (dm z.1 z.2)
def rW (z : Rcd) : Window := win ((decodeRadial z.2).residual z.1)
def oW (z : Rcd) : Window := win (D \ closure (dm z.1 z.2))

theorem points_win {S : Set ℂ} (h : IsOpen S) : points (win S) = S := h.interior_eq

theorem points_dW (z : Rcd) : points (dW z) = dm z.1 z.2 := points_win (dm_open _ _)
theorem points_oW (z : Rcd) : points (oW z) = D \ closure (dm z.1 z.2) := points_win (Metric.isOpen_ball.sdiff isClosed_closure)

theorem meas_dm {B : Set ℂ} (hB : IsCompact B) : MeasurableSet {z : Rcd | B ⊆ dm z.1 z.2} :=
  (measurableSet_dm2 hB).preimage (f := fun z : Rcd => (z.2, z.1)) (measurable_snd.prodMk measurable_fst)

theorem meas_dW : Measurable dW := N34_5FinPrj.meas_of_sub fun B hB => by
  simp only [points_dW]; exact meas_dm hB

theorem meas_oW : Measurable oW := N34_5FinPrj.meas_of_sub fun B hB => by
  simp only [points_oW]
  obtain ⟨Q, hQ, hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  by_cases hBD : B ⊆ D
  swap
  · have : {a : Rcd | B ⊆ D \ closure (dm a.1 a.2)} = ∅ := eq_empty_of_forall_notMem fun a ha => hBD fun x hx => (ha hx).1
    rw [this]; exact .empty
  have e : {a : Rcd | B ⊆ D \ closure (dm a.1 a.2)} = ⋃ n : ℕ, ⋂ p ∈ Q ∩ Metric.thickening (1 / ((n : ℝ) + 1)) B, {a | {p} ⊆ dm a.1 a.2}ᶜ := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_compl_iff, singleton_subset_iff]
    constructor
    · intro h
      obtain ⟨δ, hδ, h1⟩ := hB.exists_thickening_subset_open (isClosed_closure.isOpen_compl (s := closure (dm a.1 a.2)))
        fun x hx => (h hx).2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact ⟨n, fun p hp hpd => h1 (Metric.thickening_mono hn.le _ hp.2) (subset_closure hpd)⟩
    · rintro ⟨n, h⟩ x hx
      refine ⟨hBD hx, fun hxc => ?_⟩
      have h1 : Metric.thickening (1 / ((n : ℝ) + 1)) B ∈ 𝓝 x := Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening (by positivity) _ hx)
      obtain ⟨y, hy, hyd⟩ := mem_closure_iff_nhds.1 hxc _ h1
      obtain ⟨p, hp, hpQ⟩ := hd.inter_open_nonempty _ (Metric.isOpen_thickening.inter (dm_open a.1 a.2)) ⟨y, hy, hyd⟩
      exact h p ⟨hpQ, hp.1⟩ hp.2
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.biInter (hQ.mono inter_subset_left) fun p _ => (meas_dm isCompact_singleton).compl

/-- The component of the target and the rest of the complement of the trace. -/
theorem rec_spl (z : Rcd) (hc : IsClosed ((decodeRadial z.2).trace z.1))
    (hd : dm z.1 z.2 = connectedComponentIn (D \ (decodeRadial z.2).trace z.1) 0) :
    ZBAdmissible (rW z) ∧ Spl (rW z) (oW z) (dW z) := by
  have hO : IsOpen ((decodeRadial z.2).residual z.1) := Metric.isOpen_ball.sdiff hc
  have hr : points (rW z) = (decodeRadial z.2).residual z.1 := points_win hO
  have hdr : dm z.1 z.2 ⊆ (decodeRadial z.2).residual z.1 := by rw [hd]; exact connectedComponentIn_subset _ _
  have hA : IsOpen ((decodeRadial z.2).residual z.1 \ dm z.1 z.2) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h1 : IsOpen (connectedComponentIn ((decodeRadial z.2).residual z.1) x) := hO.connectedComponentIn
    filter_upwards [h1.mem_nhds (mem_connectedComponentIn hx.1)] with y hy
    refine ⟨connectedComponentIn_subset _ _ hy, fun hyd => hx.2 ?_⟩
    rw [hd] at hyd ⊢
    have e1 := connectedComponentIn_eq hy
    have e2 := connectedComponentIn_eq hyd
    show x ∈ connectedComponentIn ((decodeRadial z.2).residual z.1) 0
    rw [show connectedComponentIn ((decodeRadial z.2).residual z.1) 0 = connectedComponentIn ((decodeRadial z.2).residual z.1) x from e2.trans e1.symm]
    exact mem_connectedComponentIn hx.1
  refine ⟨InteractingSLE.GFF.zbAdmissible_mono (fun x hx => ?_) N31_1Fin.dwin_adm, ⟨win ((decodeRadial z.2).residual z.1 \ dm z.1 z.2), ?_, ?_⟩, ?_⟩
  · exact (points_win Metric.isOpen_ball : points dWin = D).symm.subset (hr.subset hx).1
  · rw [hr, points_win hA, points_dW, sdiff_union_of_subset hdr]
  · rw [points_win hA, points_dW]; exact disjoint_sdiff_left
  · rw [points_oW, points_dW]
    exact disjoint_left.2 fun x hx hx' => hx.2 (subset_closure hx')

section Cod
variable {r : Radial}

theorem tip_stp {s t : ℝ≥0} (h : s ≤ t) (r : Radial) : (stp t r).tip s = r.tip s := by
  show radialInv (stp t r).W s (cis ((stp t r).W s)) = radialInv r.W s (cis (r.W s))
  rw [stp_W h, show radialInv (stp t r).W s = radialInv r.W s from inv_stp h r]

theorem trace_stp (t : ℝ≥0) (r : Radial) : (stp t r).trace t = r.trace t :=
  image_congr fun s hs => tip_stp hs.2 r

theorem res_cod (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (t : ℝ≥0) : (decodeRadial (cod t r)).residual t = r.residual t := by
  rw [decode_cod h hl]
  unfold Radial.residual
  rw [trace_stp]

theorem trace_closed (hl : r.life = ⊤) (h : r.valid) (t : ℝ≥0) : IsClosed (r.trace t) := by
  have h1 : ContinuousOn r.tip (Icc 0 t) := h.1.mono fun s _hs => by
    show (s : ℝ≥0∞) < r.life
    rw [hl]; exact ENNReal.coe_lt_top
  exact (isCompact_Icc.image_of_continuousOn h1).isClosed

end Cod

/-- Another code of the record. -/
theorem given_code {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω}
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) {F' : Ω → X'} (hF' : AEMeasurable F' P) {e : X → X'} {d : X' → X}
    (he : Measurable e) (hd : Measurable d) (h1 : ∀ᵐ ω ∂P, F' ω = e (F ω)) (h2 : ∀ᵐ ω ∂P, d (F' ω) = F ω) :
    Given P F' G (fun z => K (d z)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  have hm : (P.map F').map d = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hF']
    exact Measure.map_congr h2
  refine ⟨hF', a2, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [← hm] at a3; exact a3.comp_measurable hd
  · rw [← hm] at a4; exact ae_of_ae_map hd.aemeasurable a4
  · have e1 : (F' ⁻¹' A : Set Ω) =ᵐ[P] F ⁻¹' (e ⁻¹' A) := h1.mono fun ω hω => propext (by
      show F' ω ∈ A ↔ e (F ω) ∈ A
      rw [hω])
    have e2 : ({ω | F' ω ∈ A ∧ G ω ∈ B} : Set Ω) =ᵐ[P] {ω | F ω ∈ e ⁻¹' A ∧ G ω ∈ B} := h1.mono fun ω hω => propext (by
      show F' ω ∈ A ∧ _ ↔ e (F ω) ∈ A ∧ _
      rw [hω])
    rw [measure_congr e2, a5 _ B (he hA) hB, Measure.restrict_congr_set e1]
    exact lintegral_congr_ae (ae_restrict_of_ae (h2.mono fun ω hω => by show _ = K (d (F' ω)) B; rw [hω]))

section Pack
variable {K C : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField}

/-- **The record at a stop.** -/
theorem cut_pack (hK : 0 < K) (h : N21_2Fin.KernelData K 0 C (diskK K 0 C) a M) (ha : a.legal) (hs : a.strength K = 0)
    (hl : ∀ᵐ r ∂radial K (0 / Real.sqrt K) a, r.life = ⊤) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial K (0 / Real.sqrt K) a) Radial.past τ) :
    ∃ Z : DiskPair → Rcd, Measurable Z ∧ (∀ᵐ x ∂diskK K 0 C a, Z x = (τ x.1, cod (τ x.1) x.1)) ∧
      (∀ φ : DiskTest, (diskK K 0 C a)[fun x : DiskPair => cis (x.2 φ) | observed Z] =ᵐ[diskK K 0 C a]
        fun x => charGaussian (M x.1 (τ x.1) φ) (greenCov (points (rW (Z x))) φ φ)) ∧
      Given (diskK K 0 C a) Z (fun x => (x.1.rest (τ x.1), x.1.rechart 0 (chi K) 0 (τ x.1) x.2))
        (fun z => diskK K 0 C ((decodeRadial z.2).atCut a z.1)) := by
  have hP := h.prob
  have hg := ae_gp hK ha hl
  obtain ⟨R, hRm, hR⟩ := exists_rm hg hτ.1
  have hZm : Measurable fun x : DiskPair => recordCode (R x.1) := measurable_recordCode.comp (hRm.comp measurable_fst)
  have hgP := ae_pair h.fst hg
  have hRP := ae_pair h.fst hR
  have hvP := ae_pair h.fst ((ae_radial_valid_all (μ := 0 / Real.sqrt K) hK ha.1).mono fun r hr => hr.1)
  have hZ : ∀ᵐ x ∂diskK K 0 C a, recordCode (R x.1) = (τ x.1, cod (τ x.1) x.1) := by
    filter_upwards [hgP, hRP] with x h1 h2
    rw [h2]
    exact Prod.ext rfl (code_record h1.cset a _)
  have hdec : ∀ᵐ x ∂diskK K 0 C a, decodeRecordCode a (recordCode (R x.1)) = x.1.record a (τ x.1) := by
    filter_upwards [hgP, hRP] with x h1 h2
    rw [h2]; exact decodeRecordCode_record h1.cset _
  have hen : ∀ᵐ x ∂diskK K 0 C a, recordCode (R x.1) = recordCode (x.1.record a (τ x.1)) := hRP.mono fun x hx => by rw [hx]
  refine ⟨fun x => recordCode (R x.1), hZm, hZ, fun φ => ?_, ?_⟩
  · have e : readSigma (diskK K 0 C a) (fun x : DiskPair => x.1.record a (τ x.1)) =
        readSigma (diskK K 0 C a) fun x : DiskPair => recordCode (R x.1) :=
      le_antisymm (N42_1Fin.readSigma_mono_of (measurable_decodeRecordCode a) (hdec.mono fun _ h => h.symm))
        (N42_1Fin.readSigma_mono_of measurable_recordCode hen)
    have h1 := (h.green τ hτ).2.2 φ
    rw [e] at h1
    have h2 := N42_1Fin.condExp_readSigma (P := diskK K 0 C a) hZm (int_cis (P := diskK K 0 C a) (f := fun x : DiskPair => x.2 φ) ((measurable_distOn_apply φ).comp measurable_snd))
    refine h2.symm.trans (h1.trans ?_)
    filter_upwards [hgP, hZ, hvP] with x h3 h4 h5
    have h5 : points (rW (recordCode (R x.1))) = x.1.residual (τ x.1) := by
      rw [h4]
      refine (points_win ?_).trans (res_cod h3.cset h3.life _)
      show IsOpen ((decodeRadial (cod (τ x.1) x.1)).residual (τ x.1))
      rw [res_cod h3.cset h3.life]
      exact Metric.isOpen_ball.sdiff (trace_closed h3.life h5 _)
    rw [h5]
  · have h1 := h.given τ hτ
    rw [hs] at h1
    exact given_code h1 hZm.aemeasurable measurable_recordCode (measurable_decodeRecordCode a) hen hdec

end Pack

end IGBlueprint.Lib.N51_1Fin
