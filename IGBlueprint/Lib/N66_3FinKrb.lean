import IGBlueprint.Lib.N66_3FinKra
import IGBlueprint.Lib.N66_3FinKba
import IGBlueprint.Lib.N30_5FinMkEv
import IGBlueprint.Lib.N51_1FinRotDet

/-!
# Node 66.3: the record of the radial past at a fixed time

`Rh`: the code, the curve and the mean of the radial past at the time `s`, in the half-plane. `kern_rad`: the field given this record.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin (dt ht tcs read_half Tame Ctx ctx hd_conf supp_dt res_cod trace_closed arc_stp)
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N33_1Fin (hd dh dh_hd hd_dh dh_mem trn trn_harm)
open IGBlueprint.Lib.N43_5Fin (Kern harm_hvalue)
open IGBlueprint.Lib.N24_2Fin (cod measurable_cod decode_cod stp code_record)
export IGBlueprint (radialTarget)
open IGBlueprint.Lib.N49_3Fin (toH Run)
open IGBlueprint.Lib.N47_2Fin (Whole)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The past of the radial path in the half-plane. -/
def arcH (u : ℂ) (s : ℝ≥0) (r : Radial) : Curve := (r.arc s).map (diskToHalf u)

/-- The part of the half-plane which the past removes. -/
def Sr (y : (N21_1Pair.RadialCode × Curve) × HField) : Set ℂ := {z | pt z ∈ y.1.2.trace}

/-- The record of the past at the time `s`. -/
def Rh (K : ℝ) (w : Word) (hu : u ∈ H) (M : Radial → ℝ≥0 → DiskField) (s : ℝ≥0) (g : HField) : (N21_1Pair.RadialCode × Curve) × HField :=
  ((cod s (radialTarget K w u g), arcH u s (radialTarget K w u g)), Ed K hu (M (radialTarget K w u g) s))

theorem arcH_trace (hu : u ∈ H) {r : Radial} (h : Whole r) (s : ℝ≥0) : (arcH u s r).trace = toH u '' r.trace s := by
  unfold arcH
  rw [(N9_3Fin.map_facts' isCompact_univ (subset_univ _) (N59_2Fin.continuous_diskToHalf u hu).continuousOn).2.2, h.arc_trace, image_image]; rfl

theorem sr_off (hu : u ∈ H) {r : Radial} (h : Whole r) (s : ℝ≥0) (c : N21_1Pair.RadialCode) (T : HField) :
    H \ Sr ((c, arcH u s r), T) = dh u '' r.residual s := by
  have e0 : ∀ v ∈ D, toH u v = pt (dh u v) := fun v hv => by
    have := N33_1Fin.localCoord_diskToHalf (u := u) hv
    obtain ⟨z, -, hz⟩ := N49_3Fin.toH_mem_half hu hv
    rw [← this]; show _ = pt (value (toH u v)); rw [← hz]; rfl
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    have h1 : hd u z ∈ D := N33_1Fin.mem_D.2 (N51_1Fin.hd_lt hu hz)
    have h2 : dh u (hd u z) = z := dh_hd hu (N51_1Fin.sub_star hu hz)
    refine ⟨hd u z, ⟨h1, fun h3 => hz' ?_⟩, h2⟩
    show pt z ∈ (arcH u s r).trace
    rw [arcH_trace hu h]
    exact ⟨_, h3, by rw [e0 _ h1, h2]⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨dh_mem hu hv.1, fun h3 => hv.2 ?_⟩
    have h4 : pt (dh u v) ∈ (arcH u s r).trace := h3
    rw [arcH_trace hu h] at h4
    obtain ⟨v', hv', e⟩ := h4
    rw [← e0 _ hv.1] at e
    rwa [← N51_1Fin.Tre.toH_inj hu e]

theorem sr_meas {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {y : (N21_1Pair.RadialCode × Curve) × HField | Disjoint (Sr y) O} := by
  have e : {y : (N21_1Pair.RadialCode × Curve) × HField | Disjoint (Sr y) O} = (fun y => y.1.2) ⁻¹' {c | Disjoint c.trace (pt '' O)} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, Set.disjoint_left]
    constructor
    · rintro h _ h1 ⟨z, hz, rfl⟩; exact h h1 hz
    · exact fun h z h1 hz => h h1 ⟨z, hz, rfl⟩
  rw [e]
  exact (measurable_snd.comp measurable_fst) (N51_1Fin.meas_avoid (OnePoint.isOpenMap_coe _ hO))

/-- **The kernel given the radial past at a fixed time.** -/
theorem kern_rad (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∃ M : Radial → ℝ≥0 → DiskField,
    (∀ᵐ g ∂w.field K, let r := radialTarget K w u g
      Tame r ∧ Run (w.circular K u) r ∧ r.sealedMeans (w.circular K u) K 0 (w.diskConstant K u) (M r)) ∧
    ∀ s : ℝ≥0, Kern (w.field K) (Rh K w hu M s) Sr fun g => Ed K hu (M (radialTarget K w u g) s) := by
  obtain ⟨ε, M, hc⟩ := ctx hK hw hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set a := w.circular K u with ha
  set C := w.diskConstant K u with hC
  set P := w.field K with hP
  set J := diskK K 0 C a with hJ
  have hJp : IsProbabilityMeasure J := hc.data.prob
  let Φ : HField → DiskPair := fun g => (radialTarget K w u g, diskTargetField K u g)
  have hΦ : HasLawOn P Φ J := ((h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id).2.1 u hu).1.2.2.2.2.1
  have hrm : AEMeasurable (radialTarget K w u) P := measurable_fst.comp_aemeasurable hΦ.1
  have hrl : P.map (radialTarget K w u) = radial K (0 / Real.sqrt K) a := by
    have e1 : J.map Prod.fst = radial K (0 / Real.sqrt K) a := hc.data.fst
    rw [← e1, ← hΦ.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦ.1]; rfl
  have hgood : ∀ᵐ g ∂P, let r := radialTarget K w u g
      Tame r ∧ Run a r ∧ r.sealedMeans a K 0 C (M r) := by
    have h1 : ∀ᵐ r ∂radial K (0 / Real.sqrt K) a, Tame r ∧ Run a r ∧ r.sealedMeans a K 0 C (M r) := by
      filter_upwards [hc.good, hc.data.means] with r h1 h2 using ⟨h1.1, h1.2.1, h2⟩
    rw [← hrl] at h1
    exact ae_of_ae_map hrm h1
  refine ⟨M, hgood, fun s => ?_⟩
  -- the kernel for the record
  have hgp := N24_2Fin.ae_gp hc.pos hc.legal (hc.good.mono fun r hr => hr.1.life)
  obtain ⟨R, hRm, hR⟩ := N24_2Fin.exists_rm (τ := fun _ => s) hgp aemeasurable_const
  let Q : HField → IGBlueprint.Lib.RMk.Rec := fun g => (radialTarget K w u g).record a s
  have hF : AEMeasurable (fun x : DiskPair => x.1.record a s) J := by
    refine ⟨fun x => R x.1, hRm.comp measurable_fst, ?_⟩
    have h1 := hR
    rw [← hc.data.fst] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun x hx => hx.symm
  have g1 := N30_2FinA2.green_pull hΦ.1 hΦ.2 hF (hc.data.green (fun _ => s) (N21_2Fin.recordStop_const s))
  have hQm : AEMeasurable Q P := by
    have h1 : AEMeasurable (fun x : DiskPair => x.1.record a s) (P.map Φ) := by rw [hΦ.2]; exact hF
    exact h1.comp_aemeasurable hΦ.1
  have hres : ∀ᵐ g ∂P, IsOpen ((radialTarget K w u g).residual s) := hgood.mono fun g hg =>
    Metric.isOpen_ball.sdiff (isCompact_Icc.image hg.1.tip).isClosed
  have g2 := green_aff (A' := fun g => dh u '' (radialTarget K w u g).residual s) g1 (ed_meas (K := K) hu) (T := dt hu) (c := fun φ => -tcs K (dt hu φ)) (fun x φ => ed_val hu x φ)
    (hres.mono fun g hg φ => ed_cov hu hg sdiff_subset φ)
  -- the same record
  set F := Rh K w hu M s with hFd
  have hle := N42_1Fin.readSigma_le (P := P) Q
  have kn : ∀ {A : Set HField}, Known P (readSigma P Q) A → MeasurableSet[(eventuallyMeasurableSpace (readSigma P Q) (ae P))] A := fun ⟨B, hB, h⟩ => ⟨B, hB, h.mono fun _ e => propext e⟩
  have hcode : ∀ᵐ g ∂P, cod s (radialTarget K w u g) = (N21_1Pair.recordCode (Q g)).2 := hgood.mono fun g hg => (code_record hg.1.cset a s).symm
  have m1 : Measurable[(eventuallyMeasurableSpace (readSigma P Q) (ae P))] fun g => cod s (radialTarget K w u g) := fun B hB =>
    kn (N22_1Fin.known_of_factor hQm (measurable_snd.comp N21_1Pair.measurable_recordCode) hcode hB)
  have m2 : Measurable[(eventuallyMeasurableSpace (readSigma P Q) (ae P))] fun g => arcH u s (radialTarget K w u g) := by
    have hA : AEMeasurable (fun g => arcH u s (radialTarget K w u g)) P := by
      have hD := N51_1Fin.Tre.pth_of h35 hK hw hu
      have hd : N51_1Fin.Tre.Rd P (radialTarget K w u) (fun _ => s) a := ⟨hD.mR, aemeasurable_const, hD.run⟩
      exact hd.arc hu
    let c : HField → N21_1Pair.RadialCode := fun g => cod s (hrm.mk _ g)
    have hcm : Measurable c := (measurable_cod s).comp hrm.measurable_mk
    have hR := N40_4Fin.rd_of_det (P := P) hcm hA.measurable_mk (E := univ) MeasurableSet.univ
      (q := fun g => Tame (radialTarget K w u g) ∧ radialTarget K w u g = hrm.mk _ g ∧ arcH u s (radialTarget K w u g) = hA.mk _ g)
      (by filter_upwards [hgood, hrm.ae_eq_mk, hA.ae_eq_mk] with g h1 h2 h3 using ⟨h1.1, h2, h3⟩) (fun g g' h1 h2 _ e => ⟨mem_univ _, by
        have e1 : cod s (radialTarget K w u g) = cod s (radialTarget K w u g') := by rw [h1.2.1, h2.2.1]; exact e
        have e2 := congrArg N21_1Pair.decodeRadial e1
        rw [decode_cod h1.1.cset h1.1.life, decode_cod h2.1.cset h2.1.life] at e2
        rw [← h1.2.2, ← h2.2.2]
        unfold arcH
        rw [← arc_stp s (radialTarget K w u g), e2, arc_stp]⟩)
    have hcl : readSigma P c ≤ (readSigma P Q) := N26_1Fin.readSigma_mono (measurable_snd.comp N21_1Pair.measurable_recordCode) (by
      filter_upwards [hcode, hrm.ae_eq_mk] with g h1 h2
      show _ = cod s (hrm.mk _ g); rw [← h2]; exact h1.symm)
    intro B hB
    refine kn ⟨_, hcl _ (hR B hB), hA.ae_eq_mk.mono fun g hg => ?_⟩
    rw [univ_inter]
    have hg' : arcH u s (radialTarget K w u g) = hA.mk _ g := hg
    show arcH u s (radialTarget K w u g) ∈ B ↔ hA.mk _ g ∈ B
    rw [← hg']
  have m3 : Measurable[(eventuallyMeasurableSpace (readSigma P Q) (ae P))] fun g => Ed K hu (M (radialTarget K w u g) s) := fun B hB => kn (g2.2.1 B hB)
  have hFe : Measurable[(eventuallyMeasurableSpace (readSigma P Q) (ae P))] F :=
    @Measurable.prodMk HField (eventuallyMeasurableSpace (readSigma P Q) (ae P)) _ _ _ _ _ _ (@Measurable.prodMk HField (eventuallyMeasurableSpace (readSigma P Q) (ae P)) _ _ _ _ _ _ m1 m2) m3
  have s1 : readSigma P F ≤ (readSigma P Q) := N30_5FinMk.readSigma_le_of_evt (F := Q) le_rfl hle hFe
  have s2 : (readSigma P Q) ≤ readSigma P F := N26_1Fin.readSigma_mono (f := fun y : (N21_1Pair.RadialCode × Curve) × HField => N21_1Pair.decodeRecordCode a (s, y.1.1))
    ((N21_1Pair.measurable_decodeRecordCode a).comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))) (hgood.mono fun g hg => by
      show N21_1Pair.decodeRecordCode a (s, cod s (radialTarget K w u g)) = _
      rw [← code_record hg.1.cset a s]
      exact N21_1Pair.decodeRecordCode_record hg.1.cset _)
  have s3 : readSigma P F = (readSigma P Q) := le_antisymm s1 s2
  have hoff : ∀ᵐ g ∂P, H \ Sr (F g) = dh u '' (radialTarget K w u g).residual s := hgood.mono fun g hg => sr_off hu hg.2.1.whole s _ _
  have hFm : AEMeasurable F P := by
    refine ((((measurable_cod s).comp_aemeasurable hrm).prodMk ?_).prodMk g2.1)
    have hD := N51_1Fin.Tre.pth_of h35 hK hw hu
    have hd : N51_1Fin.Tre.Rd P (radialTarget K w u) (fun _ => s) a := ⟨hD.mR, aemeasurable_const, hD.run⟩
    exact hd.arc hu
  refine ⟨hFm, fun O hO _ => sr_meas hO, ?_, ⟨g2.1, fun B hB => ?_, fun φ => ?_⟩, ?_⟩
  · filter_upwards [hoff, hres] with g h1 h2
    rw [h1]
    exact (hd_conf hu |> fun _ => ed_open hu h2 sdiff_subset)
  · rw [s3]; exact g2.2.1 B hB
  · rw [s3]
    have h1 := g2.2.2 φ
    have e : (fun g => cis (Ed K hu (Φ g).2 φ)) = fun g : HField => cis (id g φ) := funext fun g => by
      show cis (Ed K hu (diskTargetField K u g) φ) = _; rw [ed_inv]; rfl
    rw [e] at h1
    filter_upwards [h1, hoff] with g h2 h3
    rw [h2, h3]
  · filter_upwards [hoff, hres, hgood] with g h1 h2 h3
    rw [h1]
    exact (ed_harm hu h2 sdiff_subset (h3.2.2 s (by rw [h3.1.life]; exact ENNReal.coe_lt_top)).2.1).1

end IGBlueprint.Lib.N66_3Fin
