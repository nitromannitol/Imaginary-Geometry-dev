import IGBlueprint.Lib.N72_6FinBnkOwn
import IGBlueprint.Lib.N72_6FinBnkTrf
import IGBlueprint.Lib.N66_3FinJnt
import IGBlueprint.Lib.N51_4FinCut
import IGBlueprint.Lib.N72_3FinRun

/-!
# Node 72.6: `BankStep`

`bank_of`: the part for every good `p` with `-2 < p.c`, without `p.c < avoid p.K`. The kernel of the disc field given the banks (`Around`) is read in the half-plane; the record is
the pair of projected banks; the mean is replaced by one which is read from the field (`ownO`). `bankStep`: the part `BankStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_1Fin (Arm sh sh_closed out_cont exists_pr exists_inv rim_closed side_rim)
open IGBlueprint.Lib.N33_1Fin (dh dh_mem)
open IGBlueprint.Lib.N51_1Fin (dt tcs)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd)

namespace Bnk
open IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint.Lib.N36_2Fin.Rad (rt)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair}

/-! ### The banks in the half-plane -/

/-- The points of two projected banks, in the frame of the path. -/
def Sc (c : Side → Curve) : Set ℂ := (fun z : ℂ => -z⁻¹) ⁻¹' sh c

theorem rim_cont (h : shape p x Z) : ContinuousOn (coverDisk Complex.I) Z.rim := h.2.2.2.1.mono (rim_closed Z)

/-- The open part, from the projected banks. -/
theorem sc_off (h : shape p x Z) {q : Curve → Curve} (hq : ∀ Z, Arm Complex.I Z → q Z = Z.map (coverOut Complex.I)) : H \ Sc (fun s => q (Z s)) = Ao Z := by
  have hc : ContinuousOn (coverOut Complex.I) Z.rim := (out_cont I_H).comp_continuousOn (rim_cont h)
  have e : ∀ s, (q (Z s)).trace = coverOut Complex.I '' (Z s).trace := fun s => by
    rw [hq _ (Lcl.arm_of h s)]; exact N62_6Fin.trace_map' (hc.mono (side_rim Z s))
  ext z
  refine and_congr_right fun hz => not_congr ?_
  show pt (-z⁻¹) ∈ (q (Z .left)).trace ∪ (q (Z .right)).trace ↔ pt z ∈ coverIn Complex.I '' Z.rim
  rw [e, e, ← image_union, ← N6_3.exchange_pt (ne0 hz)]
  constructor
  · rintro ⟨v, hv, hv'⟩
    have := congrArg exchange hv'
    rw [N3_2.exchange_exchange] at this
    exact ⟨v, hv, (N3_2.exchange_exchange _).symm.trans this⟩
  · rintro ⟨v, hv, hv'⟩; exact ⟨v, hv, congrArg exchange hv'⟩

/-- The open part, from the disc. -/
theorem ao_img : dh Complex.I '' ((fun z => -z) ⁻¹' (D \ ctr Z)) = Ao Z := by
  have key : ∀ v ∈ D, (-v ∈ ctr Z ↔ pt (dh Complex.I v) ∈ coverIn Complex.I '' Z.rim) := fun v hv => by
    have h1 : v ≠ 1 := fun h => N33_1Fin.one_sub_ne hv (by rw [h, sub_self])
    rw [← N33_1Fin.diskToHalf_pt h1]
    show pt (-v) ∈ coneProjection '' Z.rim ↔ _
    constructor
    · rintro ⟨a, ha, e⟩
      rw [N72_3Fin.cone_ng, ← N72_3Fin.ng_pt] at e
      exact ⟨a, ha, congrArg (diskToHalf Complex.I) (N72_3Fin.ng.injective e)⟩
    · rintro ⟨a, ha, e⟩
      refine ⟨a, ha, ?_⟩
      rw [N72_3Fin.cone_ng, ← N72_3Fin.ng_pt]
      exact congrArg _ (N36_2Fin.inj_toHalf I_H e)
  ext z; constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    exact ⟨dh_mem I_H (neg_D.1 h1), fun h => h2 ((key v (neg_D.1 h1)).2 h)⟩
  · rintro ⟨h1, h2⟩
    have h3 : z ∈ dh Complex.I '' D := by rw [dh_D]; exact h1
    obtain ⟨v, hv, rfl⟩ := h3
    exact ⟨v, ⟨neg_D.2 hv, fun h => h2 ((key v hv).1 h)⟩, rfl⟩

theorem ao_rem (h : shape p x Z) : Rem (Ao Z) := by
  have h0 : ∀ s, pole ∈ (Z s).trace := fun s => by rw [← (Lcl.arm_of h s).fin]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have hc : IsConnected Z.rim := (N74_1Full.isConnected_trace (A := Z .left)).union ⟨_, h0 _, h0 _⟩ (N74_1Full.isConnected_trace (A := Z .right))
  refine N66_3Fin.conn_rem (S := {z | pt z ∈ coverIn Complex.I '' Z.rim}) (T := coverIn Complex.I '' Z.rim)
    (hc.image _ ((N59_2Fin.continuous_diskToHalf _ I_H).comp_continuousOn (rim_cont h))) ⟨_, mem_image_of_mem _ (.inl (h0 .left)), ?_⟩ fun z _ => Iff.rfl
  rw [N56_9Fin.coverIn_pole I_H]
  rintro ⟨z, hz, e⟩
  have e' : z = 0 := OnePoint.coe_injective e
  exact ne0 hz e'

theorem ao_open (h : shape p x Z) : IsOpen (Ao Z) := by
  rw [← ao_img]; exact N66_3Fin.ed_open I_H ((ctr_open h).preimage continuous_neg) fun z hz => neg_D.1 hz.1

theorem sc_meas {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) : MeasurableSet {y : (Side → Curve) × HField | Disjoint (Sc y.1) O} := N66_3Fin.sb_meas hO hOH

/-! ### The space of codes -/

theorem pd_pc_ae (hp : p.good) (hc : -2 < p.c) : ∀ᵐ x ∂markedLaw p, pd (pc x) = x := by
  have ho := (N72_2Fin.marked_legal hp hc).1
  have hK : 0 < p.K := by linarith [hp.1]
  have h1 := RepDisk.ae_cont (μ := -p.b / Real.sqrt p.K) hK ho
  rw [← ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK).2 (N72_2Fin.markedWord p) ho).1.1] at h1
  exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun x hx => N24_2Fin.pd_pc hx

theorem map_pd (hp : p.good) (hc : -2 < p.c) : (Pc p).map pd = markedLaw p := by
  unfold Pc
  rw [Measure.map_map measurable_pd measurable_pc]
  exact (Measure.map_congr (g := id) (pd_pc_ae hp hc)).trans Measure.map_id

theorem codes_ae (hp : p.good) (hc : -2 < p.c) {q : DiskPair → Prop} (h : ∀ᵐ x ∂markedLaw p, q x) : ∀ᵐ y ∂Pc p, q (pd y) := by
  rw [← map_pd hp hc] at h
  exact ae_of_ae_map measurable_pd.aemeasurable h

/-! ### The part -/

/-- **`BankStep` for one profile**, without `p.c < avoid p.K`. -/
theorem bank_of (hp : p.good) (hc : -2 < p.c) (hK : N72_8Fin.KnownClause p) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hT : ∃ T, Around p T) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (F : Cp → Y) (S : Y → Set ℂ) (T₀ : Cp → HField) (e : Y → BankPair), Measurable e ∧
      KernO (Pc p) (fun y => Eh p.K y.2) F S T₀ ∧ Recovers (Pc p) (fun y => Eh p.K y.2) F ∧
      ∀ᵐ y ∂Pc p, e (F y) = bc p y ∧ H \ S (F y) = Ao (bc p y) ∧ Rem (H \ S (F y)) := by
  obtain ⟨T, hA⟩ := hT
  have hG := eh_gff hp hc
  have hh : Measurable fun y : Cp => Eh p.K y.2 := hG.2.1
  have hmap := map_pd hp hc
  have hSb : ∀ᵐ y ∂Pc p, shape p (pd y) (bc p y) := codes_ae hp hc hS
  obtain ⟨-, f, hf, hfZ⟩ := hK
  -- the banks are read from the field
  have hsg : ∀ x : DiskPair, p.signed x = x.2 + p.signed (default, 0) := fun x => by
    show x.2 + _ = x.2 + (0 + _); rw [zero_add]
  have hZ : AEMeasurable (banks p) (markedLaw p) := by
    refine ⟨fun x => f (x.2 + p.signed (default, 0)), hf.comp ((N25_2.measurable_add_fld _).comp measurable_snd), ?_⟩
    filter_upwards [hfZ] with x h1; rw [← h1, hsg x]
  obtain ⟨q, hq, hq'⟩ := exists_pr I_H
  obtain ⟨i, hi, hi'⟩ := exists_inv I_H
  have hqm : Measurable fun (z : BankPair) (s : Side) => q (z s) := Measurable.of_eval fun s => hq.comp (measurable_pi_apply s)
  have him : Measurable fun (c : Side → Curve) => (fun s => i (c s) : BankPair) := Measurable.of_eval fun s => hi.comp (measurable_pi_apply s)
  have hinv : ∀ᵐ y ∂Pc p, (fun s => i (q (bc p y s)) : BankPair) = bc p y := hSb.mono fun y hy => funext fun s => by
    rw [hq' _ (Lcl.arm_of hy s), hi' _ (Lcl.arm_of hy s)]
  have hRz : Recovers (Pc p) (fun y => Eh p.K y.2) fun y (s : Side) => q (bc p y s) := by
    refine ⟨hh.aemeasurable, fun g s => q (f (Ih p.K g + p.signed (default, 0)) s), hqm.comp (hf.comp ((N25_2.measurable_add_fld _).comp ih_meas)), ?_⟩
    filter_upwards [codes_ae hp hc hfZ] with y h1
    funext s
    rw [ih_eh]
    have h2 : p.signed (pd y) = y.2 + p.signed (default, 0) := hsg (pd y)
    rw [← h2, h1]; rfl
  -- the kernel in the half-plane
  have hF0 : AEMeasurable (fun x => (banks p x, T x)) (markedLaw p) := hZ.prodMk hA.green.1
  have g0 := N30_2FinA2.green_pull measurable_pd.aemeasurable hmap hF0 hA.green
  have g1 := N66_3Fin.green_aff (A' := fun y => Ao (bc p y)) g0 (eh_meas (K := p.K)) (T := fun φ => rt π (dt I_H φ)) (c := fun φ => -tcs p.K (dt I_H φ))
    (fun x φ => eh_val x φ) (hSb.mono fun y hy φ => (eh_cov (ctr_open hy) sdiff_subset φ).trans (by rw [ao_img]))
  have hoff : ∀ᵐ y ∂Pc p, H \ Sc (fun s => q (bc p y s)) = Ao (bc p y) := hSb.mono fun y hy => sc_off hy hq'
  have hσ : readSigma (Pc p) (fun y => (banks p (pd y), T (pd y))) = readSigma (Pc p) fun y => ((fun s => q (bc p y s) : Side → Curve), Eh p.K (T (pd y))) := by
    refine le_antisymm ?_ ?_
    · refine N26_1Fin.readSigma_mono (f := fun y : (Side → Curve) × HField => ((fun s => i (y.1 s) : BankPair), Ih p.K y.2))
        ((him.comp measurable_fst).prodMk (ih_meas.comp measurable_snd)) ?_
      filter_upwards [hinv] with y h1
      exact Prod.ext h1 (ih_eh _)
    · exact N26_1Fin.readSigma_mono (f := fun y : BankPair × DiskField => ((fun s => q (y.1 s) : Side → Curve), Eh p.K y.2))
        ((hqm.comp measurable_fst).prodMk (eh_meas.comp measurable_snd)) (ae_of_all _ fun _ => rfl)
  rw [hσ] at g1
  have hZc : AEMeasurable (fun y => bc p y) (Pc p) := by
    have h1 : AEMeasurable (banks p) ((Pc p).map pd) := by rw [hmap]; exact hZ
    exact h1.comp_aemeasurable measurable_pd.aemeasurable
  have k : KernO (Pc p) (fun y => Eh p.K y.2) (fun y => ((fun s => q (bc p y s) : Side → Curve), Eh p.K (T (pd y)))) (fun y => Sc y.1) fun y => Eh p.K (T (pd y)) := by
    refine ⟨(hqm.comp_aemeasurable hZc).prodMk g1.1, fun O hO hOH => sc_meas hO hOH, ?_, ?_, ?_⟩
    · filter_upwards [hoff, hSb] with y h1 h2
      rw [h1]; exact ao_open h2
    · exact N26_1Fin.greenGiven_congr g1 (ae_of_all _ fun _ => rfl) (hoff.mono fun y hy => hy.symm)
    · filter_upwards [hoff, hSb, codes_ae hp hc hA.harm] with y h1 h2 h3
      rw [h1, ← ao_img]; exact eh_harm (ctr_open h2) sdiff_subset h3
  -- the mean which is read from the field
  obtain ⟨M, -, kM, hRm⟩ := ownO (S₀ := Sc) (mh_mean p) hG k hRz
  have hb1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hb2 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hb3 : StandardBorelSpace (Side → Curve) := StandardBorelSpace.pi_countable
  refine ⟨(Side → Curve) × HField, inferInstance, inferInstance, fun y => (fun s => q (bc p y s), M y), fun y => Sc y.1, M, fun y s => i (y.1 s),
    him.comp measurable_fst, kM, N51_4Fin.recovers_prod hRz hRm, ?_⟩
  filter_upwards [hinv, hoff, hSb] with y h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  show Rem (H \ Sc fun s => q (bc p y s))
  rw [h2]; exact ao_rem h3

end Bnk

/-- **The part `BankStep` of `GraphStep`.** -/
theorem bankStep : Gra.BankStep := fun _ hp hK hS hT => Bnk.bank_of hp.1 (N72_3Fin.low hp) hK hS hT

end IGBlueprint.Lib.N72_6Fin
