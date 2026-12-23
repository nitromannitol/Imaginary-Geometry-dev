import IGBlueprint.Lib.N48_2FinBwd
import IGBlueprint.Lib.N48_2FinSel
import IGBlueprint.Lib.N4_6RandomEdge
import IGBlueprint.Lib.N34_5FinDskRead
import IGBlueprint.Lib.N34_5FinDsk

/-!
# Node 48.2: the piece and the charts are measurable

`prj_meas`, `arl_meas`: the chart of a random disk. `ee_null`, `ee_known`: the event. `aa_meas`: the piece. `ps_meas`, `bt_meas`: the chart of the label.
`dw_meas`: the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr side_meas measStep)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp prj arl)
open IGBlueprint.Lib.N36_2Fin.Fie (Bw act_read)

section Lens
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {l : Ω → Lens}

theorem codes_self (l : Lens) : N34_5FinDsk.Codes l.chartCode.2 l :=
  ⟨fun _ hζ => ite_eq_left (subset_closure (mem_image_of_mem pt hζ)), rfl⟩

theorem prj_meas (hc : AEMeasurable (fun ω => (l ω).chartCode) μ) (hv : ∀ᵐ ω ∂μ, (l ω).valid) (z : ℂ) {w : ℂ} (hw : w ∈ H) :
    AEMeasurable (fun ω => prj (l ω) z w) μ := by
  have h1 : Measurable fun c : Window × SphereMap × ℝ => Complex.exp (N34_5FinDsk.Lr c.2 w) + z :=
    (Complex.measurable_exp.comp ((N34_5FinDsk.meas_Lr w).comp measurable_snd)).add_const z
  refine (h1.comp_aemeasurable hc).congr ?_
  filter_upwards [hv] with ω h
  show Complex.exp (N34_5FinDsk.Lr (l ω).chartCode.2 w) + z = prj (l ω) z w
  rw [N34_5FinDsk.Lr_eq h (codes_self _) hw]; rfl

theorem arl_meas (hc : AEMeasurable (fun ω => (l ω).chartCode) μ) (hv : ∀ᵐ ω ∂μ, (l ω).valid) {w : ℂ} (hw : w ∈ H) :
    AEMeasurable (fun ω => arl (l ω) w) μ := by
  have h1 : Measurable fun c : Window × SphereMap × ℝ => (N34_5FinDsk.Lr c.2 w).im + N34_5FinDsk.Ar c.2 w :=
    (Complex.measurable_im.comp ((N34_5FinDsk.meas_Lr w).comp measurable_snd)).add ((N34_5FinDsk.meas_Ar w).comp measurable_snd)
  refine (h1.comp_aemeasurable hc).congr ?_
  filter_upwards [hv] with ω h
  show (N34_5FinDsk.Lr (l ω).chartCode.2 w).im + N34_5FinDsk.Ar (l ω).chartCode.2 w = arl (l ω) w
  rw [N34_5FinDsk.Lr_eq h (codes_self _) hw, N34_5FinDsk.Ar_eq h (codes_self _) hw]; rfl

/-- The inverse chart at a random point. -/
theorem inv_meas (hc : AEMeasurable (fun ω => (l ω).chartCode) μ) (hv : ∀ᵐ ω ∂μ, (l ω).valid) (z : ℂ)
    (hf : ∀ᵐ ω ∂μ, SupercriticalConformalCovariance.IsConformalBijection (localCoord ((l ω).chartAt z)) H (points ((l ω).window z)))
    {y : Ω → ℂ} (hy : AEMeasurable y μ) (hyV : ∀ᵐ ω ∂μ, y ω ∈ points ((l ω).window z)) :
    AEMeasurable (fun ω => invFunOn (localCoord ((l ω).chartAt z)) H (y ω)) μ :=
  rnd_inv (F := fun ω => localCoord ((l ω).chartAt z)) (V := fun ω => points ((l ω).window z))
    (fun _ hw => (prj_meas hc hv z hw).congr (hv.mono fun _ h => (prj_eq h hw).symm)) hy hyV hf

/-- The label is measurable. -/
theorem lb_meas (hc : AEMeasurable (fun ω => (l ω).chartCode) μ) (hv : ∀ᵐ ω ∂μ, (l ω).valid) (z : ℂ)
    (hf : ∀ᵐ ω ∂μ, SupercriticalConformalCovariance.IsConformalBijection (localCoord ((l ω).chartAt z)) H (points ((l ω).window z)))
    {v : ℂ} (hyV : ∀ᵐ ω ∂μ, v ∈ points ((l ω).window z)) : AEMeasurable (fun ω => lb (l ω) z v) μ :=
  (inv_meas hc hv z hf aemeasurable_const hyV).inv.neg

/-- A curve up to a random label. -/
theorem byLabel_meas {B : Ω → Curve} {ℓ : Ω → ℂ} (hB : AEMeasurable B μ) (hℓ : AEMeasurable ℓ μ) : AEMeasurable (fun ω => (B ω).byLabel (ℓ ω)) μ := by
  have h1 : Measurable fun w : ℂ => (ContinuousMap.const _ (pt w) : RawCurve) := by
    exact (ContinuousMap.continuous_const'.measurable).comp (OnePoint.continuous_coe.measurable)
  have h2 := N4_6RandomEdge.measurable_through_edge.comp_aemeasurable (hB.prodMk (h1.comp_aemeasurable hℓ))
  refine h2.congr (ae_of_all _ fun ω => ?_)
  show (B ω).through (range _) = (B ω).through {pt (ℓ ω)}
  congr 1
  ext x
  simp [eq_comm]

end Lens

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

theorem ee_iff {b i m : ℕ} {h : PlaneField} : h ∈ EE K b q L R i m ↔ q m ∈ points (Bw (dual K) (q b) q L R i h) := by
  unfold Bw EE
  by_cases h0 : h ∈ act (dual K) (q b) q i
  · rw [ite_eq_left h0]; exact ⟨fun h1 => h1.2, fun h1 => ⟨h0, h1⟩⟩
  · rw [ite_eq_right h0]; exact ⟨fun h1 => absurd h1.1 h0, fun h1 => absurd h1 (notMem_empty _)⟩

theorem dw_points {b i m : ℕ} {h : PlaneField} (S : Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h)
    (lb (lE K b q L R i h) (q i) (q m))) (hE : h ∈ EE K b q L R i m) :
    points (Dw K G b q L R i m h) = Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h) := by
  unfold Dw; rw [ite_eq_left hE]; exact S.dm_open.interior_eq

/-- The law on the event. -/
abbrev PE (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) : Measure PlaneField := (plaw (sd (dual K))).restrict (EE K b q L R i m)

theorem pe_ac (b i m : ℕ) : PE K b q L R i m ≪ lawAt (dual K) (q b) q i :=
  (Measure.restrict_mono (fun _ h => h.1) le_rfl).absolutelyContinuous

namespace Env
variable (E : Env K G F q L R)
include E

/-- The event is read from the walls at the mark `i`. -/
theorem ee_read (b i m : ℕ) : Recovers (plaw (sd (dual K))) (wal L R i) fun h => decide (h ∈ EE K b q L R i m) := by
  obtain ⟨h1, f, hf, hfe⟩ := (act_read (E.base b) E.ver (E.fine_ae b) i).2.1
  have hm : MeasurableSet {V : Window | q m ∈ points V} := by
    simpa only [singleton_subset_iff] using N4_7Inv.measurableSet_compact_sub (isCompact_singleton (x := q m))
  refine ⟨h1, fun w => decide (q m ∈ points (f w)), measurable_to_bool ?_, ?_⟩
  · have : (fun w => decide (q m ∈ points (f w))) ⁻¹' {true} = f ⁻¹' {V : Window | q m ∈ points V} := by ext w; simp
    rw [this]; exact hf hm
  · filter_upwards [hfe] with h hh
    rw [decide_eq_decide, ee_iff, ← hh]

theorem ee_null (b i m : ℕ) : NullMeasurableSet (EE K b q L R i m) (plaw (sd (dual K))) := by
  obtain ⟨h1, f, hf, hfe⟩ := E.ee_read b i m
  have h2 := (hf.comp_aemeasurable h1).congr hfe
  have h3 := h2.nullMeasurableSet_preimage (measurableSet_singleton true)
  have : (fun h => decide (h ∈ EE K b q L R i m)) ⁻¹' {true} = EE K b q L R i m := by ext h; simp
  rwa [this] at h3

/-- What holds at almost every field of the event. -/
theorem pe_ae {b i m : ℕ} {p : PlaneField → Prop} : (∀ᵐ h ∂PE K b q L R i m, p h) ↔ ∀ᵐ h ∂plaw (sd (dual K)), h ∈ EE K b q L R i m → p h :=
  ae_restrict_iff'₀ (E.ee_null b i m)

theorem pe_mem (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, h ∈ EE K b q L R i m := E.pe_ae.2 (ae_of_all _ fun _ h => h)

theorem pe_sc (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m,
    Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) :=
  E.pe_ae.2 ((E.sc_all b i).mono fun _ h => h m)

theorem code_meas (b i : ℕ) : AEMeasurable (fun h => (lE K b q L R i h).chartCode) (lawAt (dual K) (q b) q i) := by
  have h := ((E.base b).cells i (q b)).1
  rw [← N34_5FinPrj.lawAt_eq (E.base b) i] at h
  obtain ⟨h1, f, hf, hfe⟩ := h
  exact (hf.comp_aemeasurable h1).congr hfe

theorem pe_code (b i m : ℕ) : AEMeasurable (fun h => (lE K b q L R i h).chartCode) (PE K b q L R i m) := (E.code_meas b i).mono_ac (pe_ac b i m)

theorem pe_val (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, (lE K b q L R i h).valid := (E.pe_sc b i m).mono fun _ S => S.val

/-- **The piece is measurable.** -/
theorem aa_meas (b i m : ℕ) : AEMeasurable (AA K G b q L R i m) (PE K b q L R i m) := by
  have h1 : AEMeasurable (cB K G b q L R i) (PE K b q L R i m) :=
    (N48_1Fin.meas_pairG E.fill.meas).comp_aemeasurable ((E.given_gG b i).2.1.mono_ac (pe_ac b i m))
  exact byLabel_meas h1 (lb_meas (E.pe_code b i m) (E.pe_val b i m) (q i) ((E.pe_sc b i m).mono fun _ S => S.conf)
    ((E.pe_sc b i m).mono fun _ S => S.mark))

theorem pe_cut (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m, Cut (AA K G b q L R i m h) := (E.pe_sc b i m).mono fun _ S => S.cut

theorem jc_meas (b i m : ℕ) {w : ℂ} (hw : w ∈ H) : AEMeasurable (fun h => Jc (AA K G b q L R i m h) w) (PE K b q L R i m) :=
  (Fc_meas (E.aa_meas b i m) (E.pe_cut b i m) aemeasurable_const (ae_of_all _ fun _ => hw)).inv.neg

/-- **The chart of the label is measurable.** -/
theorem ps_meas (b i m : ℕ) {w : ℂ} (hw : w ∈ H) :
    AEMeasurable (fun h => Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) w) (PE K b q L R i m) := by
  have h1 := rnd_val (F := fun h => prj (lE K b q L R i h) (q i)) (fun z hz => prj_meas (E.pe_code b i m) (E.pe_val b i m) (q i) hz) (E.jc_meas b i m hw)
    ((E.pe_sc b i m).mono fun _ S => S.jc_mem hw) ((E.pe_val b i m).mono fun _ hv => (prj_diff hv).continuousOn)
  exact h1.congr ((E.pe_sc b i m).mono fun _ S => (S.ps_eq hw).symm)

theorem at_meas (b i m : ℕ) {w : ℂ} (hw : w ∈ H) :
    AEMeasurable (fun h => At (lE K b q L R i h) (AA K G b q L R i m h) w) (PE K b q L R i m) := by
  have h1 := rnd_val (F := fun h => arl (lE K b q L R i h)) (fun z hz => arl_meas (E.pe_code b i m) (E.pe_val b i m) hz) (E.jc_meas b i m hw)
    ((E.pe_sc b i m).mono fun _ S => S.jc_mem hw) ((E.pe_val b i m).mono fun _ hv => (prj_lift (z := 0) hv).1)
  have h2 := Fc_meas (E.aa_meas b i m) (E.pe_cut b i m) aemeasurable_const (ae_of_all _ fun _ => hw)
  have h3 := Ac_meas (E.aa_meas b i m) (E.pe_cut b i m) aemeasurable_const (ae_of_all _ fun _ => hw)
  exact h1.add (h3.sub ((Complex.measurable_arg.comp_aemeasurable h2).const_mul 2))

theorem bt_meas (b i m : ℕ) {w : ℂ} (hw : w ∈ H) :
    AEMeasurable (fun h => Bt (dual K) (lE K b q L R i h) (AA K G b q L R i m h) w) (PE K b q L R i m) :=
  ((E.at_meas b i m hw).const_mul _).sub_const _

/-- **The domain is measurable.** -/
theorem dw_meas (b i m : ℕ) : AEMeasurable (Dw K G b q L R i m) (plaw (sd (dual K))) := by
  have hE := E.ee_null b i m
  suffices h1 : AEMeasurable (Dw K G b q L R i m) (PE K b q L R i m) by
    have h2 : AEMeasurable (Dw K G b q L R i m) ((plaw (sd (dual K))).restrict (EE K b q L R i m)ᶜ) := by
      refine (aemeasurable_const (b := (⊥ : Window))).congr ?_
      filter_upwards [ae_restrict_mem₀ hE.compl] with h hh
      exact (ite_eq_right hh).symm
    have h3 := aemeasurable_union_iff.2 ⟨h1, h2⟩
    rwa [union_compl_self, Measure.restrict_univ] at h3
  -- the disk and the past of the mark
  have hB : AEMeasurable (Bw (dual K) (q b) q L R i) (PE K b q L R i m) := by
    obtain ⟨h1, f, hf, hfe⟩ := (act_read (E.base b) E.ver (E.fine_ae b) i).2.1
    exact ((hf.comp_aemeasurable h1).congr hfe).mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hO : AEMeasurable (fun h => (ctr (dual K) h).openSide (q m) .left) (PE K b q L R i m) :=
    (side_meas E.flow E.ver ((E.base m).left m).2 ((E.base m).right m).2 measStep .left).2.mono_ac Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨z, hz, hd⟩ := exists_dH
  have hX := N2_3.measurable_wcode.comp_aemeasurable (N2_3.measurable_inf_window.comp_aemeasurable (hB.prodMk hO))
  have hc : AEMeasurable (fun h => N2_3.wcode (Dw K G b q L R i m h)) (PE K b q L R i m) := by
    refine aemeasurable_pi_iff.2 fun j => ?_
    by_cases hj : (N2_3.dBall j).Nonempty
    swap
    · refine (aemeasurable_const (b := true)).congr (ae_of_all _ fun h => ?_)
      show true = decide _
      rw [not_nonempty_iff_eq_empty.1 hj]; simp
    obtain ⟨T, hT⟩ : ∃ T : Set PlaneField, T = {h | N2_3.wcode (Bw (dual K) (q b) q L R i h ⊓ (ctr (dual K) h).openSide (q m) .left) j = true} ∩
        ⋃ n, {h | Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) (z n) ∈ N2_3.dBall j} := ⟨_, rfl⟩
    have hN : NullMeasurableSet T (PE K b q L R i m) := by
      rw [hT]
      refine (((measurable_pi_apply j).comp_aemeasurable hX).nullMeasurableSet_preimage (measurableSet_singleton true)).inter
        (.iUnion fun n => (E.ps_meas b i m (hz n)).nullMeasurableSet_preimage Metric.isOpen_ball.measurableSet)
    have hN' := N32_3Fin.aem_decide hN
    refine hN'.congr ?_
    filter_upwards [E.pe_sc b i m, E.pe_mem b i m] with h S hE'
    have e1 : points (Dw K G b q L R i m h) = Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h) := dw_points S hE'
    have e2 : points (Bw (dual K) (q b) q L R i h ⊓ (ctr (dual K) h).openSide (q m) .left) =
        points ((lE K b q L R i h).window (q i)) ∩ points ((ctr (dual K) h).openSide (q m) .left) := by
      unfold Bw; rw [ite_eq_left hE'.1]; rfl
    show decide _ = decide _
    rw [decide_eq_decide]
    have e3 : ∀ V : Window, N2_3.wcode V j = true ↔ N2_3.dBall j ⊆ points V := fun V => by show decide _ = true ↔ _; rw [decide_eq_true_iff]; rfl
    show _ ∈ _ ↔ N2_3.dBall j ⊆ points _
    rw [e1, hT, mem_inter_iff, mem_ofPred_eq, e3, e2, mem_iUnion]
    constructor
    · rintro ⟨h1, n, h2⟩
      obtain ⟨x, hx, hC⟩ := S.dom_comp
      have h3 : Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) (z n) ∈ Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h) := ⟨_, hz n, rfl⟩
      unfold AA at h3 ⊢
      rw [hC] at h3 ⊢
      rw [connectedComponentIn_eq h3]
      exact ((convex_ball _ _).isPreconnected).subset_connectedComponentIn h2 h1
    · intro h1
      refine ⟨h1.trans S.dom_sub, ?_⟩
      obtain ⟨p, hp⟩ := hj
      obtain ⟨w, hw, hwp⟩ := h1 hp
      have h3 : IsOpen (H ∩ Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) ⁻¹' N2_3.dBall j) :=
        S.conf_ps.1.continuousOn.isOpen_inter_preimage isOpen_H Metric.isOpen_ball
      obtain ⟨n, hn⟩ := hd _ h3 ⟨w, ⟨hw, by rw [mem_preimage, hwp]; exact hp⟩, hw⟩
      exact ⟨n, hn.2⟩
  exact (N2_3.measurable_wdec.comp_aemeasurable hc).congr (ae_of_all _ fun h => N2_3.wdec_wcode _)

end Env
end IGBlueprint.Lib.N48_2Fin
