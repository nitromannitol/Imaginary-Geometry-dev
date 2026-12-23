import IGBlueprint.Lib.N35_3FinZerAut
import IGBlueprint.S24Window
import IGBlueprint.S35Fusion
import IGBlueprint.Lib.N24_1FinFld
import IGBlueprint.Lib.N8_2ArcCompose
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N35_3DiskField
import IGBlueprint.Lib.N35_3DiskPush

/-!
# Node 35.3: the first pieces of two branches of one field

* `localField_match`: the two openings read one local field.
* `first_piece_unique`: two curves which are read from one local field, by graphs over one reference law, are equal.
  The second curve can be a radial branch or a chordal graph.
* `pair_law`: the second branch and the transported field have the law of the second disk kernel.
* `cuts_agree`: almost surely the two branches have the same first piece in the common window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N35_3Zer

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open SupercriticalConformalCovariance (IsConformalBijection)

/-- Two curves read from one local field over one reference law are equal. -/
theorem first_piece_unique {Ω F : Type} [MeasurableSpace Ω] [MeasurableSpace F] {P : Measure Ω}
    {ν : Measure (Curve × F)} {c c' : Ω → Curve} {k k' : Ω → F} {G G' : F → Curve}
    (hm : AEMeasurable (fun ω => (c ω, k ω)) P) (hac : P.map (fun ω => (c ω, k ω)) ≪ ν)
    (hG : ∀ᵐ x ∂ν, G x.2 = x.1) (hG' : ∀ᵐ x ∂ν, G' x.2 = x.1)
    (h : ∀ᵐ ω ∂P, G (k ω) = c ω) (h' : ∀ᵐ ω ∂P, G' (k' ω) = c' ω) (hk : ∀ᵐ ω ∂P, k' ω = k ω) :
    ∀ᵐ ω ∂P, c' ω = c ω := by
  have h1 : ∀ᵐ x ∂ν, G' x.2 = G x.2 := by
    filter_upwards [hG, hG'] with x h2 h3
    rw [h2, h3]
  filter_upwards [ae_of_ae_map hm (hac.ae_le h1), h, h', hk] with ω h2 h3 h4 h5
  rw [← h4, h5, h2, h3]

theorem poleFun_zero (a w : ℂ) : poleFun 0 0 a w = 0 := by simp [poleFun]

variable {a a' : CircleWord} {z z' : ℂ} {R x : ℝ} {T : ℂ → ℂ} {L : ℂ → ℝ}

theorem corr_eq {o : Opening} (hv : o.valid) {K : ℝ} (hs : o.a.strength K = 0) (C : ℝ) {w : ℂ}
    (hw : w ∈ points (hCap (2 * o.R))) :
    o.correction K 0 w - o.calibration K 0 C = o.word.mean K w - o.a.harmonic K C (o.f w) := by
  obtain ⟨h1, h2⟩ := mem_hCap.1 hw
  have h := cal_eq hv K 0 C (w := w) (by linarith [hv.2.1]) h1
  rw [hs, poleFun_zero] at h
  linarith

theorem corr_cont {o : Opening} (hv : o.valid) {K : ℝ} (hs : o.a.strength K = 0) (C : ℝ) :
    ContinuousOn (fun w => o.correction K 0 w - o.calibration K 0 C) (points (hCap (2 * o.R))) := by
  have g := geo_of_valid hv
  have hsub : points (hCap (2 * o.R)) ⊆ QuantumZipper.H := fun w hw => (mem_hCap.1 hw).1
  have h1 : ContinuousOn (o.word.mean K) QuantumZipper.H := fun z hz =>
    (((N37_3.mean_spec K o.word).1 z hz).1.continuousAt).continuousWithinAt
  have h2 : ContinuousOn (o.a.harmonic K C) D := fun z hz =>
    (((N21_1.harmonic_harmonic o.a K C) z hz).1.continuousAt).continuousWithinAt
  have h3 : ContinuousOn (fun w => o.a.harmonic K C (o.f w)) QuantumZipper.H :=
    h2.comp (fbij g.z_pos).1.continuousOn fun w hw => f_mem_D g.z_pos hw
  exact ((h1.sub h3).mono hsub).congr fun w hw => corr_eq hv hs C hw

/-- **The two openings read one local field.** -/
theorem localField_match (hv : (Opening.mk a z R x).valid) (hv' : (Opening.mk a' z' R x).valid)
    (m : Match (Opening.mk a z R x) (Opening.mk a' z' R x) T) {K C C' : ℝ}
    (hs : a.strength K = 0) (hs' : a'.strength K = 0) (hT : MapsTo T D D) (hTi : InjOn T D)
    (hL : ContinuousOn L D) (hLT : ∀ d ∈ D, cis (L d) * (‖deriv T d‖ : ℂ) = deriv T d)
    (hh : ∀ d ∈ D, a'.harmonic K C' d = a.harmonic K C (T d) - chi K * L d)
    (h0 : a'.atGap 0 = a.atGap 0) (h : DiskField) :
    (Opening.mk a' z' R x).localField K 0 C' (coordField dWin T L (chi K) h) =
      (Opening.mk a z R x).localField K 0 C h := by
  set o := Opening.mk a z R x
  set o' := Opening.mk a' z' R x with ho'
  have hD : points dWin = D := N21_1Pair.points_diskWin
  have hz' := m.geo'.z_pos
  have hsub : points (hCap (2 * R)) ⊆ QuantumZipper.H := fun w hw => (mem_hCap.1 hw).1
  have hc := N4_6FieldCompose.pullAdd_comp (U := dWin) (V := dWin) (W := hCap (2 * R)) (f := T) (g := o'.f)
    (a := fun z => -chi K * L z) (b := fun z => o'.correction K 0 z - o'.calibration K 0 C')
    (by rw [hD]; exact fun d hd => (m.diff d hd).differentiableWithinAt) (by rw [hD]; exact hTi)
    (by rw [hD]; exact hT) (by rw [hD]; exact continuousOn_const.mul hL)
    ((fbij hz').1.mono hsub) ((fbij hz').2.injOn.mono hsub)
    (by rw [hD]; exact fun w hw => f_mem_D hz' (hsub hw)) (corr_cont hv' hs' C') h
  refine hc.trans (N8_2Arc.pullAdd_congr (fun w hw => m.comp w (le_of_lt (hsub hw))) (fun w hw => ?_) h)
  have hw0 : 0 < w.im := hsub hw
  have e1 := corr_eq hv hs C hw
  have e2 := corr_eq hv' hs' C' hw
  have e3 := hh _ (f_mem_D hz' hw0)
  have e4 := m.mean_eq (K := K) (C := C) (C' := C') hs hs' hL hLT hh h0 hw0
  have e5 := m.comp w hw0.le
  show -chi K * L (o'.f w) + (o'.correction K 0 w - o'.calibration K 0 C') = _
  rw [e1, e2, e4]
  change a'.harmonic K C' (o'.f w) = a.harmonic K C (T (o'.f w)) - chi K * L (o'.f w) at e3
  rw [e5] at e3
  show -chi K * L (o'.f w) + (o.word.mean K w - a'.harmonic K C' (o'.f w)) =
    o.word.mean K w - a.harmonic K C (o.f w)
  linarith

/-- **The second branch.** A disk version, applied to the transported field, gives the second kernel. -/
theorem pair_law {K C C' : ℝ} (hK : 0 < K) (ha : a.legal) (ha' : a'.legal) {S : ℂ → ℂ}
    (hT : BijOn T D D) (hTd : ∀ d ∈ D, DifferentiableAt ℂ T d) (hS : ∀ d ∈ D, S d ∈ D)
    (hSd : ∀ d ∈ D, DifferentiableAt ℂ S d) (hST : ∀ d ∈ D, S (T d) = d) (hTS : ∀ d ∈ D, T (S d) = d)
    (hL : ContinuousOn L D) (hh : ∀ d ∈ D, a'.harmonic K C' d = a.harmonic K C (T d) - chi K * L d)
    {F : DiskField → Radial} (hF : DiskVersion K 0 C' a' F) :
    HasLawOn (diskK K 0 C a) (fun x => (F (coordField dWin T L (chi K) x.2), coordField dWin T L (chi K) x.2))
      (diskK K 0 C' a') := by
  have hD : points dWin = D := N21_1Pair.points_diskWin
  have hin : ∀ z ∈ points dWin, z ∈ D := fun z hz => hD ▸ hz
  have hout : ∀ z ∈ D, z ∈ points dWin := fun z hz => hD.symm ▸ hz
  have hcrit : ∀ z ∈ D, deriv T z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (fun d hd => (hTd d hd).differentiableWithinAt)
      hT.injOn hz
  have h2 : ContinuousOn (a.harmonic K C) D := fun z hz =>
    (((N21_1.harmonic_harmonic a K C) z hz).1.continuousAt).continuousWithinAt
  have hlaw := N35_3.hasLawOn_pullAdd (U := dWin) (V := dWin) N21_1Pair.diskWin_admissible
    N21_1Pair.diskWin_admissible (f := T) (fInv := S) (m := a.harmonic K C) (g := fun z => -chi K * L z)
    (by rw [show (dWin : Set ℂ) = D from hD]
        exact ⟨fun d hd => (hTd d hd).differentiableWithinAt, hT⟩)
    (fun z hz => hcrit z (hin z hz)) (fun z hz => hout _ (hS z (hin z hz))) (fun z hz => hST z (hin z hz))
    (fun z hz => hTS z (hin z hz)) (fun z hz => hTd z (hin z hz)) (fun z hz => hSd z (hin z hz))
    (by rw [hD]; exact h2) (by rw [hD]; exact continuousOn_const.mul hL)
  have hcg : gffLaw dWin (fun z => a.harmonic K C (T z) + -chi K * L z) = gffLaw dWin (a'.harmonic K C') :=
    N7_3Pocket.gffLaw_congr fun z hz => by rw [hh z (hin z hz)]; ring
  rw [hcg] at hlaw
  rw [← N35_3.diskK_snd hK 0 C ha.1] at hlaw
  have hg : HasLawOn (diskK K 0 C a) (fun x => coordField dWin T L (chi K) x.2)
      (gffLaw dWin (a'.harmonic K C')) :=
    ⟨hlaw.1.comp_measurable measurable_snd, by
      rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hlaw.1 measurable_snd.aemeasurable]; rfl⟩
  have hm : Measurable (fun x : DiskField => (F x, x)) := hF.1.prodMk measurable_id
  refine ⟨hm.comp_aemeasurable hg.1, ?_⟩
  change (diskK K 0 C a).map ((fun x : DiskField => (F x, x)) ∘ fun x => coordField dWin T L (chi K) x.2) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hg.1, hg.2, ← N35_3.diskK_snd hK 0 C' ha'.1,
    Measure.map_map hm measurable_snd]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hF.2] with x hx
  exact Prod.ext hx rfl

theorem measurable_localField {o : Opening} (hv : o.valid) (K C : ℝ) : Measurable (o.localField K 0 C) := by
  have e : o.localField K 0 C = fun h => restrictField (hCap (2 * o.R)) (XF (geo_of_valid hv) K 0 C h) :=
    funext fun h => localField_eq hv K 0 C h
  rw [e]
  exact (N2_3R.measurable_restrictField (hCap_le _)).comp (measurable_XF _ K 0 C)

/-- Almost every path of a legal word is regular and converges to the centre. -/
theorem ae_regular {K : ℝ} (hK : 0 < K) (ha : a.legal) (ht : -2 < a.total) (C : ℝ) :
    ∀ᵐ x ∂diskK K 0 C a, x.1.life = ⊤ ∧ x.1.valid ∧ Tendsto x.1.tip atTop (𝓝 0) ∧
      Continuous x.1.W ∧ x.1.W 0 = a.w := by
  have h1 : ∀ᵐ r ∂radial K (0/Real.sqrt K) a, r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) ∧
      Continuous r.W ∧ r.W 0 = a.w := by
    filter_upwards [(n35_2 K 0 0 a hK ha ht).1, N24_1.ae_radial_solves_all (μ := 0/Real.sqrt K) hK ha] with r h2 h3
    exact ⟨h2.1, h2.2.1, h2.2.2, h3.2.1, h3.2.2.2.1⟩
  have h2 : (diskK K 0 C a).map Prod.fst = radial K (0/Real.sqrt K) a :=
    ((Classical.epsilon_spec (p := DiskKernels K 0 C) (N21_1Pair.exists_diskKernels_all K 0 C hK)).2 a ha.1).1.1
  rw [← h2] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

end IGBlueprint.Lib.N35_3Zer
