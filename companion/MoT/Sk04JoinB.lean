import MoT.Sk04Join
import MoT.S04L5
import MoT.SrfOpen

/-!
# Row 4.S1, proved from the pieces: the readings of area and length

Used from other sections: `Anc.anc_3_1` (Lemma 3.1), `Anc.anc_3_text_fields` (3.S2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk04

variable {γ : ℝ}

/-! ## Null sets of marks -/

theorem measurableSet_entries {X : Type} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {r : ℕ → Option X | ∀ n x, r n = some x → x ∈ A} := by
  have e : {r : ℕ → Option X | ∀ n x, r n = some x → x ∈ A} = ⋂ n, (fun r : ℕ → Option X => r n) ⁻¹' ({none} ∪ some '' A) := by
    ext r
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_union, mem_singleton_iff, mem_image]
    refine forall_congr' fun n => ?_
    cases h : r n with
    | none => simp
    | some y => simp
  rw [e]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply n)
    ((MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)))

/-- What holds for almost every point of the intensity holds for all points of the sample. -/
theorem ae_poissonSeq {X : Type} [MeasurableSpace X] [Inhabited X] {μ : Measure X} [SigmaFinite μ] {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ r ∂poissonSeq μ, ∀ n x, r n = some x → p x := by
  obtain ⟨A, hA, hAm, hA0⟩ := ae_iff_exists_measurableSet_conull h
  have hN := MoT.S04J0.isPoisson_poissonSeq μ
  have hf : Measurable (Aᶜ.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hAm.compl
  have h0 := POIA.lintegral_lintegral hN hf
  rw [lintegral_indicator_one hAm.compl, show μ Aᶜ = 0 from hA0, lintegral_eq_zero_iff' (POIA.aemeasurable_lintegral hN hf)] at h0
  filter_upwards [h0] with r hr n x hx
  refine hA x (by_contra fun hn => ?_)
  have h1 : (pointMeasure r) Aᶜ = 0 := by rw [← lintegral_indicator_one hAm.compl]; exact hr
  rw [pointMeasure, Measure.sum_apply _ hAm.compl, ENNReal.tsum_eq_zero] at h1
  have := h1 n
  rw [hx] at this
  simp [hAm.compl, hn] at this

/-- The same for a chain with one object. -/
theorem ae_single {ν : Measure HField} {p : HField → Prop} (h : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ r ∂ν.map RawChain.single, ∀ i l x, r i = some (l, x) → p x := by
  obtain ⟨A, hA, hAm, hA0⟩ := ae_iff_exists_measurableSet_conull h
  have hB : MeasurableSet {r : ℕ → Option (ℝ × HField) | ∀ n x, r n = some x → x ∈ (univ : Set ℝ) ×ˢ A} :=
    measurableSet_entries (MeasurableSet.univ.prod hAm)
  have : ∀ᵐ r ∂ν.map RawChain.single, r ∈ {r : ℕ → Option (ℝ × HField) | ∀ n x, r n = some x → x ∈ (univ : Set ℝ) ×ˢ A} := by
    refine (ae_map_iff (RawChain.measurable_single (X := HField)).aemeasurable hB).2 ?_
    filter_upwards [show ∀ᵐ x ∂ν, x ∈ A from hA0] with x hx n q hq
    unfold RawChain.single at hq
    split_ifs at hq
    obtain rfl := Option.some.inj hq
    exact ⟨trivial, hx⟩
  filter_upwards [this] with r hr i l x hx using hA x (hr i (l, x) hx).2

/-- A property of almost every thick wedge and of almost every bead holds for all beads of a wedge. -/
theorem ae_wedge {W : ℝ} (hγ : γ ∈ Ioo 0 2) {p : HField → Prop} (h1 : γ ^ 2 / 2 ≤ W → ∀ᵐ h ∂thickField γ W, p h)
    (h2 : ∀ c, 0 < c → ∀ᵐ h ∂beadMeasure γ c, p h) : ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → p h := by
  unfold rawWedge
  split_ifs with hW
  · exact ae_single (h1 hW)
  · have hW' := not_le.1 hW
    have := sigmaFinite_bead hγ hW'
    have h3 : ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)), p q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (h2 _ (drift_pos hγ hW'))
    filter_upwards [ae_poissonSeq h3] with r hr i l h hi using hr i (l, h) hi

/-! ## The readings from Lemma 3.1 -/

theorem regular_zero' (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N25_2.regular_apply (locallyIntegrable_zero.locallyIntegrableOn _)]
  simp

theorem conf_id (U : Window) : Conf id U U := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩

theorem areaReadings {U : Window} {h : Fld U} (H : Anc.AreaRule γ U h) : AreaReadings γ h := by
  have h1 := H _ (continuousOn_const (c := (0 : ℝ))) U id (conf_id U)
  simp only [regular_zero', add_zero, chg_id] at h1
  refine ⟨h1.1, h1.2.1, fun u hu => ?_, fun V ψ hψ B hB hBm => ?_⟩
  · have h2 := H u hu U id (conf_id U)
    simp only [chg_id, image_id] at h2
    have hU : MeasurableSet (points U) := U.isOpen.measurableSet
    ext B hB
    have e1 : qArea γ (h + regular U u) B = qArea γ (h + regular U u) (B ∩ points U) :=
      (measure_inter_conull h2.1.1).symm
    rw [e1, h2.2.2 _ inter_subset_right (hB.inter hU), withDensity_apply _ hB]
    exact setLIntegral_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 h1.1.1))
  · have h2 := (H _ (continuousOn_const (c := (0 : ℝ))) V ψ hψ).2.2 B hB hBm
    simp only [regular_zero', add_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one] at h2
    exact h2

theorem flatEdge_open {I : Set ℝ} (hI : IsOpen I) : Anc.FlatEdge hWin I :=
  ⟨hI, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem lengthReadings {h : HField} (H : Anc.EdgeRule γ hWin {0}ᶜ h) : LengthReadings γ h := by
  have hid : Anc.EdgeChart id hWin hWin {0}ᶜ {0}ᶜ id :=
    ⟨conf_id _, flatEdge_zero, fun x hx => ⟨hx, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  have h1 := H _ (continuousOn_const (c := (0 : ℝ))) hWin id _ id hid
  simp only [regular_zero', add_zero, chg_id, Anc.edgeSeq_half, Anc.edgeLen_half] at h1
  refine ⟨h1.1, h1.2.1, fun u hu => ?_, fun ψ hψ I hI g hg B hB hBm => ?_⟩
  · have hu' : ContinuousOn u (points hWin ∪ Anc.onLine {0}ᶜ) := by
      refine hu.mono ?_
      rintro z (hz | ⟨x, hx, rfl⟩)
      · have hz' : 0 < z.im := hz
        exact ⟨hz'.le, fun h0 => by simp [h0] at hz'⟩
      · exact ⟨by simp, by simpa using hx⟩
    have h2 := H u hu' hWin id _ id hid
    simp only [chg_id, image_id, Anc.edgeSeq_half, Anc.edgeLen_half] at h2
    have hU : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
    ext B hB
    have e1 : qLen γ (h + regular hWin u) B = qLen γ (h + regular hWin u) (B ∩ {0}ᶜ) := (measure_inter_conull h2.1.1).symm
    have h3 := h2.2.2 _ inter_subset_right (hB.inter hU)
    rw [e1, withDensity_apply _ hB]
    refine Eq.trans h3 ?_
    exact setLIntegral_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 h1.1.1))
  · have h2 := (H _ (continuousOn_const (c := (0 : ℝ))) hWin ψ I g ⟨hψ, flatEdge_open hI, hg⟩).2.2 B hB hBm
    simp only [regular_zero', add_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one, Anc.edgeLen_half] at h2
    exact h2

theorem wedge_area_length : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = Option.some (l, h) → AreaReadings γ h ∧ LengthReadings γ h ∧
      (∀ x, qArea γ h (Metric.ball 0 x) < ⊤) ∧ ∀ s x, bankLen γ h s (Ioc 0 x) < ⊤ := by
  intro γ W hγ hW
  obtain ⟨A, E, -⟩ := MoT.Sk03.lem3_1 hγ
  obtain ⟨-, -, -, -, -, T, B, -⟩ := MoT.Sk03.text_fields hγ
  refine ae_wedge hγ (fun hW => ?_) fun c hc => ?_
  · filter_upwards [A _ _ (T W hW).1, E _ _ _ flatEdge_zero (T W hW).2, (MoT.S04L5.two_ends hγ).1 W hW] with h h1 h2 h3
    exact ⟨areaReadings h1, lengthReadings h2, h3.1.fin, fun s => (h3.2 s).fin⟩
  · filter_upwards [A _ _ (B c hc).1, E _ _ _ flatEdge_zero (B c hc).2, ((MoT.S04C1.tails hγ).2.1 c hc).1] with h h1 h2 h3
    exact ⟨areaReadings h1, lengthReadings h2, fun x => (measure_mono (subset_univ _)).trans_lt h3.2.1,
      fun s x => (measure_mono (subset_univ _)).trans_lt (h3.2.2 s).2⟩

theorem offMarks_zero : Anc.offMarks ![(0 : ℂ)] = deletedPlane := by
  unfold Anc.offMarks deletedPlane
  congr 1
  simp

theorem cone_area : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ h ∂coneField γ W, AreaReadings γ (restrictField deletedPlane h) ∧
      (∀ x, planeArea γ h (Metric.ball 0 x) < ⊤) ∧ planeArea γ h univ = ⊤ := by
  intro γ W hγ hW
  have h1 := ((MoT.Sk03.text_fields hγ).2.2.2.2.2.2.2 W hW).1.1
  rw [offMarks_zero] at h1
  have h2 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable ((MoT.Sk03.lem3_1 hγ).1 _ _ h1)
  filter_upwards [h2, (MoT.S04L5.two_ends hγ).2 W hW] with h h3 h4
  exact ⟨areaReadings h3, h4.fin, top_le_iff.1 (le_of_tendsto' h4.top fun x => measure_mono (subset_univ _))⟩

theorem qArea_eq_areaLimit : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = Option.some (l, h) → qArea γ h = areaLimit γ h := by
  intro γ W hγ hW
  have A := (MoT.Sk03.lem3_1 hγ).2.2.2.2.1
  obtain ⟨-, -, -, -, -, T, B, -⟩ := MoT.Sk03.text_fields hγ
  exact ae_wedge hγ (fun hW => A _ _ (T W hW).1) fun c hc => A _ _ (B c hc).1

theorem thick_bank : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W),
    ∀ᵐ h ∂thickField γ W, qArea γ h univ = ⊤ ∧ ∀ s, bankTotal γ h s = ⊤ := by
  intro γ W hγ hW
  filter_upwards [(MoT.S04L5.two_ends hγ).1 W hW] with h h4
  exact ⟨top_le_iff.1 (le_of_tendsto' h4.1.top fun x => measure_mono (subset_univ _)),
    fun s => top_le_iff.1 (le_of_tendsto' (h4.2 s).top fun x => measure_mono (subset_univ _))⟩

end MoT.Sk04
