import MoT.S08IG
import MoT.Anc_8_2Def
import MoT.S03F4D
import MoT.AncBTest2
import MoT.S07ED
import MoT.S08IF

/-!
# Piece 8i1: the end of the block and the field in the reverse block

`chord_field`: given the reverse record of the chord, the field in the frame at the reverse time `t` is free with the mean `eq:kernelmean`.
`known_end`: the reverse record knows whether the block has ended. `S08I.n8i1`: the main theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc6 S05M6 Anc8 Sk08

/-- An independent variable may be changed on a null set. -/
theorem indep_congr {Ω Y : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {y y' : Ω → Y} (e : y =ᵐ[P] y')
    (h : Indep (MeasurableSpace.comap y inferInstance) 𝒟 P) : Indep (MeasurableSpace.comap y' inferInstance) 𝒟 P := by
  rw [Indep_iff] at h ⊢
  rintro _ A ⟨B, hB, rfl⟩ hA
  have e1 : (y' ⁻¹' B : Set Ω) =ᵐ[P] y ⁻¹' B := by
    filter_upwards [e] with ω h1
    exact propext (by show y' ω ∈ B ↔ y ω ∈ B; rw [h1])
  rw [measure_congr e1, measure_congr (e1.inter (ae_eq_refl A))]
  exact h _ _ ⟨B, hB, rfl⟩ hA

/-- A block is measurable for each σ-algebra which knows its end and its path. -/
theorem measurable_blk {Ω : Type} [MeasurableSpace Ω] {T : Ω → ℝ≥0} {p : Ω → C(ℝ≥0, ℝ × ℝ)} (hT : ∀ s, MeasurableSet {ω | T ω ≤ s})
    (hp : ∀ s, Measurable fun ω => p ω s) : Measurable fun ω => ((T ω, p ω) : Blk) :=
  (measurable_of_Iic hT).prodMk (ContinuousMap.measurable_iff_eval.2 hp)

section Chord

variable {γ w : ℝ} {u : ℝ≥0} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → Stage} {ℓ : Ω → ℝ≥0 → ℝ≥0} {h : Ω → HField}

theorem ae_goodChord (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (E : ChordPair γ w P a ℓ h) : ∀ᵐ ω ∂P, Good (a ω) := by
  have h1 := ae_good (k := γ ^ 2) (w := w) (by have := hγ.1; positivity) (by nlinarith [hγ.1, hγ.2]) hw
  rw [← E.law] at h1
  exact ae_of_ae_map E.meas.aemeasurable h1

theorem end_eq (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (E : ChordPair γ w P a ℓ h) :
    ∀ᵐ ω ∂P, endT (1 / 2 - w / γ ^ 2) u (a ω) = Lev.invR (ℓ ω) u ∧ Lev.invR (ℓ ω) u ∈ zeros (a ω) := by
  filter_upwards [E.clock, ae_goodChord hγ hw E] with ω h1 h2
  exact ⟨endT_eq h2.cts h1.1 h1.2, (invR_spec h1.1 u).2⟩

/-- **The field in the reverse block.** -/
theorem chord_field (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hu : 0 < u) (E : ChordPair γ w P a ℓ h) (t : ℝ≥0) :
    FreeGivenOn (chordInfo a (endT (1 / 2 - w / γ ^ 2) u) t) P {ω | 0 < chordGap (a ω) (endT (1 / 2 - w / γ ^ 2) u (a ω)) t} hWin S03F1.kerH
      (fun ω => Anc6.Frame.half.mean γ (w + 2) 0 (chordGap (a ω) (endT (1 / 2 - w / γ ^ 2) u (a ω)) t : ℂ))
      (fun ω => chg γ hWin (chordChart (a ω) (endT (1 / 2 - w / γ ^ 2) u (a ω)) t) (h ω)) := by
  have hP := E.field.prob
  have hgood := ae_goodChord hγ hw E
  obtain ⟨ρ, hρ⟩ := S03F4.exists_unit (U := hWin) ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  obtain ⟨hgm, hind⟩ := indep_pin E.field ρ hρ
  have hhm : AEMeasurable h P := by simpa using E.field.meas
  set h' : Ω → HField := fun ω => shift (h ω) (-(h ω ρ)) with hh'
  have hν : IsProbabilityMeasure (P.map h') := ⟨by rw [Measure.map_apply_of_aemeasurable hgm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨Ω₀, mΩ₀, P₀, 𝓕, B, U, V, ℓ₀, T, y₀, hP₀, hB, hy₀, hi₀⟩ := MoT.S07E.exists_block_aux hγ hw hw' hu (P.map h')
  have hyae : AEMeasurable y₀ P₀ := hy₀.1
  set y : Ω₀ → HField := hyae.mk y₀ with hy
  have hym : Measurable y := hyae.measurable_mk
  have hlaw : P₀.map y = P.map h' := (Measure.map_congr hyae.ae_eq_mk).symm.trans hy₀.2
  have hi : Indep (MeasurableSpace.comap y inferInstance) (⨆ t, 𝓕 t) P₀ := indep_congr hyae.ae_eq_mk hi₀
  -- the good event
  have hN := measure_toMeasurable (μ := P₀) {ω | GoodRev U V T ω}ᶜ
  have hN0 : P₀ {ω | GoodRev U V T ω}ᶜ = 0 := ae_iff.1 (ae_goodRev hB)
  rw [hN0] at hN
  set G : Set Ω₀ := (toMeasurable P₀ {ω | GoodRev U V T ω}ᶜ)ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG : ∀ ω ∈ G, GoodRev U V T ω := fun ω hω => by
    by_contra h1
    exact hω (subset_toMeasurable _ _ h1)
  have hG1 : ∀ᵐ ω ∂P₀, ω ∈ G := by rw [ae_iff]; simpa [hGdef] using hN
  -- the law of the terminal field modulo constants
  have hc : ∀ φ : Test hWin, ∫ z, φ z = 0 →
      ∫ g, cis (g φ) ∂(P₀.map y) = charGaussian (∫ z, -(w / γ) * Real.log ‖z‖ * φ z) (S03F1.pair S03F1.kerH φ φ) := fun φ hφ => by
    have hcm : Measurable fun g : HField => cis (g φ) := measurable_cis.comp (S03F1.measurable_eval φ)
    rw [hlaw, integral_map hgm hcm.aestronglyMeasurable]
    have h1 := set_eq E.field hφ MeasurableSet.univ subset_rfl
    rw [Measure.restrict_univ, integral_const, probReal_univ, one_smul] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show cis (shift (h ω) _ φ) = _
    rw [S03F1.shift_eval, hφ, mul_zero, add_zero]
  have k1 := block_law hγ.1 hB hG hGm hG1 hym hi hc t
  -- the joint laws
  have hD := hB.driver 0
  have hG0 : MeasurableSet[𝓕 0] G := by
    have := hD.filt.null Gᶜ hGm.compl (ae_iff.1 hG1)
    simpa using this.compl
  have hsup : (⨆ t, 𝓕 t) ≤ mΩ₀ := iSup_le 𝓕.le
  have hB1 : Measurable[⨆ t, 𝓕 t] fun ω => ((T ω, stp (two G U V ω) (T ω)) : Blk) := by
    refine @measurable_blk _ (⨆ t, 𝓕 t) _ _ (fun s => ?_) fun s =>
      (measurable_stp hG hG0 hD.adaptedU hD.adaptedV hB.stop s).mono (le_iSup (fun t => 𝓕 t) s) le_rfl
    have h1 : {ω | T ω ≤ s} = {ω | (T ω : WithTop ℝ≥0) ≤ s} := by ext ω; show T ω ≤ s ↔ ((T ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((s : ℝ≥0) : WithTop ℝ≥0); rw [WithTop.coe_le_coe]
    rw [h1]
    exact le_iSup (fun t => 𝓕 t) s _ (hB.stop s)
  have hBm : Measurable fun ω => ((T ω, stp (two G U V ω) (T ω)) : Blk) := hB1.mono hsup le_rfl
  have i1 : IndepFun (fun ω => ((T ω, stp (two G U V ω) (T ω)) : Blk)) y P₀ :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hi.symm hB1.comap_le)
  have i2 : IndepFun (fun ω => chB (1 / 2 - w / γ ^ 2) u (a ω)) h' P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A C hA hC
    have h1 := hind (a ⁻¹' (chB (1 / 2 - w / γ ^ 2) u ⁻¹' A)) ⟨_, measurable_chB _ u hA, rfl⟩ C hC
    rw [Measure.map_apply_of_aemeasurable hgm hC] at h1
    exact h1
  have j1 := chord_path_law hγ hw hw' hu hB E.meas E.law E.clock hgood hG hG1
  have j2 : IdentDistrib y h' P₀ P := ⟨hym.aemeasurable, hgm, hlaw⟩
  have j3 := (ident_prod j2 j1 i1.symm i2.symm).comp (measurable_seeAt γ t)
  set τ := endT (1 / 2 - w / γ ^ 2) u with hτ
  set Z : Ω → Rec t := fun ω => fun s : Iic t => (chordTip (a ω) (τ (a ω)) s, chordForce (a ω) (τ (a ω)) s) with hZ
  have hZm : Measurable Z := measurable_pi_iff.2 fun s : Iic t => (measurable_rec _ u (s : ℝ≥0)).comp E.meas
  have hZe : ∀ᵐ ω ∂P, (fun s : Iic t => (chB (1 / 2 - w / γ ^ 2) u (a ω)).2 s : Rec t) = Z ω := by
    filter_upwards [hgood] with ω h1
    exact funext fun s => chB_path h1.cts _
  have j4 : IdentDistrib (fun ω => ((fun s : Iic t => stp (two G U V ω) (T ω) s : Rec t), chg γ hWin (tr (stp (two G U V ω) (T ω)) t (T ω)) (y ω)))
      (fun ω => (Z ω, chg γ hWin (tr (chB (1 / 2 - w / γ ^ 2) u (a ω)).2 t (τ (a ω))) (h' ω))) P₀ P :=
    j3.trans (IdentDistrib.of_ae_eq j3.aemeasurable_snd (hZe.mono fun ω h1 => Prod.ext h1 rfl))
  have hrm : Measurable fun ω => fun s : Iic t => stp (two G U V ω) (T ω) s :=
    measurable_pi_iff.2 fun s : Iic t => (S08F.measurable_ev (s : ℝ≥0)).comp (measurable_snd.comp hBm)
  have hGG : MeasurableSet {z : Rec t | 0 < lastGap z} := measurableSet_lt measurable_const measurable_lastGap
  have k2 := transport hGG (N := recMean γ (w + 2)) (fun φ => measurable_recMean γ (w + 2) φ) hrm hZm j4 k1
  have hlast : ∀ ω, lastGap (Z ω) = chordGap (a ω) (τ (a ω)) t := fun ω => chordGap_eq (a ω) (τ (a ω)) t
  have hset : Z ⁻¹' {z | 0 < lastGap z} = {ω | 0 < chordGap (a ω) (τ (a ω)) t} := by
    ext ω; show 0 < lastGap (Z ω) ↔ _; rw [hlast]; rfl
  have hmean : (fun ω => recMean γ (w + 2) (Z ω)) = fun ω => Anc6.Frame.half.mean γ (w + 2) 0 (chordGap (a ω) (τ (a ω)) t : ℂ) := by
    funext ω; rw [recMean, hlast]
  rw [hset, hmean] at k2
  have e : ∀ᵐ ω ∂P, 0 < chordGap (a ω) (τ (a ω)) t → ∀ x : HField,
      chg γ hWin (chordChart (a ω) (τ (a ω)) t) x = chg γ hWin (tr (chB (1 / 2 - w / γ ^ 2) u (a ω)).2 t (τ (a ω))) x := by
    filter_upwards [hgood] with ω h1 h2 x
    refine chg_congr γ (chordChart_eq h1 ?_) x
    by_contra! h3
    rw [h1.gap_after h3.le] at h2
    exact lt_irrefl _ h2
  have hm2 : AEMeasurable (fun ω => chg γ hWin (tr (chB (1 / 2 - w / γ ^ 2) u (a ω)).2 t (τ (a ω))) (h ω)) P :=
    (measurable_tr_blk γ t).comp_aemeasurable (f := fun ω => (h ω, chB (1 / 2 - w / γ ^ 2) u (a ω)))
      (hhm.prodMk ((measurable_chB _ u).comp E.meas).aemeasurable)
  refine congr_field k2 ?_ fun φ hφ => ?_
  · refine hm2.restrict.congr ((ae_restrict_iff' (k2.le _ k2.event)).2 ?_)
    filter_upwards [e] with ω h1 h2 using (h1 h2 _).symm
  · filter_upwards [e] with ω h1 h2
    rw [h1 h2, hh', chg_shift (conf_tr _ _ _), S03F1.shift_eval, hφ, mul_zero, add_zero]

/-- **The reverse record knows whether the block has ended.** -/
theorem chord_known (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hu : 0 < u) (E : ChordPair γ w P a ℓ h) (t : ℝ≥0) :
    Known P (chordInfo a (endT (1 / 2 - w / γ ^ 2) u) t) {ω | endT (1 / 2 - w / γ ^ 2) u (a ω) ≤ t} := by
  set τ := endT (1 / 2 - w / γ ^ 2) u with hτ
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with rfl | ht
  · refine ⟨∅, @MeasurableSet.empty _ (chordInfo a τ 0), ?_⟩
    filter_upwards [end_eq (u := u) hγ hw E, E.clock] with ω h1 h2
    have h3 := invR_pos h2.1 hu
    rw [← h1.1] at h3
    exact ⟨fun h4 => absurd h3 (not_lt.2 h4), fun h4 => h4.elim⟩
  · have hne : ∀ᵐ ω ∂P, t ∉ zeros (a ω) := by
      have h1 := ae_not_zero (k := γ ^ 2) (w := w) (by have := hγ.1; positivity) (by nlinarith [hγ.1, hγ.2]) hw ht
      rw [← E.law] at h1
      exact ae_of_ae_map E.meas.aemeasurable h1
    refine ⟨⋃ k, ⋃ (_ : pt' k < t), ⋂ j, ⋂ (_ : pt' k ≤ pt' j), ⋂ (_ : pt' j ≤ t), {ω | chordGap (a ω) (τ (a ω)) (pt' j) = 0}, ?_, ?_⟩
    · refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun hj => ?_
      refine ⟨{z | (z ⟨pt' j, hj⟩).2 - (z ⟨pt' j, hj⟩).1 = 0}, ?_, ?_⟩
      · exact measurableSet_eq_fun ((measurable_snd.comp (measurable_pi_apply _)).sub (measurable_fst.comp (measurable_pi_apply _))) measurable_const
      · ext ω
        show chordForce (a ω) (τ (a ω)) (pt' j) - chordTip (a ω) (τ (a ω)) (pt' j) = 0 ↔ chordGap (a ω) (τ (a ω)) (pt' j) = 0
        rw [chordGap_eq]
    · filter_upwards [end_eq (u := u) hγ hw E, ae_goodChord hγ hw E, hne] with ω h1 h2 h3
      have h4 : τ (a ω) ≠ t := fun h5 => h3 (by rw [← h5, show τ (a ω) = _ from h1.1]; exact h1.2)
      show τ (a ω) ≤ t ↔ _
      rw [h2.known_end h4]
      simp only [mem_iUnion, mem_iInter, exists_prop]
      rfl

end Chord

/-- **8i1.** The end of the block is a Borel function of the chord; the reverse record knows whether it has passed, and given the reverse
record the field in the frame at a deterministic reverse time is free with the mean `eq:kernelmean`. -/
theorem n8i1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {u : ℝ≥0} (hu : 0 < u) :
    ∃ τ : Stage → ℝ≥0, Measurable τ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Stage) (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField),
        ChordPair γ w P a ℓ h →
        (∀ᵐ ω ∂P, Lev.invR (ℓ ω) u = τ (a ω) ∧ τ (a ω) ∈ zeros (a ω)) ∧
        ∀ t, Known P (chordInfo a τ t) {ω | τ (a ω) ≤ t} ∧
          FreeGivenOn (chordInfo a τ t) P {ω | 0 < chordGap (a ω) (τ (a ω)) t} hWin S03F1.kerH
            (fun ω => Anc6.Frame.half.mean γ (w + 2) 0 (chordGap (a ω) (τ (a ω)) t : ℂ))
            (fun ω => chg γ hWin (chordChart (a ω) (τ (a ω)) t) (h ω)) :=
  ⟨endT (1 / 2 - w / γ ^ 2) u, measurable_endT _ _, fun _ _ _ _ _ _ E =>
    ⟨(end_eq hγ hw E).mono fun _ h1 => ⟨h1.1.symm, by rw [h1.1]; exact h1.2⟩,
      fun t => ⟨chord_known hγ hw hu E t, chord_field hγ hw hw' hu E t⟩⟩⟩

end MoT.S08I
