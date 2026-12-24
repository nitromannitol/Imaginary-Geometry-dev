import IGBlueprint.Lib.N72_7FinAcnMob
import IGBlueprint.Lib.N72_7FinAcnCut
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N60_4FinCvr

/-!
# Node 72.7, `AbsCut`: the assembly from the four parts

`cutFam_of`: `CutFam` from `WinStep`, `SwStep`, `WordStep`, `FldStep`. `absCut_of'`: `AbsCut` from the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS ze ze_im chS_cont)

section Mix

variable {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
  {ν : Measure Ω} [IsFiniteMeasure ν] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}

/-- **From the mixture to the image of the pair.** -/
theorem mix_ae [Nonempty Y] (h : Given ν F G K) {a : X → A} (ha : Measurable a) {φ : X × Y → B} (hφ : Measurable φ) (η : Kernel A B) [IsMarkovKernel η]
    {D : Set X} (hD : MeasurableSet D) {Q : Set (A × B)} (hQ : ∀ᵐ q ∂(((ν.map F).restrict D).map a ⊗ₘ η), q ∈ Q)
    (hac : ∀ z ∈ D, (K z).map (fun y => φ (z, y)) ≪ η (a z)) : ∀ᵐ x ∂ν, F x ∈ D → (a (F x), φ (F x, G x)) ∈ Q := by
  set μ := ((ν.map F).restrict D).map a with hμ
  set T : Set (A × B) := (toMeasurable (μ ⊗ₘ η) Qᶜ)ᶜ with hT
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hTQ : T ⊆ Q := compl_subset_comm.1 (subset_toMeasurable _ _)
  have h0 : ∀ᵐ q ∂(μ ⊗ₘ η), q ∈ T := by
    rw [ae_iff]
    show (μ ⊗ₘ η) Tᶜ = 0
    rw [hT, compl_compl, measure_toMeasurable]; exact hQ
  have h1 : ∀ᵐ t ∂μ, ∀ᵐ g ∂η t, (t, g) ∈ T := Measure.ae_ae_of_ae_compProd h0
  have h2 : ∀ᵐ z ∂(ν.map F).restrict D, η (a z) (Prod.mk (a z) ⁻¹' Tᶜ) = 0 := by
    filter_upwards [ae_of_ae_map ha.aemeasurable h1] with z b1
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [b1] with g c1 c2
    exact c2 c1
  have h3 : ∀ᵐ x ∂ν, F x ∈ D → η (a (F x)) (Prod.mk (a (F x)) ⁻¹' Tᶜ) = 0 := ae_of_ae_map h.1 ((ae_restrict_iff' hD).1 h2)
  have hE : MeasurableSet {q : X × Y | (a q.1, φ q) ∈ Tᶜ} := ((ha.comp measurable_fst).prodMk hφ) hTm.compl
  filter_upwards [h3, mix_miss h hE] with x b1 b2 hx
  have b3 : K (F x) (Prod.mk (F x) ⁻¹' {q : X × Y | (a q.1, φ q) ∈ Tᶜ}) = 0 := by
    have hs : MeasurableSet (Prod.mk (a (F x)) ⁻¹' Tᶜ) := measurable_prodMk_left hTm.compl
    have b4 := hac _ hx (b1 hx)
    rwa [Measure.map_apply (show Measurable fun y => φ (F x, y) from hφ.comp measurable_prodMk_left) hs] at b4
  exact hTQ (not_not.1 (b2 b3))

end Mix

theorem num_meas (y e : ℝ) : (Measurable fun b : CircleWord => px y e b.w) ∧ Measurable fun b : CircleWord => pc y e b.w := by
  have h : Measurable fun b : CircleWord => b.w := RMk.measurable_cw
  constructor
  · unfold px; fun_prop
  · unfold pc; fun_prop

theorem sw_one {K x c : ℝ} (hx : 0 < x) (hc : 0 < c) : Measurable (sw K x c) := by
  have h := (sw_meas K).comp (measurable_id.prodMk (measurable_const (a := ((x, c) : ℝ × ℝ))))
  have e : (fun g : HField => sw K (gp x) (gp c) g) = sw K x c := by rw [gp_eq hx, gp_eq hc]
  rw [← e]; exact h

/-- The path in the two coordinates. -/
theorem path_eq {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord} (h0 : 0 < ρ) (hF : Far p y ρ e b) {C C' : Curve} (hC : C.trace ⊆ closure half) (hC' : C'.trace ⊆ closure half)
    {σ σ' : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) (hσ' : σ' ∈ Icc (0:ℝ) 1) (h : C.part 0 σ = (C'.part 0 σ').map (targetMap (px y e b.w) ∘ dilation (pc y e b.w))) :
    (C.part 0 σ).map (chS (opb b e)) = (C'.part 0 σ').map (circ y (tp y b.w) ∘ exchange) := by
  obtain ⟨s1, s2, s3⟩ := hF.sins h0
  have t1 : (C.part 0 σ).trace ⊆ closure half := (N72_2Fin.Leg.trace_mono ⟨σ, hσ, rfl⟩).trans hC
  have t2 : (C'.part 0 σ').trace ⊆ closure half := (N72_2Fin.Leg.trace_mono ⟨σ', hσ', rfl⟩).trans hC'
  have hS : Continuous (targetMap (px y e b.w) ∘ dilation (pc y e b.w)) :=
    (N33_1Fin.continuous_targetMap (hF.px_pos h0).ne').comp (N61_1.continuous_dilation (hF.pc_pos h0).ne')
  have he : e ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [hF.lo, hF.wd.gap], hF.hi⟩
  have hz : 0 < (opb b e).z.im := ze_im he
  have h3 : (targetMap (px y e b.w) ∘ dilation (pc y e b.w)) '' (C'.part 0 σ').trace ⊆ closure half := by
    rw [← tr_map subset_rfl hS.continuousOn, ← h]; exact t1
  rw [h, N67_1Fin.map_map' hS.continuousOn ((chS_cont hz).mono h3)]
  exact N60_4Fin.map_congr fun q hq => (circ_eq s1 s2 s3 (t2 hq)).symm

/-- **`CutFam` from its parts.** -/
theorem cutFam_of (h1 : WinStep) (h2 : SwStep) (h3 : WordStep) (h4 : FldStep) : CutFam := by
  intro p hp hc y ρ r0 r1
  have r0' : (0:ℝ) < ρ := by exact_mod_cast r0
  have r1' : (ρ:ℝ) < 1 := by exact_mod_cast r1
  obtain ⟨e, Φ, V, mΦ, mV, hV, hW⟩ := h1 p hp hc y ρ r0 r1
  obtain ⟨hL, hT⟩ := h2 p.K hp.1.1
  have hw := fun n => h3 p hp hc y ρ (e n) r0' r1'
  have mN : ∀ n, Measurable fun b : CircleWord => ((gp (px y (e n) b.w), gp (pc y (e n) b.w)) : ℝ × ℝ) := fun n =>
    (gp_meas.comp (num_meas y (e n)).1).prodMk (gp_meas.comp (num_meas y (e n)).2)
  refine ⟨fun n => wf p.K y (e n), fun n q => sw p.K (gp (px y (e n) q.1.w)) (gp (pc y (e n) q.1.w)) (Φ n q), V,
    ⟨fun n => (hw n).2.1, fun n => ?_, mV, fun n b hb => ((hw n).2.2 b (hV n b hb).1).2.1, fun n b hb => ((hw n).2.2 b (hV n b hb).1).2.2, fun n b hb => ?_⟩, ?_⟩
  · have h := (sw_meas p.K).comp ((mΦ n).prodMk (((num_meas y (e n)).1.comp measurable_fst).prodMk ((num_meas y (e n)).2.comp measurable_fst)))
    exact h
  · obtain ⟨hF, hac⟩ := hV n b hb
    have x0 := hF.px_pos r0'
    have c0 := hF.pc_pos r0'
    have ms := sw_one (K := p.K) x0 c0
    obtain ⟨l1, l2, -⟩ := (hw n).2.2 b hF
    have mb : Measurable fun r : DiskPair => Φ n (b, r.2) := (mΦ n).comp (measurable_const.prodMk measurable_snd)
    show (diskK p.K (-p.b) p.C b).map (fun r : DiskPair => sw p.K (gp (px y (e n) b.w)) (gp (pc y (e n) b.w)) (Φ n (b, r.2))) ≪ (ws p.K (px y (e n) b.w) (pc y (e n) b.w) (opb b (e n)).word).field p.K
    rw [gp_eq x0, gp_eq c0, ← hL _ _ _ l1 x0 c0 l2, show (fun r : DiskPair => sw p.K (px y (e n) b.w) (pc y (e n) b.w) (Φ n (b, r.2))) =
      sw p.K (px y (e n) b.w) (pc y (e n) b.w) ∘ fun r : DiskPair => Φ n (b, r.2) from rfl, ← Measure.map_map ms mb]
    exact hac.map ms
  · intro Ω X _ _ ν F G β hP mβ hG
    have hnd : Nonempty DiskPair := ⟨(default, 0)⟩
    have a2 : ∀ n, ∀ᵐ x ∂ν, β (F x) ∈ V n → Turns p.K (((opb (β (F x)) (e n)).word, gp (px y (e n) (β (F x)).w), gp (pc y (e n) (β (F x)).w)), Φ n (β (F x), (G x).2)) := by
      intro n
      have ma : Measurable fun z : X => ((opb (β z) (e n)).word, gp (px y (e n) (β z).w), gp (pc y (e n) (β z).w)) := ((hw n).1.comp mβ).prodMk ((mN n).comp mβ)
      have mφ : Measurable fun q : X × DiskPair => Φ n (β q.1, q.2.2) := (mΦ n).comp ((mβ.comp measurable_fst).prodMk measurable_snd.snd)
      have mD : MeasurableSet {z : X | β z ∈ V n} := mβ (mV n)
      refine mix_ae (Q := {q | Turns p.K q}) hG ma mφ (N40_1Fin.fk p.K Prod.fst measurable_fst) mD (hT _ _ _ inferInstance ma ?_) fun z hz => (hV n _ hz).2
      filter_upwards [ae_restrict_mem mD] with z hz
      obtain ⟨hF, -⟩ := hV n _ hz
      obtain ⟨l1, l2, -⟩ := (hw n).2.2 _ hF
      refine ⟨l1, gp_pos _, gp_pos _, ?_⟩
      show (ws p.K (gp (px y (e n) (β z).w)) (gp (pc y (e n) (β z).w)) (opb (β z) (e n)).word).legal
      rw [gp_eq (hF.px_pos r0'), gp_eq (hF.pc_pos r0')]; exact l2
    filter_upwards [hW Ω X ν F G β hP mβ hG, ae_all_iff.2 a2] with x b1 b2 hWd s hs
    obtain ⟨n, hv, ⟨σ, hσ, e1, hit⟩, hf⟩ := b1 hWd s hs
    obtain ⟨hF, -⟩ := hV n _ hv
    have x0 := hF.px_pos r0'
    have c0 := hF.pc_pos r0'
    have hTu := b2 n hv
    rw [gp_eq x0, gp_eq c0] at hTu
    obtain ⟨t1, t2, t3⟩ := hTu
    obtain ⟨σ', hσ', e2⟩ := t3 σ hσ hit
    refine ⟨n, hv, ⟨σ', hσ', ?_⟩, ?_⟩
    · rw [e1]
      show _ = ((crd p.K (wf p.K y (e n) (β (F x))) (sw p.K (gp (px y (e n) (β (F x)).w)) (gp (pc y (e n) (β (F x)).w)) (Φ n (β (F x), (G x).2)))).part 0 σ').map _
      rw [gp_eq x0, gp_eq c0]
      exact path_eq r0' hF t1 t2 hσ hσ' e2
    · show ∃ c : ℝ, rd (dual p.K) ρ (tp y (β (F x)).w) (centeredOut (dual p.K) (sw p.K (gp (px y (e n) (β (F x)).w)) (gp (pc y (e n) (β (F x)).w)) (Φ n (β (F x), (G x).2)))) = _
      rw [gp_eq x0, gp_eq c0]
      exact h4 p hp y ρ (e n) r0' r1' _ hF _ _ hf

/-- **`AbsCut` from the four parts.** -/
theorem absCut_of' (h1 : WinStep) (h2 : SwStep) (h3 : WordStep) (h4 : FldStep) : AbsCut := absCut_of (cutFam_of h1 h2 h3 h4)

end IGBlueprint.Lib.N72_7Fin.Acn
