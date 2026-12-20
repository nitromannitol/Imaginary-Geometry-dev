import IGBlueprint.Lib.N35_2DiskLive
import IGBlueprint.Lib.N35_2FusedConvergence
import IGBlueprint.Lib.N35_2FusionProjection
import IGBlueprint.Lib.N35_2ExpandedRecord
import IGBlueprint.Lib.N35_2RecordCompare
import IGBlueprint.Lib.N21_2JointRead

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_2 IGBlueprint.Lib.OneRad LQGMetric

def expandJoint (a : CircleWord) (x : DiskPair) : DiskPair := (expandFusion a x.1,x.2)

theorem measurable_expandJoint (a : CircleWord) : Measurable (expandJoint a) :=
  ((measurable_expandFusion a).comp measurable_fst).prodMk measurable_snd

theorem predictable_fusion_eq (a : CircleWord) {q b : ℝ} (r : Radial)
    (t : ℝ≥0) (φ : DiskTest) (n : ℕ) :
    predictableSum (fun x : Radial => fun u => against (x.poisson u) φ)
      (fun u x => x.innovation a q b u) (fun _ => (t:ℝ≥0∞)) n (expandCoincident a r) =
    predictableSum (fun x : Radial => fun u => against (x.poisson u) φ)
      (fun u x => x.innovation (fusedWord a) q b u) (fun _ => (t:ℝ≥0∞)) n r := by
  unfold predictableSum
  simp only [expanded_innovation_eq,expanded_poisson_eq]

theorem fusion_raw_sum_aemeasurable {P : Measure DiskPair} {a : CircleWord} {q b : ℝ}
    (hc : ∀ᵐ x ∂P, x.1∈IGBlueprint.Lib.RadTransfer.Cont) (t : ℝ≥0) (φ : DiskTest) (n : ℕ) :
    AEMeasurable (predictableSum (fun x : DiskPair => fun u => against (x.1.poisson u) φ)
      (fun u x => x.1.innovation a q b u) (fun _ => (t:ℝ≥0∞)) n) P := by
  have hc' : ∀ᵐ r ∂P.map Prod.fst, r∈IGBlueprint.Lib.RadTransfer.Cont :=
    (ae_map_iff measurable_fst.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 hc
  have he := ae_of_ae_map measurable_fst.aemeasurable (ae_disk_raw_sum_eq_read (a:=a) (q:=q) (b:=b) hc' (fun _=>t) φ n)
  have hm : Measurable (fun x : DiskPair => diskPredRead a q b (fun _=>(t:ℝ≥0∞)) φ n (encodeRadial x.1)) :=
    (measurable_diskPredRead a q b measurable_const φ n).comp (measurable_encodeRadial.comp measurable_fst)
  exact hm.aemeasurable.congr (Filter.EventuallyEq.symm he)

theorem fusion_disk_mean_eq {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    {P₁ P₂ : Measure DiskPair} {f₁ f₂ : Ω → DiskPair}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hQ₁ : Q.map f₁=P₁) (hQ₂ : Q.map f₂=P₂)
    {a : CircleWord} {q b C : ℝ} (hq : 0 < q) (h0 : ∀ i, a.gap i=0) (t : ℝ≥0)
    (hc₁ : ∀ᵐ x ∂P₁, x.1∈IGBlueprint.Lib.RadTransfer.Cont)
    (hc₂ : ∀ᵐ x ∂P₂, x.1∈IGBlueprint.Lib.RadTransfer.Cont)
    (he : ∀ᵐ x ∂Q, (f₁ x).1 = expandCoincident a (f₂ x).1)
    {M₁ M₂ : DiskPair → DiskField} (hM₁ : AEMeasurable M₁ P₁) (hM₂ : AEMeasurable M₂ P₂)
    (h₁ : FieldMartAt P₁ (fun u x => x.1.innovation a q b u) (fun _ => (t:ℝ≥0∞))
      (fun x u => x.1.poisson u) (a.harmonic q C) (fun x => x.1.residual t) M₁)
    (h₂ : FieldMartAt P₂ (fun u x => x.1.innovation (fusedWord a) q b u) (fun _ => (t:ℝ≥0∞))
      (fun x u => x.1.poisson u) ((fusedWord a).harmonic q (shiftedFusionConstant a q C))
      (fun x => x.1.residual t) M₂) :
    M₁ ∘ f₁ =ᵐ[Q] M₂ ∘ f₂ := by
  have hEq (φ : DiskTest) : ∀ᵐ x ∂Q, M₁ (f₁ x) φ=M₂ (f₂ x) φ := by
    let F (c : CircleWord) n := predictableSum (fun x : DiskPair => fun u => against (x.1.poisson u) φ)
      (fun u x => x.1.innovation c q b u) (fun _ => (t:ℝ≥0∞)) n
    let g₁ (x : DiskPair) := against (a.harmonic q C) φ-M₁ x φ
    let g₂ (x : DiskPair) := against ((fusedWord a).harmonic q (shiftedFusionConstant a q C)) φ-M₂ x φ
    have hm₁ : AEMeasurable g₁ P₁ := aemeasurable_const.sub ((measurable_distOn_apply φ).comp_aemeasurable hM₁)
    have hm₂ : AEMeasurable g₂ P₂ := aemeasurable_const.sub ((measurable_distOn_apply φ).comp_aemeasurable hM₂)
    have hl₁ : TendstoInMeasure Q (fun n => F a n ∘ f₁) atTop (g₁ ∘ f₁) :=
      (tendstoInMeasure_map_iff_ae hf₁
        (fun n => hQ₁.symm ▸ fusion_raw_sum_aemeasurable (q := q) (b := b) hc₁ t φ n)
        (hQ₁.symm ▸ hm₁)).1 (hQ₁.symm ▸ h₁.1 φ)
    have hl₂ : TendstoInMeasure Q (fun n => F (fusedWord a) n ∘ f₂) atTop (g₂ ∘ f₂) :=
      (tendstoInMeasure_map_iff_ae hf₂
        (fun n => hQ₂.symm ▸ fusion_raw_sum_aemeasurable (q := q) (b := b) hc₂ t φ n)
        (hQ₂.symm ▸ hm₂)).1 (hQ₂.symm ▸ h₂.1 φ)
    have hs (n : ℕ) : F (fusedWord a) n ∘ f₂ =ᵐ[Q] F a n ∘ f₁ := by
      filter_upwards [he] with x hx
      change predictableSum (fun y : Radial => fun u => against (y.poisson u) φ)
        (fun u y => y.innovation (fusedWord a) q b u) (fun _ => (t:ℝ≥0∞)) n (f₂ x).1 =
        predictableSum (fun y : Radial => fun u => against (y.poisson u) φ)
        (fun u y => y.innovation a q b u) (fun _ => (t:ℝ≥0∞)) n (f₁ x).1
      rw [hx,predictable_fusion_eq]
    have hl₂' := hl₂.congr hs (Filter.EventuallyEq.rfl)
    filter_upwards [tendstoInMeasure_ae_unique hl₁ hl₂'] with x hx
    change against (a.harmonic q C) φ-M₁ (f₁ x) φ = against ((fusedWord a).harmonic q (shiftedFusionConstant a q C)) φ-M₂ (f₂ x) φ at hx
    rw [fused_harmonic_eq h0 hq C] at hx
    linarith
  filter_upwards [ae_all_iff.2 (fun c : CoordJ => hEq (comb dWin c))] with x hx
  apply injective_pairJ dWin
  funext c
  exact hx c

/-- The chosen disk kernel of an entirely coincident word is exactly
the image of the chosen single-force disk kernel under label expansion. -/
theorem diskK_expanded_fusion {q b C : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2 < a.total) (h0 : ∀ i, a.gap i = 0) :
    diskK q b C a = (diskK q b (shiftedFusionConstant a q C) (fusedWord a)).map (expandJoint a) := by
  let c := fusedWord a
  let P₁ := diskK q b C a
  let P₂ := diskK q b (shiftedFusionConstant a q C) c
  have hc0 (i : c.Idx) : c.gap i = 0 := by
    change (CircleWord.one a.w a.w a.total).gap i = 0
    unfold CircleWord.gap
    rw [one_v,one_offset]
    simp [CircleWord.one]
  have hct : c.total = a.total := by
    change (CircleWord.one a.w a.w a.total).total = _
    unfold CircleWord.total
    simp only [one_ρ]
    change (∑ _ : Fin 1,a.total) = _
    simp [CircleWord.total]
  have hcl : c.legal := zero_gap_legal hc0 (by rwa [hct])
  obtain ⟨hP₁,hpath₁,hcont₁,M₁,hM₁⟩ := diskK_live_stops (b := b) (C := C) hq ha
  obtain ⟨hP₂,hpath₂,hcont₂,M₂,hM₂⟩ := diskK_live_stops (b := b) (C := shiftedFusionConstant a q C) hq hcl
  letI : IsProbabilityMeasure P₁ := hP₁
  letI : IsProbabilityMeasure P₂ := hP₂
  have hMap : P₁.map Prod.fst = P₂.map (expandFusion a ∘ Prod.fst) := by
    rw [←Measure.map_map (measurable_expandFusion a) measurable_fst,hpath₁,hpath₂]
    have he : expandFusion a =ᵐ[radial q (b/Real.sqrt q) c] expandCoincident a :=
      (ae_radial_live_cuts (μ := b/Real.sqrt q) hq hcl.1 (legal_not_killed hcl)).mono fun r hr => expandFusion_eq a hr.1
    rw [Measure.map_congr he,coincident_radial_map (μ := b/Real.sqrt q) hq ha.1 h0 hc ⟨le_rfl,by positivity⟩]
    simp only [OneRadial,c,fusedWord,add_zero]
  obtain ⟨Q,hQ,hQ₂,hQ₁⟩ := lift_coupling (P:=P₂) (T:=P₁) ((measurable_expandFusion a).comp measurable_fst).aemeasurable hMap
  letI := hQ
  let f₁ (x : DiskPair × DiskField) : DiskPair := (expandFusion a x.1.1,x.2)
  let f₂ : DiskPair × DiskField → DiskPair := Prod.fst
  have hf₁ : Measurable f₁ := ((measurable_expandFusion a).comp measurable_fst.fst).prodMk measurable_snd
  have hf₂ : Measurable f₂ := measurable_fst
  have he : ∀ᵐ x ∂Q, (f₁ x).1=expandCoincident a (f₂ x).1 := by
    have hh : ∀ᵐ x ∂Q.map f₂, x.1 ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ x.1.life=⊤ := by rw [show Q.map f₂=P₂ from hQ₂]; exact hcont₂
    have h := ae_of_ae_map hf₂.aemeasurable hh
    exact h.mono fun x hx => expandFusion_eq a hx.1
  let P₃ := P₂.map (expandJoint a)
  haveI : IsProbabilityMeasure P₃ := (Measure.isProbabilityMeasure_map_iff (measurable_expandJoint a).aemeasurable).2 inferInstance
  have hc₃ : ∀ᵐ x ∂P₃, x.1∈IGBlueprint.Lib.RadTransfer.Cont ∧ x.1.life=⊤ := by
    apply (ae_map_iff (measurable_expandJoint a).aemeasurable ((IGBlueprint.Lib.RadTransfer.measurableSet_cont.inter
      (measurableSet_eq_fun IGBlueprint.Lib.OneUnique.measurable_life measurable_const)).preimage measurable_fst)).2
    filter_upwards [hcont₂] with x hx
    change expandFusion a x.1 ∈ _ ∧ (expandFusion a x.1).life=⊤
    rw [expandFusion_eq a hx.1]
    exact ⟨expandCoincident_continuous hx.1,hx.2⟩
  change P₁=P₃
  apply jointRead_eq_of_record _ hcont₁ hc₃
  intro t
  have hmean := fusion_disk_mean_eq hf₁ hf₂ hQ₁ hQ₂ hq h0 t
    (hcont₁.mono fun _ h => h.1) (hcont₂.mono fun _ h => h.1) he
    (hM₁ t).1.1 (hM₂ t).1.1 (hM₁ t).2 (hM₂ t).2
  have hr : (fun x : DiskPair => x.1.record a t) ∘ f₁ =ᵐ[Q]
      expandRecord a t ∘ (fun x : DiskPair => x.1.record c t) ∘ f₂ :=
    he.mono fun x hx => by simp only [Function.comp_apply,hx,expanded_record_eq]; rfl
  have hA : (fun x : DiskPair => x.1.residual t) ∘ f₁ =ᵐ[Q] (fun x : DiskPair => x.1.residual t) ∘ f₂ :=
    he.mono fun x hx => by simp only [Function.comp_apply,hx,expanded_residual_eq]
  have hcmp := common_record_field_eq hf₁ hf₂ hQ₁ hQ₂
    ((measurable_fixed_record a t).comp measurable_fst) ((measurable_fixed_record c t).comp measurable_fst)
    (measurable_expandRecord a t) hr hmean hA (hM₁ t).1 (hM₂ t).1
  let G (x : IGBlueprint.Lib.RMk.Rec × DiskField) := (x.1.2.1,x.2)
  have hm : Measurable G := measurable_fst.snd.fst.prodMk measurable_snd
  have h' := congrArg (fun μ : Measure (IGBlueprint.Lib.RMk.Rec × DiskField) => μ.map G) hcmp
  have hR₁ : Measurable (fun x : DiskPair => (x.1.record a t,x.2)) := ((measurable_fixed_record a t).comp measurable_fst).prodMk measurable_snd
  have hR₂ : Measurable (fun x : DiskPair => (expandRecord a t (x.1.record c t),x.2)) := ((measurable_expandRecord a t).comp ((measurable_fixed_record c t).comp measurable_fst)).prodMk measurable_snd
  change (P₁.map (fun x : DiskPair => (x.1.record a t,x.2))).map G = (P₂.map (fun x : DiskPair => (expandRecord a t (x.1.record c t),x.2))).map G at h'
  rw [Measure.map_map hm hR₁,Measure.map_map hm hR₂] at h'
  change P₁.map (fun x => (x.1.past t,x.2)) = P₂.map (fun x => ((expandRecord a t (x.1.record c t)).2.1,x.2)) at h'
  rw [h']
  have hpast : Measurable (fun x : DiskPair => (x.1.past t,x.2)) := ((measurable_radial_past t).comp measurable_fst).prodMk measurable_snd
  change _ = (P₂.map (expandJoint a)).map (fun x : DiskPair => (x.1.past t,x.2))
  rw [Measure.map_map hpast (measurable_expandJoint a)]
  apply Measure.map_congr
  filter_upwards [hcont₂] with x hx
  change ((expandRecord a t (x.1.record c t)).2.1,x.2) = ((expandFusion a x.1).past t,x.2)
  rw [expandFusion_eq a hx.1,←expanded_record_eq]
  rfl

end IGBlueprint.Lib.N35_2
