import IGBlueprint.Lib.N5_3FinFlip
import IGBlueprint.Lib.N5_3FinPair
import IGBlueprint.Lib.N4_7Reg

/-! **Both conditional statements from a pair law of the two curves.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR
  IGBlueprint.Lib.N4_7

variable {k e b : ℝ} {w₁ w₂ w : Word}

theorem ae_measurable_set {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∃ G : Set X, MeasurableSet G ∧ (∀ x ∈ G, p x) ∧ ∀ᵐ x ∂μ, x ∈ G := by
  obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨tᶜ, h2.compl, fun x hx => ?_, ?_⟩
  · by_contra hn; exact hx (h1 hn)
  · rw [ae_iff]
    simpa using h3

/-- A measurable set of fields of full measure on which the Sobolev bound holds. -/
theorem exists_sobolev_set (hk : ordinary k) (hw : w.legal) {s : ℝ} (hs : 0 < s) :
    ∃ S : Set HField, MeasurableSet S ∧ (∀ u ∈ S, NegSob s u) ∧ ∀ᵐ u ∂w.field k, u ∈ S := by
  have h := N4_7Reg.conj2 k hk w (N5_2.ready_of_legal hw)
  have hP := isProb_paired hk (N5_2.ready_of_legal hw)
  have hf : IsProbabilityMeasure (w.field k) := by
    rw [← N37_3.paired_snd hk.1 hw.1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hP
  have hp := path_of_graph hk.1 hw.1 (P := w.field k) (X := fun u => u)
    ⟨aemeasurable_id, Measure.map_id⟩
  rw [← hp.2] at h
  exact ae_measurable_set ((ae_of_ae_map hp.1 h).mono fun u hu => hu s hs)

theorem field_ae (hk : 0 < k) (hw : w.ordered) {S : Set HField} (h : ∀ᵐ u ∂w.field k, u ∈ S) :
    ∀ᵐ x ∂paired k w, x.2 ∈ S := by
  rw [← N37_3.paired_snd hk hw] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

theorem lam_ne (hk : 0 < k) : lam k ≠ 0 := (N5_3.lam_pos hk).ne'

/-- The outcome in one order. -/
theorem order_conditional {σ : Side} {κ : Kernel Curve Curve} {N : Kernel (Curve × Curve) HField}
    {g : (Curve × Curve) × ℂ → ℝ} {d : ℝ} {S : Set HField} (O : Order k w₁ w₂ b e σ κ N g d S)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F Y : Ω → Curve}
    {h : Ω → HField} (hm : AEMeasurable (fun ω => ((F ω, Y ω), h ω)) P)
    (hT : P.map (fun ω => ((F ω, Y ω), h ω)) = (chordal k w₁ ⊗ₘ κ) ⊗ₘ N) :
    Conditional P F (fun ω => (Y ω, shift (h ω) e)) (ReadsSecond k σ w₂ b) := by
  have := O.markov
  have := O.markovN
  have hP₁ : IsProbabilityMeasure (paired k w₁) := isProb_paired O.hk (N5_2.ready_of_legal O.legal₁)
  have : IsProbabilityMeasure (chordal k w₁) :=
    StageLaw.isProbabilityMeasure_chordal O.hk.1 O.legal₁.1
  have hF : AEMeasurable F P := (measurable_fst.comp measurable_fst).comp_aemeasurable hm
  have hG : AEMeasurable (fun ω => (Y ω, shift (h ω) e)) P :=
    ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_shift e).comp measurable_snd)).comp_aemeasurable hm
  have hsp := measurable_shiftPair e
  have e0 : (P.map fun ω => ((F ω, Y ω), h ω)).map MeasurableEquiv.prodAssoc =
      chordal k w₁ ⊗ₘ (κ ⊗ₖ N) := by rw [hT, Measure.compProd_assoc']
  have e1 : P.map (fun ω => (F ω, (Y ω, shift (h ω) e))) =
      chordal k w₁ ⊗ₘ (κ ⊗ₖ N).map fun x => (x.1, shift x.2 e) := by
    rw [Measure.compProd_map hsp, ← e0, AEMeasurable.map_map_of_aemeasurable
      MeasurableEquiv.prodAssoc.measurable.aemeasurable hm,
      AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hsp).aemeasurable
        (MeasurableEquiv.prodAssoc.measurable.comp_aemeasurable hm)]
    rfl
  have hK : IsMarkovKernel ((κ ⊗ₖ N).map fun x : Curve × HField => (x.1, shift x.2 e)) :=
    Kernel.IsMarkovKernel.map _ hsp
  have e2 : P.map F = chordal k w₁ := by
    have h1 := congrArg (Measure.map Prod.fst) e1
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF.prodMk hG)] at h1
    exact h1.trans (Measure.fst_compProd _ _)
  refine conditional_of_kernel hF hG (K := (κ ⊗ₖ N).map fun x => (x.1, shift x.2 e))
    (e1.trans (by rw [e2])) ?_
  rw [e2]
  filter_upwards [O.fibre] with c hc
  rw [Kernel.map_apply _ hsp]
  exact hc.2

theorem single_char_mean (hk : ordinary k) (hl : w.legal) :
    ∃ M : Curve → ℂ → ℝ, Measurable (fun x : ℂ × Curve => M x.2 x.1) ∧
      ∀ᵐ c ∂chordal k w, ∀ p : Pocket, p.ofChord c → PointMean k w p (M c) := by
  have := isProb_paired hk (N5_2.ready_of_legal hl)
  obtain ⟨M, h1, h2⟩ := single_char hk hl
  exact ⟨M, h1, h2.mono fun c hc => hc.2.1⟩

/-- **The two conditional statements for a pair law.** -/
theorem core {d : ℝ} (hk : ordinary k) (hd : 0 < d) {wL wR : Word} (hL : wL.legal) (hR : wR.legal)
    (hw : DiffBy k d wL wR) {J : Measure (Curve × Curve)}
    (hJ : PairLaw k wL wR .right (d / lam k - 2) J)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {L R : Ω → Curve} (hl : PathOf k wL P h L)
    (hr : PathOf k wR P (fun ω => shift (h ω) (-d)) R) :
    Conditional P L (fun ω => (R ω, shift (h ω) (-d))) (ReadsSecond k .right wR (d / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, h ω)) (ReadsSecond k .left wL (d / lam k - 2)) := by
  have hb := N5_3.sep_weight_gt hk.1 hd
  have hlam := lam_ne hk.1
  have heq : -d = -(Side.right.sign * lam k * (2 + (d / lam k - 2))) := by
    show -d = -(1 * lam k * (2 + (d / lam k - 2)))
    field_simp
    ring
  have heq' : d = -(Side.left.sign * lam k * (2 + (d / lam k - 2))) := by
    show d = -(-1 * lam k * (2 + (d / lam k - 2)))
    field_simp
    ring
  set b := d / lam k - 2 with hbdef
  have hoff : Off k (-d) wL wR := fun x hx => by rw [hw x hx]; ring
  have hoff' : Off k d wR wL := fun x hx => hw x fun a => hx a.symm
  obtain ⟨κ, hκ, hJκ, hκH⟩ := hJ.one
  obtain ⟨η, hη, hJη, hηH⟩ := hJ.two
  have hPL := StageLaw.isProbabilityMeasure_chordal hk.1 hL.1
  have hPR := StageLaw.isProbabilityMeasure_chordal hk.1 hR.1
  have hJP : IsProbabilityMeasure J := by rw [hJκ]; infer_instance
  have hfst : J.map Prod.fst = chordal k wL := by rw [hJκ]; exact Measure.fst_compProd _ _
  have hsnd : J.map Prod.snd = chordal k wR := by
    have h1 := congrArg (Measure.map Prod.fst) hJη
    rw [Measure.map_map measurable_fst measurable_swap] at h1
    exact h1.trans (Measure.fst_compProd _ _)
  -- the pairs
  obtain ⟨M₁, hM₁m, hM₁⟩ := single_char_mean hk hL
  obtain ⟨M₂, hM₂m, hM₂⟩ := single_char_mean hk hR
  have a1 : ∀ᵐ x ∂J, x ∈ Reads .right := by rw [hJκ]; exact ae_reads hk hL hκH
  have a2 : ∀ᵐ x ∂J, x.swap ∈ Reads .left := by
    have h1 : ∀ᵐ x ∂J.map Prod.swap, x ∈ Reads .left := by rw [hJη]; exact ae_reads hk hR hηH
    exact ae_of_ae_map measurable_swap.aemeasurable h1
  rw [← hfst] at hM₁
  rw [← hsnd] at hM₂
  have hthin : ∀ᵐ x ∂J, x ∈ ThinPair (1 + k / 8) := by
    have t1 := N4_7Meas.conj1 k hk wL (N5_2.ready_of_legal hL)
    have t2 := N4_7Meas.conj1 k hk wR (N5_2.ready_of_legal hR)
    rw [← hfst] at t1
    rw [← hsnd] at t2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable t1,
      ae_of_ae_map measurable_snd.aemeasurable t2] with x x1 x2
    exact ⟨x1, x2⟩
  have hall : ∀ᵐ x ∂J, x ∈ ThinPair (1 + k / 8) ∧ Duo x.1 x.2 .right ∧
      (∀ p : Pocket, p.ofChord x.1 → PointMean k wL p (M₁ x.1)) ∧
      ∀ q : Pocket, q.ofChord x.2 → PointMean k wR q (M₂ x.2) := by
    filter_upwards [hthin, a1, a2, ae_of_ae_map measurable_fst.aemeasurable hM₁,
      ae_of_ae_map measurable_snd.aemeasurable hM₂] with x x0 x1 x2 x3 x4
    exact ⟨x0, ⟨x1.1, pasted_of_reads x1, pasted_of_reads x2⟩, x3, x4⟩
  obtain ⟨G, hGm, hG, hGae⟩ := ae_measurable_set hall
  obtain ⟨g, hgm, hg⟩ := exists_joint_mean (k := k) (w₁ := wL) (w₂ := wR) (e := -d) hM₁m hM₂m hGm
    (fun x hx => (hG x hx).2.1) (fun x hx p hp _ => (hG x hx).2.2.1 p hp)
    (fun x hx q hq _ => (hG x hx).2.2.2 q hq)
  -- the kernel
  obtain ⟨S, hSm, hSN, hSae⟩ := exists_sobolev_set hk hL (s := 1 / 8) (by norm_num)
  have hdim : ENNReal.ofReal (1 + k / 8) < ENNReal.ofReal (2 - 2 * (1 / 8)) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
    have := hk.2
    linarith
  obtain ⟨N, hNM, hN⟩ := exists_field_kernel hgm (by norm_num) (by norm_num) hdim hSm hSN
  have hNK : Kernelizes N g (1 + k / 8) S := fun x hx _ ν a b c => hN x hx ν a b c
  have O₁ : Order k wL wR b (-d) .right κ N g (1 + k / 8) S :=
    ⟨hk, hL, hR, hb, hoff, heq, hκ, hκH, hNM, hNK, hgm, hSm, field_ae hk.1 hL.1 hSae, by
      rw [← hJκ]
      exact hGae.mono fun x hx => ⟨(hG x hx).1, (hG x hx).2.1, hg x hx⟩⟩
  have hNK' := flip_kernelizes (e := -d) hNK hSm
  have hS' : ∀ᵐ u ∂wR.field k, u ∈ (fun u : HField => shift u (- -d)) ⁻¹' S := by
    rw [← field_shift hoff]
    refine (ae_map_iff (measurable_shift (-d)).aemeasurable
      (hSm.preimage (measurable_shift (- -d)))).2 (hSae.mono fun u hu => ?_)
    show shift (shift u (-d)) (- -d) ∈ S
    rwa [shift_back]
  have O₂ : Order k wR wL b d .left η (flipKernel N (-d)) (fun p => g (p.1.swap, p.2) + -d)
      (1 + k / 8) ((fun u : HField => shift u (- -d)) ⁻¹' S) :=
    ⟨hk, hR, hL, hb, hoff', heq', hη, hηH, inferInstance, hNK',
      (hgm.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd)).add_const _,
      hSm.preimage (measurable_shift _), field_ae hk.1 hR.1 hS', by
      have hsw : ∀ᵐ x ∂J.map Prod.swap, x ∈ Prod.swap ⁻¹' G := by
        refine (ae_map_iff measurable_swap.aemeasurable (hGm.preimage measurable_swap)).2
          (hGae.mono fun x hx => ?_)
        show x.swap.swap ∈ G
        rwa [Prod.swap_swap]
      rw [← hJη]
      refine hsw.mono fun x hx => ?_
      obtain ⟨x0, x1, -⟩ := hG x.swap hx
      have h1 := (hg x.swap hx).flip x1
      rw [neg_neg] at h1
      exact ⟨⟨x0.2, x0.1⟩, x1.symm, h1⟩⟩
  -- the triple
  set Q := (chordal k wL ⊗ₘ κ) ⊗ₘ N with hQ
  have hQP : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  let Θ : (Curve × Curve) × HField → (Curve × Curve) × HField := fun x => (x.1.swap, shift x.2 (-d))
  have hΘ : Measurable Θ :=
    (measurable_swap.comp measurable_fst).prodMk ((measurable_shift (-d)).comp measurable_snd)
  have hQ' : Q.map Θ = (chordal k wR ⊗ₘ η) ⊗ₘ flipKernel N (-d) := by
    rw [← hJη, ← triple_flip N (-d), hQ, ← hJκ]
  have hrd : Measurable fun x : (Curve × Curve) × HField => (x.1.1, x.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have q1 : PathOf k wL Q (fun x => x.2) (fun x => x.1.1) := ⟨hrd.aemeasurable, O₁.paired_first⟩
  have q2 : PathOf k wR Q (fun x => shift x.2 (-d)) (fun x => x.1.2) := by
    have h1 := O₂.paired_first
    rw [← hQ', Measure.map_map hrd hΘ] at h1
    exact ⟨(hrd.comp hΘ).aemeasurable, h1⟩
  have hT : P.map (fun ω => ((L ω, R ω), h ω)) = Q :=
    (triple_unique hk.1 hL.1 hR.1 hl hr q1 q2).trans Measure.map_id
  have hm : AEMeasurable (fun ω => ((L ω, R ω), h ω)) P :=
    ((measurable_fst.comp_aemeasurable hl.1).prodMk (measurable_fst.comp_aemeasurable hr.1)).prodMk
      (measurable_snd.comp_aemeasurable hl.1)
  refine ⟨order_conditional O₁ hm hT, ?_⟩
  have hT' : P.map (fun ω => ((R ω, L ω), shift (h ω) (-d))) =
      (chordal k wR ⊗ₘ η) ⊗ₘ flipKernel N (-d) := by
    rw [← hQ', ← hT, AEMeasurable.map_map_of_aemeasurable hΘ.aemeasurable hm]
    rfl
  have h2 := order_conditional O₂ (hΘ.comp_aemeasurable hm) hT'
  have e : (fun ω => (L ω, shift (shift (h ω) (-d)) d)) = fun ω => (L ω, h ω) := funext fun ω => by
    have h3 := shift_back (h ω) (-d)
    rw [neg_neg] at h3
    rw [h3]
  rw [← e]
  exact h2

end IGBlueprint.Lib.N5_3Fin
