import IGBlueprint.Lib.PrintedIVPlane

/-!
# From the frame of the seed back to the frame of the field of the counterflow line

For a counterflow line from `z` the seed reads `-h`, translated by `z`. A conditional Markov
property proved for the seed is carried back here to the field `h`: change of sign, translation by
`z`, and subtraction of the singularity `α arg (· - z) + β log ‖· - z‖`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib
open IGBlueprint.Lib.N34_3 (moveRed moveField_zero_apply mass_tpush measurable_moveRed)

/-! ## Translation and change of sign of the field modulo `r` -/

private theorem frame_tpush_apply (w : ℂ) (φ : Test ⊤) (y : ℂ) :
    PlaneTurn.tpush w φ y = φ (y - w) := by
  have h := PlaneTurn.tpush_add w φ (y - w)
  rwa [sub_add_cancel] at h

private theorem frame_tpush_cancel (w : ℂ) (φ : Test ⊤) :
    PlaneTurn.tpush (-w) (PlaneTurn.tpush w φ) = φ := by
  ext y
  rw [frame_tpush_apply, frame_tpush_apply]
  congr 1
  ring

private theorem frame_tpush_back (z : ℂ) (φ : Test ⊤) :
    PlaneTurn.tpush z (PlaneTurn.tpush (-z) φ) = φ := by
  have := frame_tpush_cancel (-z) φ
  rwa [neg_neg] at this

private theorem frame_moveRed_moveRed {r : ℝ} (hr : 0 < r) (w : ℂ) (q : WPField r) :
    moveRed r w (moveRed r (-w) q) = q := by
  set g := moveField ⊤ (-w) 0 q.rep with hg
  set j : ℤ := -⌊g (unitTest ⊤) / r⌋ with hj
  have h1 : (moveRed r (-w) q).rep = shift g (j * r) := by
    change (reduceField r g).rep = _
    rw [N21_2.rep_reduce hr]
    simp [N21_2.canon, hj]
  have h2 : moveField ⊤ w 0 (shift g (j * r)) = shift q.rep (j * r) := by
    refine DFunLike.ext _ _ fun φ => ?_
    rw [moveField_zero_apply, N21_2.shift_apply, N21_2.shift_apply, hg, moveField_zero_apply,
      frame_tpush_cancel, mass_tpush]
  change reduceField r (moveField ⊤ w 0 (moveRed r (-w) q).rep) = q
  rw [h1, h2]
  exact ((Quot.sound ⟨j, rfl⟩ :
    reduceField r q.rep = reduceField r (shift q.rep (j * r))).symm).trans
    (N21_2.reduce_rep hr q)

private theorem frame_measurable_negRed {r : ℝ} (hr : 0 < r) : Measurable (negRed r) := by
  have hneg : Measurable fun g : Fld ⊤ => -g :=
    LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => (LQGMetric.GFFInv.measurable_pair φ).neg
  exact (N21_2.measurable_reduce r).comp (hneg.comp (N21_2.measurable_rep hr))

private theorem frame_negRed_negRed {r : ℝ} (hr : 0 < r) (q : WPField r) :
    negRed r (negRed r q) = q := by
  set j : ℤ := -⌊(-q.rep) (unitTest ⊤) / r⌋ with hj
  have h1 : (negRed r q).rep = shift (-q.rep) (j * r) := by
    change (reduceField r (-q.rep)).rep = _
    rw [N21_2.rep_reduce hr]
    simp [N21_2.canon, hj]
  have h2 : -shift (-q.rep) (j * r) = shift q.rep ((-j : ℤ) * r) := by
    refine DFunLike.ext _ _ fun φ => ?_
    change -(shift (-q.rep) (j * r) φ) = shift q.rep ((-j : ℤ) * r) φ
    rw [N21_2.shift_apply, N21_2.shift_apply]
    change -(-(q.rep φ) + j * r * mass φ) = q.rep φ + ((-j : ℤ) : ℝ) * r * mass φ
    push_cast
    ring
  change reduceField r (-(negRed r q).rep) = q
  rw [h1, h2]
  exact ((Quot.sound ⟨-j, rfl⟩ :
    reduceField r q.rep = reduceField r (shift q.rep ((-j : ℤ) * r))).symm).trans
    (N21_2.reduce_rep hr q)

private theorem frame_character_negRed {r : ℝ} (hr : 0 < r) {φ : Test ⊤} (hφ : resonant r φ)
    (q : WPField r) : (negRed r q).character φ = starRingEnd ℂ (q.character φ) := by
  rw [negRed, N21_2.character_reduce hr hφ]
  change cis (-(q.rep φ)) = starRingEnd ℂ (cis (q.rep φ))
  rw [cis, cis, ← Complex.exp_conj]
  simp

/-- From the field `h` of the counterflow line from `z` to the field read by the seed: change of
sign, then translation by `z`. -/
def counterFrame (p : Seed) (hp : p.good) (z : ℂ) : PlanePair p ≃ᵐ PlanePair p where
  toFun x := (x.1, moveRed p.r z (negRed p.r x.2))
  invFun x := (x.1, negRed p.r (moveRed p.r (-z) x.2))
  left_inv x := by
    have hr := N21_2.seed_r_pos hp
    refine Prod.ext rfl ?_
    change negRed p.r (moveRed p.r (-z) (moveRed p.r z (negRed p.r x.2))) = x.2
    have h := frame_moveRed_moveRed hr (-z) (negRed p.r x.2)
    rw [neg_neg] at h
    rw [h, frame_negRed_negRed hr]
  right_inv x := by
    have hr := N21_2.seed_r_pos hp
    refine Prod.ext rfl ?_
    change moveRed p.r z (negRed p.r (negRed p.r (moveRed p.r (-z) x.2))) = x.2
    rw [frame_negRed_negRed hr, frame_moveRed_moveRed hr]
  measurable_toFun :=
    measurable_fst.prodMk ((measurable_moveRed (N21_2.seed_r_pos hp) z).comp
      ((frame_measurable_negRed (N21_2.seed_r_pos hp)).comp measurable_snd))
  measurable_invFun :=
    measurable_fst.prodMk ((frame_measurable_negRed (N21_2.seed_r_pos hp)).comp
      ((measurable_moveRed (N21_2.seed_r_pos hp) (-z)).comp measurable_snd))

/-- The path is not changed by the change of frame. -/
theorem counterFrame_map_fst (p : Seed) (hp : p.good) (z : ℂ) (J : Measure (PlanePair p)) :
    (J.map (counterFrame p hp z)).map Prod.fst = J.map Prod.fst := by
  rw [Measure.map_map measurable_fst (counterFrame p hp z).measurable]
  rfl

/-- A coupling of the counterflow line, seen in the frame of the seed, obeys the plane
prescription. -/
theorem counterAt_prescription {p : Seed} (hp : p.good) {z : ℂ} {J : Measure (PlanePair p)}
    (h : CounterAt p z J) : PlanePrescription p (J.map (counterFrame p hp z)) := by
  have hr := N21_2.seed_r_pos hp
  have hf : Measurable (IGBlueprint.PrintedIV.flip p) :=
    measurable_fst.prodMk ((frame_measurable_negRed hr).comp measurable_snd)
  have hs : Measurable (seenFrom p z) :=
    measurable_fst.prodMk ((measurable_moveRed hr z).comp measurable_snd)
  have e : J.map (counterFrame p hp z)
      = (J.map (IGBlueprint.PrintedIV.flip p)).map (seenFrom p z) := by
    rw [Measure.map_map hs hf]
    rfl
  rw [e]
  exact h.2.2

/-! ## The observed sigma field, conditional expectations and events -/

/-- The completed observation is carried by a measurable isomorphism. -/
theorem readSigma_comap_equiv {Ω Ω' X : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] (e : Ω ≃ᵐ Ω') (J : Measure Ω) (F : Ω' → X) :
    (readSigma (J.map e) F).comap e = readSigma J (F ∘ e) := by
  have hk : ∀ B : Set Ω',
      Known (J.map e) (observed F) B ↔ Known J (observed (F ∘ e)) (e ⁻¹' B) := by
    intro B
    constructor
    · rintro ⟨C, ⟨D, hD, rfl⟩, hBC⟩
      exact ⟨e ⁻¹' (F ⁻¹' D), ⟨D, hD, rfl⟩, e.measurableEmbedding.ae_map_iff.1 hBC⟩
    · rintro ⟨C, ⟨D, hD, rfl⟩, hBC⟩
      exact ⟨F ⁻¹' D, ⟨D, hD, rfl⟩, e.measurableEmbedding.ae_map_iff.2 hBC⟩
  unfold readSigma
  rw [MeasurableSpace.comap_generateFrom]
  congr 1
  ext A
  constructor
  · rintro ⟨B, ⟨hB, hK⟩, rfl⟩
    exact ⟨e.measurable hB, (hk B).1 hK⟩
  · rintro ⟨hA, hK⟩
    have h1 : e ⁻¹' (e.symm ⁻¹' A) = A := by
      ext x
      simp
    refine ⟨e.symm ⁻¹' A, ⟨e.symm.measurable hA, (hk _).2 ?_⟩, h1⟩
    rwa [h1]

private theorem frame_condExp_comap {Ω Ω' E : Type} [mΩ : MeasurableSpace Ω]
    (m : MeasurableSpace Ω') [mΩ' : MeasurableSpace Ω'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Ω'} (hS : Measurable S)
    (hm : m ≤ mΩ') {f k : Ω' → E} (hf : Integrable f (μ.map S))
    (h : condExp m (μ.map S) f =ᵐ[μ.map S] k) :
    condExp (m.comap S) μ (f ∘ S) =ᵐ[μ] k ∘ S := by
  have hle : m.comap S ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hS.comap_le
  have hint : Integrable ((condExp m (μ.map S) f) ∘ S) μ :=
    integrable_condExp.comp_measurable hS
  have hsm : StronglyMeasurable[m.comap S] ((condExp m (μ.map S) f) ∘ S) :=
    stronglyMeasurable_condExp.comp_measurable (comap_measurable S)
  have e : (condExp m (μ.map S) f) ∘ S =ᵐ[μ] condExp (m.comap S) μ (f ∘ S) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hf.comp_measurable hS)
      (fun _ _ _ => hint.integrableOn) (fun s hs _ => ?_) hsm.aestronglyMeasurable
    obtain ⟨t, ht, rfl⟩ := hs
    change ∫ x in S ⁻¹' t, (condExp m (μ.map S) f) (S x) ∂μ = ∫ x in S ⁻¹' t, f (S x) ∂μ
    rw [← setIntegral_map (hm _ ht)
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable hS.aemeasurable,
      ← setIntegral_map (hm _ ht) hf.aestronglyMeasurable hS.aemeasurable]
    exact setIntegral_condExp hm hf ht
  exact e.symm.trans (ae_of_ae_map hS.aemeasurable h)

private theorem frame_known_comap {Ω Ω' : Type} [MeasurableSpace Ω] {m : MeasurableSpace Ω'}
    [MeasurableSpace Ω'] {μ : Measure Ω} {S : Ω → Ω'} (hS : Measurable S) {A : Set Ω'}
    (h : Known (μ.map S) m A) : Known μ (m.comap S) (S ⁻¹' A) := by
  obtain ⟨B, hB, hAB⟩ := h
  exact ⟨S ⁻¹' B, ⟨B, hB, rfl⟩, ae_of_ae_map hS.aemeasurable hAB⟩

/-! ## The conditional law in the frame of `h` -/

/-- **Change of sign and translation.** A conditional law of the field read by the seed, given the
completed observations `F n` of the path, is carried to the field `h` with the same observations.
The mean changes sign and is translated; the complement is translated. -/
theorem modGreenGiven_counterFrame {p : Seed} (hp : p.good) (z : ℂ) {J : Measure (PlanePair p)}
    [IsFiniteMeasure J] {X : Type} [MeasurableSpace X] (F : ℕ → PlaneRay → X)
    {M₀ : PlanePair p → PlaneField} {A₀ : PlanePair p → Set ℂ}
    (hA : ∀ᵐ x ∂J, IsOpen (A₀ (counterFrame p hp z x)))
    (hG : ModGreenGiven (J.map (counterFrame p hp z))
      (⨆ n, readSigma (J.map (counterFrame p hp z)) (fun y => F n y.1)) Prod.snd M₀ A₀) :
    ModGreenGiven J (⨆ n, readSigma J (fun x => F n x.1)) Prod.snd
      (fun x => -(moveField ⊤ (-z) 0 (M₀ (counterFrame p hp z x))))
      (fun x => (fun w => w + -z) ⁻¹' A₀ (counterFrame p hp z x)) := by
  have hr := N21_2.seed_r_pos hp
  set e := counterFrame p hp z with he
  have hσ : (⨆ n, readSigma (J.map e) (fun y => F n y.1)).comap e
      = ⨆ n, readSigma J (fun x => F n x.1) := by
    rw [MeasurableSpace.comap_iSup]
    exact iSup_congr fun n => readSigma_comap_equiv e J fun y => F n y.1
  have hle₀ : (⨆ n, readSigma (J.map e) (fun y => F n y.1))
      ≤ (inferInstance : MeasurableSpace (PlanePair p)) :=
    iSup_le fun n => MeasurableSpace.generateFrom_le fun _ h => h.1
  have hmv : Measurable (moveField (U := ⊤) ⊤ (-z) 0) :=
    N25_1.measurable_moveField (-z) 0 fun _ _ => by
      change _ ∈ ((⊤ : Window) : Set ℂ)
      rw [N24_5.coe_top_window]
      exact mem_univ _
  have hneg : Measurable fun g : Fld ⊤ => -g :=
    LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => (LQGMetric.GFFInv.measurable_pair φ).neg
  have hT : Measurable fun g : PlaneField => -(moveField ⊤ (-z) 0 g) := hneg.comp hmv
  refine ⟨hT.comp_aemeasurable (hG.1.comp_measurable e.measurable), fun B hB => ?_,
    fun φ hφ => ?_⟩
  · rw [← hσ]
    exact frame_known_comap e.measurable (μ := J) (hG.2.1 _ (hT hB))
  · set ψ := PlaneTurn.tpush (-z) φ with hψdef
    have hψ : resonant p.r ψ := by
      unfold resonant at hφ ⊢
      rwa [hψdef, mass_tpush]
    have hchar : ∀ x : PlanePair p,
        (e x).2.character ψ = starRingEnd ℂ (x.2.character φ) := fun x => by
      change (reduceField p.r (moveField ⊤ z 0 (negRed p.r x.2).rep)).character ψ = _
      rw [N21_2.character_reduce hr hψ, moveField_zero_apply, frame_tpush_back]
      exact frame_character_negRed hr hφ x.2
    have hint : ∀ (ν : Measure (PlanePair p)) [IsFiniteMeasure ν] (χ : Test ⊤),
        resonant p.r χ → Integrable (fun y : PlanePair p => y.2.character χ) ν := by
      intro ν _ χ hχ
      refine Integrable.of_bound ((N21_2.measurable_character hr hχ).comp
        measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
      change ‖cis (y.2.rep χ)‖ ≤ 1
      rw [cis, Complex.norm_exp_ofReal_mul_I]
    have h1 := frame_condExp_comap (⨆ n, readSigma (J.map e) (fun y => F n y.1)) e.measurable
      (μ := J) hle₀ (hint (J.map e) ψ hψ)
      (k := fun y => charGaussian (M₀ y ψ) (greenCov (A₀ y) ψ ψ)) (hG.2.2 ψ hψ)
    rw [hσ] at h1
    have h2 := Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
      (m := ⨆ n, readSigma J (fun x => F n x.1)) (μ := J)
      (f := (fun y : PlanePair p => y.2.character ψ) ∘ e)
      ((hint (J.map e) ψ hψ).comp_measurable e.measurable)
    have e1 : Complex.conjCLE.toContinuousLinearMap ∘
        ((fun y : PlanePair p => y.2.character ψ) ∘ e) = fun x => x.2.character φ := by
      funext x
      change starRingEnd ℂ ((e x).2.character ψ) = x.2.character φ
      rw [hchar]
      exact Complex.conj_conj _
    rw [e1] at h2
    refine h2.symm.trans ?_
    filter_upwards [h1, hA] with x hx hAx
    change starRingEnd ℂ (condExp (⨆ n, readSigma J (fun x => F n x.1)) J
        ((fun y : PlanePair p => y.2.character ψ) ∘ e) x) = _
    rw [hx]
    have hm : (-(moveField ⊤ (-z) 0 (M₀ (e x)))) φ = -(M₀ (e x) ψ) := by
      change -(moveField ⊤ (-z) 0 (M₀ (e x)) φ) = _
      rw [moveField_zero_apply]
    have hcov : greenCov ((fun w => w + -z) ⁻¹' A₀ (e x)) φ φ = greenCov (A₀ (e x)) ψ ψ := by
      have hB : IsOpen ((fun w => w + -z) ⁻¹' A₀ (e x)) :=
        hAx.preimage (continuous_id.add continuous_const)
      have hg : SupercriticalConformalCovariance.IsConformalBijection (fun w => w + z) (A₀ (e x))
          ((fun w => w + -z) ⁻¹' A₀ (e x)) := by
        refine ⟨(differentiable_id.add_const z).differentiableOn, fun w hw => ?_,
          fun _ _ _ _ h => add_right_cancel h, fun w hw => ⟨w + -z, hw, by ring⟩⟩
        change w + z + -z ∈ A₀ (e x)
        rwa [add_neg_cancel_right]
      have h := N21_1Pair.covariance_conformal_subdomain (U := ⊤) (V := ⊤) (O := ⟨_, hAx⟩)
        (Q := ⟨_, hB⟩) (PlaneTurn.bij_translate z) (fun w _ => by
          rw [N24_5.coe_top_window]
          exact mem_univ w) hg ψ ψ
      change greenCov _ (PlaneTurn.tpush z ψ) (PlaneTurn.tpush z ψ) = _ at h
      rwa [frame_tpush_back] at h
    change starRingEnd ℂ (charGaussian (M₀ (e x) ψ) (greenCov (A₀ (e x)) ψ ψ))
      = charGaussian ((-(moveField ⊤ (-z) 0 (M₀ (e x)))) φ)
        (greenCov ((fun w => w + -z) ⁻¹' A₀ (e x)) φ φ)
    rw [hm, hcov, charGaussian, charGaussian, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat]

/-! ## The mean in the frame of `h` -/

/-- The mean represented by `-M₀` translated, with its period. -/
theorem represents_counterFrame (z : ℂ) {p : Seed} {g : ℂ → ℝ} {A : Set ℂ} {M : PlaneField}
    (h : ∃ n : ℤ, Represents M A (fun w => g w + n * p.r)) :
    ∃ n : ℤ, Represents (-(moveField ⊤ (-z) 0 M)) ((fun w => w + -z) ⁻¹' A)
      (fun w => -g (w + -z) + n * p.r) := by
  obtain ⟨n, h⟩ := h
  refine ⟨-n, fun φ hφ => ?_⟩
  have e : ∀ y, PlaneTurn.tpush (-z) φ y = φ (y + z) := fun y => by
    rw [frame_tpush_apply, sub_neg_eq_add]
  have hs : tsupport (PlaneTurn.tpush (-z) φ) ⊆ A := by
    intro y hy
    have e' : (PlaneTurn.tpush (-z) φ : ℂ → ℝ) = (φ : ℂ → ℝ) ∘ (fun y => y + z) := funext e
    rw [e'] at hy
    have h1 : y + z ∈ (fun w => w + -z) ⁻¹' A := hφ (tsupport_comp_subset_preimage _
      (continuous_id.add continuous_const : Continuous fun w : ℂ => w + z) hy)
    change y + z + -z ∈ A at h1
    rwa [add_neg_cancel_right] at h1
  change -(moveField ⊤ (-z) 0 M φ) = _
  rw [moveField_zero_apply, h _ hs,
    ← integral_add_right_eq_self (fun w => (-g (w + -z) + ((-n : ℤ) : ℝ) * p.r) * φ w) z,
    ← integral_neg]
  congr 1
  funext y
  rw [e, add_neg_cancel_right]
  push_cast
  ring

theorem harmonicAt_counterFrame (z : ℂ) {g : ℂ → ℝ} {A : Set ℂ}
    (h : ∀ w ∈ A, InnerProductSpace.HarmonicAt g w) :
    ∀ w ∈ (fun w => w + -z) ⁻¹' A, InnerProductSpace.HarmonicAt (fun w => -g (w + -z)) w :=
  fun _ hw => (N25_2.harmonicAt_comp_add (h _ hw)).neg

/-- The complement of a set translated by `z`. -/
theorem compl_image_add_compl (z : ℂ) (A : Set ℂ) :
    ((fun w => w + z) '' Aᶜ)ᶜ = (fun w => w + -z) ⁻¹' A := by
  rw [image_add_right, preimage_compl, compl_compl]

/-! ## The complement of the path up to a time which may be infinite is open -/

private theorem frame_isClosed_insert_image {η : ℝ → ℂ} (hc : Continuous η)
    (h0 : Tendsto η atBot (𝓝 0)) (hi : Tendsto η atTop (Bornology.cobounded ℂ)) {S : Set ℝ}
    (hS : IsClosed S) : IsClosed (insert (0 : ℂ) (η '' S)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro w hw
  have hw0 : w ≠ 0 := fun h => hw (h ▸ mem_insert _ _)
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (Metric.ball_mem_nhds 0 (half_pos hn)))
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((tendsto_norm_atTop_iff_cobounded.2 hi).eventually_gt_atTop (2 * ‖w‖))
  have hK : IsClosed (η '' (Icc a b ∩ S)) := ((isCompact_Icc.inter_right hS).image hc).isClosed
  have hwK : w ∈ (η '' (Icc a b ∩ S))ᶜ := fun h =>
    hw (mem_insert_of_mem _ (image_mono inter_subset_right h))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl w hwK
  refine ⟨min ε (‖w‖ / 2), lt_min hε (half_pos hn), fun y hy => ?_⟩
  have hyw : ‖y - w‖ < ‖w‖ / 2 := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _)
  have h1 := norm_sub_norm_le w y
  have h2 := norm_sub_norm_le y w
  rw [norm_sub_rev] at h1
  rintro (rfl | ⟨s, hs, rfl⟩)
  · rw [zero_sub, norm_neg] at hyw
    linarith
  · rcases le_or_gt s a with hsa | hsa
    · have := ha s hsa
      rw [dist_zero_right] at this
      linarith
    · rcases le_or_gt b s with hbs | hbs
      · have := hb s hbs
        linarith
      · exact hball (Metric.ball_subset_ball (min_le_left _ _) hy)
          ⟨s, ⟨⟨hsa.le, hbs.le⟩, hs⟩, rfl⟩

/-- Under the law of the ray, the complement of the path up to any time, finite or not, is open. -/
theorem ae_isOpen_off_path {p : Seed} (hp : p.good) (τ : PlaneRay → EReal) :
    ∀ᵐ a ∂p.rayLaw, IsOpen (insert (0 : ℂ) (a.η '' {s : ℝ | (s : EReal) ≤ τ a}))ᶜ := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1,
    (n20_1 p.q p.ρ p.μ hp.1 hp.2).2] with a ha ht
  have hc : Continuous a.η := continuous_iff_continuousAt.2 fun t =>
    ((ha.1 (t + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))
  exact (frame_isClosed_insert_image hc (ha.1 0).1 (N24_5.tendsto_cobounded_of_pt ht)
    (isClosed_le continuous_coe_real_ereal continuous_const)).isOpen_compl

/-- **The counterflow line at a time of its own.** From the Markov property in the frame of the
seed, with the observations `F n` of the path, to the one of the field `h`: mean `-M₀` translated,
complement of the translated path. -/
theorem modGreenGiven_counter_path {p : Seed} (hp : p.good) (z : ℂ) {J : Measure (PlanePair p)}
    (hJ : CounterAt p z J) (hfst : J.map Prod.fst = p.rayLaw) (τ : PlaneRay → EReal)
    {X : Type} [MeasurableSpace X] (F : ℕ → PlaneRay → X) {M₀ : PlanePair p → PlaneField}
    (hG : ModGreenGiven (J.map (counterFrame p hp z))
      (⨆ n, readSigma (J.map (counterFrame p hp z)) (fun y => F n y.1)) Prod.snd M₀
      (fun x => (insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ)) :
    ModGreenGiven J (⨆ n, readSigma J (fun x => F n x.1)) Prod.snd
      (fun x => -(moveField ⊤ (-z) 0 (M₀ (counterFrame p hp z x))))
      (fun x => ((fun w => w + z) ''
        ((insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ)ᶜ)ᶜ) := by
  have := (counterAt_prescription hp hJ).1
  have : IsProbabilityMeasure J := ⟨by
    have h := (counterFrame p hp z).map_apply (μ := J) univ
    rw [measure_univ, preimage_univ] at h
    exact h.symm⟩
  have hA : ∀ᵐ x ∂J, IsOpen (insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ := by
    have h := ae_isOpen_off_path hp τ
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have h := modGreenGiven_counterFrame hp z (J := J) F (M₀ := M₀)
    (A₀ := fun x => (insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ) hA hG
  have e : (fun x : PlanePair p => ((fun w => w + z) ''
        ((insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ)ᶜ)ᶜ)
      = fun x => (fun w => w + -z) ⁻¹'
        (insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ :=
    funext fun x => compl_image_add_compl z _
  rw [e]
  exact h

/-! ## Adding the singularity -/

/-- Adding a fixed distribution to the field adds it to the conditional mean. -/
theorem modGreenGiven_plus {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {r : ℝ}
    (hr : 0 < r) {P : Measure Ω} {h : Ω → WPField r} {M : Ω → PlaneField} {A : Ω → Set ℂ}
    (g : PlaneField) (H : ModGreenGiven P G h M A) :
    ModGreenGiven P G (fun x => (h x).plus g) (fun x => M x + g) A := by
  refine ⟨(N25_2.measurable_add_fld g).comp_aemeasurable H.1,
    fun B hB => H.2.1 _ (N25_2.measurable_add_fld g hB), fun φ hφ => ?_⟩
  have e1 : (fun x => ((h x).plus g).character φ) = cis (g φ) • fun x => (h x).character φ := by
    funext x
    change (reduceField r ((h x).rep + g)).character φ = cis (g φ) * cis ((h x).rep φ)
    rw [N21_2.character_reduce hr hφ]
    change cis ((h x).rep φ + g φ) = _
    rw [cis, cis, cis, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1]
  filter_upwards [condExp_smul (μ := P) (cis (g φ)) (fun x => (h x).character φ) G,
    H.2.2 φ hφ] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  change cis (g φ) * charGaussian (M x φ) (greenCov (A x) φ φ)
    = charGaussian (M x φ + g φ) (greenCov (A x) φ φ)
  rw [cis, charGaussian, charGaussian, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The singularity is locally integrable in the whole plane. -/
theorem locallyIntegrable_insertion_sub (a b : ℝ) (c : ℂ) :
    LocallyIntegrable (fun w => insertion a b (w - c)) := by
  have harg : LocallyIntegrable (fun w : ℂ => Complex.arg (w - c)) :=
    (locallyIntegrable_const Real.pi).mono
      (Complex.measurable_arg.comp (measurable_id.sub_const c)).aestronglyMeasurable
      (ae_of_all _ fun w => by
        simpa only [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using
          Complex.abs_arg_le_pi (w - c))
  have hlog : LocallyIntegrable (fun w : ℂ => Real.log ‖w - c‖) := by
    have h := (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-c))
      (f := fun w : ℂ => Real.log ‖w‖) (μ := volume)).1 (by
        change LocallyIntegrable (fun w : ℂ => Real.log ‖w‖) (volume.map (fun w => w + -c))
        rw [map_add_right_eq_self]
        exact QuantumZipper.K3.locallyIntegrable_log_norm)
    exact h
  exact (harg.smul a).add (hlog.smul b)

/-- A represented mean, plus a locally integrable function. -/
theorem represents_add_regular {A : Set ℂ} {m f : ℂ → ℝ} (hm : ContinuousOn m A)
    (hf : LocallyIntegrable f) {M : PlaneField} (h : Represents M A m) :
    Represents (M + regular ⊤ f) A (fun w => m w + f w) := by
  intro φ hφ
  have h1 : Integrable (fun w => m w * φ w) :=
    (ContinuousOn.integrableOn_compact φ.hasCompactSupport
      ((hm.mono hφ).mul φ.continuous.continuousOn)).integrable_of_forall_notMem_eq_zero
      fun x hx => by
        change m x * φ x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have h2 : Integrable (fun w => f w * φ w) := by
    refine (hf.integrable_smul_right_of_hasCompactSupport φ.continuous
      φ.hasCompactSupport).congr (ae_of_all _ fun w => ?_)
    simp only [smul_eq_mul]
  change M φ + regular ⊤ f φ = _
  rw [h φ hφ, N25_2.regular_apply (hf.locallyIntegrableOn _) φ, ← integral_add h1 h2]
  congr 1
  funext w
  ring

/-- The field `h - α arg (· - z) - β log ‖· - z‖`, modulo `r`. -/
theorem plus_regular_eq_addSing {r : ℝ} (α β : ℝ) (z : ℂ) (q : WPField r) :
    q.plus (regular ⊤ fun w => insertion (-α) (-β) (w - z))
      = reduceField r (addSing (-α) (-β) z q.rep) := rfl

/-! ## Both together, for a time of the curve -/

/-- **Back to the frame of `h`.** A mean `m` represented by `M₀` off the path in the frame of the
seed, with the conditional law, gives a field `M` which represents `-m (· - z)` off the translated
path, with the conditional law of `h`. -/
theorem counter_frame_back {p : Seed} (hp : p.good) (z : ℂ) {J : Measure (PlanePair p)}
    (hJ : CounterAt p z J) (hfst : J.map Prod.fst = p.rayLaw) (τ : PlaneRay → EReal)
    {X : Type} [MeasurableSpace X] (F : ℕ → PlaneRay → X) (m : PlaneRay → ℂ → ℝ)
    (M₀ : PlanePair p → PlaneField)
    (hM₀ : ∀ᵐ y ∂J.map (counterFrame p hp z), ∃ n : ℤ,
      Represents (M₀ y) (insert (0 : ℂ) (y.1.η '' {s : ℝ | (s : EReal) ≤ τ y.1}))ᶜ
        (fun w => m y.1 w + n * p.r))
    (hG : ModGreenGiven (J.map (counterFrame p hp z))
      (⨆ n, readSigma (J.map (counterFrame p hp z)) (fun y => F n y.1)) Prod.snd M₀
      (fun x => (insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ)) :
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, ∃ n : ℤ, Represents (M x)
        ((fun w => w + z) ''
          ((insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ)ᶜ)ᶜ
        (fun w => -m x.1 (w - z) + n * p.r)) ∧
      ModGreenGiven J (⨆ n, readSigma J (fun x => F n x.1)) Prod.snd M
        (fun x => ((fun w => w + z) ''
          ((insert (0 : ℂ) (x.1.η '' {s : ℝ | (s : EReal) ≤ τ x.1}))ᶜ)ᶜ)ᶜ) := by
  refine ⟨fun x => -(moveField ⊤ (-z) 0 (M₀ (counterFrame p hp z x))), ?_,
    modGreenGiven_counter_path hp z hJ hfst τ F hG⟩
  have h := ae_of_ae_map (counterFrame p hp z).measurable.aemeasurable hM₀
  filter_upwards [h] with x hx
  rw [compl_image_add_compl]
  simp only [sub_eq_add_neg]
  exact represents_counterFrame z (g := m x.1) hx

/-- Harmonicity in the frame of `h`. -/
theorem harmonic_back (z : ℂ) (u : ℂ → ℝ) (A : Set ℂ) (h : Harmonic A u) :
    Harmonic ((fun w => w + z) '' Aᶜ)ᶜ (fun w => -u (w - z)) := by
  rw [compl_image_add_compl]
  simp only [sub_eq_add_neg]
  exact harmonicAt_counterFrame z h

/-- The singularity added to the field and to the mean. -/
theorem singularity_added (α β : ℝ) (z : ℂ) (M : PlaneField) (A : Set ℂ) (m : ℂ → ℝ)
    (hm : ContinuousOn m A) (h : Represents M A m) (φ : Test ⊤)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ A) :
    M φ + ∫ w, (-α * Complex.arg (w - z) - β * Real.log ‖w - z‖) * φ w
      = ∫ w, (m w + (-α * Complex.arg (w - z) - β * Real.log ‖w - z‖)) * φ w := by
  have e : (fun w => insertion (-α) (-β) (w - z))
      = fun w => -α * Complex.arg (w - z) - β * Real.log ‖w - z‖ :=
    funext fun w => by
      unfold insertion
      ring
  have hf : LocallyIntegrable (fun w => -α * Complex.arg (w - z) - β * Real.log ‖w - z‖) :=
    e ▸ locallyIntegrable_insertion_sub (-α) (-β) z
  have h1 := represents_add_regular hm hf h φ hφ
  change M φ + regular ⊤ (fun w => -α * Complex.arg (w - z) - β * Real.log ‖w - z‖) φ = _ at h1
  rwa [N25_2.regular_apply (hf.locallyIntegrableOn _)] at h1

end IGBlueprint.PrintedIV
