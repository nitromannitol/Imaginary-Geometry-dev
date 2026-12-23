import IGBlueprint.Lib.N42_1FinFibF
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N42_1FinNull
import IGBlueprint.Lib.N40_1FinL2

/-!
# Node 40.1: the law of the active field given a record

`Fresh Q k R v g`: under `Q` the field `g` has, given the observation `R`, the law of the word `v (R)`.
`Fresh.step`: this passes to the active field at an own test of the strand, with the observation
enlarged by the record of the strand.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

/-- The law of the field of a random word, as a kernel. -/
def fk (k : ℝ) {𝓡 : Type} [MeasurableSpace 𝓡] (v : 𝓡 → Word) (hv : Measurable v) :
    Kernel 𝓡 HField := ⟨fun r => (v r).field k, (measurable_wfield k).comp hv⟩

instance (k : ℝ) {𝓡 : Type} [MeasurableSpace 𝓡] (v : 𝓡 → Word) (hv : Measurable v) :
    IsMarkovKernel (fk k v hv) := ⟨fun r => N7_1F.isProb_word k (v r)⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓡 : Type} [MeasurableSpace 𝓡]

/-- Given `R`, the field `g` has the law of the word `v R`. -/
structure Fresh (Q : Measure Ω) (k : ℝ) (R : Ω → 𝓡) (v : 𝓡 → Word) (g : Ω → HField) : Prop where
  mR : AEMeasurable R Q
  mv : Measurable v
  mg : AEMeasurable g Q
  law : Q.map (fun ω => (R ω, g ω)) = (Q.map R) ⊗ₘ (fk k v mv)

variable {Q : Measure Ω} [IsFiniteMeasure Q] {k : ℝ} {R : Ω → 𝓡} {v : 𝓡 → Word} {g : Ω → HField}

theorem Fresh.lint (h : Fresh Q k R v g) {F : 𝓡 × HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (R ω, g ω) ∂Q = ∫⁻ ω, ∫⁻ y, F (R ω, y) ∂(v (R ω)).field k ∂Q := by
  have h1 : ∫⁻ p, F p ∂(Q.map fun ω => (R ω, g ω)) = ∫⁻ ω, F (R ω, g ω) ∂Q :=
    lintegral_map' hF.aemeasurable (h.mR.prodMk h.mg)
  rw [← h1, h.law, Measure.lintegral_compProd hF]
  exact lintegral_map' (hF.lintegral_kernel_prod_right').aemeasurable h.mR

theorem Fresh.int (h : Fresh Q k R v g) {F : 𝓡 × HField → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, ‖F p‖ ≤ C) :
    ∫ ω, F (R ω, g ω) ∂Q = ∫ ω, ∫ y, F (R ω, y) ∂(v (R ω)).field k ∂Q := by
  have h1 : ∫ p, F p ∂(Q.map fun ω => (R ω, g ω)) = ∫ ω, F (R ω, g ω) ∂Q :=
    integral_map (h.mR.prodMk h.mg) hF.aestronglyMeasurable
  have h2 : Integrable F ((Q.map R) ⊗ₘ (fk k v h.mv)) :=
    (integrable_const C).mono' hF.aestronglyMeasurable (ae_of_all _ hC)
  rw [← h1, h.law, Measure.integral_compProd h2]
  exact integral_map h.mR (hF.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable

/-- The converse of `Fresh.int`, on events and characters. -/
theorem fresh_of_char (hR : AEMeasurable R Q) (hv : Measurable v) (hg : AEMeasurable g Q)
    (h : ∀ (A : Set 𝓡), MeasurableSet A → ∀ φ : HTest, ∫ ω in R ⁻¹' A, cis (g ω φ) ∂Q =
      ∫ ω in R ⁻¹' A, charGaussian (∫ z, (v (R ω)).mean k z * φ z)
        (greenCov IGBlueprint.H φ φ) ∂Q) : Fresh Q k R v g := by
  refine ⟨hR, hv, hg, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hc : ∀ φ : HTest, Measurable fun p : 𝓡 × HField => cis (p.2 φ) := fun φ =>
    measurable_cis.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
  have hcb : ∀ (φ : HTest) (p : 𝓡 × HField), ‖cis (p.2 φ)‖ ≤ 1 := fun φ p =>
    N4_5L.norm_cis_le _
  have hAu : MeasurableSet (A ×ˢ (univ : Set HField)) := hA.prod MeasurableSet.univ
  have hm : AEMeasurable (fun ω => (R ω, g ω)) Q := hR.prodMk hg
  set μ := Q.map (fun ω => (R ω, g ω)) with hμ
  set ν := (Q.map R) ⊗ₘ (fk k v hv) with hν
  have key : (μ.restrict (A ×ˢ univ)).map Prod.snd = (ν.restrict (A ×ˢ univ)).map Prod.snd := by
    refine N37_3.fld_ext fun φ => ?_
    have hc' : Measurable fun T : HField => cis (T φ) :=
      measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)
    simp only [← cis_eq]
    rw [integral_map measurable_snd.aemeasurable hc'.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hc'.aestronglyMeasurable]
    have hi : Integrable (fun p : 𝓡 × HField => cis (p.2 φ)) ν :=
      (integrable_const (1 : ℝ)).mono' (hc φ).aestronglyMeasurable (ae_of_all _ (hcb φ))
    have h1 : ∫ p in A ×ˢ univ, cis (p.2 φ) ∂μ = ∫ ω in R ⁻¹' A, cis (g ω φ) ∂Q := by
      rw [hμ, setIntegral_map hAu (hc φ).aestronglyMeasurable hm]
      congr 2
      ext ω
      simp
    have h2 : ∫ p in A ×ˢ univ, cis (p.2 φ) ∂ν = ∫ ω in R ⁻¹' A,
        charGaussian (∫ z, (v (R ω)).mean k z * φ z) (greenCov IGBlueprint.H φ φ) ∂Q := by
      rw [hν, Measure.setIntegral_compProd hA MeasurableSet.univ hi.integrableOn]
      have h3 : ∀ r, ∫ y in univ, cis (y φ) ∂(fk k v hv r) =
          charGaussian (∫ z, (v r).mean k z * φ z) (greenCov IGBlueprint.H φ φ) := fun r => by
        rw [Measure.restrict_univ]
        exact field_char k (v r) φ
      simp only [h3]
      have h4 : Measurable fun r => charGaussian (∫ z, (v r).mean k z * φ z)
          (greenCov IGBlueprint.H φ φ) :=
        N4_5L.continuous_charGaussian.measurable.comp
          (((measurable_mean_int k φ).comp hv).prodMk measurable_const)
      exact setIntegral_map hA h4.aestronglyMeasurable hR
    show ∫ p in A ×ˢ univ, cis (p.2 φ) ∂μ = ∫ p in A ×ˢ univ, cis (p.2 φ) ∂ν
    rw [h1, h2]
    exact h A hA φ
  have e : ∀ m : Measure (𝓡 × HField), m (A ×ˢ B) = (m.restrict (A ×ˢ univ)).map Prod.snd B :=
    fun m => by
      rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
      congr 1
      ext p
      simp [and_comm]
  rw [e, e, key]

omit [IsFiniteMeasure Q] in
theorem set_ind {f : Ω → ℂ} {A : Set Ω} (hA : NullMeasurableSet A Q) :
    ∫ ω in A, f ω ∂Q = ∫ ω, A.indicator (fun _ => (1 : ℂ)) ω * f ω ∂Q := by
  rw [← integral_indicator₀ hA]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : ω ∈ A <;> simp [h]

theorem Fresh.char (h : Fresh Q k R v g) {A : Set 𝓡} (hA : MeasurableSet A) (φ : HTest) :
    ∫ ω in R ⁻¹' A, cis (g ω φ) ∂Q = ∫ ω in R ⁻¹' A, charGaussian (∫ z, (v (R ω)).mean k z * φ z)
      (greenCov IGBlueprint.H φ φ) ∂Q := by
  have hn := h.mR.nullMeasurable hA
  have hi : Measurable (A.indicator fun _ => (1 : ℂ)) := measurable_const.indicator hA
  rw [set_ind hn, set_ind hn]
  have h1 := h.int (F := fun p => A.indicator (fun _ => (1 : ℂ)) p.1 * cis (p.2 φ))
    ((hi.comp measurable_fst).mul (measurable_cis.comp
      ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd))) (C := 1) fun p => by
      rw [norm_mul, norm_cis, mul_one]
      by_cases hp : p.1 ∈ A <;> simp [hp]
  refine Eq.trans h1 (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only
  rw [integral_const_mul, field_char]
  rfl

/-- An event known from the observation. -/
theorem Fresh.restrict (h : Fresh Q k R v g) {A : Set 𝓡} (hA : MeasurableSet A) :
    Fresh (Q.restrict (R ⁻¹' A)) k R v g := by
  refine fresh_of_char h.mR.restrict h.mv h.mg.restrict fun B hB φ => ?_
  rw [Measure.restrict_restrict₀ (h.mR.restrict.nullMeasurable hB), ← preimage_inter]
  exact h.char (hB.inter hA) φ

/-- A function of the observation that still knows the word. -/
theorem Fresh.comp (h : Fresh Q k R v g) {𝓡' : Type} [MeasurableSpace 𝓡'] {ψ : 𝓡 → 𝓡'}
    (hψ : Measurable ψ) {v' : 𝓡' → Word} (hv' : Measurable v')
    (he : ∀ᵐ ω ∂Q, v' (ψ (R ω)) = v (R ω)) : Fresh Q k (fun ω => ψ (R ω)) v' g := by
  refine fresh_of_char (hψ.comp_aemeasurable h.mR) hv' h.mg fun B hB φ => ?_
  refine (h.char (hψ hB) φ).trans (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [he] with ω hω
  rw [hω]

omit [IsFiniteMeasure Q] in
/-- Almost sure changes. -/
theorem Fresh.congr (h : Fresh Q k R v g) {g' : Ω → HField} (hg : g =ᵐ[Q] g') : Fresh Q k R v g' := by
  refine ⟨h.mR, h.mv, h.mg.congr hg, ?_⟩
  rw [← h.law]
  refine Measure.map_congr ?_
  filter_upwards [hg] with ω hω
  rw [hω]

/-! ### The strand -/

/-- **The sampled strand and the field have the coupled law.** -/
theorem sample_law (hk : flowing k) {w : Word} (hr : w.ready) :
    (w.field k).map (fun y => (sampleStage (k, w, y), y)) = coupled k w := by
  have hG : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
    (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  rw [← N37_3.coupled_snd hk.1 hr.1, Measure.map_map hG measurable_snd]
  have h4 := sampler.2 k ⟨hk.1, hk.2.le⟩ _ hr
  have h5 : ((fun g : HField => (sampleStage (k, w, g), g)) ∘ Prod.snd) =ᵐ[coupled k w] id := by
    filter_upwards [h4] with p hp
    exact Prod.ext hp rfl
  rw [Measure.map_congr h5, Measure.map_id]

/-- The regularity of almost every strand. -/
theorem ae_reg (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, Reg w a ∧ 0 < a.life := by
  filter_upwards [N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hw, ae_inj hk hw, ae_life hk.1 hw] with a h3 h4 h5
  exact ⟨⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h4⟩, h5⟩

theorem ae_sample (hk : flowing k) {w : Word} (hw : w.ready) {p : Stage → Prop}
    (h : ∀ᵐ a ∂stageLaw k w, p a) : ∀ᵐ y ∂w.field k, p (sampleStage (k, w, y)) := by
  have hG : Measurable fun g : HField => sampleStage (k, w, g) :=
    sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h2 : (w.field k).map (fun y => sampleStage (k, w, y)) = stageLaw k w := by
    have hG' : Measurable fun g : HField => (sampleStage (k, w, g), g) := hG.prodMk measurable_id
    rw [← N15_6.coupled_fst hk.1 hw.1, ← sample_law hk hw, Measure.map_map measurable_fst hG']
    rfl
  rw [← h2] at h
  exact ae_of_ae_map hG.aemeasurable h

/-! ### The next word -/

/-- The word carried by a retained stage. -/
def nextW (w : Word) (b : Stage) : Word := (normS b).reword w b.life.toNNReal

theorem measurable_nextW : Measurable fun p : Word × Stage => nextW p.1 p.2 :=
  measurable_reword (measurable_normS.comp measurable_snd) (fun _ => cont_normS _)
    (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp measurable_snd))
    measurable_fst

theorem normS_drive {b : Stage} (hb : Cont b) : (normS b).toDrive = b.toDrive :=
  N2_3.decodeDrive_code hb.1

theorem nextW_cut {w : Word} {a : Stage} (ha : Cont a) {s : ℝ≥0∞} (hs : s ≤ a.life) (h : s ≠ ⊤) :
    nextW w (cutStage a s) = a.reword w s.toNNReal := by
  unfold nextW
  rw [cutStage_life hs]
  have h1 : (normS (cutStage a s)).reword w s.toNNReal = (cutStage a s).reword w s.toNNReal := by
    unfold Stage.reword Drive.left Drive.right
    rw [normS_drive (ha.cutStage s)]
  rw [h1]
  unfold cutStage
  rw [ite_eq_right h, reword_stopped]

theorem cont_of_reg {w : Word} {a : Stage} (h : Reg w a) (hl : 0 < a.life) : Cont a :=
  ⟨(N2_3.good_of_regular (regular_of h hl)).1, (N2_3.good_of_regular (regular_of h hl)).2.1⟩

section Step

variable (k) (v) (T : 𝓡 → Stage → ℝ≥0∞)

/-- The strand of the word of `r`, sampled from the field. -/
def smp (p : 𝓡 × HField) : Stage := sampleStage (k, v p.1, p.2)

/-- The record at the test. -/
def rcd (p : 𝓡 × HField) : 𝓡 × (Stage × Bool) := (p.1, recT (T p.1) (smp k v p))

/-- The field after the test. -/
def nxt (p : 𝓡 × HField) : HField := actT k (T p.1) (smp k v p, p.2)

/-- The word after the test. -/
def nwd (p : 𝓡 × (Stage × Bool)) : Word := nextW (v p.1) p.2.1

variable {k v T}

theorem measurable_smp (hv : Measurable v) : Measurable (smp k v) :=
  sampler.1.comp (measurable_const.prodMk ((hv.comp measurable_fst).prodMk measurable_snd))

theorem measurable_rcd (hv : Measurable v) (hT : Measurable (Function.uncurry T)) :
    Measurable (rcd k v T) :=
  measurable_fst.prodMk (measurable_core_norm (G := smp k v) (s := fun p => T p.1 (smp k v p))
    (measurable_smp hv) (hT.comp (measurable_fst.prodMk (measurable_smp hv))))

theorem measurable_nxt (hv : Measurable v) (hT : Measurable (Function.uncurry T)) :
    Measurable (nxt k v T) :=
  N37_3Hc.measurable_active' (measurable_fixS.comp (measurable_smp hv)) (fun _ => fixS_cont _)
    (fun _ => fixS_zero _) (ENNReal.measurable_toNNReal.comp
      ((hT.comp (measurable_fst.prodMk (measurable_smp hv))).min
        (PathMeasurable.measurable_life.comp (measurable_smp hv))))
    measurable_snd k

theorem measurable_nwd (hv : Measurable v) : Measurable (nwd v) :=
  measurable_nextW.comp ((hv.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

/-- The identity for a fixed word. -/
theorem step_fixed (hk : flowing k) (hv : Measurable v) (hT : Measurable (Function.uncurry T))
    (hTo : ∀ r, OwnT (T r)) {r : 𝓡} (hr : (v r).ready) {A : Set (𝓡 × (Stage × Bool))}
    (hA : MeasurableSet A) (hAl : ∀ p ∈ A, p.2.1.life < ⊤) (φ : HTest) :
    ∫ y, A.indicator (fun _ => (1 : ℂ)) (rcd k v T (r, y)) * cis (nxt k v T (r, y) φ) ∂(v r).field k =
      ∫ y, A.indicator (fun _ => (1 : ℂ)) (rcd k v T (r, y)) *
        charGaussian (∫ z, (nwd v (rcd k v T (r, y))).mean k z * φ z) (greenCov IGBlueprint.H φ φ)
          ∂(v r).field k := by
  have : IsProbabilityMeasure ((v r).field k) := N7_1F.isProb_word k (v r)
  have hr1 : Measurable fun y : HField => (r, y) := measurable_const.prodMk measurable_id
  have ha : Measurable fun y => smp k v (r, y) := (measurable_smp hv).comp hr1
  have h1 := fib_active (κ := (v r).field k) (a := fun y => smp k v (r, y)) (g := id) hk.1 hr ha
    measurable_id (sample_law hk hr) (hTo r) φ
  set B : Set (Stage × Bool) := {q | (r, q) ∈ A} with hB
  have hBm : MeasurableSet B := (measurable_const.prodMk measurable_id) hA
  have hrm : Measurable (recT (T r) ∘ fun y => smp k v (r, y)) := (measurable_recT (hTo r).meas).comp ha
  have hC : MeasurableSet[observed (recT (T r) ∘ fun y => smp k v (r, y))]
      ((recT (T r) ∘ fun y => smp k v (r, y)) ⁻¹' B) := ⟨B, hBm, rfl⟩
  have hint : Integrable (fun y => cis (nxt k v T (r, y) φ)) ((v r).field k) :=
    integrable_cis ((LQGMetric.measurable_distOn_apply φ).comp
      ((measurable_nxt hv hT).comp hr1)).aestronglyMeasurable
  have h2 := setIntegral_condExp (μ := (v r).field k) hrm.comap_le hint hC
  have e : ∀ (y : HField), A.indicator (fun _ => (1 : ℂ)) (rcd k v T (r, y)) =
      ((recT (T r) ∘ fun y => smp k v (r, y)) ⁻¹' B).indicator (fun _ => (1 : ℂ)) y := fun y => rfl
  simp only [e]
  have hBn : NullMeasurableSet ((recT (T r) ∘ fun y => smp k v (r, y)) ⁻¹' B) ((v r).field k) :=
    (hrm hBm).nullMeasurableSet
  rw [← set_ind hBn, ← set_ind hBn, ← h2]
  refine setIntegral_congr_ae (hrm hBm) ?_
  filter_upwards [h1, ae_sample hk hr (ae_reg hk hr)] with y h3 h4 h5
  have h6 : (recT (T r) (smp k v (r, y))).1.life < ⊤ := hAl _ h5
  refine (h3 h6).trans ?_
  congr 1
  have h4' : Reg (v r) (smp k v (r, y)) ∧ 0 < (smp k v (r, y)).life := h4
  have h7 := regular_of h4'.1 h4'.2
  show recMean k (v r) φ (recT (T r) (smp k v (r, y))) =
    ∫ z, (nextW (v r) (recT (T r) (smp k v (r, y))).1).mean k z * φ z
  rw [recT_life] at h6
  have h8 : recT (T r) (smp k v (r, y)) =
      core (smp k v (r, y)) (min (T r (smp k v (r, y))) (smp k v (r, y)).life) := recT_eq _ h7
  rw [h8, recMean_core h7 (min_le_right _ _)]
  exact (congrArg (fun w : Word => ∫ z, w.mean k z * φ z)
    (nextW_cut (cont_of_reg h4'.1 h4'.2) (min_le_right _ _) h6.ne)).symm

/-- **The active field at an own test, given the record.** -/
theorem Fresh.step (hk : flowing k) (h : Fresh Q k R v g) (hr : ∀ᵐ ω ∂Q, (v (R ω)).ready)
    (hT : Measurable (Function.uncurry T)) (hTo : ∀ r, OwnT (T r)) :
    Fresh (Q.restrict {ω | (rcd k v T (R ω, g ω)).2.1.life < ⊤}) k
      (fun ω => rcd k v T (R ω, g ω)) (nwd v) (fun ω => nxt k v T (R ω, g ω)) := by
  have hv := h.mv
  have hm1 : AEMeasurable (fun ω => rcd k v T (R ω, g ω)) Q :=
    (measurable_rcd hv hT).comp_aemeasurable (h.mR.prodMk h.mg)
  have hm2 : AEMeasurable (fun ω => nxt k v T (R ω, g ω)) Q :=
    (measurable_nxt hv hT).comp_aemeasurable (h.mR.prodMk h.mg)
  refine fresh_of_char hm1.restrict (measurable_nwd hv) hm2.restrict fun A hA φ => ?_
  have hLm : MeasurableSet {p : 𝓡 × (Stage × Bool) | p.2.1.life < ⊤} :=
    (PathMeasurable.measurable_life.comp (measurable_fst.comp measurable_snd)) measurableSet_Iio
  have e : ((fun ω => rcd k v T (R ω, g ω)) ⁻¹' A ∩ {ω | (rcd k v T (R ω, g ω)).2.1.life < ⊤}) =
      (fun ω => rcd k v T (R ω, g ω)) ⁻¹' (A ∩ {p | p.2.1.life < ⊤}) := rfl
  have hn := hm1.nullMeasurable (hA.inter hLm)
  rw [Measure.restrict_restrict₀ (hm1.restrict.nullMeasurable hA), e, set_ind hn, set_ind hn]
  set A' := A ∩ {p : 𝓡 × (Stage × Bool) | p.2.1.life < ⊤} with hA'
  have hi : Measurable (A'.indicator fun _ => (1 : ℂ)) := measurable_const.indicator (hA.inter hLm)
  have hib : ∀ p, ‖A'.indicator (fun _ => (1 : ℂ)) p‖ ≤ 1 := fun p => by
    by_cases hp : p ∈ A' <;> simp [hp]
  have h1 := h.int (F := fun p => A'.indicator (fun _ => (1 : ℂ)) (rcd k v T p) * cis (nxt k v T p φ))
    ((hi.comp (measurable_rcd hv hT)).mul (measurable_cis.comp
      ((LQGMetric.measurable_distOn_apply φ).comp (measurable_nxt hv hT)))) (C := 1) fun p => by
      rw [norm_mul, norm_cis, mul_one]; exact hib _
  have h2 := h.int (F := fun p => A'.indicator (fun _ => (1 : ℂ)) (rcd k v T p) *
      charGaussian (∫ z, (nwd v (rcd k v T p)).mean k z * φ z) (greenCov IGBlueprint.H φ φ))
    ((hi.comp (measurable_rcd hv hT)).mul (N4_5L.continuous_charGaussian.measurable.comp
      (((measurable_mean_int k φ).comp ((measurable_nwd hv).comp (measurable_rcd hv hT))).prodMk
        measurable_const))) (C := 1) fun p => by
      rw [norm_mul]
      exact mul_le_one_of (hib _) (norm_nonneg _) (N4_1Kernel.norm_charGaussian_le (IGBlueprint.Lib.N2_2Integrand.greenCov_self_nonneg φ))
  refine h1.trans (Eq.trans (integral_congr_ae ?_) h2.symm)
  filter_upwards [hr] with ω hω
  exact step_fixed hk hv hT hTo hω (hA.inter hLm) (fun p hp => hp.2) φ

end Step

end IGBlueprint.Lib.N40_1Fin
