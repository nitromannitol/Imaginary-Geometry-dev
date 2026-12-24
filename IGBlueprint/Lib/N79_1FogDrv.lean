import IGBlueprint.Lib.N34_2_Center
import IGBlueprint.Lib.N34_2_Stopping
import IGBlueprint.Lib.N21_1DiskMean
import IGBlueprint.Lib.SemimartLevy

/-!
# Node 79.1, second line: the driver is read from the field at the centre

A radial path with marks and a disk field are given together. If the conditional characters of the field at constant times are those of the survivor
mean, then `(W - w + ∑ ρᵢ (Vᵢ - vᵢ)/2)/√q` is a filtered Brownian motion (`noise`). This is card 20 and 21 of node 34.2 for a general circle word; the
test is a small round bump at the centre, where the survivor mean is `const - driver` and the variance is `const - time`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fog

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_2
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE (upperHalfPlaneOpens)

/-- A radial path which lives for ever, starts at the word `a`, and whose marks `Vᵢ` are moved by the flow of the driver. Nothing is said on the
law of the driver. -/
def Marked (r : Radial) (a : CircleWord) : Prop :=
  r.frozen a ∧ r.life = ⊤ ∧ r.W 0 = a.w ∧
    ∀ t : ℝ≥0, (r.atCut a t).ordered ∧ ¬(r.atCut a t).killed ∧
      ∀ i : a.Idx, noCollisionTime (r.gap a i) t ∧ r.V i.val t = a.v i + cotInt (r.gap a i) t

/-- The driving noise read from the angles. -/
def drv (q : ℝ) (a : CircleWord) (t : ℝ≥0) (x : DiskPair) : ℝ :=
  (x.1.W t - a.w + (∑ i : a.Idx, a.ρ i * (x.1.V i.val t - a.v i)) / 2) / Real.sqrt q

/-- The noise read from the retained history. -/
def drvRead (q : ℝ) (a : CircleWord) (t : ℝ≥0) (y : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ :=
  (y.1 t - a.w + (∑ i : a.Idx, a.ρ i * (y.2.1 i.val t - a.v i)) / 2) / Real.sqrt q

variable {q C : ℝ} {a : CircleWord}

theorem drv_read (t : ℝ≥0) (x : DiskPair) : drv q a t x = drvRead q a t (x.1.past t) := by
  unfold drv drvRead Radial.past
  simp only [min_self]

theorem measurable_drvRead (t : ℝ≥0) : Measurable (drvRead q a t) := by
  have h1 : Measurable fun y : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => y.1 t := (measurable_pi_apply t).comp measurable_fst
  have h2 (i : ℕ) : Measurable fun y : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => y.2.1 i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp measurable_snd.fst)
  exact ((h1.sub_const _).add
    ((Finset.measurable_sum _ fun i _ => ((h2 i.val).sub_const _).const_mul _).div_const _)).div_const _

/-- With its own noise the path solves the radial equation. -/
theorem Marked.solves (hq : 0 < q) {x : DiskPair} (h : Marked x.1 a) :
    x.1.solves q (0 / Real.sqrt q) a (fun t => drv q a t x) := by
  obtain ⟨hf, hl, -, ht⟩ := h
  refine ⟨hf, fun t _ => ⟨(ht t).1, ?_, (ht t).2.2, ?_⟩⟩
  · rw [hl]
    exact iff_of_false (ht t).2.1 ENNReal.coe_ne_top
  · have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have h1 : Real.sqrt q * drv q a t x = x.1.W t - a.w + (∑ i : a.Idx, a.ρ i * (x.1.V i.val t - a.v i)) / 2 := by
      unfold drv; field_simp
    have h2 : (∑ i : a.Idx, a.ρ i * (x.1.V i.val t - a.v i)) = ∑ i : a.Idx, a.ρ i * cotInt (x.1.gap a i) t :=
      Finset.sum_congr rfl fun i _ => by rw [((ht t).2.2 i).2]; ring
    rw [h1, h2]
    ring

theorem Marked.center (hq : 0 < q) {x : DiskPair} (h : Marked x.1 a) (t : ℝ≥0) :
    x.1.survivorMean a q 0 C t 0 = a.harmonic q C 0 - drv q a t x :=
  IGBlueprint.Lib.N21_1Pair.survivorMean_center hq (h.solves hq) (by rw [h.2.1]; exact le_top)

/-- The conditional characters of the noise. -/
theorem center_char (hq : 0 < q) (M : Measure DiskPair) [IsProbabilityMeasure M] (hc : ∀ᵐ x ∂M, Marked x.1 a)
    (h19 : ∀ t : ℝ≥0, ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
      condExp (readSigma M (fun x : DiskPair => x.1.record a t)) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a q 0 C t) φ) (greenCov (x.1.dom t) φ φ))
    (s t : ℝ≥0) (hst : s ≤ t) (u : ℝ) :
    condExp (observed (fun x : DiskPair => x.1.past s)) M (fun x => cis (u * (drv q a t x - drv q a s x))) =ᵐ[M]
      fun _ => charGaussian 0 (u^2 * ((t:ℝ) - s)) := by
  set δ : ℝ := Real.exp (-(t : ℝ)) / 8 with hδdef
  have hδ : 0 < δ := div_pos (Real.exp_pos _) (by norm_num)
  have hδ1 : δ < 1 := by
    have : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    rw [hδdef]
    linarith
  have hδs : δ ≤ Real.exp (-(s : ℝ)) / 8 := by
    have : Real.exp (-(t : ℝ)) ≤ Real.exp (-(s : ℝ)) := Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 hst))
    rw [hδdef]
    linarith
  obtain ⟨b, hb0, hbsupp, hbts, hbrad, hb1⟩ := exists_radial_test hδ hδ1
  set sh : ℂ := 2 * Complex.I with hsh
  have hasm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => b (z - sh) := b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hats : tsupport (fun z => b (z - sh)) ⊆ closedBall sh δ := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hx (hbsupp _ (not_le.1 h))
  have haH : closedBall sh δ ⊆ (upperHalfPlaneOpens : Set ℂ) := by
    intro z hz
    have h1 : z ∈ (fun z => z - sh) ⁻¹' ball (0 : ℂ) 1 := by
      change z - sh ∈ ball (0 : ℂ) 1
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]
      exact (mem_closedBall.1 hz).trans_lt hδ1
    exact IGBlueprint.Lib.N21_3.preimage_sub_shiftH_subset_H Subset.rfl h1
  let A : LQGMetric.TestOn upperHalfPlaneOpens := ⟨fun z => b (z - sh), hasm,
    (isCompact_closedBall sh δ).of_isClosed_subset (isClosed_tsupport _) hats, hats.trans haH⟩
  let φ : DiskTest := (-u) • b
  have hφ (z : ℂ) : φ z = (-u) * b z := rfl
  have hφts : tsupport φ ⊆ closedBall (0 : ℂ) δ := by
    have h1 : tsupport (fun z => (-u) * b z) ⊆ tsupport b := tsupport_mul_subset_right (f := fun _ => -u) (g := b)
    exact h1.trans hbts
  set G : ℝ := zeroGFFTestCov upperHalfPlaneOpens A A - Real.log 4 with hG
  set K : ℝ := a.harmonic q C 0 with hK
  set const : ℝ≥0 → ℂ := fun τ =>
    Complex.exp (Complex.I * ((-u * K : ℝ) : ℂ) - ((u^2 * (G - τ) : ℝ) : ℂ) / 2) with hconst
  set Z : DiskPair → ℂ := fun y => cis (y.2 φ) with hZ
  have hcisB (τ : ℝ≥0) (x : DiskPair) : cis (u * drv q a τ x) = Complex.exp (Complex.I * ((u * drv q a τ x : ℝ) : ℂ)) := by
    unfold cis
    rw [mul_comm]
  have hat (τ : ℝ≥0) (hτ : δ ≤ Real.exp (-(τ : ℝ)) / 8) :
      condExp (readSigma M (fun x : DiskPair => x.1.record a τ)) M Z =ᵐ[M] fun x => const τ * cis (u * drv q a τ x) := by
    filter_upwards [h19 τ φ, hc] with x hx hg
    have hgW : Continuous x.1.W := hg.1.1
    have hball : closedBall (0 : ℂ) δ ⊆ x.1.dom τ := (closedBall_subset_closedBall hτ).trans (closedBall_subset_dom x.1 hgW τ)
    rw [hZ, hx (hφts.trans hball)]
    have hW' : ContinuousOn (fun s : ℝ => x.1.W s.toNNReal) (Icc 0 (τ : ℝ)) := (hgW.comp continuous_real_toNNReal).continuousOn
    have hopen : IsOpen (x.1.dom τ) := IGBlueprint.Lib.RadGen.isOpen_radialDomain hW'
    have hmean : against (x.1.survivorMean a q 0 C τ) φ = -u * (K - drv q a τ x) := by
      have hharm := IGBlueprint.Lib.N21_1Pair.survivorMean_harmonic x.1 hgW a q 0 C τ
      have hmv := IGBlueprint.Lib.N21_3.integral_mul_radial hopen hharm (z := 0) hball
        (a := b) b.continuous (fun y hy => hbsupp y (by rwa [sub_zero] at hy))
        (fun c y => by rw [zero_add, zero_add]; exact hbrad c y)
      rw [hb1, mul_one] at hmv
      unfold against
      rw [hK, ← hg.center hq (C := C) τ, ← hmv, ← integral_const_mul]
      congr 1
      funext z
      rw [hφ]
      ring
    have hvar : greenCov (x.1.dom τ) φ φ = u^2 * (G - τ) := by
      have h := variance_dom x.1 hgW τ b A (fun z => rfl) hδ.le hτ hb0 hbsupp hbrad hb1 (-u) φ hφ
      change zeroGFFTestCov (x.1.dom τ) φ φ = _
      rw [h, hG]
      ring
    rw [hmean, hvar, hconst]
    unfold charGaussian
    rw [hcisB, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpast : Measurable fun x : DiskPair => x.1.past s := (measurable_past s).comp measurable_fst
  change condExp (pastSpace s) M (fun x => cis (u * (drv q a t x - drv q a s x))) =ᵐ[M] _
  have hPle : pastSpace s ≤ (inferInstance : MeasurableSpace DiskPair) := hpast.comap_le
  have hPG (τ : ℝ≥0) (hsτ : s ≤ τ) : (pastSpace s) ≤ readSigma M (fun x : DiskPair => x.1.record a τ) := by
    intro E hE
    have hE' := hPle E hE
    obtain ⟨S, hS, rfl⟩ := hE
    refine MeasurableSpace.measurableSet_generateFrom ⟨hE', ?_⟩
    refine ⟨(fun x : DiskPair => x.1.record a τ) ⁻¹' ((fun z => clipPast s z.2.1) ⁻¹' S),
      ⟨_, ((measurable_clipPast s).comp measurable_snd.fst) hS, rfl⟩, ae_of_all _ fun x => ?_⟩
    change x.1.past s ∈ S ↔ clipPast s (x.1.past τ) ∈ S
    rw [← past_clip x.1 hsτ]
  have hGle (τ : ℝ≥0) : readSigma M (fun x : DiskPair => x.1.record a τ) ≤ (inferInstance : MeasurableSpace DiskPair) :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hdriverm : Measurable[(pastSpace s)] (drv q a s) := by
    have h1 : drv q a s = drvRead q a s ∘ fun x : DiskPair => x.1.past s := funext fun x => drv_read s x
    rw [h1]
    exact (measurable_drvRead s).comp (comap_measurable _)
  have hdm (τ : ℝ≥0) : Measurable (drv q a τ) := by
    have h1 : drv q a τ = drvRead q a τ ∘ fun x : DiskPair => x.1.past τ := funext fun x => drv_read τ x
    rw [h1]
    exact (measurable_drvRead τ).comp ((measurable_past τ).comp measurable_fst)
  have hcism (v : ℝ) : Continuous fun y : ℝ => cis (v * y) := by
    unfold cis
    fun_prop
  have hcisn (y : ℝ) : ‖cis y‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  have hcisi (τ : ℝ≥0) : Integrable (fun x => cis (u * drv q a τ x)) M :=
    Integrable.of_bound ((hcism u).measurable.comp (hdm τ)).aestronglyMeasurable 1 (ae_of_all _ fun x => (hcisn _).le)
  have htower (τ : ℝ≥0) (hsτ : s ≤ τ) (hτ : δ ≤ Real.exp (-(τ : ℝ)) / 8) :
      condExp (pastSpace s) M Z =ᵐ[M] fun x => const τ * condExp (pastSpace s) M (fun x => cis (u * drv q a τ x)) x := by
    refine (condExp_condExp_of_le (hPG τ hsτ) (hGle τ)).symm.trans ?_
    refine (condExp_congr_ae (hat τ hτ)).trans ?_
    exact condExp_smul (const τ) (fun x => cis (u * drv q a τ x)) (pastSpace s)
  have hsm : StronglyMeasurable[(pastSpace s)] fun x => cis (u * drv q a s x) :=
    ((hcism u).measurable.comp hdriverm).stronglyMeasurable
  have hselfs : condExp (pastSpace s) M (fun x => cis (u * drv q a s x)) = fun x => cis (u * drv q a s x) :=
    condExp_of_stronglyMeasurable hPle hsm (hcisi s)
  have h1 := (htower s le_rfl hδs).symm.trans (htower t hst le_rfl)
  rw [hselfs] at h1
  have hsm' : StronglyMeasurable[(pastSpace s)] fun x => cis (-u * drv q a s x) :=
    ((hcism (-u)).measurable.comp hdriverm).stronglyMeasurable
  have hprod : (fun x => cis (u * (drv q a t x - drv q a s x))) =
      (fun x => cis (-u * drv q a s x)) * fun x => cis (u * drv q a t x) := by
    funext x
    rw [Pi.mul_apply]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint : Integrable (fun x => cis (u * (drv q a t x - drv q a s x))) M :=
    Integrable.of_bound ((hcism u).measurable.comp ((hdm t).sub (hdm s))).aestronglyMeasurable 1 (ae_of_all _ fun x => (hcisn _).le)
  rw [hprod] at hint
  have hpull := condExp_bilin_of_stronglyMeasurable_left (μ := M) (ContinuousLinearMap.mul ℝ ℂ) hsm' hint (hcisi t)
  simp only [ContinuousLinearMap.mul_apply'] at hpull
  change condExp (pastSpace s) M ((fun x => cis (-u * drv q a s x)) * fun x => cis (u * drv q a t x)) =ᵐ[M]
    (fun x => cis (-u * drv q a s x)) * condExp (pastSpace s) M (fun x => cis (u * drv q a t x)) at hpull
  rw [← hprod] at hpull
  refine hpull.trans ?_
  filter_upwards [h1] with x hx
  have hne : const t ≠ 0 := Complex.exp_ne_zero _
  have hratio : const s = const t * charGaussian 0 (u^2 * ((t:ℝ) - s)) := by
    rw [hconst]
    unfold charGaussian
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : condExp (pastSpace s) M (fun x => cis (u * drv q a t x)) x =
      charGaussian 0 (u^2 * ((t:ℝ) - s)) * cis (u * drv q a s x) := by
    refine mul_left_cancel₀ hne ?_
    rw [← hx, hratio]
    ring
  rw [Pi.mul_apply, h2]
  have h3 : cis (-u * drv q a s x) * cis (u * drv q a s x) = 1 := by
    unfold cis
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  calc cis (-u * drv q a s x) * (charGaussian 0 (u^2 * ((t:ℝ) - s)) * cis (u * drv q a s x))
      = charGaussian 0 (u^2 * ((t:ℝ) - s)) * (cis (-u * drv q a s x) * cis (u * drv q a s x)) := by ring
    _ = _ := by rw [h3, mul_one]

/-- **The noise is a filtered Brownian motion.** -/
theorem noise (hq : 0 < q) (M : Measure DiskPair) [IsProbabilityMeasure M] (hc : ∀ᵐ x ∂M, Marked x.1 a)
    (h19 : ∀ t : ℝ≥0, ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport φ ⊆ x.1.dom t →
      condExp (readSigma M (fun x : DiskPair => x.1.record a t)) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a q 0 C t) φ) (greenCov (x.1.dom t) φ φ)) :
    ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair), Adapted F (fun t x => x.1.past t) ∧
      InteractingSLE.IsFilteredBrownianReal F (drv q a) M := by
  have hpast (t : ℝ≥0) : Measurable fun x : DiskPair => x.1.past t := (measurable_past t).comp measurable_fst
  have hmono : Monotone fun t : ℝ≥0 => observed (fun x : DiskPair => x.1.past t) := by
    intro s t hst
    have he : (fun x : DiskPair => x.1.past s) = clipPast s ∘ fun x : DiskPair => x.1.past t := funext fun x => past_clip x.1 hst
    change MeasurableSpace.comap (fun x : DiskPair => x.1.past s) inferInstance ≤
      MeasurableSpace.comap (fun x : DiskPair => x.1.past t) inferInstance
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_clipPast s).comap_le
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair) :=
    ⟨fun t => observed (fun x : DiskPair => x.1.past t), hmono, fun t => (hpast t).comap_le⟩
  have hFad : Adapted F (fun t x => x.1.past t) := fun t => Measurable.of_comap_le le_rfl
  have hBF (t : ℝ≥0) : Measurable[F t] (drv q a t) := by
    have he : drv q a t = drvRead q a t ∘ fun x : DiskPair => x.1.past t := funext fun x => drv_read t x
    rw [he]
    exact (measurable_drvRead t).comp (hFad t)
  have hBm (t : ℝ≥0) : Measurable (drv q a t) := (hBF t).mono (F.le t) le_rfl
  refine ⟨F, hFad, Semimart.isFilteredBrownianReal_of_char hBF ?_ ?_ fun ξ s t hst A hA => ?_⟩
  · filter_upwards [hc] with x hx
    have h := (hx.2.2.2 0).2.2
    have h0 : ∀ i : a.Idx, x.1.V i.val 0 - a.v i = 0 := fun i => by
      rw [(h i).2]; simp [cotInt]
    unfold drv
    simp [h0, hx.2.2.1]
  · filter_upwards [hc] with x hx
    have h1 : Continuous x.1.W := hx.1.1
    have h2 : ∀ i, Continuous (x.1.V i) := hx.1.2.1
    unfold drv
    exact ((h1.sub continuous_const).add ((continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((h2 i.val).sub continuous_const)).div_const _)).div_const _
  · have hm : Measurable fun x => cis (ξ * (drv q a t x - drv q a s x)) := by
      unfold cis
      exact Complex.continuous_exp.measurable.comp
        ((Complex.measurable_ofReal.comp (((hBm t).sub (hBm s)).const_mul ξ)).mul_const _)
    have hi : Integrable (fun x => cis (ξ * (drv q a t x - drv q a s x))) M :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        unfold cis; rw [Complex.norm_exp_ofReal_mul_I])
    have e : (fun x => Complex.exp (ξ * (drv q a t x - drv q a s x) * Complex.I)) =
        fun x => cis (ξ * (drv q a t x - drv q a s x)) := by
      funext x; unfold cis; push_cast; rfl
    rw [e, ← setIntegral_condExp (F.le s) hi hA,
      setIntegral_congr_ae (F.le s A hA) ((center_char hq M hc h19 s t hst ξ).mono fun x hx _ => hx), setIntegral_const]
    unfold charGaussian
    rw [Complex.real_smul]
    congr 2
    push_cast
    ring

end IGBlueprint.Lib.N79_1Fog
