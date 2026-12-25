import MoT.S11M1B
import MoT.S10

/-!
# 11.M1, part C: Lemma 10.1 read from the driver up to a fixed time

`cut hX s`: the path of `X` stopped at the time `s`. `good_ae`: for a Brownian motion `X` and a free law `μ`, Lemma 10.1 holds for almost every
pair (stopped path, field) of the product law. The path after `s` is replaced by an independent one, so that only the stopped path is asked to be
independent of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Restart QuantumZipper.StrongMarkov
open QuantumZipper (revMap revHull zeroMinus zeroPlus pathOf drive)
open scoped NNReal ENNReal Classical

namespace MoT.S11M1

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem meas_half {Ω : Type} {m : MeasurableSpace Ω} {f : Ω → HalfPath} (h : ∀ t, Measurable[m] fun ω => f ω t) : Measurable[m] f :=
  ContinuousMap.measurable_iff_eval.2 h

/-- The path stopped at `s`. -/
def cut {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (X · ω)) (s : ℝ≥0) (ω : Ω) : HalfPath :=
  ⟨fun t => X (min t s) ω, (hX ω).comp (continuous_id.min continuous_const)⟩

theorem measurable_cut {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (X · ω)) (hm : ∀ t, Measurable[𝓕 t] (X t)) (s : ℝ≥0) :
    Measurable[𝓕 s] (cut hX s) := by
  refine meas_half fun t => ?_
  exact (hm (min t s)).mono (𝓕.mono (min_le_right _ _)) le_rfl

/-- The property of the stopped path `x` and the field `g`. -/
def Fine (γ : ℝ) (s : ℝ≥0) (x : HalfPath) (g : HField) : Prop :=
  ∀ W : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) s, W t = γ * x t.toNNReal) → SlitGood γ W s (S10.slitField γ W s g)

theorem slitGood_congr {γ s : ℝ} {W W' : ℝ → ℝ} (h : EqOn W W' (Icc 0 s)) {g : HField} (hg : SlitGood γ W s (S10.slitField γ W s g)) :
    SlitGood γ W' s (S10.slitField γ W' s g) := by
  have e1 : revMap W s = revMap W' s := funext fun z => QuantumZipper.ReverseFlow.revMap_congr_drive _ h
  have e2 : revMap (-W) s = revMap (-W') s := funext fun z =>
    QuantumZipper.ReverseFlow.revMap_congr_drive _ fun t ht => by simp only [Pi.neg_apply, h ht]
  have e3 : S10.slitField γ W s g = S10.slitField γ W' s g := by rw [S10.slitField, S10.slitField, e1]
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · have := hg.hull; unfold revHull at this ⊢; rwa [← e1]
  · have := hg.hullN; unfold revHull at this ⊢; rwa [← e2]
  · have h' : EqOn W W' (Icc 0 t) := h.mono (Icc_subset_Icc le_rfl ht.2)
    rw [← QuantumZipper.F2.zeroMinus_congr_drive h', ← QuantumZipper.F2.zeroPlus_congr_drive h', ← e3]
    exact hg.len t ht

/-- Lemma 10.1 for a Brownian motion on any space. -/
theorem good_bm_ae {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {s : ℝ} (hs : 0 < s) {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {G : Ω → HField}
    (hB : IsBrownianReal B P) (hG : S03F1.IsFree hWin S03F1.kerH P G) (hi : IndepFun (pathOf B) G P) :
    ∀ᵐ ω ∂P, SlitGood γ (drive (γ ^ 2) B ω) s (S10.slitField γ (drive (γ ^ 2) B ω) s (G ω)) := by
  have hκ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hκ4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  filter_upwards [S10.equal_lengths hγ hs hB hG hi fun _ => 0,
    QuantumZipper.Thm14FromThm13.ae_isSimpleCurveHull_revHull QuantumZipper.RS.rohdeSchrammSimple hκ hκ4 hs P B hB,
    QuantumZipper.Thm14FromThm13.ae_isSimpleCurveHull_revHull QuantumZipper.RS.rohdeSchrammSimple hκ hκ4 hs P _ hB.neg] with ω h1 h2 h3
  have e0 : ∀ h : HField, shift h 0 = h := fun h => Lib.N25_2.fld_ext fun φ => by rw [S03F1.shift_eval]; ring
  have e1 : drive (γ ^ 2) (-B) ω = -drive (γ ^ 2) B ω := funext fun t => by simp [drive]
  rw [e1] at h3
  refine ⟨h2, h3, fun t ht => ?_⟩
  have := h1.2.2.2 t ht
  rwa [e0] at this

/-- The path which follows `x` up to `s` and then the increments of `w`. -/
def join (s : ℝ≥0) (t : ℝ≥0) (p : HalfPath × HalfPath) : ℝ := p.1 (min t s) + (p.2 (t - s) - p.2 0)

/-- The stopped path of a Brownian motion, continued by an independent one, is a Brownian motion. -/
theorem join_bm {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal 𝓕 X Q)
    (hX : ∀ ω, Continuous (X · ω)) (s : ℝ≥0) :
    IsBrownianReal (join s) ((Q.map (cut hX s)).prod wiener) := by
  have hXm : ∀ t, Measurable (X t) := fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
  have hcm : Measurable (cut hX s) := (measurable_cut hX hB.2.1 s).mono (𝓕.le s) le_rfl
  have : IsProbabilityMeasure (Q.map (cut hX s)) := inferInstance
  -- the joint law of the stopped path and the increments
  have hsm : Measurable (smPath X fun _ => s) := measurable_smPath hX hXm measurable_const
  have hlaw : Q.map (smPath X fun _ => s) = wienerPath :=
    map_path_eq_wienerPath (isBrownianReal_smShift hB.1.toIsPreBrownianReal hX hXm (indep_future hB)
      (isStoppingTime_const 𝓕 s)).toIsPreBrownianReal hsm
  have hcoe : Measurable fun (w : HalfPath) (t : ℝ≥0) => w t := measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  have hW : wiener.map (fun (w : HalfPath) (t : ℝ≥0) => w t) = wienerPath :=
    map_path_eq_wienerPath (B := fun t (w : HalfPath) => w t) isWiener_wiener.toIsPreBrownianReal hcoe
  have hpair : Measurable fun ω => (cut hX s ω, smPath X (fun _ => s) ω) := hcm.prodMk hsm
  have hj : Q.map (fun ω => (cut hX s ω, smPath X (fun _ => s) ω)) = (Q.map (cut hX s)).prod wienerPath := by
    have hind : IndepFun (cut hX s) (smPath X fun _ => s) Q :=
      indep_of_indep_of_le_left (indep_future hB s) (measurable_cut hX hB.2.1 s).comap_le
    rw [(indepFun_iff_map_prod_eq_prod_map_map hcm.aemeasurable hsm.aemeasurable).1 hind, hlaw]
  let Θ : HalfPath × (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun p t => p.1 (min t s) + (p.2 (t - s) - p.2 0)
  have hΘ : Measurable Θ := measurable_pi_iff.2 fun t =>
    ((ContinuousMap.measurable_eval _).comp measurable_fst).add
      (((measurable_pi_apply _).comp measurable_snd).sub ((measurable_pi_apply _).comp measurable_snd))
  have hjm : Measurable fun (p : HalfPath × HalfPath) (t : ℝ≥0) => join s t p :=
    hΘ.comp (measurable_id.prodMap hcoe)
  have e1 : ((Q.map (cut hX s)).prod wiener).map (fun p t => join s t p) = Q.map fun ω t => X t ω := by
    have a1 : (fun (p : HalfPath × HalfPath) (t : ℝ≥0) => join s t p) = Θ ∘ Prod.map id fun (w : HalfPath) (t : ℝ≥0) => w t := rfl
    have a2 : (fun ω (t : ℝ≥0) => X t ω) = Θ ∘ fun ω => (cut hX s ω, smPath X (fun _ => s) ω) := by
      funext ω t
      show X t ω = X (min (min t s) s) ω + ((X (s + (t - s)) ω - X s ω) - (X (s + 0) ω - X s ω))
      rcases le_total t s with h | h
      · rw [min_eq_left h, min_eq_left h, tsub_eq_zero_of_le h]; ring
      · rw [min_eq_right h, min_self, add_tsub_cancel_of_le h, add_zero]; ring
    rw [a1, ← Measure.map_map hΘ (measurable_id.prodMap hcoe), ← Measure.map_prod_map _ _ measurable_id hcoe, Measure.map_id, hW, a2,
      ← Measure.map_map hΘ hpair, hj]
  refine { toIsPreBrownianReal := ⟨fun I => ⟨?_, ?_⟩⟩, cont := ae_of_all _ fun p => ?_ }
  · exact ((Finset.measurable_restrict I).comp hjm).aemeasurable
  · rw [← (hB.1.toIsPreBrownianReal.hasLaw I).map_eq]
    have b1 := Measure.map_map (μ := (Q.map (cut hX s)).prod wiener) (Finset.measurable_restrict I) hjm
    have b2 := Measure.map_map (μ := Q) (Finset.measurable_restrict (X := fun _ : ℝ≥0 => ℝ) I) (measurable_pi_iff.2 hXm)
    refine Eq.trans b1.symm (Eq.trans ?_ b2)
    rw [e1]
  · exact (p.1.continuous.comp (continuous_id.min continuous_const)).add
      ((p.2.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const)

/-- **Lemma 10.1 for almost every pair (stopped path, field).** -/
theorem good_ae {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal 𝓕 X Q) (hX : ∀ ω, Continuous (X · ω)) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hμ : S03F1.IsFree hWin S03F1.kerH μ id) :
    ∀ᵐ p ∂(Q.map (cut hX s)).prod μ, Fine γ s p.1 p.2 := by
  have hcm : Measurable (cut hX s) := (measurable_cut hX hB.2.1 s).mono (𝓕.le s) le_rfl
  have : IsProbabilityMeasure (Q.map (cut hX s)) := inferInstance
  set ν := Q.map (cut hX s) with hν
  -- the space `((x, w), g)`
  let R : Measure ((HalfPath × HalfPath) × HField) := (ν.prod wiener).prod μ
  have hBR : IsBrownianReal (fun t (q : (HalfPath × HalfPath) × HField) => join s t q.1) R := by
    have h := join_bm hB hX s
    have hf : MeasurePreserving (Prod.fst : (HalfPath × HalfPath) × HField → _) R (ν.prod wiener) := measurePreserving_fst
    refine { toIsPreBrownianReal := ⟨fun I => (h.toIsPreBrownianReal.hasLaw I).comp hf.hasLaw⟩, cont := ae_of_all _ fun q => ?_ }
    exact (q.1.1.continuous.comp (continuous_id.min continuous_const)).add
      ((q.1.2.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const)
  have hGR : S03F1.IsFree hWin S03F1.kerH R (fun q => q.2) := by
    refine ⟨inferInstance, measurable_snd.aemeasurable, fun φ hφ => ?_⟩
    rw [← hμ.char φ hφ]
    have h1 : Measurable cis := by unfold cis; fun_prop
    have h2 : Measurable fun h : HField => cis (h φ) := h1.comp (LQGMetric.measurable_distOn_apply φ)
    have h3 : R.map Prod.snd = μ := (measurePreserving_snd (μ := ν.prod wiener) (ν := μ)).map_eq
    have h4 := integral_map (μ := R) measurable_snd.aemeasurable (f := fun h : HField => cis (h φ)) h2.aestronglyMeasurable
    rw [h3] at h4
    exact h4.symm
  have hiR : IndepFun (pathOf fun t (q : (HalfPath × HalfPath) × HField) => join s t q.1) (fun q => q.2) R := by
    have hm : Measurable fun (p : HalfPath × HalfPath) (t : ℝ≥0) => join s t p := measurable_pi_iff.2 fun t =>
      ((ContinuousMap.measurable_eval _).comp measurable_fst).add
        (((ContinuousMap.measurable_eval _).comp measurable_snd).sub ((ContinuousMap.measurable_eval _).comp measurable_snd))
    exact indepFun_prod (X := fun (p : HalfPath × HalfPath) (t : ℝ≥0) => join s t p) (Y := fun g : HField => g) hm measurable_id
  have h1 := good_bm_ae hγ (NNReal.coe_pos.2 hs) hBR hGR hiR
  -- rearrange to `((x, g), w)`
  let e : (HalfPath × HField) × HalfPath → (HalfPath × HalfPath) × HField := fun q => ((q.1.1, q.2), q.1.2)
  have he : MeasurePreserving e ((ν.prod μ).prod wiener) R := by
    have h1 := ((MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := μ) (ν := wiener))).comp
      (measurePreserving_prodAssoc ν μ wiener)
    exact ((measurePreserving_prodAssoc ν wiener μ).symm _).comp h1
  have h2 := he.quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with p hp
  obtain ⟨w, hw⟩ := hp.exists
  intro W hW
  refine slitGood_congr (fun t ht => ?_) hw
  have ht' : t.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 ht.2
  rw [hW t ht]
  simp only [drive, join, e, Real.sqrt_sq hγ.1.le, min_eq_left ht', tsub_eq_zero_of_le ht', sub_self, add_zero]

end MoT.S11M1
