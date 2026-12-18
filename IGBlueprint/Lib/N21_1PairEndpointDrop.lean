import IGBlueprint.Lib.N21_1PairEndpointWord
import IGBlueprint.Lib.N21_1PairRadialEntrance
import IGBlueprint.Lib.N21_1PairCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Remove the two extra weight-zero marks, preserving the original
driver, lifetime and raw force paths. -/
def dropEndRadial (a : CircleWord) (r : Radial) : Radial :=
  ⟨r.W,fun i t => if i<a.data.length then r.V (i+1) t else 0,r.life⟩

theorem dropEndRadial_continuous (a : CircleWord) {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) :
    Continuous (dropEndRadial a r).W ∧ ∀ i, Continuous ((dropEndRadial a r).V i) := by
  refine ⟨hc.1,fun i => ?_⟩
  by_cases hi : i<a.data.length
  · simpa only [dropEndRadial,hi,if_true] using hc.2 (i+1)
  · simp only [dropEndRadial,hi,if_false]; exact continuous_const

theorem dropEndRadial_frozen {a : CircleWord} {r : Radial} (h : r.frozen (withEndMarks a)) :
    (dropEndRadial a r).frozen a := by
  have hc := dropEndRadial_continuous a ⟨h.1,h.2.1⟩
  refine ⟨hc.1,hc.2,fun i hi => ?_,fun t ht => ?_⟩
  · funext s; simp [dropEndRadial,not_lt.2 hi]
  · have hf := h.2.2.2 t ht
    refine ⟨hf.1,fun i => ?_⟩
    by_cases hi : i<a.data.length
    · simpa only [dropEndRadial,hi,if_true] using hf.2 (i+1)
    · simp [dropEndRadial,hi]

@[simp] theorem dropEndRadial_gap (a : CircleWord) (r : Radial) (i : a.Idx) :
    (dropEndRadial a r).gap a i=r.gap (withEndMarks a) (originalEndLabel a i) := by
  funext t
  simp only [Radial.gap,dropEndRadial,i.isLt,if_true,withEndMarks_offset]
  rfl

theorem measurable_dropEndRadial_decode (a : CircleWord) :
    Measurable (fun c : RadialCode => dropEndRadial a (decodeRadial c)) := by
  apply measurable_comap_iff.2
  have hc (c : RadialCode) : decide (Continuous (dropEndRadial a (decodeRadial c)).W ∧
      ∀ i, Continuous ((dropEndRadial a (decodeRadial c)).V i))=true :=
    decide_eq_true (dropEndRadial_continuous a (decodeRadial_continuous c))
  change Measurable (fun c : RadialCode => ((dropEndRadial a (decodeRadial c)).W,
    (dropEndRadial a (decodeRadial c)).V,(dropEndRadial a (decodeRadial c)).life,
    decide (Continuous (dropEndRadial a (decodeRadial c)).W ∧ ∀ i, Continuous ((dropEndRadial a (decodeRadial c)).V i))))
  simp only [hc]
  refine (measurable_decodeAngle.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => ?_).prodMk (measurable_snd.snd.prodMk measurable_const))
  by_cases hi : i<a.data.length
  · simp only [dropEndRadial,hi,if_true,decodeRadial]
    apply Measurable.of_eval
    intro t
    exact (measurable_pi_apply t).comp
      (measurable_decodeAngle.comp ((measurable_pi_apply (i+1)).comp (measurable_snd.fst : Measurable (fun c : RadialCode => c.2.1))))
  · simp only [dropEndRadial,hi,if_false]; exact measurable_const

theorem measurable_dropEndRadial_comp {Ω : Type} [MeasurableSpace Ω] (a : CircleWord)
    {X : Ω → Radial} (hm : Measurable X) (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) :
    Measurable (fun ω => dropEndRadial a (X ω)) := by
  have he : (fun ω => dropEndRadial a (X ω))=
      (fun c : RadialCode => dropEndRadial a (decodeRadial c)) ∘ encodeRadial ∘ X := by
    funext ω
    change dropEndRadial a (X ω)=dropEndRadial a (decodeRadial (encodeRadial (X ω)))
    rw [decodeRadial_encode (hc ω)]
  rw [he]
  exact (measurable_dropEndRadial_decode a).comp (measurable_encodeRadial.comp hm)

theorem adapted_dropEndRadial {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} (a : CircleWord) {X : Ω → Radial}
    (hX : Adapted F (fun t ω => (X ω).past t)) :
    Adapted F (fun t ω => (dropEndRadial a (X ω)).past t) := by
  intro t
  letI : MeasurableSpace Ω := F t
  have h := hX t
  refine h.fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk h.snd.snd)
  by_cases hi : i<a.data.length
  · simp only [dropEndRadial,Radial.past,hi,if_true]
    exact (measurable_pi_apply (i+1)).comp h.snd.fst
  · simp only [dropEndRadial,Radial.past,hi,if_false]
    exact measurable_const

theorem dropEndRadial_atGap (a : CircleWord) (r : Radial) (t : ℝ≥0) (e : ℝ) :
    ((dropEndRadial a r).atCut a t).atGap e=(r.atCut (withEndMarks a) t).atGap e := by
  classical
  rw [cut_atGap_sum,cut_atGap_sum,
    sum_withEndMarks a (fun i => if r.gap (withEndMarks a) i t=e then (withEndMarks a).ρ i else 0)
      (by simp) (by simp)]
  simp only [dropEndRadial_gap,withEndMarks_ρ]

theorem dropEndRadial_ordered {a : CircleWord} {r : Radial} {t : ℝ≥0}
    (h : (r.atCut (withEndMarks a) t).ordered) : ((dropEndRadial a r).atCut a t).ordered := by
  rw [ordered_cut_iff] at h ⊢
  refine ⟨fun i j hij => ?_,fun i => ?_⟩
  · simp only [dropEndRadial_gap]
    exact h.1 (show originalEndLabel a i≤originalEndLabel a j from by
      change i.val+1≤j.val+1
      exact Nat.succ_le_succ hij)
  · simpa only [dropEndRadial_gap] using h.2 (originalEndLabel a i)

theorem dropEndRadial_driver_sum (a : CircleWord) (r : Radial) (t : ℝ≥0) :
    (∑ i : a.Idx,a.ρ i*cotInt ((dropEndRadial a r).gap a i) t)=
      ∑ i : (withEndMarks a).Idx,(withEndMarks a).ρ i*cotInt (r.gap (withEndMarks a) i) t := by
  rw [sum_withEndMarks a (fun i => (withEndMarks a).ρ i*cotInt (r.gap (withEndMarks a) i) t)
    (by simp) (by simp)]
  simp only [dropEndRadial_gap,withEndMarks_ρ]

/-- Every ordered live initial word has an adapted positive-window
solution of the exact radial equations, regardless of its endpoint
contact pattern. The zero-weight extra force labels drop out of all
the integrated equations and the killing test. -/
theorem exists_radial_live_window {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (haK : ¬a.killed)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S) :
    ∃ X : Ω → Radial, Measurable X ∧ Adapted F (fun t ω => (X ω).past t) ∧
      (∀ ω, (X ω).frozen a) ∧ ∃ τ : Ω → ℝ≥0, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        ∀ᵐ ω ∂P, 0<τ ω ∧ τ ω≤1 ∧ (X ω).frozen a ∧
          ∀ t ≤ τ ω, ((X ω).atCut a t).ordered ∧ ¬((X ω).atCut a t).killed ∧
            (∀ i : a.Idx, noCollisionTime ((X ω).gap a i) t ∧
              (X ω).V i.val t=a.v i+cotInt ((X ω).gap a i) t) ∧
            (X ω).W t=a.w+Real.sqrt q*B t ω+q*μ*t-
              (∑ i : a.Idx,a.ρ i*cotInt ((X ω).gap a i) t)/2 := by
  obtain ⟨Y,hYm,hYa,hYf,τ,hτ,hY⟩ := exists_radial_corner_window (μ := μ) hq (withEndMarks_ordered ha)
    (fun h => haK ((withEndMarks_killed a).1 h)) (firstEndMark_gap a) (lastEndMark_gap a)
    hB hBc hB₀ hnull
  let X (ω : Ω) := dropEndRadial a (Y ω)
  have hXm : Measurable X := measurable_dropEndRadial_comp a hYm (fun ω => ⟨(hYf ω).1,(hYf ω).2.1⟩)
  have hXa : Adapted F (fun t ω => (X ω).past t) := adapted_dropEndRadial a hYa
  have hXf (ω : Ω) : (X ω).frozen a := dropEndRadial_frozen (hYf ω)
  refine ⟨X,hXm,hXa,hXf,τ,hτ,?_⟩
  filter_upwards [hY] with ω hy
  refine ⟨hy.1,hy.2.1,hXf ω,fun t ht => ?_⟩
  obtain ⟨ho,hk,hforce,hw⟩ := hy.2.2.2 t ht
  refine ⟨dropEndRadial_ordered ho,?_,fun i => ⟨?_,?_⟩,?_⟩
  · change ¬((dropEndRadial a (Y ω)).atCut a t).killed
    simpa only [CircleWord.killed,dropEndRadial_atGap] using hk
  · simpa only [X,dropEndRadial_gap] using (hforce (originalEndLabel a i)).1
  · have hh := (hforce (originalEndLabel a i)).2
    change (Y ω).V (i.val+1) t=(withEndMarks a).v (originalEndLabel a i)+
      cotInt ((Y ω).gap (withEndMarks a) (originalEndLabel a i)) t at hh
    change (dropEndRadial a (Y ω)).V i.val t=a.v i+cotInt ((dropEndRadial a (Y ω)).gap a i) t
    rw [dropEndRadial_gap]
    simp only [dropEndRadial,i.isLt,if_true]
    simpa only [withEndMarks_v] using hh
  · change (Y ω).W t=a.w+Real.sqrt q*B t ω+q*μ*t-
      (∑ i : a.Idx,a.ρ i*cotInt ((dropEndRadial a (Y ω)).gap a i) t)/2
    rw [dropEndRadial_driver_sum]
    exact hw

end IGBlueprint.Lib.N21_1Pair
