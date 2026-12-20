import IGBlueprint.Lib.N21_1PairPrefixPaste
import IGBlueprint.Lib.N21_1PairMaximalChain

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical
open QuantumZipper.StrongMarkov

namespace IGBlueprint.Lib.N21_1Pair

/-- A closed radial segment can meet its continuation threshold at its
last clock value. Every earlier cut is live. -/
def RawThrough (q μ : ℝ) (a : CircleWord) (B : Angle) (z : RawState a)
    (X : Radial) (T : ℝ≥0) : Prop :=
  ∀ t≤T, (X.atCut a t).ordered ∧ (t < T → ¬(X.atCut a t).killed) ∧
    (∀ i : a.Idx, noCollisionTime (X.gap a i) t ∧ X.V i.val t=z.2 i+cotInt (X.gap a i) t) ∧
    X.W t=z.1+Real.sqrt q*B t+q*μ*t-(∑ i : a.Idx,a.ρ i*cotInt (X.gap a i) t)/2

theorem RawThrough.initial {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z X T) (hB : B 0=0) :
    radialRawState a X 0=z := by
  obtain ⟨_,_,hf,hw⟩ := h 0 bot_le
  have hc (i : a.Idx) : cotInt (X.gap a i) 0=0 := by simp [cotInt]
  apply Prod.ext
  · simpa [radialRawState,hB,hc] using hw
  · funext i
    simpa [radialRawState,hc] using (hf i).2

theorem RawPrefix.through {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {T : ℝ≥0} (h : RawPrefix q μ a B z X T) :
    RawThrough q μ a B z X T := by
  intro t ht
  obtain ⟨ho,hk,hf,hw⟩ := h t ht
  exact ⟨ho,fun _ => hk,hf,hw⟩

theorem RawThrough.restrict_prefix {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {T s : ℝ≥0} (h : RawThrough q μ a B z X T) (hs : s < T) :
    RawPrefix q μ a B z X s := by
  intro t ht
  obtain ⟨ho,hk,hf,hw⟩ := h t (ht.trans hs.le)
  exact ⟨ho,hk (ht.trans_lt hs),hf,hw⟩

theorem RawThrough.prefix_of_live {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z X T)
    (hLive : ¬(X.atCut a T).killed) : RawPrefix q μ a B z X T := by
  intro t ht
  obtain ⟨ho,hk,hf,hw⟩ := h t ht
  refine ⟨ho,?_,hf,hw⟩
  rcases lt_or_eq_of_le ht with hlt|rfl
  · exact hk hlt
  · exact hLive

theorem RawThrough.congr_on {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X Y : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z X T)
    (he : ∀ t≤T, X.W t=Y.W t ∧ ∀ i,X.V i t=Y.V i t) :
    RawThrough q μ a B z Y T := by
  intro t ht
  have hgap (i : a.Idx) (u : ℝ≥0) (hu : u≤t) : X.gap a i u=Y.gap a i u := by
    unfold Radial.gap
    rw [(he u (hu.trans ht)).1,(he u (hu.trans ht)).2]
  have hc (i : a.Idx) : cotInt (X.gap a i) t=cotInt (Y.gap a i) t :=
    cotInt_congr_on (hgap i)
  have hcut : X.atCut a t=Y.atCut a t := by
    unfold Radial.atCut
    rw [(he t ht).1]
    apply congrArg (CircleWord.mk (Y.W t))
    apply congrArg List.ofFn
    funext i
    rw [(he t ht).2 i.val]
  obtain ⟨ho,hk,hf,hw⟩ := h t ht
  rw [hcut] at ho hk
  refine ⟨ho,hk,fun i => ⟨noCollisionTime_congr_on (hgap i) (hf i).1,?_⟩,?_⟩
  · rw [← (he t ht).2 i.val,← hc i]
    exact (hf i).2
  · rw [← (he t ht).1]
    simpa only [hc] using hw

/-- The class of adapted radial partial solutions on one Brownian
experiment, stopped no later than a fixed deterministic horizon. -/
structure BoundedRadialSegment {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (q μ : ℝ) (a : CircleWord)
    (B : ℝ≥0 → Ω → ℝ) (z : Ω → RawState a) (H : ℝ≥0) where
  X : Ω → Radial
  τ : Ω → ℝ≥0
  measurable_X : Measurable X
  adapted_X : Adapted F (fun t ω => (X ω).past t)
  frozen_X : ∀ ω, (X ω).frozen a
  stop : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))
  cap : ∀ ω, τ ω≤H
  through : ∀ᵐ ω ∂P, 0 < τ ω ∧ RawThrough q μ a (B · ω) (z ω) (X ω) (τ ω)

namespace BoundedRadialSegment

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ} {z : Ω → RawState a} {H : ℝ≥0}

local notation "Seg" => BoundedRadialSegment P F q μ a B z H

instance : Preorder Seg where
  le X Y := ∀ᵐ ω ∂P, X.τ ω≤Y.τ ω ∧ ∀ t≤X.τ ω,
    (X.X ω).W t=(Y.X ω).W t ∧ ∀ i,(X.X ω).V i t=(Y.X ω).V i t
  le_refl X := ae_of_all _ fun _ => ⟨le_rfl,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩
  le_trans X Y Z hXY hYZ := by
    filter_upwards [hXY,hYZ] with ω hxy hyz
    refine ⟨hxy.1.trans hyz.1,fun t ht => ?_⟩
    exact ⟨(hxy.2 t ht).1.trans (hyz.2 t (ht.trans hxy.1)).1,
      fun i => ((hxy.2 t ht).2 i).trans ((hyz.2 t (ht.trans hxy.1)).2 i)⟩

def score (X : Seg) : ℝ := ∫ ω, (X.τ ω : ℝ) ∂P

theorem integrable_clock [IsProbabilityMeasure P] (X : Seg) :
    Integrable (fun ω => (X.τ ω : ℝ)) P := by
  have hm : Measurable (fun ω => (X.τ ω : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_of_isStoppingTime X.stop)
  exact (integrable_const (H:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
    change ‖(X.τ ω:ℝ)‖≤(H:ℝ)
    rw [Real.norm_eq_abs]
    have hh : (0:ℝ)≤(X.τ ω:ℝ) := (X.τ ω).2
    exact (abs_le.2 ⟨by linarith [H.2],NNReal.coe_le_coe.2 (X.cap ω)⟩))

theorem score_le [IsProbabilityMeasure P] (X : Seg) : X.score≤H := by
  have hh := integral_mono (integrable_clock X) (integrable_const (H:ℝ))
    (fun ω => NNReal.coe_le_coe.2 (X.cap ω))
  simpa [score] using hh

theorem score_mono [IsProbabilityMeasure P] {X Y : Seg} (h : X≤Y) :
    X.score≤Y.score :=
  integral_mono_ae (integrable_clock X) (integrable_clock Y)
    (h.mono fun ω hw => NNReal.coe_le_coe.2 hw.1)

theorem exists_maximal_chain [IsProbabilityMeasure P] (X₀ : Seg) :
    ∃ f : ℕ → Seg, f 0=X₀ ∧ Monotone f ∧
      ∀ Y : Seg, (∀ n, f n≤Y) → Y.score ≤ sSup (Set.range (score ∘ f)) := by
  have hb : BddAbove (Set.range (score : Seg → ℝ)) := by
    refine ⟨(H:ℝ),fun r hr => ?_⟩
    obtain ⟨X,hX⟩ := hr
    rw [← hX]
    exact score_le X
  exact exists_maximal_score_chain score hb X₀

end BoundedRadialSegment

end IGBlueprint.Lib.N21_1Pair
