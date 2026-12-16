import IGBlueprint.Lib.StageLaw
import InteractingSLE.Spec.Restart.FCK2TermFresh
import InteractingSLE.Spec.Sec4.Aux25Term
import InteractingSLE.Spec.Supplement.LPProbReflect
import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowReal

/-!
# Node 2.8: simplicity and records on a stage

Deterministic core (`simpleStage_of`): a stage whose trace generates its chain, with continuous driver started at `0`
whose trace is injective up to and including the lifetime is a `SimpleStage`.

* Real visits: a positive real visit at `T` is at least every earlier real contact
  (`InteractingSLE.Restart.FCPlumb.real_contacts_le_positive_endpoint`); injectivity makes it
  strict. The left side is the right side of the reflected trace `−η̄` driven by `−W`.
* First swallowing of `x > 0` at `T` (finite threshold included): the centred flow of `x` tends
  to `0` (`InteractingSLE.tendsto_fwdMap_of_realSwallowAt`), so the trace at `T` is a real point
  `b ≥ x` (`InteractingSLE.Aux25.exists_eq_ray_of_tendsto_fwdMap`), a new record by the above.

Injectivity up to the lifetime holds almost surely on each run for `0 < k < 4`
(`InteractingSLE.Theorem15.aux25Statement`). The transfer to `stageLaw` and the case `k = 4` are
the hypotheses of `n2_8_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_8

open IGBlueprint InteractingSLE

theorem image_real_Icc (γ : ℝ≥0 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (fun r : ℝ => γ r.toNNReal) '' Icc 0 t = γ '' Icc 0 t.toNNReal := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.toNNReal, ⟨(zero_le : (0 : ℝ≥0) ≤ r.toNNReal), Real.toNNReal_le_toNNReal hr.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, ⟨s.coe_nonneg, (Real.le_toNNReal_iff_coe_le ht).1 hs.2⟩, ?_⟩
    simp only [Real.toNNReal_coe]

/-- A positive real visit is a strict record among earlier real contacts. -/
theorem re_lt_of_visit {W : ℝ≥0 → ℝ} {U : ℝ≥0∞} {γ : ℝ≥0 → ℂ}
    (hg : IsGeneratingTrace W U γ) (hc : Continuous W) (h0 : W 0 = 0)
    (hi : InjOn γ {s | (s : ℝ≥0∞) ≤ U}) {T : ℝ≥0} (hT : 0 < T) (hTU : (T : ℝ≥0∞) ≤ U)
    {X : ℝ} (hX : 0 < X) (hvis : γ T = X) :
    ∀ u < T, (γ u).im = 0 → (γ u).re < X := by
  intro u hu him
  have hle := Restart.FCPlumb.real_contacts_le_positive_endpoint hg hc h0 hi hT hTU hX hvis u
    hu.le him
  refine lt_of_le_of_ne hle fun he => ?_
  have huU : (u : ℝ≥0∞) ≤ U := (ENNReal.coe_le_coe.2 hu.le).trans hTU
  have hγu : γ u = X := Complex.ext (by rw [he, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])
  exact hu.ne (hi huU hTU (hγu.trans hvis.symm))

/-- At the first swallowing of `x > 0` the trace is a real point `b ≥ x`. -/
theorem visit_of_swallow {W : ℝ≥0 → ℝ} {U : ℝ≥0∞} {γ : ℝ≥0 → ℂ}
    (hg : IsGeneratingTrace W U γ) (hc : Continuous W) (h0 : W 0 = 0)
    {x : ℝ} (hx : 0 < x) {T : ℝ≥0} (hTU : (T : ℝ≥0∞) ≤ U)
    (hs : RealSwallowAt (fun r : ℝ => W r.toNNReal) x T) :
    ∃ b : ℝ, x ≤ b ∧ γ T = b := by
  have hDc : Continuous (fun r : ℝ => W r.toNNReal) := hc.comp continuous_real_toNNReal
  have hD0 : (fun r : ℝ => W r.toNNReal) 0 = 0 := by
    show W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact h0
  have hlim := tendsto_fwdMap_of_realSwallowAt hDc hD0 hx hs
  have hT : (0 : ℝ) < T := hs.1
  have hγc : ContinuousOn (fun r : ℝ => γ r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTU
  have hfill : ∀ t ∈ Ico (0 : ℝ) T, IsFilling (QuantumZipper.fwdHull
      (fun r : ℝ => W r.toNNReal) t) ((fun r : ℝ => γ r.toNNReal) '' Icc 0 t) := by
    intro t ht
    have htU : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < U :=
      (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe ht.1).2 ht.2)).trans_le hTU
    have hf := hg.2.2 t.toNNReal htU
    rw [Real.coe_toNNReal _ ht.1] at hf
    rw [image_real_Icc γ ht.1]
    exact hf
  have hγ0 : (fun r : ℝ => γ r.toNNReal) 0 = 0 := by
    show γ (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hg.1
  obtain ⟨b, hb, he⟩ := Aux25.exists_eq_ray_of_tendsto_fwdMap hDc hD0 hT hx hγ0 hγc hfill
    hs.2.1 hlim
  refine ⟨b, hb, ?_⟩
  simpa only [Real.toNNReal_coe] using he

/-! ### Reflection -/

theorem reflectC_ofReal (y : ℝ) : LP.reflectC (y : ℂ) = ((-y : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [LP.reflectC]

theorem re_reflectC (z : ℂ) : (LP.reflectC z).re = -z.re := by
  simp [LP.reflectC]

theorem injOn_reflect {γ : ℝ≥0 → ℂ} {S : Set ℝ≥0} (hi : InjOn γ S) :
    InjOn (fun t => LP.reflectC (γ t)) S := fun s hs t ht h => by
  have h' := congrArg LP.reflectC h
  simp only [LP.reflectC_reflectC] at h'
  exact hi hs ht h'

theorem realSwallowAt_neg {D : ℝ → ℝ} {x σ : ℝ} (h : RealSwallowAt D x σ) :
    RealSwallowAt (-D) (-x) σ := by
  obtain ⟨hσ, hal, hd⟩ := h
  refine ⟨hσ, fun r hr => ?_, fun ⟨v, hv⟩ => hd ?_⟩
  · obtain ⟨u, hu⟩ := hal r hr
    have h1 := LP.isForwardSol_neg hu
    rw [reflectC_ofReal] at h1
    exact ⟨_, h1⟩
  · have h1 := LP.isForwardSol_neg hv
    rw [neg_neg, reflectC_ofReal, neg_neg] at h1
    exact ⟨_, h1⟩

theorem realSwallowAt_of_swallows {a : Drive} {x : ℝ} {t : ℝ≥0} (h : a.swallows x t) :
    RealSwallowAt a.realDriver x t := by
  obtain ⟨h0, -, hn, hb⟩ := h
  refine ⟨NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0), fun r hr => ?_, hn⟩
  obtain ⟨u, hu⟩ := hb r.toNNReal ((Real.toNNReal_lt_iff_lt_coe hr.1).2 hr.2)
  rw [Real.coe_toNNReal r hr.1] at hu
  exact ⟨u, hu⟩

/-! ### The deterministic core

`NewRecord` and `SimpleStage` of `IGBlueprint/S02Path.lean`, restated verbatim (this file may not
import the module that uses it); they are definitionally the same propositions. -/

def NewRecord (a : Stage) (s : Side) (t : ℝ≥0) : Prop :=
  (a.η t).im = 0 ∧ (a.η t).re ∈ s.ray ∧
  ∀ u, u < t → (a.η u).im = 0 → s.sign * (a.η u).re < s.sign * (a.η t).re

def SimpleStage (a : Stage) : Prop :=
  InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} ∧
  (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → (a.η t).im = 0 → ∃ s, NewRecord a s t) ∧
  ∀ s : Side, ∀ x ∈ s.ray, ∀ t, a.toDrive.swallows x t →
    NewRecord a s t ∧ |x| ≤ |(a.η t).re|

section Core

variable {a : Stage} (hg : IsGeneratingTrace a.W a.life a.η) (hc : Continuous a.W) (h0 : a.W 0 = 0)
  (hi : InjOn a.η {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life})

include hg hc h0 hi

theorem record_right {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) ≤ a.life) {X : ℝ} (hX : 0 < X)
    (hvis : a.η t = X) : NewRecord a .right t := by
  have hlt := re_lt_of_visit hg hc h0 hi ht htl hX hvis
  refine ⟨by rw [hvis, Complex.ofReal_im], ?_, fun u hu hu0 => ?_⟩
  · show 0 < (1 : ℝ) * (a.η t).re
    rw [hvis, Complex.ofReal_re, one_mul]
    exact hX
  · show (1 : ℝ) * (a.η u).re < (1 : ℝ) * (a.η t).re
    rw [hvis, Complex.ofReal_re, one_mul, one_mul]
    exact hlt u hu hu0

theorem record_left {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) ≤ a.life) {X : ℝ} (hX : 0 < X)
    (hvis : a.η t = ((-X : ℝ) : ℂ)) : NewRecord a .left t := by
  have hvis' : LP.reflectC (a.η t) = X := by
    rw [hvis, reflectC_ofReal, neg_neg]
  have hlt := re_lt_of_visit (LP.isGeneratingTrace_reflect hg) hc.neg (by simp [h0])
    (injOn_reflect hi) ht htl hX hvis'
  refine ⟨by rw [hvis, Complex.ofReal_im], ?_, fun u hu hu0 => ?_⟩
  · show 0 < (-1 : ℝ) * (a.η t).re
    rw [hvis, Complex.ofReal_re]
    linarith
  · show (-1 : ℝ) * (a.η u).re < (-1 : ℝ) * (a.η t).re
    have h1 := hlt u hu (by rw [LP.im_reflectC]; exact hu0)
    rw [re_reflectC] at h1
    rw [hvis, Complex.ofReal_re]
    linarith

theorem exists_record {t : ℝ≥0} (ht : 0 < t) (htl : (t : ℝ≥0∞) ≤ a.life)
    (him : (a.η t).im = 0) : ∃ s, NewRecord a s t := by
  have hreal : a.η t = ((a.η t).re : ℂ) := Complex.ext (by rw [Complex.ofReal_re])
    (by rw [him, Complex.ofReal_im])
  have hne : (a.η t).re ≠ 0 := by
    intro hre
    have h1 : a.η t = a.η 0 := by
      rw [hg.1, hreal, hre, Complex.ofReal_zero]
    have h2 := hi htl (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ a.life by
      rw [ENNReal.coe_zero]; exact zero_le) h1
    exact ht.ne' h2
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨Side.left, record_left hg hc h0 hi ht htl (X := -(a.η t).re) (by linarith) ?_⟩
    rw [neg_neg]
    exact hreal
  · exact ⟨Side.right, record_right hg hc h0 hi ht htl hpos hreal⟩

theorem swallow_record {s : Side} {x : ℝ} (hx : x ∈ s.ray) {t : ℝ≥0}
    (hs : a.toDrive.swallows x t) : NewRecord a s t ∧ |x| ≤ |(a.η t).re| := by
  have ht : 0 < t := pos_iff_ne_zero.2 hs.1
  have htl : (t : ℝ≥0∞) ≤ a.life := hs.2.1
  have hR := realSwallowAt_of_swallows hs
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
    obtain ⟨b, hb, he⟩ := visit_of_swallow hg hc h0 hx0 htl hR
    refine ⟨record_right hg hc h0 hi ht htl (hx0.trans_le hb) he, ?_⟩
    rw [he, Complex.ofReal_re, abs_of_pos hx0, abs_of_pos (hx0.trans_le hb)]
    exact hb
  | left =>
    have hx0 : x < 0 := by
      have h1 : 0 < (-1 : ℝ) * x := hx
      linarith
    have hR' := realSwallowAt_neg hR
    obtain ⟨b, hb, he⟩ := visit_of_swallow (LP.isGeneratingTrace_reflect hg) hc.neg
      (by simp [h0]) (neg_pos.2 hx0) htl hR'
    have hη : a.η t = ((-b : ℝ) : ℂ) := by
      have h1 := congrArg LP.reflectC he
      rw [LP.reflectC_reflectC, reflectC_ofReal] at h1
      exact h1
    have hb0 : 0 < b := (neg_pos.2 hx0).trans_le hb
    refine ⟨record_left hg hc h0 hi ht htl hb0 hη, ?_⟩
    rw [hη, Complex.ofReal_re, abs_of_neg hx0, abs_neg, abs_of_pos hb0]
    exact hb

/-- **The deterministic core of 2.8.** -/
theorem simpleStage_of : SimpleStage a := by
  refine ⟨hi.mono fun t (ht : (t : ℝ≥0∞) < a.life) => ht.le, fun t ht htl him => ?_,
    fun s x hx t hs => swallow_record hg hc h0 hi hx hs⟩
  exact exists_record hg hc h0 hi ht htl.le him

end Core

/-! ### Runs and the stage law -/

theorem ae_simpleStage_of_inj {k : ℝ} {w : Word} {e : Experiment} {X : e.space → Stage}
    (hR : Runs k w e.law X)
    (hinj : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life}) :
    ∀ᵐ ω ∂e.law, SimpleStage (X ω) := by
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
  exact simpleStage_of hω.2.1 hω.1.1 hp.1 hi

/-- Injectivity up to the lifetime on a run, `0 < k < 4` (Aux. lemma 25 of Leo's library). -/
theorem ae_inj_of_runs {k : ℝ} {w : Word} (hk : 0 < k) (hk4 : k < 4) (hw : w.ordered)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have := hP
  have h := Theorem15.aux25Statement k hk hk4 w.xL w.xR w.ρL w.ρR hw e.law F _ _ _ B _ hE
  filter_upwards [h, hae] with ω hω hg
  exact hω (X ω).η hg.2.1

/-- Missing input 1: the a.s. simplicity of every run passes to its law. -/
def SimpleTransfer (k : ℝ) (w : Word) : Prop :=
  ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
    (∀ᵐ ω ∂e.law, SimpleStage (X ω)) → ∀ᵐ a ∂e.law.map X, SimpleStage a

/-- Missing input 2: injectivity up to the lifetime at `k = 4`. -/
def InjAtFour (w : Word) : Prop :=
  ∀ (e : Experiment) (X : e.space → Stage), Runs 4 w e.law X →
    ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life}

/-- **Node 2.8 from the two missing inputs.** -/
theorem n2_8_of (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready)
    (htr : SimpleTransfer k w) (h4 : k = 4 → InjAtFour w) :
    ∀ᵐ a ∂stageLaw k w, SimpleStage a := by
  have hμ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, hR, -, hmap⟩ := hμ
  rw [← hmap]
  refine htr e X hR (ae_simpleStage_of_inj hR ?_)
  rcases lt_or_eq_of_le hk.2 with hlt | heq
  · exact ae_inj_of_runs hk.1 hlt hw.1 hR
  · subst heq
    exact h4 rfl e X hR

end IGBlueprint.Lib.N2_8

