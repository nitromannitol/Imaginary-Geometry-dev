import IGBlueprint.Lib.N11_1RepNearRai
import IGBlueprint.Lib.N11_1WidClo

/-! # Node 11.1 for wider gates, `Near`: a gate read in a chart which can be reflected at the rails -/

set_option autoImplicit false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper (H isOpen_H)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinRail hiding Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low Lft.mk
  Lft.rail Lft.rec Lft.recOn Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos Rail.flip Rail.inj
  Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec Rail.recOn Rail.rf_neg
  Rail.rinj Rail.up ball_sub ball_wide box_tall box_wide conj_low deriv_turn lowBox low_tall q_box
  q_low rail_ne real_box rf_diff seg_low tall turn turn_box turn_diff turn_im turn_re turn_tall
  turn_turn up_mem
open IGBlueprint.Lib.Wid.N11_1FinRail

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

variable {Y Yh Yh' : ℂ → ℂ} {x x' r r' : ℝ}

theorem tall_closure : tall ⊆ closure (box J 0 Hh) := by
  have h1 : box J 0 Hh = J ×ℂ Ioo 0 Hh := by
    ext w
    rw [Complex.mem_reProdIm]
    rfl
  rw [h1, Complex.closure_reProdIm, closure_Ioo Hh_ne.symm]
  exact fun z hz => ⟨subset_closure hz.1, hz.2⟩

variable {P : ℂ → ℂ} {O : Set ℂ} {l a : ℂ → ℝ}

/-- **The gate in the chart.** -/
theorem rail_ext (hP : Rail P) (hO : ∀ z ∈ box J 0 Hh, P z ∈ O) (hd : DifferentiableOn ℂ Y O)
    (hi : InjOn Y O) (hu : ∀ z ∈ O, 0 < (Y z).im)
    (hf : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → ∃ r Yh, Fr Y (P p).re r Yh ∧ ball (((P p).re : ℝ) : ℂ) r ∩ H ⊆ O) :
    ∃ Pt : ℂ → ℂ, Rail Pt ∧ EqOn Pt (Y ∘ P) (box J 0 Hh) := by
  have hreal : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → P p = (((P p).re : ℝ) : ℂ) := fun p h1 h2 =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hP.real p h1 h2)
  have hrt : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → p ∈ tall := fun p h1 h2 =>
    ⟨h1, by rcases h2 with h | h <;> rw [h] <;> norm_num⟩
  have hlr : ∀ (p : ℂ) (r : ℝ) (Yh : ℂ → ℂ), p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → Fr Y (P p).re r Yh →
      Tendsto (Y ∘ P) (𝓝[box J 0 Hh] p) (𝓝 (Yh (((P p).re : ℝ) : ℂ))) := fun p r Yh h1 h2 h3 => by
    have h4 : Tendsto P (𝓝[box J 0 Hh] p) (𝓝 (((P p).re : ℝ) : ℂ)) := by
      have := (hP.cont p (hrt p h1 h2)).mono box_tall
      rw [ContinuousWithinAt, hreal p h1 h2] at this
      simpa using this
    have h5 := (h3.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h3.pos))).tendsto.comp h4
    refine h5.congr' ?_
    filter_upwards [h4.eventually (ball_mem_nhds _ h3.pos), self_mem_nhdsWithin] with z hz hz'
    exact h3.eq ⟨hz, hP.up z hz'⟩
  have hin : ∀ z ∈ box J 0 Hh, Tendsto (Y ∘ P) (𝓝[box J 0 Hh] z) (𝓝 (Y (P z))) := fun z hz =>
    ((hd.continuousOn.comp hP.diff.continuousOn hO) z hz)
  have hcases : ∀ z ∈ tall, z ∈ box J 0 Hh ∨ (z.im = 0 ∨ z.im = Hh) := fun z hz => by
    by_contra hcon
    push Not at hcon
    exact hcon.1 ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm hcon.2.1), lt_of_le_of_ne hz.2.2 hcon.2.2⟩
  have e1 : ∀ z ∈ box J 0 Hh, extendFrom (box J 0 Hh) (Y ∘ P) z = Y (P z) := fun z hz =>
    extendFrom_eq (subset_closure hz) (hin z hz)
  have e2 : ∀ (p : ℂ) (r : ℝ) (Yh : ℂ → ℂ), p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → Fr Y (P p).re r Yh →
      extendFrom (box J 0 Hh) (Y ∘ P) p = Yh (((P p).re : ℝ) : ℂ) := fun p r Yh h1 h2 h3 =>
    extendFrom_eq (tall_closure (hrt p h1 h2)) (hlr p r Yh h1 h2 h3)
  have him0 : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → (extendFrom (box J 0 Hh) (Y ∘ P) p).im = 0 := fun p h1 h2 => by
    obtain ⟨r, Yh, h3, -⟩ := hf p h1 h2
    rw [e2 p r Yh h1 h2 h3]
    exact h3.real _ (mem_ball_self h3.pos)
  refine ⟨extendFrom (box J 0 Hh) (Y ∘ P), ⟨?_, ?_, ?_, ?_, him0⟩, e1⟩
  · refine continuousOn_extendFrom tall_closure fun z hz => ?_
    rcases hcases z hz with h | h
    · exact ⟨_, hin z h⟩
    · obtain ⟨r, Yh, h3, -⟩ := hf z hz.1 h
      exact ⟨_, hlr z r Yh hz.1 h h3⟩
  · exact (hd.comp hP.diff hO).congr e1
  · intro z hz w hw e
    rcases hcases z hz with h | h <;> rcases hcases w hw with h' | h'
    · rw [e1 z h, e1 w h'] at e
      exact hP.inj hz hw (hi (hO z h) (hO w h') e)
    · have := him0 w hw.1 h'
      rw [← e, e1 z h] at this
      exact absurd this (hu _ (hO z h)).ne'
    · have := him0 z hz.1 h
      rw [e, e1 w h'] at this
      exact absurd this (hu _ (hO w h')).ne'
    · obtain ⟨r, Yh, h3, h4⟩ := hf z hz.1 h
      obtain ⟨r', Yh', h3', h4'⟩ := hf w hw.1 h'
      rw [e2 z r Yh hz.1 h h3, e2 w r' Yh' hw.1 h' h3'] at e
      by_contra hne
      obtain ⟨u, hu, u', hu', h5, h6⟩ := h3.cross h3' (fun h0 => hne (hP.inj hz hw (by
        rw [hreal z hz.1 h, hreal w hw.1 h', h0]))) e
      exact h5 (hi (h4 hu) (h4' hu') h6)
  · intro z hz
    rw [e1 z hz]
    exact hu _ (hO z hz)

/-- The lift in the chart. -/
theorem lft_ext {Pt : ℂ → ℂ} (hP : Rail P) (he : EqOn Pt (Y ∘ P) (box J 0 Hh)) (hO : ∀ z ∈ box J 0 Hh, P z ∈ O)
    (hOo : IsOpen O) (hd : DifferentiableOn ℂ Y O) (hlc : ContinuousOn l O) (hl : ∀ z ∈ O, IsArg (l z) (deriv Y z))
    (ha : Lft P a) (h0 : ∀ p : ℂ, p.re ∈ J → p.im = 0 → Tendsto l (𝓝[O] (((P p).re : ℝ) : ℂ)) (𝓝 0)) :
    Lft Pt fun z => l (P z) + a z where
  cont := (hlc.comp hP.diff.continuousOn hO).add ha.cont
  arg z hz := by
    have hbo : IsOpen (box J 0 Hh) := isOpen_box isOpen_J 0 Hh
    have h1 : Pt =ᶠ[𝓝 z] Y ∘ P := by filter_upwards [hbo.mem_nhds hz] with w hw using he hw
    rw [h1.deriv_eq, deriv_comp z (hd.differentiableAt (hOo.mem_nhds (hO z hz)))
      (hP.diff.differentiableAt (hbo.mem_nhds hz))]
    exact (hl _ (hO z hz)).mul (ha.arg z hz)
  rail x hx := by
    have h1 : P (x : ℂ) = (((P (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hP.real x (by simpa using hx) (by simp))
    have h2 : Tendsto P (𝓝[box J 0 Hh] (x : ℂ)) (𝓝[O] (((P (x : ℂ)).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hO z hz⟩
      rw [← h1]
      exact (hP.cont (x : ℂ) ⟨by simpa using hx, by simp⟩).mono box_tall
    simpa using ((h0 x (by simpa using hx) (by simp)).comp h2).add (ha.rail x hx)

end IGBlueprint.Lib.Wid.N11_1RepNear
