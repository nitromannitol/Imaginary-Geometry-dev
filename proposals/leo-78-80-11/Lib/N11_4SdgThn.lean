import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N11_4CardM
import IGBlueprint.Lib.N11_4RmtCor

/-! # Node 11.4, the walk side: a bare path is thin in the chart of the arrival

`thin_of_bare`: where the path contains no interval of the wall, no interval of the boundary lies on the path and on the wall at once. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda

/-- A path without fixed intervals which runs on the real line covers an interval of it. -/
theorem real_span {F : ℝ → Sph} (hF : Continuous F) (hn : ∀ (p : Sph) (x ρ : ℝ), 0 < ρ → ∃ t ∈ Ioo (x - ρ) (x + ρ), F t ≠ p) {a b : ℝ} (hab : a < b)
    (hr : ∀ t ∈ Ioo a b, F t = pole ∨ ∃ y : ℝ, F t = realPt y) : ∃ x y : ℝ, x < y ∧ ∀ z ∈ Icc x y, ∃ t ∈ Ioo a b, F t = realPt z := by
  obtain ⟨v, hv, hp⟩ := hn pole ((a + b) / 2) ((b - a) / 2) (by linarith)
  have hv : v ∈ Ioo a b := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have ho : {t | F t ≠ pole} ∩ Ioo a b ∈ 𝓝 v := inter_mem ((isClosed_singleton.isOpen_compl.preimage hF).mem_nhds hp) (Ioo_mem_nhds hv.1 hv.2)
  obtain ⟨ρ, hρ, hs⟩ := Metric.mem_nhds_iff.1 ho
  rw [Real.ball_eq_Ioo] at hs
  obtain ⟨u, hu, hne⟩ := hn (F v) v ρ hρ
  have hJ : uIcc v u ⊆ Ioo (v - ρ) (v + ρ) := (ordConnected_Ioo).uIcc_subset ⟨by linarith, by linarith⟩ hu
  set w : ℝ → ℝ := fun t => (value (F t)).re with hw
  have h1 : ∀ t ∈ uIcc v u, F t = realPt (w t) := fun t ht => by
    obtain ⟨k1, k2⟩ := hs (hJ ht)
    obtain ⟨y, e⟩ := (hr t k2).resolve_left k1
    show F t = realPt (value (F t)).re
    rw [e]; rfl
  have h2 : ContinuousOn w (uIcc v u) := fun t ht => by
    have h3 : ContinuousAt value (F t) := by rw [h1 t ht]; exact N1_1.continuousAt_value _
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt (h3.comp_continuousWithinAt hF.continuousWithinAt)
  have h4 : w v ≠ w u := fun e => hne (by rw [h1 u right_mem_uIcc, h1 v left_mem_uIcc, e])
  refine ⟨min (w v) (w u), max (w v) (w u), min_lt_max.2 h4, fun z hz => ?_⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc h2 hz
  exact ⟨t, (hs (hJ ht)).2, by rw [h1 t ht, e]⟩

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {u : Curve × Curve} {m : Curve} {d : ChordData}

/-- **A bare path is thin.** -/
theorem thin_of_bare (hd : d.good) (he : Φ.J₁.e = Φ.b) (h : Bare Φ (way u m)) (R : ℝ) (hR : 0 ≤ R) (hp : Φ.p.clearEnds (Φ.D - 2*R)) :
    Thin (Φ.J₁.e.near (ht Φ - R)) Φ.s (chd Φ x y u m d) := by
  intro a b hab hZ
  by_contra hc
  push Not at hc
  obtain ⟨p, q, hpq, hs⟩ := real_span (F := fun t => d.f (realPt t)) (N11_4Rmt.line_cont hd.2.1)
    (fun p x ρ hρ => N11_4.fibre_no_interval hd.2.1 hd.2.2 p hρ) hab fun t ht => by
      rcases N11_4.closure_ray Φ.s (hc t ht).2 with h1 | ⟨-, ⟨r, -, rfl⟩, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨r, h1.symm⟩
  obtain ⟨z, hz, h1⟩ := h R hR hp p q hpq (by
    rintro - ⟨z, hz, rfl⟩
    obtain ⟨t, ht, e⟩ := hs z hz
    rw [← e, ← he]; exact hZ t ht)
  obtain ⟨t, ht, e⟩ := hs z hz
  exact h1 (e ▸ (hc t ht).1)

end IGBlueprint.Lib.N11_4Sdg
