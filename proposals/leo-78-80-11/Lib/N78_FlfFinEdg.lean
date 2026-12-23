import IGBlueprint.Lib.N78_FlfFinWay
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N47_4FinTls

/-!
# 78.1, the lift of the first path: the landing on the outer edge, and the tail

`Way.lands`: if the path, read in the disk chart, arrives at the angle `θ`, then the end of its lift has the edge angle `θ` up to turns.
`tail_between`: behind the junction an observed line `c.join (X.part τ 1)` is the tail of `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib

variable {I : AnnularCut} {A : Curve} {t₁ t₂ : ℝ} {β : ℝ → ℂ}

/-- **The landing.** -/
theorem Way.lands (hI : I.marked) (W : Way I A t₁ t₂ β) (h1 : (β 1).re = I.modulus) {θ : ℝ}
    (ht : Tendsto (fun t => InverseOn I.outer.diskChart disc (A.run t)) (𝓝[<] t₂) (𝓝 (pt (cis θ)))) :
    ∃ k : ℤ, I.edgeAngle (β 1).im = θ + fullTurn * k := by
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set S : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ β t ∈ I.openStrip} with hS
  have hne : (𝓝[S] (1:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (W.free 1 h11)
  have e1 : β 1 = (I.modulus : ℂ) + (β 1).im * Complex.I := by rw [← h1]; exact (Complex.re_add_im _).symm
  obtain ⟨M, hM, hl⟩ := N79_1Pos.edge_log hI (β 1).im
  rw [← e1] at hl
  have hb : Tendsto β (𝓝[S] 1) (𝓝[I.openStrip] (β 1)) :=
    tendsto_nhdsWithin_iff.2 ⟨(W.cont 1 h11).mono_left (nhdsWithin_mono _ fun t h => h.1),
      by filter_upwards [self_mem_nhdsWithin] with t h using h.2⟩
  have h2 := hl.comp hb
  have h3 : Tendsto (fun t : ℝ => t₁ + (t₂ - t₁) * t) (𝓝[S] 1) (𝓝[<] t₂) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Tendsto (fun t : ℝ => t₁ + (t₂ - t₁) * t) (𝓝 1) (𝓝 (t₁ + (t₂ - t₁) * 1)) := Continuous.tendsto (by fun_prop) 1
      rw [mul_one, add_sub_cancel] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t h
      have h5 : t < 1 := lt_of_le_of_ne h.1.2 fun e => (lt_irrefl I.modulus) (by
        have := (mem_open.1 h.2).2
        rwa [e, h1] at this)
      have := mul_lt_mul_of_pos_left h5 (sub_pos.2 W.lt)
      rw [mem_Iio]; linarith
  have h4 := (value_at (OnePoint.coe_ne_infty (cis θ))).tendsto.comp (ht.comp h3)
  have h5 : Complex.exp M = Complex.exp ((θ:ℂ) * Complex.I) := by
    refine tendsto_nhds_unique h2 (h4.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t h
    show value (InverseOn I.outer.diskChart disc (A.run (t₁ + (t₂ - t₁) * t))) =
      value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint (β t)))))
    rw [pt_value (open_fine hI h.2).2.2, W.reads t h.1]
  obtain ⟨k, hk⟩ := N79_1Pos.exp_im_turn h5
  refine ⟨k, ?_⟩
  rw [← hM, hk]
  simp [fullTurn]; ring

/-- **The tail** of an observed line behind its junction. -/
theorem tail_between {c X : Curve} {τ : ℝ} (h : c.finish = X.run τ) (hc : ∃ x ∈ unitInterval, c.run x ≠ c.run 0)
    (hp : X.finish = pole) (hz : X.run τ ≠ pole) {θ : ℝ} (h1 : (c.join (X.part τ 1)).times (X.run τ) = {θ})
    (h2 : (c.join (X.part τ 1)).times pole = {1}) :
    X.part τ 1 = (c.join (X.part τ 1)).between (X.run τ) pole := by
  have hs : (X.part τ 1).start = X.run τ := N1_1J.part_start X τ 1
  have hf : (X.part τ 1).finish = pole := (N1_1J.part_finish X τ 1).trans hp
  obtain ⟨θ', h0, h01, e1, e2⟩ := N1_1J.join_parts (a := c) (b := X.part τ 1) (h.trans hs.symm) hc (by rw [hs, hf]; exact hz)
  set Y := c.join (X.part τ 1) with hY
  have hr : Y.run θ' = X.run τ := by rw [← N1_1J.part_finish Y 0 θ', e1, h]
  have first : ∀ {p : Sph} {t : ℝ}, Y.times p = {t} → Y.firstTime {p} = t := by
    intro p t ht
    have hm : t ∈ Y.times p := ht ▸ mem_singleton t
    refine N47_4Fin.firstTime_eq hm.1 hm.2 fun s hs hsp => hs.2.ne ?_
    have : s ∈ Y.times p := ⟨⟨hs.1, hs.2.le.trans hm.1.2⟩, hsp⟩
    rwa [ht] at this
  have hθ : θ' = θ := by
    have : θ' ∈ Y.times (X.run τ) := ⟨⟨h0.le, h01.le⟩, hr⟩
    rwa [h1] at this
  unfold Curve.between
  rw [first h1, first h2, ← hθ, e2]

end IGBlueprint.Lib.N78_FlfFin
