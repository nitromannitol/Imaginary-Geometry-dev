import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N51_3FinTre
import IGBlueprint.Lib.N60_4FinLap
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N11_3FinGeo

/-!
# Node 63.6: beginnings of curves and their images

`exists_run`: the change of clock of an image, with the images of all parts. `map_thr`: the image of a curve cut at a closed set.
`thr_prefix`: a beginning which meets a closed set determines the cut. `pre_total`: two beginnings are comparable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc)

variable {c X Y P : Curve} {Φ : SphereMap} {F F' : Set Sph}

/-- **The change of clock of an image.** -/
theorem exists_run (hc : ContinuousOn Φ c.trace) : ∃ σ : ℝ → ℝ, N62_7Fin.Clk σ ∧
    (∀ t ∈ Icc (0:ℝ) 1, (c.map Φ).run (σ t) = Φ (c.run t)) ∧
    ∀ τ ∈ Icc (0:ℝ) 1, (c.part 0 τ).map Φ = (c.map Φ).part 0 (σ τ) := by
  have hF : ContinuousOn (Φ ∘ c.run) (Icc 0 1) :=
    hc.comp (N17_2Window.continuous_run c).continuousOn fun t ht => ⟨t, ht, rfl⟩
  have e : c.map Φ = Curve.ofFun (Φ ∘ c.run) := by
    conv_lhs => rw [← N1_2.ofFun_run (N4_3Rep.hasRep c)]
    exact N47_2Fin.map_ofFun (N1_2.continuousOn_run c) (hc.mono (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩))
  obtain ⟨σ, hσ⟩ := N62_7Fin.exists_clocked hF
  have h5 : ∀ t ∈ Icc (0:ℝ) 1, (c.map Φ).run (σ t) = Φ (c.run t) := fun t ht => by rw [e]; exact hσ.run t ht
  refine ⟨σ, hσ.toClk, h5, fun τ hτ => ?_⟩
  have hsub : Icc 0 τ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hτ.2
  have h6 : ContinuousOn (fun s => c.run (0 + (τ - 0) * s)) (Icc 0 1) :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  have h7 := N47_2Fin.part_of (d := c.map Φ) (G := fun t => Φ (c.run t)) hτ.1 (hσ.cont.mono hsub) (hσ.mono.mono hsub)
    fun t ht => h5 t (hsub ht)
  rw [hσ.zero] at h7
  rw [h7]
  refine N47_2Fin.map_ofFun h6 (hc.mono ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hsub (N47_2Fin.aff_mem hτ.1 hs), rfl⟩

/-- **The image of a cut curve is the cut of the image.** -/
theorem map_thr (hc : ContinuousOn Φ c.trace) (hF : IsClosed F) (h : ∀ q ∈ c.trace, q ∈ F ↔ Φ q ∈ F') :
    (c.map Φ).through F' = (c.through F).map Φ := by
  have hK : IsCompact c.trace := (N9_8.isClosed_trace c).isCompact
  have hp : ∀ u, c.rep u ∈ c.trace := fun u => N17_2Chart.rep_mem_trace c u
  obtain ⟨τ, h1, h2⟩ := N7_4Fin.raw_first c.rep hF
  have e1 : c.through F = Curve.ofRaw (N6_1C.cut.curry (c.rep, τ)) := by
    have := N6_1.through_ofRaw c.rep h1 h2
    rwa [N17_2Chart.ofRaw_rep] at this
  have hp' : ∀ u, N6_1C.cut.curry (c.rep, τ) u ∈ c.trace := fun u => hp (N6_1C.tmul τ u)
  set q := N17_2Chart.comp Φ c.rep hc hp with hq
  have e2 : (c.through F).map Φ = Curve.ofRaw (N6_1C.cut.curry (q, τ)) := by
    rw [e1, N17_2Chart.map_ofRaw hK hp' hc]; rfl
  have e3 : c.map Φ = Curve.ofRaw q := N17_2Chart.map_eq hK subset_rfl hc
  rw [e2, e3]
  exact N6_1.through_ofRaw q (fun u hu hm => h1 u hu ((h _ (hp u)).2 hm)) (h2.imp (fun h3 => (h _ (hp τ)).1 h3) id)

/-- **A beginning which meets a closed set determines the cut.** -/
theorem thr_prefix (hX : X.Prefix P) (hF : IsClosed F) (h : ¬ Disjoint X.trace F) : P.through F = X.through F := by
  obtain ⟨t, ht, rfl⟩ := hX
  obtain ⟨y, ⟨s, hs, rfl⟩, hy⟩ := not_disjoint_iff.1 h
  set T : Set ℝ := {s ∈ Icc (0:ℝ) 1 | (P.part 0 t).run s ∈ F}
  have hT : IsCompact T := isCompact_Icc.inter_right (hF.preimage (N17_2Window.continuous_run _))
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := hT.exists_isLeast ⟨s, hs, hy⟩
  have e1 : (P.part 0 t).firstTime F = σ := le_antisymm (N15_3G1Cut.firstTime_le h1 h2) (le_csInf (insert_nonempty _ _) (by
    rintro x (rfl | hx)
    · exact h1.2
    · exact h3 ⟨hx.1, hx.2⟩))
  have h4 := h2
  rw [N1_1.part_run P ht h1] at h4
  have htσ : t * σ ∈ Icc (0:ℝ) 1 := unitInterval.mul_mem ht h1
  have e2 : P.firstTime F = t * σ := le_antisymm (N15_3G1Cut.firstTime_le htσ h4) (le_csInf (insert_nonempty _ _) (by
    rintro x (rfl | hx)
    · exact htσ.2
    · by_contra hlt
      have hlt := not_le.1 hlt
      have ht0 : 0 < t := by
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hlt; exact absurd hx.1.1 (not_le.2 hlt)
        · exact h0
      have hxt : x / t < σ := by rw [div_lt_iff₀ ht0]; linarith
      have hm : x / t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.1.1 ht0.le, hxt.le.trans h1.2⟩
      refine absurd (h3 (show x / t ∈ T from ⟨hm, ?_⟩)) (not_le.2 hxt)
      rw [N1_1.part_run P ht hm, mul_div_cancel₀ _ ht0.ne']; exact hx.2))
  unfold Curve.through
  rw [e1, e2, N1_1.part_part P ht h1]

/-- **Two beginnings of one curve are comparable.** -/
theorem pre_total (hP : 0 < Lc P) (hX : X.Prefix P) (hY : Y.Prefix P) : X.Prefix Y ∨ Y.Prefix X := by
  have e1 := N51_3Fin.eq_bg hP hX
  have e2 := N51_3Fin.eq_bg hP hY
  rcases le_total (Lc X) (Lc Y) with h | h
  · left; rw [e1, e2]; exact N51_3Fin.bg_mono hP (N1_1.Lc_nonneg X) h (N51_3Fin.len_le hY)
  · right; rw [e1, e2]; exact N51_3Fin.bg_mono hP (N1_1.Lc_nonneg Y) h (N51_3Fin.len_le hX)

/-- If the images of all proper beginnings are beginnings of `Y`, so is the image. -/
theorem pre_of_parts (hc : ContinuousOn Φ c.trace) (hL : 0 < Lc (c.map Φ))
    (h : ∀ σ ∈ Ico (0:ℝ) 1, ((c.part 0 σ).map Φ).Prefix Y) : (c.map Φ).Prefix Y := by
  obtain ⟨σ, hσ, -, h2⟩ := exists_run hc
  refine N51_1Fin.Tre.prefix_of_strict hL fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := hσ.surj ⟨ht.1, ht.2.le⟩
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h3 => by rw [h3, hσ.one] at ht; exact lt_irrefl _ ht.2
  rw [← h2 s hs]; exact h s ⟨hs.1, hs1⟩

/-- A beginning with an end off the half-plane is the whole curve. -/
theorem pre_eq (hX : X.Prefix P) (ho : P.openTrace ⊆ half) (h0 : P.start ∈ half) (h1 : X.finish ∉ half) : X = P := by
  obtain ⟨t, ht, rfl⟩ := hX
  have h2 := N1_1.part_run P ht (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at h2
  have h3 : P.run t ∉ half := h2 ▸ h1
  rcases ht.1.eq_or_lt with h4 | h4
  · rw [← h4] at h3; exact absurd h0 h3
  rcases ht.2.eq_or_lt with h5 | h5
  · rw [h5]; exact N1_1.part_zero_one P
  · exact absurd (ho ⟨t, ⟨h4, h5⟩, rfl⟩) h3

end IGBlueprint.Lib.N63_6Fin
