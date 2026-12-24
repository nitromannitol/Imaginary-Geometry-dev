import IGBlueprint.Lib.N11_4ShfRst

/-! # Node 11.4, `WholeStep`: a stroke does not run along the line

`line_gap`: the picture of a nice path in a chart of a part of the half plane contains no interval of the line. `stroke_thin`: **the path after a stroke has no interval
of the line near the end if the path before has none.** -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Stroke)
open IGBlueprint.Lib.N11_4Sdj (ThinAt)
open IGBlueprint.Lib.N11_4Sqc (Nice)

local notation "I" => unitInterval

theorem line_gap {C : Curve} {f : SphereMap} (hC : Nice C) (hf : ContinuousOn f (closure half)) (hm : MapsTo f half half)
    (hi : InjOn (fun u => f (C.run u)) I) {x y : ℝ} (hxy : x < y) : ∃ r ∈ Icc x y, realPt r ∉ (C.map f).trace := by
  by_contra hne
  push Not at hne
  rw [(N7_3Fin.map_facts (nice_sub hC) hf).2.2] at hne
  let g : I → Sph := fun u => f (C.run u)
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.1 (hf.comp (N17_2Window.continuous_run C).continuousOn (run_half hC))
  have he : IsClosedEmbedding g := hg.isClosedEmbedding fun u v h => Subtype.ext (hi u.2 v.2 h)
  have hh : ∀ r : Icc x y, ∃ u : I, g u = realPt r := fun r => by
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := hne r r.2
    exact ⟨⟨u, hu⟩, h⟩
  choose h hh using hh
  have ch : Continuous h := he.isInducing.continuous_iff.2 (by
    rw [show g ∘ h = fun r : Icc x y => realPt r from funext hh]
    exact ChartChoice.continuous_realPt.comp continuous_subtype_val)
  have hr : ∀ r : Icc x y, C.run (h r) ∉ half := fun r hr => N7_3Fin.realPt_not_half r (hh r ▸ hm hr)
  have hc : IsPreconnected (range fun r : Icc x y => (h r : ℝ)) := by
    have : PreconnectedSpace (Icc x y) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    exact isPreconnected_range (continuous_subtype_val.comp ch)
  let a : Icc x y := ⟨x, le_rfl, hxy.le⟩
  let b : Icc x y := ⟨y, hxy.le, le_rfl⟩
  have hab : (h a : ℝ) ≠ h b := fun e => hxy.ne (N61_1.realPt_injective (by
    have e1 := (hh a).symm.trans ((congrArg g (Subtype.ext e)).trans (hh b)); exact e1))
  have key : ∀ s t : ℝ, s ∈ range (fun r : Icc x y => (h r : ℝ)) → t ∈ range (fun r : Icc x y => (h r : ℝ)) → s < t → False := fun s t hs ht hst => by
    have hsI : s ∈ I := by obtain ⟨r, rfl⟩ := hs; exact (h r).2
    have htI : t ∈ I := by obtain ⟨r, rfl⟩ := ht; exact (h r).2
    obtain ⟨u, hu, hH⟩ := hC.thin s t hsI.1 hst htI.2
    obtain ⟨r, e⟩ := hc.Icc_subset hs ht hu
    refine hr r ?_
    have e : (h r : ℝ) = u := e
    rw [e, ← N11_4Sqc.pt_pth hC.fin ⟨hsI.1.trans hu.1, hu.2.trans htI.2⟩]
    exact ⟨_, hH, rfl⟩
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact key _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h1
  · exact key _ _ ⟨b, rfl⟩ ⟨a, rfl⟩ h1

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {z : Pt} {N₀ : ℕ} {B₀ : ℝ} {σ : Curve}

/-- **The path after a stroke has no interval of the line near an end if the path before has none.** -/
theorem stroke_thin (T : N11_4Sch.Site Φ Dm) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (S : Stroke Φ z σ) {e : IGBlueprint.End} {d : ℝ}
    (ht : ThinAt e d (way z.u z.m)) : ThinAt e d (way z.u (z.m.join σ)) := by
  intro x y hxy hn
  obtain ⟨r, hr, h1⟩ := ht x y hxy hn
  rw [way_join h hi S, N7_3Fin.trace_join ((N11_4Ssn.way_finish h).trans ((N11_4Ssn.linked h hi).last.trans S.start.symm))]
  have ho : IsOpen {q : ℝ | realPt q ∉ (way z.u z.m).trace} := (N9_8.isClosed_trace _).isOpen_compl.preimage ChartChoice.continuous_realPt
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 ho r h1
  obtain ⟨x', y', h3, h4, h5⟩ : ∃ x' y', x' < y' ∧ Icc x' y' ⊆ Icc x y ∧ ∀ q ∈ Icc x' y', |q - r| < ε := by
    rcases hr.1.eq_or_lt with h6 | h6
    · refine ⟨r, min y (r + ε / 2), lt_min (h6 ▸ hxy) (by linarith), fun q hq => ⟨hr.1.trans hq.1, hq.2.trans (min_le_left _ _)⟩, fun q hq => ?_⟩
      rw [abs_of_nonneg (by linarith [hq.1])]
      linarith [hq.2.trans (min_le_right _ _)]
    · refine ⟨max x (r - ε / 2), r, max_lt h6 (by linarith), fun q hq => ⟨(le_max_left _ _).trans hq.1, hq.2.trans hr.2⟩, fun q hq => ?_⟩
      rw [abs_of_nonpos (by linarith [hq.2])]
      linarith [(le_max_right _ _).trans hq.1]
  obtain ⟨a, t, ha, h0, hl, e1⟩ := S.stage
  have hinj := h.good.2.1.1.2.2.1.injOn
  have hs := N11_4Sqc.simple_of_map ha h0 hl h.good.2.1.2 hinj (e1 ▸ S.simple)
  have hC := N11_4Sqc.nice_of_fine ha h0 hl hs
  have hm : MapsTo z.d.f half half := fun q hq => (N11_4Ssa.posed T.geo T.base₀ h).sub (mem_image_of_mem _ hq)
  obtain ⟨q, hq, h7⟩ := line_gap hC h.good.2.1.2 hm (run_inj hC h.good.2.1.2 hinj (e1 ▸ S.simple)) h3
  refine ⟨q, h4 hq, fun h8 => ?_⟩
  rcases h8 with h8 | h8
  · exact h2 (by rw [Metric.mem_ball, Real.dist_eq]; exact h5 q hq) h8
  · exact h7 (e1 ▸ h8)

end IGBlueprint.Lib.N11_4Shf
