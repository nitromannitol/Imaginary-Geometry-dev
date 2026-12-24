import IGBlueprint.Lib.N78_MziFib

/-!
# Node 78.1, `cx_cond`: where the ray of a pocket ends

`end_wall`, `end_bank`: a boundary point of the half plane whose image is off the boundary line is a point of the wall; one whose image is in the open half plane is a point of
the bank. **`endStep`**: the stopped line of the field ends at the image of the end of the ray of the pocket.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N78_Mof (Cnd stp)
open IGBlueprint.Lib.N78_Msm (AeGiven imR)
open IGBlueprint.Lib.N78_Mzi (wallRay wall_law ae_wall)

attribute [-instance] curveTopology

variable {X : Curve} {𝔭 : Pocket} {z : ℂ} {q : Sph}

/-- The two ends of the wall are on the boundary. -/
theorem ends_front (hof : 𝔭.ofChord X) : 𝔭.chart (pt 0) ∉ half ∧ 𝔭.chart pole ∉ half := by
  have hc : ContinuousOn 𝔭.chart (closure half) := hof.2.2.2.2.1.1.1.2
  have hop : IsOpen half := N17_2Far.isOpen_half
  have hcl : ∀ y : ℝ, realPt y ∈ closure half := fun y => N9_8.realPt_mem_closure_half y
  have hoff : ∀ y ∈ 𝔭.side.ray, 𝔭.chart (realPt y) ∉ half := fun y hy hin => by
    obtain ⟨x, -, e⟩ := hof.2.2.2.2.2.1 ⟨realPt y, ⟨y, hy, rfl⟩, rfl⟩
    rw [← e] at hin
    obtain ⟨v, hv, h2⟩ := hin
    have h3 : 0 < v.im := hv
    rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  have key : ∀ (s : ℕ → ℝ) (a : Sph), a ∈ closure half → (∀ n, s n ∈ 𝔭.side.ray) → Tendsto (fun n => realPt (s n)) atTop (𝓝 a) → 𝔭.chart a ∉ half := by
    intro s a ha hs hl hin
    have h1 : Tendsto (fun n => 𝔭.chart (realPt (s n))) atTop (𝓝 (𝔭.chart a)) :=
      (hc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => hcl _⟩)
    obtain ⟨n, hn⟩ := (h1.eventually (hop.mem_nhds hin)).exists
    exact hoff _ (hs n) hn
  have hsg : 𝔭.side.sign * 𝔭.side.sign = 1 := by cases 𝔭.side <;> simp [Side.sign]
  constructor
  · refine key (fun n => 𝔭.side.sign * (1 / ((n : ℝ) + 1))) _ (hcl 0) (fun n => ?_) ?_
    · show 0 < 𝔭.side.sign * _
      rw [← mul_assoc, hsg, one_mul]; positivity
    · have h1 : Tendsto (fun n : ℕ => 𝔭.side.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 𝔭.side.sign
      have h2 : Tendsto (fun n : ℕ => ((𝔭.side.sign * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp h1
      exact (OnePoint.continuous_coe.tendsto _).comp (by rwa [Complex.ofReal_zero] at h2)
  · refine key (fun n => 𝔭.side.sign * ((n : ℝ) + 1)) _ N4_5.pole_mem_closure_half (fun n => ?_) ?_
    · show 0 < 𝔭.side.sign * _
      rw [← mul_assoc, hsg, one_mul]; positivity
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm]
      refine tendsto_norm_atTop_iff_cobounded.1 ?_
      have h3 : ∀ n : ℕ, ‖((𝔭.side.sign * ((n : ℝ) + 1) : ℝ) : ℂ)‖ = (n : ℝ) + 1 := fun n => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ) + 1)]
        cases 𝔭.side <;> simp [Side.sign]
      simp only [h3]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- A boundary point is `0`, the pole, or on one of the two rays. -/
theorem split (hq : q ∈ frontier half) : q = pt 0 ∨ q = pole ∨ (∃ y ∈ 𝔭.side.ray, q = realPt y) ∨ ∃ y ∈ 𝔭.side.opp.ray, q = realPt y := by
  rcases N17_2Far.frontier_half_cases hq with h | ⟨y, h⟩
  · exact .inr (.inl h)
  have e : ∀ s : Side, y ∈ s.ray ↔ 0 < s.sign * y := fun s => Iff.rfl
  rcases lt_trichotomy y 0 with h1 | h1 | h1
  · refine .inr (.inr ?_)
    cases h2 : 𝔭.side
    · exact .inl ⟨y, (e _).2 (by simp [Side.sign]; exact h1), h⟩
    · exact .inr ⟨y, (e _).2 (by simp [Side.sign, Side.opp]; exact h1), h⟩
  · left; rw [h, h1, Complex.ofReal_zero]
  · refine .inr (.inr ?_)
    cases h2 : 𝔭.side
    · exact .inr ⟨y, (e _).2 (by simp [Side.sign, Side.opp]; exact h1), h⟩
    · exact .inl ⟨y, (e _).2 (by simp [Side.sign]; exact h1), h⟩

theorem end_wall (hof : 𝔭.ofChord X) (hq : q ∈ frontier half) (h : 𝔭.chart q ∉ X.trace) : ∃ y ∈ 𝔭.side.ray, q = realPt y := by
  have h0 := hof.1
  have h1 := hof.2.1
  have h2 := hof.2.2.1
  rcases split (𝔭 := 𝔭) hq with e | e | e | ⟨y, hy, e⟩
  · exact absurd ⟨𝔭.first, ⟨h0, by linarith⟩, by rw [e, hof.2.2.2.2.1.1.2.1]⟩ h
  · exact absurd ⟨𝔭.last, ⟨by linarith, h2⟩, by rw [e, hof.2.2.2.2.1.1.2.2]⟩ h
  · exact e
  · have h3 : 𝔭.chart q ∈ (𝔭.arc X).openTrace := by rw [← hof.2.2.2.2.2.2.2.1, e]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have h4 : 𝔭.chart q ∈ X.run '' Icc 𝔭.first 𝔭.last := by
      rw [← N60_4Fin.part_tr X h0 h1.le h2]
      exact image_mono Ioo_subset_Icc_self h3
    obtain ⟨t, ht, e4⟩ := h4
    exact absurd ⟨t, ⟨h0.trans ht.1, ht.2.trans h2⟩, e4⟩ h

theorem end_bank (hof : 𝔭.ofChord X) (hq : q ∈ frontier half) (h : 𝔭.chart q ∈ half) : ∃ y ∈ 𝔭.side.opp.ray, q = realPt y := by
  obtain ⟨h1, h2⟩ := ends_front hof
  rcases split (𝔭 := 𝔭) hq with e | e | ⟨y, hy, e⟩ | e
  · exact absurd (e ▸ h) h1
  · exact absurd (e ▸ h) h2
  · obtain ⟨x, -, e⟩ := hof.2.2.2.2.2.1 ⟨q, ⟨y, hy, e.symm⟩, rfl⟩
    rw [← e] at h
    obtain ⟨v, hv, h2⟩ := h
    have h3 : 0 < v.im := hv
    rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
    exact absurd h3 (lt_irrefl _)
  · exact e

/-- The end of the ray of the pocket and the end of the stopped line. -/
def EndStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n c' : Bool) (θ : ℝ), rayAngle p (flag j n) c' = rayAngle p (flag j n) (!j) + θ → ∀ z : ℂ, z ∈ H → AeGiven p j fun X h =>
    ∀ hc : (pocketOf X z).ofChord X, Cnd n X z →
      ∃ q ∈ frontier half, (stp p.q (movingWord p j) θ z h).finish = (pocketOf X z).chart q ∧
        ∀ y : ℝ, q = realPt y ↔ Ray.lands hWin (pocketSeed X z) (wallRay p.q θ (movingWord p j) X z hc h) (realPt y)

theorem endStep : EndStep := by
  intro p hp j n c' θ hθ z hz κ hκ hν hc
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  have h4 := (N78_Mpk.seed_good hk (movingWord p j) hz θ).1
  rw [hν] at h4
  filter_upwards [hc, Measure.ae_ae_of_ae_comp h4] with X a1 a2
  by_cases hof : (pocketOf X z).ofChord X
  swap
  · exact ae_of_all _ fun h h1 => absurd h1 hof
  by_cases hC : Cnd n X z
  swap
  · exact ae_of_all _ fun h _ h1 => absurd h1 hC
  obtain ⟨-, hu, huz⟩ := N78_Mpk.at_spec hC.1
  obtain ⟨-, -, -, b4⟩ := wall_law hp hθ hz a1.2 a2 hC hof
  filter_upwards [a1.1, b4, ae_wall (θ := θ) hk hw hof hu hz huz a1.2] with h c1 c2 c3 _ _
  obtain ⟨d1, ⟨q, d2⟩, -⟩ := c3
  have hcl : (Ray.limitPath hWin (pocketSeed X z) (wallRay p.q θ (movingWord p j) X z hof h)).trace ⊆ closure half := fun x hx => by
    rcases (d2.trace x).1 hx with e | e | ⟨s, hs, e⟩
    · rw [e]; exact frontier_subset_closure d2.front
    · rw [e]; exact subset_closure ⟨_, hu, rfl⟩
    · rw [e]; exact subset_closure ⟨_, (N43_2Fin.path_of_fine d2.fine).maps hs, rfl⟩
  refine ⟨q, d2.front, ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · unfold stp
    rw [c1, ← c2]
    show ((Ray.limitPath hWin (pocketSeed X z) (wallRay p.q θ (movingWord p j) X z hof h)).map (pocketOf X z).chart).finish = _
    rw [N15_4Fin.finish_map_on hof.2.2.2.2.1.1.1.2 hcl]
    exact congrArg _ d2.finish
  · rw [← hy]
    exact N25_6Fin.lands_of_tendsto d2.lim
  · have hfr : realPt y ∈ frontier half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y
    exact d2.finish.symm.trans (N43_2Fin.closeStep (pocketSeed X z) _ (realPt y) hu d1.fine hfr hy).2.1

end IGBlueprint.Lib.N78_Mzp
