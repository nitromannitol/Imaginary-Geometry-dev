import IGBlueprint.Lib.N13_2FinSid
import IGBlueprint.Lib.N13_1FinRat
import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N3_2

/-!
# Node 13.2: the bare law under one-sided inclusions

`gap_or_all`: an embedding which is real off a compact interval on one side misses a real point or is onto.
`one_ac`: the image of the bare law under such an embedding is absolutely continuous with respect to it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb realPt_inj realPt_not_half closed_cases)
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem aff)
open IGBlueprint.Lib.N8_1Fin (mvW mvM)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem bare_ordered : Word.bare.ordered := by
  unfold Word.ordered
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> exact i.elim0

variable {s : Side} {F : SphereMap} {a b k : ℝ}

/-- If all real points are images, the embedding is onto. -/
theorem gap_or_all (hF : Emb F) (ha : 0 < a) (h0 : F (pt 0) = pt 0)
    (hr : ∀ y ∉ Gap s a b, ∃ y', F (realPt y) = realPt y') : (∃ j : ℝ, realPt j ∉ F '' closure half) ∨ F '' half = half := by
  by_cases hj : ∃ j : ℝ, realPt j ∉ F '' closure half
  · exact .inl hj
  right
  push Not at hj
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hre : ∀ j : ℝ, ∃ y : ℝ, F (realPt y) = realPt j := by
    intro j
    obtain ⟨p, hp, e⟩ := hj j
    rcases closed_cases hp with h | h | ⟨y, h⟩
    · have := hF.up h
      rw [e] at this
      exact (realPt_not_half j this).elim
    · rw [h, hF.inf] at e
      exact absurd e.symm (OnePoint.coe_ne_infty _)
    · exact ⟨y, by rw [← h, e]⟩
  -- no boundary point goes inside
  have hb : ∀ y : ℝ, F (realPt y) ∉ half := by
    intro y₀ hy₀
    have hcl : ∀ I : Set ℝ, IsClosed I → IsClosed {j : ℝ | ∃ y ∈ I, F (realPt y) = realPt j} := by
      intro I hI
      have h1 : IsClosed (insert pole (realPt '' I)) := by
        have h2 : insert pole (realPt '' I) = insert pole (pt '' ((fun x : ℝ => (x : ℂ)) '' I)) := by
          rw [image_image]; rfl
        rw [h2]
        have h3 : IsClosed ((fun x : ℝ => (x : ℂ)) '' I) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hI
        have h4 : (insert pole (pt '' ((fun x : ℝ => (x : ℂ)) '' I)))ᶜ = pt '' ((fun x : ℝ => (x : ℂ)) '' I)ᶜ := by
          ext p
          induction p using OnePoint.rec with
          | infty =>
            refine ⟨fun h => (h (.inl rfl)).elim, ?_⟩
            rintro ⟨z, -, e⟩
            exact absurd e (OnePoint.coe_ne_infty _)
          | coe z =>
            constructor
            · intro h
              exact ⟨z, fun hz => h (.inr ⟨z, hz, rfl⟩), rfl⟩
            · rintro ⟨w, hw, e⟩ (h | ⟨v, hv, e'⟩)
              · exact absurd h (OnePoint.coe_ne_infty _)
              · have : v = w := OnePoint.coe_injective (e'.trans e.symm)
                exact hw (this ▸ hv)
        rw [← isOpen_compl_iff, h4]
        exact OnePoint.isOpenMap_coe _ h3.isOpen_compl
      have hs : insert pole (realPt '' I) ⊆ closure half := by
        rintro _ (rfl | ⟨x, -, rfl⟩)
        · exact pole_mem
        · exact realPt_mem x
      have h5 := (h1.isCompact.image_of_continuousOn (hF.cont.mono hs)).isClosed
      have h6 : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
      have h7 := h5.preimage h6
      convert h7 using 1
      ext j
      constructor
      · rintro ⟨y, hy, e⟩
        exact ⟨_, .inr ⟨y, hy, rfl⟩, e⟩
      · rintro ⟨_, (rfl | ⟨y, hy, rfl⟩), e⟩
        · rw [hF.inf] at e
          exact absurd e.symm (OnePoint.coe_ne_infty _)
        · exact ⟨y, hy, e⟩
    have hy : ∀ j y : ℝ, F (realPt y) = realPt j → y ≠ y₀ := by
      rintro j y e rfl
      rw [e] at hy₀
      exact realPt_not_half j hy₀
    set σ := s.opp.sign with hσ
    have hσ1 : σ * σ = 1 := by rw [hσ]; cases s <;> simp [Side.opp, Side.sign]
    have hg : y₀ ∈ Gap s a b := by
      by_contra h
      obtain ⟨y', e⟩ := hr y₀ h
      rw [e] at hy₀
      exact realPt_not_half _ hy₀
    have hg0 : 0 < σ * y₀ := ha.trans_le hg.1
    have hcσ : Continuous fun y : ℝ => σ * y := continuous_const.mul continuous_id
    have c1 := hcl {y | σ * y ≤ σ * y₀} (isClosed_le hcσ continuous_const)
    have c2 := hcl {y | σ * y₀ ≤ σ * y} (isClosed_le continuous_const hcσ)
    have hdis : ∀ j : ℝ, ¬ ((∃ y ∈ {y | σ * y ≤ σ * y₀}, F (realPt y) = realPt j) ∧
        ∃ y ∈ {y | σ * y₀ ≤ σ * y}, F (realPt y) = realPt j) := by
      rintro j ⟨⟨y, h1, e1⟩, y', h2, e2⟩
      have h3 := realPt_inj (hF.inj (realPt_mem y) (realPt_mem y') (e1.trans e2.symm))
      subst h3
      have h4 : σ * y = σ * y₀ := le_antisymm h1 h2
      have h5 : σ * (σ * y) = σ * (σ * y₀) := by rw [h4]
      rw [← mul_assoc, ← mul_assoc, hσ1, one_mul, one_mul] at h5
      exact hy j y e1 h5
    have hcov : (univ : Set ℝ) ⊆ {j : ℝ | ∃ y ∈ {y | σ * y ≤ σ * y₀}, F (realPt y) = realPt j} ∪
        {j : ℝ | ∃ y ∈ {y | σ * y₀ ≤ σ * y}, F (realPt y) = realPt j} := by
      intro j _
      obtain ⟨y, e⟩ := hre j
      rcases le_total (σ * y) (σ * y₀) with h | h
      · exact .inl ⟨y, h, e⟩
      · exact .inr ⟨y, h, e⟩
    have m1 : (0 : ℝ) ∈ {j : ℝ | ∃ y ∈ {y | σ * y ≤ σ * y₀}, F (realPt y) = realPt j} :=
      ⟨0, by show σ * 0 ≤ σ * y₀; rw [mul_zero]; exact hg0.le, h0⟩
    obtain ⟨j, hj'⟩ := hr (σ * (b + 1)) (by
      intro h
      have := h.2
      rw [← hσ, ← mul_assoc, hσ1] at this
      linarith)
    have m2 : j ∈ {j : ℝ | ∃ y ∈ {y | σ * y₀ ≤ σ * y}, F (realPt y) = realPt j} :=
      ⟨_, by
        show σ * y₀ ≤ σ * (σ * (b + 1))
        rw [← mul_assoc, hσ1]
        have := hg.2
        rw [← hσ] at this
        linarith, hj'⟩
    obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ c1 c2 hcov ⟨0, trivial, m1⟩
      ⟨j, trivial, m2⟩
    exact hdis x hx
  -- the image is open and closed in the half-plane
  refine subset_antisymm hF.up.image_subset ?_
  have ho : IsOpen (F '' half) := (Fine.of_emb hF h0).cht.1.1.2.1.1
  have hc := (hK.image_of_continuousOn hF.cont).isClosed
  have hI : pt Complex.I ∈ half := ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
  refine N1_2.isRegion_half.2.isPreconnected.subset_of_closure_inter_subset ho
    ⟨_, hF.up hI, ⟨_, hI, rfl⟩⟩ ?_
  rintro w ⟨hw, hwh⟩
  obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono subset_closure) hc hw
  rcases closed_cases hz with h | h | ⟨y, h⟩
  · exact ⟨z, h, rfl⟩
  · rw [h, hF.inf] at hwh
    exact (N17_2Comp.pole_not_mem_half hwh).elim
  · exact (hb y (h ▸ hwh)).elim

theorem cum_bare (s : Side) (r : ℝ) : Word.bare.cum s r = 0 := by
  rw [N61_1.cum_eq]; cases s <;> rfl

/-- **The bare law under a one-sided inclusion.** -/
theorem one_ac (hk : ordinary k) (hF : Emb F) (ha : 0 < a) (hab : a < b) (h0 : F (pt 0) = pt 0)
    (hr : ∀ y ∉ Gap s a b, ∃ y', F (realPt y) = realPt y') :
    (chordal k .bare).map (fun c => c.map F) ≪ chordal k .bare := by
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  rcases gap_or_all hF ha h0 hr with hj | hall
  · obtain ⟨T, hT⟩ := Inc.of_emb hF ha hab h0 hr hj
    have e : mvW T .bare = .bare := rfl
    have := stage_side hk hT N1_3.bare_ready (fun r _ => by rw [cum_bare]; exact hav)
      (fun r _ => by rw [e, cum_bare]; exact hav)
    rwa [e] at this
  · have h1 := (Fine.of_emb hF h0).cht
    rw [hall, h0, hF.inf] at h1
    have fid : Fine (id : SphereMap) := Fine.of_emb Emb.id rfl
    obtain ⟨α, hα, he⟩ := fid.unique (f := F) (by simpa using h1)
    have h2 := chart_scale hk.1 (w := .bare) bare_ordered hα (f := id) (g := F) fid.cont he
    have h3 : N61_1.wdil α⁻¹ .bare = .bare := rfl
    rw [h3] at h2
    unfold inChart at h2
    rw [h2]
    have h4 : (chordal k .bare).map (fun c : Curve => c.map id) = chordal k .bare := by
      conv_rhs => rw [← Measure.map_id (μ := chordal k .bare)]
      refine Measure.map_congr ?_
      exact ae_of_all _ fun c => N61_1.map_id_curve c
    rw [h4]

end IGBlueprint.Lib.N13_2Fin
