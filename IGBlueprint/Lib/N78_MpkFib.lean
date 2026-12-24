import IGBlueprint.Lib.N78_MpkCrv
import IGBlueprint.Lib.N78_MpkLaw
import IGBlueprint.Lib.N79_1CovKer
import IGBlueprint.S04Path

/-!
# Node 78.1, the Markov step: the ray of a pocket under the law of the field given the chord

`fibre`: under a law of the field for which the fields of the pockets of `c` are the independent Gaussian fields of node 4.5, the seed line stopped at `c`
is a measurable function of the field of the pocket of its start, and has the law `pocketRayLaw`.
`fibre_two`: the seed lines of two different pockets are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mpk

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N64_3Fin (Good ae_good stem_closed stem_open)

attribute [-instance] curveTopology

variable {q θ : ℝ} {w : Word} {c : Curve} {z : ℂ}

theorem half_start {b : Steps} {h : HField} (hk : flowing q) (hb : b.valid) (hz : z ∈ H) (hG : Good q θ b z h) : (halfPath q θ b z h).start = pt z := by
  obtain ⟨_, t⟩ := hG.tr hz
  obtain ⟨S, hS⟩ := t.path.ne
  obtain ⟨r, -, e⟩ := N57_2Fin.crv_prefix hk hb hz hG hS (t.trk S hS)
  rw [← start_head _ r, e]
  exact N43_2Fin.crv_start _

theorem half_finish {b : Steps} {h : HField} (hz : z ∈ H) (hG : Good q θ b z h) : (halfPath q θ b z h).finish ∈ frontier half := by
  obtain ⟨⟨hf, -⟩, x, hx, hl⟩ := hG
  rw [show (halfPath q θ b z h).finish = x from (N43_2Fin.closeStep z _ x hz hf hx hl).2.1]
  exact hx

theorem pocketMean_eq {p : Pocket} (hp : p.ofChord c) : pocketMean q w p = (pst hp w q).mean := by
  show _ = Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w q) ((N4_5J.changes_finite hp w).toFinset : Set ℝ))
  rw [(N4_5J.changes_finite hp w).coe_toFinset]
  rfl

theorem at_spec (h : ∃ 𝔭, pocketAt c z 𝔭) : (pocketOf c z).ofChord c ∧ pocketSeed c z ∈ H ∧ localCoord (pocketOf c z).chart (pocketSeed c z) = z := by
  have h1 : pocketAt c z (pocketOf c z) := Classical.epsilon_spec h
  obtain ⟨h2, u, hu, -, h3⟩ := h1
  have h4 : pocketSeed c z ∈ H ∧ localCoord (pocketOf c z).chart (pocketSeed c z) = z := Classical.epsilon_spec (p := fun u => u ∈ H ∧ localCoord (pocketOf c z).chart u = z) ⟨u, hu, h3⟩
  exact ⟨h2, h4⟩

/-- The seed line stopped at the chord is the image of the ray of the pocket field. -/
theorem pocket_curve (hk : flowing q) (hz : z ∈ H) {p : Pocket} (hp : p.ofChord c) {u : ℂ} (hu : u ∈ H) (huz : localCoord p.chart u = z) :
    ∀ᵐ g ∂(pst hp w q).law, ∀ h, g = p.inPocket q h → Good q θ (N7_1H.stepsOf q w) z h →
      (halfPath q θ (N7_1H.stepsOf q w) z h).through c.trace = (halfPath q θ (pst hp w q) u g).map p.chart := by
  have hU := hp.2.2.2.2.1.1.1.1
  have hf : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have him : p.chart '' half = onSphere p.dom := hU.2.2.1.image_eq
  have hdH : p.chart '' half ⊆ half := by
    rw [him]
    refine image_mono ?_
    obtain ⟨z₀, -, h2⟩ := hp.2.2.2.1
    rw [h2]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hv := pst_valid hp w q
  have h1 : p.chart (pt u) = pt z := by
    obtain ⟨x, -, hx⟩ := hdH ⟨pt u, ⟨u, hu, rfl⟩, rfl⟩
    rw [← hx, ← huz]
    show pt x = pt (value (p.chart (pt u)))
    rw [← hx]; rfl
  filter_upwards [N57_2Fin.loc_ray (θ := θ) (b₀ := N7_1H.stepsOf q w) hk hv (N7_1H.stepsOf_valid q w) hu hz hf (by rw [him]; exact hU) hdH hp.2.2.2.2.2.2.2.2.2.1 h1,
    ae_good (θ := θ) hk hv hu] with g h2 h3 h hg hG
  refine through_pocket hp (stem_closed hu h3) (stem_open hu h3) ?_ (half_finish hu h3) (stem_open hz hG) ?_ (h2 h hg hG)
  · rw [half_start hk hv hu h3]; exact ⟨u, hu, rfl⟩
  · rw [half_start hk (N7_1H.stepsOf_valid q w) hz hG]; exact ⟨z, hz, rfl⟩

theorem fibre (hk : flowing q) (hw : w.legal) (hz : z ∈ H) {μ : Measure HField} [IsProbabilityMeasure μ] (hP : PocketFields q w c μ)
    (hG : ∀ᵐ h ∂μ, Good q θ (N7_1H.stepsOf q w) z h) (hc : ∃ 𝔭, pocketAt c z 𝔭) :
    Measurable ((pocketOf c z).inPocket q) ∧ ∃ Y : HField → Curve, Measurable Y ∧
      (∀ᵐ h ∂μ, (seedCurve q w z θ h).through c.trace = Y ((pocketOf c z).inPocket q h)) ∧
        μ.map (fun h => Y ((pocketOf c z).inPocket q h)) = pocketRayLaw q w θ c z := by
  obtain ⟨hp, hu, huz⟩ := at_spec hc
  set p := pocketOf c z with hpd
  set u := pocketSeed c z with hud
  have hf : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  obtain ⟨hm, hl⟩ := N79_1Cov.law_pocket hp w (hP.1 p ⟨hp, Or.inr (Or.inl hw)⟩)
  have hv := pst_valid hp w q
  have hY := aem_image (θ := θ) hk hv hu hf
  have h1 := pocket_curve (w := w) (θ := θ) hk hz hp hu huz
  obtain ⟨Y, hYm, h2⟩ := hY
  have h5 := h2
  rw [← hl] at h1 h5
  refine ⟨hm, Y, hYm, ?_, ?_⟩
  · filter_upwards [ae_of_ae_map hm.aemeasurable h1, ae_of_ae_map hm.aemeasurable h5, hG] with h a1 a2 a3
    rw [seedCurve_eq hz, a1 h rfl a3]
    exact a2
  · have h3 : μ.map (fun h => Y (p.inPocket q h)) = (μ.map (p.inPocket q)).map Y := (Measure.map_map hYm hm).symm
    rw [h3, hl, ← Measure.map_congr h2, ← rayLaw_eq hk hv hu hf, ← pocketMean_eq hp]
    rfl

theorem fibre_two {z₁ z₂ : ℂ} {θ₁ θ₂ : ℝ} (hk : flowing q) (hw : w.legal) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hP : PocketFields q w c μ) (hG₁ : ∀ᵐ h ∂μ, Good q θ₁ (N7_1H.stepsOf q w) z₁ h) (hG₂ : ∀ᵐ h ∂μ, Good q θ₂ (N7_1H.stepsOf q w) z₂ h)
    (hc₁ : ∃ 𝔭, pocketAt c z₁ 𝔭) (hc₂ : ∃ 𝔭, pocketAt c z₂ 𝔭) (hne : (pocketOf c z₁).dom ≠ (pocketOf c z₂).dom) :
    ∃ Z : HField → Curve × Curve, Measurable Z ∧ (∀ᵐ h ∂μ, ((seedCurve q w z₁ θ₁ h).through c.trace, (seedCurve q w z₂ θ₂ h).through c.trace) = Z h) ∧
      μ.map Z = (pocketRayLaw q w θ₁ c z₁).prod (pocketRayLaw q w θ₂ c z₂) := by
  obtain ⟨m1, Y1, a1, b1, c1⟩ := fibre hk hw hz₁ hP hG₁ hc₁
  obtain ⟨m2, Y2, a2, b2, c2⟩ := fibre hk hw hz₂ hP hG₂ hc₂
  refine ⟨fun h => (Y1 ((pocketOf c z₁).inPocket q h), Y2 ((pocketOf c z₂).inPocket q h)), (a1.comp m1).prodMk (a2.comp m2), ?_, ?_⟩
  · filter_upwards [b1, b2] with h e1 e2
    rw [e1, e2]
  have h1 := hP.2 2 ![pocketOf c z₁, pocketOf c z₂] (fun i => by
      fin_cases i
      · exact ⟨(at_spec hc₁).1, Or.inr (Or.inl hw)⟩
      · exact ⟨(at_spec hc₂).1, Or.inr (Or.inl hw)⟩) (fun i j h => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl)
  have h2 : IndepFun ((pocketOf c z₁).inPocket q) ((pocketOf c z₂).inPocket q) μ := h1.indepFun (i := 0) (j := 1) (by decide)
  have h3 := h2.comp a1 a2
  rw [← c1, ← c2]
  exact (indepFun_iff_map_prod_eq_prod_map_map (a1.comp m1).aemeasurable (a2.comp m2).aemeasurable).1 h3

end IGBlueprint.Lib.N78_Mpk
