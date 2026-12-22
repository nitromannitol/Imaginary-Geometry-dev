import IGBlueprint.Lib.N34_4MarkMeasurable
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N4_5ZT

/-!
The law of the chord of the second ray in a measurably read lens of the complement of the first ray,
and what it gives at almost every sample point: the chord is simple and has no real interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (fp rayA rayB)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The chord of the second ray has the law of the chordal curve with both weights `-k/2`. -/
theorem chord_law (k : ℝ) (P : Measure Ω) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hc : conicPair (fp k) P ![π/2,3*π/2] H γ)
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)))
    (l : Ray → Lens)
    (hl : ∀ᵐ a ∂P.map (rayA γ), (l a).based (fp k) (π/2) a ∧ (l a).scaled)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k l γ H Φ) :
    P.map (chordP k γ H Φ) = chordal k (Word.adjacent (-k/2) (-k/2)) := by
  classical
  have hk0 : 0 < k := hk.1
  obtain ⟨hchi, hper⟩ := flow_params k hk.1 hk.2
  have hr : (![π/2,3*π/2] : Fin 2 → ℝ) 1 < (Seed.flow k 0 0).r/chi k := by
    rw [hper, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    change 3*π/2 < 2*π
    linarith
  have h8 := h29_8 k 0 0 P ![π/2,3*π/2] γ hk (by linarith)
    (show 0 ≤ π/2 by positivity)
    (show π/2 < 3*π/2 by linarith [Real.pi_pos]) hr H hc
  obtain ⟨K, hG, hK⟩ := h8
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty (Ray × PlaneField) :=
    ⟨(triple k γ H (Classical.arbitrary Ω)).2⟩
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hG
  have hTm : AEMeasurable (triple k γ H) P := hG.1.prodMk hG.2.1
  have hAm : AEMeasurable (rayA γ) P := hG.1
  set α : Measure Ray := P.map (rayA γ) with hα
  have : IsProbabilityMeasure α := (Measure.isProbabilityMeasure_map_iff hAm).2 inferInstance
  have hT : P.map (triple k γ H) = α ⊗ₘ κ := hpair
  set w : Word := Word.adjacent (-k/2) (-k/2) with hw
  have hwl : w.legal := N15_5.legal_adjacent (by linarith [hk.2]) (by linarith [hk.2])
  set μ : Measure (Curve × HField) := paired k w with hμ
  have hRead : ∀ᵐ a ∂α, ∀ᵐ b ∂κ a, Φ (a, b) = lensRead k l (a, b) := by
    have h := hΦ.2
    rw [hT] at h
    exact Measure.ae_ae_of_ae_compProd h
  have hfib : ∀ᵐ a ∂α, (κ a).map (fun b => Φ (a, b)) = μ := by
    filter_upwards [hRead, hl, hκK, hK] with a h1 h2 h3 h4
    have h5 := h4.1 (l a) h2
    change HasLawOn (K a) (fun b : Ray × PlaneField =>
      ((l a).transit (Seed.flow k 0 0) (3*π/2) b.1, (l a).field (Seed.flow k 0 0) (3*π/2) b.2))
      (paired k (coneWord (Seed.flow k 0 0) ((3*π/2-π/2)*(Seed.flow k 0 0).σ))) at h5
    rw [coneWord_flow k hk0] at h5
    rw [h3] at h1 ⊢
    rw [hμ, ← h5.2]
    exact Measure.map_congr h1
  have hΦm : Measurable Φ := hΦ.1
  have hcm : AEMeasurable (chordP k γ H Φ) P :=
    (measurable_fst.comp hΦm).comp_aemeasurable hTm
  rw [← N4_5ZT.paired_fst hk0 hwl.1, ← hμ]
  refine Measure.ext fun S hS => ?_
  have hS1 : MeasurableSet {t : Ray × Ray × PlaneField | (Φ t).1 ∈ S} :=
    (measurable_fst.comp hΦm) hS
  have h1 : P.map (chordP k γ H Φ) S = (P.map (triple k γ H)) {t | (Φ t).1 ∈ S} := by
    rw [Measure.map_apply_of_aemeasurable hcm hS, Measure.map_apply_of_aemeasurable hTm hS1]
    rfl
  rw [h1, hT, Measure.compProd_apply hS1, Measure.map_apply measurable_fst hS]
  have h2 : ∀ᵐ a ∂α, κ a (Prod.mk a ⁻¹' {t : Ray × Ray × PlaneField | (Φ t).1 ∈ S}) =
      μ (Prod.fst ⁻¹' S) := by
    filter_upwards [hfib] with a ha
    rw [← ha]
    exact (Measure.map_apply (f := fun b => Φ (a, b)) (hΦm.comp measurable_prodMk_left)
      (measurable_fst hS)).symm
  rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]

/-- The chord is simple and has no real interval on the left, at almost every sample point. -/
theorem transit_free (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧ w-z ∈ f.physical) :
    ∀ᵐ x ∂P, let c := (markLens k (w-z) (rayA γ x)).transit (fp k) (3*π/2) (rayB γ x)
      c.Simple ∧ halfChord c ∧ noRealInterval c .left := by
  have h8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)) :=
    fun k α β P θ γ hk ha hl ho hr h hc => ((h29_8 k α β P θ γ hk ha hl ho hr).1 h hc).2
  obtain ⟨Φ, hΦ⟩ := mark_measurable k P z h L R H γ S h29_7 h29_8 w hw hm
  have hl : ∀ᵐ a ∂P.map (rayA γ), (markLens k (w-z) a).based (fp k) (π/2) a ∧
      (markLens k (w-z) a).scaled := by
    filter_upwards [hm] with a ha
    have h1 : (markLens k (w-z) a).based (fp k) (π/2) a ∧ (markLens k (w-z) a).scaled ∧
      w-z ∈ (markLens k (w-z) a).physical := Classical.epsilon_spec ha
    exact ⟨h1.1, h1.2.1⟩
  have hTm : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ S.hk S.hc h8
  have hcm : AEMeasurable (chordP k γ H Φ) P :=
    (measurable_fst.comp hΦ.1).comp_aemeasurable hTm
  have hwl : (Word.adjacent (-k/2) (-k/2)).legal :=
    N15_5.legal_adjacent (by linarith [S.hk.2]) (by linarith [S.hk.2])
  have hgood := N27_4.ae_noRealInterval_chordal S.hk hwl .left
  rw [← chord_law k P H γ S.hk S.hp S.hc h8 (markLens k (w-z)) hl Φ hΦ] at hgood
  filter_upwards [ae_of_ae_map hcm hgood, ae_of_ae_map hTm hΦ.2] with x h1 h2
  have h3 : chordP k γ H Φ x =
      (markLens k (w-z) (rayA γ x)).transit (fp k) (3*π/2) (rayB γ x) :=
    congrArg Prod.fst h2
  rw [h3] at h1
  exact h1

end IGBlueprint.Lib.N34_4
