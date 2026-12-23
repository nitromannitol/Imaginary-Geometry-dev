import IGBlueprint.Lib.N48_3FinKrd
import IGBlueprint.Lib.N48_2FinChr
import IGBlueprint.Lib.N21_2FinMod

/-!
# Node 48.3, `KernStep`: the characters of the field given the piece

`kern_char`: let the field in the chart of the piece have the law of the two new banks, given the piece. Then the characters of the field at
the tests in the exterior are, given the piece, Gaussian with the force mean of the critical pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_4Fin (Gf Lf Kf ext_eq mapOut canon hull argDeriv_eq measurableSet_hit measurableSet_ext measurable_Gf hitMeas Tr Tr_compact Tr_conn ext_sub)
open IGBlueprint.Lib.N29_8Fin (ext_open ball_sub)
open InteractingSLE.Restart (measurable_indicator_canonDerivLog)

/-! ### Measurability for a family of paths -/

section
variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → HalfPath} {G : Set Ω} {t : ℝ≥0} (hG : MeasurableSet G) (hv : ∀ ω ∈ G, (X ω).valid)
  (hm : ∀ s ≤ t, Measurable fun ω => (X ω).η s)
include hG hv hm

/-- Survival of a compact set. -/
theorem surv_meas {C : Set ℂ} (hC : IsCompact C) : MeasurableSet (G ∩ {ω | C ⊆ (X ω).exterior t}) := by
  have e : G ∩ {ω | C ⊆ (X ω).exterior t} = G ∩
      ⋃ F : {F : Finset (ℚ × ℚ × ℚ) // C ⊆ InteractingSLE.Coupling.ballsU F ∧ InteractingSLE.Coupling.ballsK F ⊆ H}, ⋂ b : F.1,
        ({_ω | ((b : ℚ × ℚ × ℚ).2.2 : ℝ) < 0} ∪
          ({ω | ω ∈ G ∧ ∃ s ∈ Icc 0 t, (X ω).η s ∈ closedBall (InteractingSLE.Coupling.ratCentre b) ((b : ℚ × ℚ × ℚ).2.2 : ℝ)}ᶜ ∩
          {ω | ω ∈ G ∧ InteractingSLE.Coupling.ratCentre b ∈ QuantumZipper.H \ Kf (X ω) t})) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]
    refine and_congr_right fun hω => ?_
    have ha := hv ω hω
    have hcl : IsClosed ((X ω).η '' Icc 0 t) := (N29_3.isCompact_image ha.1 t).isClosed
    rw [ext_eq ha]
    constructor
    · intro hs
      have hO : IsOpen (H \ Kf (X ω) t) := by have := ext_open ha t; rwa [ext_eq ha] at this
      obtain ⟨F, h1, h2⟩ := InteractingSLE.Coupling.exists_rationalBalls hC hO hs
      refine ⟨⟨F, h1, h2.trans sdiff_subset⟩, fun b => ?_⟩
      rcases lt_or_ge ((b : ℚ × ℚ × ℚ).2.2 : ℝ) 0 with hb | hb
      · exact Or.inl hb
      right
      have h3 : closedBall (InteractingSLE.Coupling.ratCentre b) ((b : ℚ × ℚ × ℚ).2.2 : ℝ) ⊆ H \ Kf (X ω) t :=
        fun z hz => h2 (mem_iUnion₂.2 ⟨b.1, b.2, hz⟩)
      exact ⟨fun ⟨_, s, hs, hb⟩ => (InteractingSLE.HalfPlaneSep.H_diff_fillH_subset_H_diff hcl (h3 hb)).2 ⟨s, hs, rfl⟩,
        hω, h3 (mem_closedBall_self hb)⟩
    · rintro ⟨⟨F, h1, h2⟩, h3⟩ z hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (h1 hz)
      have hr : 0 < (b.2.2 : ℝ) := (dist_nonneg).trans_lt (mem_ball.1 hzb)
      obtain ⟨h4, -, h5⟩ := (h3 ⟨b, hb⟩).resolve_left (not_lt.2 hr.le)
      exact ball_sub hcl (convex_closedBall _ _).isPreconnected (fun y hy => h2 (mem_iUnion₂.2 ⟨b, hb, hy⟩))
        (disjoint_left.2 fun y ⟨s, hs, e⟩ hy => h4 ⟨hω, s, hs, by rw [e]; exact hy⟩) (mem_closedBall_self hr.le) h5 (ball_subset_closedBall hzb)
  rw [e]
  refine hG.inter (.iUnion fun F => .iInter fun b => .union (.const _) (.inter ?_ (measurableSet_ext hG hv hm _)))
  exact (measurableSet_hit hG hv hm isClosed_closedBall).compl

/-- The chart and its turn are measurable where the point survives. -/
theorem chart_meas {E : Set Ω} [DecidablePred fun ω => ω ∈ E] (hE : MeasurableSet E) (hEG : E ⊆ G) {z : ℂ} (hz : ∀ ω ∈ E, z ∈ (X ω).exterior t) :
    (Measurable fun ω => if ω ∈ E then Gf (X ω) t z else z) ∧ Measurable fun ω => if ω ∈ E then (X ω).argDeriv t z else 0 := by
  constructor
  · have h3 : Measurable fun ω => if ω ∈ E then (if ω ∈ G ∧ z ∈ QuantumZipper.H \ Kf (X ω) t then Gf (X ω) t z else 0) else z :=
      Measurable.ite hE (measurable_Gf hG hv hm z) (measurable_const (a := z))
    convert h3 using 1
    funext ω
    show ite (ω ∈ E) _ _ = ite (ω ∈ E) _ _
    by_cases h : ω ∈ E
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨hEG h, by rw [← ext_eq (hv ω (hEG h))]; exact hz ω h⟩]
    · rw [ite_eq_right h, ite_eq_right h]
  · have h3 := measurable_indicator_canonDerivLog (hitMeas hG hv hm) (Tr_compact hv) (Tr_conn hv) z
    have h6 : Measurable fun ω => if ω ∈ E then (Complex.im ∘ _) ω else (0:ℝ) := Measurable.ite hE (Complex.measurable_im.comp h3) (measurable_const (a := (0:ℝ)))
    convert h6 using 1
    funext ω
    show ite (ω ∈ E) _ _ = ite (ω ∈ E) _ _
    by_cases h : ω ∈ E
    · rw [ite_eq_left h, ite_eq_left h]
      have h4 : Tr X G t ω = (X ω).η '' Icc 0 t := ite_eq_left (hEG h)
      have h5 := hz ω h
      rw [argDeriv_eq (hv ω (hEG h)) t h5]
      rw [ext_eq (hv ω (hEG h))] at h5
      show _ = Complex.im (indicator _ _ ω)
      rw [indicator_of_mem (by show z ∈ H \ InteractingSLE.fillH (Tr X G t ω); rw [h4]; exact h5), h4]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]

end

/-! ### The characters -/

theorem meas_cis_neg {V : Window} (φ : Test V) : Measurable fun T : Fld V => cis (-T φ) :=
  N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ).neg

/-- Conditional expectations agree on a known event on which the functions agree. -/
theorem cond_local {Ω : Type} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet[m] E)
    {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P) (h : ∀ᵐ x ∂P, x ∈ E → f x = g x) : ∀ᵐ x ∂P, x ∈ E → P[f | m] x = P[g | m] x := by
  have h1 : E.indicator f =ᵐ[P] E.indicator g := by
    filter_upwards [h] with x hx
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE, indicator_of_mem hxE, hx hxE]
    · rw [indicator_of_notMem hxE, indicator_of_notMem hxE]
  filter_upwards [condExp_indicator hf hE, condExp_indicator hg hE, condExp_congr_ae (m := m) h1] with x a b c hx
  rw [indicator_of_mem hx] at a b
  rw [← a, ← b, c]

theorem read_id {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} (Z : Ω → X) :
    @readSigma Ω Ω mΩ (readSigma P Z) P id = readSigma P Z := by
  refine le_antisymm (fun A hA => ?_) (fun A hA => ?_)
  · obtain ⟨h1, C, hC, h2⟩ := (@N22_1Fin.mem_readSigma _ _ mΩ (readSigma P Z) P id A).1 hA
    obtain ⟨h3, D, hD, h4⟩ := N22_1Fin.mem_readSigma.1 hC
    refine N22_1Fin.mem_readSigma.2 ⟨h1, D, hD, ?_⟩
    filter_upwards [h2, h4] with x a b
    exact a.trans b
  · exact (@N22_1Fin.mem_readSigma _ _ mΩ (readSigma P Z) P id A).2 ⟨(N22_1Fin.mem_readSigma.1 hA).1, A, hA, ae_of_all _ fun _ => Iff.rfl⟩

end IGBlueprint.Lib.N48_3Fin
