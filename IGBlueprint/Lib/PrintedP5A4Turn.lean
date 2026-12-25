import IGBlueprint.Lib.N30_4FinCutRd

/-!
# IG IV, Theorem 1.7: the stopped ray, with its turn number, read from the field near it

The curve of a stopped ray gives its record only up to whole turns. The number of turns is read from the field.
`read_other` of node 30.4 gives such a reading for one ray sample. Here the reading is chosen before the sample, so
that it is the same for every background: it is needed for every mean of the field in a small disk at once. The proof
is the one of `read_other` with the choices made first.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N27_3K8
  IGBlueprint.Lib.N30_4FinCut

/-- **The ray up to an exit is read from the field near it**, by one map for all ray samples. -/
theorem read_before {k : ℝ} (hk : flowing k) {z : ℂ} (θ : ℝ) {V O : Window} (h0 : (0 : ℂ) ∈ points V)
    (hc : IsConnected (points V)) (hV : IsCompact (closure (points V)))
    (hVO : ∀ w ∈ closure (points V), w + z ∈ points O) :
    ∃ T : Fld O → PlaneRay, Measurable T ∧
      (∀ f (l : ℤ), T (shift f (l * (N28_4Fin.sd k).r)) = (T f).addIndex l) ∧
      ∀ (b : Background) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (γ : Ω → Ray),
        b.fits (N28_4Fin.sd k) → RaySample b (N28_4Fin.sd k) P z θ h γ → O ≤ b.U →
        ∀ᵐ x ∂P, T (restrictField O (h x)) = Ray.stop (around b.U z) V (γ x) := by
  have hK := isCompact_shut (z := z) hV
  have hKO : shut z V ⊆ points O := by rintro _ ⟨w, hw, rfl⟩; exact hVO w hw
  obtain ⟨B, hB, hKB, hBO, hBc⟩ := exists_open_between_and_isCompact_closure hK O.isOpen hKO
  let O' : Window := ⟨B, hB⟩
  have hO'O : O' ≤ O := subset_closure.trans hBO
  have hin : insideCompactly V (around O' z) := ⟨hV, fun w hw => mem_around.2 (hKB ⟨w, hw, rfl⟩)⟩
  obtain ⟨G, hG, hGl, hGr⟩ := exists_turnread hk h0 hc hin
  refine ⟨fun f => G (moveField (around O' z) z (θ * (N28_4Fin.sd k).σ) (restrictField O' f)),
    hG.comp ((N28_2Fin.measurable_moveField N28_2Fin.around_maps).comp (N25_2.measurable_restrictField hO'O)),
    fun f l => ?_, ?_⟩
  · show G (moveField _ z _ (restrictField O' (shift f _))) = _
    rw [N29_12Fin.restrict_shift hO'O, N29_12Fin.move_shift N28_2Fin.around_maps, hGl]
  intro b Ω _ P h γ hb hs hO
  have hO'U : O' ≤ b.U := hO'O.trans hO
  have hOb : Ob b z V O' :=
    ⟨by show z ∈ B; simpa using hKB ⟨0, subset_closure h0, rfl⟩, h0, hc, hin, hBc, hBO.trans hO⟩
  filter_upwards [upper (N28_4Fin.good hk) hb hs hOb hGr] with x hx
  have e1 : ∀ g : Fld b.U, restrictField O' (restrictField O g) = restrictField O' g := fun g =>
    N28_2Fin.restrict_restrict hO'O hO g
  show G (moveField _ z _ (restrictField O' (restrictField O _))) = _
  rw [e1, ← seen_eq hO'U, ← hx]

end IGBlueprint.PrintedP5
