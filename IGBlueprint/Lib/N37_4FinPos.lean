import IGBlueprint.Lib.N37_4FinOrd
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N24_2FinPath

/-!
# Node 37.4: the law of the part in a face, and every face is visited with positive probability

`Fibre.law`: given a visit, the part in the face and the field there have the law of `(G C h, h)`, where `h` is the field in the face with
its full law. `Fibre.pos`: each face is visited with positive probability, by induction on the number of earlier faces with holes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-! ### Responses form a standard Borel space -/

/-- A response is a sequence of curves with one bit. -/
def respEquiv : Response ≃ᵐ OpenPath × Bool where
  toFun f := (f.pieces, f.closed)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_iff_comap_le.2 le_rfl
  measurable_invFun := measurable_iff_comap_le.2 (by
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.1 (measurable_id : Measurable (id : OpenPath × Bool → OpenPath × Bool)))

instance : StandardBorelSpace Response := N8_1Fin.standardBorel_equiv respEquiv

instance (C : Window) : StandardBorelSpace (Fld C) := LQGMetric.standardBorelSpace_distOn C

theorem measurable_closed : Measurable fun r : Response => r.closed := measurable_snd.comp respEquiv.measurable

theorem measurable_pieces : Measurable fun r : Response => r.pieces := measurable_fst.comp respEquiv.measurable

namespace Fibre

variable {p : Seed} {U : Window} {a : Ray} {D₀ : Window → SlitFace} {J : Measure (MaxPair U)}
  {G : (C : Window) → Fld C → Response} (F : Fibre p U a D₀ J G)
include F

/-- The part and the field, read from the field. -/
theorem ae_seen {C : Window} (hC : Face U a C) : ∀ᵐ y ∂ProbabilityTheory.cond J {y | Enters U y.1 C},
    Enters U y.1 C ∧ seenIn C y = (G C (restrictField C y.2), restrictField C y.2) := by
  have h1 : ∀ᵐ y ∂J.restrict {y | Enters U y.1 C}, Enters U y.1 C ∧ seenIn C y = (G C (restrictField C y.2), restrictField C y.2) := by
    filter_upwards [ae_restrict_mem₀ (F.meas C hC), ae_restrict_of_ae (F.read C hC)] with y h1 h2
    exact ⟨h1, Prod.ext (h2 h1) rfl⟩
  exact Measure.ae_smul_measure h1 _

/-- **The law of the part and of the field, given a visit.** -/
theorem law (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) {C : Window} (hC : Face U a C)
    (h0 : J {y | Enters U y.1 C} ≠ 0) :
    arrival C J = J.map fun y => (G C (restrictField C y.2), restrictField C y.2) := by
  have := F.prob
  have hX : Measurable fun y : MaxPair U => restrictField C y.2 := (hr C hC).comp measurable_snd
  have hg : Measurable fun k : Fld C => (G C k, k) := (F.readG C hC).prodMk measurable_id
  have hm : Measurable fun y : MaxPair U => (G C (restrictField C y.2), restrictField C y.2) := hg.comp hX
  unfold arrival
  rw [Measure.map_congr ((F.ae_seen hC).mono fun y hy => hy.2)]
  refine Measure.ext fun S hS => ?_
  have h1 := F.indep_enters hr hC (hg hS)
  have hT : MeasurableSet {y : MaxPair U | restrictField C y.2 ∈ (fun k : Fld C => (G C k, k)) ⁻¹' S} := hX (hg hS)
  rw [Measure.map_apply hm hS, Measure.map_apply hm hS]
  show ProbabilityTheory.cond J _ {y : MaxPair U | restrictField C y.2 ∈ (fun k : Fld C => (G C k, k)) ⁻¹' S} =
    J {y : MaxPair U | restrictField C y.2 ∈ (fun k : Fld C => (G C k, k)) ⁻¹' S}
  unfold ProbabilityTheory.cond
  rw [Measure.smul_apply, Measure.restrict_apply hT, inter_comm, h1, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-- **Almost sure properties of the part, given a visit.** -/
theorem ae_arrival (hstd : StdAe J) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) {C : Window}
    (hC : Face U a C) {Q : Reply C → Prop} (hQ : ∀ᵐ y ∂J, Enters U y.1 C → Q (seenIn C y)) : ∀ᵐ z ∂arrival C J, Q z := by
  have := F.prob
  have hX : Measurable fun y : MaxPair U => restrictField C y.2 := (hr C hC).comp measurable_snd
  have hm : Measurable fun y : MaxPair U => (G C (restrictField C y.2), restrictField C y.2) :=
    ((F.readG C hC).comp hX).prodMk hX
  have hac : ProbabilityTheory.cond J {y : MaxPair U | Enters U y.1 C} ≪ J := ProbabilityTheory.cond_absolutelyContinuous
  have hs : StdAe (ProbabilityTheory.cond J {y : MaxPair U | Enters U y.1 C}) := by
    obtain ⟨S, i1, i2, c, d, h1, h2, h3⟩ := hstd
    exact ⟨S, i1, i2, c, d, h1, h2, hac.ae_le h3⟩
  unfold arrival
  rw [Measure.map_congr ((F.ae_seen hC).mono fun y hy => hy.2)]
  refine ae_map_of_ae' hm hs (N24_2Fin.stdAe_std _) ?_
  filter_upwards [F.ae_seen hC, hac.ae_le hQ] with y h1 h2
  rw [← h1.2]; exact h2 h1.1

/-- **Each face is visited with positive probability.** -/
theorem pos (hseal : ∀ C, Face U a C → ¬ insideCompactly C U → (D₀ C).closes ≠ none → J {y | Enters U y.1 C} ≠ 0 →
      J {y | Enters U y.1 C ∧ Leaves U y.1 C} ≠ 0)
    (hcross : ∀ᵐ y ∂J, ∀ C, Face U a C → insideCompactly C U → Enters U y.1 C → Leaves U y.1 C)
    (hhole : ∀ C, Face U a C → {V | Face U a V ∧ (D₀ V).inOrder (D₀ C) ∧ ¬ insideCompactly V U}.Finite)
    {C : Window} (hC : Face U a C) : J {y | Enters U y.1 C} ≠ 0 := by
  have := F.prob
  suffices H : ∀ n : ℕ, ∀ C, Face U a C → {V | Face U a V ∧ (D₀ V).inOrder (D₀ C) ∧ ¬ insideCompactly V U}.ncard = n →
      J {y | Enters U y.1 C} ≠ 0 from H _ C hC rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hC hn
  set S := {V | Face U a V ∧ (D₀ V).inOrder (D₀ C) ∧ ¬ insideCompactly V U} with hS
  by_cases hne : S.Nonempty
  · obtain ⟨V, hV, hlast⟩ := exists_last F.dec (hhole C hC) hne fun W hW => hW.1
    have hsub : {W | Face U a W ∧ (D₀ W).inOrder (D₀ V) ∧ ¬ insideCompactly W U} ⊂ S := by
      refine ⟨fun W hW => ⟨hW.1, ord_trans F.dec hV.1 hW.2.1 hV.2.1, hW.2.2⟩, fun h => ?_⟩
      exact ord_irrefl F.dec hV.1 (h hV).2.1
    have h1 := ih _ (hn ▸ Set.ncard_lt_ncard hsub (hhole C hC)) V hV.1 rfl
    have hcl : (D₀ V).closes ≠ none := by
      obtain ⟨s, t, h2, -⟩ := hV.2.1
      rw [h2]; exact Option.some_ne_none _
    have h2 := hseal V hV.1 hV.2.2 hcl h1
    intro h0
    refine h2 (measure_mono_null_ae ?_ h0)
    filter_upwards [F.passes, hcross] with y h3 h4 h5
    by_contra h6
    obtain ⟨W, hW, hWC, h7, h8⟩ := h3.stuck C hC h6
    by_cases h9 : insideCompactly W U
    · exact h8 (h4 W hW h9 h7)
    · by_cases h10 : W = V
      · exact h8 (h10 ▸ h5.2)
      · exact h8 (h3.before V W hV.1 hW (hlast W ⟨hW, hWC, h9⟩ h10) h5.1).2
  · have h1 : ∀ᵐ y ∂J, Enters U y.1 C := by
      filter_upwards [F.passes, hcross] with y h3 h4
      by_contra h6
      obtain ⟨W, hW, hWC, h7, h8⟩ := h3.stuck C hC h6
      by_cases h9 : insideCompactly W U
      · exact h8 (h4 W hW h9 h7)
      · exact hne ⟨W, hW, hWC, h9⟩
    have h2 : J {y | Enters U y.1 C} = 1 := by
      rw [← measure_univ (μ := J)]
      exact measure_congr (h1.mono fun y hy => propext ⟨fun _ => trivial, fun _ => hy⟩)
    rw [h2]; exact one_ne_zero

end Fibre

end IGBlueprint.Lib.N37_4Fin
