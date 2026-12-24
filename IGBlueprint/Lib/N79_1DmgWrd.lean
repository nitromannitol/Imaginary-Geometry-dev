import IGBlueprint.Lib.N79_1RulLevWrd
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N79_1RulRdgFin
import IGBlueprint.Lib.N27_4_PocketLaw
import IGBlueprint.Lib.N5_3GapLawMatch
import IGBlueprint.Lib.N5_3FinArms

/-!
# `ChordStep` of node 79.1: two words of one field

`same_mean`: if a field and the field shifted by a constant are free fields with harmonic means, the means differ by the constant. `same_word`: if the means are those
of two words with the same weights at 0, the constant is 0 and the words have the same graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Dmg

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {X : Ω → HField} {m m' : ℂ → ℝ} {K q : ℝ}

theorem apply_law [IsProbabilityMeasure κ] (hm : Harmonic H m) (h : HasLawOn κ X (gffLaw hWin m)) (φ : Test hWin) :
    κ.map (fun ω => X ω φ) = gaussianReal (∫ z, m z * φ z) (greenCov (points hWin) φ φ).toNNReal := by
  have hG := N25_2.gff_gffLaw N7_1F.hWin_adm (N79_1Rul.Rdg.locInt (W := hWin) hm)
  have h1 := N26_1Fin.gff_law hG φ
  simp only [id] at h1
  rw [← h1, ← h.2, AEMeasurable.map_map_of_aemeasurable (measurable_distOn_apply φ).aemeasurable h.1]
  rfl

/-- **The law of a free field determines its mean.** -/
theorem same_mean [IsProbabilityMeasure κ] (hm : Harmonic H m) (hm' : Harmonic H m') (h : HasLawOn κ X (gffLaw hWin m))
    (h' : HasLawOn κ (fun ω => shift (X ω) K) (gffLaw hWin m')) : EqOn m' (fun z => m z + K) H := by
  have l := N79_1Rul.Rdg.locInt (W := hWin) hm
  have l' := N79_1Rul.Rdg.locInt (W := hWin) hm'
  have hs : Harmonic H (fun z => m z + K) := hm.add fun z _ => InnerProductSpace.harmonicAt_const K
  have key : ∀ φ : Test hWin, ∫ z, m' z * φ z = ∫ z, (m z + K) * φ z := fun φ => by
    have e1 := apply_law hm h φ
    have e2 := apply_law hm' h' φ
    have e3 : (fun ω => shift (X ω) K φ) = (fun x => x + K * mass φ) ∘ fun ω => X ω φ := funext fun ω => N25_2Pin.shift_apply _ _ _
    have a1 : AEMeasurable (fun ω => X ω φ) κ := (measurable_distOn_apply φ).comp_aemeasurable h.1
    rw [e3, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) a1, e1, gaussianReal_map_add_const] at e2
    have e4 := (gaussianReal_ext_iff.1 e2).1
    have e6 : ∫ z, (m z + K) * φ z = (∫ z, m z * φ z) + K * mass φ := by
      have i1 : Integrable fun z => m z * φ z := N25_2.integrable_mul_test (W := hWin) (N79_1Rul.Rdg.cont_of (S := points hWin) hm) φ
      have i2 : Integrable fun z => K * φ z := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul K
      rw [mass, ← integral_const_mul, ← integral_add i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _)
    rw [e6]; exact e4.symm
  intro z hz
  have r1 := N26_2.hvalue_eq (T := regular hWin m') hWin.isOpen subset_rfl hm' (fun φ _ => N25_2.regular_apply l' φ) hz
  have r2 := N26_2.hvalue_eq (T := regular hWin m') hWin.isOpen subset_rfl hs (fun φ _ => (N25_2.regular_apply l' φ).trans (key φ)) hz
  exact r1.symm.trans r2

/-- **Words with the same weights at 0**: the constant is 0, and the graphs are the same. -/
theorem same_word [IsProbabilityMeasure κ] (hq : 0 < q) {w w' : Word} (hw : w.ordered) (hw' : w'.ordered)
    (h0 : ∀ s, w'.cum s 0 = w.cum s 0) (h : HasLawOn κ X (w.field q)) (h' : HasLawOn κ (fun ω => shift (X ω) K) (w'.field q)) :
    K = 0 ∧ graphPath q w' = graphPath q w := by
  have s := N7_1F.mean_spec q w
  have s' := N7_1F.mean_spec q w'
  have e := same_mean s.1 s'.1 h h'
  have lim : ∀ x : ℝ, x ∉ w.marks → x ∉ w'.marks → w'.heights q x = w.heights q x + K := fun x h1 h2 => by
    have : NeBot (𝓝[H] (x : ℂ)) := N4_5X.nhdsWithin_QH_neBot x
    refine tendsto_nhds_unique (s'.2.2 x h2) (((s.2.2 x h1).add_const K).congr' ?_)
    exact eventually_mem_nhdsWithin.mono fun z hz => (e hz).symm
  have fin : (w.marks ∪ w'.marks).Finite := (N5_2Fin.finite_marks w).union (N5_2Fin.finite_marks w')
  have near : ∀ (s : Side) (r : ℝ), ∀ᶠ t in 𝓝[>] r, w'.heights q (s.sign * t) = w.heights q (s.sign * t) + K := fun s r => by
    filter_upwards [N79_1Rul.near_off fin.toFinset s r] with t ht
    rw [Set.Finite.mem_toFinset] at ht
    exact lim _ (fun h => ht (Or.inl h)) fun h => ht (Or.inr h)
  have hK : K = 0 := by
    obtain ⟨t, h1, h2, h3⟩ := ((near .right 0).and ((N79_1Rul.near_cum hw q .right le_rfl).and (N79_1Rul.near_cum hw' q .right le_rfl))).exists
    rw [h2, h3, h0] at h1
    linarith
  refine ⟨hK, ?_⟩
  have hc : ∀ s r, 0 ≤ r → w'.cum s r = w.cum s r := fun s r hr =>
    N79_1Rul.cum_eq hw hw' hq s hr ((near s r).mono fun t ht => by rw [ht, hK, add_zero])
  unfold graphPath
  congr 1
  funext G
  unfold FieldGraph
  rw [N27_4.paired_eq_of_cum hq hw' hw hc]

end IGBlueprint.Lib.N79_1Dmg
