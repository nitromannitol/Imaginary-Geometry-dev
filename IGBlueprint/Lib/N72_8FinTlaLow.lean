import IGBlueprint.Lib.N72_8FinTsnDefs
import IGBlueprint.Lib.N69_4FinSeeWor

/-!
# Node 72.8, `TurnLaw`: the word of the turned path

`low k d w` has the boundary heights of `w` lowered by `d`; the field `h - d` has the law of this word.
`sample_ae`: the sampled stage of a field with the law of a legal word is in `E`, and its path is the path of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tla

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin.Tsn IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N27_4Fin (paired_eq_of_cum)

variable {k d : ℝ} {w : Word}

theorem low_cum (s : Side) {r : ℝ} (hr : 0 ≤ r) : (low k d w).cum s r = w.cum s r - s.sign * (d / lam k) := by
  rw [N14_1.cum_list', N14_1.cum_list']
  cases s
  · show (List.map _ ((0, d / lam k) :: w.left)).sum = (List.map _ w.left).sum - -1 * (d / lam k)
    simp only [List.map_cons, List.sum_cons, abs_zero, hr, ite_true]; ring
  · show (List.map _ ((0, -(d / lam k)) :: w.right)).sum = (List.map _ w.right).sum - 1 * (d / lam k)
    simp only [List.map_cons, List.sum_cons, abs_zero, hr, ite_true]; ring

theorem low_diff (hk : flowing k) (hw : w.legal) (hv : (low k d w).legal) : DiffBy k d w (low k d w) := by
  have hl := lam_pos hk.1
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (Or.inl (by rw [h]; exact mem_insert _ _))
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using h⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using h⟩
  rw [N42_1Fin.heights_cum hw.1 hs fun h => hx (Or.inl h), N42_1Fin.heights_cum hv.1 hs fun h => hx (Or.inr h), low_cum s (abs_nonneg x)]
  have h3 : s.sign * s.sign = 1 := N7_3Fin.sign_sq s
  have h4 : lam k * (d / lam k) = d := by field_simp
  calc s.sign * lam k * (1 + w.cum s |x|) = s.sign * lam k * (1 + (w.cum s |x| - s.sign * (d / lam k))) +
        s.sign * s.sign * (lam k * (d / lam k)) := by ring
    _ = _ := by rw [h3, h4]; ring

/-- The lowered field has the lowered word. -/
theorem low_law (hk : flowing k) (hw : w.legal) (hv : (low k d w).legal) :
    HasLawOn (w.field k) (fun f => shift f (-d)) ((low k d w).field k) := by
  have h1 := N65_1Fin.tw_law hk .right d w
  have e : N65_1Fin.tf .right d = fun f : HField => shift f (-d) := by
    funext f; show shift f (-(1 * d)) = _; rw [one_mul]
  rw [e] at h1
  have hc : ∀ s r, 0 ≤ r → (N65_1Fin.tw k .right d w).cum s r = (low k d w).cum s r := by
    intro s r hr
    rw [N65_1Fin.tw_cum hk _ _ _ _ hr, low_cum s hr]
    show _ - 1 * s.sign * _ = _; ring
  have ho : (N65_1Fin.tw k .right d w).ordered := N65_1Fin.tw_ordered hw.1
  have h2 := N37_3.paired_snd hk.1 ho
  rw [paired_eq_of_cum ⟨hk.1, hk.2.le⟩ ⟨ho, fun s r hr => (hc s r hr).symm ▸ hv.2 s r hr⟩ hv hc, N37_3.paired_snd hk.1 hv.1] at h2
  exact ⟨(N25_2.measurable_add_fld _).aemeasurable, h1.trans h2.symm⟩

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The sampled stage in a form which is Borel in the word and the field. -/
def Smp (E : Set StS) (k : ℝ) : Set (Word × (Curve × HField)) :=
  {x | (x.1, (sampleStage (k, x.1, x.2.2), x.2.2)) ∈ E ∧ sampleStage (k, x.1, x.2.2) ∈ PathMeasurable.good ∧
    Curve.ofRaw (PathMeasurable.raw (sampleStage (k, x.1, x.2.2))) = x.2.1}

theorem smp_path {E : Set StS} {x : Word × (Curve × HField)} (h : x ∈ Smp E k) : (sampleStage (k, x.1, x.2.2)).path = x.2.1 :=
  (PathMeasurable.path_eq_raw h.2.1).trans h.2.2

theorem meas_stage (k : ℝ) : Measurable fun x : Word × (Curve × HField) => sampleStage (k, x.1, x.2.2) :=
  N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem measurableSet_smp {E : Set StS} (hE : MeasurableSet E) (k : ℝ) : MeasurableSet (Smp E k) := by
  have h := meas_stage k
  exact ((measurable_fst.prodMk (h.prodMk (measurable_snd.comp measurable_snd))) hE).inter
    ((h PathMeasurable.measurableSet_good).inter
      (measurableSet_eq_fun (PathMeasurable.measurable_path'.comp h) (measurable_fst.comp measurable_snd)))

theorem smp_paired (hk : ordinary k) {E : Set StS} (hE : FullS k E) {v : Word} (hv : v.legal) : ∀ᵐ x ∂paired k v, (v, x) ∈ Smp E k := by
  have hr := N5_2.ready_of_legal hv
  unfold paired
  refine (ae_map_iff (N37_3.aemeasurable_pathPair hk.1 hv.1) (measurable_prodMk_left (measurableSet_smp hE.1 k))).2 ?_
  filter_upwards [hE.2 v hr, N42_1Fin.sampler.2 k hk v hr, N37_3.ae_good2 hk.1 hv.1] with a h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · show (v, (sampleStage (k, v, a.2), a.2)) ∈ E
    rw [h2]; exact h1
  · show sampleStage (k, v, a.2) ∈ _
    rw [h2]; exact h3.1
  · show Curve.ofRaw (PathMeasurable.raw (sampleStage (k, v, a.2))) = a.1.path
    rw [h2]; exact (PathMeasurable.path_eq_raw h3.1).symm

/-- **The sample of a field with the law of a legal word.** -/
theorem sample_ae (hk : ordinary k) {E : Set StS} (hE : FullS k E) {v : Word} (hv : v.legal) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → HField} {X : Ω → Curve} (h : PathOf k v P F X) : ∀ᵐ ω ∂P, (v, (X ω, F ω)) ∈ Smp E k := by
  have h1 := smp_paired hk hE hv
  rw [← h.2] at h1
  exact ae_of_ae_map h.1 h1

end IGBlueprint.Lib.N72_8Fin.Tsn.Tla
