import IGBlueprint.Lib.N24_1Fin
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N1_3Bare

/-!
# Node 72.0, JoinStep: one reading for all words without marks near the start

If a word has no mark at distance less than `3R` from `0` (except `0` itself), the path in the half disk of radius `R` is read from the field in the half disk
of radius `2R` by one function `G`, the same for all such words (`one_open`), and the laws of these local fields have the same null sets (`loc_ac`).
`graph_with`: this function reads the opened radial path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N6_3Nest

/-- No mark near `0`. -/
def Clear (w : Word) (R : ℝ) : Prop := ∀ x ∈ w.marks, x ≠ 0 → 3 * R ≤ |x|

theorem clear_bare (R : ℝ) : Clear .bare R := by
  rintro x (h | ⟨i, _⟩ | ⟨i, _⟩) h0
  · exact absurd h h0
  · exact i.elim0
  · exact i.elim0

theorem heights_clear {w : Word} (hw : w.ordered) {R : ℝ} (h : Clear w R) (k : ℝ) {x : ℝ} (hx : |x| < 3 * R) (h1 : ∀ i, w.xL i ≠ 0) (h2 : ∀ i, w.xR i ≠ 0) :
    w.heights k x = Word.bare.heights k x := by
  have e1 : ∀ i, x < 0 → ¬ x < w.xL i := fun i hx0 hc => by
    have h3 := h (w.xL i) (Or.inr (Or.inl ⟨i, rfl⟩)) (h1 i)
    have h4 : w.xL i ≤ 0 := hw.2.1 i
    rw [abs_of_nonpos h4] at h3; rw [abs_of_neg hx0] at hx; linarith
  have e2 : ∀ i, 0 ≤ x → ¬ w.xR i ≤ x := fun i hx0 hc => by
    have h3 := h (w.xR i) (Or.inr (Or.inr ⟨i, rfl⟩)) (h2 i)
    have h4 : 0 ≤ w.xR i := hw.2.2.2 i
    rw [abs_of_nonneg h4] at h3; rw [abs_of_nonneg hx0] at hx; linarith
  unfold Word.heights InteractingSLE.forceBoundaryData
  split_ifs with hs
  · rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (e1 i hs), Finset.sum_eq_zero fun i _ => i.elim0]
  · rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (e2 i (not_lt.1 hs)), Finset.sum_eq_zero fun i _ => i.elim0]

/-- The marks of the word are different from `0`. -/
def Off (w : Word) : Prop := (∀ i, w.xL i ≠ 0) ∧ ∀ i, w.xR i ≠ 0

theorem off_bare : Off .bare := ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem id_match {w w' : Word} {R : ℝ} (hw : w.ordered) (hw' : w'.ordered) (h : Clear w R) (h' : Clear w' R) (o : Off w) (o' : Off w') (k : ℝ) :
    (N37_3.idLaunch w).matchesOn (semiNest R) k (N37_3.idLaunch w') := by
  intro x hx
  have hx3 : |x| < 3 * R := abs_lt.2 hx
  have m : ∀ {v : Word}, Clear v R → (x ∈ v.marks ↔ x = 0) := fun hv =>
    ⟨fun hm => by_contra fun h0 => absurd (hv x hm h0) (not_le.2 hx3), fun h => Or.inl h⟩
  refine ⟨(m h).trans (m h').symm, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hn => ?_⟩
  have h0 : x ≠ 0 := fun h1 => hn ((m h).2 h1)
  exact (heights_clear hw h k hx3 o.1 o.2).trans (heights_clear hw' h' k hx3 o'.1 o'.2).symm

theorem measurable_rs (R : ℝ) : Measurable (restrictField (hCap (2 * R)) : HField → Fld (hCap (2 * R))) :=
  N2_3R.measurable_restrictField (hCap_le_hWin _)

/-- **One reading for all words without marks near `0`.** -/
theorem one_open {k R : ℝ} (hk : 0 < k) (hR : 0 < R) : ∃ G : Fld (hCap (2 * R)) → Curve, Measurable G ∧
    ∀ w : Word, w.ready → Clear w R → Off w → atOpening (semiNest R) k w G := by
  have hN := semiNest_valid hR
  have hb : Word.bare.ready := N1_3.bare_ready
  obtain ⟨G, hG, h1, -⟩ := (IGBlueprint.Lib.N4_1Final.n4_1 k hk).1 _ _ _ hN (N37_3.idLaunch_valid hN hb) (N37_3.idLaunch_valid hN hb) (N37_3.idLaunch_matches _ k _) |>.2
  refine ⟨G, hG, fun w hw hc ho => ⟨hG, ?_⟩⟩
  have hE := ((IGBlueprint.Lib.N4_1Final.n4_1 k hk).1 _ _ _ hN (N37_3.idLaunch_valid hN hb) (N37_3.idLaunch_valid hN hw)
    (id_match hb.1 hw.1 (clear_bare R) hc off_bare ho k)).1
  have h2 := (N4_1.agreement_transfer hG hE (N4_1.experiment_aemeasurable hN (N37_3.idLaunch_valid hN hb) hk)
    (N4_1.experiment_aemeasurable hN (N37_3.idLaunch_valid hN hw) hk) h1).1
  filter_upwards [h2, N37_3.ae_paired_geom hk hw.1] with x hx hg
  rw [← N37_3.localField_id hN k w, hx]
  exact N37_3.segment_id hN w hg.1 hg.2

/-- **The local fields of two such words have the same null sets.** -/
theorem loc_ac {k R : ℝ} (hk : 0 < k) (hR : 0 < R) {w w' : Word} (hw : w.ready) (hw' : w'.ready) (h : Clear w R) (h' : Clear w' R) (o : Off w) (o' : Off w') :
    (w.field k).map (restrictField (hCap (2 * R))) ≪ (w'.field k).map (restrictField (hCap (2 * R))) := by
  have hN := semiNest_valid hR
  have hE := ((IGBlueprint.Lib.N4_1Final.n4_1 k hk).1 _ _ _ hN (N37_3.idLaunch_valid hN hw) (N37_3.idLaunch_valid hN hw')
    (id_match hw.1 hw'.1 h h' o o' k)).1
  have key : ∀ {v : Word}, v.ready → ((N37_3.idLaunch v).experiment (semiNest R) k).map Prod.snd = (v.field k).map (restrictField (hCap (2 * R))) := fun {v} hv => by
    have hm := N4_1.experiment_aemeasurable hN (N37_3.idLaunch_valid hN hv) hk
    unfold Launch.experiment
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm, ← N37_3.paired_snd hk hv.1, Measure.map_map (measurable_rs R) measurable_snd]
    refine Measure.map_congr (ae_of_all _ fun x => ?_)
    exact N37_3.localField_id hN k v x.2
  rw [← key hw, ← key hw']
  exact hE.1.map measurable_snd

end IGBlueprint.Lib.N72_0Fin.Loj
