import IGBlueprint.Lib.N72_8FinLstOn
import IGBlueprint.Lib.N72_8FinLstMea
import IGBlueprint.Lib.N72_4FinUsePrf

/-!
# Node 72.8, `LandStage`

`landStage`: from `Merge` (node 72.4), a held stage of a countable family runs through each landing before the seam, on a half disc which stands on the old right side.
The family has one stage for each side, each cell and each rational point. The sets of tests for `Merge` are chosen after the measures of the family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T used72 markedLaw)
open IGBlueprint.Lib.N72_4Fin (gap fut rad TestFamily Merge)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N69_3Fin (heldS)

/-- **The tests** which are chosen after the family. -/
theorem exists_tok {p : ConeProfile} (hp : Fit p) {Q : Set Sample} (hQ : Rig (dual p.K) Q) {c : ℝ}
    (hc : ∀ k h T, flowing k → (Word.adjacent h (-2-h)).ready → N72_4Fin.Full k T → ∀ᵐ u ∂paired k (.adjacent h (-2-h)), N72_4Fin.Fine k h T c u.1 u.2)
    {B : (s : Side) → (j : ℕ) → (q : ℚ) → Set (Fld (hCap (rad q)))}
    (hB : ∀ s j q, (wrd p s j).ready → ∀ᵐ g ∂(wrd p s j).field (dual p.K), restrictField (hCap (rad q)) g ∉ B s j q) :
    ∃ 𝒯 : Side → ℕ → TestFamily, (∀ s j, N72_4Fin.Full (dual p.K) (𝒯 s j)) ∧ Tok Q p c 𝒯 B := by
  have hk := N72_4Fin.flow hp
  have huniv : N72_4Fin.Full (dual p.K) (univ : TestFamily) := ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩
  have H : ∀ s j, ∃ T' : TestFamily, N72_4Fin.Full (dual p.K) T' ∧ ((wrd p s j).ready → ∀ v : Curve × HField, (wrd p s j, v) ∈ T' →
      N72_4Fin.Prb.Good (dual p.K) (wgt p s j) univ c v.1 v.2 ∧ (wrd p s j, v) ∈ Q ∧ ∀ q : ℚ, restrictField (hCap (rad q)) v.2 ∉ B s j q) := by
    intro s j
    by_cases hr : (wrd p s j).ready
    · have h1 := N72_4Fin.Prb.ae_good hk hr (hc _ (wgt p s j) univ hk hr huniv)
      have h2 := hQ.carrier.2.2 _ hr
      have h3 : ∀ᵐ v ∂paired (dual p.K) (wrd p s j), ∀ q : ℚ, restrictField (hCap (rad q)) v.2 ∉ B s j q := by
        refine ae_all_iff.2 fun q => ?_
        have h4 := hB s j q hr
        rw [← N4_1.paired_snd' hk.1 hr.1] at h4
        exact ae_of_ae_map measurable_snd.aemeasurable h4
      obtain ⟨T', a1, a2⟩ := N72_4Fin.Lnd.full_one (h1.and (h2.and h3))
      exact ⟨T', a1, fun _ => a2⟩
    · exact ⟨univ, huniv, fun a => absurd a hr⟩
  choose 𝒯 h1 h2 using H
  exact ⟨𝒯, h1, fun s j v hr hv => h2 s j hr v hv⟩

/-- **A held stage runs through each landing before the seam**, from `Merge`. -/
theorem _root_.IGBlueprint.Lib.N72_8Fin.landStage (hM : Merge) : LandStage := by
  intro p hp
  have hk := N72_4Fin.flow hp
  obtain ⟨Q, hQ⟩ := exists_rig hk
  obtain ⟨c, hc, hfine⟩ := N72_4Fin.rst
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  have : Nonempty (Side × ℕ × ℚ) := ⟨(.left, 0, 0)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Side × ℕ × ℚ)
  choose W P B a1 a2 a3 a4 using fun (s : Side) (j : ℕ) (q : ℚ) => one_idx hp (wrd p s j) s (q : ℝ)
  refine ⟨fun n => W (e n).1 (e n).2.1 (e n).2.2, fun n => P (e n).1 (e n).2.1 (e n).2.2, ⟨fun n => a1 _ _ _, fun n => a2 _ _ _, fun n => a3 _ _ _⟩, fun G hG S _ => ?_⟩
  -- an integer point has no null set to avoid
  set B' : (s : Side) → (j : ℕ) → (q : ℚ) → Set (Fld (hCap (rad q))) := fun s j q => if 0 < rad q then B s j q else ∅ with hB'
  obtain ⟨𝒯, t1, t2⟩ := exists_tok hp hQ hfine (B := B') fun s j q hr => by
    by_cases hq : 0 < rad (q : ℝ)
    · simp only [hB', ite_eq_left hq]; exact (a4 s j q hr hq).2.2.1
    · simp only [hB', ite_eq_right hq]; exact ae_of_all _ fun _ => notMem_empty _
  -- the fields of the family with a good path
  have key : ∀ n, (wrd p (e n).1 (e n).2.1).ready → 0 < rad ((e n).2.2 : ℝ) → ∀ᵐ x ∂markedLaw p, fld0 p (e n).1 (e n).2.2 x ∉ B (e n).1 (e n).2.1 (e n).2.2 →
      ∃ g, ((x, g) ∈ G n ∧ (wrd p (e n).1 (e n).2.1, ((sampleStage (dual p.K, wrd p (e n).1 (e n).2.1, g)).path, g)) ∈ Q) ∧
        restrictField (hCap (rad ((e n).2.2 : ℝ))) g = fld0 p (e n).1 (e n).2.2 x := by
    intro n hr hq
    obtain ⟨-, b2, -, b4⟩ := a4 _ _ _ hr hq
    have h1 : ∀ᵐ g ∂(wrd p (e n).1 (e n).2.1).field (dual p.K), (wrd p (e n).1 (e n).2.1, ((sampleStage (dual p.K, wrd p (e n).1 (e n).2.1, g)).path, g)) ∈ Q := by
      have h2 := hQ.carrier.2.2 _ hr
      have h3 := ae_of_ae_map (N37_3.aemeasurable_pathPair hk.1 hr.1) h2
      rw [← N40_1Fin.sample_law hk hr] at h3
      exact ae_of_ae_map (Frh.meas_smp _ _).aemeasurable h3
    have h3 := ae_of_ae_map measurable_snd.aemeasurable (b2.ae_le h1)
    exact b4 (G n ∩ {y | (wrd p (e n).1 (e n).2.1, ((sampleStage (dual p.K, wrd p (e n).1 (e n).2.1, y.2)).path, y.2)) ∈ Q}) ((hG n).and h3)
  have key' : ∀ᵐ x ∂markedLaw p, ∀ n, (wrd p (e n).1 (e n).2.1).ready → 0 < rad ((e n).2.2 : ℝ) → fld0 p (e n).1 (e n).2.2 x ∉ B (e n).1 (e n).2.1 (e n).2.2 →
      ∃ g, ((x, g) ∈ G n ∧ (wrd p (e n).1 (e n).2.1, ((sampleStage (dual p.K, wrd p (e n).1 (e n).2.1, g)).path, g)) ∈ Q) ∧
        restrictField (hCap (rad ((e n).2.2 : ℝ))) g = fld0 p (e n).1 (e n).2.2 x :=
    ae_all_iff.2 fun n => by
      by_cases hr : (wrd p (e n).1 (e n).2.1).ready ∧ 0 < rad ((e n).2.2 : ℝ)
      · exact (key n hr.1 hr.2).mono fun x h _ _ => h
      · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hr
  filter_upwards [key', merge_cur hM hp t1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x hx hm hgd hf hs d hd s c' hc' ec t ht y hy hh hne
  obtain ⟨j, q, C, F, hq, hr, hmem, hF, hY⟩ := stage_on (hgd hf) hp hs hd hQ.rigid hc t2 (hm hf d hd.rcd hd.root) s hc' ec ht hy hh hne
  obtain ⟨n, hn⟩ := he (s, j, q)
  have h1 := hx n
  rw [hn] at h1
  have h2 : fld0 p s q x ∉ B s j q := by
    have h3 := (t2 s j _ hr hmem).2.2 q
    simp only [hB', ite_eq_left hq] at h3
    rw [hF] at h3; exact h3
  obtain ⟨g, ⟨g1, g2⟩, g3⟩ := h1 hr hq h2
  refine ⟨n, g, g1, ?_⟩
  have hW : W (e n).1 (e n).2.1 (e n).2.2 = wrd p s j := by rw [hn]; exact (a4 s j q hr hq).1
  show StageAt p x d s (banks p x s) t (heldS (dual p.K) (W (e n).1 (e n).2.1 (e n).2.2, 0) g)
  rw [hW]
  exact hY (heldS (dual p.K) (wrd p s j, 0) g) rfl g2 (g3.trans hF.symm)

end IGBlueprint.Lib.N72_8Fin.Lst
