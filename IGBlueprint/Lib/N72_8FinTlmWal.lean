import IGBlueprint.Lib.N72_4FinMrgDefs
import IGBlueprint.Lib.N72_4FinPrbVis
import IGBlueprint.Lib.N72_4FinPrbJoi

/-!
# Node 72.8, `LandMark`: a wall misses a fixed point

`wall_miss`: a real number `y` is fixed. Almost surely, for the law of the pair after a collision, no contact of a wall in a cell with a positive gap reads `y`. Near a contact a probe of `Merge`
from a rational point `q`, right of the contact, runs along the wall through the contact. So the path of the probe would visit the fixed point `y - q ≠ 0` of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tlm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_4Fin (one Fut gap Merge TestFamily Joins Prb.tr_real)

/-- What is asked for the path of a probe: it misses the points `z - q` for the rational `q` and `z` rational or `z = y`. -/
def Miss (y : ℝ) (C : Curve) : Prop := (∀ q : ℚ, q ≠ 0 → realPt q ∉ C.trace) ∧ ∀ q : ℚ, y - q ≠ 0 → realPt (y - q) ∉ C.trace

theorem ae_miss {k h : ℝ} (hk : flowing k) (hw : (Word.adjacent h (-2-h)).ready) (y : ℝ) : ∀ᵐ u ∂paired k (.adjacent h (-2-h)), Miss y u.1 := by
  have key : ∀ x : ℝ, x ≠ 0 → ∀ᵐ u ∂paired k (.adjacent h (-2-h)), realPt x ∉ u.1.trace := fun x hx => by
    have h4 := N65_1Fin.ArmS.avoid_ae hk (N72_4Fin.Lnd.adj_legal hw) hx
    rw [← N15_6.paired_fst hk.1 hw.1] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  refine (ae_all_iff.2 fun q => ?_).and (ae_all_iff.2 fun q => ?_)
  · by_cases hq : q = 0
    · exact ae_of_all _ fun _ h => absurd hq h
    · filter_upwards [key q (by exact_mod_cast hq)] with u hu _ using hu
  · by_cases hq : y - q = 0
    · exact ae_of_all _ fun _ h => absurd hq h
    · filter_upwards [key _ hq] with u hu _ using hu

/-- A probe which joins the wall is on the wall at the contact and after it. -/
theorem join_on {D A : Curve} {x ε t : ℝ} (hJ : Joins D A x ε t) : ∃ b, t < b ∧ ∀ r ∈ Icc t b, A.run r ∈ D.trace := by
  obtain ⟨σ, hσ, v, hv, σ', hσ', b, hb, -, -, -, h4, -⟩ := hJ
  refine ⟨b, hb.1, fun r hr => ?_⟩
  have h1 : A.run r ∈ (A.part v b).trace := by
    rw [N60_4Fin.part_tr A hv.1.le (hv.2.trans hb.1).le hb.2.le]
    exact ⟨r, ⟨hv.2.le.trans hr.1, hr.2⟩, rfl⟩
  rw [← h4, N60_4Fin.part_tr _ hσ.1.le hσ'.1.le hσ'.2.le] at h1
  obtain ⟨r', hr', e⟩ := h1
  exact ⟨r', ⟨hσ.1.le.trans hr'.1, hr'.2.trans hσ'.2.le⟩, e⟩

theorem mem_shift {C : Curve} {q x : ℝ} (h : realPt x ∈ (C.map (translate (q : ℂ))).trace) : realPt (x - q) ∈ C.trace := by
  rw [N30_2Trace.trace_map _ (N5_2.continuous_translate _)] at h
  obtain ⟨w, hw, e⟩ := h
  rwa [N72_4Fin.Prb.tr_real e] at hw

/-- **A wall misses a fixed point.** -/
theorem wall_miss (hM : Merge) {p : ConeProfile} (hp : Fit p) (w y : ℝ) :
    ∀ᵐ u ∂one p w, ∀ d, Fut p u d → ∀ s j t, 1 ≤ j → 0 < gap p s j → t ∈ d.trueVisits s j → d.reading s t ≠ y := by
  have hk : flowing (dual p.K) := N72_4Fin.flow hp
  have hS : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat ℚ
  have key : ∀ (s : Side) (j : ℕ), ∀ᵐ u ∂one p w, ∀ d, Fut p u d → 1 ≤ j → 0 < gap p s j → ∀ t ∈ d.trueVisits s j, d.reading s t ≠ y := by
    intro s j
    set h := gap p s j / lam (dual p.K) - 2 with hh
    have hT : ∃ 𝒯 : TestFamily, N72_4Fin.Full (dual p.K) 𝒯 ∧ ((Word.adjacent h (-2-h)).ready → ∀ v : Curve × HField, (Word.adjacent h (-2-h), v) ∈ 𝒯 → Miss y v.1) := by
      by_cases hr : (Word.adjacent h (-2-h)).ready
      · obtain ⟨T, h1, h2⟩ := N72_4Fin.Lnd.full_one (ae_miss hk hr y)
        exact ⟨T, h1, fun _ => h2⟩
      · exact ⟨univ, ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩, fun a => absurd a hr⟩
    obtain ⟨𝒯, hT, hTm⟩ := hT
    filter_upwards [hM p hp w (fun i => (z i : ℝ)) 𝒯 hT] with u hu d hd hj hg
    have hpr : ∀ t ∈ d.trueVisits s j, ∃ δ > 0, ∀ q : ℚ, (q : ℝ) ∈ Ioo (d.reading s t) (d.reading s t + δ) → realPt q ∉ (d.walls s).trace →
        ∃ C : Curve, Miss y C ∧ ∃ b, t < b ∧ ∀ r ∈ Icc t b, (d.walls s).run r ∈ (C.map (translate ((q : ℝ) : ℂ))).trace := fun t ht => by
      obtain ⟨δ, hδ, h1⟩ := hu d hd s j t hj hg ht 1 one_pos
      refine ⟨δ, hδ, fun q hq ho => ?_⟩
      obtain ⟨i, rfl⟩ := hz q
      obtain ⟨C, G, hP, hJ⟩ := h1 i hq ho
      exact ⟨C, hTm hP.ready (C, G) hP.mem, join_on hJ⟩
    intro t ht e
    have hn := N72_4Fin.Prb.not_run hd hj hg (fun t' ht' => by
      obtain ⟨δ, hδ, h1⟩ := hpr t' ht'
      refine ⟨δ, hδ, fun q hq ho => ?_⟩
      obtain ⟨C, hC, b, hb, h2⟩ := h1 q hq ho
      refine ⟨_, b, hb, h2, fun r hr hm => ?_⟩
      have h3 := mem_shift hm
      exact hC.1 (r - q) (sub_ne_zero.2 hr) (by push_cast; exact h3)) ht
    obtain ⟨δ, hδ, h1⟩ := hpr t ht
    obtain ⟨q, hq, ho⟩ := N72_4Fin.Prb.off_right hd hj hg ht hn hδ
    obtain ⟨C, hC, b, hb, h2⟩ := h1 q hq ho
    have h3 := h2 t ⟨le_rfl, hb.le⟩
    rw [N72_4Fin.visit_real ht, e] at h3
    rw [e] at hq
    exact hC.2 q (by linarith [hq.1]) (mem_shift h3)
  filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun j => key s j] with u hu d hd s j t hj hg ht
  exact hu s j d hd hj hg t ht

end IGBlueprint.Lib.N72_8Fin.Tlm
