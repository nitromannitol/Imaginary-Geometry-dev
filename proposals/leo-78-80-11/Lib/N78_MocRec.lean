import IGBlueprint.Lib.N78_MocSem
import IGBlueprint.Lib.N62_5FinPul
import IGBlueprint.Lib.N62_5FinRec

/-!
# Node 78.1, the continuation: the record of the seed line is measurable, for all `0 < q < 4`

`idx_meas`: the terminal index is read from the boundary values east of the seam (first half of `N62_5Fin.rec_meas`, which needs no jump at the seam).
`aem_rec_all`: `N62_5Fin.aem_rec` also for `k = 2`; the seam comes from `seam_meas`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_5Fin
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- **The index is measurable.** -/
theorem idx_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Ω → HField} {r s : Ω → ℝ} {j : Ω → ℤ} (hP : period k ≠ 0)
    (hU : AEMeasurable U P) (hr : AEMeasurable r P)
    (h : ∀ᵐ ω ∂P, s ω < r ω ∧ boundaryValue (U ω) (Ioo (s ω) (r ω)) (arriveHeight k (j ω) .right)) : AEMeasurable j P := by
  obtain ⟨U', hU', eU⟩ := hU
  obtain ⟨r', hr', er⟩ := hr
  have hinj : ∀ m m' : ℤ, arriveHeight k m .right = arriveHeight k m' .right → m = m' := fun m m' h => by
    have h1 : -lam k + (m : ℝ) * period k = -lam k + (m' : ℝ) * period k := h
    exact_mod_cast mul_right_cancel₀ hP (add_left_cancel h1)
  let B : ℤ → ℚ → Set Ω := fun m q => {ω | (q : ℝ) < r' ω} ∩ ⋂ i : ℚ × ℚ, {ω | (q : ℝ) < i.1 → (i.1 : ℝ) < i.2 → (i.2 : ℝ) < r' ω →
    U' ω ∈ Avg i (arriveHeight k m .right)}
  have hB : ∀ m q, MeasurableSet (B m q) := fun m q =>
    (measurableSet_lt measurable_const hr').inter (MeasurableSet.iInter fun i =>
      (MeasurableSet.const _).imp ((MeasurableSet.const _).imp ((measurableSet_lt measurable_const hr').imp (hU' (meas_avg i _)))))
  have hj : ∀ m : ℤ, (j ⁻¹' {m} : Set Ω) =ᵐ[P] ⋃ q, B m q := fun m => by
    filter_upwards [h, eU, er] with ω ⟨h2, h4⟩ e1 e3
    refine propext ⟨fun hm => ?_, fun hm => ?_⟩
    · have hm' : j ω = m := hm
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h2
      refine mem_iUnion.2 ⟨q, by show (q : ℝ) < r' ω; rwa [← e3], mem_iInter.2 fun i a1 a2 a3 => ?_⟩
      rw [← e1, ← hm']
      exact avg_of h4 a2 (Ioo_subset_Ioo (hq.trans a1).le (by rw [e3]; exact a3.le))
    · obtain ⟨q, hq, hq'⟩ := mem_iUnion.1 hm
      have hq1 : (q : ℝ) < r ω := by rw [e3]; exact hq
      obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (max_lt hq1 h2)
      obtain ⟨v, hv, hv'⟩ := exists_rat_btwn hu'
      have a1 := mem_iInter.1 hq' (u, v) ((le_max_left _ _).trans_lt hu) hv (by rw [← e3]; exact hv')
      have a2 := avg_of (i := (u, v)) h4 hv (Ioo_subset_Ioo ((le_max_right _ _).trans hu.le) hv'.le)
      rw [← e1] at a1
      exact hinj _ _ (avg_unique a2 a1)
  refine NullMeasurable.aemeasurable fun S _ => ?_
  have : j ⁻¹' S = ⋃ m ∈ S, j ⁻¹' {m} := by ext ω; simp
  rw [this]
  exact NullMeasurableSet.biUnion (to_countable S) fun m _ => (MeasurableSet.iUnion fun q => hB m q).nullMeasurableSet.congr (hj m).symm

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- **The record is a function of the field.** -/
theorem aem_rec_all (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {P : Measure HField} {m : HField → ℂ → ℝ}
    (hA : ∀ᵐ h ∂P, crv k θ b z h = (⟨k, θ, b, z, h⟩ : Arrival).stem ∧ Core ⟨k, θ, b, z, h⟩ (m h)) :
    AEMeasurable (fun h => (⟨k, θ, b, z, h⟩ : Arrival).record) P := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  obtain ⟨G, hG, hGa, hGp⟩ := exists_core hA
  have hc := meas_crv (θ := θ) hk hb hz
  let A : HField → Arrival := fun h => ⟨k, θ, b, z, h⟩
  let x : HField → ℝ := fun h => (value (crv k θ b z h).finish).re
  have hx : Measurable x := N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp hc)
  have hSl : ∀ ω ∈ G, Slit (crv k θ b z ω) z (x ω) (A ω).port (A ω).seam := fun ω hω => by
    obtain ⟨e, h1⟩ := hGp ω hω
    have e' : x ω = (A ω).x := by show (value (crv k θ b z ω).finish).re = _; rw [e]; rfl
    rw [e, e']; exact h1.slit
  obtain ⟨R, hR, hRe⟩ := N62_7Fin.exists_real hG hc fun ω hω => ⟨_, _, _, _, hSl ω hω⟩
  obtain ⟨l, r, hl, hr, hlr⟩ := N62_7Fin.exists_corners hG hR hx (e := fun ω => (A ω).port) (fun ω hω => ⟨_, _, hSl ω hω⟩) hRe
  have hU : AEMeasurable (fun h => (A h).unzipped) P := aem_unz hk hb hz (hA.mono fun h h1 => ⟨h1.1, _, _, h1.2.hyd⟩)
  have hP : period k ≠ 0 := by
    have h1 : 0 < chi k := chi_pos' hk
    show 2 * π * chi k ≠ 0
    positivity
  have hj : AEMeasurable (fun h => (A h).index) P := idx_meas (k := k) (U := fun h => (A h).unzipped) (r := r) (s := fun h => (A h).seam) hP hU
    hr.aemeasurable (by
      filter_upwards [hGa] with ω hω
      obtain ⟨-, h1⟩ := hGp ω hω
      rw [(hlr ω hω).2]
      exact ⟨h1.slit.mid.2, h1.east⟩)
  obtain ⟨s, hs, hse⟩ := seam_meas hG hc hR hl hr hSl hRe hlr
  have hs' : AEMeasurable (fun h => (A h).seam) P := ⟨s, hs, hGa.mono hse⟩
  refine AEMeasurable.prodMk (f := fun h => (A h).stem) (hc.aemeasurable.congr ?_) (hj.prodMk hs')
  filter_upwards [hA] with h h1 using h1.1

end IGBlueprint.Lib.N78_Moc
