import IGBlueprint.Lib.N72_2FinFpA
import IGBlueprint.Lib.N72_11FinDefs

/-!
# Node 72.11, NearStep

`cover_at`: the argument of `Fo.cover_det` (node 72.2) at a given free angle `e`: the trace lies in the window of a polygon of a countable
family, which ends at `e`. `nearStep`: **`NearStep`**, without inputs; the proof follows `Fo.followStep`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_11Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N72_2Fin IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N24_1Fin

variable {p : ConeProfile} {r : Radial}

/-- **The windows cover**, with the pole at a given free angle. -/
theorem cover_at (hr : Whole r) {t : ℝ≥0} {e : ℝ} (he : e ∈ Ioo 0 (2 * Real.pi)) (hef : cis e ∈ closure (r.dom t) \ r.trace t)
    {Q : Set ℂ} (hQ : Dense Q) : ∃ l : List ℂ, ∃ M c : ℚ, (∀ q ∈ l, q ∈ Q) ∧ Pw (ze e) l M c ∧
      (∀ s ≤ t, (wp (markedWord p) (ze e) l M c).inv (r.tip s) ∈ Vp (ze e) l M c) := by
  set o : Opening := ⟨markedWord p, ze e, 0, 0⟩ with ho
  have hz : 0 < o.z.im := ze_im he
  have hP : o.poleImage = cis e := ze_pole e [] 0 0
  have hcomp := w_compact hr t
  have hTne : ∀ v ∈ r.trace t, v ≠ o.poleImage := fun v hv h => hef.2 (by rw [← hP, ← h]; exact hv)
  have hTn : ∀ v ∈ r.trace t, ‖v‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact w_norm hr s
  have hdD : ∀ v ∈ r.dom t, v ∈ D ∧ v ∉ r.trace t := fun v hv => by
    rw [w_dom hr] at hv
    have h1 : v ∈ D \ r.trace t := connectedComponentIn_subset _ _ hv
    exact h1
  -- the trace in the chart
  set A : Set ℂ := o.inv '' r.trace t with hA
  have hAc : IsCompact A := hcomp.image_of_continuousOn fun v hv => (diff_inv (o := wp (markedWord p) (ze e) [] 0 0) (hTne v hv)).continuousAt.continuousWithinAt
  have hAim : ∀ w ∈ A, 0 ≤ w.im := by
    rintro _ ⟨v, hv, rfl⟩
    exact inv_pt (o := wp (markedWord p) (ze e) [] 0 0) hz (hTn v hv) (hTne v hv)
  -- the free domain in the chart
  set U : Set ℂ := o.inv '' r.dom t with hU
  have hUeq : U = {w : ℂ | 0 < w.im} ∩ o.f ⁻¹' r.dom t := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := f_inv_D hz (hdD v hv).1
      exact ⟨h2, by rw [mem_preimage, h1]; exact hv⟩
    · rintro ⟨h1, h2⟩
      exact ⟨o.f w, h2, inv_f hz (le_of_lt h1)⟩
  have hUo : IsOpen U := by
    rw [hUeq]
    exact (fbij hz).1.continuousOn.isOpen_inter_preimage hWin.isOpen (w_open hr t)
  have hUc : IsPreconnected U := by
    refine IsPreconnected.image ?_ _ fun v hv => ?_
    · rw [w_dom hr]; exact isPreconnected_connectedComponentIn
    · exact (diff_inv (o := wp (markedWord p) (ze e) [] 0 0) (ne_pole (o := wp (markedWord p) (ze e) [] 0 0) hz (hdD v hv).1)).continuousAt.continuousWithinAt
  have hUH : ∀ w ∈ U, 0 < w.im := fun w hw => by rw [hUeq] at hw; exact hw.1
  have hUA : Disjoint U A := by
    refine Set.disjoint_left.2 ?_
    rintro _ hw ⟨v, hv, rfl⟩
    rw [hUeq] at hw
    have h1 : o.f (o.inv v) ∈ r.dom t := hw.2
    rw [f_inv hz (hTne v hv)] at h1
    exact (hdD v h1).2 hv
  obtain ⟨R, hR⟩ := hAc.isBounded.exists_norm_le
  obtain ⟨w₁, hw₁, hR₁⟩ : ∃ w ∈ U, R < ‖w‖ := by
    by_contra hcon
    push Not at hcon
    have hK : IsCompact (o.f '' (closedBall 0 R ∩ {w : ℂ | 0 ≤ w.im})) :=
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
        ((continuousOn_f hz).mono inter_subset_right)
    have h1 : r.dom t ⊆ o.f '' (closedBall 0 R ∩ {w : ℂ | 0 ≤ w.im}) := fun v hv =>
      ⟨o.inv v, ⟨by simpa using hcon _ ⟨v, hv, rfl⟩, (hUH _ ⟨v, hv, rfl⟩).le⟩, (f_inv_D hz (hdD v hv).1).1⟩
    obtain ⟨w, hw, hwe⟩ := closure_minimal h1 hK.isClosed hef.1
    exact f_ne_pole hz hw.2 (hwe.trans hP.symm)
  have hzU : o.z ∈ U := by
    rw [hUeq]
    exact ⟨hz, by rw [mem_preimage, f_center]; exact w_zero hr t⟩
  obtain ⟨l, hl, hld⟩ := exists_polygon hUo hUc hUH hQ hUA hR hw₁ hR₁ hzU
  have hlp : ∀ q ∈ l, 0 < q.im := fun q hq => (hl q hq).2
  obtain ⟨M, c, hPw, hAV⟩ := exists_window (A := insert 0 A) (hAc.insert 0) (by
    rintro w (rfl | hw)
    · simp
    · exact hAim w hw) (mem_insert _ _) hz hlp (by
    refine Set.disjoint_left.2 ?_
    rintro w hw (rfl | hw')
    · have := chain_H hz hlp _ hw; simp at this
    · exact Set.disjoint_left.1 hld hw hw')
  exact ⟨l, M, c, fun q hq => (hl q hq).1, hPw, fun s hs => hAV (Or.inr ⟨r.tip s, ⟨s, ⟨zero_le, hs⟩, rfl⟩, rfl⟩)⟩

/-- **`NearStep`.** -/
theorem nearStep : NearStep := by
  intro p hp hc
  obtain ⟨S₀, hS₀, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense ℂ
  set S : Set ℝ := S₀ \ range (markedWord p).gap with hS
  have hSc : S.Countable := hS₀.mono sdiff_subset
  have hSD : Dense S := hSd.sdiff_finite (finite_range _)
  have hSm : ∀ e ∈ S, e ∈ Ioo 0 (2 * Real.pi) → ¬circleMark p e := fun e he hI hm => he.2 ((gap_iff hI).2 hm)
  have := hSc.to_subtype
  have := hQ.to_subtype
  let ι := S × List Q × ℚ × ℚ
  let L : ι → List ℂ := fun i => i.2.1.map Subtype.val
  let G : ι → Set Frame := fun i => {d | ∃ (he : (i.1 : ℝ) ∈ Ioo 0 (2 * Real.pi)) (h : Pw (ze i.1) (L i) i.2.2.1 i.2.2.2),
    d = frm p i.1 (tie_wp hp he (hSm _ i.1.2 he) h).geo}
  have hG : ∀ i, (G i).Countable := fun i => by
    refine Set.Subsingleton.countable ?_
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl
  refine ⟨⋃ i, G i, countable_iUnion hG, fun d hd => ?_, ?_⟩
  · obtain ⟨i, he, h, rfl⟩ := mem_iUnion.1 hd
    exact frm_good hp hc (tie_wp hp he (hSm _ i.1.2 he) h)
  have hae : ∀ᵐ x ∂markedLaw p, ∀ i : ι, ∀ (he : (i.1 : ℝ) ∈ Ioo 0 (2 * Real.pi)) (h : Pw (ze i.1) (L i) i.2.2.1 i.2.2.2),
      Fo.Reg (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2) x.1 ∧ ∀ t ≤ (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2).time x.1,
        ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = (((frm p i.1 (tie_wp hp he (hSm _ i.1.2 he) h).geo).path p.K x.2).part 0 τ).map
          (chS (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun he => ae_all_iff.2 fun h => ?_
    exact (tie_follow hp hc (tie_wp hp he (hSm _ i.1.2 he) h)).2
  filter_upwards [hae, lifeStep p hp hc] with x hx hW
  refine ⟨hW.1, fun t e₀ u v he₀ hu huv hv hI => ?_⟩
  have hr : Whole x.1 := hW.1
  obtain ⟨V, hV0, hVo, haV⟩ := _root_.mem_nhds_iff.1 (w_arc hr he₀)
  have h5 : (V ∩ Ioo u v).Nonempty :=
    mem_closure_iff.1 (show e₀ ∈ closure (Ioo u v) by rw [closure_Ioo huv.ne]; exact hI) V hVo haV
  obtain ⟨e, heV, heS⟩ := hSD.inter_open_nonempty _ (hVo.inter isOpen_Ioo) h5
  have hef : cis e ∈ closure (x.1.dom t) \ x.1.trace t := hV0 heV.1
  have he : e ∈ Ioo 0 (2 * Real.pi) := ⟨hu.trans_lt heV.2.1, heV.2.2.trans_le hv⟩
  obtain ⟨l, M, c, hl, hPw, hV⟩ := cover_at (p := p) hr he hef hQd
  obtain ⟨l', rfl⟩ : ∃ l' : List Q, l'.map Subtype.val = l :=
    ⟨l.attach.map fun q => ⟨q.1, hl q.1 q.2⟩, by simp [List.map_map, Function.comp_def]⟩
  let i : ι := (⟨e, heS⟩, l', M, c)
  obtain ⟨hReg, hτ⟩ := hx i he hPw
  have T := tie_wp hp he (hSm _ heS he) hPw
  have ht : t ≤ (wp (markedWord p) (ze e) (l'.map Subtype.val) M c).time x.1 := by
    by_contra hcon
    exact (hReg.exit_spec T.geo).2.2.1 (hV _ (not_le.1 hcon).le)
  exact ⟨frm p e T.geo, mem_iUnion.2 ⟨i, he, hPw, rfl⟩, heV.2, hef, hτ t ht⟩

end IGBlueprint.Lib.N72_11Fin
