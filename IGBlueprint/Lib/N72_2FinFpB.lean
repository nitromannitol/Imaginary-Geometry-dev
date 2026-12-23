import IGBlueprint.Lib.N72_2FinFpA

/-!
# Node 72.2, FollowStep: the proof

`cover_det`: at an untouched time the trace lies in the window of a polygon of a countable family, and the neighbourhood of this window contains
the filled trace in the disc. `followStep`: **`FollowStep`**, without inputs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

variable {p : ConeProfile} {r : Radial}

/-- **The windows cover.** At an untouched time there are an angle of the dense set in the free arc, a polygon with vertices in the dense set and
rational bounds, such that the window contains the trace, and the neighbourhood of the window contains the filled trace in the disc. -/
theorem cover_det (hr : Whole r) {t : ℝ≥0} (hu : r.untouched (markedWord p) t) {S : Set ℝ} (hS : Dense S) {Q : Set ℂ}
    (hQ : Dense Q) : ∃ e ∈ S, ∃ l : List ℂ, ∃ M c : ℚ, e ∈ Ioo 0 (2 * Real.pi) ∧ (∀ q ∈ l, q ∈ Q) ∧ Pw (ze e) l M c ∧
      cis e ∈ closure (r.dom t) \ r.trace t ∧ (∀ s ≤ t, (wp (markedWord p) (ze e) l M c).inv (r.tip s) ∈ Vp (ze e) l M c) ∧
      planarFill (pt '' r.trace t) ∩ disc ⊆ pt '' Ow (wp (markedWord p) (ze e) l M c) := by
  obtain ⟨e, heS, he, hef⟩ := w_angle hr hu hS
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
  refine ⟨e, heS, l, M, c, he, fun q hq => (hl q hq).1, hPw, hef, fun s hs => hAV (Or.inr ⟨r.tip s, ⟨s, ⟨zero_le, hs⟩, rfl⟩, rfl⟩), ?_⟩
  -- the filled trace
  rintro _ ⟨hfill, ⟨v, hv, rfl⟩⟩
  by_contra hO
  apply hfill
  obtain ⟨hfv, hvH⟩ := f_inv_D hz hv
  have h2c : (0 : ℝ) < 2 * c := by linarith [hPw.c_pos]
  have hn : (M : ℝ) < ‖o.inv v‖ ∨ gd (ze e) l (o.inv v) < 2 * c := by
    by_contra hcon
    push Not at hcon
    refine hO ⟨v, ⟨ne_pole (o := wp (markedWord p) (ze e) [] 0 0) hz hv, ?_, ?_⟩, rfl⟩
    · show ‖o.inv v‖ < 2 * M
      linarith [hcon.1, hPw.M_pos]
    · show (c : ℝ) < gd (ze e) l (o.inv v)
      linarith [hcon.2, hPw.c_pos]
  obtain ⟨X, hwX, hXc, hXu, hXH⟩ := escape hPw h2c hvH hn
  have hYT : ∀ x ∈ X, o.f x ∉ r.trace t := fun x hx h => by
    have h1 : x ∈ Vp (ze e) l M c := hAV (Or.inr ⟨o.f x, h, inv_f hz (hXH x hx).1.le⟩)
    rcases (hXH x hx).2 with h2 | h2
    · exact absurd h1.1 (not_lt.2 h2.le)
    · exact absurd h1.2 (not_lt.2 h2.le)
  have hYc : IsPreconnected ((fun x => pt (o.f x)) '' X) :=
    hXc.image _ (OnePoint.continuous_coe.comp_continuousOn ((continuousOn_f hz).mono fun x hx => (hXH x hx).1.le))
  have hYe : pt (cis e) ∈ closure ((fun x => pt (o.f x)) '' X) := by
    rw [← hP]
    refine _root_.mem_closure_iff_nhds.2 fun N hN => ?_
    have h1 : Tendsto (fun x => pt (o.f x)) (Bornology.cobounded ℂ) (𝓝 (pt o.poleImage)) :=
      (OnePoint.continuous_coe.tendsto _).comp (tendsto_f o)
    have h2 := h1 hN
    by_contra hcon
    refine hXu ((Bornology.isBounded_compl_iff.2 (show (fun x => pt (o.f x)) ⁻¹' N ∈ Bornology.cobounded ℂ from h2)).subset fun x hx hxN => hcon ?_)
    exact ⟨pt (o.f x), hxN, x, hx, rfl⟩
  have hT1 : IsPreconnected (insert (pt (cis e)) ((fun x => pt (o.f x)) '' X)) :=
    hYc.subset_closure (subset_insert _ _) (insert_subset hYe subset_closure)
  set J : Set ℂ := (fun s : ℝ => (s : ℂ) * cis e) '' Ici 1 with hJ
  have hJc : IsPreconnected (pt '' J) :=
    (isPreconnected_Ici.image _ (by fun_prop)).image _ OnePoint.continuous_coe.continuousOn
  have hJp : pole ∈ closure (pt '' J) := by
    refine N15_3Acc.pole_mem_closure fun R => ⟨((|R| + 1 : ℝ) : ℂ) * cis e, ⟨|R| + 1, by simp, rfl⟩, ?_⟩
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (lt_of_le_of_lt (le_abs_self R) (lt_add_one _)).trans_le (le_abs_self _)
  have hT2 : IsPreconnected (insert pole (pt '' J)) := hJc.subset_closure (subset_insert _ _) (insert_subset hJp subset_closure)
  have hT := IsPreconnected.union (pt (cis e)) (mem_insert _ _) (Or.inr ⟨cis e, ⟨1, by simp, by simp⟩, rfl⟩) hT1 hT2
  refine hT.subset_connectedComponentIn (Or.inr (mem_insert _ _)) ?_ (Or.inl (Or.inr ⟨o.inv v, hwX, by show pt (o.f (o.inv v)) = _; rw [hfv]⟩))
  have h1 : ∀ u : ℂ, u ∉ r.trace t → pt u ∉ pt '' r.trace t := by
    rintro u hu' ⟨u', h2, h3⟩
    rw [OnePoint.coe_injective h3] at h2
    exact hu' h2
  rintro y ((rfl | ⟨x, hx, rfl⟩) | (rfl | ⟨_, ⟨s, hs, rfl⟩, rfl⟩))
  · exact h1 _ hef.2
  · exact h1 _ (hYT x hx)
  · rintro ⟨u, -, h⟩; exact OnePoint.coe_ne_infty u h
  · refine h1 _ fun h => ?_
    have h2 := hTn _ h
    have hs' : (1 : ℝ) ≤ s := hs
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
    have : s = 1 := le_antisymm h2 hs'
    simp only [this, Complex.ofReal_one, one_mul] at h
    exact hef.2 h

/-- **`FollowStep`.** -/
theorem followStep : FollowStep := by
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
      Reg (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2) x.1 ∧ ∀ t ≤ (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2).time x.1,
        ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = (((frm p i.1 (tie_wp hp he (hSm _ i.1.2 he) h).geo).path p.K x.2).part 0 τ).map
          (chS (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun he => ae_all_iff.2 fun h => ?_
    exact (tie_follow hp hc (tie_wp hp he (hSm _ i.1.2 he) h)).2
  filter_upwards [hae, lifeStep p hp hc] with x hx hW t hu
  have hr : Whole x.1 := hW.1
  obtain ⟨e, heS, l, M, c, he, hl, hPw, hef, hV, hfill⟩ := cover_det hr hu hSD hQd
  obtain ⟨l', rfl⟩ : ∃ l' : List Q, l'.map Subtype.val = l :=
    ⟨l.attach.map fun q => ⟨q.1, hl q.1 q.2⟩, by simp [List.map_map, Function.comp_def]⟩
  let i : ι := (⟨e, heS⟩, l', M, c)
  obtain ⟨hReg, hτ⟩ := hx i he hPw
  have T := tie_wp hp he (hSm _ heS he) hPw
  have ht : t ≤ (wp (markedWord p) (ze e) (l'.map Subtype.val) M c).time x.1 := by
    by_contra hcon
    exact (hReg.exit_spec T.geo).2.2.1 (hV _ (not_le.1 hcon).le)
  refine ⟨frm p e T.geo, mem_iUnion.2 ⟨i, he, hPw, rfl⟩, ?_, ?_, hef, hτ t ht⟩
  · rw [hr.arc_trace]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨x.1.tip s, ⟨fun h => ?_, ?_⟩, rfl⟩
    · rw [← T.pole] at h
      exact hef.2 (by rw [← h]; exact ⟨s, hs, rfl⟩)
    · have h1 := hV s hs.2
      exact ⟨by linarith [h1.1, hPw.M_pos], by linarith [h1.2, hPw.c_pos]⟩
  · rw [hr.arc_trace]; exact hfill

end IGBlueprint.Lib.N72_2Fin.Fo
