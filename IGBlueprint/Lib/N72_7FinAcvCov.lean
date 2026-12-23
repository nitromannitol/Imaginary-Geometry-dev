import IGBlueprint.Lib.N72_7FinAcvFld

/-!
# Node 72.7, `WinStep`: the window of an allowed time

`cover_set`: the window of a compact set `T` of the closed disc, for a far point which is joined to `0` off `T` (adapted from `N72_5Fin.cover_pole`, for any tip).
`cover_live`: for each allowed time there is a rational far point, and a window with rational data which contains the path up to this time and the half disc about `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_5Fin (opb mE)
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N24_1Fin hiding Geo

variable {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord} {r : Radial}

/-- **The window of a compact set.** (ADAPTED COPY of `N72_5Fin.cover_pole`.) -/
theorem cover_set {T G : Set ℂ} (hT : IsCompact T) (hTn : ∀ v ∈ T, ‖v‖ ≤ 1) (hGo : IsOpen G) (hGc : IsPreconnected G) (hG0 : (0 : ℂ) ∈ G)
    (hGD : ∀ v ∈ G, v ∈ D ∧ v ∉ T) (he : e ∈ Ioo 0 (2 * π)) (hef : cis (b.w + e) ∈ closure G \ T) {Q : Set ℂ} (hQ : Dense Q) :
    ∃ l : List ℂ, ∃ M c : ℚ, (∀ q ∈ l, q ∈ Q) ∧ Pw (ze e) l M c ∧ ∀ v ∈ T, (opb b e).inv v ∈ Vp (ze e) l M c := by
  set o : Opening := opb b e with ho
  have hz : 0 < o.z.im := ze_im he
  have hP : o.poleImage = cis (b.w + e) := pole_opb b e
  have hTne : ∀ v ∈ T, v ≠ o.poleImage := fun v hv h => hef.2 (by rw [← hP, ← h]; exact hv)
  set A : Set ℂ := o.inv '' T with hA
  have hAc : IsCompact A := hT.image_of_continuousOn fun v hv => (diff_inv (o := wp b (ze e) [] 0 0) (hTne v hv)).continuousAt.continuousWithinAt
  have hAim : ∀ w ∈ A, 0 ≤ w.im := by
    rintro _ ⟨v, hv, rfl⟩
    exact inv_pt (o := wp b (ze e) [] 0 0) hz (hTn v hv) (hTne v hv)
  set U : Set ℂ := o.inv '' G with hU
  have hUeq : U = {w : ℂ | 0 < w.im} ∩ o.f ⁻¹' G := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := f_inv_D hz (hGD v hv).1
      exact ⟨h2, by rw [mem_preimage, h1]; exact hv⟩
    · rintro ⟨h1, h2⟩
      exact ⟨o.f w, h2, inv_f hz (le_of_lt h1)⟩
  have hUo : IsOpen U := by
    rw [hUeq]
    exact (fbij hz).1.continuousOn.isOpen_inter_preimage hWin.isOpen hGo
  have hUc : IsPreconnected U := by
    refine hGc.image _ fun v hv => ?_
    exact (diff_inv (o := wp b (ze e) [] 0 0) (ne_pole (o := wp b (ze e) [] 0 0) hz (hGD v hv).1)).continuousAt.continuousWithinAt
  have hUH : ∀ w ∈ U, 0 < w.im := fun w hw => by rw [hUeq] at hw; exact hw.1
  have hUA : Disjoint U A := by
    refine Set.disjoint_left.2 ?_
    rintro _ hw ⟨v, hv, rfl⟩
    rw [hUeq] at hw
    have h1 : o.f (o.inv v) ∈ G := hw.2
    rw [f_inv hz (hTne v hv)] at h1
    exact (hGD v h1).2 hv
  obtain ⟨R, hR⟩ := hAc.isBounded.exists_norm_le
  obtain ⟨w₁, hw₁, hR₁⟩ : ∃ w ∈ U, R < ‖w‖ := by
    by_contra hcon
    push Not at hcon
    have hK : IsCompact (o.f '' (closedBall 0 R ∩ {w : ℂ | 0 ≤ w.im})) :=
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
        ((continuousOn_f hz).mono inter_subset_right)
    have h1 : G ⊆ o.f '' (closedBall 0 R ∩ {w : ℂ | 0 ≤ w.im}) := fun v hv =>
      ⟨o.inv v, ⟨by simpa using hcon _ ⟨v, hv, rfl⟩, (hUH _ ⟨v, hv, rfl⟩).le⟩, (f_inv_D hz (hGD v hv).1).1⟩
    obtain ⟨w, hw, hwe⟩ := closure_minimal h1 hK.isClosed hef.1
    exact f_ne_pole hz hw.2 (hwe.trans hP.symm)
  have hzU : o.z ∈ U := by
    rw [hUeq]
    exact ⟨hz, by rw [mem_preimage, f_center]; exact hG0⟩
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
  exact ⟨l, M, c, fun q hq => (hl q hq).1, hPw, fun v hv => hAV (Or.inr ⟨v, hv, rfl⟩)⟩

theorem nbh_compact (y ρ : ℝ) : IsCompact (nbh y ρ) := by
  have h : ContinuousOn (fun z : Sph => Complex.exp (Complex.I * ((y : ℂ) + ρ * mE z))) (closure half) :=
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul N72_5Fin.mE_cont))).cexp
  exact isClosed_closure.isCompact.image_of_continuousOn h

theorem nbh_norm (h0 : 0 < ρ) {v : ℂ} (hv : v ∈ nbh y ρ) : ‖v‖ ≤ 1 ∧ v ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := hv
  refine ⟨?_, Complex.exp_ne_zero _⟩
  show ‖Complex.exp _‖ ≤ 1
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have h1 := (N72_5Fin.mE_mem hz).1
  simp
  positivity

/-- **The window of an allowed time.** -/
theorem cover_live (h0 : 0 < ρ) (hr : Whole r) (hb : Wd p y ρ b) {s : ℝ≥0} (hl : Live r b.w y ρ s) {Q : Set ℂ} (hQ : Dense Q) :
    ∃ e : ℚ, ∃ l : List ℂ, ∃ M c : ℚ, (∀ q ∈ l, q ∈ Q) ∧ Far p y ρ e b ∧ Pw (ze e) l M c ∧ (∀ v ∈ r.trace s ∪ nbh y ρ, (opb b e).inv v ∈ Vp (ze e) l M c) ∧
      cis (b.w + e) ∈ closure (r.dom s) \ r.trace s := by
  obtain ⟨-, z, hz, hzc, hzt⟩ := hl
  set T := r.trace s ∪ nbh y ρ with hT
  set G := connectedComponentIn (r.dom s \ nbh y ρ) 0 with hG
  have hTc : IsCompact T := (w_compact hr s).union (nbh_compact y ρ)
  have h1 : (0 : ℂ) ∈ r.dom s \ nbh y ρ := ⟨w_zero hr s, fun h => (nbh_norm h0 h).2 rfl⟩
  have hGs : G ⊆ r.dom s \ nbh y ρ := connectedComponentIn_subset _ _
  have hdD : ∀ v ∈ r.dom s, v ∈ D ∧ v ∉ r.trace s := fun v hv => by
    rw [w_dom hr] at hv
    have h1 : v ∈ D \ r.trace s := connectedComponentIn_subset _ _ hv
    exact h1
  have hGo : IsOpen G := ((w_open hr s).sdiff (nbh_compact y ρ).isClosed).connectedComponentIn
  -- the angles of the far points
  have hzF : ∀ a ∈ Ioo (y + ρ) (b.w + 2 * π), Far p y ρ (a - b.w) b := fun a ha => ⟨hb, by linarith [ha.1], by linarith [ha.2]⟩
  have hzn : cis z ∉ T := fun h => h.elim hzt fun h => nbh_ne h0 (hzF z hz) (by rwa [add_sub_cancel])
  have hop : ∀ᶠ a in 𝓝 z, cis a ∈ closure G \ T := by
    obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 hTc.isClosed.isOpen_compl (cis z) hzn
    obtain ⟨u, hu, hua⟩ := Metric.mem_closure_iff.1 hzc δ hδ
    have hS : IsPreconnected (ball (cis z) δ ∩ D) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have huS : u ∈ ball (cis z) δ ∩ D := ⟨by rwa [mem_ball, dist_comm], (hdD u (hGs hu).1).1⟩
    have h2 : ball (cis z) δ ∩ D ⊆ r.dom s := by
      have h3 := (hGs hu).1
      rw [w_dom hr] at h3 ⊢
      rw [connectedComponentIn_eq h3]
      exact hS.subset_connectedComponentIn huS fun v hv => ⟨hv.2, fun h => hd hv.1 (Or.inl h)⟩
    have h4 : ball (cis z) δ ∩ D ⊆ G := by
      rw [hG, connectedComponentIn_eq hu]
      exact hS.subset_connectedComponentIn huS fun v hv => ⟨h2 hv, fun h => hd hv.1 (Or.inr h)⟩
    have hc : Continuous cis := by unfold cis; fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ))] with a ha
    have ha' : cis a ∈ ball (cis z) δ := ha
    refine ⟨closure_mono h4 (isOpen_ball.inter_closure ⟨ha', ?_⟩), hd ha'⟩
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
  obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 (hop.and (isOpen_Ioo.mem_nhds hz))
  obtain ⟨_, he1, e, rfl⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty ((fun x : ℝ => b.w + x) ⁻¹' O) (hOo.preimage (by fun_prop)) ⟨z - b.w, by
    show b.w + (z - b.w) ∈ O; rwa [add_sub_cancel]⟩
  obtain ⟨h5, h6⟩ := hO he1
  have hF : Far p y ρ e b := by have := hzF _ h6; rwa [add_sub_cancel_left] at this
  obtain ⟨l, M, c, k1, k2, k3⟩ := cover_set (b := b) (e := (e : ℝ)) hTc (fun v hv => hv.elim (fun h => by obtain ⟨t, -, rfl⟩ := h; exact w_norm hr t) fun h => (nbh_norm h0 h).1)
    hGo isPreconnected_connectedComponentIn (mem_connectedComponentIn h1) (fun v hv => ⟨(hdD v (hGs hv).1).1, fun h => h.elim (hdD v (hGs hv).1).2 (hGs hv).2⟩) (hF.ioo h0) h5 hQ
  exact ⟨e, l, M, c, k1, hF, k2, k3, closure_mono (hGs.trans sdiff_subset) h5.1, fun h => h5.2 (Or.inl h)⟩

end IGBlueprint.Lib.N72_7Fin.Acn
