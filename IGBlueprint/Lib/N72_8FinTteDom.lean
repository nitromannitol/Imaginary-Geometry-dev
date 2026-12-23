import IGBlueprint.Lib.N72_8FinTteBdr

/-!
# Node 72.8, `TubeExists`: the domain

`exists_dom`: around a compact connected set `S` of the closed half-plane which does not separate the plane there is, in each open set `N ⊇ S`, a simply connected part `Ω` of the
half-plane which has all points of the half-plane near `S`, and a vertical segment which leaves `Ω` above a highest point of `S`. `Ω` is the half-plane near `S` with its holes filled.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint

/-- The points of the half-plane near `S`. -/
def Nr (S : Set ℂ) (δ : ℝ) : Set ℂ := ⋃ s ∈ S, H ∩ ball s δ

theorem mem_nr {S : Set ℂ} {δ : ℝ} {z : ℂ} : z ∈ Nr S δ ↔ ∃ s ∈ S, z ∈ H ∧ dist z s < δ := by
  simp only [Nr, mem_iUnion, mem_inter_iff, mem_ball, exists_prop]

theorem nr_open (S : Set ℂ) (δ : ℝ) : IsOpen (Nr S δ) := isOpen_biUnion fun _ _ => QuantumZipper.isOpen_H.inter isOpen_ball

theorem nr_mono (S : Set ℂ) {δ ε : ℝ} (h : δ ≤ ε) : Nr S δ ⊆ Nr S ε := fun z hz => by
  obtain ⟨s, hs, h1, h2⟩ := mem_nr.1 hz
  exact mem_nr.2 ⟨s, hs, h1, h2.trans_le h⟩

theorem out_conn {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {z : ℂ | r ≤ ‖z‖} := by
  have h : {z : ℂ | r ≤ ‖z‖} = (fun e : ℝ × ℝ => (e.1 : ℂ) * Complex.exp (e.2 * Complex.I)) '' (Ici r ×ˢ univ) := by
    ext z; constructor
    · intro hz; exact ⟨(‖z‖, z.arg), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht : r ≤ t := ht
      show r ≤ ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr.trans ht)]; exact ht
  rw [h]
  refine (isPreconnected_Ici.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

theorem low_conn : IsPreconnected {z : ℂ | z.im ≤ 0} := (convex_halfSpace_im_le 0).isPreconnected

theorem nr_conn {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0 : ℂ) ∈ S) (hSH : S ⊆ {z | 0 ≤ z.im}) {δ : ℝ} (hδ : 0 < δ) : IsPreconnected (Nr S δ) := by
  let a : ℂ := (δ / 2 : ℝ) * Complex.I
  let T : Set ℂ := (fun s => s + a) '' S
  have ha : ∀ s ∈ S, s + a ∈ H ∩ ball s δ := fun s hs => by
    have h1 : 0 ≤ s.im := hSH hs
    refine ⟨?_, ?_⟩
    · show 0 < (s + (δ / 2 : ℝ) * Complex.I).im
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im]; linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hT : IsPreconnected T := hS.image _ (continuous_id.add continuous_const).continuousOn
  have h1 : Nr S δ = ⋃ s : S, T ∪ (H ∩ ball (s : ℂ) δ) := by
    ext z; constructor
    · intro hz
      obtain ⟨s, hs, h1, h2⟩ := mem_nr.1 hz
      exact mem_iUnion.2 ⟨⟨s, hs⟩, Or.inr ⟨h1, h2⟩⟩
    · intro hz
      obtain ⟨s, h | h⟩ := mem_iUnion.1 hz
      · obtain ⟨s', hs', rfl⟩ := h
        exact mem_nr.2 ⟨s', hs', ha s' hs'⟩
      · exact mem_nr.2 ⟨s, s.2, h⟩
  rw [h1]
  refine isPreconnected_iUnion ⟨0 + a, mem_iInter.2 fun s => Or.inl ⟨0, h0, rfl⟩⟩ fun s => ?_
  refine hT.union (s + a) ⟨s, s.2, rfl⟩ (ha s s.2) ?_
  exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

/-- **Points off `S` are joined to `-i` off a small neighbourhood of `S`.** -/
theorem far_joined {S Q : Set ℂ} (hS : IsCompact S) (hSC : IsConnected Sᶜ) (hSH : S ⊆ {z | 0 ≤ z.im}) (hQ : IsCompact Q) (hQS : Disjoint Q S) :
    ∃ δ > 0, Q ⊆ connectedComponentIn (Nr S δ)ᶜ (-Complex.I) := by
  have hp := hS.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 hSC
  have hI : -Complex.I ∈ Sᶜ := fun h => by have : 0 ≤ (-Complex.I).im := hSH h; norm_num at this
  have h1 : ∀ z ∈ Q, ∃ r > 0, ∃ δ > 0, ball z r ⊆ connectedComponentIn (Nr S δ)ᶜ (-Complex.I) := fun z hz => by
    have hz : z ∈ Sᶜ := fun h => (disjoint_left.1 hQS) hz h
    obtain ⟨r, hr, hr1⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl z hz
    obtain ⟨γ, hγ⟩ := hp.joinedIn z hz _ hI
    let T := closedBall z (r / 2) ∪ range γ
    have hT : IsCompact T := (isCompact_closedBall _ _).union (isCompact_range γ.continuous)
    have hTS : Disjoint T S := disjoint_left.2 fun w hw hs => by
      rcases hw with hw | ⟨t, rfl⟩
      · exact hr1 (closedBall_subset_ball (half_lt_self hr) hw) hs
      · exact hγ t hs
    obtain ⟨δ, hδ, h2⟩ := hTS.exists_thickenings hT hS.isClosed
    refine ⟨r / 2, half_pos hr, δ, hδ, ball_subset_closedBall.trans ?_⟩
    have hTc : IsPreconnected T := (convex_closedBall z _).isPreconnected.union z (mem_closedBall_self (half_pos hr).le) ⟨0, γ.source⟩ (isPreconnected_range γ.continuous)
    refine subset_union_left.trans (hTc.subset_connectedComponentIn (Or.inr ⟨1, γ.target⟩) fun w hw hn => ?_)
    obtain ⟨s, hs, -, h3⟩ := mem_nr.1 hn
    exact disjoint_left.1 h2 (self_subset_thickening hδ T hw) (mem_thickening_iff.2 ⟨s, hs, h3⟩)
  choose! r hr δ hδ h2 using h1
  obtain ⟨t, ht, hc⟩ := hQ.elim_nhds_subcover (fun z => ball z (r z)) fun z hz => ball_mem_nhds z (hr z hz)
  obtain ⟨ε, hε, h3⟩ : ∃ ε > 0, ∀ z ∈ t, ε ≤ δ z := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, h4⟩ := t.exists_min_image δ h
      exact ⟨δ z, hδ z (ht z hz), h4⟩
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨z, hz, h5⟩ := mem_iUnion₂.1 (hc hw)
  exact connectedComponentIn_mono _ (compl_subset_compl.2 (nr_mono S (h3 z hz))) (h2 z (ht z hz) h5)

/-- **Filling the holes** keeps an open connected set connected. -/
theorem fill_conn {U C : Set ℂ} {a : ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hUn : U.Nonempty) (ha : a ∉ U) (hC : C = connectedComponentIn Uᶜ a) : IsClosed C ∧ IsConnected Cᶜ := by
  have haC : a ∈ C := hC ▸ mem_connectedComponentIn ha
  have hCU : C ⊆ Uᶜ := hC ▸ connectedComponentIn_subset _ _
  have hCp : IsPreconnected C := hC ▸ isPreconnected_connectedComponentIn
  have hmax : ∀ T : Set ℂ, IsPreconnected T → (T ∩ C).Nonempty → T ⊆ Uᶜ → T ⊆ C := fun T hT ⟨x, hx, hx'⟩ hTU => by
    have := (hT.union x hx hx' hCp).subset_connectedComponentIn (Or.inr haC) (union_subset hTU hCU)
    rw [← hC] at this
    exact subset_union_left.trans this
  have hcl : IsClosed C := by
    refine isClosed_of_closure_subset (hmax _ hCp.closure ⟨a, subset_closure haC, haC⟩ ?_)
    exact closure_minimal hCU hU.isClosed_compl
  obtain ⟨u, hu⟩ := hUn
  have hUC : U ⊆ Cᶜ := fun z hz h => hCU h hz
  refine ⟨hcl, ⟨u, hUC hu⟩, ?_⟩
  have h1 : Cᶜ ⊆ connectedComponentIn Cᶜ u := by
    intro d hd
    by_contra hcon
    let D := connectedComponentIn Cᶜ d
    have hDo : IsOpen D := hcl.isOpen_compl.connectedComponentIn
    have hdD : d ∈ D := mem_connectedComponentIn hd
    have hDU : Disjoint D U := disjoint_left.2 fun z hz hzU => by
      have h2 : z ∈ connectedComponentIn Cᶜ u := hUc.subset_connectedComponentIn hu hUC hzU
      have h3 := connectedComponentIn_eq h2
      have h4 := connectedComponentIn_eq hz
      exact hcon (h3 ▸ h4 ▸ hdD)
    have hDU' : closure D ⊆ Uᶜ := closure_minimal (fun z hz h => disjoint_left.1 hDU hz h) hU.isClosed_compl
    have hDne : (closure D ∩ C).Nonempty := by
      by_contra h2
      have h3 : closure D ⊆ D := fun z hz => by
        have hzC : z ∈ Cᶜ := fun h => h2 ⟨z, hz, h⟩
        have h4 : IsOpen (connectedComponentIn Cᶜ z) := hcl.isOpen_compl.connectedComponentIn
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hz _ h4 (mem_connectedComponentIn hzC)
        have h5 := connectedComponentIn_eq hy1
        have h6 := connectedComponentIn_eq hy2
        show z ∈ connectedComponentIn Cᶜ d
        rw [h6, ← h5]; exact mem_connectedComponentIn hzC
      have h7 : IsClopen D := ⟨isClosed_of_closure_subset h3, hDo⟩
      rcases isClopen_iff.1 h7 with h | h
      · rw [h] at hdD; exact hdD
      · exact connectedComponentIn_subset _ _ (h ▸ mem_univ a : a ∈ D) haC
    exact hd (hmax _ isPreconnected_connectedComponentIn.closure hDne hDU' (subset_closure hdD))
  rw [h1.antisymm (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- The domain near `S`. -/
structure Dm (S N Ω : Set ℂ) (δ : ℝ) (s : ℂ) : Prop where
  pos : 0 < δ
  opn : IsOpen Ω
  conn : IsConnected Ω
  up : Ω ⊆ H
  sub : Ω ⊆ N
  bdd : Bornology.IsBounded Ω
  sq : QuantumZipper.CA.RMT.HasHoloSqrt Ω
  near : ∀ z ∈ S, H ∩ ball z δ ⊆ Ω
  mem : s ∈ S
  seg : ∀ t ∈ Ioo 0 δ, s + (t : ℂ) * Complex.I ∈ Ω
  out : ∀ t, δ ≤ t → s + (t : ℂ) * Complex.I ∉ Ω

/-- **The domain exists.** -/
theorem exists_dom {S N : Set ℂ} (hS : IsCompact S) (hSc : IsConnected S) (h0 : (0 : ℂ) ∈ S) (hSH : S ⊆ {z | 0 ≤ z.im}) (hSC : IsConnected Sᶜ) (hN : IsOpen N) (hSN : S ⊆ N) :
    ∃ Ω δ s, Dm S N Ω δ s := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 h0)
  obtain ⟨δ₁, hδ₁, hQ⟩ := far_joined (Q := closedBall 0 (R + 1) ∩ Nᶜ) hS hSC hSH ((isCompact_closedBall _ _).inter_right hN.isClosed_compl)
    (disjoint_left.2 fun z hz hs => hz.2 (hSN hs))
  let δ := min δ₁ 1
  have hδ : 0 < δ := lt_min hδ₁ one_pos
  let U := Nr S δ
  let C := connectedComponentIn Uᶜ (-Complex.I)
  have hlow : {z : ℂ | z.im ≤ 0} ⊆ Uᶜ := fun z hz h => by
    obtain ⟨s, -, h1, -⟩ := mem_nr.1 h
    exact absurd (show 0 < z.im from h1) (not_lt.2 hz)
  have hfar : {z : ℂ | R + 1 ≤ ‖z‖} ⊆ Uᶜ := fun z hz h => by
    obtain ⟨s, hs, -, h1⟩ := mem_nr.1 h
    have h2 : dist z s < 1 := h1.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le z s
    have h4 := hR s hs
    have hz : R + 1 ≤ ‖z‖ := hz
    linarith
  have hIl : -Complex.I ∈ {z : ℂ | z.im ≤ 0} := by simp
  have hIU : -Complex.I ∉ U := hlow hIl
  have hUn : U.Nonempty := ⟨(δ / 2 : ℝ) * Complex.I, mem_nr.2 ⟨0, h0, by
    show 0 < ((δ / 2 : ℝ) * Complex.I).im
    rw [Complex.im_ofReal_mul, Complex.I_im]; linarith, by
    rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩⟩
  obtain ⟨hcl, hcon⟩ := fill_conn (C := C) (nr_open S δ) (nr_conn hSc.isPreconnected h0 hSH hδ) hUn hIU rfl
  have hC1 : {z : ℂ | z.im ≤ 0} ∪ {z : ℂ | R + 1 ≤ ‖z‖} ⊆ C := by
    refine IsPreconnected.subset_connectedComponentIn ?_ (Or.inl hIl) (union_subset hlow hfar)
    refine low_conn.union (-((R + 1 : ℝ) : ℂ)) (by simp) ?_ (out_conn (by linarith))
    show R + 1 ≤ ‖-((R + 1 : ℝ) : ℂ)‖
    rw [norm_neg, Complex.norm_real]; exact le_abs_self _
  have hCU : C ⊆ Uᶜ := connectedComponentIn_subset _ _
  obtain ⟨s, hs, hmax⟩ := hS.exists_isMaxOn ⟨0, h0⟩ Complex.continuous_im.continuousOn
  have hsH : 0 ≤ s.im := hSH hs
  have hnear : ∀ z ∈ S, H ∩ ball z δ ⊆ Cᶜ := fun z hz w hw h => hCU h (mem_nr.2 ⟨z, hz, hw⟩)
  have him : ∀ t : ℝ, (s + (t : ℂ) * Complex.I).im = s.im + t := fun t => by rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hhigh : {z : ℂ | s.im + δ ≤ z.im} ⊆ C := by
    have h1 : ({z : ℂ | s.im + δ ≤ z.im} ∪ C) ⊆ C := by
      refine IsPreconnected.subset_connectedComponentIn (x := -Complex.I) ?_ (Or.inr (hC1 (Or.inl hIl))) (union_subset (fun z hz h => ?_) hCU)
      · refine ((convex_halfSpace_im_ge _).isPreconnected).union (((s.im + δ + R + 1 : ℝ) : ℂ) * Complex.I) ?_ (hC1 (Or.inr ?_)) isPreconnected_connectedComponentIn
        · show s.im + δ ≤ (((s.im + δ + R + 1 : ℝ) : ℂ) * Complex.I).im
          rw [Complex.im_ofReal_mul, Complex.I_im]; linarith
        · show R + 1 ≤ ‖((s.im + δ + R + 1 : ℝ) : ℂ) * Complex.I‖
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      · obtain ⟨u, hu, -, h2⟩ := mem_nr.1 h
        have h3 : u.im ≤ s.im := hmax hu
        have h4 := Complex.abs_im_le_norm (z - u)
        rw [← dist_eq_norm, Complex.sub_im, abs_le] at h4
        have hz : s.im + δ ≤ z.im := hz
        linarith [h4.2]
    exact subset_union_left.trans h1
  refine ⟨Cᶜ, δ, s, ⟨hδ, hcl.isOpen_compl, hcon, fun z hz => ?_, fun z hz => ?_, ?_, ?_, hnear, hs, fun t ht => ?_, fun t ht h => ?_⟩⟩
  · by_contra h
    exact hz (hC1 (Or.inl (show z.im ≤ 0 from not_lt.1 h)))
  · by_contra h
    rcases le_total (R + 1) ‖z‖ with h1 | h1
    · exact hz (hC1 (Or.inr h1))
    · exact hz (connectedComponentIn_mono _ (compl_subset_compl.2 (nr_mono S (min_le_left _ _))) (hQ ⟨mem_closedBall_zero_iff.2 h1, h⟩))
  · refine isBounded_ball.subset (t := ball (0 : ℂ) (R + 1)) fun z hz => mem_ball_zero_iff.2 (not_le.1 fun h => hz (hC1 (Or.inr h)))
  · refine QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl hcl.isOpen_compl hcon.isPreconnected fun a ha hb => ?_
    rw [compl_compl] at hb
    have ha : a ∈ C := not_not.1 ha
    have h1 := hb.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn ha subset_rfl)
    obtain ⟨M, hM⟩ := h1.exists_norm_le
    have h2 := hM (((|M| + 1 + R + 1 : ℝ) : ℂ)) (hC1 (Or.inl (by simp)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith [le_abs_self M]
  · refine hnear s hs ⟨?_, ?_⟩
    · show 0 < (s + (t : ℂ) * Complex.I).im
      rw [him]; linarith [ht.1]
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  · refine h (hhigh ?_)
    show s.im + δ ≤ (s + (t : ℂ) * Complex.I).im
    rw [him]; linarith

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
