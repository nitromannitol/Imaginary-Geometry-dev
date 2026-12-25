import IGBlueprint.Lib.PrintedP16CutoffA
import IGBlueprint.Lib.PrintedP16CutoffNorm

/-!
# Components cut off by the path: the closing end

`closingEnd : ClosingEnd`. Suppose that the end `cis uP` of the two sides is a good point. If the
mark lies strictly inside, the points just before `cis uP` are on the left and those just after it
on the right, against the order of the angles. If the mark is one of the ends, all points of the
circle are good at one time; then `psi` maps the disk onto the disk and there is no place for the
rest of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

theorem circle_angle (a : ℝ) {x : ℂ} (hx : x ∈ circle) : ∃ v ∈ Ico a (a + fullTurn), cis v = x := by
  have h1 := Complex.norm_mul_exp_arg_mul_I x
  rw [mem_sphere_zero_iff_norm.1 hx, Complex.ofReal_one, one_mul] at h1
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico fullTurn_pos x.arg a
  refine ⟨_, hk, ?_⟩
  rw [zsmul_eq_mul, ← cis_add_int _ k, sub_add_cancel]
  exact h1

/-- Points of the circle near `cis u` have angles near `u`. -/
theorem near_angle (u : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ M : Set ℂ, IsOpen M ∧ cis u ∈ M ∧ ∀ x ∈ M ∩ circle, ∃ v ∈ Icc (u - d) (u + d), cis v = x := by
  refine ⟨(cis '' Icc (u + d) (u + fullTurn - d))ᶜ,
    (isCompact_Icc.image cont_cis).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨w, hw, hwu⟩
    exact cis_ne (by linarith [hw.1]) (by linarith [hw.2]) hwu
  · rintro x ⟨hxM, hxc⟩
    obtain ⟨v, hv, rfl⟩ := circle_angle (u - d) hxc
    refine ⟨v, ⟨hv.1, not_lt.1 fun h => hxM ⟨v, ⟨h.le, by linarith [hv.2]⟩, rfl⟩⟩, rfl⟩

/-- Inner points of an arc of `OnArc` are good. -/
theorem OnArc.good {e : PlaneRay} {F : ℂ → ℂ} {S t u d : ℝ} {I : Set ℝ} (hd : 0 < d)
    (h : OnArc e F S t (Icc (u - d) (u + d)) I) : cis u ∈ good e F S t := by
  obtain ⟨⟨N, G, hN, hJN, hG, -, hE⟩, x, -, -, hx⟩ := h
  obtain ⟨M, hM, huM, hMc⟩ := near_angle u hd
  have hval : ∀ v ∈ Icc (u - d) (u + d), G (cis v) = cis (x v) := fun v hv =>
    bdry_unique (tendsto_ext hN hG hE (hJN (mem_image_of_mem _ hv))) (hx v hv).2.1
  have hu : u ∈ Icc (u - d) (u + d) := ⟨by linarith, by linarith⟩
  refine ⟨cis_on_circle u, N ∩ M, G, hN.inter hM, ⟨hJN (mem_image_of_mem _ hu), huM⟩,
    hG.mono inter_subset_left, hE.mono (inter_subset_inter_left _ inter_subset_left), ?_, ?_⟩
  · rintro y ⟨⟨-, hyM⟩, hyc⟩
    obtain ⟨v, hv, rfl⟩ := hMc y ⟨hyM, hyc⟩
    rw [hval v hv]; exact cis_on_circle _
  · rw [hval u hu]; exact (hx u hu).2.2

/-- Before the cut some point of the circle is not good. -/
theorem not_all_good {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S)
    (hall : ∀ Z ∈ circle, Z ∈ good e F S t) : False := by
  have hd := h.psi_diff ht
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have ho : IsOpen (psi e F t '' D) := by
    have han : AnalyticOnNhd ℂ (psi e F t) D := hd.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
    · have h2 : (1 / 2 : ℂ) ∈ D := mem_D.2 (by norm_num)
      have := h.psi_inj ht h2 h0 ((hw _ h2).trans (hw _ h0).symm)
      norm_num at this
    · exact ho D subset_rfl isOpen_ball
  have hsub : D ⊆ psi e F t '' D := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset ho
      ⟨psi e F t 0, mem_D.2 (h.psi_mem ht h0).1.1, mem_image_of_mem _ h0⟩ ?_
    rintro y ⟨hy, hyD⟩
    obtain ⟨w, hw, hwy⟩ := mem_closure_iff_seq_limit.1 hy
    choose x hxD hxw using hw
    obtain ⟨a, ha, φ, hφ, hxa⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      fun n => ball_subset_closedBall (hxD n)
    have hlim : Tendsto (fun n => psi e F t (x (φ n))) atTop (𝓝 y) := by
      simp only [hxw]; exact hwy.comp hφ.tendsto_atTop
    have hin : Tendsto (fun n => x (φ n)) atTop (𝓝[D] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hxa, Eventually.of_forall fun n => hxD _⟩
    rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with h1 | h1
    · have haD : a ∈ D := mem_D.2 h1
      exact ⟨a, haD, tendsto_nhds_unique ((hd.continuousOn a haD).tendsto.comp hin) hlim⟩
    · have hac : a ∈ circle := mem_sphere_zero_iff_norm.2 h1
      obtain ⟨-, N, G, hN, haN, hG, hE, hG1, -⟩ := hall a hac
      have h2 : G a = y := tendsto_nhds_unique ((tendsto_ext hN hG hE haN).comp hin) hlim
      have h3 := mem_sphere_zero_iff_norm.1 (hG1 a ⟨haN, hac⟩)
      rw [h2] at h3
      exact absurd h3 (mem_D.1 hyD).ne
  obtain ⟨z, hz⟩ := (k2 e F S t h ht).2.1.nonempty
  obtain ⟨y, hyr, hyD⟩ := closure_nonempty_iff.1 ⟨z, restDense e S t h.1 ht hz⟩
  obtain ⟨x, hx, rfl⟩ := hsub hyD
  exact h.psi_not_rest ht hx hyr

theorem closingEnd : ClosingEnd := by
  rintro e F S uP m uQ h ⟨-, ⟨hm1, hm2⟩, hr, hl, -⟩ hgood
  by_contra hne
  obtain ⟨t₀, ht₀, hP⟩ := hgood _ (cis_on_circle uP) hne
  by_cases hm : uP < m ∧ m < uP + fullTurn
  · -- the order around `cis uP` is wrong
    obtain ⟨d₀, hd₀, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (good_nhds h ht₀ hP)
    obtain ⟨d, hd, hd'⟩ := exists_between
      (lt_min hd₀ (lt_min (sub_pos.2 hm.1) (sub_pos.2 hm.2)))
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hd'
    obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
    obtain ⟨t, ⟨hR, hL⟩, ht⟩ := (((hr (uP + d) (uP + d) (by linarith) le_rfl (by linarith)).and
      (hl (uP - d + fullTurn) (uP - d + fullTurn) (by linarith) le_rfl (by linarith))).and
      (Ioo_mem_nhdsLT ht₀)).exists
    have hsR := hR.seen ⟨le_rfl, le_rfl⟩
    obtain ⟨y, hy, hyv⟩ := hL.seen ⟨le_rfl, le_rfl⟩
    have hsL : SeenIn e F t (uP - d) (leftArc e t) :=
      ⟨y, hy, by rw [BdryValue, cis_add_turn] at hyv; exact hyv⟩
    obtain ⟨-, θ, -, hθm, hθ⟩ := arc_theta h ht.2 (show uP - d ≤ uP + d by linarith)
      (by linarith) fun u hu => k3 e F S t₀ t h ht.1.le ht.2 (hball (by
        rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    have hα : uP - d ∈ Icc (uP - d) (uP + d) := ⟨le_rfl, by linarith⟩
    have hβ : uP + d ∈ Icc (uP - d) (uP + d) := ⟨by linarith, le_rfl⟩
    have h4 := cut_lt (hθ _ hα).1 (hθ _ hα).2.1 hsL
    have h5 := lt_cut (hθ _ hβ).1 (hθ _ hβ).2.1 hsR
    exact lt_asymm (h4.trans (hθm hα hβ (by linarith))) h5
  · -- all points are good at one time
    have harc : ∀ α β, uP < α → α ≤ β → β < uP + fullTurn →
        ∃ t < S, ∃ I, OnArc e F S t (Icc α β) I := fun α β hα hαβ hβ => by
      have hS : ∀ᶠ t in 𝓝[<] S, t < S := self_mem_nhdsWithin
      rcases hm1.eq_or_lt with h1 | h1
      · obtain ⟨t, ht, hts⟩ := ((hl α β (h1 ▸ hα) hαβ hβ).and hS).exists
        exact ⟨t, hts, _, ht⟩
      · have h2 : m = uP + fullTurn := le_antisymm hm2 (not_lt.1 fun h2 => hm ⟨h1, h2⟩)
        obtain ⟨t, ht, hts⟩ := ((hr α β hα hαβ (h2 ▸ hβ)).and hS).exists
        exact ⟨t, hts, _, ht⟩
    have hpt : ∀ u ∈ Icc uP (uP + fullTurn), ∃ t < S, cis u ∈ good e F S t := fun u hu => by
      rcases hu.1.eq_or_lt with h1 | h1
      · exact ⟨t₀, ht₀, h1 ▸ hP⟩
      rcases hu.2.eq_or_lt with h2 | h2
      · exact ⟨t₀, ht₀, by rw [h2, cis_add_turn]; exact hP⟩
      obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
      obtain ⟨h3, h4⟩ := lt_min_iff.1 hd'
      obtain ⟨t, ht, I, hI⟩ := harc (u - d) (u + d) (by linarith) (by linarith) (by linarith)
      exact ⟨t, ht, hI.good hd⟩
    obtain ⟨t, ht, hg⟩ := common_time h hpt
    refine not_all_good h ht fun Z hZ => ?_
    obtain ⟨v, hv, rfl⟩ := circle_angle uP hZ
    exact hg v ⟨hv.1, hv.2.le⟩

end IGBlueprint.PrintedIV.Cutoff
