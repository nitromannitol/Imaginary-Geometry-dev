import IGBlueprint.Lib.PrintedP16CutoffStep10Tools

/-!
# Components cut off by the path: the image of the mark tends to its place

Used for `Step10`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate Uniformity

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

/-- The rest of the path shrinks to `P`: the image of the mark goes to `cis m`. -/
theorem mark_tendsto {e : PlaneRay} {F : ℂ → ℂ} {S uP m : ℝ} (hA : AtCut e F S)
    (hS : Sides e F S uP m)
    (hid : ∀ K : Set ℂ, IsCompact K → K ⊆ closedBall 0 1 → cis uP ∉ K →
      TendstoUniformlyOn (hmap e F) id (𝓝[<] S) (K ∩ D)) :
    Tendsto (fun t => norm e F t (cis (-e.U t - e.X t))) (𝓝[<] S) (𝓝 (cis m)) := by
  obtain ⟨-, hm, hR, hL, hmk⟩ := hS
  -- boundary values of the normalized maps are close to the point, away from the closing end
  have close : ∀ K : Set ℂ, IsCompact K → K ⊆ closedBall 0 1 → cis uP ∉ K → ∀ ε > (0 : ℝ),
      ∀ᶠ t in 𝓝[<] S, ∀ Z w : ℂ, Z ∈ circle → (∀ᶠ x in 𝓝[D] Z, x ∈ K) →
        Tendsto (hmap e F t) (𝓝[D] Z) (𝓝 w) → dist w Z ≤ ε := by
    intro K hK hKb hKP ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hid K hK hKb hKP) ε hε] with t ht Z w hZ hZK hw
    have := neBot_circle hZ
    refine le_of_tendsto (hw.dist (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) ?_
    filter_upwards [hZK, self_mem_nhdsWithin] with x hx hxD
    have h1 := ht x ⟨hx, hxD⟩
    rw [id_eq, dist_comm] at h1
    exact h1.le
  have hIoo : ∀ᶠ t in 𝓝[<] S, t < S := self_mem_nhdsWithin
  have hbd : ∀ t < S, ∀ u y : ℝ, BdryValue (psi e F t) u (cis y) →
      Tendsto (hmap e F t) (𝓝[D] cis u) (𝓝 (norm e F t (cis y))) := by
    intro t ht u y h
    obtain ⟨o, c, -, hc, -, hna⟩ := hA.norm_aut ht
    have h1 : ContinuousAt (norm e F t) (cis y) := by
      rw [hna]
      exact (aut_differentiableAt hc (norm_cis_one y).le).continuousAt
    exact h1.tendsto.comp h
  by_cases hin : m ∈ Ioo uP (uP + fullTurn)
  · have hne : cis m ≠ cis uP := cis_ne_of_sub ⟨by linarith [hin.1], by linarith [hin.2]⟩
    have hr : 0 < dist (cis m) (cis uP) / 2 := by
      have := dist_pos.2 hne
      positivity
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ closedBall (cis m) (dist (cis m) (cis uP) / 2)) :=
      (isCompact_closedBall _ _).inter_right isClosed_closedBall
    have hKP : cis uP ∉ closedBall (0 : ℂ) 1 ∩
        closedBall (cis m) (dist (cis m) (cis uP) / 2) := fun h => by
      have h1 := mem_closedBall.1 h.2
      rw [dist_comm] at h1
      linarith
    filter_upwards [close _ hK inter_subset_left hKP (ε / 2) (half_pos hε), hmk hin, hIoo]
      with t h1 h2 ht
    have h3 := hbd t ht m _ h2
    refine (h1 (cis m) _ (cis_on_circle m) ?_ h3).trans_lt (half_lt_self hε)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (cis m) hr)] with x hx hxb
    exact ⟨ball_subset_closedBall hx, ball_subset_closedBall hxb⟩
  · have hcm : cis m = cis uP := by
      rcases hm.1.lt_or_eq with h | h
      · rcases hm.2.lt_or_eq with h' | h'
        · exact absurd ⟨h, h'⟩ hin
        · rw [h']
          unfold cis fullTurn
          push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · rw [h]
    rw [hcm]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hp := Real.pi_gt_three
    obtain ⟨η, hη, hη1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 3 :=
      ⟨min 1 (ε / 3), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
    have hft : fullTurn = 2 * π := rfl
    obtain ⟨α, hα⟩ : ∃ a : ℝ, a = uP + η := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ a : ℝ, a = uP + fullTurn - η := ⟨_, rfl⟩
    have hαβ : α ≤ β := by rw [hα, hβ, hft]; linarith
    -- the arc without the closing end carries one of the two sides
    obtain ⟨I, hI, hon⟩ : ∃ I : ℝ → Set ℝ, (∀ t, I t = rightArc e t ∨ I t = leftArc e t) ∧
        ∀ᶠ t in 𝓝[<] S, OnArc e F S t (Icc α β) (I t) := by
      have hends : m = uP ∨ m = uP + fullTurn := by
        rcases hm.1.lt_or_eq with h | h
        · rcases hm.2.lt_or_eq with h' | h'
          · exact absurd ⟨h, h'⟩ hin
          · exact Or.inr h'
        · exact Or.inl h.symm
      rcases hends with h | h
      · exact ⟨leftArc e, fun _ => Or.inr rfl,
          hL α β (by rw [h, hα]; linarith) hαβ (by rw [hβ]; linarith)⟩
      · exact ⟨rightArc e, fun _ => Or.inl rfl,
          hR α β (by rw [hα]; linarith) hαβ (by rw [h, hβ]; linarith)⟩
    have hδ : 0 < (1 - Real.cos η) / 2 := by
      have h1 : Real.cos η < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hη
      rw [Real.cos_zero] at h1
      linarith
    obtain ⟨K, hKdef⟩ : ∃ K : Set ℂ, K = closedBall 0 1 ∩
        {x | (x * conj (cis uP)).re ≤ 1 - (1 - Real.cos η) / 2} := ⟨_, rfl⟩
    have hre : Continuous fun x : ℂ => (x * conj (cis uP)).re :=
      Complex.continuous_re.comp (continuous_id.mul continuous_const)
    have hK : IsCompact K := by
      rw [hKdef]
      exact (isCompact_closedBall _ _).inter_right (isClosed_le hre continuous_const)
    have hKP : cis uP ∉ K := fun h => by
      rw [hKdef] at h
      have h1 : (cis uP * conj (cis uP)).re ≤ 1 - (1 - Real.cos η) / 2 := h.2
      rw [Complex.mul_conj', norm_cis_one] at h1
      norm_num at h1
      linarith
    have harg : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
    obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 harg η hη
    obtain ⟨κ, hκ, hκr, hκ1⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < r ∧ κ < 1 :=
      ⟨min r 1 / 2, by have := lt_min hr one_pos; positivity,
        by linarith [min_le_left r 1, lt_min hr one_pos],
        by linarith [min_le_right r 1, lt_min hr one_pos]⟩
    filter_upwards [close K hK (hKdef ▸ inter_subset_left) hKP κ hκ, hon, hIoo] with t hcl ho ht
    obtain ⟨-, x, hxc, -, hx⟩ := ho
    obtain ⟨o, c, hon1, hc, -, hna⟩ := hA.norm_aut ht
    obtain ⟨b, hb⟩ : ∃ f : ℝ → ℂ, f = fun u => norm e F t (cis (x u)) := ⟨_, rfl⟩
    have hbn : ∀ u, ‖b u‖ = 1 := fun u => by
      rw [hb]
      dsimp only
      rw [hna]
      exact aut_one hon1 hc (norm_cis_one _)
    have hclose : ∀ u ∈ Icc α β, dist (b u) (cis u) ≤ κ := by
      intro u hu
      have h1 := hbd t ht u (x u) (hx u hu).2.1
      rw [hb]
      refine hcl (cis u) _ (cis_on_circle u) ?_ h1
      have h2 : (cis u * conj (cis uP)).re < 1 - (1 - Real.cos η) / 2 := by
        have h3 : (cis u * conj (cis uP)).re = Real.cos (u - uP) := by
          have h4 : cis u * conj (cis uP) = Complex.exp (((u - uP : ℝ) : ℂ) * Complex.I) := by
            unfold cis
            rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
              Complex.conj_I]
            push_cast
            ring_nf
          rw [h4, Complex.exp_ofReal_mul_I_re]
        have h5 : Real.cos (u - uP) ≤ Real.cos η := by
          have h6 : η ≤ u - uP := by have := hu.1; rw [hα] at this; linarith
          have h7 : u - uP ≤ 2 * π - η := by have := hu.2; rw [hβ, hft] at this; linarith
          rcases le_total (u - uP) π with h8 | h8
          · exact Real.cos_le_cos_of_nonneg_of_le_pi hη.le h8 h6
          · rw [← Real.cos_two_pi_sub (u - uP)]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hη.le (by linarith) (by linarith)
        have h9 : Real.cos η < 1 := by linarith
        rw [h3]
        linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt hre continuous_const).mem_nhds h2)] with z hz hz2
      rw [hKdef]
      exact ⟨ball_subset_closedBall hz, le_of_lt (show (z * conj (cis uP)).re < _ from hz2)⟩
    obtain ⟨w, hw⟩ : ∃ f : ℝ → ℂ, f = fun u => b u * cis (-u) := ⟨_, rfl⟩
    have hwn : ∀ u, ‖w u‖ = 1 := fun u => by
      rw [hw]
      dsimp only
      rw [norm_mul, hbn, norm_cis_one, one_mul]
    have hw1 : ∀ u ∈ Icc α β, dist (w u) 1 ≤ κ := fun u hu => by
      have h1 : w u - 1 = (b u - cis u) * cis (-u) := by
        rw [hw]
        dsimp only
        rw [sub_mul, cis_mul_neg]
      rw [dist_eq_norm, h1, norm_mul, norm_cis_one, mul_one, ← dist_eq_norm]
      exact hclose u hu
    have hwa : ∀ u ∈ Icc α β, |(w u).arg| < η := fun u hu => by
      have h1 := hr' ((hw1 u hu).trans_lt hκr)
      rwa [Complex.arg_one, Real.dist_eq, sub_zero] at h1
    have hbc : ContinuousOn b (Icc α β) := by
      rw [hb, hna]
      intro u hu
      have h1 : ContinuousAt (aut o c) (cis (x u)) :=
        (aut_differentiableAt hc (norm_cis_one _).le).continuousAt
      exact h1.comp_continuousWithinAt (f := fun v => cis (x v))
        ((cont_cis.comp_continuousOn hxc) u hu)
    have hθc : ContinuousOn (fun u => u + (w u).arg) (Icc α β) := by
      refine continuousOn_id.add fun u hu => ?_
      have h1 : w u ∈ Complex.slitPlane := by
        have h2 := one_sub_mem_slit (u := 1 - w u) (by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact (hw1 u hu).trans_lt hκ1)
        rwa [sub_sub_cancel] at h2
      have h3 : ContinuousWithinAt w (Icc α β) u := by
        rw [hw]
        exact (hbc u hu).mul (cont_cis.comp continuous_neg).continuousWithinAt
      exact (Complex.continuousAt_arg h1).comp_continuousWithinAt h3
    have hmiss : ∀ v ∈ Icc (uP + 2 * η) (uP + fullTurn - 2 * η),
        cis v ≠ norm e F t (cis (-e.U t - e.X t)) := by
      intro v hv hcontra
      have h1 : v ∈ Icc (α + (w α).arg) (β + (w β).arg) := by
        have h2 := abs_lt.1 (hwa α ⟨le_rfl, hαβ⟩)
        have h3 := abs_lt.1 (hwa β ⟨hαβ, le_rfl⟩)
        constructor
        · have := hv.1
          rw [hα] at h2 ⊢
          linarith [h2.2]
        · have := hv.2
          rw [hβ] at h3 ⊢
          linarith [h3.1]
      obtain ⟨u, hu, huv⟩ := intermediate_value_Icc hαβ hθc h1
      have h4 : cis v = b u := by
        have h5 : cis (w u).arg = w u := by
          have h6 := Complex.norm_mul_exp_arg_mul_I (w u)
          rwa [hwn, Complex.ofReal_one, one_mul] at h6
        have h7 : cis v = cis u * cis (w u).arg := by
          rw [← huv]
          unfold cis
          rw [← Complex.exp_add]
          push_cast
          ring_nf
        rw [h7, h5, hw]
        dsimp only
        rw [mul_left_comm, cis_mul_neg, mul_one]
      have hX : e.X t ∈ Icc 0 fullTurn := (hA.1.2.2.2 t ht.le).1
      have h8 : cis (x u) ≠ cis (-e.U t - e.X t) := by
        refine cis_ne_of_sub ?_
        have h9 := (hx u hu).1
        rcases hI t with h10 | h10 <;> rw [h10] at h9
        · have h11 : x u ∈ Ioo (-e.U t) (-e.U t + fullTurn - e.X t) := h9
          exact ⟨by linarith [h11.1, hX.1], by linarith [h11.2]⟩
        · have h11 : x u ∈ Ioo (-e.U t - e.X t) (-e.U t) := h9
          exact ⟨by linarith [h11.1], by linarith [h11.2, hX.2]⟩
      apply h8
      refine aut_injOn hon1 hc (mem_closedBall_zero_iff.2 (norm_cis_one _).le)
        (mem_closedBall_zero_iff.2 (norm_cis_one _).le) ?_
      rw [← hna]
      rw [hb] at h4
      exact h4.symm.trans hcontra
    obtain ⟨mk, hmk'⟩ : ∃ z : ℂ, z = norm e F t (cis (-e.U t - e.X t)) := ⟨_, rfl⟩
    rw [← hmk'] at hmiss ⊢
    have hmkn : ‖mk‖ = 1 := by
      rw [hmk', hna]
      exact aut_one hon1 hc (norm_cis_one _)
    obtain ⟨μ, hμ⟩ : ∃ a : ℝ, a = (mk * cis (-uP)).arg := ⟨_, rfl⟩
    have hmkμ : mk = cis (uP + μ) := by
      have h1 : ‖mk * cis (-uP)‖ = 1 := by rw [norm_mul, hmkn, norm_cis_one, one_mul]
      have h2 : cis μ = mk * cis (-uP) := by
        have h3 := Complex.norm_mul_exp_arg_mul_I (mk * cis (-uP))
        rw [h1, Complex.ofReal_one, one_mul] at h3
        rw [hμ]
        exact h3
      have h4 : cis (uP + μ) = cis uP * cis μ := by
        unfold cis
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      rw [h4, h2, mul_left_comm, cis_mul_neg, mul_one]
    have hμπ : -π < μ ∧ μ ≤ π := hμ ▸ ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hμη : |μ| < 2 * η := by
      by_contra hn
      rcases le_abs.1 (not_lt.1 hn) with h | h
      · exact hmiss (uP + μ) ⟨by linarith, by rw [hft]; linarith [hμπ.2]⟩ hmkμ.symm
      · refine hmiss (uP + μ + fullTurn) ⟨by rw [hft]; linarith [hμπ.1], by linarith⟩ ?_
        rw [hmkμ]
        unfold cis fullTurn
        push_cast
        rw [add_mul _ (2 * (π : ℂ)), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h1 : mk - cis uP = cis uP * (Complex.exp (Complex.I * (μ : ℂ)) - 1) := by
      rw [hmkμ, mul_sub, mul_one]
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [dist_eq_norm, h1, norm_mul, norm_cis_one, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := μ)).trans_lt ?_
    rw [Real.norm_eq_abs]
    linarith

/-! ## The limit -/

end IGBlueprint.PrintedIV.Cutoff
