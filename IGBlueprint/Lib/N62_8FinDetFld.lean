import IGBlueprint.Lib.N62_8FinDetGrm
import IGBlueprint.Lib.N43_1FinPre
import IGBlueprint.Lib.N14_1Law
import IGBlueprint.Lib.N28_2P2bInlay

/-!
# Node 62.8: the fields through the germ after the restart

`cap_active`: the field read by the cap is the restarted field read by the germ, up to a whole number of turns.
`zero_turn`: this number is zero, since both fields have the same boundary height next to the opening.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

variable {a b : Stage} {τ : ℝ≥0} {k : ℝ} {T G ϑ : ℂ → ℂ} {ψ : ℂ → ℝ}

theorem argOf_exp (l : ℂ) : ArgOf l.im (Complex.exp l) := by
  have e : Complex.exp l = ((Real.exp l.re : ℝ) : ℂ) * cis l.im := by
    unfold cis; rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hc := Real.exp_pos l.re
  rw [e]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (by unfold cis; exact Complex.exp_ne_zero _), ?_⟩
  rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]

theorem cap_active (R₀ : N43_1Fin.Rst a b τ) (g : HField) (hGd : DifferentiableOn ℂ G (halfDisk 2))
    (hGi : InjOn G (halfDisk 2)) (hGH : MapsTo G (halfDisk 2) H) (hϑ : ContinuousOn ϑ (halfDisk 2))
    (hϑe : ∀ z ∈ halfDisk 2, Complex.exp (ϑ z) = deriv G z) (hT : ∀ z ∈ halfDisk 2, T z = a.unzip τ (G z))
    (hψ : ContinuousOn ψ (halfDisk 2)) (hψa : ∀ z ∈ halfDisk 2, ArgOf (ψ z) (deriv T z)) :
    ∃ n : ℤ, coordField (hCap 2) T ψ (chi k) g =
      coordField (hCap 2) G (fun z => (ϑ z).im + n * fullTurn) (chi k) (a.active k g τ) := by
  set M : ℂ → ℝ := fun z => -N37_3.logTerm a.toDrive.realDriver τ z with hM
  obtain ⟨hMc, hMa⟩ := R₀.lift
  have ho : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hdT : ∀ z ∈ halfDisk 2, deriv T z = deriv (a.unzip τ) (G z) * deriv G z := fun z hz => by
    have h1 : T =ᶠ[𝓝 z] a.unzip τ ∘ G := by filter_upwards [ho.mem_nhds hz] with v hv using hT v hv
    rw [h1.deriv_eq]
    exact deriv_comp z (R₀.unzip_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hGH hz)))
      (hGd.differentiableAt (ho.mem_nhds hz))
  have hD : ContinuousOn (fun z => ψ z - ((ϑ z).im + M (G z))) (halfDisk 2) :=
    hψ.sub ((Complex.continuous_im.comp_continuousOn hϑ).add (hMc.comp hGd.continuousOn hGH))
  have hDi : ∀ z ∈ halfDisk 2, ∃ j : ℤ, ψ z - ((ϑ z).im + M (G z)) = j * fullTurn := fun z hz => by
    refine N27_3Fin.argOf_diff (hψa z hz) ?_
    rw [hdT z hz, ← hϑe z hz, add_comm]
    exact N27_3Fin.argOf_mul (hMa _ (hGH hz)) (argOf_exp _)
  have hz₀ : Complex.I ∈ halfDisk 2 := ⟨show 0 < Complex.I.im by simp, by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num⟩
  obtain ⟨n, hn⟩ := hDi _ hz₀
  refine ⟨n, ?_⟩
  have hc : ∀ z ∈ halfDisk 2, ψ z = (ϑ z).im + M (G z) + n * fullTurn := fun z hz => by
    have h1 := N29_1.connected_turn_constant half_pre hD hDi hz hz₀
    rw [hn] at h1
    linarith
  rw [← cap_pts 2] at hGd hGi hGH hϑ hT hc
  have hp : points hWin = H := rfl
  unfold coordField Stage.active
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap 2) (f := a.unzip τ) (g := G)
    (a := fun z => chi k * N37_3.logTerm a.toDrive.realDriver τ z) (b := fun z => -chi k * ((ϑ z).im + n * fullTurn))
    (by rw [hp]; exact R₀.unzip_diff) (by rw [hp]; exact R₀.unzip_inj)
    (by rw [hp]; exact fun z hz => QuantumZipper.RS.fwdMapInv_mem_H R₀.drv.1 R₀.drv.2 τ.coe_nonneg hz)
    (by rw [hp]; exact ((N37_3.continuousOn_logTerm R₀.drv.1 R₀.drv.2 τ.coe_nonneg).const_mul _)) hGd hGi
    (by rw [hp]; exact hGH) (((Complex.continuous_im.comp_continuousOn hϑ).add continuousOn_const).const_mul _) g
  refine Eq.trans ?_ h1.symm
  refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => hT z hz) fun z hz => ?_
  rw [hc z hz]
  simp only [hM]; ring

theorem cum_one (s : Side) (q : ℝ) {r : ℝ} (hr : 0 ≤ r) : (Word.one s 0 q).cum s r = q := by
  cases s
  · show (∑ i : Fin 1, if |([((0 : ℝ), q)].get i).1| ≤ r then ([((0 : ℝ), q)].get i).2 else 0) = q
    simp [hr]
  · show (∑ i : Fin 1, if |([((0 : ℝ), q)].get i).1| ≤ r then ([((0 : ℝ), q)].get i).2 else 0) = q
    simp [hr]

/-- **No turn at the opening.** -/
theorem zero_turn (hk : flowing k) {s : Side} {q : ℝ} {g₁ g₂ : HField} {w₂ : Word} {n : ℤ}
    (hr₁ : Reads k (Word.one s 0 q) g₁) (hr₂ : Reads k w₂ g₂) (hq : w₂.cum s 0 = q)
    (hGd : DifferentiableOn ℂ G (ball 0 2)) (hGi : InjOn G (ball 0 2)) (hG0 : G 0 = 0) (hGH : MapsTo G (halfDisk 2) H)
    (hGr : ∀ x : ℝ, |x| < 2 → (G x).im = 0 ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re)
    (hGl : ∀ z ∈ ball (0 : ℂ) 2, z.im < 0 → (G z).im < 0) (hϑ : DifferentiableOn ℂ ϑ (ball 0 2))
    (hϑr : ∀ x : ℝ, |x| < 2 → (ϑ x).im = 0)
    (hf : restrictField (hCap 2) g₁ = coordField (hCap 2) G (fun z => (ϑ z).im + n * fullTurn) (chi k) g₂) : n = 0 := by
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hbx : ∀ {r : ℝ} (x : ℝ), (x : ℂ) ∈ ball (0 : ℂ) r ↔ |x| < r := fun x => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  -- the reading of the second field
  obtain ⟨ε₁, hε₁, hcum⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 (N14_1.eventually_cum_zero w₂ s))
  replace hε₁ : 0 < ε₁ := hε₁
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hR₂ : OpenReading w₂ s {y | s.sign * y ∈ Ioo 0 ε₁} q := by
    refine ⟨isOpen_Ioo.preimage (by fun_prop), ⟨⟨s.sign * (ε₁ / 2), ?_⟩, ?_⟩, fun y hy => hy.1, fun y hy => ?_⟩
    · show s.sign * (s.sign * (ε₁ / 2)) ∈ Ioo 0 ε₁
      rw [← mul_assoc, hsq, one_mul]; exact ⟨half_pos hε₁, half_lt_self hε₁⟩
    · exact ((convex_Ioo 0 ε₁).is_linear_preimage (IsLinearMap.isLinearMap_smul s.sign)).isPreconnected
    · have h1 : |y| = s.sign * y := by
        have h2 : 0 < s.sign * y := hy.1
        cases s <;> simp only [Side.sign, one_mul, neg_mul, neg_pos] at h2 ⊢
        · exact abs_of_neg h2
        · exact abs_of_pos h2
      rw [h1, ← hq]; exact hcum hy
  have hb₂ := hr₂ _ _ _ hR₂
  have hR₁ : OpenReading (Word.one s 0 q) s s.ray q := by
    refine ⟨isOpen_lt continuous_const (by fun_prop), ⟨⟨s.sign, ?_⟩, ?_⟩, Subset.rfl, fun y _ => ?_⟩
    · show 0 < s.sign * s.sign; rw [hsq]; exact one_pos
    · exact ((convex_Ioi (0 : ℝ)).is_linear_preimage (IsLinearMap.isLinearMap_smul s.sign)).isPreconnected
    · exact cum_one s q (abs_nonneg _)
  have hb₁ := hr₁ _ _ _ hR₁
  -- the germ
  have h02 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self two_pos
  obtain ⟨δ, hδ, hδ2, hre⟩ : ∃ δ > 0, δ ≤ 2 ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 < (deriv G z).re := by
    have h1 : ContinuousAt (fun z => (deriv G z).re) 0 := Complex.continuous_re.continuousAt.comp
      ((hGd.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h02))
    have h2 : 0 < (deriv G 0).re := by have := (hGr 0 (by simp)).2.2; rwa [hz] at this
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (lt_mem_nhds h2))
    exact ⟨min δ 2, lt_min hδ two_pos, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub := ball_subset_ball (x := (0 : ℂ)) hδ2
  obtain ⟨Ψ, r, ρ, hr, hrδ, hg⟩ := N59_2Fin.exists_germ (G := G) (p := 0) hδ
    ⟨by rw [hz]; exact hGd.mono hsub, fun x hx => (hGr x (((hbx x).1 (by rwa [hz] at hx)).trans_le hδ2)).1⟩
    (by rw [hz]; exact fun z h => hGl z (hsub h)) (by rwa [hz])
  have hG0' : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [hz, hG0]; rfl
  rw [hG0'] at hg
  have hρ : 0 < ρ := by
    have := hg.maps (mem_ball_self (x := ((0 : ℝ) : ℂ)) hr)
    exact dist_nonneg.trans_lt (mem_ball.1 this)
  set ε' := min (min ε₁ (ρ / 2)) 1 with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hε₁ (half_pos hρ)) one_pos
  have hε'ρ : ε' < ρ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  obtain ⟨ε, hε, hεr, hm⟩ : ∃ ε > 0, ε ≤ r ∧ MapsTo G (ball 0 ε) (ball 0 ε') := by
    have h1 := (hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds h02)).tendsto
    rw [hG0] at h1
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds 0 hε'0))
    exact ⟨min e r, lt_min he hr, min_le_right _ _, fun z hz => h2 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hε2 : ε ≤ 2 := hεr.trans (hrδ.trans hδ2)
  have hcp : ∀ e : ℝ, points (hCap e) = ball ((0 : ℝ) : ℂ) e ∩ H := fun e => by
    rw [cap_pts, halfDisk, inter_comm, Complex.ofReal_zero]
  have hcw : ∀ e : ℝ, hCap e ≤ hWin := fun e z h => by
    have h1 : z ∈ points (hCap e) := h
    rw [hcp] at h1; exact h1.2
  have hc2 : hCap ε ≤ hCap 2 := fun z h => by
    have h1 : z ∈ points (hCap ε) := h
    show z ∈ points (hCap 2)
    rw [cap_pts] at h1 ⊢; exact ⟨h1.1, ball_subset_ball hε2 h1.2⟩
  set A : ℂ → ℝ := fun z => (ϑ z).im + n * fullTurn with hA
  have hAc : ContinuousOn A (ball 0 2) :=
    (Complex.continuous_im.comp_continuousOn hϑ.continuousOn).add continuousOn_const
  have hsr : ball (0 : ℂ) r ⊆ ball 0 2 := ball_subset_ball (hrδ.trans hδ2)
  have hside : ∀ {e : ℝ}, ∀ y ∈ {y : ℝ | s.sign * (y - 0) ∈ Ioo 0 e}, y ∈ Ioo (0 - e) (0 + e) := fun y hy => by
    have h1 : s.sign * (y - 0) ∈ Ioo 0 _ := hy
    cases s <;> simp only [Side.sign] at h1 <;> constructor <;> linarith [h1.1, h1.2]
  have k2 := N59_2Fin.bv_transport hg hεr hε'ρ (by rwa [hz]) (hcp ε) (hcp ε')
    (β := fun z => -chi k * A z) (β₀ := -chi k * (n * fullTurn))
    (by rw [hz]; exact (hAc.mono hsr).const_mul _)
    (fun x hx => by
      rw [hz] at hx
      simp only [hA, hϑr x ((hbx x).1 (hsr hx)), zero_add]) (s := s)
    (bv_restrict (hcw ε') (hcp ε') hb₂ (fun y hy => by
      have h1 : s.sign * (y - 0) ∈ Ioo 0 ε' := hy
      rw [sub_zero] at h1
      exact ⟨h1.1, h1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩) hside)
  have hsε : halfDisk ε ⊆ ball (0 : ℂ) 2 := fun z h => ball_subset_ball hε2 h.2
  have e1 : pullAdd (hCap ε) G (fun z => -chi k * A z) (restrictField (hCap ε') g₂) = restrictField (hCap ε) g₁ := by
    have h1 := N14_1.coordField_restrict_ambient (V := hCap ε) (M := hCap ε') (hcw ε') (f := G) (a := A) (chi k)
      (by rw [cap_pts]; exact hGd.mono hsε) (by rw [cap_pts]; exact hGi.mono hsε)
      (by rw [cap_pts, cap_pts]; exact fun z h => ⟨hGH ⟨h.1, ball_subset_ball hε2 h.2⟩, hm h.2⟩)
      (by rw [cap_pts]; exact hAc.mono hsε) g₂
    refine Eq.trans h1 ?_
    rw [← N21_2.restrictField_trans hc2 (hcw 2), hf]
    exact (N21_2.restrictField_pullAdd hc2 (by rw [cap_pts]; exact hGd.mono fun z h => h.2)
      (by rw [cap_pts]; exact hGi.mono fun z h => h.2)
      (by rw [cap_pts]; exact fun z h => by exact hGH h)
      (by rw [cap_pts]; exact (hAc.mono fun z h => h.2).const_mul _) g₂).symm
  rw [e1] at k2
  have k1 := bv_restrict (hcw ε) (hcp ε) hb₁ (I := {y | s.sign * (y - 0) ∈ Ioo 0 ε}) (fun y hy => by
    have h1 : s.sign * (y - 0) ∈ Ioo 0 ε := hy
    rw [sub_zero] at h1; exact h1.1) hside
  have h1 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop))
    ⟨s.sign * (ε / 2), by show s.sign * (s.sign * (ε / 2) - 0) ∈ Ioo 0 ε; rw [sub_zero, ← mul_assoc, hsq, one_mul]; exact ⟨half_pos hε, half_lt_self hε⟩⟩ k1 k2
  have h2 : chi k * (n * fullTurn) = 0 := by linarith
  have h3 : (n : ℝ) = 0 := by
    have h4 : 0 < fullTurn := by unfold fullTurn; positivity
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (chi_pos hk).ne'
    · exact (mul_eq_zero.1 h).resolve_right h4.ne'
  exact_mod_cast h3

end IGBlueprint.Lib.N62_8Fin
