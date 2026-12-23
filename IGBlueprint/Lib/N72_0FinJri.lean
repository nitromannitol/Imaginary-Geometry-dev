import IGBlueprint.Lib.N72_0FinJre
import IGBlueprint.Lib.N72_0FinJrg

/-!
# Node 72.0, JoinStep: two paths which read the same field

`joined`: two paths with the same start, total weight and `kap`, whose fields agree off a collar of the marked arc, have the same driver, if the first path stays
off the collar for all times and all marks of both start on the arc. The readings of `N72_0FinJre` determine one short piece after the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N40_2Rep (tw ix gap_tw ρ_tw v_tw ordered_tw sum_tw)
open IGBlueprint.Lib.N35_2Fin (Cls Good)

variable {q μ b τ ε ε' : ℝ} {a a' U : CircleWord} {r r' : Radial} {k k' : DiskField} {g : ℕ → ℚ → ℚ → DiskField → (ℚ≥0 → ℝ)}

theorem legal_tw {c : ℝ} (h : U.legal) : (tw c U).legal :=
  ⟨ordered_tw.2 h.1, fun x hx => by
    rw [sum_tw (fun i => if (tw c U).gap i ≤ x then (tw c U).ρ i else 0) (fun i => if U.gap i ≤ x then U.ρ i else 0) fun i => by rw [gap_tw, ρ_tw],
      sum_tw (fun i => if x ≤ (tw c U).gap i then (tw c U).ρ i else 0) (fun i => if x ≤ U.gap i then U.ρ i else 0) fun i => by rw [gap_tw, ρ_tw]]
    exact h.2 x hx⟩

/-- A rational pole off finitely many points. -/
theorem exists_pole {S : Set ℂ} (hS : S.Finite) : ∃ x : ℚ, (x : ℝ) ∈ Icc (0 : ℝ) 1 ∧ cis 0 * star (((x : ℝ) : ℂ) + Complex.I) / (((x : ℝ) : ℂ) + Complex.I) ∉ S := by
  have hne : ∀ x : ℝ, (x : ℂ) + Complex.I ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this
  have hs : ∀ x : ℝ, star ((x : ℂ) + Complex.I) = (x : ℂ) - Complex.I := fun x => by simp [Complex.ext_iff]
  let P : ℚ → ℂ := fun x => cis 0 * star (((x : ℝ) : ℂ) + Complex.I) / (((x : ℝ) : ℂ) + Complex.I)
  have hinj : Function.Injective P := by
    intro x y h
    simp only [P, hs] at h
    rw [div_eq_div_iff (hne x) (hne y), mul_assoc, mul_assoc] at h
    have h1 := mul_left_cancel₀ (N24_5.cis_ne_zero 0) h
    have h2 := congrArg Complex.im h1
    simp at h2
    have h3 : (x : ℝ) = y := by linarith
    exact_mod_cast h3
  have hI : {x : ℚ | (0 : ℚ) ≤ x ∧ x ≤ 1}.Infinite := Icc_infinite zero_lt_one
  obtain ⟨x, hx, hxS⟩ := hI.exists_notMem_finite (hS.preimage hinj.injOn)
  exact ⟨x, ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩, hxS⟩

/-- The first piece at a time at which all marks are away from the driver. -/
theorem fit_at (hε : 0 < ε) (hr : Rg q μ a ε a r) {s : ℝ≥0} {R x : ℝ} (hR : 0 < R) (hR' : 8 * R < 1) (hg : ∀ i, r.gap a i s ∈ Icc (10 * R) (2 * π - 10 * R))
    (hx : cis 0 * star ((x : ℂ) + Complex.I) / ((x : ℂ) + Complex.I) ∉ range fun i : (tw (-(r.W s)) (r.atCut a s)).Idx => cis ((tw (-(r.W s)) (r.atCut a s)).v i)) :
    Fit (tw (-(r.W s)) (r.atCut a s)) x R := by
  have hz : (tw (-(r.W s)) (r.atCut a s)).w = 0 := add_neg_cancel _
  refine ⟨legal_tw (legal_of_cls hε (hr.good.cut s)), hz, hR, hR', fun i => ?_, fun i h => hx ⟨i, h.trans ?_⟩⟩
  · rw [gap_tw, N33_1Fin.cut_gap]; exact hg _
  · unfold Opening.poleImage
    show cis (tw (-(r.W s)) (r.atCut a s)).w * _ / _ = _
    rw [hz]; rfl

/-- **The recharted fields agree near the tip**, if the fields agree on a window which contains the image. -/
theorem rechart_near (h : r ∈ N21_3.Cset) {s : ℝ≥0} (hi : r.inv s = r'.inv s) (α σ : ℝ) {O V : Window} (hO : O ≤ dWin) (hV : V ≤ dWin)
    (hm : MapsTo (r.inv s) (points V) (points O)) (hk : restrictField O k = restrictField O k') :
    restrictField V (r.rechart α σ b s k) = restrictField V (r'.rechart α σ b s k') := by
  rw [← rechart_congr hi α σ b k']
  have hD : points dWin = D := points_diskWin
  have hc := conf_inv h s
  have hmD : MapsTo (r.inv s) (points dWin) (points dWin) := hD ▸ fun z hz =>
    RadSew.radialDomain_subset_D ((RadGen.bijOn_radialInv (contW' h s)).mapsTo hz)
  have hbc : ContinuousOn (rc r α σ b s) (points dWin) := hD ▸ fun z hz => ((harmonic_rc h α σ b s z hz).1.continuousAt).continuousWithinAt
  have hd : DifferentiableOn ℂ (r.inv s) (points dWin) := hD ▸ hc.diffOn
  have hin : InjOn (r.inv s) (points dWin) := hD ▸ hc.injOn
  have key : ∀ l : DiskField, restrictField V (r.rechart α σ b s l) = pullAdd V (r.inv s) (rc r α σ b s) (restrictField O l) := fun l => by
    rw [← N37_4Fin.pull_restrict (hd.mono hV) (hin.mono hV) (hbc.mono hV) hO hm]
    exact N27_5FinHR.restrict_pull hV hd hin hmD hbc _
  rw [key, key, hk]

/-- Small oscillation on all short intervals before `T`. -/
theorem small_osc' {W : Angle} (hW : Continuous W) (T : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ s ≤ T, ∀ u ≤ (st n : ℝ≥0), |W (s + u) - W s| ≤ c := by
  have hu := isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1) |>.uniformContinuousOn_of_continuous hW.continuousOn
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1 hu c hc
  filter_upwards [tendsto_st.eventually (gt_mem_nhds hη)] with n hn s hs u hun
  have hu1 : u ≤ 1 := by
    have h1 : ((st n : ℝ≥0) : ℝ) ≤ 1 := (st_small n).le.trans (by norm_num)
    exact hun.trans (by exact_mod_cast h1)
  have h2 := h (s + u) ⟨zero_le, add_le_add hs hu1⟩ s ⟨zero_le, hs.trans (le_add_of_nonneg_right zero_le)⟩ (by
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg u.coe_nonneg]
    exact lt_of_le_of_lt (NNReal.coe_le_coe.2 hun) hn)
  rw [Real.dist_eq] at h2
  exact h2.le

/-- Equal pieces, one of which has small oscillation, give equal drivers. -/
theorem piece_eq {δ : ℝ≥0} {c : ℝ} {s : ℝ≥0} (hc : Continuous r.W) (hc' : Continuous r'.W) (hs : r.W s = r'.W s)
    (ho : ∀ u ≤ δ, |r.W (s + u) - r.W s| ≤ c) (h : Pc δ c (r.rest s) = Pc δ c (r'.rest s)) : ∀ u ≤ δ, r.W (s + u) = r'.W (s + u) := by
  have cs : Continuous (r.rest s).W := hc.comp (continuous_const.add continuous_id)
  have cs' : Continuous (r'.rest s).W := hc'.comp (continuous_const.add continuous_id)
  have h1 : r.rest s ∈ OscS δ c := (osc_iff cs δ c).2 fun u hu => by
    show |r.W (s + u) - r.W (s + 0)| ≤ c
    rw [add_zero]; exact ho u hu
  have h2 : r'.rest s ∈ OscS δ c := by
    by_contra h2
    have h3 := congrFun h 0
    unfold Pc at h3
    rw [ite_eq_left h1, ite_eq_right h2] at h3
    simp at h3
  have h3 : ∀ u : ℚ≥0, (r.rest s).W (min (u : ℝ≥0) δ) = (r'.rest s).W (min (u : ℝ≥0) δ) := fun u => by
    have h4 := congrFun h u
    unfold Pc at h4
    rw [ite_eq_left h1, ite_eq_left h2] at h4
    have h5 : (r.rest s).W 0 = (r'.rest s).W 0 := by show r.W (s + 0) = r'.W (s + 0); rw [add_zero, hs]
    linarith
  intro u hu
  have hcl : IsClosed {v : ℝ≥0 | (r.rest s).W (min v δ) = (r'.rest s).W (min v δ)} :=
    isClosed_eq (cs.comp (continuous_id.min continuous_const)) (cs'.comp (continuous_id.min continuous_const))
  have h4 := closure_minimal (s := range ((↑) : ℚ≥0 → ℝ≥0)) (by rintro _ ⟨v, rfl⟩; exact h3 v) hcl (dense_nnrat u)
  have h5 : (r.rest s).W (min u δ) = (r'.rest s).W (min u δ) := h4
  rwa [min_eq_left hu] at h5

/-- The marks stay between two characteristics. -/
theorem marks_between {W W' P : Angle} (hW : Continuous W') (hP : ForceEq W' P) {s : ℝ≥0} (he : ∀ u ≤ s, W u = W' u) {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsChar W 0 s θ₁) (h₂ : IsChar W 0 s θ₂) (h0 : P 0 + W' 0 ∈ Icc (θ₁ 0) (θ₂ 0)) : P s ∈ Icc (θ₁ s - W s) (θ₂ s - W s) := by
  have hc : ∀ {θ}, IsChar W 0 s θ → IsChar W' 0 s θ := fun h u hu => by
    have := he u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [← this]; exact h u hu
  have g₁ := hc h₁
  have g₂ := hc h₂
  rw [he s le_rfl]
  constructor
  · by_contra! h
    have := g₁.sep_force hP hW le_rfl s.2 (by rw [Real.toNNReal_coe]; exact h)
    rw [Real.toNNReal_coe, Real.toNNReal_zero] at this
    linarith [h0.1]
  · by_contra! h
    have := g₂.force_sep hP hW le_rfl s.2 (by rw [Real.toNNReal_coe]; exact h)
    rw [Real.toNNReal_coe, Real.toNNReal_zero] at this
    linarith [h0.2]

/-- **Two paths which read the same field.** -/
theorem joined (hε : 0 < ε) (hε' : 0 < ε') (hr : Rg q μ a ε a r) (hr' : Rg q μ a' ε' a' r') (hstr : a.strength q = a'.strength q) (hw : a.w = a'.w)
    (hg : Lcl q τ g) (h1 : Rds q b τ g a r k) (h2 : Rds q b τ g a' r' k') {θ₁ θ₂ : ℝ → ℝ} (c₁ : ∀ T : ℝ≥0, IsChar r.W 0 T θ₁) (c₂ : ∀ T : ℝ≥0, IsChar r.W 0 T θ₂)
    (m : ∀ i, r.gap a i 0 + r.W 0 ∈ Icc (θ₁ 0) (θ₂ 0)) (m' : ∀ i, r'.gap a' i 0 + r'.W 0 ∈ Icc (θ₁ 0) (θ₂ 0))
    (hA : AllGen r.W) {α β η : ℝ} (hoff : ∀ t, radialTip r.W t ∉ arcK α β η) (hdom : ∀ t, arcN α β η ⊆ radialDomain r.W t)
    {O : Window} (hO : O ≤ dWin) (hOc : D \ arcN α β η ⊆ points O) (hk : restrictField O k = restrictField O k') : r.W = r'.W := by
  have hc := hr.good.contW
  have hc' := hr'.good.contW
  obtain ⟨B, -, -, hrun, hWB⟩ := hr.good.run
  obtain ⟨B', -, -, hrun', hWB'⟩ := hr'.good.run
  have hF := run_force hrun hWB
  have hF' := run_force hrun' hWB'
  funext T
  obtain ⟨R₀, hR₀, hbar⟩ := barrier hA hoff hdom T
  obtain ⟨e₁, p₁, room₁⟩ := char_room hc (c₁ T)
  obtain ⟨e₂, p₂, room₂⟩ := char_room hc (c₂ T)
  obtain ⟨R, hR, hRlt⟩ := exists_rat_btwn (show (0 : ℝ) < min (min (e₁ / 10) (e₂ / 10)) (min (R₀ / 6) (1 / 8)) by positivity)
  have l1 : (R : ℝ) < e₁ / 10 := hRlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : (R : ℝ) < e₂ / 10 := hRlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : (R : ℝ) < R₀ / 6 := hRlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : (R : ℝ) < 1 / 8 := hRlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n, hosc, hδ⟩ := ((small_osc' hc T (show 0 < (R : ℝ) / 8 by positivity)).and
    (tendsto_st.eventually (gt_mem_nhds (show 0 < (R : ℝ) ^ 2 / 256 by positivity)))).exists
  have hst := st_pos n
  have grid : ∀ j : ℕ, ((j * st n : ℚ≥0) : ℝ≥0) ≤ T + st n → ∀ u ≤ ((j * st n : ℚ≥0) : ℝ≥0), r.W u = r'.W u := by
    intro j
    induction j with
    | zero =>
      intro _ u hu
      have : u = 0 := by simpa using hu
      rw [this, hr.W_zero, hr'.W_zero, hw]
    | succ j ih =>
      intro hm
      set s : ℚ≥0 := j * st n with hs
      have hsum : (((j + 1 : ℕ) * st n : ℚ≥0) : ℝ≥0) = (s : ℝ≥0) + (st n : ℝ≥0) := by
        rw [hs]; push_cast; ring
      rw [hsum] at hm ⊢
      have hsT : (s : ℝ≥0) ≤ T := le_of_add_le_add_right hm
      have e := ih (hsT.trans (le_add_of_nonneg_right zero_le))
      have es := e s le_rfl
      have hinv : r.inv s = r'.inv s := N23_1.radialInv_eq_of_prefix fun u hu => e u hu
      have hsT' : ((s : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) T := ⟨(s : ℝ≥0).2, hsT⟩
      have r1 : θ₁ ((s : ℝ≥0) : ℝ) - r.W s ∈ Icc e₁ (2 * π - e₁) := by have := room₁ _ hsT'; rwa [Real.toNNReal_coe] at this
      have r2 : θ₂ ((s : ℝ≥0) : ℝ) - r.W s ∈ Icc e₂ (2 * π - e₂) := by have := room₂ _ hsT'; rwa [Real.toNNReal_coe] at this
      have g1 : ∀ i, r.gap a i s ∈ Icc (10 * (R : ℝ)) (2 * π - 10 * R) := fun i => by
        have := marks_between hc (hF i) (fun u _ => rfl) (c₁ s) (c₂ s) (m i)
        exact ⟨by linarith [this.1, r1.1], by linarith [this.2, r2.2]⟩
      have g2 : ∀ i, r'.gap a' i s ∈ Icc (10 * (R : ℝ)) (2 * π - 10 * R) := fun i => by
        have := marks_between hc' (hF' i) e (c₁ s) (c₂ s) (m' i)
        exact ⟨by linarith [this.1, r1.1], by linarith [this.2, r2.2]⟩
      obtain ⟨x, hx, hxS⟩ := exists_pole ((finite_range fun i : (tw (-(r.W s)) (r.atCut a s)).Idx => cis ((tw (-(r.W s)) (r.atCut a s)).v i)).union
        (finite_range fun i : (tw (-(r'.W s)) (r'.atCut a' s)).Idx => cis ((tw (-(r'.W s)) (r'.atCut a' s)).v i)))
      have f1 := fit_at hε hr hR (by linarith) g1 fun h => hxS (Or.inl h)
      have f2 := fit_at hε' hr' hR (by linarith) g2 fun h => hxS (Or.inr h)
      have k1 := h1 s n R x hx hδ f1
      have k2 := h2 s n R x hx hδ f2
      rw [← hstr, ← es] at k2
      have hnear : restrictField (nr (r.W s) (6 * R)) (r.rechart (a.strength q) (chi q) b s k) = restrictField (nr (r.W s) (6 * R)) (r'.rechart (a.strength q) (chi q) b s k') := by
        refine rechart_near hr.gp.cset hinv _ _ hO (nr_le _ _) (fun y hy => hOc ?_) hk
        rw [pts_nr] at hy
        have hbij := RadGen.bijOn_radialInv (contW' hr.gp.cset s)
        refine ⟨RadSew.radialDomain_subset_D (hbij.mapsTo hy.1), fun hN => ?_⟩
        have h3 := hbar s hsT _ hN
        have h4 : radialMap r.W s (r.inv s y) = y := (RadGen.invOn_radial (contW' hr.gp.cset s)).1 hy.1
        rw [h4] at h3
        have h5 := mem_ball.1 hy.2
        rw [dist_eq_norm] at h5
        linarith
      rw [hg n R x _ _ _ hnear, k2] at k1
      have hp := piece_eq hc hc' es (fun u hu => hosc s hsT u hu) k1.symm
      intro u hu
      rcases le_total u s with h | h
      · exact e u h
      · obtain ⟨v, rfl⟩ := exists_add_of_le h
        exact hp v (le_of_add_le_add_left hu)
  have h3 : (T : ℝ≥0) ≤ ((⌈T / (st n : ℝ≥0)⌉₊ * st n : ℚ≥0) : ℝ≥0) := by
    push_cast
    rw [← div_le_iff₀ hst]; exact Nat.le_ceil _
  refine grid ⌈T / (st n : ℝ≥0)⌉₊ ?_ T h3
  push_cast
  have h4 : ((⌈T / (st n : ℝ≥0)⌉₊ : ℕ) : ℝ≥0) ≤ T / (st n : ℝ≥0) + 1 := (Nat.ceil_lt_add_one zero_le).le
  calc ((⌈T / (st n : ℝ≥0)⌉₊ : ℕ) : ℝ≥0) * st n ≤ (T / (st n : ℝ≥0) + 1) * st n := by gcongr
    _ = T + st n := by rw [add_mul, div_mul_cancel₀ _ hst.ne', one_mul]

end IGBlueprint.Lib.N72_0Fin.Loj
