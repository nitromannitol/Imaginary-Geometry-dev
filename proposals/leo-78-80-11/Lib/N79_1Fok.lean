import IGBlueprint.Lib.N79_1FokLip
import IGBlueprint.Lib.N79_1FokMon

/-!
# Node 79.1, `KernelStep`: the Poisson kernel near the mark, for one driver

The tip stays off the closed disc `K` about `cis w` up to `T`. At every time the part of the disc in the ball is swallowed as a whole or it is in the domain (`all_or_none`).
* If it is in the domain, no force point which starts in the ball has collided (`alive`): the maps are Lipschitz near `cis w` uniformly in time, so at a first collision the
  boundary value at `cis w` would be the driver, and the tip would be `cis w`.
* If it is swallowed, then both force points have collided at the swallowing time (`survive`), at the same end, since their distance is less than a turn; from then on they agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fom

variable {W V V' : Angle} {w w' ε x : ℝ} {T s t : ℝ≥0}

theorem cont_cis : Continuous cis := by unfold cis; fun_prop

theorem cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have e : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [e, norm_mul, norm_cis, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem all_or_none (hg : diskGenerated W s) (hO : Off W w ε s) : ball (cis w) ε ∩ D ⊆ radialDomain W s ∨ Disjoint (ball (cis w) ε) (radialDomain W s) := by
  have hU : radialDomain W s = connectedComponentIn (D \ radialTip W '' Icc 0 s) 0 := hg.2.2.2.2.2
  by_cases h : Disjoint (ball (cis w) ε) (radialDomain W s)
  · exact Or.inr h
  · left
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h
    have h3 : IsPreconnected (ball (cis w) ε ∩ D) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have h5 : ball (cis w) ε ∩ D ⊆ D \ radialTip W '' Icc 0 s := fun y hy => ⟨hy.2, fun ⟨u, hu, e⟩ => hO u hu.2 (e ▸ ball_subset_closedBall hy.1)⟩
    have h4 : z ∈ ball (cis w) ε ∩ D := ⟨hz, RadSew.radialDomain_subset_D hz'⟩
    rw [hU] at hz' ⊢
    rw [connectedComponentIn_eq hz']
    exact h3.subset_connectedComponentIn h4 h5

/-- **The boundary value on the arc is not the driver**, since the tip is off the ball. -/
theorem not_driver (hg : diskGenerated W s) (hO : Off W w ε s) (hB : ball (cis w) ε ∩ D ⊆ radialDomain W s) (hx : cis x ∈ ball (cis w) ε) :
    ¬ Tendsto (radialMap W s) (𝓝[D] (cis x)) (𝓝 (cis (W s))) := fun h => by
  have hx1 : ‖cis x‖ = 1 := norm_cis x
  have := neBot_circle hx1
  have hm : ball (cis w) ε ∩ D ∈ 𝓝[D] (cis x) := inter_comm D (ball (cis w) ε) ▸ inter_mem_nhdsWithin D (isOpen_ball.mem_nhds hx)
  have h1 : Tendsto (radialMap W s) (𝓝[D] (cis x)) (𝓝[closure D] (cis (W s))) := tendsto_nhdsWithin_iff.2 ⟨h, by
    filter_upwards [hm] with z hz using subset_closure (radialMap_mem (hB hz))⟩
  have h2 : Tendsto (fun z => radialInv W s (radialMap W s z)) (𝓝[D] (cis x)) (𝓝 (radialTip W s)) :=
    (hg.1 _ (N20_2.mem_closure_D (norm_cis _))).tendsto.comp h1
  have h3 : Tendsto (fun z => radialInv W s (radialMap W s z)) (𝓝[D] (cis x)) (𝓝 (cis x)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [hm] with z hz using (radialInv_radialMap (hB hz)).symm
  exact hO s le_rfl (tendsto_nhds_unique h2 h3 ▸ ball_subset_closedBall hx)

theorem flow_curve (hW : Continuous W) (hV : Flow W V x T) (hs : s ≤ T) (h : ∀ u ≤ s, V u - W u ∈ Ioo 0 (2 * π)) :
    ∃ α : ℝ, 0 < α ∧ α < π ∧ (∀ r ∈ Icc 0 (s : ℝ), HasDerivWithinAt (fun r : ℝ => V r.toNNReal) (Real.cot ((V r.toNNReal - W r.toNNReal) / 2)) (Icc 0 (s : ℝ)) r) ∧
      ∀ r ∈ Icc 0 (s : ℝ), V r.toNNReal - W r.toNNReal ∈ Icc α (2 * π - α) := by
  obtain ⟨α, h0, h1, h2⟩ := band hW hV.1 h
  refine ⟨α, h0, h1, N20_1J.deriv_of_int hV.1 hW h0 (by linarith) h2 fun t ht => ?_, fun r hr => h2 _ (Real.toNNReal_le_iff_le_coe.2 hr.2)⟩
  rw [flow_zero hV]; exact (hV.2 t (ht.trans hs)).2.2

/-- The boundary value at the start of a flow which has not collided. -/
theorem value (hW : Continuous W) (hV : Flow W V x T) (hs : s ≤ T) (h : ∀ u ≤ s, V u - W u ∈ Ioo 0 (2 * π)) (hx : cis x ∈ ball (cis w) ε)
    (hB : ball (cis w) ε ∩ D ⊆ radialDomain W s) : Tendsto (radialMap W s) (𝓝[D] (cis x)) (𝓝 (cis (V s))) := by
  obtain ⟨α, h0, h1, h2, h3⟩ := flow_curve hW hV hs h
  have hsin : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hne : ∀ r ∈ Icc 0 (s : ℝ), Real.sin ((V r.toNNReal - W r.toNNReal) / 2) ≠ 0 := fun r hr =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(h3 r hr).1]) (by linarith [(h3 r hr).2])).ne'
  have h4 := N20_1.tendsto_radialMap_near_circle (N20_1J.circle_traj h2 hne) (κ := 2 * Real.sin (α / 2)) (by positivity) fun r hr => by
    rw [cis_mul_cis, ← sub_eq_add_neg]; exact N20_1J.sep_of_gap h0 (h3 r hr)
  simp only [Real.toNNReal_zero, Real.toNNReal_coe, flow_zero hV] at h4
  refine h4.mono_left (nhdsWithin_le_iff.2 (mem_of_superset ?_ hB))
  exact inter_comm D (ball (cis w) ε) ▸ inter_mem_nhdsWithin D (isOpen_ball.mem_nhds hx)

/-- **A flow which has not collided is on the boundary of the domain.** -/
theorem survive (hW : Continuous W) (hV : Flow W V x T) (hs : s ≤ T) (h : ∀ u ≤ s, V u - W u ∈ Ioo 0 (2 * π)) (hx : cis x ∈ ball (cis w) ε) :
    ¬ Disjoint (ball (cis w) ε) (radialDomain W s) := by
  obtain ⟨α, h0, h1, h2, h3⟩ := flow_curve hW hV hs h
  have h4 := (N20_1J.inv_circle (contW hW s) h2 h0 h1 h3).1
  simp only [Real.toNNReal_zero, Real.toNNReal_coe, flow_zero hV] at h4
  have := neBot_circle (c := cis (V s)) (norm_cis _)
  obtain ⟨z, hz, hzD⟩ := ((h4.eventually (isOpen_ball.mem_nhds hx)).and self_mem_nhdsWithin).exists
  exact not_disjoint_iff.2 ⟨_, hz, (RadGen.bijOn_radialInv (contW hW s)).mapsTo hzD⟩

/-- **No collision while the ball is in the domain.** -/
theorem alive (hW : Continuous W) (hg : ∀ t ≤ T, diskGenerated W t) (hO : Off W w ε T) (hV : Flow W V x T) (h0 : x - W 0 ∈ Ioo 0 (2 * π))
    (hx : cis x ∈ ball (cis w) ε) (ht : t ≤ T) (hB : ball (cis w) ε ∩ D ⊆ radialDomain W t) : ∀ s ≤ t, V s - W s ∈ Ioo 0 (2 * π) := by
  by_contra! hcon
  let A : Set ℝ≥0 := {s | s ≤ t ∧ V s - W s ∉ Ioo 0 (2 * π)}
  have hne : A.Nonempty := hcon
  have hcl : IsClosed A := isClosed_Iic.inter (isOpen_Ioo.preimage (hV.1.sub hW)).isClosed_compl
  have hσ : sInf A ∈ A := hcl.csInf_mem hne (OrderBot.bddBelow _)
  set σ := sInf A
  have hσT : σ ≤ T := hσ.1.trans ht
  have hlt : ∀ u < σ, V u - W u ∈ Ioo 0 (2 * π) := fun u hu => by
    by_contra h; exact notMem_of_lt_csInf hu (OrderBot.bddBelow _) ⟨hu.le.trans hσ.1, h⟩
  have hpos : 0 < σ := by
    refine pos_iff_ne_zero.2 fun h => hσ.2 ?_
    rw [h, flow_zero hV]; exact h0
  have hBσ : ∀ s ≤ σ, ball (cis w) ε ∩ D ⊆ radialDomain W s := fun s hs => hB.trans (N21_3.radialDomain_anti (hs.trans hσ.1))
  -- the ball about the start of the flow
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 isOpen_ball _ hx
  have hBx : ∀ s ≤ σ, ball (cis x) δ ∩ D ⊆ radialDomain W s := fun s hs => (inter_subset_inter_left _ hδB).trans (hBσ s hs)
  have hx1 : ‖cis x‖ = 1 := norm_cis x
  have hnb := neBot_circle hx1
  -- the value at the collision
  have hend : cis (V σ) = cis (W σ) := by
    have h1 := (hV.2 σ hσT).1
    have h2 := hσ.2
    rcases h1.1.eq_or_lt with h3 | h3
    · rw [show V σ = W σ by linarith]
    · have h4 : V σ - W σ = 2 * π := le_antisymm h1.2 (not_lt.1 fun h => h2 ⟨h3, h⟩)
      rw [show V σ = W σ + 2 * π by linarith]
      unfold cis
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
  have hlim : ∀ z ∈ ball (cis x) (δ / 2) ∩ D, ‖radialMap W σ z - cis (V σ)‖ ≤ 2 * ‖z - cis x‖ := fun z hz => by
    have hz1 : z ∈ ball (cis x) δ ∩ D := ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    have k1 : ∀ u < σ, ‖radialMap W u z - cis (V u)‖ ≤ 2 * ‖z - cis x‖ := fun u hu => by
      have h1 := value hW hV (hu.le.trans hσT) (fun v hv => hlt v (hv.trans_lt hu)) hx (hBσ u hu.le)
      have h2 : Tendsto (fun z' : ℂ => 2 * ‖z - z'‖) (𝓝[D] (cis x)) (𝓝 (2 * ‖z - cis x‖)) :=
        ((continuous_const.sub continuous_id).norm.const_mul 2).tendsto _ |>.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub h1).norm h2 ?_
      filter_upwards [near_mem (c := cis x) (half_pos hδ)] with z' hz'
      exact lip hW hx1 (hBx u hu.le) hz hz'
    obtain ⟨y, hy⟩ := hBx σ le_rfl hz1
    have k2 : Tendsto (fun u : ℝ≥0 => radialMap W u z) (𝓝[<] σ) (𝓝 (radialMap W σ z)) := by
      have h1 := (diskSol_continuousOn hy) σ ⟨σ.coe_nonneg, le_rfl⟩
      have h2 : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝[<] σ) (𝓝[Icc 0 (σ : ℝ)] σ) := tendsto_nhdsWithin_iff.2
        ⟨(NNReal.continuous_coe.tendsto σ).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with u hu using ⟨u.coe_nonneg, NNReal.coe_le_coe.2 (le_of_lt hu)⟩⟩
      rw [radialMap_eq hy]
      refine (h1.tendsto.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu using (N21_3.radialMap_eq_of_le hy (le_of_lt hu)).symm
    have k3 : Tendsto (fun u : ℝ≥0 => cis (V u)) (𝓝[<] σ) (𝓝 (cis (V σ))) :=
      ((cont_cis.comp hV.1).tendsto σ).mono_left nhdsWithin_le_nhds
    have : (𝓝[<] σ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    refine le_of_tendsto (k2.sub k3).norm ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using k1 u hu
  refine not_driver (hg σ hσT) (fun u hu => hO u (hu.trans hσT)) (hBσ σ le_rfl) hx ?_
  rw [← hend]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_ (g := fun z => 2 * ‖z - cis x‖))
  · filter_upwards [near_mem (c := cis x) (half_pos hδ)] with z hz using hlim z hz
  · have h1 : Continuous fun z : ℂ => 2 * ‖z - cis x‖ := by fun_prop
    have h2 := (h1.tendsto (cis x)).mono_left (nhdsWithin_le_nhds (s := D))
    simpa using h2

/-- **At the swallowing time the force point has collided.** -/
theorem hit (hW : Continuous W) (hg : ∀ t ≤ T, diskGenerated W t) (hO : Off W w ε T) (hV : Flow W V x T) (h0 : x - W 0 ∈ Ioo 0 (2 * π))
    (hx : cis x ∈ ball (cis w) ε) (ht : t ≤ T) (hd : Disjoint (ball (cis w) ε) (radialDomain W t)) :
    V (sInf {s | s ≤ t ∧ Disjoint (ball (cis w) ε) (radialDomain W s)}) - W (sInf {s | s ≤ t ∧ Disjoint (ball (cis w) ε) (radialDomain W s)}) ∉ Ioo 0 (2 * π) := by
  let A : Set ℝ≥0 := {s | s ≤ t ∧ Disjoint (ball (cis w) ε) (radialDomain W s)}
  have hne : A.Nonempty := ⟨t, le_rfl, hd⟩
  show V (sInf A) - W (sInf A) ∉ _
  intro hin
  set σ := sInf A
  have hlt : ∀ u < σ, V u - W u ∈ Ioo 0 (2 * π) := fun u hu => by
    have hut : u ≤ t := hu.le.trans (csInf_le (OrderBot.bddBelow _) ⟨le_rfl, hd⟩)
    have h1 : ¬ Disjoint (ball (cis w) ε) (radialDomain W u) := fun h => notMem_of_lt_csInf hu (OrderBot.bddBelow _) ⟨hut, h⟩
    have h2 := (all_or_none (hg u (hut.trans ht)) fun v hv => hO v (hv.trans (hut.trans ht))).resolve_right h1
    exact alive hW hg hO hV h0 hx (hut.trans ht) h2 u le_rfl
  -- a little longer
  have h1 : {u : ℝ≥0 | V u - W u ∈ Ioo 0 (2 * π)} ∈ 𝓝 σ := (isOpen_Ioo.preimage (hV.1.sub hW)).mem_nhds hin
  obtain ⟨b, hb, hb'⟩ : ∃ b, σ < b ∧ Ico σ b ⊆ {u : ℝ≥0 | V u - W u ∈ Ioo 0 (2 * π)} := by
    obtain ⟨b, hb, h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨σ + 1, by simp⟩
    exact ⟨b, hb, h2⟩
  obtain ⟨s, hsA, hsb⟩ := exists_lt_of_csInf_lt hne hb
  refine survive hW hV (hsA.1.trans ht) (fun u hu => ?_) hx hsA.2
  rcases lt_or_ge u σ with h3 | h3
  · exact hlt u h3
  · exact hb' ⟨h3, hu.trans_lt hsb⟩

/-- A boundary value on the circle which is not the driver. -/
theorem radQ_circle {l : ℂ} (hl : ‖l‖ = 1) : radQ l = Complex.I * ((radQ l).im : ℝ) := by
  have h2 : (radQ l).re = 0 := by
    unfold radQ
    rw [Complex.div_re, ← add_div]
    have h3 : (1 + l).re * (1 - l).re + (1 + l).im * (1 - l).im = 0 := by
      have h4 : l.re * l.re + l.im * l.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hl, one_pow]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linarith
    rw [h3, zero_div]
  apply Complex.ext <;> simp [h2]

theorem kernelStep : KernelStep := by
  intro W V V' w w' ε T hW hw hw' hε hg hO hV hV' t ht
  have hε0 : 0 < ε := (abs_nonneg _).trans_lt hε
  have hxw : cis w ∈ ball (cis w) ε := mem_ball_self hε0
  have hxw' : cis w' ∈ ball (cis w) ε := by
    rw [mem_ball, dist_eq_norm]
    exact (cis_sub_le w' w).trans_lt hε
  rcases all_or_none (hg t ht) fun u hu => hO u (hu.trans ht) with hB | hd
  · right
    refine ⟨hB, ?_⟩
    have hl : ∀ x : ℝ, cis x ∈ ball (cis w) ε → ∃ l : ℂ, ‖l‖ = 1 ∧ l ≠ cis (W t) ∧ Tendsto (radialMap W t) (𝓝[D] (cis x)) (𝓝 l) := fun x hx => by
      obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 isOpen_ball _ hx
      obtain ⟨l, h1, h2⟩ := exists_lim hW (norm_cis x) hδ ((inter_subset_inter_left _ hδB).trans hB)
      exact ⟨l, h1, fun h => not_driver (hg t ht) (fun u hu => hO u (hu.trans ht)) hB hx (h ▸ h2), h2⟩
    choose! l hl1 hl2 hl3 using hl
    have hval : ∀ {X : Angle} {x : ℝ}, Flow W X x T → x - W 0 ∈ Ioo 0 (2 * π) → cis x ∈ ball (cis w) ε →
        (radQ (l x * cis (-W t))).im = Real.cot ((X t - W t) / 2) := fun {X x} hX h0 hx => by
      have h1 := alive hW hg hO hX h0 hx ht hB
      have h2 := value hW hX ht h1 hx hB
      have := neBot_circle (c := cis x) (norm_cis _)
      rw [tendsto_nhds_unique (hl3 x hx) h2, cis_mul_cis, ← sub_eq_add_neg,
        radQ_cis (Real.sin_pos_of_pos_of_lt_pi (by linarith [(h1 t le_rfl).1]) (by linarith [(h1 t le_rfl).2])).ne', Complex.I_mul_im, Complex.ofReal_re]
    refine ⟨fun x => (radQ (l x * cis (-W t))).im, hval hV hw hxw, hval hV' hw' hxw', fun x hx => ?_⟩
    have hc : cis (W t) * cis (-W t) = 1 := by rw [cis_mul_cis, add_neg_cancel]; simp [cis]
    have hne : l x * cis (-W t) ≠ 1 := fun h => hl2 x hx (mul_right_cancel₀ (Complex.exp_ne_zero _ : cis (-W t) ≠ 0) (h.trans hc.symm))
    have hn : ‖l x * cis (-W t)‖ = 1 := by rw [norm_mul, hl1 x hx, norm_cis, one_mul]
    rw [← radQ_circle hn]
    have h1 : Tendsto (fun z => radialMap W t z * cis (-W t)) (𝓝[D] (cis x)) (𝓝 (l x * cis (-W t))) := (hl3 x hx).mul_const _
    exact (tendsto_const_nhds.add h1).div (tendsto_const_nhds.sub h1) (sub_ne_zero.2 hne.symm)
  · left
    refine ⟨?_, hd⟩
    have h1 := hit hW hg hO hV hw hxw ht hd
    have h2 := hit hW hg hO hV' hw' hxw' ht hd
    set σ := sInf {s | s ≤ t ∧ Disjoint (ball (cis w) ε) (radialDomain W s)}
    have hσ : σ ≤ t := csInf_le (OrderBot.bddBelow _) ⟨le_rfl, hd⟩
    have h3 := (hV.2 σ (hσ.trans ht)).1
    have h4 := (hV'.2 σ (hσ.trans ht)).1
    have h5 := gap_mono hW hV hV' (s := 0) (show (0 : ℝ≥0) ≤ σ from bot_le) (hσ.trans ht)
    rw [flow_zero hV, flow_zero hV'] at h5
    have h6 : |w' - w| < 2 * π := abs_lt.2 ⟨by linarith [hw.2, hw'.1], by linarith [hw.1, hw'.2]⟩
    have h7 := abs_lt.1 (h5.trans_lt h6)
    have e1 : V σ - W σ = 0 ∨ V σ - W σ = 2 * π := by
      rcases h3.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm h3.2 (not_lt.1 fun h' => h1 ⟨h, h'⟩))
    have e2 : V' σ - W σ = 0 ∨ V' σ - W σ = 2 * π := by
      rcases h4.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm h4.2 (not_lt.1 fun h' => h2 ⟨h, h'⟩))
    have e3 : V' σ - V σ = 0 := by
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> linarith [h7.1, h7.2]
    have h8 := gap_mono hW hV hV' hσ ht
    rw [e3, abs_zero] at h8
    linarith [abs_nonpos_iff.1 h8]

end IGBlueprint.Lib.N79_1Fok
