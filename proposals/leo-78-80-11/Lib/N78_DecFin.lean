import IGBlueprint.Lib.N78_DecMon
import IGBlueprint.Lib.N77_4Narrow

/-! Node 78.1, the true marks: to the right of an angle only finitely many heights are possible (`heights_finite`). Off the pole the logarithm of the
line is bounded on the times in question. At the pole the radial curve from 0 to the pole has a logarithm on its complement (`turn_unique`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- A logarithm on a component of the complement of a continuum through 0 and the pole. -/
theorem log_off {ρ : Region} (hc : IsCompact ρ) (hconn : IsConnected ρ) (hl : SphereRiemann.LocConn ρ) (h0 : pt 0 ∈ ρ) (hp : pole ∈ ρ)
    {p : Sph} (hpρ : p ∉ ρ) : ∃ Λ : Sph → ℂ, ContinuousOn Λ (connectedComponentIn ρᶜ p) ∧
      ∀ q ∈ connectedComponentIn ρᶜ p, Complex.exp (Λ q) = value q := by
  set W := connectedComponentIn ρᶜ p with hW
  have hne : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty 0
  obtain ⟨g, hg⟩ := SphereRiemann.exists_extended hc hconn ⟨_, h0, _, hp, hne⟩ (SphereRiemann.locallyConnectedSpace_of_locConn hl) ⟨p, hpρ, hW⟩
  have hpW : pole ∉ W := fun h => connectedComponentIn_subset _ _ h hp
  have h0W : pt 0 ∉ W := fun h => connectedComponentIn_subset _ _ h h0
  obtain ⟨hd, hi⟩ := holo hg hpW
  have hval : ∀ z ∈ ball (0 : ℂ) 1, g (pt z) = pt (localCoord g z) := fun z hz =>
    (pt_value fun h => hpW (h ▸ hg.1.2.2.1.mapsTo (pt_mem_disc.2 (mem_ball_zero_iff.1 hz)))).symm
  have hnz : ∀ z ∈ ball (0 : ℂ) 1, localCoord g z ≠ 0 := fun z hz he =>
    h0W (by rw [← he, ← hval z hz]; exact hg.1.2.2.1.mapsTo (pt_mem_disc.2 (mem_ball_zero_iff.1 hz)))
  obtain ⟨l, hld, hl⟩ := QuantumZipper.CA.Koebe.exists_log_of_ne_zero_ball hd hnz
  set ι := Function.invFunOn (localCoord g) (ball (0 : ℂ) 1) with hι
  have hmem : ∀ q ∈ W, ∃ z ∈ ball (0 : ℂ) 1, localCoord g z = value q := by
    intro q hq
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hg.1.2.2.1.surjOn hq
    exact ⟨z, hz, congrArg value he⟩
  have hιb : ∀ q ∈ W, ι (value q) ∈ ball (0 : ℂ) 1 ∧ localCoord g (ι (value q)) = value q := fun q hq =>
    Function.invFunOn_pos (hmem q hq)
  refine ⟨fun q => l (ι (value q)), fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2⟩ := hιb q hq
    have h3 : ContinuousAt ι (value q) := by
      have := (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hd hi h1).continuousAt
      rwa [h2] at this
    have h4 : ContinuousAt value q := value_cont fun h => hpW (h ▸ hq)
    have h5 : ContinuousAt l (ι (value q)) := (hld.differentiableAt (isOpen_ball.mem_nhds h1)).continuousAt
    exact (ContinuousAt.comp (f := fun q => ι (value q)) h5 (ContinuousAt.comp (f := value) h3 h4)).continuousWithinAt
  · obtain ⟨h1, h2⟩ := hιb q hq
    show Complex.exp (l (ι (value q))) = value q
    rw [hl _ h1, h2]

section
variable {e : Exp} {m : Curve × Curve} (h : Fine e m) (hs : Seen e m)

/-- The sheet `k` is possible at `y` for line `j`. -/
def Sheet (e : Exp) (m : Curve × Curve) (j : Bool) (y : ℝ) (k : ℤ) : Prop :=
  edge e m y ≠ pole ∧ ∃ s ∈ Ico (0 : ℝ) 1, edgeLog e m y = lineLift e m j s + (k : ℂ) * (fullTurn : ℂ) * Complex.I

theorem turn_eq (k : ℤ) : (k : ℂ) * (fullTurn : ℂ) * Complex.I = k * tpi := by unfold fullTurn; push_cast; ring

include h hs in
/-- Next to an angle of the pole there is one sheet for each line. -/
theorem turn_unique {x ε : ℝ} (hx : edge e m x = pole) (hε : ∀ y ∈ Ioo x (x + ε), edge e m y ≠ pole) (j : Bool) {y y' : ℝ}
    (hy : y ∈ Ioo x (x + ε)) (hy' : y' ∈ Ioo x (x + ε)) {k k' : ℤ} (hk : Sheet e m j y k) (hk' : Sheet e m j y' k') : k = k' := by
  have hf := disk_spec h
  set F := (bare e m).diskChart with hF
  set ρ : Region := (fun r : ℝ => F (pt (r * cis x))) '' Icc 0 1 with hρ
  have hrc : ContinuousOn (fun r : ℝ => F (pt (r * cis x))) (Icc 0 1) := by
    refine (chart_cont hf).comp (f := fun r : ℝ => (r : ℂ) * cis x) (Continuous.continuousOn (by fun_prop)) fun r hr => ?_
    rw [mem_closedBall_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have h0ρ : pt 0 ∈ ρ := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hf.zero⟩
  have hpρ : pole ∈ ρ := ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show F (pt (((1 : ℝ) : ℂ) * cis x)) = pole
    rw [Complex.ofReal_one, one_mul]; exact hx⟩
  have hoff : ∀ q : Sph, q ∉ Reg m → q ≠ pole → q ∉ ρ := by
    rintro q hq hqp ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with h1 | h1
    · refine hqp ?_
      show F (pt (r * cis x)) = pole
      rw [h1, Complex.ofReal_one, one_mul]
      exact hx
    · exact hq (disc_reg hf (mem_ball_zero_iff.1 (rad_mem ⟨hr.1, h1⟩)))
  have hlρ : ∀ t ∈ Ico (0 : ℝ) 1, (lineOf m j).run t ∈ ρᶜ := fun t ht => hoff _ (run_reg h j ⟨ht.1, ht.2.le⟩) (h.ne_pole j ht)
  have heρ : ∀ z ∈ Ioo x (x + ε), edge e m z ∈ ρᶜ := fun z hz => hoff _ (circle_reg h hf (norm_cis z)) (hε z hz)
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨Λ, hΛc, hΛe⟩ := log_off (isCompact_Icc.image_of_continuousOn hrc) ((isConnected_Icc zero_le_one).image _ hrc)
    (N77_4Narrow.locConn_image hrc) h0ρ hpρ (hlρ 0 h00)
  set W := connectedComponentIn ρᶜ ((lineOf m j).run 0) with hW
  have hlW : ∀ t ∈ Ico (0 : ℝ) 1, (lineOf m j).run t ∈ W := by
    have h1 : IsPreconnected ((lineOf m j).run '' Ico 0 1) := isPreconnected_Ico.image _ (run_cont _).continuousOn
    have h2 := h1.subset_connectedComponentIn ⟨0, h00, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hlρ t ht)
    exact fun t ht => h2 ⟨t, ht, rfl⟩
  obtain ⟨hy1, s, hs1, hs2⟩ := hk
  obtain ⟨hy2, s', hs1', hs2'⟩ := hk'
  have heW : ∀ z ∈ Ioo x (x + ε), edge e m z ∈ W := by
    have h1 : IsPreconnected (edge e m '' Ioo x (x + ε)) := isPreconnected_Ioo.image _ (edge_cont' h).continuousOn
    have h3 : edge e m y ∈ W := by rw [← run_of_log h hs hs1 hy1 hs2]; exact hlW s hs1
    have h2 := h1.subset_connectedComponentIn (x := edge e m y) ⟨y, hy, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact heρ z hz)
    rw [← connectedComponentIn_eq h3] at h2
    exact fun z hz => h2 ⟨z, hz, rfl⟩
  obtain ⟨hL1, hL2, -⟩ := lift_spec h hs j
  obtain ⟨n, hn⟩ := exp_const (B := fun t => Λ ((lineOf m j).run t)) isPreconnected_Ico hL1 (hΛc.comp (run_cont _).continuousOn hlW)
    (fun t ht => (hL2 t ht).trans (hΛe _ (hlW t ht)).symm)
  obtain ⟨n', hn'⟩ := exp_const (B := fun z => Λ (edge e m z)) isPreconnected_Ioo ((edgeLog_cont h).mono hε)
    (hΛc.comp (edge_cont' h).continuousOn heW) (fun z hz => (exp_edgeLog h (hε z hz)).trans (hΛe _ (heW z hz)).symm)
  have key : ∀ {z t : ℝ} {i : ℤ}, z ∈ Ioo x (x + ε) → t ∈ Ico (0 : ℝ) 1 → edgeLog e m z = lineLift e m j t + (i : ℂ) * (fullTurn : ℂ) * Complex.I →
      (i : ℂ) = n' - n := by
    intro z t i hz ht he
    have h1 := run_of_log h hs ht (hε z hz) he
    have h2 := hn t ht
    have h3 := hn' z hz
    rw [turn_eq, h2, h3, h1] at he
    have h4 : (i : ℂ) * tpi = (n' - n) * tpi := by linear_combination -he
    have h5 : tpi ≠ 0 := by
      have := Real.pi_ne_zero
      simp [tpi, this]
    exact mul_right_cancel₀ h5 h4
  have h1 := key hy hs1 hs2
  have h2 := key hy' hs1' hs2'
  exact_mod_cast h1.trans h2.symm

include h hs in
/-- Off the pole only finitely many sheets are possible near `x`. -/
theorem sheets_finite {x : ℝ} (hx : edge e m x ≠ pole) (j : Bool) : ∃ ε > 0, {k : ℤ | ∃ y ∈ Ioo (x - ε) (x + ε), Sheet e m j y k}.Finite := by
  obtain ⟨U₁, U₂, hU1, hU2, hx1, hp2, hd⟩ := t2_separation hx
  have h1 : (lineOf m j).run ⁻¹' U₂ ∈ 𝓝 (1 : ℝ) := (run_cont _).continuousAt.preimage_mem_nhds (hU2.mem_nhds (by
    have : (lineOf m j).run 1 = pole := h.fin j
    rwa [this]))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 h1
  set s₁ := max 0 (1 - δ) with hs₁
  have hs1 : s₁ < 1 := max_lt one_pos (by linarith)
  have hle : ∀ t ∈ Ico (0 : ℝ) 1, (lineOf m j).run t ∈ U₁ → t ≤ s₁ := by
    intro t ht hU
    by_contra hcon
    push Not at hcon
    refine disjoint_left.1 hd hU (hδs ?_)
    rw [Real.ball_eq_Ioo]
    exact ⟨(le_max_right _ _).trans_lt hcon, by linarith [ht.2]⟩
  obtain ⟨hL1, -, -⟩ := lift_spec h hs j
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hL1.mono fun t (ht : t ∈ Icc 0 s₁) => ⟨ht.1, ht.2.trans_lt hs1⟩)
  have hopen : IsOpen {y | edge e m y ≠ pole} := isOpen_ne.preimage (edge_cont' h)
  have h2 : ∀ᶠ y in 𝓝 x, ‖edgeLog e m y‖ < ‖edgeLog e m x‖ + 1 :=
    ((edgeLog_cont h).continuousAt (hopen.mem_nhds hx)).norm.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ y in 𝓝 x, edge e m y ∈ U₁ := (edge_cont' h).continuousAt.eventually (hU1.mem_nhds hx1)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  refine ⟨ε, hε, ?_⟩
  set N : ℕ := ⌈‖edgeLog e m x‖ + 1 + M⌉₊ with hN
  refine (Set.finite_Icc (-(N : ℤ)) N).subset ?_
  rintro k ⟨y, hy, hyp, t, ht, he⟩
  obtain ⟨g1, g2⟩ := hεs (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have g3 := hM t ⟨ht.1, hle t ht (by rw [run_of_log h hs ht hyp he]; exact g2)⟩
  have g4 : ‖(k : ℂ) * tpi‖ ≤ ‖edgeLog e m x‖ + 1 + M := by
    have : (k : ℂ) * tpi = edgeLog e m y - lineLift e m j t := by rw [he, turn_eq]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have g5 : ‖(k : ℂ) * tpi‖ = |(k : ℝ)| * (2 * π) := by
    have : (k : ℂ) * tpi = ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  have g6 : |(k : ℝ)| ≤ N := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [← hN] at *
    have h5 := Real.pi_gt_three
    nlinarith [abs_nonneg (k : ℝ)]
  have g7 := abs_le.1 g6
  constructor
  · exact_mod_cast g7.1
  · exact_mod_cast g7.2

include h hs in
/-- **Finitely many heights.** -/
theorem heights_finite (p : PairParameters) (x : ℝ) : {v : ℝ | ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), HeightAt p e m y v}.Finite := by
  have hsheet : ∀ {y v : ℝ}, HeightAt p e m y v → ∃ dir j : Bool, ∃ k : ℤ, Sheet e m j y k ∧ v = hval p dir j k := by
    intro y v hv
    obtain ⟨dir, j, k, ε, hε, τ, h1, h2, h3⟩ := (heightAt_dir p y v).1 hv
    have hy : y ∈ Ioo (y - ε) (y + ε) := ⟨by linarith, by linarith⟩
    exact ⟨dir, j, k, ⟨no_pole h hs h1 h2 y hy, τ y, (h1 y hy).1, (h1 y hy).2⟩, h3⟩
  by_cases hx : edge e m x = pole
  · rcases Set.eq_empty_or_nonempty {v : ℝ | ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), HeightAt p e m y v} with h0 | ⟨v₀, ε₀, hε₀, hv₀⟩
    · rw [h0]; exact finite_empty
    have hnp : ∀ y ∈ Ioo x (x + ε₀), edge e m y ≠ pole := fun y hy => by
      obtain ⟨_, _, _, hS, -⟩ := hsheet (hv₀ y hy)
      exact hS.1
    -- the sheets on this interval
    have hsub : ∀ j : Bool, {k : ℤ | ∃ y ∈ Ioo x (x + ε₀), Sheet e m j y k}.Subsingleton := by
      rintro j k ⟨y, hy, hk⟩ k' ⟨y', hy', hk'⟩
      exact turn_unique h hs hx hnp j hy hy' hk hk'
    refine ((Set.finite_iUnion fun dir : Bool => Set.finite_iUnion fun j : Bool => (hsub j).finite.image (hval p dir j))).subset ?_
    rintro v ⟨ε, hε, hv⟩
    obtain ⟨y, hy⟩ := exists_between (lt_min (show x < x + ε by linarith) (show x < x + ε₀ by linarith))
    obtain ⟨dir, j, k, hS, he⟩ := hsheet (hv y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩)
    exact mem_iUnion.2 ⟨dir, mem_iUnion.2 ⟨j, k, ⟨y, ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩, hS⟩, he.symm⟩⟩
  · choose ε₁ hε₁ hfin using fun j => sheets_finite h hs hx j
    refine ((Set.finite_iUnion fun dir : Bool => Set.finite_iUnion fun j : Bool => (hfin j).image (hval p dir j))).subset ?_
    rintro v ⟨ε, hε, hv⟩
    obtain ⟨y, hy⟩ := exists_between (lt_min (show x < x + ε by linarith) (lt_min (show x < x + ε₁ false by linarith [hε₁ false])
      (show x < x + ε₁ true by linarith [hε₁ true])))
    obtain ⟨dir, j, k, hS, he⟩ := hsheet (hv y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩)
    have hyj : y < x + ε₁ j := by
      have := hy.2.trans_le (min_le_right _ _)
      cases j
      exacts [this.trans_le (min_le_left _ _), this.trans_le (min_le_right _ _)]
    exact mem_iUnion.2 ⟨dir, mem_iUnion.2 ⟨j, k, ⟨y, ⟨by linarith [hy.1, hε₁ j], hyj⟩, hS⟩, he.symm⟩⟩

end

end IGBlueprint.Lib.N78_Dec
