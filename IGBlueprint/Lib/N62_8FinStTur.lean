import IGBlueprint.Lib.N29_1LineArg
import IGBlueprint.Lib.N62_8FinBkTurn
import IGBlueprint.Lib.N27_1FinSecant

/-!
# Node 62.8: the turn of a chart seen from the end of the cut

`exists_turnO` : the argument of the increments of a chart on a set between the open and the closed half-plane, with a
prescribed limit on the diagonal. `turn_past` : if the chart opens a cut `γ` from the origin to `f 0`, then the argument of
`f z - γ r`, followed from the start of the cut to its end, is the argument of `z` plus the turn between `0` and `z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin
open QuantumZipper (Hbar)

/-- The argument of the increments. -/
theorem exists_turnO {S : Set ℂ} (hHS : QuantumZipper.H ⊆ S) (hSH : S ⊆ Hbar) {W : ℂ → ℂ} (hc : ContinuousOn W S)
    (hd : DifferentiableOn ℂ W QuantumZipper.H) (hi : InjOn W S) {α : ℂ → ℝ} (hα : Lift QuantumZipper.H W α) {y₀ ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ z ∈ QuantumZipper.H, z ∈ ball (y₀ : ℂ) ρ → |α z| < π / 2) :
    ∃ L : ℂ → ℂ → ℝ, PairLift S W L ∧ (∀ z ∈ QuantumZipper.H, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) ∧
      ∀ a ∈ QuantumZipper.H, a ∈ ball (y₀ : ℂ) ρ → ∀ b ∈ QuantumZipper.H, b ∈ ball (y₀ : ℂ) ρ → a ≠ b → |L a b| < π / 2 := by
  have hH := QuantumZipper.isOpen_H
  have hne : (QuantumZipper.H).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  obtain ⟨L₀, hL₀⟩ := N29_5Fin.exists_pairLift convex_upper hH hne hHS (hSH.trans closure_upper.ge) hd hc hi
  have hL₁ : PairLift QuantumZipper.H W L₀ := PairLift.mono' hL₀ hHS
  set O := QuantumZipper.H ∩ ball (y₀ : ℂ) ρ with hO
  have hOo : IsOpen O := hH.inter isOpen_ball
  have hOc : Convex ℝ O := convex_upper.inter (convex_ball _ _)
  have hOn : O.Nonempty := by
    refine ⟨(y₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < ((y₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * Complex.I).im
      rw [N1_1.im_xt]; exact half_pos hρ
    · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      exact half_lt_self hρ
  obtain ⟨c₀, hc₀, hT₀⟩ := local_diag hOo hOc hOn (hd.mono inter_subset_left)
    (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).1) (PairLift.mono' hL₁ inter_subset_left)
    (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).2)
  have hall : ∀ z ∈ QuantumZipper.H, Tendsto (L₀ z) (𝓝[≠] z) (𝓝 (α z + c₀)) := by
    obtain ⟨z₁, hz₁⟩ := hOn
    let S₁ : Set ℂ := {z | Tendsto (L₀ z) (𝓝[≠] z) (𝓝 (α z + c₀))}
    have hloc : ∀ z₀ ∈ QuantumZipper.H, ∃ r > 0, ∃ c, ball z₀ r ⊆ QuantumZipper.H ∧
        ∀ z ∈ ball z₀ r, Tendsto (L₀ z) (𝓝[≠] z) (𝓝 (α z + c)) := by
      intro z₀ hz₀
      obtain ⟨r, hr, h1, h2, h3⟩ := local_alpha hd hα hz₀
      obtain ⟨c, -, h4⟩ := local_diag isOpen_ball (convex_ball z₀ r) ⟨z₀, mem_ball_self hr⟩
        (hd.mono h1) h2 (PairLift.mono' hL₁ h1) h3
      exact ⟨r, hr, c, h1, h4⟩
    have hS : QuantumZipper.H ⊆ S₁ := by
      refine convex_upper.isPreconnected.subset_of_closure_inter_subset (u := S₁ ∩ QuantumZipper.H)
        ?_ ⟨z₁, hz₁.1, hT₀ z₁ hz₁, hz₁.1⟩ ?_ |>.trans inter_subset_left
      · rw [Metric.isOpen_iff]
        rintro z₀ ⟨h1, h2⟩
        obtain ⟨r, hr, c, h3, h4⟩ := hloc z₀ h2
        have h5 := tendsto_nhds_unique h1 (h4 z₀ (mem_ball_self hr))
        have h6 : c₀ = c := by linarith
        exact ⟨r, hr, fun z hz => ⟨by show Tendsto _ _ _; rw [h6]; exact h4 z hz, h3 hz⟩⟩
      · rintro z₀ ⟨h1, h2⟩
        obtain ⟨r, hr, c, h3, h4⟩ := hloc z₀ h2
        obtain ⟨z, hz, hzr⟩ := Metric.mem_closure_iff.1 h1 r hr
        have hzb : z ∈ ball z₀ r := by rwa [mem_ball, dist_comm]
        have h5 := tendsto_nhds_unique hz.1 (h4 z hzb)
        have h6 : c₀ = c := by linarith
        exact ⟨by show Tendsto _ _ _; rw [h6]; exact h4 z₀ (mem_ball_self hr), h2⟩
    exact hS
  obtain ⟨a, ha, -⟩ := open_avoid hOo hOn 0 0
  obtain ⟨b, hb, hab, -⟩ := open_avoid hOo hOn a a
  have hM := (local_lift hOo hOc (hd.mono inter_subset_left)
    (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).1)).1
  have hpq := hc₀ a ha b hb hab.symm
  refine ⟨fun z w => L₀ z w - c₀, ⟨hL₀.1.sub continuousOn_const, fun z hz w hw hzw => ⟨?_, ?_⟩⟩, fun z hz => ?_,
    fun p hp hpb r hr hrb hpr => ?_⟩
  · have h1 := argOf_shift ((hL₁.2 a ha.1 b hb.1 hab.symm).1) ((hM.2 a ha b hb hab.symm).1)
      (hL₀.2 z hz w hw hzw).1
    have h2 : L₀ a b - (0 + (cis (-0) * quot W a b).arg) = c₀ := by linarith
    rwa [h2] at h1
  · show L₀ z w - c₀ = L₀ w z - c₀
    rw [(hL₀.2 z hz w hw hzw).2]
  · have := (hall z hz).sub_const c₀
    rwa [add_sub_cancel_right] at this
  · show |L₀ _ _ - c₀| < π / 2
    rw [hc₀ _ ⟨hp, hpb⟩ _ ⟨hr, hrb⟩ hpr, zero_add, add_sub_cancel_right]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_quot hOo hOc (hd.mono inter_subset_left)
      (fun z hz => (near_alpha hα hz.1 (hy z hz.1 hz.2)).1) ⟨hp, hpb⟩ ⟨hr, hrb⟩ hpr))

variable {S : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}

theorem argOf_pi {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) (h : |a - b| < 2 * π) : a = b :=
  N29_1.arg_close_eq ha hb h

/-- **The turn between the origin and a high point.** -/
theorem turn_high (hHS : QuantumZipper.H ⊆ S) (hSH : S ⊆ Hbar) (h0 : (0 : ℂ) ∈ S) (hc : ContinuousOn f Hbar)
    (hL : PairLift S f L) (hlow : ∀ z ∈ QuantumZipper.H, z.im ≤ (f z).im) {y₀ ρ : ℝ} (hρ : 0 < ρ) (hreal : (f y₀).im = 0)
    (hnear : ∀ a ∈ QuantumZipper.H, a ∈ ball (y₀ : ℂ) ρ → ∀ b ∈ QuantumZipper.H, b ∈ ball (y₀ : ℂ) ρ → a ≠ b → |L a b| < π / 2) :
    ∃ R > 0, ∀ y : ℝ, R < y → L 0 (y * Complex.I) = (f (y * Complex.I) - f 0).arg - ((y : ℂ) * Complex.I).arg := by
  have hHH : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  -- two points over `y₀`
  set d := ρ / 2 with hd
  have hd0 : 0 < d := half_pos hρ
  have hv : ∀ t : ℝ, ((y₀ : ℂ) + (t : ℂ) * Complex.I).im = t := fun t => N1_1.im_xt _ _
  have hb : ∀ t : ℝ, 0 < t → t ≤ d → (y₀ : ℂ) + (t : ℂ) * Complex.I ∈ ball (y₀ : ℂ) ρ := fun t ht htd => by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    exact htd.trans_lt (half_lt_self hρ)
  obtain ⟨e, he, hed, hfe⟩ : ∃ e : ℝ, 0 < e ∧ e < d ∧ (f ((y₀ : ℂ) + (e : ℂ) * Complex.I)).im < d := by
    have h1 : Tendsto (fun t : ℝ => (f ((y₀ : ℂ) + (t : ℂ) * Complex.I)).im) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousWithinAt f Hbar (y₀ : ℂ) := hc _ (show (0 : ℝ) ≤ ((y₀ : ℂ)).im by simp)
      have h3 := (Complex.continuous_im.tendsto _).comp (h2.tendsto.comp (N1_1.tendsto_up' y₀))
      rwa [hreal] at h3
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 d := Ioo_mem_nhdsGT hd0
    obtain ⟨e, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hd0)).and h2).exists
    exact ⟨e, h3, h4, h2⟩
  set z₂ := (y₀ : ℂ) + (e : ℂ) * Complex.I with hz₂
  set z₁ := (y₀ : ℂ) + (d : ℂ) * Complex.I with hz₁
  have m₂ : z₂ ∈ QuantumZipper.H := by show 0 < z₂.im; rw [hz₂, hv]; exact he
  have m₁ : z₁ ∈ QuantumZipper.H := by show 0 < z₁.im; rw [hz₁, hv]; exact hd0
  -- the arguments of increments with values in the half-plane
  have hcont : ∀ {X : Type} [TopologicalSpace X] {K : Set X} {g : X → ℂ}, ContinuousOn g K → (∀ x ∈ K, 0 < (g x).im) →
      ContinuousOn (fun x => (g x).arg) K := fun hg hp =>
    N27_5Fin.arg_contOn.comp hg fun x hx => ⟨(hp x hx).le, fun h => by have := hp x hx; rw [h] at this; simp at this⟩
  have hne0 : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h h' => by rw [h'] at h; simp at h
  -- the first step: the second point goes up
  have s1 : ∀ z : ℂ, d ≤ z.im → L z₂ z = (f z - f z₂).arg - (z - z₂).arg := by
    have hK : IsPreconnected {z : ℂ | d ≤ z.im} := (convex_halfSpace_im_ge d).isPreconnected
    have a1 : ∀ z ∈ {z : ℂ | d ≤ z.im}, z ∈ QuantumZipper.H := fun z hz => hd0.trans_le hz
    have a2 : ∀ z ∈ {z : ℂ | d ≤ z.im}, 0 < (z - z₂).im := fun z hz => by
      rw [Complex.sub_im, hz₂, hv]; have : d ≤ z.im := hz; linarith
    have a3 : ∀ z ∈ {z : ℂ | d ≤ z.im}, 0 < (f z - f z₂).im := fun z hz => by
      rw [Complex.sub_im]; have : d ≤ z.im := hz; linarith [hlow z (a1 z hz)]
    have a4 : ∀ z ∈ {z : ℂ | d ≤ z.im}, z₂ ≠ z := fun z hz h => hne0 (a2 z hz) (by rw [h, sub_self])
    have k1 : ContinuousOn (L z₂) {z : ℂ | d ≤ z.im} :=
      hL.1.comp (f := fun w => (z₂, w)) (continuous_const.prodMk continuous_id).continuousOn
        fun w hw => ⟨hHS m₂, hHS (a1 w hw), a4 w hw⟩
    have k2 := (hcont (((hc.mono hHH).mono a1).sub continuousOn_const) a3).sub
      (hcont ((continuous_id.sub (continuous_const (y := z₂))).continuousOn) a2)
    have k3 : ∀ z ∈ {z : ℂ | d ≤ z.im}, ArgOf ((f z - f z₂).arg - (z - z₂).arg) ((f z - f z₂) / (z - z₂)) := fun z hz =>
      N4_2.argOf_div (hne0 (a3 z hz)) (hne0 (a2 z hz))
    have hd1 : d ≤ z₁.im := by rw [hz₁, hv]
    have k4 : ∀ z ∈ {z : ℂ | d ≤ z.im}, ArgOf (L z₂ z) ((f z - f z₂) / (z - z₂)) := fun z hz =>
      (hL.2 z₂ (hHS m₂) z (hHS (a1 z hz)) (a4 z hz)).1
    have k5 : L z₂ z₁ = (f z₁ - f z₂).arg - (z₁ - z₂).arg := by
      refine argOf_pi (k4 z₁ hd1) (k3 z₁ hd1) ?_
      have h1 := hnear z₂ m₂ (hb e he hed.le) z₁ m₁ (hb d hd0 le_rfl) (a4 z₁ hd1)
      have h2 := Complex.arg_nonneg_iff.2 (a3 z₁ hd1).le
      have h3 := Complex.arg_nonneg_iff.2 (a2 z₁ hd1).le
      have h4 := Complex.arg_le_pi (f z₁ - f z₂)
      have h5 := Complex.arg_le_pi (z₁ - z₂)
      rw [abs_lt] at h1 ⊢
      constructor <;> linarith [Real.pi_pos]
    intro z hz
    have h1 := lift_diff hK k1 k2 (G := fun z => (f z - f z₂) / (z - z₂)) k4 k3 (x := z) (y := z₁) hz hd1
    simp only [Pi.sub_apply, id] at h1
    rw [k5, sub_self] at h1
    exact sub_eq_zero.1 h1
  -- the second step: the first point goes to the origin
  set R₀ := ‖z₂‖ + 1 with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  have hcp : IsCompact (closedBall (0 : ℂ) R₀ ∩ Hbar) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨M, hM⟩ := hcp.exists_bound_of_continuousOn (hc.mono inter_subset_right)
  refine ⟨max (max R₀ M) d, lt_max_of_lt_right hd0, fun y hy => ?_⟩
  have y1 : R₀ < y := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hy
  have y2 : M < y := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hy
  have y3 : d < y := (le_max_right _ _).trans_lt hy
  set z := (y : ℂ) * Complex.I with hz
  have zi : z.im = y := by simp [hz]
  have mz : z ∈ QuantumZipper.H := by show 0 < z.im; rw [zi]; exact hd0.trans y3
  set K := S ∩ ball (0 : ℂ) R₀ with hK
  have hKp : IsPreconnected K := by
    have h1 : Convex ℝ (QuantumZipper.H ∩ ball (0 : ℂ) R₀) := convex_upper.inter (convex_ball _ _)
    refine h1.isPreconnected.subset_closure (inter_subset_inter_left _ hHS) ?_
    rintro w ⟨h2, h3⟩
    rw [inter_comm]
    refine isOpen_ball.inter_closure ⟨h3, ?_⟩
    rw [closure_upper]; exact hSH h2
  have b1 : ∀ p ∈ K, 0 < (z - p).im := fun p hp => by
    have h1 := (Complex.abs_im_le_norm p).trans_lt (mem_ball_zero_iff.1 hp.2)
    rw [Complex.sub_im, zi]; linarith [(abs_lt.1 h1).2]
  have b2 : ∀ p ∈ K, 0 < (f z - f p).im := fun p hp => by
    have h1 := (Complex.abs_im_le_norm (f p)).trans (hM p ⟨ball_subset_closedBall hp.2, hSH hp.1⟩)
    have h2 := hlow z mz
    rw [Complex.sub_im]; rw [zi] at h2; linarith [(abs_le.1 h1).2]
  have b3 : ∀ p ∈ K, p ≠ z := fun p hp h => hne0 (b1 p hp) (by rw [h, sub_self])
  have k1 : ContinuousOn (fun p => L p z) K :=
    hL.1.comp (f := fun w => (w, z)) (continuous_id.prodMk continuous_const).continuousOn
      fun w hw => ⟨hw.1, hHS mz, b3 w hw⟩
  have k2 := (hcont (g := fun p => f z - f p) (continuousOn_const.sub ((hc.mono hSH).mono inter_subset_left)) b2).sub
    (hcont (g := fun p => z - p) (continuous_const.sub continuous_id).continuousOn b1)
  have c2 : z₂ ∈ K := ⟨hHS m₂, by rw [mem_ball_zero_iff, hR₀]; linarith⟩
  have c0 : (0 : ℂ) ∈ K := ⟨h0, mem_ball_self hR₀0⟩
  have h1 := lift_diff hKp k1 k2 (G := fun p => (f z - f p) / (z - p))
    (fun p hp => (hL.2 p hp.1 z (hHS mz) (b3 p hp)).1)
    (fun p hp => N4_2.argOf_div (hne0 (b2 p hp)) (hne0 (b1 p hp))) c0 c2
  simp only [Pi.sub_apply] at h1
  rw [s1 z (by rw [zi]; exact y3.le), sub_self, sub_zero] at h1
  exact sub_eq_zero.1 h1

/-- **The argument seen along the cut.** -/
theorem turn_past (hHS : QuantumZipper.H ⊆ S) (h0 : (0 : ℂ) ∈ S) (hc : ContinuousOn f Hbar)
    (hm : MapsTo f QuantumZipper.H QuantumZipper.H)
    (hL : PairLift S f L) (hlow : ∀ z ∈ QuantumZipper.H, z.im ≤ (f z).im)
    (hhigh : ∃ R > 0, ∀ y : ℝ, R < y → L 0 (y * Complex.I) = (f (y * Complex.I) - f 0).arg - ((y : ℂ) * Complex.I).arg)
    {γ : ℝ → ℂ} {q : ℝ} (hq : 0 ≤ q) (hγ : ContinuousOn γ (Icc 0 q)) (g0 : γ 0 = 0) (gq : γ q = f 0)
    (hoff : ∀ r ∈ Icc 0 q, ∀ z ∈ QuantumZipper.H, f z ≠ γ r) {z : ℂ} (hz : z ∈ QuantumZipper.H) {β : ℝ → ℝ}
    (hβ : ContinuousOn β (Icc 0 q)) (hβa : ∀ r ∈ Icc 0 q, ArgOf (β r) (f z - γ r)) (b0 : β 0 = (f z).arg) :
    β q = z.arg + L 0 z := by
  have hHH : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  have hne0 : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h h' => by rw [h'] at h; simp at h
  have hcont : ∀ {K : Set ℝ} {g : ℝ → ℂ}, ContinuousOn g K → (∀ x ∈ K, 0 < (g x).im) →
      ContinuousOn (fun x => (g x).arg) K := fun hg hp =>
    N27_5Fin.arg_contOn.comp hg fun x hx => ⟨(hp x hx).le, hne0 (hp x hx)⟩
  obtain ⟨R, hR0, hR⟩ := hhigh
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := q)).exists_bound_of_continuousOn hγ
  set y := max R M + 1 with hy
  have y1 : R < y := by linarith [le_max_left R M]
  have y2 : M < y := by linarith [le_max_right R M]
  set z₁ := (y : ℂ) * Complex.I with hz₁
  have zi : z₁.im = y := by simp [hz₁]
  have mz₁ : z₁ ∈ QuantumZipper.H := by show 0 < z₁.im; rw [zi]; exact hR0.trans y1
  -- the way from `z` to the high point
  set cl : ℝ → ℝ → ℝ := fun b x => max 0 (min x b) with hcl
  have cl_mem : ∀ {b : ℝ}, 0 ≤ b → ∀ x, cl b x ∈ Icc 0 b := fun hb x => ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
  have cl_eq : ∀ {b x : ℝ}, x ∈ Icc 0 b → cl b x = x := fun hx => by
    simp only [hcl]; rw [min_eq_left hx.2, max_eq_right hx.1]
  have cl_cont : ∀ b, Continuous (cl b) := fun b => continuous_const.max (continuous_id.min continuous_const)
  set c : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * z + (s : ℂ) * z₁ with hcdef
  have c_mem : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ QuantumZipper.H := fun s hs => by
    have := convex_upper hz mz₁ (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa only [Complex.real_smul] using this
  have c_cont : Continuous c := by fun_prop
  have c0 : c 0 = z := by simp [hcdef]
  have c1 : c 1 = z₁ := by simp [hcdef]
  set B : ℝ × ℝ → ℂ := fun p => f (c (cl 1 p.2)) - γ (cl q p.1) with hB
  have hBc : ContinuousOn B univ := by
    refine ContinuousOn.sub ?_ ?_
    · exact (hc.mono hHH).comp (c_cont.comp ((cl_cont 1).comp continuous_snd)).continuousOn
        fun p _ => c_mem _ (cl_mem zero_le_one _)
    · exact hγ.comp ((cl_cont q).comp continuous_fst).continuousOn fun p _ => cl_mem hq _
  obtain ⟨Λ, hΛ, hΛe⟩ := N27_1Fin.exists_lift isOpen_univ convex_univ ⟨(0, 0), trivial⟩ hBc
    (fun p _ => sub_ne_zero.2 (hoff _ (cl_mem hq _) _ (c_mem _ (cl_mem zero_le_one _))))
  have hΛa : ∀ r ∈ Icc 0 q, ∀ s ∈ Icc (0 : ℝ) 1, ArgOf (Λ (r, s)).im (f (c s) - γ r) := fun r hr s hs => by
    have := N27_1Fin.argOf_im (hΛe (r, s) trivial)
    simp only [hB, cl_eq hr, cl_eq hs] at this
    exact this
  have hΛr : ∀ s, ContinuousOn (fun r => (Λ (r, s)).im) (Icc 0 q) := fun s =>
    Complex.continuous_im.comp_continuousOn (hΛ.comp (f := fun r => (r, s)) (by fun_prop) fun _ _ => trivial)
  have hΛs : ∀ r, ContinuousOn (fun s => (Λ (r, s)).im) (Icc 0 1) := fun r =>
    Complex.continuous_im.comp_continuousOn (hΛ.comp (f := fun s => (r, s)) (by fun_prop) fun _ _ => trivial)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have j0 : (0 : ℝ) ∈ Icc 0 q := ⟨le_rfl, hq⟩
  have jq : q ∈ Icc 0 q := ⟨hq, le_rfl⟩
  have fc : ContinuousOn (fun s => f (c s)) (Icc 0 1) := (hc.mono hHH).comp c_cont.continuousOn c_mem
  -- the four sides
  have e4 := lift_diff isPreconnected_Icc (hΛr 0) hβ (fun r hr => hΛa r hr 0 i0)
    (fun r hr => by have := hβa r hr; rwa [← c0] at this) jq j0
  have t1 : ∀ r ∈ Icc 0 q, 0 < (f (c 1) - γ r).im := fun r hr => by
    have h1 := (Complex.abs_im_le_norm (γ r)).trans (hM r hr)
    have h2 := hlow z₁ mz₁
    rw [Complex.sub_im, c1]; rw [zi] at h2; linarith [(abs_le.1 h1).2]
  have e1 := lift_diff isPreconnected_Icc (hΛr 1) (hcont (continuousOn_const.sub hγ) t1) (fun r hr => hΛa r hr 1 i1)
    (fun r hr => N27_1Fin.argOf_arg (hne0 (t1 r hr))) jq j0
  have t2 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (f (c s)).im := fun s hs => hm (c_mem s hs)
  have e2 := lift_diff isPreconnected_Icc (hΛs 0) (hcont fc t2) (fun s hs => hΛa 0 j0 s hs)
    (fun s hs => by rw [g0, sub_zero]; exact N27_1Fin.argOf_arg (hne0 (t2 s hs))) i0 i1
  have t3 : ∀ s ∈ Icc (0 : ℝ) 1, (0 : ℂ) ≠ c s := fun s hs => (hne0 (c_mem s hs)).symm
  have k3 : ContinuousOn (fun s => (c s).arg + L 0 (c s)) (Icc 0 1) :=
    (hcont c_cont.continuousOn c_mem).add (hL.1.comp (f := fun s => ((0 : ℂ), c s)) (by fun_prop)
      fun s hs => ⟨h0, hHS (c_mem s hs), t3 s hs⟩)
  have e3 := lift_diff isPreconnected_Icc (hΛs q) k3 (fun s hs => hΛa q jq s hs) (fun s hs => by
    have h1 := N29_1.argOf_product (N27_1Fin.argOf_arg (t3 s hs).symm) ((hL.2 0 h0 (c s) (hHS (c_mem s hs)) (t3 s hs)).1)
    rw [sub_zero, mul_div_cancel₀ _ (t3 s hs).symm] at h1
    rw [gq]; exact h1) i0 i1
  simp only [c0, c1, Pi.sub_apply] at e1 e2 e3 e4
  rw [b0] at e4
  rw [gq, g0, sub_zero] at e1
  rw [hR y y1] at e3
  linarith

end IGBlueprint.Lib.N62_8Fin
