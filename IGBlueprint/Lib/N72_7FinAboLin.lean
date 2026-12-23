import IGBlueprint.Lib.N72_7FinCcbLin

/-!
# Node 72.7, `AbkOld`: two facts of plane topology

`real_up`: the real points off the wall which are not between `0` and `c` are above the line of the wall. `conn`: the part of a lower side `Dn` in a component `E` of the half-plane
is connected, if beyond each of its real points all real points up to `b` belong to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_7Fin.Ccb (Lw lwl lwl_lo)

variable {A : ℝ → ℂ} {c : ℝ}

theorem cvx (f : ℂ →ₗ[ℝ] ℝ) (a : ℝ) : Convex ℝ {z : ℂ | a < f z} := (convex_Ioi a).is_linear_preimage f.isLinear
theorem cvx' (f : ℂ →ₗ[ℝ] ℝ) (a : ℝ) : Convex ℝ {z : ℂ | f z < a} := (convex_Iio a).is_linear_preimage f.isLinear

theorem up_sub (W : Lw A c) {R₁ R₂ R₃ : Set ℂ} (c1 : Convex ℝ R₁) (c2 : Convex ℝ R₂) (c3 : Convex ℝ R₃) (h12 : (R₁ ∩ R₂).Nonempty) (h23 : (R₂ ∩ R₃).Nonempty)
    (d1 : ∀ s, lwl A c s ∉ R₁) (d2 : ∀ s, lwl A c s ∉ R₂) (d3 : ∀ s, lwl A c s ∉ R₃) (hY : ∃ Y : ℝ, ∀ y ≥ Y, (y : ℂ) * Complex.I ∈ R₃) :
    R₁ ⊆ upSet (lwl A c) ∧ R₂ ⊆ upSet (lwl A c) ∧ R₃ ⊆ upSet (lwl A c) := by
  obtain ⟨o1, o2, d, e, -, -, ⟨Y, hY'⟩, -⟩ := W.line.sides
  obtain ⟨Y₃, hY₃⟩ := hY
  have k1 : IsPreconnected (R₁ ∪ R₂) := c1.isPreconnected.union' h12 c2.isPreconnected
  have k2 : IsPreconnected (R₁ ∪ R₂ ∪ R₃) := k1.union' (h23.mono fun z hz => ⟨Or.inr hz.1, hz.2⟩) c3.isPreconnected
  have hoff : R₁ ∪ R₂ ∪ R₃ ⊆ upSet (lwl A c) ∪ downSet (lwl A c) := by
    rw [e]
    rintro _ hz ⟨s, rfl⟩
    rcases hz with (hz | hz) | hz
    exacts [d1 s hz, d2 s hz, d3 s hz]
  have h1 : R₁ ∪ R₂ ∪ R₃ ⊆ upSet (lwl A c) :=
    k2.subset_left_of_subset_union o1 o2 d hoff ⟨((max Y Y₃ : ℝ) : ℂ) * Complex.I, Or.inr (hY₃ _ (le_max_right _ _)), hY' _ (le_max_left _ _)⟩
  exact ⟨fun z hz => h1 (Or.inl (Or.inl hz)), fun z hz => h1 (Or.inl (Or.inr hz)), fun z hz => h1 (Or.inr hz)⟩

theorem up_lim (W : Lw A c) {R₁ : Set ℂ} (h1 : R₁ ⊆ upSet (lwl A c)) {x : ℝ}
    (hx : ∀ ε > 0, ∃ δ > 0, δ < ε ∧ (⟨x, -δ⟩ : ℂ) ∈ R₁) (h : (x : ℂ) ∉ range (lwl A c)) : (x : ℂ) ∈ upSet (lwl A c) := by
  refine (W.up_or h).resolve_right (W.not_down ?_)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, h2, h3, h4⟩ := hx ε hε
  refine ⟨_, h1 h4, ?_⟩
  rw [dist_eq_norm, show (x : ℂ) - ⟨x, -δ⟩ = ((δ : ℝ) : ℂ) * Complex.I from Complex.ext (by simp) (by simp), norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h2]
  exact h3

/-- **The points above.** -/
theorem up_reg (W : Lw A c) : ∃ M ≥ c + 1, ({z : ℂ | z.re < 0} ∩ {z | z.im < 0} ∩ {z | -1 < z.im} ∩ {z | 0 < z.im - z.re} ⊆ upSet (lwl A c)) ∧
    ({z : ℂ | c < z.re} ∩ {z | z.im < 0} ∩ {z | -1 < z.im} ∩ {z | c < z.im + z.re} ⊆ upSet (lwl A c)) ∧
    (∀ z : ℂ, z.re < -M → -1 < z.im → z ∈ upSet (lwl A c)) ∧ (∀ z : ℂ, M < z.re → -1 < z.im → z ∈ upSet (lwl A c)) ∧ ∀ z : ℂ, M < z.im → z ∈ upSet (lwl A c) := by
  have hc := W.pos
  obtain ⟨M', hM'⟩ := (isCompact_Icc.image_of_continuousOn W.cont).isBounded.exists_norm_le
  set M : ℝ := max M' (c + 1) with hM
  have hM1 : c + 1 ≤ M := le_max_right _ _
  have cs : ∀ s : ℝ, (s ≤ 0 ∧ (lwl A c s).re = s ∧ (lwl A c s).im = max (-1) s) ∨ (0 ≤ (lwl A c s).im ∧ |(lwl A c s).re| ≤ M ∧ |(lwl A c s).im| ≤ M) ∨
      (1 ≤ s ∧ (lwl A c s).re = c + (s - 1) ∧ (lwl A c s).im = max (-1) (1 - s)) := fun s => by
    rcases le_total s 0 with h0 | h0
    · left; rw [lwl_lo h0]; exact ⟨h0, rfl, rfl⟩
    · rcases le_total s 1 with h1 | h1
      · right; left
        have hm : (1 - s) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [W.lwl_mid ⟨h0, h1⟩]
        have h2 : ‖A (1 - s)‖ ≤ M := (hM' _ ⟨_, hm, rfl⟩).trans (le_max_left _ _)
        exact ⟨W.im _ hm, (Complex.abs_re_le_norm _).trans h2, (Complex.abs_im_le_norm _).trans h2⟩
      · right; right; rw [W.lwl_hi h1]; exact ⟨h1, rfl, rfl⟩
  have m1 : ∀ s : ℝ, -1 ≤ max (-1) s := fun s => le_max_left _ _
  have m2 : ∀ s : ℝ, s ≤ max (-1) s := fun s => le_max_right _ _
  have m3 : ∀ s : ℝ, s ≤ 0 → max (-1) s ≤ 0 := fun s hs => max_le (by norm_num) hs
  have d3 : ∀ s, lwl A c s ∉ {z : ℂ | M < Complex.imLm z} := fun s (hz : M < (lwl A c s).im) => by
    rcases cs s with ⟨a, -, e⟩ | ⟨-, -, e⟩ | ⟨a, -, e⟩
    · rw [e] at hz; linarith [m3 s a]
    · linarith [(abs_le.1 e).2]
    · rw [e] at hz; linarith [m3 (1 - s) (by linarith)]
  have hY : ∃ Y : ℝ, ∀ y ≥ Y, (y : ℂ) * Complex.I ∈ {z : ℂ | M < Complex.imLm z} :=
    ⟨M + 1, fun y hy => by show M < ((y : ℂ) * Complex.I).im; simp; linarith⟩
  have H1 := by
    refine up_sub W (R₁ := {z | Complex.reLm z < 0} ∩ {z | Complex.imLm z < 0} ∩ {z | -1 < Complex.imLm z} ∩ {z | 0 < (Complex.imLm - Complex.reLm) z})
      (R₂ := {z | Complex.reLm z < -M} ∩ {z | -1 < Complex.imLm z}) (R₃ := {z | M < Complex.imLm z})
      (((cvx' _ _).inter (cvx' _ _)).inter (cvx _ _) |>.inter (cvx _ _)) ((cvx' _ _).inter (cvx _ _)) (cvx _ _)
      ⟨⟨-(M + 1), -(1 / 2)⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩ ⟨⟨-(M + 1), M + 1⟩, ⟨?_, ?_⟩, ?_⟩ (fun s hz => ?_) (fun s hz => ?_) d3 hY
    any_goals (simp; try linarith)
    · obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := hz
      replace z1 : (lwl A c s).re < 0 := z1
      replace z2 : (lwl A c s).im < 0 := z2
      replace z4 : 0 < (lwl A c s).im - (lwl A c s).re := z4
      replace z3 : -1 < (lwl A c s).im := z3
      rcases cs s with ⟨a, e, e'⟩ | ⟨a, -, -⟩ | ⟨a, e, -⟩
      · rw [e'] at z3 z4; rw [e] at z4
        rcases max_choice (-1) s with h5 | h5 <;> rw [h5] at z3 z4 <;> linarith
      · linarith
      · rw [e] at z1; linarith
    · obtain ⟨z1, z3⟩ := hz
      replace z1 : (lwl A c s).re < -M := z1
      replace z3 : -1 < (lwl A c s).im := z3
      rcases cs s with ⟨a, e, e'⟩ | ⟨-, a, -⟩ | ⟨a, e, -⟩
      · rw [e'] at z3; rw [e] at z1; rw [max_eq_left (by linarith)] at z3; linarith
      · linarith [(abs_le.1 a).1]
      · rw [e] at z1; linarith
  have H2 := by
    refine up_sub W (R₁ := {z | c < Complex.reLm z} ∩ {z | Complex.imLm z < 0} ∩ {z | -1 < Complex.imLm z} ∩ {z | c < (Complex.imLm + Complex.reLm) z})
      (R₂ := {z | M < Complex.reLm z} ∩ {z | -1 < Complex.imLm z}) (R₃ := {z | M < Complex.imLm z})
      (((cvx _ _).inter (cvx' _ _)).inter (cvx _ _) |>.inter (cvx _ _)) ((cvx _ _).inter (cvx _ _)) (cvx _ _)
      ⟨⟨M + 1, -(1 / 2)⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩ ⟨⟨M + 1, M + 1⟩, ⟨?_, ?_⟩, ?_⟩ (fun s hz => ?_) (fun s hz => ?_) d3 hY
    any_goals (simp; try linarith)
    · obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := hz
      replace z1 : c < (lwl A c s).re := z1
      replace z2 : (lwl A c s).im < 0 := z2
      replace z4 : c < (lwl A c s).im + (lwl A c s).re := z4
      replace z3 : -1 < (lwl A c s).im := z3
      rcases cs s with ⟨a, e, e'⟩ | ⟨a, -, -⟩ | ⟨a, e, e'⟩
      · rw [e] at z1; linarith
      · linarith
      · rw [e'] at z3 z4; rw [e] at z4
        rcases max_choice (-1) (1 - s) with h5 | h5 <;> rw [h5] at z3 z4 <;> linarith
    · obtain ⟨z1, z3⟩ := hz
      replace z1 : M < (lwl A c s).re := z1
      replace z3 : -1 < (lwl A c s).im := z3
      rcases cs s with ⟨a, e, e'⟩ | ⟨-, a, -⟩ | ⟨a, e, e'⟩
      · rw [e] at z1; linarith
      · linarith [(abs_le.1 a).2]
      · rw [e'] at z3; rw [e] at z1; rw [max_eq_left (by linarith)] at z3; linarith
  exact ⟨M, hM1, H1.1, H2.1, fun z h1 h2 => H1.2.1 ⟨h1, h2⟩, fun z h1 h2 => H2.2.1 ⟨h1, h2⟩, fun z h1 => H1.2.2 h1⟩

/-- **The real points outside are above.** -/
theorem real_up (W : Lw A c) {x : ℝ} (hx : x < 0 ∨ c < x) (h : (x : ℂ) ∉ range (lwl A c)) : (x : ℂ) ∈ upSet (lwl A c) := by
  obtain ⟨-, -, h1, h2, -⟩ := up_reg W
  rcases hx with hx | hx
  · refine up_lim W h1 (fun ε hε => ?_) h
    refine ⟨min (ε / 2) (min (1 / 2) (-x / 2)), lt_min (by linarith) (lt_min (by norm_num) (by linarith)), (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have k1 : min (ε / 2) (min (1 / 2) (-x / 2)) ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have k2 : min (ε / 2) (min (1 / 2) (-x / 2)) ≤ -x / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have k3 : 0 < min (ε / 2) (min (1 / 2) (-x / 2)) := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    set δ := min (ε / 2) (min (1 / 2) (-x / 2))
    exact ⟨⟨⟨hx, show -δ < 0 by linarith⟩, show -1 < -δ by linarith⟩, show 0 < -δ - x by linarith⟩
  · refine up_lim W h2 (fun ε hε => ?_) h
    refine ⟨min (ε / 2) (min (1 / 2) ((x - c) / 2)), lt_min (by linarith) (lt_min (by norm_num) (by linarith)), (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have k1 : min (ε / 2) (min (1 / 2) ((x - c) / 2)) ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have k2 : min (ε / 2) (min (1 / 2) ((x - c) / 2)) ≤ (x - c) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have k3 : 0 < min (ε / 2) (min (1 / 2) ((x - c) / 2)) := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    set δ := min (ε / 2) (min (1 / 2) ((x - c) / 2))
    exact ⟨⟨⟨hx, show -δ < 0 by linarith⟩, show -1 < -δ by linarith⟩, show c < -δ + x by linarith⟩

/-! ### A connected part -/

theorem cvx_half (y ρ : ℝ) : IsPreconnected (ball (y : ℂ) ρ ∩ QuantumZipper.H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- **A connected part of a side.** -/
theorem conn {Dn E Tr : Set ℂ} {b : ℝ} (oD : IsOpen Dn) (pD : IsPreconnected Dn) {z₀ : ℂ} (hz₀ : z₀ ∈ Dn) (hz₀' : z₀.im < 0) (dT : Disjoint Dn Tr)
    (oE : IsOpen E) (eH : E ⊆ QuantumZipper.H) (eC : ∀ z ∈ closure E, 0 < z.im → z ∉ Tr → z ∈ E)
    (rD : ∀ y : ℝ, (y : ℂ) ∈ Dn → y < b)
    (up : ∀ y : ℝ, (y : ℂ) ∈ Dn → (y : ℂ) ∈ closure E → ∀ y' ∈ Ico y b, (y' : ℂ) ∈ Dn ∧ (y' : ℂ) ∈ closure E) :
    IsPreconnected (Dn ∩ E) ∧ ∀ y : ℝ, (y : ℂ) ∈ Dn → (y : ℂ) ∈ closure E → ∃ ρ > 0, ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ Dn ∩ E := by
  have half : ∀ y : ℝ, (y : ℂ) ∈ Dn → (y : ℂ) ∈ closure E → ∃ ρ > 0, ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ Dn ∩ E := fun y h1 h2 => by
    obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 oD _ h1
    obtain ⟨e, he, he'⟩ := mem_closure_iff.1 h2 _ isOpen_ball (mem_ball_self hρ)
    refine ⟨ρ, hρ, fun z hz => ⟨h3 hz.1, ?_⟩⟩
    refine (cvx_half y ρ).subset_of_closure_inter_subset oE ⟨e, ⟨he, eH he'⟩, he'⟩ (fun w hw => eC w hw.1 hw.2.2 fun h4 => ?_) hz
    exact disjoint_left.1 dT (h3 hw.2.1) h4
  refine ⟨?_, half⟩
  have oR : IsOpen (Dn ∩ E) := oD.inter oE
  -- a clopen part has a real limit point in `Dn`
  have key : ∀ R₁ R₂ : Set ℂ, IsOpen R₁ → IsOpen R₂ → Disjoint R₁ R₂ → Dn ∩ E = R₁ ∪ R₂ → R₁.Nonempty →
      ∃ y : ℝ, (y : ℂ) ∈ Dn ∧ ∀ y' ∈ Ico y b, ∃ ρ > 0, ball (y' : ℂ) ρ ∩ QuantumZipper.H ⊆ R₁ := fun R₁ R₂ o1 o2 d e hne => by
    have s1 : R₁ ⊆ Dn ∩ E := by rw [e]; exact subset_union_left
    have h1 : ∃ y : ℝ, (y : ℂ) ∈ Dn ∧ (y : ℂ) ∈ closure R₁ := by
      by_contra! hno
      obtain ⟨w, hw⟩ := hne
      have : Dn ⊆ R₁ := pD.subset_of_closure_inter_subset o1 ⟨w, (s1 hw).1, hw⟩ fun z hz => by
        have h2 : 0 ≤ z.im := closure_minimal (fun a ha => le_of_lt (show 0 < a.im from eH (s1 ha).2) : R₁ ⊆ {z | 0 ≤ z.im}) (isClosed_le continuous_const Complex.continuous_im) hz.1
        rcases h2.eq_or_lt with h3 | h3
        · have e2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h3])
          rw [e2] at hz
          exact absurd hz.1 (hno _ hz.2)
        · have h4 : z ∈ E := eC z (closure_mono (fun a ha => (s1 ha).2) hz.1) h3 (disjoint_left.1 dT hz.2)
          have h5 : z ∈ R₁ ∪ R₂ := by rw [← e]; exact ⟨hz.2, h4⟩
          refine h5.resolve_right fun h6 => ?_
          obtain ⟨a, a1, a2⟩ := mem_closure_iff.1 hz.1 _ o2 h6
          exact disjoint_left.1 d a2 a1
      have h7 := eH (s1 (this hz₀)).2
      exact absurd hz₀' (not_lt.2 (le_of_lt h7))
    obtain ⟨y, hy, hyc⟩ := h1
    have hyE : (y : ℂ) ∈ closure E := closure_mono (fun a ha => (s1 ha).2) hyc
    -- a half disc at a limit point
    have loc : ∀ y' ∈ Ico y b, (y' : ℂ) ∈ closure R₁ → ∃ ρ > 0, ball (y' : ℂ) ρ ∩ QuantumZipper.H ⊆ R₁ := fun y' hy' hc => by
      obtain ⟨a1, a2⟩ := up y hy hyE y' hy'
      obtain ⟨ρ, hρ, h3⟩ := half y' a1 a2
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hc _ isOpen_ball (mem_ball_self hρ)
      exact ⟨ρ, hρ, (cvx_half y' ρ).subset_left_of_subset_union o1 o2 d (by rw [← e]; exact h3) ⟨w, ⟨w1, eH (s1 w2).2⟩, w2⟩⟩
    refine ⟨y, hy, ?_⟩
    set U : Set ℝ := {y' | ∃ ρ > 0, ball (y' : ℂ) ρ ∩ QuantumZipper.H ⊆ R₁} with hU
    have oU : IsOpen U := by
      refine Metric.isOpen_iff.2 fun y' ⟨ρ, hρ, h3⟩ => ⟨ρ / 2, half_pos hρ, fun y'' h4 => ⟨ρ / 2, half_pos hρ, fun z hz => h3 ⟨?_, hz.2⟩⟩⟩
      have h5 : dist (y'' : ℂ) y' < ρ / 2 := by rw [Complex.isometry_ofReal.dist_eq]; exact h4
      have h6 : dist z y'' < ρ / 2 := hz.1
      have := dist_triangle z (y'' : ℂ) y'
      show dist z y' < ρ; linarith
    have hyb := rD y hy
    refine isPreconnected_Ico.subset_of_closure_inter_subset oU ⟨y, ⟨le_rfl, hyb⟩, loc y ⟨le_rfl, hyb⟩ hyc⟩ fun y' hy' => loc y' hy'.2 ?_
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y'', ⟨ρ, hρ, h3⟩, h4⟩ := Metric.mem_closure_iff.1 hy'.1 (ε / 2) (half_pos hε)
    have hm : 0 < min (ρ / 2) (ε / 4) := lt_min (by linarith) (by linarith)
    have hm1 := min_le_left (ρ / 2) (ε / 4)
    have hm2 := min_le_right (ρ / 2) (ε / 4)
    have h5 : dist (y'' : ℂ) ((y'' : ℂ) + ((min (ρ / 2) (ε / 4) : ℝ) : ℂ) * Complex.I) = min (ρ / 2) (ε / 4) := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    refine ⟨(y'' : ℂ) + ((min (ρ / 2) (ε / 4) : ℝ) : ℂ) * Complex.I, h3 ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_comm, h5]; linarith
    · show 0 < ((y'' : ℂ) + ((min (ρ / 2) (ε / 4) : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]; exact hm
    · have h6 : dist (y' : ℂ) y'' < ε / 2 := by rw [Complex.isometry_ofReal.dist_eq]; exact h4
      refine (dist_triangle _ (y'' : ℂ) _).trans_lt ?_
      rw [h5]; linarith
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u w ou ow hs hd
  by_contra hno
  rw [not_or] at hno
  obtain ⟨⟨a, a1, a2⟩, a', a3, a4⟩ := And.imp not_subset.1 not_subset.1 hno
  have dd : Disjoint ((Dn ∩ E) ∩ w) ((Dn ∩ E) ∩ u) := disjoint_left.2 fun z h1 h2 => by
    have : z ∈ (Dn ∩ E) ∩ (u ∩ w) := ⟨h1.1, h2.2, h1.2⟩
    rw [hd] at this; exact this
  have ee : Dn ∩ E = (Dn ∩ E) ∩ w ∪ (Dn ∩ E) ∩ u := by
    rw [← inter_union_distrib_left, union_comm, inter_eq_left.2 hs]
  obtain ⟨y₁, h1, k1⟩ := key _ _ (oR.inter ow) (oR.inter ou) dd ee ⟨a, a1, (hs a1).resolve_left a2⟩
  obtain ⟨y₂, h2, k2⟩ := key _ _ (oR.inter ou) (oR.inter ow) dd.symm (by rw [union_comm]; exact ee) ⟨a', a3, (hs a3).resolve_right a4⟩
  have hm : max y₁ y₂ < b := max_lt (rD _ h1) (rD _ h2)
  obtain ⟨ρ₁, r1, s1⟩ := k1 _ ⟨le_max_left _ _, hm⟩
  obtain ⟨ρ₂, r2, s2⟩ := k2 _ ⟨le_max_right _ _, hm⟩
  set y := max y₁ y₂
  have hr : 0 < min ρ₁ ρ₂ / 2 := half_pos (lt_min r1 r2)
  have h5 : dist ((y : ℂ) + ((min ρ₁ ρ₂ / 2 : ℝ) : ℂ) * Complex.I) y = min ρ₁ ρ₂ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h6 : (y : ℂ) + ((min ρ₁ ρ₂ / 2 : ℝ) : ℂ) * Complex.I ∈ QuantumZipper.H := by
    show 0 < ((y : ℂ) + ((min ρ₁ ρ₂ / 2 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]; exact hr
  exact disjoint_left.1 dd (s1 ⟨by rw [mem_ball, h5]; linarith [min_le_left ρ₁ ρ₂], h6⟩) (s2 ⟨by rw [mem_ball, h5]; linarith [min_le_right ρ₁ ρ₂], h6⟩)

end IGBlueprint.Lib.N72_7Fin.Abo
