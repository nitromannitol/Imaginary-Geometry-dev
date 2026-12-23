import IGBlueprint.Lib.N14_1FinTrcFwdCut

/-!
# The gate lemma with a function on the half plane

Both flanks of a crossing can bound a region. Then the foot of the cut and a point of the other flank are the same point of the plane, and no function `u` on the
plane is `1` at the first and `0` at the second. So `u` is read on the half plane of the common part, by a function `U` which is locally `u ∘ h` or `0`
(`Rdg`). `CutU`, `CutLU` are `Cut`, `CutL` with this function; the case `U = u ∘ h` gives back `Cut`, `CutL`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N9_3Fin (ext continuous_ext)
open QuantumZipper (H)

attribute [-instance] curveTopology

variable {Φ h : SphereMap} {u : ℂ → ℝ} {U : Sph → ℝ} {E : ℝ}

/-- The function `u` read on the half plane: near each point it is `u ∘ h` or `0`. -/
structure Rdg (h : SphereMap) (u : ℂ → ℝ) (U : Sph → ℝ) : Prop where
  cont : ContinuousOn U (closure half)
  loc : ∀ z : ℂ, 0 < z.im → (∀ᶠ y in 𝓝 z, U (pt y) = ext u (h (pt y))) ∨ ∀ᶠ y in 𝓝 z, U (pt y) = 0
  zero : ∀ p ∈ closure half, ext u (h p) = 0 → U p = 0

theorem Rdg.self (hΦ : Sem Φ) (hu : Tfn u E) : Rdg Φ u fun p => ext u (Φ p) :=
  ⟨hu.cont.comp_continuousOn hΦ.cont, fun _ _ => .inl (.of_forall fun _ => rfl), fun _ _ h => h⟩

/-- **A half circle on which the function varies little.** -/
theorem circleU (hΦ : Sem Φ) (hu : Tfn u E) (hU : Rdg Φ u U) (q : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ y₁ ∈ Icc 0 π, ∀ y₂ ∈ Icc 0 π, (U (pt (cir q t y₁)) - U (pt (cir q t y₂))) ^ 2 ≤ π * (E / (b - a)) := by
  have hm : ∀ s ∈ bx a b, 0 < ((q : ℂ) + Complex.exp s).im := fun s hs => by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hs.2.1 hs.2.2)
  set G : ℂ → ℂ := fun s => localCoord Φ ((q : ℂ) + Complex.exp s) with hGd
  have hG : DifferentiableOn ℂ G (bx a b) := hΦ.diff.comp ((differentiable_const _).add Complex.differentiable_exp).differentiableOn hm
  have hi : InjOn G (bx a b) := fun s hs s' hs' e => by
    have h1 := add_left_cancel (injL hΦ (hm s hs) (hm s' hs') e)
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hs.2.1, Real.pi_pos]) hs.2.2.le
      (by linarith [hs'.2.1, Real.pi_pos]) hs'.2.2.le h1
  obtain ⟨hs, h1⟩ := energy_bx hG hi hu.smooth hu.supp hu.cost
  -- the function in the box is locally `u ∘ G` or `0`
  set W : ℂ → ℝ := fun s => U (pt ((q : ℂ) + Complex.exp s)) with hW
  have hexp : Continuous fun s : ℂ => (q : ℂ) + Complex.exp s := by fun_prop
  have hloc : ∀ s ∈ bx a b, W =ᶠ[𝓝 s] u ∘ G ∨ W =ᶠ[𝓝 s] fun _ => 0 := fun s hs' => by
    rcases hU.loc _ (hm s hs') with h2 | h2
    · left
      filter_upwards [hexp.continuousAt.eventually h2, (bx_open a b).mem_nhds hs'] with s' h3 h4
      exact h3.trans (ext_eq hΦ (hm s' h4))
    · right
      filter_upwards [hexp.continuousAt.eventually h2] with s' h3 using h3
  have hWs : ContDiffOn ℝ 1 W (bx a b) := fun s hs' => by
    rcases hloc s hs' with h2 | h2
    · exact (((hs s hs').contDiffAt ((bx_open a b).mem_nhds hs')).congr_of_eventuallyEq h2).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq h2).contDiffWithinAt
  have hWe : ∫⁻ z in bx a b, ENNReal.ofReal (‖fderiv ℝ W z‖ ^ 2) ≤ ENNReal.ofReal E := by
    refine (setLIntegral_mono' (bx_open a b).measurableSet fun s hs' => ENNReal.ofReal_le_ofReal ?_).trans h1
    rcases hloc s hs' with h2 | h2
    · rw [h2.fderiv_eq]
    · rw [h2.fderiv_eq, fderiv_fun_const]; simp
  obtain ⟨t, ht, h2⟩ := slice hab hWe
  have h0 : 0 ≤ E / (b - a) := div_nonneg hu.nonneg (by linarith)
  have h : ∀ y₁ ∈ Ioo 0 π, ∀ y₂ ∈ Ioo 0 π, (W ⟨t, y₁⟩ - W ⟨t, y₂⟩) ^ 2 ≤ π * (E / (b - a)) := by
    have key : ∀ y₁ ∈ Ioo 0 π, ∀ y₂ ∈ Ioo 0 π, y₁ ≤ y₂ → (W ⟨t, y₂⟩ - W ⟨t, y₁⟩) ^ 2 ≤ π * (E / (b - a)) :=
      fun y₁ h₁ y₂ h₂ h12 => (osc hWs ht h0 h2 h₁.1 h12 h₂.2).trans (mul_le_mul_of_nonneg_right (by linarith [h₁.1, h₂.2]) h0)
    intro y₁ h₁ y₂ h₂
    rcases le_total y₁ y₂ with h | h
    · rw [← neg_sq, neg_sub]; exact key y₁ h₁ y₂ h₂ h
    · exact key y₂ h₂ y₁ h₁ h
  refine ⟨t, ht, ?_⟩
  have hc : ContinuousOn (fun y => U (pt (cir q t y))) (Icc 0 π) := by
    refine hU.cont.comp (OnePoint.continuous_coe.comp (cir_cont q t)).continuousOn fun y hy => closed_pt ?_
    rw [cir_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  have key : ∀ p ∈ Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) π, (U (pt (cir q t p.1)) - U (pt (cir q t p.2))) ^ 2 ≤ π * (E / (b - a)) :=
    fun p hp => h p.1 hp.1 p.2 hp.2
  have h5 : ContinuousOn (fun p : ℝ × ℝ => (U (pt (cir q t p.1)) - U (pt (cir q t p.2))) ^ 2) (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) :=
    ((hc.comp continuousOn_fst fun p hp => hp.1).sub (hc.comp continuousOn_snd fun p hp => hp.2)).pow 2
  have h6 : closure (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) π) = Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π := by
    rw [closure_prod_eq, closure_Ioo Real.pi_pos.ne]
  intro y₁ h1 y₂ h2
  exact ContinuousWithinAt.closure_le (f := fun p : ℝ × ℝ => (U (pt (cir q t p.1)) - U (pt (cir q t p.2))) ^ 2)
    (g := fun _ => π * (E / (b - a))) (x := (y₁, y₂)) (h6 ▸ ⟨h1, h2⟩)
    ((h5 _ ⟨h1, h2⟩).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) continuousWithinAt_const key

/-- **Far sets stay away from the cut.** -/
theorem far_offU (hΦ : Sem Φ) (hu : Tfn u E) (hU : Rdg Φ u U) {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hp : pole ∈ K)
    (h0 : ∀ p ∈ K, U p = 0) (h1 : ∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1) {z : ℂ} (hz : pt z ∈ K) {q : ℝ} (hq : |q| ≤ 1) : rad E ≤ ‖z - q‖ := by
  by_contra h
  have hE := hu.nonneg
  have hl : 0 < π * E + 1 := by positivity
  obtain ⟨t, ht, hv⟩ := circleU hΦ hu hU q (a := -(π * E + 1)) (b := 0) (by linarith)
  obtain ⟨y, hy, hyK⟩ := meets hK hKc hp hz ((not_le.1 h).trans (Real.exp_lt_exp.2 ht.1))
  have ht1 : Real.exp t < 1 := by rw [Real.exp_lt_one_iff]; exact ht.2
  have ht0 := Real.exp_pos t
  have hq' := abs_le.1 hq
  obtain ⟨y', hy', h2⟩ : ∃ y' ∈ Icc 0 π, U (pt (cir q t y')) = 1 := by
    rcases le_total 0 q with h3 | h3
    · refine ⟨π, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩
      have : cir q t π = ((q - Real.exp t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cir, Complex.exp_re, Complex.exp_im]; ring
      rw [this]
      exact h1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
    · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
      have : cir q t 0 = ((q + Real.exp t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [cir, Complex.exp_re, Complex.exp_im]
      rw [this]
      exact h1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
  have h3 := hv y' hy' y hy
  rw [h2, h0 _ hyK, sub_zero, one_pow, show 0 - -(π * E + 1) = π * E + 1 by ring, ← mul_div_assoc, le_div_iff₀ hl] at h3
  linarith

/-- The point `z` is joined to the start of the chords by a set on which `U` is `0`. -/
def JoinedU (U : Sph → ℝ) (z : Sph) : Prop := ∃ K : Set Sph, IsPreconnected K ∧ K ⊆ closure half ∧ pole ∈ K ∧ z ∈ K ∧ ∀ p ∈ K, U p = 0

/-- `Cut` with the function `U` on the half plane of the common part. -/
structure CutU (N : ℕ) (B E B₁ ρ : ℝ) (d d' : ChordData) (h e e' : SphereMap) (u : ℂ → ℝ) (U : Sph → ℝ) (v : ℂ → ℝ) (σ : ℝ) : Prop where
  fst : Beyond d h e
  snd : Beyond d' h e'
  bdd : d.bounded N B
  bdd' : d'.bounded N B
  tu : Tfn u E
  rdg : Rdg h u U
  one : ∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1
  tv : Tfn v E
  grad : ∀ z, ‖fderiv ℝ v z‖ ≤ B₁
  supp : ∀ z ∈ tsupport v, ‖z‖ ≤ ρ
  sgn : σ = 1 ∨ σ = -1
  low : ∀ x : ℝ, 1 < x → ext v (h (realPt (σ * x))) = 0 ∨ JoinedU U (realPt (σ * x))
  high : ∀ x : ℝ, 1 < x → ext v (h (realPt (-(σ * x)))) = 1 ∨ JoinedU U (realPt (-(σ * x)))
  mark : ∀ x : ℝ, 1 ≤ |x| → (e (realPt x) = pole ∨ ∃ m ∈ d.w.marks, e (realPt x) = realPt m) → JoinedU U (realPt x)
  mark' : ∀ x : ℝ, 1 ≤ |x| → (e' (realPt x) = pole ∨ ∃ m ∈ d'.w.marks, e' (realPt x) = realPt m) → JoinedU U (realPt x)
  read : ∀ x : ℝ, 1 ≤ |x| → d.sameReading d' (e (realPt x)) (e' (realPt x))
  goal : (∃ z ∈ closure half, e z = pole ∧ e' z = pole) ∨ (pole ∉ e '' closure half ∧ pole ∉ e' '' closure half)

/-- **The gate lemma** with the function `U`. -/
def CutLU (k : ℝ) : Prop := ∀ (N : ℕ) (B E B₁ ρ : ℝ), 0 < B → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
  ∀ d d' h e e' u U v σ, CutU N B E B₁ ρ d d' h e e' u U v σ → ∀ V : Set Sph, IsClosed V →
    ∀ A : Set Curve, MeasurableSet A → (∀ c ∈ A, c.finish ∈ V ∧ ∀ p ∈ c.trace, ext u p = 0) →
      d.law k {c | c.through V ∈ A} ≤ M * d'.law k {c | c.through V ∈ A}

end IGBlueprint.Lib.N14_1FinTrcFwd
