import IGBlueprint.Lib.N78_RcvSide
import IGBlueprint.Lib.Koebe
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.TietzeExtension

/-!
The side from which a path arrives at a free arc of a line fixes the direction of the line at the circle of a disk chart.

`no_turn` is the angle count, `rect_log` the turning of a rectangle, `wrong_dir` the statement in a local chart `φ` of the
closed half disk at the point of arrival: the arriving path is on one real half line (in `U`), the tail of the line on the
other (not in `U`), the line before the point of arrival is in the open half disk. All deterministic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.E4Orient

open IGBlueprint IGBlueprint.E4Side

/-- Two continuous logarithms of one function differ by a constant. -/
lemma log_sub_const {S : Set ℝ} (hS : IsPreconnected S) {A A' : ℝ → ℂ} (hA : ContinuousOn A S)
    (hA' : ContinuousOn A' S) (he : ∀ u ∈ S, Complex.exp (A u) = Complex.exp (A' u)) {u v : ℝ} (hu : u ∈ S)
    (hv : v ∈ S) : A u - A' u = A v - A' v := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  set g : ℝ → ℝ := fun x => (A x - A' x).im / (2 * π) with hg
  have hgc : ContinuousOn g S := (Complex.continuous_im.comp_continuousOn (hA.sub hA')).div_const _
  have hint : ∀ x ∈ S, ∃ n : ℤ, A x - A' x = n * (2 * π * Complex.I) := by
    intro x hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he x hx)
    exact ⟨n, by rw [hn]; ring⟩
  have hgn : ∀ x (n : ℤ), A x - A' x = n * (2 * π * Complex.I) → g x = n := by
    intro x n hn
    simp only [hg, hn]
    have : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by simp
    rw [this]
    field_simp
  obtain ⟨m, hm⟩ := hint u hu
  obtain ⟨n, hn⟩ := hint v hv
  have hmn : m = n := by
    by_contra hne
    have himg : OrdConnected (g '' S) := (hS.image g hgc).ordConnected
    have hmS : (m : ℝ) ∈ g '' S := ⟨u, hu, hgn u m hm⟩
    have hnS : (n : ℝ) ∈ g '' S := ⟨v, hv, hgn v n hn⟩
    have key : ∀ k : ℤ, (k : ℝ) ∈ g '' S → ((k + 1 : ℤ) : ℝ) ∈ g '' S → False := by
      intro k hk hk1
      have hmid : (k : ℝ) + 1 / 2 ∈ g '' S := by
        refine himg.out hk hk1 ⟨by linarith, ?_⟩
        push_cast
        linarith
      obtain ⟨x, hx, hxe⟩ := hmid
      obtain ⟨j, hj⟩ := hint x hx
      rw [hgn x j hj] at hxe
      have h2 : ((2 * j : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have := Int.cast_injective h2
      omega
    have next : ∀ a b : ℤ, (a : ℝ) ∈ g '' S → (b : ℝ) ∈ g '' S → a < b → False := by
      intro a b ha hb hab
      refine key a ha (himg.out ha hb ⟨?_, ?_⟩)
      · exact_mod_cast (by omega : a ≤ a + 1)
      · exact_mod_cast (by omega : a + 1 ≤ b)
    rcases lt_or_gt_of_ne hne with h | h
    · exact next m n hmS hnS h
    · exact next n m hnS hmS h
  rw [hm, hn, hmn]

lemma eq_of_exp_eq_im {a b : ℂ} (h : Complex.exp a = Complex.exp b) (h1 : a.im - b.im < 2 * π)
    (h2 : -(2 * π) < a.im - b.im) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hi : a.im - b.im = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h3 : (n : ℝ) < 1 := by
    have : (n : ℝ) * (2 * π) < 1 * (2 * π) := by rw [← hi, one_mul]; exact h1
    exact lt_of_mul_lt_mul_right this hπ.le
  have h4 : (-1 : ℝ) < n := by
    have : (-1 : ℝ) * (2 * π) < n * (2 * π) := by rw [← hi, neg_one_mul]; exact h2
    exact lt_of_mul_lt_mul_right this hπ.le
  have : n = 0 := by
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  rw [hn, this]
  simp

/-- **No full turn.** A loop which runs in the closed upper half plane from a point above the line to a positive number,
and then returns without meeting the positive numbers, does not turn once. -/
lemma no_turn {W L : ℝ → ℂ} (hL : ContinuousOn L (Icc 0 4)) (hW : ContinuousOn W (Icc 0 4))
    (he : ∀ u ∈ Icc (0 : ℝ) 4, Complex.exp (L u) = W u) (hper : W 4 = W 0) (hd : L 4 - L 0 = 2 * π * Complex.I)
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (W u).im) (h0 : 0 < (W 0).im) (h1 : (W 1).im = 0) (h1' : 0 < (W 1).re)
    (hc : ∀ u ∈ Ioc (1 : ℝ) 4, (W u).im = 0 → (W u).re < 0) : False := by
  have hW0 : ∀ u ∈ Icc (0 : ℝ) 4, W u ≠ 0 := fun u hu => he u hu ▸ Complex.exp_ne_zero _
  have s01 : Icc (0 : ℝ) 1 ⊆ Icc 0 4 := Icc_subset_Icc_right (by norm_num)
  have s14 : Ioc (1 : ℝ) 4 ⊆ Icc 0 4 := fun u hu => ⟨by linarith [hu.1], hu.2⟩
  set M : ℝ → ℂ := fun u => Complex.log (-Complex.I * W u) + π / 2 * Complex.I with hM
  set N : ℝ → ℂ := fun u => Complex.log (-W u) + π * Complex.I with hN
  have hMs : ∀ u ∈ Icc (0 : ℝ) 1, -Complex.I * W u ∈ slitPlane := by
    intro u hu
    rcases (hr u hu).lt_or_eq with h | h
    · left
      simpa using h
    · right
      have : (W u).re ≠ 0 := fun hc => hW0 u (s01 hu) (Complex.ext hc h.symm)
      simpa using this
  have hNs : ∀ u ∈ Ioc (1 : ℝ) 4, -W u ∈ slitPlane := by
    intro u hu
    by_cases h : (W u).im = 0
    · left
      simpa using hc u hu h
    · right
      simpa using h
  have hMc : ContinuousOn M (Icc 0 1) :=
    ((continuousOn_const.mul (hW.mono s01)).clog hMs).add continuousOn_const
  have hNc : ContinuousOn N (Ioc 1 4) := ((hW.mono s14).neg.clog hNs).add continuousOn_const
  have hMe : ∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (M u) = W u := by
    intro u hu
    have h2 : Complex.exp (π / 2 * Complex.I) = Complex.I := by
      rw [show (π / 2 * Complex.I : ℂ) = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    simp only [hM]
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (hMs u hu)), h2]
    linear_combination (-(W u)) * Complex.I_mul_I
  have hNe : ∀ u ∈ Ioc (1 : ℝ) 4, Complex.exp (N u) = W u := by
    intro u hu
    simp only [hN]
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (hNs u hu)), Complex.exp_pi_mul_I]
    ring
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have i4 : (4 : ℝ) ∈ Ioc (1 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
  have hK0 : L 0 - M 0 = L 1 - M 1 :=
    log_sub_const isPreconnected_Icc (hL.mono s01) hMc (fun u hu => (he u (s01 hu)).trans (hMe u hu).symm) i0 i1
  have hK : ∀ u ∈ Ioc (1 : ℝ) 4, L u - N u = L 4 - N 4 := fun u hu =>
    log_sub_const isPreconnected_Ioc (hL.mono s14) hNc (fun v hv => (he v (s14 hv)).trans (hNe v hv).symm) hu i4
  have hπ := Real.pi_pos
  have hN4 : N 4 = M 0 := by
    have hMim : (M 0).im = arg (-Complex.I * W 0) + π / 2 := by simp [hM, Complex.log_im]
    have hNim : (N 4).im = arg (-W 0) + π := by simp [hN, Complex.log_im, hper]
    have a1 : |arg (-Complex.I * W 0)| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using h0))
    have a2 : arg (-W 0) < 0 := Complex.arg_neg_iff.2 (by simpa using h0)
    have a3 := Complex.neg_pi_lt_arg (-W 0)
    have a4 := abs_lt.1 a1
    refine eq_of_exp_eq_im ((hNe 4 i4).trans (hper.trans (hMe 0 i0).symm)) ?_ ?_
    · rw [hMim, hNim]
      linarith
    · rw [hMim, hNim]
      linarith
  have hM1 : (M 1).im = 0 := by
    have : arg (-Complex.I * W 1) = -(π / 2) := by
      refine Complex.arg_eq_neg_pi_div_two_iff.2 ⟨?_, ?_⟩
      · simpa using h1
      · simpa using h1'
    rw [neg_mul] at this
    simp [hM, Complex.log_im, this]
  -- the limit of the second logarithm at the corner
  have hlim : (L 1 - (L 4 - N 4)).im ∈ Icc (0 : ℝ) (2 * π) := by
    have hcl : (1 : ℝ) ∈ closure (Ioc (1 : ℝ) 4) := by
      rw [closure_Ioc (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
    have hne : NeBot (𝓝[Ioc (1 : ℝ) 4] 1) := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have ht : Tendsto (fun u => (L u - (L 4 - N 4)).im) (𝓝[Ioc (1 : ℝ) 4] 1) (𝓝 (L 1 - (L 4 - N 4)).im) := by
      refine (Complex.continuous_im.tendsto _).comp (Tendsto.sub_const ?_ _)
      exact (hL 1 ⟨zero_le_one, by norm_num⟩).mono_left (nhdsWithin_mono _ s14)
    refine isClosed_Icc.mem_of_tendsto ht (eventually_mem_nhdsWithin.mono fun u hu => ?_)
    have : L u - (L 4 - N 4) = N u := by linear_combination hK u hu
    rw [this]
    have a1 := Complex.neg_pi_lt_arg (-W u)
    have a2 := Complex.arg_le_pi (-W u)
    have : (N u).im = arg (-W u) + π := by simp [hN, Complex.log_im]
    rw [this]
    exact ⟨by linarith, by linarith⟩
  have hfin : (L 4 - L 0).im = -(L 1 - (L 4 - N 4)).im := by
    have e : L 4 - L 0 = -(L 1 - (L 4 - N 4)) + M 1 := by
      linear_combination hN4 - hK0
    rw [e, Complex.add_im, Complex.neg_im, hM1, add_zero]
  rw [hd] at hfin
  have : (2 * (π : ℂ) * Complex.I).im = 2 * π := by simp
  rw [this] at hfin
  linarith [hlim.1]

/-! ### The turning of a rectangle -/

def cl (x : ℝ) : ℝ := max 0 (min 1 x)

lemma cl_lo {x : ℝ} (h : x ≤ 0) : cl x = 0 := max_eq_left (min_le_of_right_le h)
lemma cl_hi {x : ℝ} (h : 1 ≤ x) : cl x = 1 := by rw [cl, min_eq_left h]; exact max_eq_right zero_le_one
lemma cl_mid {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : cl x = x := by rw [cl, min_eq_right h1]; exact max_eq_right h0

/-- The boundary of `[-ε, 0] × [-δ, δ]`, counterclockwise from the lower right corner. -/
def rect (ε δ u : ℝ) : ℂ := ⟨-ε * cl (u - 1) + ε * cl (u - 3), -δ + 2 * δ * cl u - 2 * δ * cl (u - 2)⟩

lemma continuous_rect (ε δ : ℝ) : Continuous (rect ε δ) := by
  have hc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have h1 : Continuous fun u : ℝ => -ε * cl (u - 1) + ε * cl (u - 3) := by fun_prop
  have h2 : Continuous fun u : ℝ => -δ + 2 * δ * cl u - 2 * δ * cl (u - 2) := by fun_prop
  have : rect ε δ = fun u => ((-ε * cl (u - 1) + ε * cl (u - 3) : ℝ) : ℂ) +
      ((-δ + 2 * δ * cl u - 2 * δ * cl (u - 2) : ℝ) : ℂ) * Complex.I := by
    funext u
    exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

lemma rect_cases (ε δ : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 4) :
    (u ≤ 1 ∧ rect ε δ u = ⟨0, -δ + 2 * δ * u⟩) ∨ (1 ≤ u ∧ u ≤ 2 ∧ rect ε δ u = ⟨-ε * (u - 1), δ⟩) ∨
      (2 ≤ u ∧ u ≤ 3 ∧ rect ε δ u = ⟨-ε, δ - 2 * δ * (u - 2)⟩) ∨
      (3 ≤ u ∧ rect ε δ u = ⟨-ε + ε * (u - 3), -δ⟩) := by
  have h0 := hu.1
  have h4 := hu.2
  unfold rect
  rcases le_total u 1 with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    rw [cl_mid h0 h1, cl_lo (by linarith : u - 1 ≤ 0), cl_lo (by linarith : u - 2 ≤ 0),
      cl_lo (by linarith : u - 3 ≤ 0)]
    congr 1 <;> ring
  rcases le_total u 2 with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
    rw [cl_hi h1, cl_mid (by linarith : 0 ≤ u - 1) (by linarith), cl_lo (by linarith : u - 2 ≤ 0),
      cl_lo (by linarith : u - 3 ≤ 0)]
    congr 1 <;> ring
  rcases le_total u 3 with h3 | h3
  · refine Or.inr (Or.inr (Or.inl ⟨h2, h3, ?_⟩))
    rw [cl_hi h1, cl_hi (by linarith : 1 ≤ u - 1), cl_mid (by linarith : 0 ≤ u - 2) (by linarith),
      cl_lo (by linarith : u - 3 ≤ 0)]
    congr 1 <;> ring
  · refine Or.inr (Or.inr (Or.inr ⟨h3, ?_⟩))
    rw [cl_hi h1, cl_hi (by linarith : 1 ≤ u - 1), cl_hi (by linarith : 1 ≤ u - 2),
      cl_mid (by linarith : 0 ≤ u - 3) (by linarith)]
    congr 1 <;> ring

lemma slit_turn {v : ℂ} (hv : 0 < v.re) {t : ℝ} (ht : |t| ≤ π / 4) :
    v * Complex.exp (-(t : ℂ) * Complex.I) ∈ slitPlane := by
  set m := v * Complex.exp (-(t : ℂ) * Complex.I) with hm
  have hvm : v = m * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [hm, mul_assoc, ← Complex.exp_add]
    simp
  by_contra hc
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hc
  have hcos : 0 ≤ Real.cos t := by
    have := abs_le.1 ht
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have : v.re = m.re * Real.cos t := by
    rw [hvm, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc.2]
    ring
  nlinarith [hc.1]

/-- A continuous logarithm of the rectangle seen from an inner point turns once. -/
lemma rect_log {ε δ : ℝ} {g : ℂ} (hg1 : -ε < g.re) (hg2 : g.re < 0) (hg3 : |g.im| < δ) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 4) ∧ (∀ u ∈ Icc (0 : ℝ) 4, Complex.exp (L u) = rect ε δ u - g) ∧
      L 4 - L 0 = 2 * π * Complex.I := by
  have hg4 := abs_lt.1 hg3
  set a : ℝ → ℝ := fun u => -(π / 4) + π / 2 * u with ha
  set m : ℝ → ℂ := fun u => (rect ε δ u - g) * Complex.exp (-(a u : ℂ) * Complex.I) with hm
  have hmc : Continuous m := by
    have : Continuous a := by rw [ha]; fun_prop
    exact ((continuous_rect ε δ).sub continuous_const).mul (by fun_prop)
  have hslit : ∀ u ∈ Icc (0 : ℝ) 4, m u ∈ slitPlane := by
    intro u hu
    have side : ∀ k : ℝ, 0 < ((rect ε δ u - g) * Complex.exp (-((k * (π / 2) : ℝ) : ℂ) * Complex.I)).re →
        k ≤ u → u ≤ k + 1 → m u ∈ slitPlane := by
      intro k hk h1 h2
      have e : m u = ((rect ε δ u - g) * Complex.exp (-((k * (π / 2) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-((a u - k * (π / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [hm]
        dsimp only
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [e]
      refine slit_turn hk ?_
      have hπ := Real.pi_pos
      rw [abs_le, ha]
      dsimp only
      constructor <;> nlinarith
    have rot : ∀ (z : ℂ) (x : ℝ), (z * Complex.exp (-(x : ℂ) * Complex.I)).re =
        z.re * Real.cos x + z.im * Real.sin x := by
      intro z x
      rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      ring
    rcases rect_cases ε δ hu with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩
    · refine side 0 ?_ hu.1 (by linarith)
      rw [rot, zero_mul, Real.cos_zero, Real.sin_zero, e]
      simp
      linarith
    · refine side 1 ?_ h1 (by linarith)
      rw [rot, one_mul, Real.cos_pi_div_two, Real.sin_pi_div_two, e]
      simp
      linarith
    · refine side 2 ?_ h1 (by linarith)
      rw [rot, show (2 : ℝ) * (π / 2) = π by ring, Real.cos_pi, Real.sin_pi, e]
      simp
      linarith
    · refine side 3 ?_ h1 (by linarith [hu.2])
      rw [rot, show (3 : ℝ) * (π / 2) = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two, e]
      simp
      linarith
  refine ⟨fun u => Complex.log (m u) + (a u : ℂ) * Complex.I, ?_, ?_, ?_⟩
  · have : Continuous fun u => (a u : ℂ) * Complex.I := by rw [ha]; fun_prop
    exact (hmc.continuousOn.clog hslit).add this.continuousOn
  · intro u hu
    dsimp only
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (hslit u hu)), hm]
    dsimp only
    rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  · have hr : rect ε δ 4 = rect ε δ 0 := by
      rcases rect_cases ε δ (show (4 : ℝ) ∈ Icc (0 : ℝ) 4 by norm_num) with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ |
        ⟨-, e⟩
      · norm_num at h
      · norm_num at h
      · norm_num at h
      rcases rect_cases ε δ (show (0 : ℝ) ∈ Icc (0 : ℝ) 4 by norm_num) with ⟨-, e'⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [e, e']
        congr 1 <;> ring
      · norm_num at h
      · norm_num at h
      · norm_num at h
    have hm4 : m 4 = m 0 := by
      rw [hm]
      dsimp only
      rw [hr]
      congr 1
      rw [show -(a 4 : ℂ) * Complex.I = -(a 0 : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) by
        rw [ha]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp only
    rw [hm4, ha]
    push_cast
    ring

/-! ### The local chart at the point of arrival -/

def Dc (y ρ : ℝ) : Set ℂ := closedBall (y : ℂ) ρ ∩ {a | 0 ≤ a.im}
def Do (y ρ : ℝ) : Set ℂ := ball (y : ℂ) ρ ∩ {a | 0 < a.im}

lemma isOpen_Do (y ρ : ℝ) : IsOpen (Do y ρ) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

lemma Do_sub (y ρ : ℝ) : Do y ρ ⊆ Dc y ρ := fun a h => ⟨ball_subset_closedBall h.1, le_of_lt (show (0 : ℝ) < a.im from h.2)⟩

lemma real_mem_Dc {y ρ x : ℝ} (h : |x - y| ≤ ρ) : (x : ℂ) ∈ Dc y ρ := by
  refine ⟨?_, by simp⟩
  rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- An injective holomorphic map of a convex open set is open. -/
lemma open_image {g : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hc : Convex ℝ O) (hd : DifferentiableOn ℂ g O)
    (hi : InjOn g O) {S : Set ℂ} (hS : S ⊆ O) (hSo : IsOpen S) : IsOpen (g '' S) := by
  rcases (hd.analyticOnNhd hO).is_constant_or_isOpen hc.isPreconnected with ⟨w, hw⟩ | h
  · rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hSo z hz
    have hz2 : z + (r / 2 : ℝ) ∈ S := hrS (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    have := hi (hS hz2) (hS hz) ((hw _ (hS hz2)).trans (hw _ (hS hz)).symm)
    rw [add_eq_left, Complex.ofReal_eq_zero] at this
    exact absurd this (half_pos hr).ne'
  · exact h S hS hSo

variable {f : SphereMap} {U : Region} {c : Curve} {B : Set Sph} {α β : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The wrong direction is impossible.** `σ = 1`: the path arrives from the reals left of `y`, and the line does not
run upwards at `θ`. `σ = -1`: the mirror statement. -/
theorem wrong_dir (h : Setting f U c B α β) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {φ : ℂ → ℂ} {y ρ : ℝ} (hρ : 0 < ρ)
    (hφc : ContinuousOn φ (Dc y ρ)) (hφi : InjOn φ (Dc y ρ)) (hφd : DifferentiableOn ℂ φ (Do y ρ))
    {t1 : ℝ} (ht1 : t1 ∈ Ioo α β) (hz : c.run t1 = pt (φ y))
    (hin : ∀ s ∈ Ioc 0 ρ, pt (φ ((y - σ * s : ℝ) : ℂ)) ∈ U)
    (htail : ∀ s ∈ Ioc 0 ρ, pt (φ ((y + σ * s : ℝ) : ℂ)) ∉ U)
    {η : ℝ} (hη : 0 < η)
    (hbef : ∀ t ∈ Ioo (t1 - η) t1, ∃ a ∈ Do y ρ, c.run t = pt (φ a))
    (haft : ∀ t ∈ Ioo t1 (t1 + η), ∃ s ∈ Ioo 0 ρ, c.run t = pt (φ ((y + σ * s : ℝ) : ℂ)))
    {θ : ℝ} (hθ : cm f θ = pt (φ y))
    (hland : Tendsto (fun s : ℝ => InverseOn f disc (pt (φ ((y - σ * s : ℝ) : ℂ)))) (𝓝[>] 0) (𝓝 (pt (cis θ))))
    {ε0 : ℝ} (hε0 : 0 < ε0) {τ : ℝ → ℝ} (hm : StrictMonoOn (fun u => τ (θ + σ * u)) (Ioo (-ε0) ε0))
    (hτ : ∀ t ∈ Ioo (θ - ε0) (θ + ε0), τ t ∈ Ico (0 : ℝ) 1 ∧ c.run (τ t) = cm f t) : False := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hπ := Real.pi_pos
  set z0 := φ y with hz0def
  have hyD : (y : ℂ) ∈ Dc y ρ := real_mem_Dc (by simp [hρ.le])
  -- the inverse of the chart, extended
  have hDc : IsCompact (Dc y ρ) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  set C := φ '' Dc y ρ with hC
  have hCc : IsCompact C := hDc.image_of_continuousOn hφc
  set ψ := Function.invFunOn φ (Dc y ρ) with hψ
  have hψl : ∀ a ∈ Dc y ρ, ψ (φ a) = a := fun a ha => hφi.leftInvOn_invFunOn ha
  have hψr : ∀ w ∈ C, ψ w ∈ Dc y ρ ∧ φ (ψ w) = w := fun w hw =>
    ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hψc : ContinuousOn ψ C := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨φ '' (t ∩ Dc y ρ), ?_, ?_⟩
    · exact ((hDc.inter_left ht).image_of_continuousOn (hφc.mono inter_subset_right)).isClosed
    · ext w
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨ψ w, ⟨h1, (hψr w h2).1⟩, (hψr w h2).2⟩, h2⟩
      · rintro ⟨⟨a, ha, rfl⟩, h2⟩
        exact ⟨by rw [mem_preimage, hψl a ha.2]; exact ha.1, h2⟩
  set O := φ '' Do y ρ with hO
  have hOo : IsOpen O := open_image (isOpen_Do y ρ)
    ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)) hφd (hφi.mono (Do_sub y ρ))
    Subset.rfl (isOpen_Do y ρ)
  have hOC : O ⊆ C := image_mono (Do_sub y ρ)
  set S := φ '' (sphere (y : ℂ) ρ ∩ {a | 0 ≤ a.im}) with hSdef
  have hSsub : sphere (y : ℂ) ρ ∩ {a | 0 ≤ a.im} ⊆ Dc y ρ := inter_subset_inter_left _ sphere_subset_closedBall
  have hSc : IsClosed S := (((isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn (hφc.mono hSsub)).isClosed
  have hz0S : z0 ∉ S := by
    rintro ⟨a, ha, he⟩
    have := hφi (hSsub ha) hyD he
    rw [this] at ha
    have h1 := ha.1
    rw [mem_sphere, dist_self] at h1
    exact hρ.ne h1
  obtain ⟨κ, hκ, hκS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hSc.isOpen_compl.mem_nhds hz0S)
  set V := closedBall z0 κ with hV
  have hCne : C.Nonempty := ⟨_, mem_image_of_mem φ hyD⟩
  obtain ⟨g1, hg1⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) (s := C) hCc.isClosed
    ⟨C.restrict (fun w => (ψ w).re), (Complex.continuous_re.comp_continuousOn hψc).restrict⟩
  classical
  set g2 : ℂ → ℝ := fun w => if w ∈ C then (ψ w).im else -infDist w C with hg2
  have hg2c : ContinuousOn g2 V := by
    have e : V = (C ∩ V) ∪ (Oᶜ ∩ V) := by
      rw [← union_inter_distrib_right]
      refine (inter_eq_right.2 fun w _ => ?_).symm
      by_cases hw : w ∈ O
      · exact Or.inl (hOC hw)
      · exact Or.inr hw
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hCc.isClosed.inter isClosed_closedBall)
      (hOo.isClosed_compl.inter isClosed_closedBall)
    · refine (Complex.continuous_im.comp_continuousOn (hψc.mono inter_subset_left)).congr fun w hw => ?_
      simp only [hg2, if_pos hw.1, Function.comp_apply]
    · refine (continuous_infDist_pt C).neg.continuousOn.congr fun w hw => ?_
      simp only [hg2]
      split_ifs with hwC
      · obtain ⟨a, ha, rfl⟩ := hwC
        rw [hψl a ha, Pi.neg_apply, infDist_zero_of_mem (show φ a ∈ C from mem_image_of_mem φ ha), neg_zero]
        have hns : a ∉ sphere (y : ℂ) ρ := fun hc => hκS hw.2 ⟨a, ⟨hc, ha.2⟩, rfl⟩
        have hab : a ∈ ball (y : ℂ) ρ :=
          mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 ha.1) fun e => hns (mem_sphere.2 e))
        exact le_antisymm (not_lt.1 fun hc => hw.1 ⟨a, ⟨hab, hc⟩, rfl⟩) ha.2
      · rfl
  set R : ℂ → ℂ := fun w => (g1 w : ℂ) + (g2 w : ℂ) * Complex.I with hR
  have hRc : ContinuousOn R V :=
    (Complex.continuous_ofReal.comp g1.continuous).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn hg2c).mul continuousOn_const)
  have hRim : ∀ w, (R w).im = g2 w := fun w => by simp [hR]
  have hRC : ∀ w ∈ C, R w = ψ w := by
    intro w hw
    have h1 : g1 w = (ψ w).re := by
      have := DFunLike.congr_fun hg1 ⟨w, hw⟩
      exact this
    have h2 : g2 w = (ψ w).im := by simp only [hg2, if_pos hw]
    simp only [hR, h1, h2]
    exact Complex.re_add_im _
  have hRpos : ∀ w, 0 ≤ (R w).im → R w ∈ Dc y ρ ∧ φ (R w) = w := by
    intro w hw
    rw [hRim] at hw
    have hwC : w ∈ C := by
      by_contra hc
      simp only [hg2, if_neg hc] at hw
      have := (hCc.isClosed.notMem_iff_infDist_pos hCne).1 hc
      linarith
    rw [hRC w hwC]
    exact hψr w hwC
  -- the disk chart near the angle
  set F : ℂ → ℂ := fun v => value (f (pt v)) with hF
  have hbf : ∀ v ∈ ball (0 : ℂ) 1, f (pt v) ≠ pole := fun v hv e => pole_notMem h (e ▸ chart_mem h.ext hv)
  have hptF : ∀ v ∈ ball (0 : ℂ) 1, pt (F v) = f (pt v) := fun v hv => pt_value (hbf v hv)
  have hFd : DifferentiableOn ℂ F (ball (0 : ℂ) 1) := by
    intro v hv
    exact (h.ext.1.2.2.2.2 v (mem_image_of_mem pt hv) (hbf v hv)).differentiableWithinAt
  have hFi : InjOn F (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    refine chart_inj h.ext ha hb ?_
    rw [← hptF a ha, ← hptF b hb, hab]
  have hfθ : f (pt (cis θ)) = pt z0 := hθ
  have hnb : ∀ᶠ v in 𝓝[closedBall (0 : ℂ) 1] (cis θ), f (pt v) ∈ pt '' ball z0 κ := by
    refine (chartCont h.ext (cis θ) (cis_closed θ)).preimage_mem_nhdsWithin ?_
    rw [hfθ]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hκ))
  obtain ⟨r0, hr0, hr0s⟩ := Metric.mem_nhdsWithin_iff.1 hnb
  have hexpθ : Complex.exp ((θ : ℂ) * Complex.I) = cis θ := rfl
  obtain ⟨δ1, hδ1, hδ1s⟩ := Metric.continuousAt_iff.1
    (Complex.continuous_exp.continuousAt (x := (θ : ℂ) * Complex.I)) r0 hr0
  -- the line time on the circle
  obtain ⟨δp, hδp, τ', hτ'c, hτ'⟩ := param h ht1 (hθ.trans hz.symm)
  have hτθ : τ θ = t1 := by
    have h1 := hτ θ ⟨by linarith, by linarith⟩
    exact eq_time h ht1 h1.1 (h1.2.trans (hθ.trans hz.symm))
  have hτeq : ∀ t ∈ Ioo (θ - ε0) (θ + ε0), t ∈ Ioo (θ - δp) (θ + δp) → τ t = τ' t := by
    intro t ht ht'
    exact eq_time h (hτ' t ht').1 (hτ t ht).1 ((hτ t ht).2.trans (hτ' t ht').2.symm)
  obtain ⟨δ2, hδ2, hδ2s⟩ : ∃ δ2 > 0, ∀ t, |t - θ| < δ2 → |τ' t - t1| < η := by
    have hθm : θ ∈ Ioo (θ - δp) (θ + δp) := ⟨by linarith, by linarith⟩
    have hca := hτ'c.continuousAt (isOpen_Ioo.mem_nhds hθm)
    have he : τ' θ = t1 := by rw [← hτeq θ ⟨by linarith, by linarith⟩ hθm, hτθ]
    obtain ⟨d, hd, hds⟩ := Metric.continuousAt_iff.1 hca η hη
    refine ⟨d, hd, fun t ht => ?_⟩
    have := hds (show dist t θ < d by rwa [Real.dist_eq])
    rwa [Real.dist_eq, he] at this
  obtain ⟨δ, hδ0, hδlt⟩ : ∃ δ > 0, δ < min (δ1 / 2) (min ε0 (min δp (min δ2 1))) := by
    have : 0 < min (δ1 / 2) (min ε0 (min δp (min δ2 1))) := by
      refine lt_min (half_pos hδ1) (lt_min hε0 (lt_min hδp (lt_min hδ2 one_pos)))
    exact ⟨_, half_pos this, half_lt_self this⟩
  simp only [lt_min_iff] at hδlt
  obtain ⟨hδa, hδb, hδc, hδd, hδe⟩ := hδlt
  set Q : Set ℂ := {ζ | ζ.re ∈ Icc (-δ) 0 ∧ ζ.im - θ ∈ Icc (-δ) δ} with hQ
  have hQN : ∀ ζ ∈ Q, Complex.exp ζ ∈ closedBall (0 : ℂ) 1 ∧ dist (Complex.exp ζ) (cis θ) < r0 := by
    intro ζ hζ
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_exp]
      exact Real.exp_le_one_iff.2 hζ.1.2
    · rw [← hexpθ]
      refine hδ1s ?_
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      have h1 : |(ζ - (θ : ℂ) * Complex.I).re| ≤ δ := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_self, sub_zero]
        exact abs_le.2 ⟨hζ.1.1, hζ.1.2.trans hδ0.le⟩
      have h2 : |(ζ - (θ : ℂ) * Complex.I).im| ≤ δ := by
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        exact abs_le.2 hζ.2
      linarith
  have hQf : ∀ ζ ∈ Q, f (pt (Complex.exp ζ)) ∈ pt '' ball z0 κ := fun ζ hζ =>
    hr0s ⟨(hQN ζ hζ).2, (hQN ζ hζ).1⟩
  have hQF : ∀ ζ ∈ Q, F (Complex.exp ζ) ∈ V ∧ pt (F (Complex.exp ζ)) = f (pt (Complex.exp ζ)) := by
    intro ζ hζ
    obtain ⟨w, hw, he⟩ := hQf ζ hζ
    have : F (Complex.exp ζ) = w := by
      simp only [hF, ← he]
      rfl
    rw [this]
    exact ⟨ball_subset_closedBall hw, he⟩
  set G : ℂ → ℂ := fun ζ => R (F (Complex.exp ζ)) with hG
  have hFQ : ContinuousOn (fun ζ => F (Complex.exp ζ)) Q := by
    refine continuousOn_value ((chartCont h.ext).comp Complex.continuous_exp.continuousOn
      fun ζ hζ => (hQN ζ hζ).1) fun ζ hζ e => ?_
    obtain ⟨w, -, he⟩ := hQf ζ hζ
    exact OnePoint.coe_ne_infty w (he.trans e)
  have hGc : ContinuousOn G Q := hRc.comp hFQ fun ζ hζ => (hQF ζ hζ).1
  -- points of the circle and of the disk
  have hcirc : ∀ ζ : ℂ, ζ.re = 0 → Complex.exp ζ = cis ζ.im := by
    intro ζ h0
    unfold cis
    congr 1
    apply Complex.ext <;> simp [h0]
  have hdisk : ∀ ζ : ℂ, ζ.re < 0 → Complex.exp ζ ∈ ball (0 : ℂ) 1 := by
    intro ζ h0
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 h0
  have hQτ : ∀ t, |t - θ| ≤ δ → t ∈ Ioo (θ - ε0) (θ + ε0) := by
    intro t ht
    have := abs_le.1 ht
    constructor <;> linarith
  have hQz : ∀ ζ ∈ Q, F (Complex.exp ζ) = z0 → ζ = (θ : ℂ) * Complex.I := by
    intro ζ hζ he
    have hfe : f (pt (Complex.exp ζ)) = pt z0 := by rw [← (hQF ζ hζ).2, he]
    rcases hζ.1.2.lt_or_eq with hlt | heq
    · refine absurd (hfe.trans hz.symm) fun e => ?_
      exact (h.off _ (chart_mem h.ext (hdisk ζ hlt))).1
        (e ▸ mem_image_of_mem _ (icc_of_J h ht1))
    · have ht : |ζ.im - θ| ≤ δ := abs_le.2 hζ.2
      have h1 := hτ _ (hQτ _ ht)
      have h2 : τ ζ.im = t1 := by
        refine eq_time h ht1 h1.1 (h1.2.trans ?_)
        rw [hz, ← hfe, hcirc ζ heq]
        rfl
      have h3 : ζ.im = θ := by
        have hu : σ * (ζ.im - θ) ∈ Ioo (-ε0) ε0 := by
          refine abs_lt.1 ?_
          rw [abs_mul, hσa, one_mul]
          exact ht.trans_lt hδb
        have h00 : (0 : ℝ) ∈ Ioo (-ε0) ε0 := ⟨by linarith, hε0⟩
        have e : θ + σ * (σ * (ζ.im - θ)) = ζ.im := by rw [← mul_assoc, hσσ, one_mul]; ring
        have := hm.injOn hu h00 (by simp only [e, mul_zero, add_zero, h2, hτθ])
        rcases mul_eq_zero.1 this with h0 | h0
        · rcases hσ with rfl | rfl <;> norm_num at h0
        · linarith
      apply Complex.ext <;> simp [heq, h3]
  have hexpinj : ∀ ζ ∈ Q, ∀ ζ' ∈ Q, Complex.exp ζ = Complex.exp ζ' → ζ = ζ' := by
    intro a ha b hb he
    refine eq_of_exp_eq_im he ?_ ?_
    · have := ha.2.2
      have := hb.2.1
      linarith [Real.pi_gt_three]
    · have := ha.2.1
      have := hb.2.2
      linarith [Real.pi_gt_three]
  -- the reflection
  obtain ⟨T, hTexp, hTc, hTre, hTim, hTr, hTT, cσ, hcσ, hTcσ⟩ : ∃ T : ℂ →+ ℂ,
      (∀ a, Complex.exp (T a) = T (Complex.exp a)) ∧ Continuous T ∧ (∀ a, (T a).re = a.re) ∧
      (∀ a, (T a).im = σ * a.im) ∧ (∀ x : ℝ, T x = x) ∧ (∀ a, T (T a) = a) ∧
      ∃ cσ : ℂ, Complex.exp cσ = σ ∧ True := by
    rcases hσ with rfl | rfl
    · exact ⟨AddMonoidHom.id ℂ, fun _ => rfl, continuous_id, fun _ => rfl, fun _ => (one_mul _).symm,
        fun _ => rfl, fun _ => rfl, 0, by simp, trivial⟩
    · refine ⟨(starRingEnd ℂ).toAddMonoidHom, fun a => Complex.exp_conj a, Complex.continuous_conj,
        fun a => Complex.conj_re a, fun a => ?_, fun x => Complex.conj_ofReal x, fun a => Complex.conj_conj a,
        π * Complex.I, by rw [Complex.exp_pi_mul_I]; simp, trivial⟩
      show ((starRingEnd ℂ) a).im = -1 * a.im
      rw [Complex.conj_im, neg_one_mul]
  clear hTcσ
  set γ := rect δ δ with hγ
  set ζ : ℝ → ℂ := fun u => (θ : ℂ) * Complex.I + T (γ u) with hζ
  have hζre : ∀ u, (ζ u).re = (γ u).re := fun u => by simp [hζ, hTre]
  have hζim : ∀ u, (ζ u).im - θ = σ * (γ u).im := fun u => by simp [hζ, hTim]
  have hζc : Continuous ζ := continuous_const.add (hTc.comp (continuous_rect δ δ))
  have hγQ : ∀ u ∈ Icc (0 : ℝ) 4, (γ u).re ∈ Icc (-δ) 0 ∧ (γ u).im ∈ Icc (-δ) δ := by
    intro u hu
    have h0 := hu.1
    have h4 := hu.2
    have hd := hδ0.le
    rcases rect_cases δ δ hu with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ <;> rw [hγ, e] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> nlinarith
  have hζQ : ∀ u ∈ Icc (0 : ℝ) 4, ζ u ∈ Q := by
    intro u hu
    have h1 := hγQ u hu
    refine ⟨by rw [hζre]; exact h1.1, ?_⟩
    rw [hζim]
    refine abs_le.1 ?_
    rw [abs_mul, hσa, one_mul]
    exact abs_le.2 h1.2
  -- the crosscut stays away from the point
  obtain ⟨m, hm0, hmle⟩ : ∃ m > 0, ∀ u ∈ Icc (1 : ℝ) 4, m ≤ ‖F (Complex.exp (ζ u)) - z0‖ := by
    have s14 : Icc (1 : ℝ) 4 ⊆ Icc 0 4 := Icc_subset_Icc_left zero_le_one
    have hcont : ContinuousOn (fun u => ‖F (Complex.exp (ζ u)) - z0‖) (Icc 1 4) :=
      ((hFQ.comp hζc.continuousOn fun u hu => hζQ u (s14 hu)).sub continuousOn_const).norm
    obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hcont
    refine ⟨_, ?_, fun u hu => hmin hu⟩
    refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
    have h1 := hQz _ (hζQ u0 (s14 hu0)) e
    have h2 : (γ u0).re = 0 := by rw [← hζre, h1]; simp
    have h3 : (γ u0).im = 0 := by
      have : σ * (γ u0).im = 0 := by rw [← hζim, h1]; simp
      rcases mul_eq_zero.1 this with h0 | h0
      · rcases hσ with rfl | rfl <;> norm_num at h0
      · exact h0
    have h4 := hu0.1
    have h5 := hu0.2
    rcases rect_cases δ δ (s14 hu0) with ⟨h6, e'⟩ | ⟨h6, h7, e'⟩ | ⟨h6, h7, e'⟩ | ⟨h6, e'⟩ <;>
      rw [← hγ] at e' <;> rw [e'] at h2 h3 <;> dsimp only at h2 h3
    · have : u0 = 1 := le_antisymm h6 h4
      rw [this] at h3
      linarith
    · linarith
    · linarith
    · linarith
  -- the point `r` of the arriving path
  set vs : ℝ → ℂ := fun s => value (InverseOn f disc (pt (φ ((y - σ * s : ℝ) : ℂ)))) with hvs
  have hva : ∀ v : ℂ, ContinuousAt value (pt v) := fun v =>
    (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
  have hvst : Tendsto vs (𝓝[>] 0) (𝓝 (cis θ)) := (hva (cis θ)).tendsto.comp hland
  have hvsp : ∀ s ∈ Ioc 0 ρ, vs s ∈ ball (0 : ℂ) 1 ∧ f (pt (vs s)) = pt (φ ((y - σ * s : ℝ) : ℂ)) := by
    intro s hs
    have hex : ∃ x, x ∈ disc ∧ f x = pt (φ ((y - σ * s : ℝ) : ℂ)) := h.ext.1.2.2.1.surjOn (hin s hs)
    have hsp := Classical.epsilon_spec hex
    obtain ⟨v, hv, he⟩ := hsp.1
    have e1 : vs s = v := by
      simp only [hvs, InverseOn, ← he]
      rfl
    rw [e1, he]
    exact ⟨hv, hsp.2⟩
  set ζv : ℂ → ℂ := fun v => (θ : ℂ) * Complex.I + Complex.log (v / cis θ) with hζv
  have hcis0 : cis θ ≠ 0 := Complex.exp_ne_zero _
  have hζvc : Tendsto ζv (𝓝 (cis θ)) (𝓝 ((θ : ℂ) * Complex.I)) := by
    have h1 : ContinuousAt ζv (cis θ) := by
      refine continuousAt_const.add (ContinuousAt.clog (continuousAt_id.div_const _) ?_)
      change cis θ / cis θ ∈ slitPlane
      rw [div_self hcis0]
      exact Complex.one_mem_slitPlane
    have e : ζv (cis θ) = (θ : ℂ) * Complex.I := by
      simp only [hζv, div_self hcis0, Complex.log_one, add_zero]
    rw [← e]
    exact h1
  have hζve : ∀ v : ℂ, v ≠ 0 → Complex.exp (ζv v) = v := by
    intro v hv
    simp only [hζv]
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hv hcis0), hexpθ, mul_div_cancel₀ _ hcis0]
  set Qo : Set ℂ := {w | -δ < w.re ∧ |w.im - θ| < δ} with hQo
  have hQoo : IsOpen Qo := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const)
  have hθQ : (θ : ℂ) * Complex.I ∈ Qo := by
    refine ⟨by simpa using hδ0, by simpa using hδ0⟩
  obtain ⟨d, hd0, hd⟩ := Metric.continuousWithinAt_iff.1 (hφc y hyD) m hm0
  have hsr : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < ρ / 2 ∧ s < d ∧ ζv (vs s) ∈ Qo ∧ vs s ≠ 0 ∧ 0 < s := by
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ eventually_mem_nhdsWithin)))
    · exact nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hρ))
    · exact nhdsWithin_le_nhds (Iio_mem_nhds hd0)
    · exact (hζvc.comp hvst).eventually (hQoo.mem_nhds hθQ)
    · exact hvst.eventually (isOpen_ne.mem_nhds hcis0)
  obtain ⟨sr, hsr1, hsr2, hsr3, hvr0', hsr4⟩ := hsr.exists
  set r : ℝ := y - σ * sr with hr
  have hsrρ : sr ∈ Ioc 0 ρ := ⟨hsr4, by linarith⟩
  obtain ⟨hvr, hfvr⟩ := hvsp sr hsrρ
  set vr := vs sr with hvrdef
  have hFvr : F vr = φ (r : ℂ) := by
    simp only [hF, hfvr]
    rfl
  have hvr0 : vr ≠ 0 := hvr0'
  set ζr := ζv vr with hζr
  have hζre0 : ζr.re < 0 := by
    have h1 : Complex.exp ζr = vr := hζve vr hvr0
    have h2 := mem_ball_zero_iff.1 hvr
    rw [← h1, Complex.norm_exp] at h2
    exact Real.exp_lt_one_iff.1 h2
  have hζrQ : ζr ∈ Q := ⟨⟨hsr3.1.le, hζre0.le⟩, abs_le.1 hsr3.2.le⟩
  have hrD : (r : ℂ) ∈ Dc y ρ := by
    refine real_mem_Dc ?_
    have : r - y = -(σ * sr) := by rw [hr]; ring
    rw [this, abs_neg, abs_mul, hσa, one_mul, abs_of_pos hsr4]
    exact hsrρ.2
  -- the boundary of the rectangle does not show `r`
  have hrU : pt (φ (r : ℂ)) ∈ U := hin sr hsrρ
  have hbd : ∀ u ∈ Icc (0 : ℝ) 4, G (ζ u) ≠ (r : ℂ) := by
    intro u hu e
    have hζu := hζQ u hu
    have h1 := hRpos (F (Complex.exp (ζ u))) (by rw [show R (F (Complex.exp (ζ u))) = (r : ℂ) from e]; simp)
    have h2 : F (Complex.exp (ζ u)) = φ (r : ℂ) := by
      rw [← h1.2, show R (F (Complex.exp (ζ u))) = (r : ℂ) from e]
    have h3 : f (pt (Complex.exp (ζ u))) = pt (φ (r : ℂ)) := by rw [← (hQF _ hζu).2, h2]
    rcases hζu.1.2.lt_or_eq with hlt | heq
    · have h4 : Complex.exp (ζ u) = vr := by
        refine hFi (hdisk _ hlt) hvr ?_
        rw [h2, hFvr]
      have h5 : ζ u = ζr := hexpinj _ hζu _ hζrQ (h4.trans (hζve vr hvr0).symm)
      have h6 : (γ u).re = ζr.re := by rw [← hζre, h5]
      have h7 : σ * (γ u).im = ζr.im - θ := by rw [← hζim, h5]
      have h8 : |(γ u).im| < δ := by
        have : |σ * (γ u).im| < δ := by rw [h7]; exact hsr3.2
        rwa [abs_mul, hσa, one_mul] at this
      have h9 := abs_lt.1 h8
      have h10 := hsr3.1
      rw [← h6] at h10 hζre0
      have h0 := hu.1
      have h4' := hu.2
      rcases rect_cases δ δ hu with ⟨c1, e'⟩ | ⟨c1, c2, e'⟩ | ⟨c1, c2, e'⟩ | ⟨c1, e'⟩ <;>
        rw [← hγ] at e' <;> rw [e'] at h9 h10 hζre0 <;> dsimp only at h9 h10 hζre0
      · exact lt_irrefl _ hζre0
      · exact lt_irrefl _ h9.2
      · exact lt_irrefl _ h10
      · exact lt_irrefl _ h9.1
    · have : f (pt (Complex.exp (ζ u))) = cm f (ζ u).im := by rw [hcirc _ heq]; rfl
      exact cm_notMem h (ζ u).im (this ▸ h3 ▸ hrU)
  obtain ⟨s, hs0, hsle⟩ : ∃ s > 0, ∀ u ∈ Icc (0 : ℝ) 4, s ≤ ‖G (ζ u) - r‖ := by
    have hcont : ContinuousOn (fun u => ‖G (ζ u) - r‖) (Icc 0 4) :=
      ((hGc.comp hζc.continuousOn hζQ).sub continuousOn_const).norm
    obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 4)) hcont
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hbd u0 hu0)), fun u hu => hmin hu⟩
  -- an inner point near `r`
  obtain ⟨n0, hn0, hn0s⟩ : ∃ n0 > 0, ∀ v ∈ ball vr n0, v ∈ ball (0 : ℂ) 1 ∧ ζv v ∈ Qo ∧ v ≠ 0 := by
    have h1 : ContinuousAt ζv vr := by
      refine continuousAt_const.add (ContinuousAt.clog (continuousAt_id.div_const _) ?_)
      have h2 := hsr3.2
      have h3 : arg (vr / cis θ) = ζr.im - θ := by simp [hζr, hζv, Complex.log_im]
      refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, div_ne_zero hvr0 hcis0⟩
      intro e
      change arg (vr / cis θ) = π at e
      rw [h3] at e
      rw [e, abs_of_pos hπ] at h2
      linarith [Real.pi_gt_three]
    have a1 : ∀ᶠ v in 𝓝 vr, v ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hvr
    have a2 : ∀ᶠ v in 𝓝 vr, ζv v ∈ Qo := h1.preimage_mem_nhds (hQoo.mem_nhds hsr3)
    have a3 : ∀ᶠ v in 𝓝 vr, v ≠ 0 := isOpen_ne.mem_nhds hvr0
    have h4 : ∀ᶠ v in 𝓝 vr, v ∈ ball (0 : ℂ) 1 ∧ ζv v ∈ Qo ∧ v ≠ 0 := a1.and (a2.and a3)
    exact Metric.eventually_nhds_iff_ball.1 h4
  have hFim : IsOpen (F '' (ball vr n0)) :=
    open_image isOpen_ball (convex_ball _ _) hFd hFi (fun v hv => (hn0s v hv).1) isOpen_ball
  obtain ⟨n1, hn1, hn1s⟩ := Metric.isOpen_iff.1 hFim (φ (r : ℂ)) ⟨vr, mem_ball_self hn0, hFvr⟩
  obtain ⟨n2, hn2, hn2s⟩ := Metric.continuousWithinAt_iff.1 (hφc r hrD) n1 hn1
  obtain ⟨e2, he20, he2⟩ : ∃ e2 > 0, e2 < min (ρ / 2) (min n2 (s / 2)) := by
    have : 0 < min (ρ / 2) (min n2 (s / 2)) := lt_min (half_pos hρ) (lt_min hn2 (half_pos hs0))
    exact ⟨_, half_pos this, half_lt_self this⟩
  simp only [lt_min_iff] at he2
  set p : ℂ := (r : ℂ) + e2 * Complex.I with hp
  have hpr : ‖p - r‖ = e2 := by
    rw [hp, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos he20]
  have hpim : p.im = e2 := by simp [hp]
  have hpDo : p ∈ Do y ρ := by
    refine ⟨?_, by simpa [hpim] using he20⟩
    have h1 : ‖(r : ℂ) - y‖ = sr := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show r - y = -(σ * sr) by rw [hr]; ring, abs_neg, abs_mul, hσa, one_mul, abs_of_pos hsr4]
    rw [mem_ball, dist_eq_norm]
    calc ‖p - y‖ ≤ ‖p - r‖ + ‖(r : ℂ) - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ := by rw [hpr, h1]; linarith [he2.1]
  have hφp : φ p ∈ F '' (ball vr n0) := by
    refine hn1s ?_
    refine hn2s (Do_sub y ρ hpDo) ?_
    rw [dist_eq_norm, hpr]
    exact he2.2.1
  obtain ⟨v', hv', hFv'⟩ := hφp
  obtain ⟨hv'b, hv'Q, hv'0⟩ := hn0s v' hv'
  set ζ' := ζv v' with hζ'
  have hζ're : ζ'.re < 0 := by
    have h1 : Complex.exp ζ' = v' := hζve v' hv'0
    have h2 := mem_ball_zero_iff.1 hv'b
    rw [← h1, Complex.norm_exp] at h2
    exact Real.exp_lt_one_iff.1 h2
  have hζ'Q : ζ' ∈ Q := ⟨⟨hv'Q.1.le, hζ're.le⟩, abs_le.1 hv'Q.2.le⟩
  have hFζ' : F (Complex.exp ζ') = φ p := by rw [hζve v' hv'0, hFv']
  have hGζ' : G ζ' = p := by
    simp only [hG, hFζ']
    rw [hRC _ (mem_image_of_mem φ (Do_sub y ρ hpDo)), hψl _ (Do_sub y ρ hpDo)]
  -- only `ζ'` shows `p`
  have huniq : ∀ a ∈ Q, G a = p → a = ζ' := by
    intro a ha e
    have h1 := hRpos (F (Complex.exp a)) (by
      rw [show R (F (Complex.exp a)) = p from e, hpim]; exact he20.le)
    have h2 : F (Complex.exp a) = φ p := by
      rw [← h1.2, show R (F (Complex.exp a)) = p from e]
    have h3 : f (pt (Complex.exp a)) = pt (φ p) := by rw [← (hQF _ ha).2, h2]
    have hpU : pt (φ p) ∈ U := by
      rw [← hFv', hptF v' hv'b]
      exact chart_mem h.ext hv'b
    rcases ha.1.2.lt_or_eq with hlt | heq
    · refine hexpinj _ ha _ hζ'Q ?_
      refine hFi (hdisk _ hlt) (hdisk _ hζ're) ?_
      rw [h2, hFζ']
    · have : f (pt (Complex.exp a)) = cm f a.im := by rw [hcirc _ heq]; rfl
      exact absurd (this ▸ h3 ▸ hpU) (cm_notMem h a.im)
  -- the derivative at `ζ'`
  have hGd : HasDerivAt G (deriv G ζ') ζ' ∧ deriv G ζ' ≠ 0 := by
    have hpO : φ p ∈ O := mem_image_of_mem φ hpDo
    have hda : DifferentiableAt ℂ φ p := hφd.differentiableAt ((isOpen_Do y ρ).mem_nhds hpDo)
    have hne : deriv φ p ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_Do y ρ) hφd (hφi.mono (Do_sub y ρ)) hpDo
    have hψp : ψ (φ p) = p := hψl _ (Do_sub y ρ hpDo)
    have hψd : HasDerivAt ψ (deriv φ p)⁻¹ (φ p) := by
      refine HasDerivAt.of_local_left_inverse (f := φ) ?_ (by rw [hψp]; exact hda.hasDerivAt) hne ?_
      · exact (hψc.mono hOC).continuousAt (hOo.mem_nhds hpO)
      · filter_upwards [hOo.mem_nhds hpO] with w hw using (hψr w (hOC hw)).2
    have hev : G =ᶠ[𝓝 ζ'] fun a => ψ (F (Complex.exp a)) := by
      have hc : ContinuousAt (fun a => F (Complex.exp a)) ζ' := by
        have h1 := (hFd.differentiableAt (isOpen_ball.mem_nhds (hdisk _ hζ're))).continuousAt
        exact h1.comp Complex.continuous_exp.continuousAt
      have : ∀ᶠ a in 𝓝 ζ', F (Complex.exp a) ∈ O := hc.preimage_mem_nhds (hOo.mem_nhds (hFζ' ▸ hpO))
      filter_upwards [this] with a ha using hRC _ (hOC ha)
    have hFat : HasDerivAt F (deriv F (Complex.exp ζ')) (Complex.exp ζ') :=
      (hFd.differentiableAt (isOpen_ball.mem_nhds (hdisk _ hζ're))).hasDerivAt
    have hcomp := (hFζ' ▸ hψd).comp ζ' (hFat.comp ζ' (Complex.hasDerivAt_exp ζ'))
    have h1 := hcomp.congr_of_eventuallyEq hev
    have h2 := h1.deriv
    refine ⟨h2 ▸ h1, h2 ▸ mul_ne_zero (inv_ne_zero hne) (mul_ne_zero ?_ (Complex.exp_ne_zero _))⟩
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hFd hFi (hdisk _ hζ're)
  -- a logarithm of the difference quotient
  set k : ℂ → ℂ := dslope G ζ' with hk
  have hkc : ContinuousOn k Q := by
    intro a ha
    rcases eq_or_ne a ζ' with rfl | hne
    · exact (continuousAt_dslope_same.2 hGd.1.differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hne).2 (hGc a ha)
  have hk0 : ∀ a ∈ Q, k a ≠ 0 := by
    intro a ha
    rcases eq_or_ne a ζ' with rfl | hne
    · rw [hk, dslope_same]
      exact hGd.2
    · rw [hk, dslope_of_ne _ hne, slope_def_field]
      refine div_ne_zero (sub_ne_zero.2 fun e => hne (huniq a ha (e.trans hGζ'))) (sub_ne_zero.2 hne)
  set pr : ℂ → ℂ := fun a => ⟨max (-δ) (min 0 a.re), θ + max (-δ) (min δ (a.im - θ))⟩ with hpr'
  have hprc : Continuous pr := by
    have : pr = fun a => ((max (-δ) (min 0 a.re) : ℝ) : ℂ) +
        ((θ + max (-δ) (min δ (a.im - θ)) : ℝ) : ℂ) * Complex.I := by
      funext a
      exact Complex.mk_eq_add_mul_I _ _
    rw [this]
    have h1 : Continuous fun a : ℂ => max (-δ) (min 0 a.re) := by fun_prop
    have h2 : Continuous fun a : ℂ => θ + max (-δ) (min δ (a.im - θ)) := by fun_prop
    fun_prop
  have hprQ : ∀ a, pr a ∈ Q := by
    intro a
    refine ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
    have : (pr a).im - θ = max (-δ) (min δ (a.im - θ)) := by simp [hpr']
    rw [this]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hprid : ∀ a ∈ Q, pr a = a := by
    intro a ha
    apply Complex.ext
    · show max (-δ) (min 0 a.re) = a.re
      rw [min_eq_right ha.1.2, max_eq_right ha.1.1]
    · show θ + max (-δ) (min δ (a.im - θ)) = a.im
      rw [min_eq_right ha.2.2, max_eq_right ha.2.1]
      ring
  set kk : C(ℂ, ℂ) := ⟨fun a => k (pr a), hkc.comp_continuous hprc hprQ⟩ with hkk
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts kk
    (a₀ := (0 : ℂ)) (e₀ := Complex.log (kk 0)) (Complex.exp_log (hk0 _ (hprQ _)))
    (fun a => mem_compl_singleton_iff.2 (hk0 _ (hprQ a)))
  have hle : ∀ a ∈ Q, Complex.exp (l a) = k a := by
    intro a ha
    have := congrFun hl a
    simp only [Function.comp_apply, hkk, ContinuousMap.coe_mk] at this
    rw [this, hprid a ha]
  -- the turning of the loop
  set g0 : ℂ := T (ζ' - (θ : ℂ) * Complex.I) with hg0
  have hg0re : g0.re = ζ'.re := by rw [hg0, hTre]; simp
  have hg0im : g0.im = σ * (ζ'.im - θ) := by rw [hg0, hTim]; simp
  obtain ⟨L0, hL0c, hL0e, hL0d⟩ := rect_log (ε := δ) (δ := δ) (g := g0) (by rw [hg0re]; exact hv'Q.1)
    (by rw [hg0re]; exact hζ're) (by rw [hg0im, abs_mul, hσa, one_mul]; exact hv'Q.2)
  have hTg : ∀ u, T (γ u - g0) = ζ u - ζ' := by
    intro u
    rw [map_sub, hg0, hTT, hζ]
    ring
  set q : ℝ → ℂ := fun u => (p - r) / (G (ζ u) - r) with hq
  have hqn : ∀ u ∈ Icc (0 : ℝ) 4, ‖q u‖ < 1 := by
    intro u hu
    have h1 := hsle u hu
    rw [hq]
    dsimp only
    rw [norm_div, hpr, div_lt_one (lt_of_lt_of_le hs0 h1)]
    linarith [he2.2.2]
  have hqs : ∀ u ∈ Icc (0 : ℝ) 4, 1 - q u ∈ slitPlane := by
    intro u hu
    left
    have := (Complex.re_le_norm (q u)).trans_lt (hqn u hu)
    simpa using this
  have hGζc : ContinuousOn (fun u => G (ζ u) - r) (Icc 0 4) :=
    (hGc.comp hζc.continuousOn hζQ).sub continuousOn_const
  have hW0 : ∀ u ∈ Icc (0 : ℝ) 4, G (ζ u) - r ≠ 0 := fun u hu => sub_ne_zero.2 (hbd u hu)
  set LW : ℝ → ℂ := fun u => l (ζ u) + T (L0 u) - Complex.log (1 - q u) with hLW
  have hLWc : ContinuousOn LW (Icc 0 4) := by
    have h1 : ContinuousOn q (Icc 0 4) := continuousOn_const.div hGζc hW0
    exact ((l.continuous.comp hζc).continuousOn.add (hTc.comp_continuousOn hL0c)).sub
      ((continuousOn_const.sub h1).clog hqs)
  have hLWe : ∀ u ∈ Icc (0 : ℝ) 4, Complex.exp (LW u) = G (ζ u) - r := by
    intro u hu
    have h1 : Complex.exp (T (L0 u)) = ζ u - ζ' := by rw [hTexp, hL0e u hu, hTg]
    have h2 : k (ζ u) * (ζ u - ζ') = G (ζ u) - p := by
      have := sub_smul_dslope G ζ' (ζ u)
      rw [smul_eq_mul, hGζ'] at this
      rw [hk, mul_comm]
      exact this
    have h3 : (1 : ℂ) - q u ≠ 0 := slitPlane_ne_zero (hqs u hu)
    rw [hLW]
    dsimp only
    rw [Complex.exp_sub, Complex.exp_add, hle _ (hζQ u hu), h1, h2, Complex.exp_log h3, div_eq_iff h3, hq]
    dsimp only
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (hW0 u hu)]
    ring
  have h04 : (0 : ℝ) ∈ Icc (0 : ℝ) 4 := by norm_num
  have h44 : (4 : ℝ) ∈ Icc (0 : ℝ) 4 := by norm_num
  have h14 : (1 : ℝ) ∈ Icc (0 : ℝ) 4 := by norm_num
  have hγ0 : γ 0 = ⟨0, -δ⟩ := by
    rcases rect_cases δ δ h04 with ⟨-, e⟩ | ⟨c1, -⟩ | ⟨c1, -⟩ | ⟨c1, -⟩
    · rw [hγ, e]
      congr 1
      ring
    all_goals norm_num at c1
  have hγ4 : γ 4 = γ 0 := by
    rw [hγ0]
    rcases rect_cases δ δ h44 with ⟨c1, -⟩ | ⟨-, c1, -⟩ | ⟨-, c1, -⟩ | ⟨-, e⟩
    · norm_num at c1
    · norm_num at c1
    · norm_num at c1
    · rw [hγ, e]
      congr 1
      ring
  have hζ4 : ζ 4 = ζ 0 := by simp only [hζ, hγ4]
  have hLWd : LW 4 - LW 0 = T (2 * π * Complex.I) := by
    have h1 : T (L0 4) - T (L0 0) = T (2 * π * Complex.I) := by rw [← map_sub, hL0d]
    have h2 : q 4 = q 0 := by simp only [hq, hζ4]
    change (l (ζ 4) + T (L0 4) - Complex.log (1 - q 4)) - (l (ζ 0) + T (L0 0) - Complex.log (1 - q 0)) = _
    rw [← h1, hζ4, h2]
    ring
  -- the values along the loop
  have hT0 : ∀ b : ℝ, T ⟨0, b⟩ = ⟨0, σ * b⟩ := by
    intro b
    apply Complex.ext
    · rw [hTre]
    · rw [hTim]
  have hside : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, b = -δ + 2 * δ * u →
      (b < 0 → G (ζ u) ∈ Do y ρ) ∧ (b = 0 → G (ζ u) = y) ∧
        (0 < b → ∃ s ∈ Ioo 0 ρ, G (ζ u) = ((y + σ * s : ℝ) : ℂ)) := by
    intro u hu b hb
    have hu4 : u ∈ Icc (0 : ℝ) 4 := ⟨hu.1, hu.2.trans (by norm_num)⟩
    have hγu : γ u = ⟨0, b⟩ := by
      rcases rect_cases δ δ hu4 with ⟨-, e⟩ | ⟨c1, -, e⟩ | ⟨c1, -⟩ | ⟨c1, -⟩
      · rw [hγ, e, hb]
      · have : u = 1 := le_antisymm hu.2 c1
        rw [hγ, e, hb, this]
        congr 1 <;> ring
      · linarith [hu.2]
      · linarith [hu.2]
    have hζu : ζ u = (θ : ℂ) * Complex.I + ⟨0, σ * b⟩ := by simp only [hζ, hγu, hT0]
    have hre : (ζ u).re = 0 := by rw [hζu]; simp
    have him : (ζ u).im = θ + σ * b := by rw [hζu]; simp
    have hbδ : |b| ≤ δ := by
      rw [abs_le, hb]
      constructor <;> nlinarith [hu.1, hu.2]
    have htθ : |θ + σ * b - θ| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, hσa, one_mul]
      exact hbδ
    set t := θ + σ * b with ht
    have htI := hQτ t htθ
    have htp : t ∈ Ioo (θ - δp) (θ + δp) := by
      have := abs_le.1 htθ
      constructor <;> linarith
    have hFt : pt (F (Complex.exp (ζ u))) = c.run (τ t) := by
      rw [(hQF _ (hζQ u hu4)).2, hcirc _ hre, him, (hτ t htI).2]
      rfl
    have hτη : |τ t - t1| < η := by
      rw [hτeq t htI htp]
      exact hδ2s t (lt_of_le_of_lt htθ hδd)
    have hbI : b ∈ Ioo (-ε0) ε0 := abs_lt.1 (hbδ.trans_lt hδb)
    have h00 : (0 : ℝ) ∈ Ioo (-ε0) ε0 := ⟨by linarith, hε0⟩
    have hGof : ∀ a ∈ Dc y ρ, c.run (τ t) = pt (φ a) → G (ζ u) = a := by
      intro a ha e
      have h1 : F (Complex.exp (ζ u)) = φ a := OnePoint.coe_injective (hFt.trans e)
      simp only [hG, h1]
      rw [hRC _ (mem_image_of_mem φ ha), hψl _ ha]
    refine ⟨fun hb0 => ?_, fun hb0 => ?_, fun hb0 => ?_⟩
    · have h1 : τ t < t1 := by
        have := hm hbI h00 hb0
        simp only [mul_zero, add_zero] at this
        rwa [hτθ] at this
      obtain ⟨a, ha, he⟩ := hbef (τ t) ⟨by linarith [(abs_lt.1 hτη).1], h1⟩
      rw [hGof a (Do_sub y ρ ha) he]
      exact ha
    · refine hGof y hyD ?_
      have : t = θ := by rw [ht, hb0, mul_zero, add_zero]
      rw [this, hτθ, hz]
    · have h1 : t1 < τ t := by
        have := hm h00 hbI hb0
        simp only [mul_zero, add_zero] at this
        rwa [hτθ] at this
      obtain ⟨s', hs', he⟩ := haft (τ t) ⟨h1, by linarith [(abs_lt.1 hτη).2]⟩
      refine ⟨s', hs', hGof _ (real_mem_Dc ?_) he⟩
      rw [add_sub_cancel_left, abs_mul, hσa, one_mul, abs_of_pos hs'.1]
      exact hs'.2.le
  set W : ℝ → ℂ := fun u => σ * T (G (ζ u) - r) with hW
  set L : ℝ → ℂ := fun u => T (LW u) + cσ with hL
  have hWim : ∀ u, (W u).im = (G (ζ u)).im := by
    intro u
    simp only [hW, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hTim, Complex.sub_im,
      sub_zero]
    rw [← mul_assoc, hσσ, one_mul]
  have hWre : ∀ u, (W u).re = σ * ((G (ζ u)).re - r) := by
    intro u
    simp only [hW, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hTre, Complex.sub_re]
  have hW40 : W 4 = W 0 := by simp only [hW, hζ4]
  have hW0im : 0 < (W 0).im := by
    rw [hWim]
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact ((hside 0 h00 (-δ) (by ring)).1 (by linarith)).2
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s1, hs1, hG1⟩ := (hside 1 h11 δ (by ring)).2.2 hδ0
  refine no_turn (W := W) (L := L) ?_ ?_ ?_ hW40 ?_ ?_ hW0im ?_ ?_ ?_
  · exact (hTc.comp_continuousOn hLWc).add continuousOn_const
  · exact continuousOn_const.mul (hTc.comp_continuousOn hGζc)
  · intro u hu
    simp only [hL, hW]
    rw [Complex.exp_add, hTexp, hLWe u hu, hcσ, mul_comm]
  · have : L 4 - L 0 = T (LW 4 - LW 0) := by
      simp only [hL, map_sub]
      ring
    rw [this, hLWd, hTT]
  · intro u hu
    rw [hWim]
    obtain ⟨h1, h2, h3⟩ := hside u hu _ rfl
    rcases lt_trichotomy (-δ + 2 * δ * u) 0 with c1 | c1 | c1
    · exact (h1 c1).2.le
    · rw [h2 c1]; simp
    · obtain ⟨s', -, e⟩ := h3 c1
      rw [e, Complex.ofReal_im]
  · rw [hWim, hG1, Complex.ofReal_im]
  · rw [hWre, hG1, Complex.ofReal_re]
    have : σ * (y + σ * s1 - r) = s1 + sr := by
      rw [hr]
      linear_combination (s1 + sr) * hσσ
    rw [this]
    linarith [hs1.1]
  · intro u hu him
    by_contra hre
    rw [not_lt] at hre
    have hu4 : u ∈ Icc (0 : ℝ) 4 := ⟨by linarith [hu.1], hu.2⟩
    have hu14 : u ∈ Icc (1 : ℝ) 4 := ⟨hu.1.le, hu.2⟩
    have hne4 : u ≠ 4 := fun e => by
      rw [e, hW40] at him
      linarith
    have hlt4 : u < 4 := lt_of_le_of_ne hu.2 hne4
    have hreγ : (γ u).re < 0 := by
      rcases rect_cases δ δ hu4 with ⟨c1, -⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨c1, e⟩
      · linarith [hu.1]
      · rw [hγ, e]
        dsimp only
        nlinarith [hu.1]
      · rw [hγ, e]
        dsimp only
        linarith
      · rw [hγ, e]
        dsimp only
        nlinarith
    set x := (W u).re with hx
    have hGx : G (ζ u) = ((r + σ * x : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re, hx, hWre]
        linear_combination (-((G (ζ u)).re - r)) * hσσ
      · rw [Complex.ofReal_im, ← hWim, him]
    have h1 := hRpos (F (Complex.exp (ζ u))) (by
      change 0 ≤ (G (ζ u)).im
      rw [hGx, Complex.ofReal_im])
    rw [show R (F (Complex.exp (ζ u))) = ((r + σ * x : ℝ) : ℂ) from hGx] at h1
    have hFx : F (Complex.exp (ζ u)) = φ ((r + σ * x : ℝ) : ℂ) := h1.2.symm
    have hxs : r + σ * x = y + σ * (x - sr) := by rw [hr]; ring
    rcases le_or_gt x sr with c1 | c1
    · have h2 := hmle u hu14
      rw [hFx] at h2
      have h3 : dist (φ ((r + σ * x : ℝ) : ℂ)) z0 < m := by
        refine hd h1.1 ?_
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hxs, add_sub_cancel_left,
          abs_mul, hσa, one_mul, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      rw [dist_eq_norm] at h3
      linarith
    · have hs' : x - sr ∈ Ioc 0 ρ := by
        refine ⟨by linarith, ?_⟩
        have h2 := mem_closedBall.1 h1.1.1
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hxs, add_sub_cancel_left,
          abs_mul, hσa, one_mul] at h2
        exact (le_abs_self _).trans h2
      refine htail _ hs' ?_
      rw [← hxs, ← hFx, (hQF _ (hζQ u hu4)).2]
      exact chart_mem h.ext (hdisk _ (by rw [hζre]; exact hreγ))

end IGBlueprint.E4Orient
