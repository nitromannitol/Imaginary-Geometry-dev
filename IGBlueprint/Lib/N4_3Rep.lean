import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_2Clock

/-!
# Every curve has a constant-clock representative

For a raw curve `p` the truncated variations `TV_δ(t)` are finite (uniform continuity), monotone
and continuous in `t` (`continuous_tv`), so the clock `D(t) = clock p t` is continuous and
nondecreasing, and `p` is constant wherever `D` is (`eq_of_clock_eq`). Reparametrizing `p` by the
normalized clock `Φ = D / D(1)` gives `q` with `q ∘ Φ = p`; truncated variations are invariant
under this change of clock (`tvSet_reparam`), so `q` has constant clock speed, and the matchings
`(1-ε) Φ + ε id` show that `q` and `p` have matching cost zero. Hence `HasRep c` for every curve
(`hasRep`), and the start and finish of `ofRaw p` are `p 0` and `p 1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N4_3Rep

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

theorem I_le {a b : I} : a ≤ b ↔ (a : ℝ) ≤ b := Iff.rfl

theorem I_lt {a b : I} : a < b ↔ (a : ℝ) < b := Iff.rfl

/-! ### Truncated variations -/

/-- The sums whose supremum is the truncated variation. -/
def tvSet (p : RawCurve) (t : I) (δ : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (u : ℕ → I), Monotone u ∧ u 0 = 0 ∧ u n = t ∧
    r = ∑ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0}

theorem tv_eq (p : RawCurve) (t : I) (δ : ℝ) :
    Curve.truncatedVariation p t δ = sSup (tvSet p t δ) := rfl

theorem unif (p : RawCurve) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x y : I, |(x : ℝ) - y| < η → sdist (p x) (p y) < ε := by
  have hu : UniformContinuous p := CompactSpace.uniformContinuous_of_continuous p.continuous
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1 hu (2 / π * ε) (by positivity)
  refine ⟨η, hη, fun x y hxy => ?_⟩
  have h1 : dist (p x) (p y) < 2 / π * ε := h (by rwa [Subtype.dist_eq, Real.dist_eq])
  calc sdist (p x) (p y) ≤ π / 2 * dist (p x) (p y) := sdist_le_dist _ _
    _ < π / 2 * (2 / π * ε) := mul_lt_mul_of_pos_left h1 (by positivity)
    _ = ε := by field_simp

theorem tvSet_nonempty (p : RawCurve) (t : I) (δ : ℝ) : (tvSet p t δ).Nonempty := by
  refine ⟨_, 1, fun i => if i = 0 then 0 else t, ?_, by simp, by simp, rfl⟩
  intro i j hij
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact I_le.2 t.2.1
  · omega
  · exact le_rfl

theorem tvSet_bdd (p : RawCurve) (t : I) {δ : ℝ} (hδ : 0 < δ) : BddAbove (tvSet p t δ) := by
  obtain ⟨η, hη, h⟩ := unif p hδ
  refine ⟨π / η, ?_⟩
  rintro _ ⟨n, u, hu, h0, -, rfl⟩
  have key : ∀ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0 ≤
      π / η * (((u (i+1)) : ℝ) - u i) := by
    intro i _
    have hm : ((u i) : ℝ) ≤ u (i+1) := hu (Nat.le_succ i)
    rcases le_or_gt (sdist (p (u i)) (p (u (i+1)))) δ with hd | hd
    · rw [max_eq_right (by linarith)]
      exact mul_nonneg (by positivity) (by linarith)
    · have hge : η ≤ ((u (i+1)) : ℝ) - u i := by
        by_contra hlt
        push_neg at hlt
        have := h (u i) (u (i+1)) (by rw [abs_sub_lt_iff]; constructor <;> linarith)
        linarith
      have hpi := sdist_le_pi (p (u i)) (p (u (i+1)))
      calc max (sdist (p (u i)) (p (u (i+1))) - δ) 0 ≤ π := max_le (by linarith) Real.pi_pos.le
        _ = π / η * η := by field_simp
        _ ≤ π / η * (((u (i+1)) : ℝ) - u i) := mul_le_mul_of_nonneg_left hge (by positivity)
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => ((u i : I) : ℝ)), h0]
  have h1 : ((u n : I) : ℝ) ≤ 1 := (u n).2.2
  have h2 : ((0 : I) : ℝ) = 0 := rfl
  rw [h2]
  calc π / η * (((u n) : ℝ) - 0) ≤ π / η * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = π / η := mul_one _

theorem tv_nonneg (p : RawCurve) (t : I) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ Curve.truncatedVariation p t δ := by
  obtain ⟨r, hr⟩ := tvSet_nonempty p t δ
  refine le_trans ?_ (le_csSup (tvSet_bdd p t hδ) hr)
  obtain ⟨n, u, -, -, -, rfl⟩ := hr
  exact Finset.sum_nonneg fun i _ => le_max_right _ _

/-- Appending one step to a partition. -/
theorem tv_add_le (p : RawCurve) {a b : I} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    Curve.truncatedVariation p a δ + max (sdist (p a) (p b) - δ) 0 ≤
      Curve.truncatedVariation p b δ := by
  rw [tv_eq p a, ← le_sub_iff_add_le]
  refine csSup_le (tvSet_nonempty p a δ) ?_
  rintro _ ⟨n, u, hu, h0, hn, rfl⟩
  rw [le_sub_iff_add_le]
  refine le_csSup (tvSet_bdd p b hδ) ⟨n+1, fun i => if i ≤ n then u i else b, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs with h1 h2 h2
    · exact hu hij
    · exact (hu h1).trans (hn.le.trans hab)
    · omega
    · exact le_rfl
  · simp [h0]
  · simp
  · dsimp only
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [if_pos hi'.le, if_pos (by omega : i + 1 ≤ n)]
    · rw [if_pos le_rfl, if_neg (by omega), hn]

theorem tv_mono (p : RawCurve) {a b : I} (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    Curve.truncatedVariation p a δ ≤ Curve.truncatedVariation p b δ :=
  le_trans (le_add_of_nonneg_right (le_max_right _ _)) (tv_add_le p hab hδ)

theorem tv_zero (p : RawCurve) {δ : ℝ} (hδ : 0 ≤ δ) : Curve.truncatedVariation p 0 δ = 0 := by
  have : tvSet p 0 δ = {0} := by
    ext r
    constructor
    · rintro ⟨n, u, hu, h0, hn, rfl⟩
      have hz : ∀ i ≤ n, u i = 0 := fun i hi =>
        le_antisymm ((hu hi).trans hn.le) (I_le.2 (u i).2.1)
      refine Set.mem_singleton_iff.2 (Finset.sum_eq_zero fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      rw [hz i hi'.le, hz (i+1) hi', sdist_self, zero_sub]
      exact max_eq_right (by linarith)
    · rintro rfl
      exact ⟨0, fun _ => 0, monotone_const, rfl, rfl, by simp⟩
  rw [tv_eq, this, csSup_singleton]

/-- Truncating a partition at `t`: the increment of `TV_δ` over `[t, t']` is at most the
oscillation of `p` from `t` there, if all its oscillations are below `δ`. -/
theorem tv_le_add (p : RawCurve) {t t' : I} (htt : t ≤ t') {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hosc : ∀ x y : I, t ≤ x → x ≤ t' → t ≤ y → y ≤ t' → sdist (p x) (p y) < δ)
    (hosc' : ∀ y : I, t ≤ y → y ≤ t' → sdist (p t) (p y) ≤ ε) :
    Curve.truncatedVariation p t' δ ≤ Curve.truncatedVariation p t δ + ε := by
  rw [tv_eq p t']
  refine csSup_le (tvSet_nonempty _ _ _) ?_
  rintro _ ⟨n, u, hu, h0, hn, rfl⟩
  set v : ℕ → I := fun i => min (u i) t with hv
  have hvm : Monotone v := fun i j h => min_le_min_right _ (hu h)
  have hv0 : v 0 = 0 := by
    show min (u 0) t = 0
    rw [h0]
    exact min_eq_left (I_le.2 t.2.1)
  have hvn : v n = t := by
    show min (u n) t = t
    rw [hn]
    exact min_eq_right htt
  have hle : (∑ i ∈ Finset.range n, max (sdist (p (v i)) (p (v (i+1))) - δ) 0) ≤
      Curve.truncatedVariation p t δ :=
    le_csSup (tvSet_bdd p t hδ) ⟨n, v, hvm, hv0, hvn, rfl⟩
  let c : ℕ → ℝ := fun i => if u i < t ∧ t < u (i+1) then ε else 0
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    show 0 ≤ (if u i < t ∧ t < u (i+1) then ε else 0)
    split_ifs
    · exact hε
    · exact le_rfl
  have hterm : ∀ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0 ≤
      max (sdist (p (v i)) (p (v (i+1))) - δ) 0 + c i := by
    intro i hi
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    have hun : u (i+1) ≤ t' := (hu hi').trans hn.le
    have hii : u i ≤ u (i+1) := hu (Nat.le_succ i)
    by_cases h1 : u (i+1) ≤ t
    · have e1 : v i = u i := min_eq_left (hii.trans h1)
      have e2 : v (i+1) = u (i+1) := min_eq_left h1
      rw [e1, e2]
      exact le_add_of_nonneg_right (hc0 i)
    · push_neg at h1
      by_cases h3 : t ≤ u i
      · have : sdist (p (u i)) (p (u (i+1))) < δ := hosc _ _ h3 (hii.trans hun) h1.le hun
        rw [max_eq_right (by linarith)]
        exact add_nonneg (le_max_right _ _) (hc0 i)
      · push_neg at h3
        have e1 : v i = u i := min_eq_left h3.le
        have e2 : v (i+1) = t := min_eq_right h1.le
        have hc : c i = ε := if_pos ⟨h3, h1⟩
        rw [e1, e2, hc]
        have tri := sdist_triangle (p (u i)) (p t) (p (u (i+1)))
        have h4 := hosc' (u (i+1)) h1.le hun
        exact max_le (by linarith [le_max_left (sdist (p (u i)) (p t) - δ) 0])
          (by linarith [le_max_right (sdist (p (u i)) (p t) - δ) 0])
  have hcs : ∑ i ∈ Finset.range n, c i ≤ ε := by
    have e : ∑ i ∈ Finset.range n, c i =
        ∑ i ∈ (Finset.range n).filter (fun i => u i < t ∧ t < u (i+1)), ε := by
      rw [Finset.sum_filter]
    rw [e, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range n).filter (fun i => u i < t ∧ t < u (i+1))).card ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      simp only [Finset.mem_filter] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hu (show i + 1 ≤ j by omega)
        exact absurd (hi.2.2.trans_le this) (not_lt.2 hj.2.1.le)
      · have := hu (show j + 1 ≤ i by omega)
        exact absurd (hj.2.2.trans_le this) (not_lt.2 hi.2.1.le)
    have : (((Finset.range n).filter (fun i => u i < t ∧ t < u (i+1))).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    nlinarith
  calc ∑ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0
      ≤ ∑ i ∈ Finset.range n, (max (sdist (p (v i)) (p (v (i+1))) - δ) 0 + c i) :=
        Finset.sum_le_sum hterm
    _ = ∑ i ∈ Finset.range n, max (sdist (p (v i)) (p (v (i+1))) - δ) 0 +
          ∑ i ∈ Finset.range n, c i := Finset.sum_add_distrib
    _ ≤ Curve.truncatedVariation p t δ + ε := add_le_add hle hcs

theorem continuous_tv (p : RawCurve) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun t : I => Curve.truncatedVariation p t δ := by
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨η, hη, h⟩ := unif p (show 0 < min δ (ε/2) by positivity)
  refine ⟨η, hη, fun a hab => ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hab
  rw [Real.dist_eq]
  have key : ∀ {t t' : I}, t ≤ t' → (t' : ℝ) - t < η →
      |Curve.truncatedVariation p t' δ - Curve.truncatedVariation p t δ| < ε := by
    intro t t' htt hlt
    have hosc : ∀ x y : I, t ≤ x → x ≤ t' → t ≤ y → y ≤ t' →
        sdist (p x) (p y) < min δ (ε/2) := by
      intro x y h1 h2 h3 h4
      have h1' : (t : ℝ) ≤ x := h1
      have h2' : (x : ℝ) ≤ t' := h2
      have h3' : (t : ℝ) ≤ y := h3
      have h4' : (y : ℝ) ≤ t' := h4
      exact h x y (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    have h1 := tv_le_add p htt hδ (ε := ε/2) (by positivity)
      (fun x y h1 h2 h3 h4 => (hosc x y h1 h2 h3 h4).trans_le (min_le_left _ _))
      (fun y h1 h2 => ((hosc t y le_rfl htt h1 h2).trans_le (min_le_right _ _)).le)
    have h2 := tv_mono p htt hδ
    rw [abs_lt]
    constructor <;> linarith
  rcases le_total a b with h' | h'
  · rw [abs_sub_comm]
    exact key h' (abs_sub_lt_iff.1 hab).2
  · exact key h' (abs_sub_lt_iff.1 hab).1

/-! ### The clock -/

def dn (n : ℕ) : ℝ := (1/2 : ℝ) ^ (n+1)

theorem dn_pos (n : ℕ) : 0 < dn n := by unfold dn; positivity

theorem summable_dn : Summable dn :=
  (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

def tv (p : RawCurve) (t : I) (n : ℕ) : ℝ := Curve.truncatedVariation p t (dn n)

def term (p : RawCurve) (t : I) (n : ℕ) : ℝ := dn n * (tv p t n / (1 + tv p t n))

theorem clock_eq (p : RawCurve) (t : I) : Curve.clock p t = ∑' n, term p t n := by
  unfold Curve.clock term tv dn
  simp only [mul_div_assoc]

theorem ratio_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ v / (1 + v) := by positivity

theorem ratio_le_one {v : ℝ} (hv : 0 ≤ v) : v / (1 + v) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

theorem ratio_le {v w : ℝ} (hv : 0 ≤ v) (h : v ≤ w) : v / (1 + v) ≤ w / (1 + w) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem ratio_lt {v w : ℝ} (hv : 0 ≤ v) (h : v < w) : v / (1 + v) < w / (1 + w) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem term_nonneg (p : RawCurve) (t : I) (n : ℕ) : 0 ≤ term p t n :=
  mul_nonneg (dn_pos n).le (ratio_nonneg (tv_nonneg p t (dn_pos n)))

theorem term_le (p : RawCurve) (t : I) (n : ℕ) : term p t n ≤ dn n :=
  mul_le_of_le_one_right (dn_pos n).le (ratio_le_one (tv_nonneg p t (dn_pos n)))

theorem term_mono (p : RawCurve) {a b : I} (hab : a ≤ b) (n : ℕ) : term p a n ≤ term p b n :=
  mul_le_mul_of_nonneg_left (ratio_le (tv_nonneg p a (dn_pos n)) (tv_mono p hab (dn_pos n)))
    (dn_pos n).le

theorem summable_term (p : RawCurve) (t : I) : Summable (term p t) :=
  Summable.of_nonneg_of_le (term_nonneg p t) (term_le p t) summable_dn

theorem clock_nonneg (p : RawCurve) (t : I) : 0 ≤ Curve.clock p t := by
  rw [clock_eq]; exact tsum_nonneg (term_nonneg p t)

theorem clock_mono (p : RawCurve) {a b : I} (hab : a ≤ b) : Curve.clock p a ≤ Curve.clock p b := by
  rw [clock_eq, clock_eq]
  exact Summable.tsum_le_tsum (term_mono p hab) (summable_term p a) (summable_term p b)

theorem clock_zero (p : RawCurve) : Curve.clock p 0 = 0 := by
  rw [clock_eq]
  have : ∀ n, term p 0 n = 0 := fun n => by
    unfold term tv
    rw [tv_zero p (dn_pos n).le]
    simp
  simp [this]

theorem continuous_clock (p : RawCurve) : Continuous (Curve.clock p) := by
  have e : Curve.clock p = fun t => ∑' n, term p t n := funext (clock_eq p)
  rw [e]
  refine continuous_tsum (u := dn) (fun n => ?_) summable_dn (fun n t => ?_)
  · have hv := continuous_tv p (dn_pos n)
    exact continuous_const.mul (hv.div (continuous_const.add hv)
      fun t => (show (0:ℝ) < 1 + Curve.truncatedVariation p t (dn n) by
        linarith [tv_nonneg p t (dn_pos n)]).ne')
  · rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg p t n)]
    exact term_le p t n

/-- A curve is constant where its clock is. -/
theorem eq_of_clock_eq (p : RawCurve) {a b : I} (hab : a ≤ b)
    (h : Curve.clock p a = Curve.clock p b) : p a = p b := by
  by_contra hne
  have hd : 0 < sdist (p a) (p b) := lt_of_le_of_ne (sdist_nonneg _ _)
    (fun h0 => hne (IGBlueprint.Lib.N1_2.eq_of_sdist_eq_zero h0.symm))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (show (1/2 : ℝ) < 1 by norm_num)
  have hn' : dn n < sdist (p a) (p b) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn
  have hlt : Curve.clock p a < Curve.clock p b := by
    rw [clock_eq, clock_eq]
    refine Summable.tsum_lt_tsum_of_nonneg (i := n) (term_nonneg p a) (term_mono p hab) ?_
      (summable_term p b)
    have h1 := tv_add_le p hab (dn_pos n)
    rw [max_eq_left (by linarith)] at h1
    exact mul_lt_mul_of_pos_left (ratio_lt (tv_nonneg p a (dn_pos n))
      (show tv p a n < tv p b n by unfold tv; linarith)) (dn_pos n)
  exact absurd h hlt.ne

/-! ### Reparametrizing by the clock -/

theorem surj_of {f : I → I} (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    Function.Surjective f := by
  intro s
  have hc : Continuous fun t => (f t : ℝ) := continuous_subtype_val.comp hf
  have := intermediate_value_univ (0 : I) 1 hc
  rw [h0, h1] at this
  obtain ⟨t, ht⟩ := this (show (s : ℝ) ∈ Icc ((0 : I) : ℝ) ((1 : I) : ℝ) from s.2)
  exact ⟨t, Subtype.ext ht⟩

/-- The normalized clock. -/
def Phi (p : RawCurve) (t : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (Curve.clock p t / Curve.clock p 1)

section Rep

variable (p : RawCurve) (hL : 0 < Curve.clock p 1)
include hL

theorem phi_mem (t : I) : Curve.clock p t / Curve.clock p 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (clock_nonneg p t) hL.le, (div_le_one hL).2 (clock_mono p (I_le.2 t.2.2))⟩

theorem Phi_coe (t : I) : (Phi p t : ℝ) = Curve.clock p t / Curve.clock p 1 := by
  unfold Phi
  rw [Set.projIcc_of_mem _ (phi_mem p hL t)]

omit hL in
theorem Phi_continuous : Continuous (Phi p) :=
  continuous_projIcc.comp ((continuous_clock p).div_const _)

omit hL in
theorem Phi_mono : Monotone (Phi p) := fun a b h =>
  monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (clock_mono p h) (clock_nonneg p 1))

theorem Phi_zero : Phi p 0 = 0 := Subtype.ext (by rw [Phi_coe p hL, clock_zero]; simp)

theorem Phi_one : Phi p 1 = 1 := Subtype.ext (by rw [Phi_coe p hL, div_self hL.ne']; rfl)

theorem Phi_surj : Function.Surjective (Phi p) :=
  surj_of (Phi_continuous p) (Phi_zero p hL) (Phi_one p hL)

theorem eq_of_Phi_eq {a b : I} (h : Phi p a = Phi p b) : p a = p b := by
  have h' : Curve.clock p a = Curve.clock p b := by
    have := congrArg (fun x : I => (x : ℝ)) h
    simp only [Phi_coe p hL] at this
    exact (div_left_inj' hL.ne').1 this
  rcases le_total a b with hab | hab
  · exact eq_of_clock_eq p hab h'
  · exact (eq_of_clock_eq p hab h'.symm).symm

/-- A section of `Phi`. -/
def sec (s : I) : I := Classical.choose (Phi_surj p hL s)

theorem Phi_sec (s : I) : Phi p (sec p hL s) = s := Classical.choose_spec (Phi_surj p hL s)

theorem sec_mono : Monotone (sec p hL) := by
  intro s s' h
  by_contra hlt
  push_neg at hlt
  have h1 := Phi_mono p hlt.le
  rw [Phi_sec, Phi_sec] at h1
  have hs : s = s' := le_antisymm h h1
  subst hs
  exact lt_irrefl _ hlt

/-- The reparametrized curve. -/
def q : RawCurve where
  toFun s := p (sec p hL s)
  continuous_toFun := by
    have hQ := Topology.IsQuotientMap.of_surjective_continuous (Phi_surj p hL) (Phi_continuous p)
    refine hQ.continuous_iff.2 ?_
    have e : (fun s => p (sec p hL s)) ∘ Phi p = p := funext fun t =>
      eq_of_Phi_eq p hL (Phi_sec p hL (Phi p t))
    rw [e]
    exact p.continuous

theorem q_Phi (t : I) : q p hL (Phi p t) = p t :=
  eq_of_Phi_eq p hL (Phi_sec p hL (Phi p t))

theorem tvSet_reparam (t : I) {δ : ℝ} (hδ : 0 ≤ δ) :
    tvSet (q p hL) (Phi p t) δ = tvSet p t δ := by
  ext r
  constructor
  · rintro ⟨n, u, hu, h0, hn, rfl⟩
    let v : ℕ → I := fun i => if i = 0 then 0 else if i ≤ n then min (sec p hL (u i)) t else t
    have hvle : ∀ i, v i ≤ t := fun i => by
      show (if i = 0 then 0 else if i ≤ n then min (sec p hL (u i)) t else t) ≤ t
      split_ifs
      · exact I_le.2 t.2.1
      · exact min_le_right _ _
      · exact le_rfl
    have hpv : ∀ i ≤ n, p (v i) = q p hL (u i) := by
      intro i hi
      show p (if i = 0 then 0 else if i ≤ n then min (sec p hL (u i)) t else t) = _
      by_cases h0' : i = 0
      · subst h0'
        rw [if_pos rfl, h0, ← q_Phi p hL 0, Phi_zero p hL]
      · rw [if_neg h0', if_pos hi]
        by_cases hst : sec p hL (u i) ≤ t
        · rw [min_eq_left hst, ← q_Phi p hL, Phi_sec]
        · push_neg at hst
          rw [min_eq_right hst.le]
          have e1 : u i = Phi p t := le_antisymm (hn ▸ hu hi)
            (by have := Phi_mono p hst.le; rwa [Phi_sec] at this)
          rw [e1, q_Phi]
    have hv0 : v 0 = 0 := by simp [v]
    have hvi : ∀ i, i ≠ 0 → i ≤ n → v i = min (sec p hL (u i)) t := fun i h1 h2 => by
      simp [v, h1, h2]
    have hvt : ∀ i, n < i → v i = t := fun i h => by
      have h1 : i ≠ 0 := by omega
      have h2 : ¬ i ≤ n := by omega
      simp [v, h1, h2]
    refine ⟨n+1, v, ?_, hv0, ?_, ?_⟩
    · intro i j hij
      by_cases hi0 : i = 0
      · subst hi0
        rw [hv0]
        exact I_le.2 (v j).2.1
      · by_cases hjn : j ≤ n
        · rw [hvi i hi0 (by omega), hvi j (by omega) hjn]
          exact min_le_min_right _ (sec_mono p hL (hu hij))
        · rw [hvt j (by omega)]
          exact hvle i
    · show (if n + 1 = 0 then 0 else if n + 1 ≤ n then min (sec p hL (u (n+1))) t else t) = t
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [Finset.sum_range_succ]
      have hlast : p (v (n+1)) = q p hL (u n) := by
        show p (if n + 1 = 0 then 0 else if n + 1 ≤ n then min (sec p hL (u (n+1))) t else t) = _
        rw [if_neg (by omega), if_neg (by omega), hn, q_Phi]
      rw [hpv n le_rfl, hlast, sdist_self, zero_sub, max_eq_right (by linarith), add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [hpv i hi'.le, hpv (i+1) hi']
  · rintro ⟨n, v, hv, h0, hn, rfl⟩
    refine ⟨n, fun i => Phi p (v i), (Phi_mono p).comp hv, ?_, ?_, ?_⟩
    · show Phi p (v 0) = 0
      rw [h0, Phi_zero p hL]
    · show Phi p (v n) = Phi p t
      rw [hn]
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [q_Phi, q_Phi]

theorem clock_q_Phi (t : I) : Curve.clock (q p hL) (Phi p t) = Curve.clock p t := by
  rw [clock_eq, clock_eq]
  refine tsum_congr fun n => ?_
  unfold term tv
  rw [tv_eq, tv_eq, tvSet_reparam p hL t (dn_pos n).le]

theorem clock_q (s : I) : Curve.clock (q p hL) s = (s : ℝ) * Curve.clock (q p hL) 1 := by
  obtain ⟨t, rfl⟩ := Phi_surj p hL s
  rw [clock_q_Phi, ← Phi_one p hL, clock_q_Phi, Phi_coe p hL]
  field_simp

/-- The matching `(1-ε) Φ + ε id`. -/
def mixR (ε : ℝ) (u : I) : ℝ := (1 - ε) * (Phi p u : ℝ) + ε * u

omit hL in
theorem mixR_mem {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u : I) : mixR p ε u ∈ Icc (0 : ℝ) 1 := by
  have a0 := (Phi p u).2.1
  have a1 := (Phi p u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  unfold mixR
  constructor <;> nlinarith

def mix (ε : ℝ) (u : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one (mixR p ε u)

omit hL in
theorem mix_coe {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u : I) : (mix p ε u : ℝ) = mixR p ε u := by
  unfold mix
  rw [Set.projIcc_of_mem _ (mixR_mem p h0 h1 u)]

omit hL in
theorem mix_strictMono {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : StrictMono (mix p ε) := by
  intro a b hab
  rw [I_lt, mix_coe p h0.le h1, mix_coe p h0.le h1]
  have := Phi_mono p hab.le
  have h2 : (Phi p a : ℝ) ≤ Phi p b := this
  have h3 : (a : ℝ) < b := hab
  unfold mixR
  nlinarith

theorem mix_surj {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Function.Surjective (mix p ε) := by
  refine surj_of (continuous_projIcc.comp ?_) ?_ ?_
  · exact (continuous_const.mul (continuous_subtype_val.comp (Phi_continuous p))).add
      (continuous_const.mul continuous_subtype_val)
  · apply Subtype.ext
    rw [mix_coe p h0 h1]
    unfold mixR
    rw [Phi_zero p hL]
    simp
  · apply Subtype.ext
    rw [mix_coe p h0 h1]
    unfold mixR
    rw [Phi_one p hL]
    simp

theorem matchCost_q : matchCost p (q p hL) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun r hr => ?_) (matchCost_nonneg _ _)
  obtain ⟨η, hη, h⟩ := unif (q p hL) hr
  set ε := min (η / 2) 1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_right _ _
  let e : I ≃o I := StrictMono.orderIsoOfSurjective (mix p ε) (mix_strictMono p hε0 hε1)
    (mix_surj p hL hε0.le hε1)
  have he : ∀ u, e u = mix p ε u := fun u =>
    congrFun (StrictMono.coe_orderIsoOfSurjective (mix p ε) (mix_strictMono p hε0 hε1)
      (mix_surj p hL hε0.le hε1)) u
  refine (matchCost_le_mc _ _ e).trans ((mc_le _ _ _ fun u => ?_).trans (le_of_eq (zero_add r).symm))
  rw [← q_Phi p hL u, he]
  refine (h _ _ ?_).le
  rw [mix_coe p hε0.le hε1]
  unfold mixR
  have a0 := (Phi p u).2.1
  have a1 := (Phi p u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  have hεη : ε ≤ η / 2 := min_le_left _ _
  rw [abs_lt]
  constructor <;> nlinarith

end Rep

/-! ### Every curve has a constant-clock representative -/

theorem hasRep_ofRaw (p : RawCurve) : IGBlueprint.Lib.N1_2.HasRep (Curve.ofRaw p) := by
  rcases (clock_nonneg p 1).lt_or_eq with hL | hL
  · refine ⟨q p hL, ?_, clock_q p hL⟩
    apply Quot.sound
    show matchCost (q p hL) p = 0
    rw [matchCost_comm]
    exact matchCost_q p hL
  · have hc : ∀ t, Curve.clock p t = 0 := fun t =>
      le_antisymm (hL ▸ clock_mono p (I_le.2 t.2.2)) (clock_nonneg p t)
    refine ⟨p, rfl, fun t => ?_⟩
    rw [hc, hc, mul_zero]

theorem hasRep (c : Curve) : IGBlueprint.Lib.N1_2.HasRep c := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep c
  exact hasRep_ofRaw p

theorem start_ofRaw (p : RawCurve) : (Curve.ofRaw p).start = p 0 := by
  have h := IGBlueprint.Lib.N1_2.ofRaw_rep (hasRep (Curve.ofRaw p))
  show (Curve.ofRaw p).run ((0 : I) : ℝ) = p 0
  rw [IGBlueprint.Lib.N1_2.run_eq_rep]
  exact IGBlueprint.Lib.N1_2.eq_at_of_quot h 0 IGBlueprint.Lib.N1_2.orderIso_zero

theorem finish_ofRaw (p : RawCurve) : (Curve.ofRaw p).finish = p 1 := by
  have h := IGBlueprint.Lib.N1_2.ofRaw_rep (hasRep (Curve.ofRaw p))
  show (Curve.ofRaw p).run ((1 : I) : ℝ) = p 1
  rw [IGBlueprint.Lib.N1_2.run_eq_rep]
  exact IGBlueprint.Lib.N1_2.eq_at_of_quot h 1 IGBlueprint.Lib.N1_2.orderIso_one

/-- The start of a curve given by a function continuous on `[0,1]`. -/
theorem start_ofFun {f : ℝ → Sph} (hf : ContinuousOn f I) : (Curve.ofFun f).start = f 0 := by
  show (Curve.ofRaw _).start = f 0
  rw [start_ofRaw]
  exact IGBlueprint.Lib.N1_2.ofFun_spec hf 0

end IGBlueprint.Lib.N4_3Rep
