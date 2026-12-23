import IGBlueprint.Lib.N25_4FinGood

/-!
# Node 25.4: the exponential integrals on dyadic scales

For fixed disks, `Ev` is the event that the two windows agree in the disk of radius `4R` about `q`
and that the wall of the larger window meets two separate small disks. `scale_bound`: almost surely
on this event the integral of `e^{|F n|}` is at most `e^{n+b}` for all large `n`, where `F n` is the
bump field of the difference of the two means at scale `2^{-(n+m)}`, divided by the bound
`√(4 C θ^n)` of the conditional standard deviations and restricted to the layer at that distance
from the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_4Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N25_1Fin N25_3Fin N22_1Fin N2_3
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)

theorem measurable_hit {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {V : Window | (U \ points V).Nonempty} :=
  MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩

/-- The distance to the wall is a Borel function of the window. -/
theorem measurable_wallDist (y : ℂ) : Measurable fun V : Window => infDist y (points V)ᶜ := by
  refine measurable_of_Iio fun r => ?_
  by_cases hr : 0 < r
  swap
  · have e : (fun V : Window => infDist y (points V)ᶜ) ⁻¹' Iio r = ∅ :=
      eq_empty_of_forall_notMem fun V hV => hr (infDist_nonneg.trans_lt hV)
    rw [e]; exact MeasurableSet.empty
  have e : (fun V : Window => infDist y (points V)ᶜ) ⁻¹' Iio r =
      {V : Window | (ball y r \ points V).Nonempty} ∪ {V : Window | (univ \ points V).Nonempty}ᶜ := by
    ext V
    by_cases hne : (points V)ᶜ.Nonempty
    · have h1 : infDist y (points V)ᶜ < r ↔ (ball y r \ points V).Nonempty := by
        rw [infDist_lt_iff hne]
        constructor
        · rintro ⟨z, hz, hzr⟩; exact ⟨z, by rwa [mem_ball, dist_comm], hz⟩
        · rintro ⟨z, hz, hzV⟩; exact ⟨z, hzV, by rwa [mem_ball, dist_comm] at hz⟩
      have h2 : V ∉ {V : Window | (univ \ points V).Nonempty}ᶜ := fun h =>
        h (hne.imp fun z hz => ⟨mem_univ _, hz⟩)
      exact ⟨fun h => Or.inl (h1.1 h), fun h => h1.2 (h.resolve_right h2)⟩
    · have h1 : infDist y (points V)ᶜ = 0 := by
        rw [not_nonempty_iff_eq_empty.1 hne, infDist_empty]
      have h2 : V ∈ {V : Window | (univ \ points V).Nonempty}ᶜ := fun ⟨z, hz⟩ => hne ⟨z, hz.2⟩
      exact ⟨fun _ => Or.inr h2, fun _ => by show infDist y (points V)ᶜ < r; rw [h1]; exact hr⟩
  rw [e]
  exact (measurable_hit isOpen_ball).union (measurable_hit isOpen_univ).compl

theorem measurable_wallDist2 {Ω : Type} [MeasurableSpace Ω] {A : Ω → Window} (hA : Measurable A) :
    Measurable fun p : Ω × ℂ => infDist p.2 (points (A p.1))ᶜ := by
  let u : ℂ → Ω → ℝ := fun y x => infDist y (points (A x))ᶜ
  have h0 : ∀ y, Measurable (u y) := fun y => (measurable_wallDist y).comp hA
  have hc : ∀ x, Continuous fun y => u y x := fun x => continuous_infDist_pt _
  have h1 : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable hc h0
  have h2 : (fun p : Ω × ℂ => infDist p.2 (points (A p.1))ᶜ) = Function.uncurry u ∘ Prod.swap := rfl
  rw [h2]
  exact h1.comp measurable_swap

/-! ### Scales -/

def tt (m n : ℕ) : ℝ := (1 / 2) ^ (n + m)

theorem tt_pos (m n : ℕ) : 0 < tt m n := by unfold tt; positivity

theorem two_tt (m n : ℕ) : 2 ^ n * (4 * tt m n) = 4 * (1 / 2) ^ m := by
  unfold tt
  rw [pow_add]
  have : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination 4 * (1 / 2 : ℝ) ^ m * this

theorem tt_le (m n : ℕ) : tt m n ≤ (1 / 2) ^ m := by
  unfold tt
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The disk window. -/
def bW (q : ℂ) (r : ℝ) : Window := ⟨ball q r, isOpen_ball⟩

/-- The event for fixed disks. -/
def Ev (A A₂ : Ω → Window) (q : ℂ) (R : ℝ) (q₁ q₂ : ℂ) (ρ : ℝ) : Set Ω :=
  {x | A x ⊓ bW q (4 * R) = A₂ x ⊓ bW q (4 * R)} ∩
    ({x | (ball q₁ ρ \ points (A₂ x)).Nonempty} ∩ {x | (ball q₂ ρ \ points (A₂ x)).Nonempty})

theorem measurableSet_Ev {A A₂ : Ω → Window} (hA : Measurable A) (hA₂ : Measurable A₂) (q : ℂ)
    (R : ℝ) (q₁ q₂ : ℂ) (ρ : ℝ) : MeasurableSet (Ev A A₂ q R q₁ q₂ ρ) := by
  refine MeasurableSet.inter ?_ ((hA₂ (measurable_hit isOpen_ball)).inter
    (hA₂ (measurable_hit isOpen_ball)))
  set B := bW q (4 * R)
  have e : {x | A x ⊓ B = A₂ x ⊓ B} = ⋂ s : Finset ℕ,
      {x | A x ∈ {V : Window | kSet s ⊆ points (V ⊓ B)} ↔
        A₂ x ∈ {V : Window | kSet s ⊆ points (V ⊓ B)}} := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro h s
      show kSet s ⊆ points (A x ⊓ B) ↔ kSet s ⊆ points (A₂ x ⊓ B)
      rw [show A x ⊓ B = A₂ x ⊓ B from h]
    · intro h
      have key : ∀ V V' : Window, (∀ s, kSet s ⊆ points V → kSet s ⊆ points V') → V ≤ V' :=
        fun V V' hs z hz => by
          obtain ⟨n, hn⟩ := exists_sn (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
          exact hs _ (kSet_sn_subset V n) (oSet_subset_kSet _ (hn rfl))
      exact le_antisymm (key _ _ fun s hs => (h s).1 hs) (key _ _ fun s hs => (h s).2 hs)
  rw [e]
  refine MeasurableSet.iInter fun s => ?_
  have h1 := hA (measurableSet_sub_inf (isCompact_kSet s) B)
  have h2 := hA₂ (measurableSet_sub_inf (isCompact_kSet s) B)
  exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 h1).iff (measurableSet_setOfPred.1 h2))

/-- On the event the wall reaches a definite distance from every point. -/
theorem spread {V : Window} {q₁ q₂ : ℂ} {ρ : ℝ} (hq : 4 * ρ ≤ dist q₁ q₂)
    (h1 : (ball q₁ ρ \ points V).Nonempty) (h2 : (ball q₂ ρ \ points V).Nonempty) (a : ℂ) :
    ∃ b ∈ (points V)ᶜ, ρ ≤ ‖b - a‖ := by
  obtain ⟨b₁, hb₁, hV₁⟩ := h1
  obtain ⟨b₂, hb₂, hV₂⟩ := h2
  by_contra h
  push Not at h
  have h3 := h b₁ hV₁
  have h4 := h b₂ hV₂
  rw [← dist_eq_norm] at h3 h4
  rw [mem_ball] at hb₁ hb₂
  have h5 := dist_triangle4 q₁ b₁ b₂ q₂
  have h6 := dist_triangle b₁ a b₂
  rw [dist_comm q₁ b₁] at h5
  rw [dist_comm a b₂] at h6
  linarith

/-! ### The normalized field on the layer -/

theorem dd_pos (m n : ℕ) : 0 < tt m n / 16 := by have := tt_pos m n; positivity

open Classical in
/-- The field at scale `n`. -/
def FF (A₂ : Ω → Window) (T : Ω → Fld ⊤) (q : ℂ) (R : ℝ) (m : ℕ) (σ : ℕ → ℝ) (n : ℕ)
    (p : Ω × ℂ) : ℝ :=
  if tt m n / 2 ≤ infDist p.2 (points (A₂ p.1))ᶜ ∧ infDist p.2 (points (A₂ p.1))ᶜ ≤ 3 * tt m n then
    (σ n)⁻¹ * N26_2.bumpField (U := ⊤) (closedBall q (2 * R)) (dd_pos m n) (subset_univ _) (T p.1) p.2
  else 0

theorem measurable_FF {A₂ : Ω → Window} (hA₂ : Measurable A₂) {T : Ω → Fld ⊤} (hT : Measurable T)
    (q : ℂ) (R : ℝ) (m : ℕ) (σ : ℕ → ℝ) (n : ℕ) : Measurable (FF A₂ T q R m σ n) := by
  classical
  have h1 := measurable_wallDist2 hA₂
  refine Measurable.ite ((measurableSet_le measurable_const h1).inter
    (measurableSet_le h1 measurable_const)) ?_ measurable_const
  exact (N26_2.measurable_bumpField (isCompact_closedBall _ _) (dd_pos m n) (subset_univ _)
    hT).const_mul _

theorem bump_nb {q : ℂ} {R : ℝ} {m n : ℕ} (T : Fld ⊤) {y : ℂ} (hy : y ∈ closedBall q (2 * R)) :
    N26_2.bumpField (U := ⊤) (closedBall q (2 * R)) (dd_pos m n) (subset_univ _) T y =
      T (nb y (tt_pos m n)) := by
  unfold N26_2.bumpField nb
  rw [dite_eq_left hy, map_smul, smul_eq_mul, div_eq_inv_mul]

theorem exp_split (a b c : ℝ) : Real.exp |c * (a - b)| ≤
    Real.exp |2 * c * a| + Real.exp |2 * c * b| := by
  have h1 : |c * (a - b)| ≤ |c * a| + |c * b| := by rw [mul_sub]; exact abs_sub _ _
  have h2 : ∀ u, |2 * c * u| = 2 * |c * u| := fun u => by
    rw [mul_assoc, abs_mul, abs_two]
  rw [h2, h2]
  rcases le_total |c * a| |c * b| with h | h
  · refine (Real.exp_le_exp.2 (show |c * (a - b)| ≤ 2 * |c * b| by linarith)).trans ?_
    linarith [Real.exp_pos (2 * |c * a|)]
  · refine (Real.exp_le_exp.2 (show |c * (a - b)| ≤ 2 * |c * a| by linarith)).trans ?_
    linarith [Real.exp_pos (2 * |c * b|)]

/-- **The integrals on the dyadic scales.** -/
theorem scale_bound : ∃ C θ b : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ {Ω : Type} {G G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (_ : G ≤ mΩ) (_ : G₂ ≤ mΩ) {A A₂ : Ω → Window} (_ : Measurable A)
      (_ : Measurable A₂) (_ : ∀ B, MeasurableSet B → Known P G (A ⁻¹' B))
      (_ : ∀ B, MeasurableSet B → Known P G₂ (A₂ ⁻¹' B)) {X X₂ T : Ω → Fld ⊤}
      (_ : ∀ ψ : TestC, CG P G (fun x => X x ψ) fun x => greenCov (points (A x)) ψ ψ)
      (_ : ∀ ψ : TestC, CG P G₂ (fun x => X₂ x ψ) fun x => greenCov (points (A₂ x)) ψ ψ)
      (_ : Measurable T) (_ : ∀ᵐ x ∂P, ∀ ψ : TestC, T x ψ = X₂ x ψ - X x ψ)
      (_ : ∀ᵐ x ∂P, ∀ n, kSet (ix n).1 ⊆ points (A x) → T x (lapT n) = 0)
      (_ : ∀ᵐ x ∂P, ZBAdmissible (A₂ x) ∧ A x ≤ A₂ x ∧ IsConnected (points (A₂ x))ᶜ)
      (q : ℂ) (R : ℝ) (q₁ q₂ : ℂ) (ρ : ℝ) (_ : 4 * ρ ≤ dist q₁ q₂) (m : ℕ)
      (_ : 4 * (1 / 2 : ℝ) ^ m ≤ ρ) (_ : 7 * (1 / 2 : ℝ) ^ m ≤ 2 * R),
      ∀ᵐ x ∂P, x ∈ Ev A A₂ q R q₁ q₂ ρ → ∀ᶠ n : ℕ in atTop,
        ∫⁻ y in closedBall q (2 * R),
          ENNReal.ofReal (Real.exp |FF A₂ T q R m (fun n => √(4 * (C * θ ^ n))) n (x, y)|) <
            ENNReal.ofReal (Real.exp ((0 + 1) * n + b)) := by
  obtain ⟨C, θ, hC, hθ, hθ1, hgood⟩ := good_point
  refine ⟨C, θ, Real.log (1 + 4 * Real.exp 2), hC, hθ, hθ1, ?_⟩
  intro Ω G G₂ mΩ P _ hG hG₂ A A₂ hA hA₂ hAk hA₂k X X₂ T hX hX₂ hT hTX hT0 hgeo q R q₁ q₂ ρ hq m hm1 hm2
  have hEv := measurableSet_Ev hA hA₂ q R q₁ q₂ ρ
  rw [← ae_restrict_iff' hEv]
  refine N26_2.ae_eventually_lintegral_lt (P := P.restrict (Ev A A₂ q R q₁ q₂ ρ))
    (F := FF A₂ T q R m fun n => √(4 * (C * θ ^ n)))
    (measurable_FF hA₂ hT q R m _) (S := fun _ => closedBall q (2 * R))
    (isCompact_closedBall _ _).measure_lt_top.ne (fun _ => le_rfl) fun n y hy => ?_
  -- one scale, one point
  set s := 4 * (C * θ ^ n) with hs
  have hs0 : 0 < s := by positivity
  set c := (√s)⁻¹ with hc
  have hcs : (2 * c) ^ 2 * s / 2 = 2 := by
    have : c ^ 2 * s = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt hs0.le, inv_mul_cancel₀ hs0.ne']
    linear_combination 2 * this
  set t := tt m n with ht'
  have ht : 0 < t := tt_pos m n
  obtain ⟨Y, hYm, hY1, hY⟩ := one_side (P := P) hG hAk hX (nb y ht) (bW q (4 * R)) (C * θ ^ n) s (2 * c)
  obtain ⟨Y₂, hY₂m, hY₂1, hY₂⟩ :=
    one_side (P := P) hG₂ hA₂k hX₂ (nb y ht) (bW q (4 * R)) (C * θ ^ n) s (2 * c)
  rw [hcs] at hY1 hY₂1
  have hball : ball y (3 * t + 2 ^ n * (4 * t)) ⊆ points (bW q (4 * R)) := by
    refine ball_subset_ball' ?_
    have h1 := two_tt m n
    have h2 := tt_le m n
    rw [mem_closedBall] at hy
    rw [h1]; linarith
  have hpt : ∀ᵐ x ∂P.restrict (Ev A A₂ q R q₁ q₂ ρ),
      ENNReal.ofReal (Real.exp |FF A₂ T q R m (fun n => √(4 * (C * θ ^ n))) n (x, y)|) ≤
        1 + (Y₂ x + Y x) := by
    filter_upwards [ae_restrict_mem hEv, ae_restrict_of_ae hY, ae_restrict_of_ae hY₂,
      ae_restrict_of_ae hTX, ae_restrict_of_ae hT0, ae_restrict_of_ae hgeo] with x hx h1 h2 h3 h4 h5
    unfold FF
    split_ifs with hl
    swap
    · rw [abs_zero, Real.exp_zero, ENNReal.ofReal_one]; exact le_self_add
    obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := hgood (A x) (A₂ x) (bW q (4 * R)) y t ρ ht n h5.1 h5.2.1
      hx.1 h5.2.2 hl.1 hl.2 (spread hq hx.2.1 hx.2.2) (by rw [two_tt]; exact hm1) hball
    have e1 : T x (nb y ht) = X₂ x (rem (nb y ht) k) - X x (rem (nb y ht) k) := by
      rw [← h3]
      have : T x (rem (nb y ht) k) = T x (nb y ht) - T x (lapT k) := map_sub _ _ _
      rw [this, h4 k hk3, sub_zero]
    rw [bump_nb (T x) hy, e1]
    refine le_trans ?_ le_add_self
    refine (ENNReal.ofReal_le_ofReal (exp_split _ _ c)).trans ?_
    rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact add_le_add (h2 k hk2 hk5) (h1 k hk1 hk4)
  have h6 : ∫⁻ x in Ev A A₂ q R q₁ q₂ ρ, (1 + (Y₂ x + Y x)) ∂P ≤ 1 + (2 * ENNReal.ofReal (Real.exp 2) +
      2 * ENNReal.ofReal (Real.exp 2)) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_add_left' hY₂m, lintegral_const, measure_univ,
      one_mul]
    exact add_le_add le_rfl (add_le_add hY₂1 hY1)
  refine (lintegral_mono_ae hpt).trans (h6.trans (le_of_eq ?_))
  have hpos : 0 < 1 + 4 * Real.exp 2 := by positivity
  rw [zero_mul, zero_add, Real.exp_log hpos, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ← add_mul]
  norm_num

end IGBlueprint.Lib.N25_4Fin
