import IGBlueprint.Lib.N79_1RulCryMom

/-!
# `CarryStep`: the exponential integrals on dyadic scales

`Evt`: the two windows have the same component `V` in the disk of radius `4R` about `q`, and small circles about its frontier points leave
both windows. `scale_bound`: on this event the exponential integral over `|F n|` is at most `e^{n+b}` for all large `n`, where `F n` is the bump
field of the difference of the two means at scale `2^{-(n+m)}`, divided by the bound of the standard deviations and restricted to the layer
at that distance from the complement of `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Cry

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_4Fin
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N25_1Fin N25_3Fin N22_1Fin N2_3
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos)

variable {U : Window}

/-- The event for a fixed disk, a fixed point of the component, and a fixed size. -/
def Evt {Ω : Type} (A₁ A₂ : Ω → Window) (q : ℂ) (R : ℝ) (q₀ : ℂ) (ρ : ℝ) : Set Ω :=
  {x | cmp q (4 * R) q₀ (A₁ x) = cmp q (4 * R) q₀ (A₂ x)} ∩
    (A₁ ⁻¹' Cir q (4 * R) (3 * R) q₀ ρ ∩ A₂ ⁻¹' Cir q (4 * R) (3 * R) q₀ ρ)

theorem measurableSet_Evt {Ω : Type} [MeasurableSpace Ω] {A₁ A₂ : Ω → Window} (h₁ : Measurable A₁) (h₂ : Measurable A₂) (q : ℂ) (R : ℝ)
    (q₀ : ℂ) (ρ : ℝ) : MeasurableSet (Evt A₁ A₂ q R q₀ ρ) :=
  (measurableSet_eq ((measurable_cmp q (4 * R) q₀).comp h₁) ((measurable_cmp q (4 * R) q₀).comp h₂)).inter
    ((h₁ (measurableSet_Cir _ _ _ _ _)).inter (h₂ (measurableSet_Cir _ _ _ _ _)))

open Classical in
/-- The field at scale `n`, on the layer of the window `V`. -/
def Fs {Ω : Type} (V : Ω → Window) (T : Ω → Fld U) (q : ℂ) (R : ℝ) (m : ℕ) (σ : ℕ → ℝ) (n : ℕ) (p : Ω × ℂ) : ℝ :=
  if tt m n / 2 ≤ infDist p.2 (points (V p.1))ᶜ ∧ infDist p.2 (points (V p.1))ᶜ ≤ 3 * tt m n then
    (σ n)⁻¹ * N26_2.bumpField (Qs U q (2 * R) (tt m n)) (dd_pos m n) (Qs_sub U q (2 * R) (tt_pos m n)) (T p.1) p.2
  else 0

theorem measurable_Fs {Ω : Type} [MeasurableSpace Ω] {V : Ω → Window} (hV : Measurable V) {T : Ω → Fld U} (hT : Measurable T) (q : ℂ) (R : ℝ)
    (m : ℕ) (σ : ℕ → ℝ) (n : ℕ) : Measurable (Fs V T q R m σ n) := by
  classical
  have h1 := measurable_wallDist2 hV
  refine Measurable.ite ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)) ?_ measurable_const
  exact (N26_2.measurable_bumpField (isCompact_Qs _ _ _ _) (dd_pos m n) (Qs_sub U q (2 * R) (tt_pos m n)) hT).const_mul _

theorem layer_Qs {V : Window} (hVU : V ≤ U) {q y : ℂ} {R t : ℝ} (hy : y ∈ closedBall q R) (h : t / 2 ≤ infDist y (points V)ᶜ) :
    y ∈ Qs U q R t :=
  ⟨hy, fun _ hu => h.trans (infDist_le_dist_of_mem fun hv => hu (hVU hv))⟩

theorem nb_in {V : Window} {y : ℂ} {t : ℝ} (ht : 0 < t) (h : t / 2 ≤ infDist y (points V)ᶜ) : tsupport (nb y ht : ℂ → ℝ) ⊆ points V := by
  refine (closure_minimal (fun x hx => (nb_supp y ht hx).le) isClosed_closedBall : tsupport (nb y ht : ℂ → ℝ) ⊆ closedBall y (t / 16)).trans
    fun x hx => ?_
  by_contra hn
  have h1 := infDist_le_dist_of_mem (x := y) (show x ∈ (points V)ᶜ from hn)
  rw [mem_closedBall, dist_comm] at hx
  linarith

/-- **The integrals on the dyadic scales.** -/
theorem scale_bound : ∃ C θ b : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ {Ω : Type} {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (_ : G₁ ≤ mΩ) (_ : G₂ ≤ mΩ)
      {U : Window} {A₁ A₂ : Ω → Window} (_ : Measurable A₁) (_ : Measurable A₂) (_ : ∀ B, MeasurableSet B → Known P G₁ (A₁ ⁻¹' B))
      (_ : ∀ B, MeasurableSet B → Known P G₂ (A₂ ⁻¹' B)) {X₁ X₂ T : Ω → Fld U}
      (_ : ∀ ψ : Test U, CG P G₁ (fun x => X₁ x ψ) fun x => greenCov (points (A₁ x)) ψ ψ)
      (_ : ∀ ψ : Test U, CG P G₂ (fun x => X₂ x ψ) fun x => greenCov (points (A₂ x)) ψ ψ)
      (_ : Measurable T) (_ : ∀ᵐ x ∂P, ∀ ψ : Test U, T x ψ = X₂ x ψ - X₁ x ψ)
      (_ : ∀ᵐ x ∂P, ∀ n, kSet (ix n).1 ⊆ points (A₁ x) → kSet (ix n).1 ⊆ points (A₂ x) → T x (tst U (lapT n)) = 0)
      (_ : ∀ᵐ x ∂P, A₁ x ≤ U ∧ ZBAdmissible (A₁ x) ∧ ZBAdmissible (A₂ x)) (q : ℂ) (R : ℝ) (q₀ : ℂ) (ρ : ℝ) (m : ℕ)
      (_ : 4 * (1 / 2 : ℝ) ^ m ≤ ρ) (_ : 7 * (1 / 2 : ℝ) ^ m ≤ 2 * R),
      ∀ᵐ x ∂P, x ∈ Evt A₁ A₂ q R q₀ ρ → ∀ᶠ n : ℕ in atTop, ∫⁻ y in closedBall q (2 * R),
          ENNReal.ofReal (Real.exp |Fs (fun x => cmp q (4 * R) q₀ (A₁ x)) T q R m (fun n => √(4 * (C * θ ^ n))) n (x, y)|) <
            ENNReal.ofReal (Real.exp ((0 + 1) * n + b)) := by
  obtain ⟨C, θ, hC, hθ, hθ1, hgood⟩ := good_piece
  refine ⟨C, θ, Real.log (1 + 4 * Real.exp 2), hC, hθ, hθ1, ?_⟩
  intro Ω G₁ G₂ mΩ P _ hG₁ hG₂ U A₁ A₂ hA₁ hA₂ hk₁ hk₂ X₁ X₂ T hX₁ hX₂ hT hTX hT0 hgeo q R q₀ ρ m hm1 hm2
  have hEv := measurableSet_Evt hA₁ hA₂ q R q₀ ρ
  have hcm := measurable_cmp q (4 * R) q₀
  rw [← ae_restrict_iff' hEv]
  refine N26_2.ae_eventually_lintegral_lt (P := P.restrict (Evt A₁ A₂ q R q₀ ρ))
    (F := Fs (fun x => cmp q (4 * R) q₀ (A₁ x)) T q R m fun n => √(4 * (C * θ ^ n)))
    (measurable_Fs (hcm.comp hA₁) hT q R m _) (S := fun _ => closedBall q (2 * R))
    (isCompact_closedBall _ _).measure_lt_top.ne (fun _ => le_rfl) fun n y hy => ?_
  -- one scale, one point
  set s := 4 * (C * θ ^ n) with hs
  have hs0 : 0 < s := by positivity
  set c := (√s)⁻¹ with hc
  have hcs : (2 * c) ^ 2 * s / 2 = 2 := by
    have : c ^ 2 * s = 1 := by rw [hc, inv_pow, Real.sq_sqrt hs0.le, inv_mul_cancel₀ hs0.ne']
    linear_combination 2 * this
  set t := tt m n with ht'
  have ht : 0 < t := tt_pos m n
  let S : ℕ → Set Window := fun k => cmp q (4 * R) q₀ ⁻¹' Rs (nb y ht) ⊤ (C * θ ^ n) k
  have hS : ∀ k, MeasurableSet (S k) := fun k => hcm (measurableSet_Rs _ _ _ _)
  have hSd : ∀ k W, cmp q (4 * R) q₀ W ∈ disjointed (Rs (nb y ht) ⊤ (C * θ ^ n)) k → W ∈ disjointed S k := fun k W h => by
    rw [mem_disjointed_iff] at h ⊢; exact h
  have hv : ∀ k, Measurable fun W : Window => greenCov (points W) (tst U (rem (nb y ht) k)) (tst U (rem (nb y ht) k)) := fun k => measurable_gc _
  obtain ⟨Y, hYm, hY1, hY⟩ := one_side_of (P := P) hG₁ hk₁ hv (fun k => hX₁ (tst U (rem (nb y ht) k))) hS s (2 * c)
  obtain ⟨Y₂, hY₂m, hY₂1, hY₂⟩ := one_side_of (P := P) hG₂ hk₂ hv (fun k => hX₂ (tst U (rem (nb y ht) k))) hS s (2 * c)
  rw [hcs] at hY1 hY₂1
  have h1 := two_tt m n
  have h2 := tt_le m n
  have hR0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hball : ball y (3 * t + 2 ^ n * (4 * t)) ⊆ ball q (4 * R) := by
    refine ball_subset_ball' ?_
    rw [mem_closedBall] at hy
    rw [h1]; linarith
  have hball' : closedBall y (3 * t) ⊆ ball q (3 * R) := fun w hw => by
    rw [mem_closedBall] at hy hw
    rw [mem_ball]; linarith [dist_triangle w y q]
  have hpt : ∀ᵐ x ∂P.restrict (Evt A₁ A₂ q R q₀ ρ),
      ENNReal.ofReal (Real.exp |Fs (fun x => cmp q (4 * R) q₀ (A₁ x)) T q R m (fun n => √(4 * (C * θ ^ n))) n (x, y)|) ≤ 1 + (Y₂ x + Y x) := by
    filter_upwards [ae_restrict_mem hEv, ae_restrict_of_ae hY, ae_restrict_of_ae hY₂,
      ae_restrict_of_ae hTX, ae_restrict_of_ae hT0, ae_restrict_of_ae hgeo] with x hx h1 h2 h3 h4 h5
    unfold Fs
    split_ifs with hl
    swap
    · rw [abs_zero, Real.exp_zero, ENNReal.ofReal_one]; exact le_self_add
    have hcU : cmp q (4 * R) q₀ (A₁ x) ≤ U := cmp_le.trans h5.1
    have hx1 : cmp q (4 * R) q₀ (A₁ x) = cmp q (4 * R) q₀ (A₂ x) := hx.1
    obtain ⟨k, hk1, hk3, hk4, hk5⟩ := hgood (A₁ x) (A₂ x) q q₀ (4 * R) (3 * R) ρ y t ht n h5.2.1 h5.2.2
      hx1 hx.2.1 hx.2.2 hl.1 hl.2 (by rw [two_tt]; exact hm1) hball hball'
    have c1 := tst_coe ((nb_in ht hl.1).trans hcU)
    have c2 := tst_coe ((lapT_supp hk3).trans hcU)
    have c3 : tsupport (rem (nb y ht) k : ℂ → ℝ) ⊆ points U := by
      refine (tsupport_sub _ _).trans (union_subset ((nb_in ht hl.1).trans hcU) ((lapT_supp hk3).trans hcU))
    have c4 := tst_coe c3
    have e0 : tst U (rem (nb y ht) k) = tst U (nb y ht) - tst U (lapT k) := by
      refine DFunLike.ext _ _ fun w => ?_
      show tst U (rem (nb y ht) k) w = tst U (nb y ht) w - tst U (lapT k) w
      rw [c4, c1, c2]; rfl
    have e1 : T x (tst U (nb y ht)) = X₂ x (tst U (rem (nb y ht) k)) - X₁ x (tst U (rem (nb y ht) k)) := by
      rw [← h3, e0, map_sub, h4 k (hk3.trans cmp_le) (hk3.trans (by rw [hx1]; exact cmp_le)), sub_zero]
    rw [bump_tst ht (dd_pos m n) (T x) (layer_Qs hcU hy hl.1), e1]
    refine le_trans ?_ le_add_self
    refine (ENNReal.ofReal_le_ofReal (exp_split _ _ c)).trans ?_
    rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact add_le_add (h2 k (hSd k _ (hx1 ▸ hk1)) (by rw [c4]; exact hk5)) (h1 k (hSd k _ hk1) (by rw [c4]; exact hk4))
  have h6 : ∫⁻ x in Evt A₁ A₂ q R q₀ ρ, (1 + (Y₂ x + Y x)) ∂P ≤ 1 + (2 * ENNReal.ofReal (Real.exp 2) + 2 * ENNReal.ofReal (Real.exp 2)) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_add_left' hY₂m, lintegral_const, measure_univ, one_mul]
    exact add_le_add le_rfl (add_le_add hY₂1 hY1)
  refine (lintegral_mono_ae hpt).trans (h6.trans (le_of_eq ?_))
  have hpos : 0 < 1 + 4 * Real.exp 2 := by positivity
  rw [zero_mul, zero_add, Real.exp_log hpos, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ← add_mul]
  norm_num

end IGBlueprint.Lib.N79_1Rul.Cry
