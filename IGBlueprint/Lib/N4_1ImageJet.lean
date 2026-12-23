import IGBlueprint.Lib.N4_1TransportRect
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Node 4.1, the law of the image: extending a moving real chart

`Jet T U M g d h j v` says that the family `g t x` has, at the points `(t, x)` of the open set `U`
with `t ∈ [0, T]`, the space derivatives `d`, `h`, `j`, the time derivative `v`, continuous data
and the bound `M`.

`exists_ext`: a jet on the moving interval `L t < x < R t` is, away from the ends, the restriction
of a jet on the whole line, with a bound that depends only on the bounds of the data and on the
distance `ε` from the ends.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N4_1Image

structure Jet (T : ℝ) (U : Set (ℝ × ℝ)) (M : ℝ) (g d h j v : ℝ → ℝ → ℝ) : Prop where
  dx : ∀ t ∈ Icc 0 T, ∀ x, (t, x) ∈ U → HasDerivAt (g t) (d t x) x
  dxx : ∀ t ∈ Icc 0 T, ∀ x, (t, x) ∈ U → HasDerivAt (d t) (h t x) x
  dxxx : ∀ t ∈ Icc 0 T, ∀ x, (t, x) ∈ U → HasDerivAt (h t) (j t x) x
  dt : ∀ t ∈ Ioo 0 T, ∀ x, (t, x) ∈ U → HasDerivAt (fun u => g u x) (v t x) t
  cg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 T ×ˢ univ ∩ U)
  cd : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (Icc 0 T ×ˢ univ ∩ U)
  ch : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 T ×ˢ univ ∩ U)
  cv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc 0 T ×ˢ univ ∩ U)
  bd : ∀ t ∈ Icc 0 T, ∀ x, (t, x) ∈ U →
    |g t x| ≤ M ∧ |d t x| ≤ M ∧ |h t x| ≤ M ∧ |j t x| ≤ M ∧ |v t x| ≤ M

theorem Jet.mul {T M M' : ℝ} {U : Set (ℝ × ℝ)} {g d h j v g' d' h' j' v' : ℝ → ℝ → ℝ}
    (H : Jet T U M g d h j v) (H' : Jet T U M' g' d' h' j' v') (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    Jet T U (8 * (M * M')) (fun t x => g t x * g' t x)
      (fun t x => d t x * g' t x + g t x * d' t x)
      (fun t x => h t x * g' t x + 2 * (d t x * d' t x) + g t x * h' t x)
      (fun t x => j t x * g' t x + 3 * (h t x * d' t x) + 3 * (d t x * h' t x) + g t x * j' t x)
      (fun t x => v t x * g' t x + g t x * v' t x) := by
  refine ⟨fun t ht x hx => (H.dx t ht x hx).mul (H'.dx t ht x hx), fun t ht x hx => ?_,
    fun t ht x hx => ?_, fun t ht x hx => (H.dt t ht x hx).mul (H'.dt t ht x hx),
    H.cg.mul H'.cg, (H.cd.mul H'.cg).add (H.cg.mul H'.cd),
    ((H.ch.mul H'.cg).add ((H.cd.mul H'.cd).const_mul 2)).add (H.cg.mul H'.ch),
    (H.cv.mul H'.cg).add (H.cg.mul H'.cv), fun t ht x hx => ?_⟩
  · refine (((H.dxx t ht x hx).mul (H'.dx t ht x hx)).add
      ((H.dx t ht x hx).mul (H'.dxx t ht x hx))).congr_deriv ?_
    ring
  · refine ((((H.dxxx t ht x hx).mul (H'.dx t ht x hx)).add
      (((H.dxx t ht x hx).mul (H'.dxx t ht x hx)).const_mul 2)).add
      ((H.dx t ht x hx).mul (H'.dxxx t ht x hx))).congr_deriv ?_
    ring
  · obtain ⟨a1, a2, a3, a4, a5⟩ := H.bd t ht x hx
    obtain ⟨b1, b2, b3, b4, b5⟩ := H'.bd t ht x hx
    have hp : 0 ≤ M * M' := mul_nonneg hM hM'
    have key : ∀ {a b : ℝ}, |a| ≤ M → |b| ≤ M' → |a * b| ≤ M * M' := fun ha hb => by
      rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM
    have k11 := abs_le.1 (key a1 b1)
    have k12 := abs_le.1 (key a1 b2)
    have k13 := abs_le.1 (key a1 b3)
    have k14 := abs_le.1 (key a1 b4)
    have k15 := abs_le.1 (key a1 b5)
    have k21 := abs_le.1 (key a2 b1)
    have k22 := abs_le.1 (key a2 b2)
    have k23 := abs_le.1 (key a2 b3)
    have k31 := abs_le.1 (key a3 b1)
    have k32 := abs_le.1 (key a3 b2)
    have k41 := abs_le.1 (key a4 b1)
    have k51 := abs_le.1 (key a5 b1)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [k11.1, k11.2,
      k12.1, k12.2, k13.1, k13.2, k14.1, k14.2, k15.1, k15.2, k21.1, k21.2, k22.1, k22.2, k23.1,
      k23.2, k31.1, k31.2, k32.1, k32.2, k41.1, k41.2, k51.1, k51.2]

/-- A smooth step with bounded derivatives. -/
theorem exists_step {ε : ℝ} (hε : 0 < ε) : ∃ (χ₀ χ₁ χ₂ χ₃ : ℝ → ℝ) (C : ℝ), 1 ≤ C ∧
    (∀ y, HasDerivAt χ₀ (χ₁ y) y) ∧ (∀ y, HasDerivAt χ₁ (χ₂ y) y) ∧
    (∀ y, HasDerivAt χ₂ (χ₃ y) y) ∧
    (∀ y, |χ₀ y| ≤ C ∧ |χ₁ y| ≤ C ∧ |χ₂ y| ≤ C ∧ |χ₃ y| ≤ C) ∧
    (∀ y ≤ ε / 2, χ₀ y = 0 ∧ χ₁ y = 0 ∧ χ₂ y = 0 ∧ χ₃ y = 0) ∧
    ∀ y, ε ≤ y → χ₀ y = 1 ∧ χ₁ y = 0 ∧ χ₂ y = 0 ∧ χ₃ y = 0 := by
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (2 / ε * y - 1) with hχ
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hD : ∀ (n : ℕ) (y : ℝ), HasDerivAt (iteratedDeriv n χ) (iteratedDeriv (n + 1) χ y) y := by
    intro n y
    rw [iteratedDeriv_succ]
    exact ((hs.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top n)) y).hasDerivAt
  have hc : ∀ n, Continuous (iteratedDeriv n χ) := fun n =>
    hs.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have h0 : ∀ y ≤ ε / 2, χ y = 0 := fun y hy => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 2 / ε * y ≤ 2 / ε * (ε / 2) := mul_le_mul_of_nonneg_left hy (by positivity)
    have e : 2 / ε * (ε / 2) = 1 := by field_simp
    linarith
  have h1 : ∀ y, ε ≤ y → χ y = 1 := fun y hy => by
    refine Real.smoothTransition.one_of_one_le ?_
    have : 2 / ε * ε ≤ 2 / ε * y := mul_le_mul_of_nonneg_left hy (by positivity)
    have e : 2 / ε * ε = 2 := by field_simp
    linarith
  -- the derivatives vanish on open sets where the step is constant, hence on their closures
  have hz : ∀ n, 1 ≤ n → (∀ y < ε / 2, iteratedDeriv n χ y = 0) ∧
      ∀ y > ε, iteratedDeriv n χ y = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [iteratedDeriv_one]
        have : χ =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hy] with z hz using h0 z hz.le
        rw [this.deriv_eq, deriv_const]
      · rw [iteratedDeriv_one]
        have : χ =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds hy] with z hz using h1 z hz.le
        rw [this.deriv_eq, deriv_const]
    | succ n hn ih =>
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [iteratedDeriv_succ]
        have : iteratedDeriv n χ =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hy] with z hz using ih.1 z hz
        rw [this.deriv_eq, deriv_const]
      · rw [iteratedDeriv_succ]
        have : iteratedDeriv n χ =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds hy] with z hz using ih.2 z hz
        rw [this.deriv_eq, deriv_const]
  have hzl : ∀ n, 1 ≤ n → ∀ y ≤ ε / 2, iteratedDeriv n χ y = 0 := fun n hn y hy => by
    have hcl : IsClosed {z | iteratedDeriv n χ z = 0} := isClosed_eq (hc n) continuous_const
    have : Iic (ε / 2) ⊆ {z | iteratedDeriv n χ z = 0} := by
      rw [← closure_Iio]
      exact closure_minimal (fun z hz' => (hz n hn).1 z hz') hcl
    exact this hy
  have hzr : ∀ n, 1 ≤ n → ∀ y, ε ≤ y → iteratedDeriv n χ y = 0 := fun n hn y hy => by
    have hcl : IsClosed {z | iteratedDeriv n χ z = 0} := isClosed_eq (hc n) continuous_const
    have : Ici ε ⊆ {z | iteratedDeriv n χ z = 0} := by
      rw [← closure_Ioi]
      exact closure_minimal (fun z hz' => (hz n hn).2 z hz') hcl
    exact this hy
  have hb : ∀ n, 1 ≤ n → ∃ C, ∀ y, |iteratedDeriv n χ y| ≤ C := by
    intro n hn
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := ε / 2) (b := ε)).exists_bound_of_continuousOn
      (hc n).continuousOn
    refine ⟨max C 0, fun y => ?_⟩
    rcases le_total y (ε / 2) with hy | hy
    · rw [hzl n hn y hy, abs_zero]; exact le_max_right _ _
    rcases le_total ε y with hy' | hy'
    · rw [hzr n hn y hy', abs_zero]; exact le_max_right _ _
    · exact (hC y ⟨hy, hy'⟩).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁⟩ := hb 1 le_rfl
  obtain ⟨C₂, hC₂⟩ := hb 2 (by norm_num)
  obtain ⟨C₃, hC₃⟩ := hb 3 (by norm_num)
  refine ⟨χ, iteratedDeriv 1 χ, iteratedDeriv 2 χ, iteratedDeriv 3 χ,
    max 1 (max C₁ (max C₂ C₃)), le_max_left _ _, fun y => ?_, hD 1, hD 2, fun y => ⟨?_, ?_, ?_, ?_⟩,
    fun y hy => ⟨h0 y hy, hzl 1 le_rfl y hy, hzl 2 (by norm_num) y hy, hzl 3 (by norm_num) y hy⟩,
    fun y hy => ⟨h1 y hy, hzr 1 le_rfl y hy, hzr 2 (by norm_num) y hy, hzr 3 (by norm_num) y hy⟩⟩
  · have := hD 0 y
    rwa [iteratedDeriv_zero] at this
  · have a1 := Real.smoothTransition.le_one (2 / ε * y - 1)
    have a2 := Real.smoothTransition.nonneg (2 / ε * y - 1)
    exact (abs_le.2 ⟨by linarith, a1⟩).trans (le_max_left _ _)
  · exact (hC₁ y).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC₂ y).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hC₃ y).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- The step carried by a moving point. -/
theorem jet_step {χ₀ χ₁ χ₂ χ₃ : ℝ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h0 : ∀ y, HasDerivAt χ₀ (χ₁ y) y) (h1 : ∀ y, HasDerivAt χ₁ (χ₂ y) y)
    (h2 : ∀ y, HasDerivAt χ₂ (χ₃ y) y)
    (hb : ∀ y, |χ₀ y| ≤ C ∧ |χ₁ y| ≤ C ∧ |χ₂ y| ≤ C ∧ |χ₃ y| ≤ C)
    {T K : ℝ} (hK : 1 ≤ K) {c : ℝ} (hc : |c| = 1) {l l' : ℝ → ℝ} (hl : Continuous l)
    (hl' : ContinuousOn l' (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt l (l' t) t)
    (hb' : ∀ t ∈ Icc 0 T, |l' t| ≤ K) (U : Set (ℝ × ℝ)) :
    Jet T U (C * K) (fun t x => χ₀ (c * x - l t)) (fun t x => χ₁ (c * x - l t) * c)
      (fun t x => χ₂ (c * x - l t) * c * c) (fun t x => χ₃ (c * x - l t) * c * c * c)
      (fun t x => χ₁ (c * x - l t) * (-l' t)) := by
  have hi : ∀ (t x : ℝ), HasDerivAt (fun x => c * x - l t) c x := fun t x => by
    exact (((hasDerivAt_id' x).const_mul c).sub_const (l t)).congr_deriv (mul_one c)
  have hc0 : Continuous χ₀ := continuous_iff_continuousAt.2 fun y => (h0 y).continuousAt
  have hc1 : Continuous χ₁ := continuous_iff_continuousAt.2 fun y => (h1 y).continuousAt
  have hc2 : Continuous χ₂ := continuous_iff_continuousAt.2 fun y => (h2 y).continuousAt
  have hp : Continuous fun p : ℝ × ℝ => c * p.2 - l p.1 := by fun_prop
  have hCK : C ≤ C * K := le_mul_of_one_le_right (by linarith) hK
  refine ⟨fun t _ x _ => (h0 _).comp x (hi t x), fun t _ x _ => ((h1 _).comp x (hi t x)).mul_const c,
    fun t _ x _ => (((h2 _).comp x (hi t x)).mul_const c).mul_const c, fun t ht x _ => ?_,
    (hc0.comp hp).continuousOn, ((hc1.comp hp).mul continuous_const).continuousOn,
    (((hc2.comp hp).mul continuous_const).mul continuous_const).continuousOn, ?_, fun t ht x _ => ?_⟩
  · exact (h0 _).comp t ((hd t ht).const_sub (c * x))
  · exact (hc1.comp hp).continuousOn.mul
      ((hl'.comp continuous_fst.continuousOn fun p hp => hp.1.1).neg)
  · obtain ⟨b0, b1, b2, b3⟩ := hb (c * x - l t)
    refine ⟨b0.trans hCK, ?_, ?_, ?_, ?_⟩
    · rw [abs_mul, hc, mul_one]; exact b1.trans hCK
    · rw [abs_mul, abs_mul, hc, mul_one, mul_one]; exact b2.trans hCK
    · rw [abs_mul, abs_mul, abs_mul, hc, mul_one, mul_one, mul_one]; exact b3.trans hCK
    · rw [abs_mul, abs_neg]
      exact mul_le_mul b1 (hb' t ht) (abs_nonneg _) (by linarith)

/-- Glue a jet with the zero jet. -/
theorem Jet.glue {T M : ℝ} {U V : Set (ℝ × ℝ)} {g d h j v : ℝ → ℝ → ℝ} (H : Jet T U M g d h j v)
    (hM : 0 ≤ M) (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ p, p ∈ U ∨ p ∈ V)
    (hz : ∀ t x, (t, x) ∈ U → (t, x) ∈ V →
      g t x = 0 ∧ d t x = 0 ∧ h t x = 0 ∧ j t x = 0 ∧ v t x = 0) :
    open scoped Classical in
    Jet T univ M (fun t x => if (t, x) ∈ U then g t x else 0)
      (fun t x => if (t, x) ∈ U then d t x else 0) (fun t x => if (t, x) ∈ U then h t x else 0)
      (fun t x => if (t, x) ∈ U then j t x else 0)
      (fun t x => if (t, x) ∈ U then v t x else 0) := by
  classical
  have hcx : ∀ t : ℝ, Continuous fun x : ℝ => (t, x) := fun t => by fun_prop
  have hct : ∀ x : ℝ, Continuous fun t : ℝ => (t, x) := fun x => by fun_prop
  -- one space derivative
  have space : ∀ {a b : ℝ → ℝ → ℝ},
      (∀ t ∈ Icc 0 T, ∀ x, (t, x) ∈ U → HasDerivAt (a t) (b t x) x) →
      (∀ t x, (t, x) ∈ U → (t, x) ∈ V → a t x = 0 ∧ b t x = 0) →
      ∀ t ∈ Icc 0 T, ∀ x, (t, x) ∈ (univ : Set (ℝ × ℝ)) →
        HasDerivAt (fun x => if (t, x) ∈ U then a t x else 0)
          (if (t, x) ∈ U then b t x else 0) x := by
    intro a b hab hz' t ht x _
    by_cases hx : (t, x) ∈ U
    · rw [ite_eq_left hx]
      refine (hab t ht x hx).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage (hcx t)).mem_nhds hx] with y hy
      exact ite_eq_left hy
    · rw [ite_eq_right hx]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(hV.preimage (hcx t)).mem_nhds ((hUV _).resolve_left hx)] with y hy
      by_cases hy' : (t, y) ∈ U
      · rw [ite_eq_left hy']; exact (hz' t y hy' hy).1
      · rw [ite_eq_right hy']
  have cont : ∀ {a : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2) (Icc 0 T ×ˢ univ ∩ U) →
      (∀ t x, (t, x) ∈ U → (t, x) ∈ V → a t x = 0) →
      ContinuousOn (fun p : ℝ × ℝ => if (p.1, p.2) ∈ U then a p.1 p.2 else 0)
        (Icc 0 T ×ˢ univ ∩ univ) := by
    intro a ha hz' p hp
    by_cases hx : p ∈ U
    · have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => a p.1 p.2) (Icc 0 T ×ˢ univ ∩ univ) p :=
        (ha p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (hU.mem_nhds hx) |> fun h => by simpa using h)
      refine h1.congr_of_eventuallyEq ?_ (ite_eq_left hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)] with y hy
      exact ite_eq_left hy
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_right hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds ((hUV _).resolve_left hx))] with y hy
      by_cases hy' : (y.1, y.2) ∈ U
      · rw [ite_eq_left hy']; exact hz' _ _ hy' hy
      · rw [ite_eq_right hy']
  refine ⟨space H.dx fun t x a b => ⟨(hz t x a b).1, (hz t x a b).2.1⟩,
    space H.dxx fun t x a b => ⟨(hz t x a b).2.1, (hz t x a b).2.2.1⟩,
    space H.dxxx fun t x a b => ⟨(hz t x a b).2.2.1, (hz t x a b).2.2.2.1⟩, fun t ht x _ => ?_,
    cont H.cg fun t x a b => (hz t x a b).1, cont H.cd fun t x a b => (hz t x a b).2.1,
    cont H.ch fun t x a b => (hz t x a b).2.2.1, cont H.cv fun t x a b => (hz t x a b).2.2.2.2,
    fun t ht x _ => ?_⟩
  · by_cases hx : (t, x) ∈ U
    · rw [ite_eq_left hx]
      refine (H.dt t ht x hx).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage (hct x)).mem_nhds hx] with y hy
      exact ite_eq_left hy
    · rw [ite_eq_right hx]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(hV.preimage (hct x)).mem_nhds ((hUV _).resolve_left hx)] with y hy
      by_cases hy' : (y, x) ∈ U
      · rw [ite_eq_left hy']; exact (hz y x hy' hy).1
      · rw [ite_eq_right hy']
  · by_cases hx : (t, x) ∈ U
    · simp only [ite_eq_left hx]; exact H.bd t ht x hx
    · simp only [ite_eq_right hx, abs_zero, hM, and_self]

/-- **Extension of a moving chart.** -/
theorem exists_ext {ε K M : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {L R L' R' : ℝ → ℝ} {g d h j v : ℝ → ℝ → ℝ},
      Continuous L → Continuous R → ContinuousOn L' (Icc 0 T) → ContinuousOn R' (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt L (L' t) t) → (∀ t ∈ Ioo 0 T, HasDerivAt R (R' t) t) →
      (∀ t ∈ Icc 0 T, |L' t| ≤ K ∧ |R' t| ≤ K) →
      Jet T {p | L p.1 < p.2 ∧ p.2 < R p.1} M g d h j v →
      ∃ g' d' h' j' v' : ℝ → ℝ → ℝ, Jet T univ C g' d' h' j' v' ∧
        ∀ t x, L t + ε ≤ x → x ≤ R t - ε →
          g' t x = g t x ∧ d' t x = d t x ∧ h' t x = h t x ∧ v' t x = v t x := by
  classical
  obtain ⟨χ₀, χ₁, χ₂, χ₃, C, hC, h0, h1, h2, hb, hz, ho⟩ := exists_step hε
  have hCK : 0 ≤ C * K := mul_nonneg (by linarith) (by linarith)
  refine ⟨8 * (C * K * (8 * (C * K * M))), by positivity, ?_⟩
  intro T L R L' R' g d h j v hL hR hL' hR' hdL hdR hbd H
  set U : Set (ℝ × ℝ) := {p | L p.1 < p.2 ∧ p.2 < R p.1} with hU
  have J1 := jet_step (T := T) hC h0 h1 h2 hb hK (c := 1) (by norm_num) hL hL' hdL
    (fun t ht => (hbd t ht).1) U
  have J2 := jet_step (T := T) hC h0 h1 h2 hb hK (c := -1) (by norm_num) (l := fun t => -R t)
    (l' := fun t => -R' t) hR.neg hR'.neg (fun t ht => (hdR t ht).neg)
    (fun t ht => by rw [abs_neg]; exact (hbd t ht).2) U
  have J := J1.mul (J2.mul H hCK hM) hCK (by positivity)
  set V : Set (ℝ × ℝ) := {p | p.2 < L p.1 + ε / 2} ∪ {p | R p.1 - ε / 2 < p.2} with hV
  have hUo : IsOpen U := (isOpen_lt (hL.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (hR.comp continuous_fst))
  have hVo : IsOpen V := (isOpen_lt continuous_snd ((hL.comp continuous_fst).add continuous_const)).union
    (isOpen_lt ((hR.comp continuous_fst).sub continuous_const) continuous_snd)
  have hUV : ∀ p, p ∈ U ∨ p ∈ V := by
    intro p
    by_cases hp : p ∈ U
    · exact Or.inl hp
    · refine Or.inr ?_
      simp only [hU, mem_ofPred_eq, not_and_or, not_lt] at hp
      rcases hp with hp | hp
      · exact Or.inl (by show p.2 < L p.1 + ε / 2; linarith)
      · exact Or.inr (by show R p.1 - ε / 2 < p.2; linarith)
  refine ⟨_, _, _, _, _, J.glue (by positivity) hUo hVo hUV ?_, ?_⟩
  · rintro t x - (hx | hx)
    · have hx' : x < L t + ε / 2 := hx
      obtain ⟨e0, e1, e2, e3⟩ := hz (1 * x - L t) (by linarith)
      simp only [e0, e1, e2, e3]
      simp
    · have hx' : R t - ε / 2 < x := hx
      obtain ⟨e0, e1, e2, e3⟩ := hz (-1 * x - -R t) (by linarith)
      simp only [e0, e1, e2, e3]
      simp
  · intro t x hx hx'
    have hxU : (t, x) ∈ U := ⟨by show L t < x; linarith, by show x < R t; linarith⟩
    obtain ⟨e0, e1, e2, e3⟩ := ho (1 * x - L t) (by linarith)
    obtain ⟨f0, f1, f2, f3⟩ := ho (-1 * x - -R t) (by linarith)
    simp only [ite_eq_left hxU, e0, e1, e2, f0, f1, f2]
    refine ⟨by ring, by ring, by ring, by ring⟩

end IGBlueprint.Lib.N4_1Image
