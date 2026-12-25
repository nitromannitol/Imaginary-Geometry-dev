import MoT.S03A1BB

/-!
# A1b, part C: two regularizations at the same scale have almost the same Gaussian exponential

`Fam`: three families `a, b, c` of members of a Gaussian process, at the scale `ε = e^{-L}`, with covariances `β q(t,u) + O(1)`,
`q` the logarithmic distance cut at `L`; `a` and `b` have the same covariances up to `O(ε/|t-u|)`, and up to `O(ε)` with `c` at the
same point. Then `E |∫ f (wick a - wick b)| ≤ C e^{-c L}` (`compare`), for every `β < 2 d`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal

namespace MoT.S03A1B

variable {Ω I X : Type} [MeasurableSpace Ω] [MeasurableSpace X]

structure Fam (Y : I → Ω → ℝ) (P : Measure Ω) (a b c : X → I) (K : Set X) (β L C₀ : ℝ) (q : X → X → ℝ) : Prop where
  gauss : IsGaussianProcess Y P
  meas : ∀ i, Measurable (Y i)
  cent : ∀ i, P[Y i] = 0
  ma : Measurable fun p : X × Ω => Y (a p.1) p.2
  mb : Measurable fun p : X × Ω => Y (b p.1) p.2
  mc : Measurable fun p : X × Ω => Y (c p.1) p.2
  va : Measurable fun t => covK Y P (a t) (a t)
  vb : Measurable fun t => covK Y P (b t) (b t)
  L0 : 0 < L
  C0 : 0 ≤ C₀
  q0 : ∀ t u, 0 ≤ q t u
  qL : ∀ t u, q t u ≤ L
  diag : ∀ t ∈ K, ∀ i ∈ ({a t, b t, c t} : Set I), ∀ j ∈ ({a t, b t, c t} : Set I), |covK Y P i j - β * L| ≤ C₀
  off : ∀ t ∈ K, ∀ u ∈ K, t ≠ u → ∀ i ∈ ({a t, b t, c t} : Set I), ∀ j ∈ ({a u, b u, c u} : Set I),
    |covK Y P i j - β * q t u| ≤ C₀
  near : ∀ t ∈ K, ∀ u ∈ K, t ≠ u → ∀ j ∈ ({a u, b u, c u} : Set I),
    |covK Y P (a t) j - covK Y P (b t) j| ≤ C₀ * Real.exp (-(L - q t u))
  ring : ∀ t ∈ K, |covK Y P (a t) (c t) - covK Y P (b t) (c t)| ≤ C₀ * Real.exp (-L)

variable {P : Measure Ω} {Y : I → Ω → ℝ} {a b c : X → I} {K : Set X} {β L C₀ : ℝ} {q : X → X → ℝ}

/-- The bound of one truncated two point function. -/
theorem Fam.one (H : Fam Y P a b c K β L C₀ q) (hβ : 0 < β) {κ : ℝ} (hκ : 0 < κ) {t u : X} (ht : t ∈ K) (hu : u ∈ K) (htu : t ≠ u)
    {i j : I} (hi : i ∈ ({a t, b t} : Set I)) (hj : j ∈ ({a u, b u} : Set I)) :
    T Y P (β * (1 + κ) * L) i j (c t) (c u) ≤
      Real.exp (β * (q t u * L / (L + q t u)) + 2 * κ * β * L + 4 * C₀) := by
  have hi' : i ∈ ({a t, b t, c t} : Set I) := by rcases hi with h | h <;> simp_all
  have hj' : j ∈ ({a u, b u, c u} : Set I) := by rcases hj with h | h <;> simp_all
  have hct : c t ∈ ({a t, b t, c t} : Set I) := by simp
  have hcu : c u ∈ ({a u, b u, c u} : Set I) := by simp
  set Q := q t u with hQ
  have hQ0 : 0 ≤ Q := H.q0 t u
  have hQL : Q ≤ L := H.qL t u
  have hL := H.L0
  have hC := H.C0
  have hs : 0 < L + Q := by linarith
  set θ := Q / (L + Q) with hθ
  have h0 : 0 ≤ θ := by positivity
  have h1 : θ ≤ 1 / 2 := by rw [hθ, div_le_iff₀ hs]; linarith
  refine (T_bound H.gauss H.meas H.cent _ i j (c t) (c u) h0 h1).trans (Real.exp_le_exp.2 ?_)
  have k1 := (abs_le.1 (H.off t ht u hu htu i hi' j hj')).2
  have k2 := (abs_le.1 (H.diag t ht _ hct i hi')).1
  have k3 := (abs_le.1 (H.off t ht u hu htu _ hct j hj')).1
  have k4 := (abs_le.1 (H.off t ht u hu htu i hi' _ hcu)).1
  have k5 := (abs_le.1 (H.diag u hu _ hcu j hj')).1
  have k6 := (abs_le.1 (H.diag t ht _ hct _ hct)).2
  have k7 := (abs_le.1 (H.off t ht u hu htu _ hct _ hcu)).2
  have k8 := (abs_le.1 (H.diag u hu _ hcu _ hcu)).2
  rw [covK_comm (c u) i] at *
  have m1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add k2 k3) k4) k5) h0
  have m2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add k6 (mul_le_mul_of_nonneg_left k7 zero_le_two)) k8) (sq_nonneg θ)
  have e1 : θ * (L + Q) = Q := by rw [hθ]; field_simp
  have e2 : β * (Q * L / (L + Q)) = β * Q - β * θ * Q := by rw [hθ]; field_simp; ring
  have e3 : θ ^ 2 * (L + Q) = θ * Q := by rw [sq, mul_assoc, e1]
  have hθ2 : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have p1 : 2 * θ * (β * κ * L) ≤ 1 * (β * κ * L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have p2 : θ * C₀ ≤ 1 / 2 * C₀ := mul_le_mul_of_nonneg_right h1 hC
  have p3 : θ ^ 2 * C₀ ≤ 1 / 4 * C₀ := mul_le_mul_of_nonneg_right hθ2 hC
  have p4 : 0 ≤ β * κ * L := by positivity
  have e4 : θ * (β * L) = β * Q - θ * (β * Q) := by
    have : θ * (β * L) + θ * (β * Q) = β * (θ * (L + Q)) := by ring
    rw [e1] at this; linarith
  have e5 : θ ^ 2 * (β * L) + θ ^ 2 * (β * Q) = β * (θ * Q) := by
    rw [← e3]; ring
  rw [e2]
  nlinarith

/-- The truncated covariance of the differences. -/
def S (Y : I → Ω → ℝ) (P : Measure Ω) (a b c : X → I) (A : ℝ) (t u : X) : ℝ :=
  ∫ ω, ((wick Y P (a t) ω - wick Y P (b t) ω) * cut A (Y (c t) ω)) * ((wick Y P (a u) ω - wick Y P (b u) ω) * cut A (Y (c u) ω)) ∂P

theorem Fam.S_eq (H : Fam Y P a b c K β L C₀ q) (A : ℝ) (t u : X) :
    Integrable (fun ω => ((wick Y P (a t) ω - wick Y P (b t) ω) * cut A (Y (c t) ω)) *
      ((wick Y P (a u) ω - wick Y P (b u) ω) * cut A (Y (c u) ω))) P ∧
    S Y P a b c A t u = T Y P A (a t) (a u) (c t) (c u) - T Y P A (b t) (a u) (c t) (c u) -
      (T Y P A (a t) (b u) (c t) (c u) - T Y P A (b t) (b u) (c t) (c u)) := by
  have i1 := integrable_T H.gauss H.meas H.cent A (a t) (a u) (c t) (c u)
  have i2 := integrable_T H.gauss H.meas H.cent A (b t) (a u) (c t) (c u)
  have i3 := integrable_T H.gauss H.meas H.cent A (a t) (b u) (c t) (c u)
  have i4 := integrable_T H.gauss H.meas H.cent A (b t) (b u) (c t) (c u)
  have e : ∀ ω, ((wick Y P (a t) ω - wick Y P (b t) ω) * cut A (Y (c t) ω)) *
      ((wick Y P (a u) ω - wick Y P (b u) ω) * cut A (Y (c u) ω)) =
      (wick Y P (a t) ω * wick Y P (a u) ω * (cut A (Y (c t) ω) * cut A (Y (c u) ω)) -
        wick Y P (b t) ω * wick Y P (a u) ω * (cut A (Y (c t) ω) * cut A (Y (c u) ω))) -
      (wick Y P (a t) ω * wick Y P (b u) ω * (cut A (Y (c t) ω) * cut A (Y (c u) ω)) -
        wick Y P (b t) ω * wick Y P (b u) ω * (cut A (Y (c t) ω) * cut A (Y (c u) ω))) := fun ω => by ring
  unfold S T
  simp only [e]
  refine ⟨(i1.sub i2).sub (i3.sub i4), ?_⟩
  exact (integral_sub (i1.sub i2) (i3.sub i4)).trans (congrArg₂ (· - ·) (integral_sub i1 i2) (integral_sub i3 i4))

theorem Fam.S_le (H : Fam Y P a b c K β L C₀ q) (hβ : 0 < β) {κ : ℝ} (hκ : 0 < κ) {t u : X} (ht : t ∈ K) (hu : u ∈ K) (htu : t ≠ u) :
    |S Y P a b c (β * (1 + κ) * L) t u| ≤ 8 * C₀ * Real.exp (6 * C₀) *
      Real.exp (-(L - q t u) + β * (q t u * L / (L + q t u)) + 2 * κ * β * L) := by
  set A := β * (1 + κ) * L
  set e := C₀ * Real.exp (-(L - q t u)) with he
  have hC := H.C0
  have he0 : 0 ≤ e := by positivity
  have heC : e ≤ C₀ := mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by linarith [H.qL t u]))
  have hr : |covK Y P (c t) (a t) - covK Y P (c t) (b t)| ≤ e := by
    rw [covK_comm (c t) (a t), covK_comm (c t) (b t)]
    refine (H.ring t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    linarith [H.q0 t u]
  have hcu : |covK Y P (c u) (a t) - covK Y P (c u) (b t)| ≤ e := by
    rw [covK_comm (c u) (a t), covK_comm (c u) (b t)]
    exact H.near t ht u hu htu _ (by simp)
  set B := Real.exp (β * (q t u * L / (L + q t u)) + 2 * κ * β * L + 4 * C₀) with hB
  have b1 := H.one hβ hκ ht hu htu (i := a t) (j := a u) (by simp) (by simp)
  have b2 := H.one hβ hκ ht hu htu (i := b t) (j := a u) (by simp) (by simp)
  have b3 := H.one hβ hκ ht hu htu (i := a t) (j := b u) (by simp) (by simp)
  have b4 := H.one hβ hκ ht hu htu (i := b t) (j := b u) (by simp) (by simp)
  have d1 := T_diff H.gauss H.meas H.cent A (H.near t ht u hu htu (a u) (by simp)) hr hcu
  have d2 := T_diff H.gauss H.meas H.cent A (H.near t ht u hu htu (b u) (by simp)) hr hcu
  have hp : 2 * e * Real.exp (2 * e) ≤ 2 * e * Real.exp (2 * C₀) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  have hbd : ∀ {x y : ℝ}, x ≤ B → y ≤ B → 0 ≤ x + y → 2 * e * Real.exp (2 * e) * (x + y) ≤ 2 * e * Real.exp (2 * C₀) * (2 * B) :=
    fun hx hy h => mul_le_mul hp (by linarith) h (by positivity)
  have n := T_nonneg H.gauss H.meas H.cent A
  have f1 := d1.trans (hbd b1 b2 (add_nonneg (n _ _ _ _) (n _ _ _ _)))
  have f2 := d2.trans (hbd b3 b4 (add_nonneg (n _ _ _ _) (n _ _ _ _)))
  rw [(H.S_eq A t u).2]
  refine (abs_sub _ _).trans ((add_le_add f1 f2).trans (le_of_eq ?_))
  rw [hB, he]
  have e6 : Real.exp (6 * C₀) = Real.exp (2 * C₀) * Real.exp (4 * C₀) := by rw [← Real.exp_add]; congr 1; ring
  have e7 : ∀ x y z : ℝ, Real.exp (x + y + z) = Real.exp x * Real.exp y * Real.exp z := fun x y z => by
    rw [Real.exp_add, Real.exp_add]
  rw [e6, e7, e7]; ring

end MoT.S03A1B
