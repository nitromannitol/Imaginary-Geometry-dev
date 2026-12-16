import IGBlueprint.Lib.N2_6Loc
import IGBlueprint.Lib.N2_6Bound
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Node 2.6: the Itô coordinates of an evolution before its lifetime

A bundle `Proc` of the processes of an integrated evolution. Along a path satisfying the frozen
pathwise conditions, the coordinates `cof = (W - √q B, VL, VR)` are continuous before the lifetime
and satisfy `cof t = cof 0 + ∫₀ᵗ lamc` there, with `cof 0 = (0, xL, xR)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

/-! ### Interval integrals in the coordinate space -/

section CoInt

variable {nL nR : ℕ}

theorem intervalIntegrable_co {f₁ : ℝ → ℝ} {f₂ : ℝ → Fin nL → ℝ} {f₃ : ℝ → Fin nR → ℝ} {a b : ℝ}
    (h₁ : IntervalIntegrable f₁ volume a b) (h₂ : ∀ j, IntervalIntegrable (f₂ · j) volume a b)
    (h₃ : ∀ i, IntervalIntegrable (f₃ · i) volume a b) :
    IntervalIntegrable (fun x => ((f₁ x, f₂ x, f₃ x) : Co nL nR)) volume a b :=
  ⟨h₁.1.prodMk ((Integrable.of_eval fun j => (h₂ j).1).prodMk
      (Integrable.of_eval fun i => (h₃ i).1)),
    h₁.2.prodMk ((Integrable.of_eval fun j => (h₂ j).2).prodMk
      (Integrable.of_eval fun i => (h₃ i).2))⟩

theorem integral_co {f : ℝ → Co nL nR} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = ((∫ x in a..b, (f x).1), (fun j => ∫ x in a..b, (f x).2.1 j),
      (fun i => ∫ x in a..b, (f x).2.2 i)) := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun i => ?_))
  · have h := (ContinuousLinearMap.fst ℝ ℝ ((Fin nL → ℝ) × (Fin nR → ℝ))).intervalIntegral_comp_comm hf
    simpa using h.symm
  · have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nL => ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (Fin nL → ℝ) (Fin nR → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin nL → ℝ) × (Fin nR → ℝ))))).intervalIntegral_comp_comm hf
    simpa using h.symm
  · have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin nR => ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (Fin nL → ℝ) (Fin nR → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin nL → ℝ) × (Fin nR → ℝ))))).intervalIntegral_comp_comm hf
    simpa using h.symm

end CoInt

/-! ### The process bundle -/

/-- The processes of an integrated evolution with its parameters. -/
structure Proc (Ω : Type*) (nL nR : ℕ) where
  q : ℝ
  xL : Fin nL → ℝ
  xR : Fin nR → ℝ
  ρL : Fin nL → ℝ
  ρR : Fin nR → ℝ
  W : ℝ≥0 → Ω → ℝ
  VL : Fin nL → ℝ≥0 → Ω → ℝ
  VR : Fin nR → ℝ≥0 → Ω → ℝ
  B : ℝ≥0 → Ω → ℝ
  ζ : Ω → ℝ≥0∞

namespace Proc

variable {Ω : Type*} {nL nR : ℕ} (S : Proc Ω nL nR)

/-- The frozen pathwise conditions along `ω`. -/
def Path (ω : Ω) : Prop :=
  InteractingSLE.IsIntegratedSLEPath S.q S.xL S.xR S.ρL S.ρR (fun t => S.W t ω)
    (fun i t => S.VL i t ω) (fun i t => S.VR i t ω) (fun t => S.B t ω) (S.ζ ω)

/-- The coordinates `(W - √q B, VL, VR)`. -/
def cof (t : ℝ≥0) (ω : Ω) : Co nL nR :=
  (S.W t ω - Real.sqrt S.q * S.B t ω, fun j => S.VL j t ω, fun i => S.VR i t ω)

/-- Their density. -/
def lamc (s : ℝ) (ω : Ω) : Co nL nR :=
  (∑ j, S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω) +
      ∑ i, S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω),
    fun j => 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω),
    fun i => 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω))

variable {S}

theorem two_div_eq (a b : ℝ) : 2 / (a - b) = -2 * (b - a)⁻¹ := by
  rw [div_eq_mul_inv, ← neg_sub, inv_neg]
  ring

theorem intervalIntegrable_lamc {ω : Ω} (h : S.Path ω) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < S.ζ ω) : IntervalIntegrable (S.lamc · ω) volume 0 t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hintL, hintR, -⟩ := h
  have hL : ∀ j, IntervalIntegrable
      (fun s : ℝ => S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω)) volume 0 t := fun j => by
    simpa only [div_eq_mul_inv] using (hintL t ht j).const_mul (S.ρL j)
  have hR : ∀ i, IntervalIntegrable
      (fun s : ℝ => S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω)) volume 0 t := fun i => by
    simpa only [div_eq_mul_inv] using (hintR t ht i).const_mul (S.ρR i)
  have hL2 : ∀ j, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VL j s.toNNReal ω - S.W s.toNNReal ω)) volume 0 t := fun j => by
    simpa only [two_div_eq] using (hintL t ht j).const_mul (-2)
  have hR2 : ∀ i, IntervalIntegrable
      (fun s : ℝ => 2 / (S.VR i s.toNNReal ω - S.W s.toNNReal ω)) volume 0 t := fun i => by
    simpa only [two_div_eq] using (hintR t ht i).const_mul (-2)
  have hsL : IntervalIntegrable
      (fun s : ℝ => ∑ j, S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω)) volume 0 t := by
    have h := IntervalIntegrable.sum Finset.univ (fun j _ => hL j)
    rw [Finset.sum_fn] at h
    exact h
  have hsR : IntervalIntegrable
      (fun s : ℝ => ∑ i, S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω)) volume 0 t := by
    have h := IntervalIntegrable.sum Finset.univ (fun i _ => hR i)
    rw [Finset.sum_fn] at h
    exact h
  exact intervalIntegrable_co (hsL.add hsR) hL2 hR2

/-- The Brownian path starts at `0` on a path (the driving equation at time `0`). -/
theorem b_zero (hq : 0 < S.q) {ω : Ω} (h : S.Path ω) (hζ : (0 : ℝ≥0∞) < S.ζ ω) :
    S.B 0 ω = 0 := by
  obtain ⟨hw0, -, -, -, -, -, -, -, -, -, -, -, hweq, -⟩ := h
  have h1 := hweq 0 (by simpa using hζ)
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, Finset.sum_const_zero,
    add_zero] at h1
  have hw0' : S.W 0 ω = 0 := hw0
  rw [hw0'] at h1
  have hs : Real.sqrt S.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  exact (mul_eq_zero.1 h1.symm).resolve_left hs

theorem cof_zero (hq : 0 < S.q) {ω : Ω} (h : S.Path ω) (hζ : (0 : ℝ≥0∞) < S.ζ ω) :
    S.cof 0 ω = (0, S.xL, S.xR) := by
  have hb := b_zero hq h hζ
  obtain ⟨hw0, hvL0, hvR0, -⟩ := h
  simp only [cof, hb, mul_zero, sub_zero]
  refine Prod.ext hw0 (Prod.ext (funext fun j => hvL0 j) (funext fun i => hvR0 i))

/-- **The coordinate equation before the lifetime.** -/
theorem cof_eq (hq : 0 < S.q) {ω : Ω} (h : S.Path ω) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < S.ζ ω) :
    S.cof t ω = S.cof 0 ω + ∫ s in (0 : ℝ)..t, S.lamc s ω := by
  have hζ0 : (0 : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt zero_le ht
  rw [cof_zero hq h hζ0, integral_co (intervalIntegrable_lamc h ht)]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hintL, hintR, hweq, hvLeq, hvReq, -⟩ := h
  have hL : ∀ j ∈ Finset.univ, IntervalIntegrable
      (fun s : ℝ => S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω)) volume 0 t := fun j _ => by
    simpa only [div_eq_mul_inv] using (hintL t ht j).const_mul (S.ρL j)
  have hR : ∀ i ∈ Finset.univ, IntervalIntegrable
      (fun s : ℝ => S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω)) volume 0 t := fun i _ => by
    simpa only [div_eq_mul_inv] using (hintR t ht i).const_mul (S.ρR i)
  have hsL : IntervalIntegrable
      (fun s : ℝ => ∑ j, S.ρL j / (S.W s.toNNReal ω - S.VL j s.toNNReal ω)) volume 0 t := by
    have h := IntervalIntegrable.sum Finset.univ hL
    rw [Finset.sum_fn] at h
    exact h
  have hsR : IntervalIntegrable
      (fun s : ℝ => ∑ i, S.ρR i / (S.W s.toNNReal ω - S.VR i s.toNNReal ω)) volume 0 t := by
    have h := IntervalIntegrable.sum Finset.univ hR
    rw [Finset.sum_fn] at h
    exact h
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun i => ?_))
  · simp only [cof, lamc, Prod.fst_add, zero_add]
    rw [intervalIntegral.integral_add hsL hsR, intervalIntegral.integral_finsetSum hL,
      intervalIntegral.integral_finsetSum hR]
    have hw := hweq t ht
    simp only at hw
    rw [hw]
    ring
  · simp only [cof, lamc, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    exact hvLeq t ht j
  · simp only [cof, lamc, Prod.snd_add, Pi.add_apply]
    exact hvReq t ht i

theorem continuousOn_cof {ω : Ω} (h : S.Path ω) (hB : Continuous (S.B · ω)) :
    ContinuousOn (S.cof · ω) {t | (t : ℝ≥0∞) < S.ζ ω} := by
  obtain ⟨-, -, -, hcW, hcL, hcR, -⟩ := h
  refine (hcW.sub (continuous_const.mul hB).continuousOn).prodMk
    ((continuousOn_pi.2 fun j => hcL j).prodMk (continuousOn_pi.2 fun i => hcR i))

end Proc

end IGBlueprint.Lib.N2_6
