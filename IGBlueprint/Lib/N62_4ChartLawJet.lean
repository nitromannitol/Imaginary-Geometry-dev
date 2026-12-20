import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Q007 §1: jets of compositions by an explicit recursion

Advisor answer 007 §1: "The integral defining `R_X` makes the shift strictly triangular, since
its degree `n` coefficient uses only `X_0, …, X_{n-1}`. [...] The coefficients can be defined
everywhere by finite formal expansion at zero."

This module supplies the finite formal expansion. `compJet φd fd j k` is defined by the
Leibniz recursion for `d/dz (φ^{(k)} ∘ f) = (φ^{(k+1)} ∘ f) f'`, with inputs the jets
`φd k = φ^{(k)}(f 0)` and `fd m = f^{(m)}(0)`.

* `iteratedDeriv_comp_eq_compJet`: for `f` holomorphic near `0` and `φ` holomorphic on an open
  set containing its values, `(φ^{(k)} ∘ f)^{(j)}(0) = compJet φd fd j k`.
* `compJet_congr`: `compJet φd fd j k` reads `fd` only at indices `≤ j`.
* `continuous_compJet`: it is continuous in the jets.
* `conj_compJet`: real jets give a real result.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N62_4ChartLaw

/-- The Leibniz recursion for the jets of `φ^{(k)} ∘ f` at `0`. -/
def compJet (φd fd : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, k => φd k
  | j + 1, k => ∑ i : Fin (j + 1), ((j.choose i : ℕ) : ℂ) * compJet φd fd i (k + 1) * fd (j - i + 1)
termination_by j _ => j
decreasing_by exact i.isLt

theorem compJet_zero (φd fd : ℕ → ℂ) (k : ℕ) : compJet φd fd 0 k = φd k := by
  rw [compJet]

theorem compJet_succ (φd fd : ℕ → ℂ) (j k : ℕ) :
    compJet φd fd (j + 1) k =
      ∑ i : Fin (j + 1), ((j.choose i : ℕ) : ℂ) * compJet φd fd i (k + 1) * fd (j - i + 1) := by
  rw [compJet]

/-- **The recursion reads the inner jets only up to its order.** -/
theorem compJet_congr {φd fd fd' : ℕ → ℂ} (j : ℕ) (h : ∀ m, m ≤ j → fd m = fd' m) (k : ℕ) :
    compJet φd fd j k = compJet φd fd' j k := by
  induction j using Nat.strong_induction_on generalizing k with
  | _ j ih =>
    cases j with
    | zero => rw [compJet_zero, compJet_zero]
    | succ j =>
      rw [compJet_succ, compJet_succ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i (by omega) (fun m hm => h m (by omega)) (k + 1), h (j - i + 1) (by omega)]

/-- **The recursion is continuous in the jets.** -/
theorem continuous_compJet (j k : ℕ) :
    Continuous (fun q : (ℕ → ℂ) × (ℕ → ℂ) => compJet q.1 q.2 j k) := by
  induction j using Nat.strong_induction_on generalizing k with
  | _ j ih =>
    cases j with
    | zero =>
      simp only [compJet_zero]
      exact (continuous_apply k).comp continuous_fst
    | succ j =>
      simp only [compJet_succ]
      refine continuous_finsetSum _ fun i _ => ?_
      exact (continuous_const.mul (ih i (by omega) (k + 1))).mul
        ((continuous_apply _).comp continuous_snd)

/-- **Real jets give a real result.** -/
theorem conj_compJet {φd fd : ℕ → ℂ} (hφ : ∀ k, starRingEnd ℂ (φd k) = φd k)
    (hf : ∀ m, starRingEnd ℂ (fd m) = fd m) (j k : ℕ) :
    starRingEnd ℂ (compJet φd fd j k) = compJet φd fd j k := by
  induction j using Nat.strong_induction_on generalizing k with
  | _ j ih =>
    cases j with
    | zero => rw [compJet_zero, hφ]
    | succ j =>
      rw [compJet_succ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, map_natCast, ih i (by omega), hf]

/-! ### The jet formula -/

theorem differentiableOn_iteratedDeriv {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k φ) U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hφ
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

/-- **Jets of a composition.** For `f` holomorphic on an open `V ∋ 0` and `φ` holomorphic on an
open `U ⊇ f '' V`, the jets of `φ^{(k)} ∘ f` at `0` are given by `compJet`. -/
theorem iteratedDeriv_comp_eq_compJet {φ f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (h0 : (0 : ℂ) ∈ V) (hf : DifferentiableOn ℂ f V) (hφ : DifferentiableOn ℂ φ U)
    (hfU : MapsTo f V U) (j k : ℕ) :
    iteratedDeriv j (iteratedDeriv k φ ∘ f) 0 =
      compJet (fun k => iteratedDeriv k φ (f 0)) (fun m => iteratedDeriv m f 0) j k := by
  induction j using Nat.strong_induction_on generalizing k with
  | _ j ih =>
    cases j with
    | zero => rw [iteratedDeriv_zero, compJet_zero, Function.comp_apply]
    | succ j =>
      have hVn : V ∈ 𝓝 (0 : ℂ) := hV.mem_nhds h0
      -- the derivative of `φ^{(k)} ∘ f` near `0`
      have hderiv : deriv (iteratedDeriv k φ ∘ f) =ᶠ[𝓝 0]
          (iteratedDeriv (k + 1) φ ∘ f) * deriv f := by
        filter_upwards [hVn] with z hz
        have hfz : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hV.mem_nhds hz)
        have hφz : DifferentiableAt ℂ (iteratedDeriv k φ) (f z) :=
          (differentiableOn_iteratedDeriv hU hφ k (f z) (hfU hz)).differentiableAt
            (hU.mem_nhds (hfU hz))
        rw [deriv_comp z hφz hfz, iteratedDeriv_succ]
        rfl
      have hP : ContDiffAt ℂ j (iteratedDeriv (k + 1) φ ∘ f) 0 := by
        have h1 : ContDiffAt ℂ j (iteratedDeriv (k + 1) φ) (f 0) :=
          ((differentiableOn_iteratedDeriv hU hφ (k + 1)).contDiffOn hU).contDiffAt
            (hU.mem_nhds (hfU h0))
        exact h1.comp 0 ((hf.contDiffOn hV).contDiffAt hVn)
      have hQ : ContDiffAt ℂ j (deriv f) 0 :=
        ((hf.deriv hV).contDiffOn hV).contDiffAt hVn
      rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq j, compJet_succ]
      have hmul := iteratedDerivWithin_mul (mem_univ (0 : ℂ)) uniqueDiffOn_univ
        (hP.contDiffWithinAt (s := univ)) (hQ.contDiffWithinAt (s := univ))
      simp only [iteratedDerivWithin_univ] at hmul
      rw [hmul, Finset.sum_range (fun i => ((j.choose i : ℕ) : ℂ) * iteratedDeriv i
        (iteratedDeriv (k + 1) φ ∘ f) 0 * iteratedDeriv (j - i) (deriv f) 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i (by omega) (k + 1), ← iteratedDeriv_succ']

end IGBlueprint.Lib.N62_4ChartLaw
