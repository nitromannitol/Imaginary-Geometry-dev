import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

/-! Uniformly bounded linear functionals vanishing asymptotically on
tests also vanish asymptotically on the double orthogonal. -/
set_option autoImplicit false
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace IGBlueprint.Lib.N24_4

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def detected (s : Set E) (x : E) : Prop :=
  ∀ w : E, (∀ z ∈ s, ⟪z,w⟫_ℂ = 0) → ⟪x,w⟫_ℂ = 0

theorem weak_limit {s : Set E} {x : E} (hx : detected s x)
    (F : ℕ → E → ℂ) (ha : ∀ n u v, F n (u+v) = F n u + F n v)
    (hs : ∀ n (a : ℂ) u, F n (a • u) = a * F n u)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n u, ‖F n u‖ ≤ C * ‖u‖)
    (ht : ∀ u ∈ s, Tendsto (fun n => F n u) atTop (𝓝 0)) :
    Tendsto (fun n => F n x) atTop (𝓝 0) := by
  let K : Submodule ℂ E :=
    { carrier := {u | Tendsto (fun n => F n u) atTop (𝓝 0)}
      zero_mem' := by
        have h (n) : F n 0 = 0 := by simpa using hs n 0 (0 : E)
        simp [h]
      add_mem' := by
        intro u v hu hv
        simpa only [mem_ofPred_eq,ha,add_zero] using (show Tendsto (fun n => F n u) atTop (𝓝 0)
          from hu).add (show Tendsto (fun n => F n v) atTop (𝓝 0) from hv)
      smul_mem' := by
        intro a u hu
        simpa only [mem_ofPred_eq,hs,mul_zero] using
          (show Tendsto (fun n => F n u) atTop (𝓝 0) from hu).const_mul a }
  have hcl : x ∈ K.topologicalClosure := by
    rw [← K.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
    exact fun w hw => hx w (fun z hz => (K.mem_orthogonal w).1 hw z (ht z hz))
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hc : 0 < C+1 := by linarith
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.1 (show x ∈ closure (K : Set E) from hcl)
    (ε/2/(C+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hc] at hd
  have hl : Tendsto (fun n => F n y) atTop (𝓝 0) := hy
  filter_upwards [Metric.tendsto_nhds.1 hl (ε/2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have he : F n x = F n (x-y) + F n y := by rw [← ha,sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans_lt (by nlinarith [hb n (x-y),norm_nonneg (x-y)])

end IGBlueprint.Lib.N24_4
