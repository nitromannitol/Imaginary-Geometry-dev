import IGBlueprint.Lib.N14_4TailFiber

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- The initial paths in a stack of at least three sites, excluding its last pair. -/
def prefixPaths (n : ℕ) (a : Fin (n+3) → Curve) : Fin (n+1) → Curve :=
  fun i => a (Fin.castLE (by omega : n+1 ≤ n+3) i)

theorem measurable_prefixPaths (n : ℕ) : Measurable (prefixPaths n) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply _

/-- Conditioning on the entire prefix retains the two last single-site laws
and fixes all prefix coordinates simultaneously. -/
theorem ae_prefix_fiber {n : ℕ} {k : ℝ} {w : Word}
    {μ : Measure (Fin (n+3) → Curve)} [IsFiniteMeasure μ] (h : OrderedLaw k w μ) :
    ∀ᵐ x ∂μ.map (prefixPaths n),
      (∀ᵐ a ∂condDistrib id (prefixPaths n) μ x, prefixPaths n a = x) ∧
      (∀ᵐ a ∂condDistrib id (prefixPaths n) μ x, ∀ i j, i < j → OrderedPair (a i) (a j)) ∧
      ∀ i : Fin (n+3), n < i.val → Given (condDistrib id (prefixPaths n) μ x)
        (eraseAt i) (fun a => a i) (resample k w i) := by
  let H := prefixPaths n
  have hH : Measurable H := measurable_prefixPaths n
  have hmap : condDistrib H H μ =ᵐ[μ.map H] (condDistrib id H μ).map H :=
    condDistrib_comp hH.aemeasurable aemeasurable_id hH
  have hfixed : ∀ᵐ x ∂μ.map H, ∀ᵐ a ∂condDistrib id H μ x, H a = x := by
    filter_upwards [hmap, condDistrib_self hH.aemeasurable] with x hx hy
    have he : (condDistrib id H μ x).map H = Measure.dirac x := by
      rw [← Kernel.map_apply _ hH, ← hx, hy, Kernel.id_apply]
    have hdir : ∀ᵐ y ∂(condDistrib id H μ x).map H, y = x := by
      rw [he]
      simp
    exact ae_of_ae_map hH.aemeasurable hdir
  have hμ : condDistrib id H μ ∘ₘ μ.map H = μ := by
    rw [condDistrib_comp_map hH.aemeasurable aemeasurable_id, Measure.map_id]
  have hord : ∀ᵐ x ∂μ.map H, ∀ᵐ a ∂condDistrib id H μ x,
      ∀ i j, i < j → OrderedPair (a i) (a j) :=
    Measure.ae_ae_of_ae_comp (hμ.symm ▸ h.2.1)
  have hsites : ∀ i : Fin (n+3), ∀ᵐ x ∂μ.map H, n < i.val →
      Given (condDistrib id H μ x) (eraseAt i) (fun a => a i) (resample k w i) := by
    intro i
    by_cases hi : n < i.val
    · have he : H ∘ eraseAt i = H := by
        funext a j
        apply Function.update_of_ne
        intro he
        have hh := congrArg Fin.val he
        have hj := j.isLt
        simp at hh
        omega
      have hc := ae_given_condDistrib (measurable_eraseAt i) (measurable_pi_apply i) hH (h.2.2 i)
      rw [he] at hc
      exact hc.mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ h => (hi h).elim
  exact hfixed.and (hord.and (ae_all_iff.2 hsites))

/-- In any conditional fiber with its prefix fixed, the last pair has the two
prescribed conditional shore laws, with the left shore equal to the last prefix
path and the actual genuine right shore retained. -/
theorem given_last_pair_of_fixed_prefix {n : ℕ} {k : ℝ} {w : Word}
    {Q : Measure (Fin (n+3) → Curve)} [IsFiniteMeasure Q] {x : Fin (n+1) → Curve}
    (hfixed : ∀ᵐ a ∂Q, prefixPaths n a = x)
    (hsite : ∀ i : Fin (n+3), n < i.val →
      Given Q (eraseAt i) (fun a => a i) (resample k w i)) :
    let iL : Fin (n+3) := ⟨n+1, by omega⟩
    let iR : Fin (n+3) := ⟨n+2, by omega⟩
    let P := Q.map (fun a => (a iL, a iR))
    Given P Prod.snd Prod.fst (fun y => shoreLaw k w (x (Fin.last n)) y false false) ∧
      Given P Prod.fst Prod.snd (fun y => shoreLaw k w y (alongRay .right) false true) := by
  intro iL iR P
  let T₁ : (Fin (n+3) → Curve) → Curve := fun a => a iR
  let T₂ : (Fin (n+3) → Curve) → Curve := fun a => a iL
  let K₁ := fun y : Curve => shoreLaw k w (x (Fin.last n)) y false false
  let K₂ := fun y : Curve => shoreLaw k w y (alongRay .right) false true
  have hRneqL : iR ≠ iL := by
    intro he
    have hval := congrArg Fin.val he
    change n+2 = n+1 at hval
    omega
  have hE₁ : T₁ ∘ eraseAt iL = T₁ := eval_eraseAt hRneqL
  have hE₂ : T₂ ∘ eraseAt iR = T₂ := eval_eraseAt (Ne.symm hRneqL)
  have hkernel₁ : ∀ᵐ z ∂Q.map (eraseAt iL), resample k w iL z = K₁ (T₁ z) := by
    apply AeFactor.ae_map_of_ae (measurable_eraseAt iL)
    filter_upwards [hfixed] with a ha
    let j : Fin (n+3) := ⟨n, by omega⟩
    have hval : a j = x (Fin.last n) := congrFun ha (Fin.last n)
    have hj : j ≠ iL := by
      intro he
      have hh := congrArg Fin.val he
      change n = n+1 at hh
      omega
    have h1 : (eraseAt iL a) j = a j := Function.update_of_ne hj _ _
    have hv : iL.val = n+1 := rfl
    have hp : 0 < n+1 := by omega
    have hn : n+1+1 < n+3 := by omega
    have hne : n+1+1 ≠ n+3 := by omega
    simp only [resample, hv, hp, dif_pos, hn, if_true, decide_eq_false (by omega : n+1 ≠ 0),
      decide_eq_false hne, K₁, T₁]
    change shoreLaw k w (eraseAt iL a j) (eraseAt iL a iR) false false = _
    rw [h1, hval]
  have hkernel₂ : resample k w iR = K₂ ∘ T₂ := by
    funext a
    have hv : iR.val = n+2 := rfl
    have hp : 0 < n+2 := by omega
    have hn : ¬ n+2+1 < n+3 := by omega
    have hne : n+2+1 = n+3 := by omega
    simp only [resample, hv, hp, if_true, hn, dif_neg, decide_eq_false (by omega : n+2 ≠ 0),
      hne, decide_true, K₂, T₂, Function.comp_apply]
    rfl
  have hG₁ := N14_1.given_kernel_congr (hsite iL (by change n < n+1; omega : n < iL.val)) hkernel₁
  have hC₁ := given_coarsen (measurable_eraseAt iL) (measurable_pi_apply iL)
    (measurable_pi_apply iR) (show Given Q (eraseAt iL) (fun a => a iL) (K₁ ∘ T₁) from hG₁)
  rw [show (fun a : Fin (n+3) → Curve => a iR) ∘ eraseAt iL = T₁ from hE₁] at hC₁
  have hG₂ := hsite iR (by change n < n+2; omega : n < iR.val)
  rw [hkernel₂] at hG₂
  have hC₂ := given_coarsen (measurable_eraseAt iR) (measurable_pi_apply iR) (measurable_pi_apply iL) hG₂
  rw [show (fun a : Fin (n+3) → Curve => a iL) ∘ eraseAt iR = T₂ from hE₂] at hC₂
  have hpair : Measurable (fun a : Fin (n+3) → Curve => (a iL, a iR)) :=
    (measurable_pi_apply iL).prodMk (measurable_pi_apply iR)
  exact ⟨N14_1.given_map hpair measurable_snd measurable_fst hC₁,
    N14_1.given_map hpair measurable_fst measurable_snd hC₂⟩

end IGBlueprint.Lib.N14_4
