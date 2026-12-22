import IGBlueprint.Lib.N30_1FinKoebeInner

/-!
# The residue theorem for a domain with ringed holes

`Rings.residue` is the case without a pole: the Cauchy integrals over the inner curves are glued to
the ones over the outer curves by `ct_jump`, which gives an entire function with limit `0`.
`goalResidue` follows after the principal part at `x₀` is subtracted.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

variable {n : ℕ} {K : Fin n → Set ℂ} {q : ℝ} {ψ : Fin n → ℂ → ℂ}

/-- A ring lies in the domain. -/
theorem Rings.sub_dom (h : Rings K q ψ) (j : Fin n) : ψ j '' Ann 1 q ⊆ dom K := by
  intro z hz hc
  obtain ⟨l, hl⟩ := mem_iUnion.1 hc
  by_cases e : j = l
  · subst e
    exact disjoint_left.1 (h.ring j).disj hz hl
  · exact disjoint_left.1 (h.off j l e) hz hl

/-- Different filled rings are disjoint. -/
theorem Rings.filled (h : Rings K q ψ) {j l : Fin n} (e : j ≠ l) {z : ℂ}
    (hj : z ∈ K j ∪ ψ j '' Ann 1 q) : z ∉ K l ∪ ψ l '' Ann 1 q := by
  rintro (hl | hl) <;> rcases hj with hj | hj
  · exact disjoint_left.1 (h.holes j l e) hj hl
  · exact disjoint_left.1 (h.off j l e) hj hl
  · exact disjoint_left.1 (h.off l j e.symm) hl hj
  · exact disjoint_left.1 (h.disj j l e) hj hl

/-- The complement of the closed parts of the filled rings. -/
def outer (K : Fin n → Set ℂ) (ψ : Fin n → ℂ → ℂ) (s : Fin n → ℝ) : Set ℂ :=
  (⋃ j, (K j ∪ ψ j '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s j}))ᶜ

theorem Rings.cpt_outer (h : Rings K q ψ) {s : Fin n → ℝ} (hs : ∀ j, 1 < s j ∧ s j < q) :
    IsCompact (⋃ j, (K j ∪ ψ j '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s j})) :=
  isCompact_iUnion fun j => (h.ring j).cpt _ (hs j).1 (hs j).2

theorem outer_sub (s : Fin n → ℝ) : outer K ψ s ⊆ dom K :=
  compl_subset_compl.2 (iUnion_mono fun _ => subset_union_left)

/-- **The residue theorem without a pole**: the residue at infinity is the sum over the holes. -/
theorem Rings.residue (h : Rings K q ψ) {G : ℂ → ℂ} {L : ℂ} (hG : DifferentiableOn ℂ G (dom K))
    (hL : Tendsto (fun x => x * G x) (Bornology.cobounded ℂ) (𝓝 L)) {s : Fin n → ℝ}
    (hs : ∀ j, 1 < s j ∧ s j < q) :
    ∑ j, (∮ ζ in C(0, s j), G (ψ j ζ) * deriv (ψ j) ζ) = 2 * π * I * L := by
  classical
  choose t ht using fun j => exists_between (hs j).2
  have hU := isOpen_ann 1 q
  have hGa : ∀ j, DifferentiableOn ℂ (fun ζ => G (ψ j ζ)) (Ann 1 q) := fun j =>
    hG.comp (h.ring j).diff fun ζ hζ => h.sub_dom j ⟨ζ, hζ, rfl⟩
  have hh : ∀ j, ContinuousOn (fun ζ => G (ψ j ζ) * deriv (ψ j) ζ) (Ann 1 q) := fun j =>
    ((hGa j).mul ((h.ring j).diff.deriv hU)).continuousOn
  have hsA := fun j => sphere_sub_ann (hs j).1 (hs j).2
  have htA := fun j => sphere_sub_ann ((hs j).1.trans (ht j).1) (ht j).2
  let P : Fin n → ℂ → ℂ := fun j => CT (ψ j) (fun ζ => G (ψ j ζ) * deriv (ψ j) ζ) (s j)
  let Q : Fin n → ℂ → ℂ := fun j => CT (ψ j) (fun ζ => G (ψ j ζ) * deriv (ψ j) ζ) (t j)
  let O : Fin n → Set ℂ := fun j => K j ∪ ψ j '' Ann 1 (t j)
  have hOo : ∀ j, IsOpen (O j) := fun j =>
    (h.ring j).opn _ ((hs j).1.trans (ht j).1) (ht j).2.le
  have hOq : ∀ j, O j ⊆ K j ∪ ψ j '' Ann 1 q := fun j =>
    union_subset_union_right _ (image_mono fun ζ hζ => ⟨hζ.1, hζ.2.trans (ht j).2⟩)
  have hoo : IsOpen (outer K ψ s) := (h.cpt_outer hs).isClosed.isOpen_compl
  have hEO : ∀ z, z ∈ outer K ψ s ∨ ∃ j, z ∈ O j := by
    intro z
    by_cases hz : ∃ j, z ∈ O j
    · exact Or.inr hz
    · refine Or.inl fun hc => hz ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      exact ⟨j, ((Ring.mem_or (ht j).1 z).resolve_left fun h' => h' hj)⟩
  have hon : ∀ j, ∀ z ∈ O j, ∀ l, z ∈ O l ↔ l = j := by
    intro j z hz l
    refine ⟨fun hl => ?_, fun e => e ▸ hz⟩
    by_contra e
    exact h.filled e (hOq l hl) (hOq j hz)
  let W : ℂ → ℂ := fun z => (if ∃ j, z ∈ O j then 0 else 2 * π * I * G z) +
    ∑ l, if z ∈ O l then Q l z else P l z
  have hWO : ∀ j, ∀ z ∈ O j, W z = ∑ l, if l = j then Q l z else P l z := by
    intro j z hz
    simp only [W, hon j z hz, exists_eq, reduceIte, zero_add]
  have hWE : ∀ z ∈ outer K ψ s, W z = 2 * π * I * G z + ∑ l, P l z := by
    intro z hz
    by_cases hO : ∃ j, z ∈ O j
    · obtain ⟨j, hj⟩ := hO
      have hz' : z ∉ K j ∪ ψ j '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s j} := fun hc =>
        hz (mem_iUnion.2 ⟨j, hc⟩)
      obtain ⟨ξ, hξ, hξ', e, -⟩ := Ring.between hz' hj
      have hjump := ct_jump (h.ring j).diff (h.ring j).inj (hGa j) (hs j).1 (ht j).2 hξ hξ'
      simp only [e] at hjump
      rw [hWO j z hj, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simpa [P, Q] using hjump
      · intro l _ hl
        simp [hl]
      · intro hc
        exact absurd (Finset.mem_univ j) hc
    · have hO' : ∀ l, z ∉ O l := fun l hl => hO ⟨l, hl⟩
      simp only [W, hO', exists_false, reduceIte]
  have hPd : ∀ l z, z ∉ ψ l '' sphere 0 (s l) → DifferentiableAt ℂ (P l) z := fun l z hz =>
    ct_diff (zero_lt_one.trans (hs l).1) ((h.ring l).diff.continuousOn.mono (hsA l))
      ((hh l).mono (hsA l)) hz
  have hWd : Differentiable ℂ W := by
    intro z
    rcases hEO z with hz | ⟨j, hj⟩
    · have h1 : DifferentiableAt ℂ (fun y => 2 * π * I * G y + ∑ l, P l y) z := by
        refine ((hG.differentiableAt (mem_of_superset (hoo.mem_nhds hz)
          (outer_sub s))).const_mul _).add (DifferentiableAt.fun_sum fun l _ => hPd l z fun hc => ?_)
        exact hz (mem_iUnion.2 ⟨l, ((h.ring l).curve (hs l).1 (hs l).2 hc).1⟩)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hoo.mem_nhds hz] with y hy using hWE y hy
    · have h1 : DifferentiableAt ℂ (fun y => ∑ l, if l = j then Q l y else P l y) z := by
        refine DifferentiableAt.fun_sum fun l _ => ?_
        by_cases e : l = j
        · subst e
          simp only [reduceIte]
          exact ct_diff (zero_lt_one.trans ((hs l).1.trans (ht l).1))
            ((h.ring l).diff.continuousOn.mono (htA l)) ((hh l).mono (htA l)) fun hc =>
              ((h.ring l).curve ((hs l).1.trans (ht l).1) (ht l).2 hc).2 hj
        · simp only [e, reduceIte]
          exact hPd l z fun hc => h.filled e (Or.inr (image_mono (hsA l) hc)) (hOq j hj)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(hOo j).mem_nhds hj] with y hy using hWO j y hy
  have hfar : ∀ᶠ z in Bornology.cobounded ℂ, z ∈ outer K ψ s :=
    Bornology.isBounded_def.1 (h.cpt_outer hs).isBounded
  have hG0 : Tendsto G (Bornology.cobounded ℂ) (𝓝 0) := by
    have h1 := (tendsto_inv₀_cobounded (α := ℂ)).mul hL
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with z hz
    exact inv_mul_cancel_left₀ (norm_pos_iff.1 hz) _
  have hW0 : ∀ z, W z = 0 := by
    refine entire_zero hWd ?_
    have h1 : Tendsto (fun z => 2 * π * I * G z + ∑ l, P l z) (Bornology.cobounded ℂ)
        (𝓝 (2 * π * I * 0 + ∑ l : Fin n, 0)) :=
      (hG0.const_mul _).add (tendsto_finsetSum _ fun l _ =>
        ct_zero (zero_lt_one.trans (hs l).1) ((h.ring l).diff.continuousOn.mono (hsA l))
          ((hh l).mono (hsA l)))
    rw [mul_zero, Finset.sum_const_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hfar] with z hz using (hWE z hz).symm
  have h2 : Tendsto (fun z => 2 * π * I * (z * G z) + ∑ l, z * P l z) (Bornology.cobounded ℂ)
      (𝓝 (2 * π * I * L + ∑ l, -∮ ζ in C(0, s l), G (ψ l ζ) * deriv (ψ l) ζ)) :=
    (hL.const_mul _).add (tendsto_finsetSum _ fun l _ =>
      ct_mul (zero_lt_one.trans (hs l).1) ((h.ring l).diff.continuousOn.mono (hsA l))
        ((hh l).mono (hsA l)))
  have h3 : Tendsto (fun z => 2 * π * I * (z * G z) + ∑ l, z * P l z) (Bornology.cobounded ℂ)
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfar] with z hz
    have := (hWE z hz).symm.trans (hW0 z)
    rw [← Finset.mul_sum]
    linear_combination -z * this
  have h4 := tendsto_nhds_unique h2 h3
  rw [Finset.sum_neg_distrib] at h4
  linear_combination -h4

theorem goalResidue : GoalResidue := by
  intro n K q ψ h G x₀ R hx₀ hx₀' hG hR hinf s hs
  have hU := isOpen_ann 1 q
  have hoo : IsOpen (outer K ψ s) := (h.cpt_outer hs).isClosed.isOpen_compl
  have hxE : ∀ j, x₀ ∉ K j ∪ ψ j '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s j} := by
    rintro j (hj | ⟨ζ, hζ, e⟩)
    · exact hx₀ (mem_iUnion.2 ⟨j, hj⟩)
    · exact hx₀' j ⟨ζ, ⟨hζ.1, hζ.2.trans_lt (hs j).2⟩, e⟩
  have hxo : x₀ ∈ outer K ψ s := fun hc => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc
    exact hxE j hj
  have hnhds : dom K ∈ 𝓝 x₀ := mem_of_superset (hoo.mem_nhds hxo) (outer_sub s)
  -- subtract the principal part
  let f : ℂ → ℂ := fun x => G x - R / (x - x₀)
  have hf : DifferentiableOn ℂ f (dom K \ {x₀}) :=
    hG.sub ((differentiableOn_const R).div (differentiableOn_id.sub_const x₀)
      fun x hx => sub_ne_zero.2 hx.2)
  have hid : Tendsto (fun x : ℂ => x - x₀) (𝓝[≠] x₀) (𝓝 0) := by
    have : ContinuousAt (fun x : ℂ => x - x₀) x₀ := continuousAt_id.sub continuousAt_const
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have ho : (fun z => f z - f x₀) =o[𝓝[≠] x₀] fun z => (z - x₀)⁻¹ := by
    have hne : ∀ᶠ z in 𝓝[≠] x₀, z - x₀ ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz
    rw [Asymptotics.isLittleO_iff_tendsto' (hne.mono fun z hz h0 => absurd h0 (inv_ne_zero hz))]
    have h1 := (hR.sub_const R).sub (hid.mul_const (f x₀))
    rw [sub_self, zero_mul, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with z hz
    simp only [f]
    field_simp
  have hd := differentiableOn_update_limUnder_of_isLittleO hnhds hf ho
  set g : ℂ → ℂ := Function.update f x₀ (limUnder (𝓝[≠] x₀) f)
  have hg : ∀ x, x ≠ x₀ → g x = G x - R / (x - x₀) := fun x hx => Function.update_of_ne hx _ _
  have hL : Tendsto (fun x => x * g x) (Bornology.cobounded ℂ) (𝓝 (-R)) := by
    have h0 : Tendsto (fun x : ℂ => x - x₀) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      simp [sub_eq_add_neg]
    have h1 := (tendsto_inv₀_cobounded (α := ℂ)).comp h0
    have h2 := (hinf.sub_const R).sub (h1.const_mul (R * x₀))
    rw [zero_sub, mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖x₀‖] with x hx
    have hne : x ≠ x₀ := by rintro rfl; exact lt_irrefl _ hx
    have hne' : x - x₀ ≠ 0 := sub_ne_zero.2 hne
    rw [hg x hne]
    simp only [Function.comp]
    field_simp
    ring
  have key := h.residue hd hL hs
  rw [show (2 : ℂ) * π * I * -R = -(2 * π * I * R) by ring] at key
  rw [← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs0 : 0 ≤ s j := by linarith [(hs j).1]
  have hsA := sphere_sub_ann (hs j).1 (hs j).2
  have hne : ∀ ζ ∈ sphere (0 : ℂ) (s j), ψ j ζ - x₀ ≠ 0 := fun ζ hζ =>
    sub_ne_zero.2 fun e => hx₀' j ⟨ζ, hsA hζ, e⟩
  have hw := (goalInner (K j) q (ψ j) h.one_lt (h.ring j) (s j) (hs j).1 (hs j).2).2.2 x₀ (hxE j)
  have hψ' := ((h.ring j).diff.deriv hU).continuousOn.mono hsA
  have hψ := (h.ring j).diff.continuousOn.mono hsA
  have hGc : ContinuousOn (fun ζ => G (ψ j ζ)) (sphere 0 (s j)) :=
    hG.continuousOn.comp hψ fun ζ hζ =>
      ⟨h.sub_dom j ⟨ζ, hsA hζ, rfl⟩, fun e => hne ζ hζ (sub_eq_zero.2 e)⟩
  have hi1 : CircleIntegrable (fun ζ => G (ψ j ζ) * deriv (ψ j) ζ) 0 (s j) :=
    (hGc.mul hψ').circleIntegrable hs0
  have hi2 : CircleIntegrable (fun ζ => R * (deriv (ψ j) ζ / (ψ j ζ - x₀))) 0 (s j) :=
    (continuousOn_const.mul (hψ'.div (hψ.sub continuousOn_const) hne)).circleIntegrable hs0
  have h5 : (∮ ζ in C(0, s j), g (ψ j ζ) * deriv (ψ j) ζ) =
      (∮ ζ in C(0, s j), G (ψ j ζ) * deriv (ψ j) ζ) -
        ∮ ζ in C(0, s j), R * (deriv (ψ j) ζ / (ψ j ζ - x₀)) := by
    rw [← circleIntegral.integral_sub hi1 hi2]
    refine circleIntegral.integral_congr hs0 fun ζ hζ => ?_
    simp only [hg _ (sub_ne_zero.1 (hne ζ hζ))]
    ring
  rw [h5, circleIntegral.integral_const_mul, hw, mul_zero, sub_zero]

end IGBlueprint.Lib.N30_1FinKoebe
