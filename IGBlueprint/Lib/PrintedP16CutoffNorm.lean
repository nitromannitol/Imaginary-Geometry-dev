import IGBlueprint.Lib.PrintedP16CutoffK3

/-!
# Components cut off by the path: the normalizing automorphism of the disk

`norm e F t` is an automorphism of the closed disk. `psi_not_rest`: the chart map does not meet the
rest of the path. `restOff_of` is the piece `RestOff`: by `K5` the normalized rest of the path stays
away from each point of the disk and from each good point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace)

/-- The automorphism of the disk which sends `a` to `0`, turned by `o`. -/
def aut (o a y : ℂ) : ℂ := o * ((y - a) / (1 - conj a * y))

theorem aut_den {a y : ℂ} (ha : ‖a‖ < 1) (hy : ‖y‖ ≤ 1) : 1 - conj a * y ≠ 0 := fun h => by
  have h1 : ‖conj a * y‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg y]

/-- The identity behind all facts on the automorphism. -/
theorem aut_sq (a y : ℂ) :
    ‖1 - conj a * y‖ ^ 2 - ‖y - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem norm_aut {o a y : ℂ} (ho : ‖o‖ = 1) : ‖aut o a y‖ = ‖y - a‖ / ‖1 - conj a * y‖ := by
  rw [aut, norm_mul, ho, one_mul, norm_div]

theorem aut_lt {o a y : ℂ} (ho : ‖o‖ = 1) (ha : ‖a‖ < 1) (hy : ‖y‖ < 1) : ‖aut o a y‖ < 1 := by
  have h0 := norm_pos_iff.2 (aut_den ha hy.le)
  rw [norm_aut ho, div_lt_one h0]
  refine lt_of_pow_lt_pow_left₀ 2 h0.le (sub_pos.1 ?_)
  rw [aut_sq]
  have h1 := norm_nonneg a
  have h2 := norm_nonneg y
  exact mul_pos (by nlinarith) (by nlinarith)

theorem aut_one {o a y : ℂ} (ho : ‖o‖ = 1) (ha : ‖a‖ < 1) (hy : ‖y‖ = 1) : ‖aut o a y‖ = 1 := by
  have h0 := norm_pos_iff.2 (aut_den ha hy.le)
  rw [norm_aut ho, div_eq_one_iff_eq h0.ne']
  have h := aut_sq a y
  rw [hy] at h
  exact (sq_eq_sq₀ (norm_nonneg _) h0.le).1 (by linarith)

theorem aut_injOn {o a : ℂ} (ho : ‖o‖ = 1) (ha : ‖a‖ < 1) : InjOn (aut o a) (closedBall 0 1) := by
  intro x hx y hy h
  have ho0 : o ≠ 0 := norm_ne_zero_iff.1 (by rw [ho]; exact one_ne_zero)
  have h1 := mul_left_cancel₀ ho0 h
  rw [div_eq_div_iff (aut_den ha (mem_closedBall_zero_iff.1 hx))
    (aut_den ha (mem_closedBall_zero_iff.1 hy))] at h1
  have h2 : (x - y) * (1 - conj a * a) = 0 := by linear_combination h1
  have h3 : (1 - conj a * a) ≠ 0 := aut_den ha ha.le
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3)

theorem aut_differentiableAt {o a y : ℂ} (ha : ‖a‖ < 1) (hy : ‖y‖ ≤ 1) :
    DifferentiableAt ℂ (aut o a) y := by
  have h := aut_den ha hy
  unfold aut
  fun_prop (disch := assumption)

/-- The normalizing map is such an automorphism. -/
theorem AtCut.norm_aut {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    ∃ o a : ℂ, ‖o‖ = 1 ∧ ‖a‖ < 1 ∧ a = psi e F t 0 ∧ norm e F t = aut o a := by
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have hd : deriv (psi e F t) 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball
    (h.psi_diff ht) (h.psi_inj ht) h0
  refine ⟨_, _, ?_, (h.psi_mem ht h0).1.1, rfl, rfl⟩
  rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.2 hd)

/-- The cut-off component does not meet the rest of the path. -/
theorem AtCut.psi_not_rest {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S)
    {x : ℂ} (hx : x ∈ D) : psi e F t x ∉ rest e t S := fun hr => by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.psi_mem ht hx
  obtain ⟨w, hw, hwe⟩ := ((k2 e F S t h ht).2.2.2.1 _ (mem_D.2 h1)).1 hr
  rw [← N24_3Fin.mapOf_trace h.1 ht.le, (hull_trace h.1 ht.le).mapOf_eq h1.le h2, h3] at hwe
  have hwF : w = F x := OnePoint.coe_injective hwe
  obtain ⟨-, V', hV, hF, -⟩ := h
  have hxV : F x ∈ V' := hF.2.2.2 ▸ mem_image_of_mem F hx
  obtain ⟨⟨z, -, hVz⟩, -⟩ := hV
  exact (hVz ▸ connectedComponentIn_subset _ _ : V' ⊆ e.outside S) hxV (hwF ▸ hw)

/-- A boundary value of the normalized map at a good point is off the normalized rest. -/
theorem AtCut.hmap_not_rest {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S)
    {Z y : ℂ} (hZ : Z ∈ good e F S t) (hy : Tendsto (hmap e F t) (𝓝[D] Z) (𝓝 y)) :
    y ∉ norm e F t '' rest e t S := by
  obtain ⟨hZc, N, G, hN, hZN, hG, hE, hG1, hoff⟩ := hZ
  obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut ht
  have h1 : ‖G Z‖ = 1 := mem_sphere_zero_iff_norm.1 (hG1 Z ⟨hZN, hZc⟩)
  have := neBot_circle hZc
  have hy' : y = norm e F t (G Z) := by
    refine tendsto_nhds_unique hy ?_
    rw [hna]
    refine (((aut_differentiableAt ha h1.le).continuousAt.tendsto).comp
      (tendsto_ext hN hG hE hZN)).congr fun x => ?_
    rw [Function.comp_apply, hmap, hna]
  rintro ⟨p, hp, hpy⟩
  have hp1 : p ∈ closedBall (0 : ℂ) 1 := by
    rw [← N24_3Fin.closure_D]; exact (k2 e F S t h ht).2.2.1 hp
  rw [hy', hna] at hpy
  exact hoff (aut_injOn ho ha hp1 (mem_closedBall_zero_iff.2 h1.le) hpy ▸ hp)

theorem AtCut.hmap_mem_rest {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    Disjoint (hmap e F t '' D) (norm e F t '' rest e t S) := by
  obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut ht
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, hpx⟩
  have hp1 : p ∈ closedBall (0 : ℂ) 1 := by
    rw [← N24_3Fin.closure_D]; exact (k2 e F S t h ht).2.2.1 hp
  rw [hmap, hna] at hpx
  have := aut_injOn ho ha hp1 (mem_closedBall_zero_iff.2 (h.psi_mem ht hx).1.1.le) hpx
  exact h.psi_not_rest ht hx (this ▸ hp)

/-- The normalized rest of the path is a continuum in the closed disk. -/
theorem AtCut.norm_rest {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    IsCompact (norm e F t '' rest e t S) ∧ IsConnected (norm e F t '' rest e t S) ∧
      norm e F t '' rest e t S ⊆ closedBall 0 1 := by
  obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut ht
  obtain ⟨h1, h2, h3, -⟩ := k2 e F S t h ht
  rw [N24_3Fin.closure_D] at h3
  have hc : ContinuousOn (norm e F t) (rest e t S) := by
    rw [hna]
    exact fun y hy => (aut_differentiableAt ha
      (mem_closedBall_zero_iff.1 (h3 hy))).continuousAt.continuousWithinAt
  refine ⟨h1.image_of_continuousOn hc, h2.image _ hc, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [hna, mem_closedBall_zero_iff]
  rcases (mem_closedBall_zero_iff.1 (h3 hy)).lt_or_eq with hlt | heq
  · exact (aut_lt ho ha hlt).le
  · exact (aut_one ho ha heq).le

theorem restOff_of (h5 : K5) : RestOff := by
  intro e F S t₀ h ht₀ Z hZ
  obtain ⟨N, hN, -, -, hev⟩ := h5 e F S t₀ h ht₀ Z hZ
  refine ⟨N, hN, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htS
  refine disjoint_left.2 fun y hy hyN => ?_
  rcases (mem_closedBall_zero_iff.1 ((h.norm_rest htS).2.2 hy)).lt_or_eq with hlt | heq
  · exact disjoint_left.1 (h.hmap_mem_rest htS) (ht.1 ⟨hyN, mem_D.2 hlt⟩) hy
  · obtain ⟨Z', hZ', hlim⟩ := ht.2 y ⟨hyN, mem_sphere_zero_iff_norm.2 heq⟩
    exact h.hmap_not_rest htS hZ' hlim hy

end IGBlueprint.PrintedIV.Cutoff
