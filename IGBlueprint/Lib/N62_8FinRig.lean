import IGBlueprint.Lib.N62_8FinRigCmp
import IGBlueprint.Lib.N4_1Final

/-!
# Node 62.8: `RigidStep`

The set is the intersection of three Borel sets which are full for every ready word: the set of `N62_4.exists_chart_uniform`, on which
the path is a function of the field in almost every random chart, `exists_read_carrier` and `exists_path_carrier`.
`rigid_pair`: two samples of it whose fields agree through a real germ `G` are compared in the charts `R • z` and `G (R • z)` of
the unit disc by `N62_4.actual_common_chart_launch`; `clock_of_launch` turns the common segment into the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw

variable {k : ℝ}

theorem hCap_sub (r : ℝ) : hCap r ≤ hWin := fun z hz => by
  have h1 : z ∈ points (hCap r) := hz
  rw [cap_pts] at h1
  exact h1.1

/-- The two fields agree in the charts of the unit disc. -/
theorem field_unit {g₁ g₂ : HField} {G ϑ : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hGd : DifferentiableOn ℂ G (ball 0 R))
    (hGi : InjOn G (ball 0 R)) (hGH : MapsTo G (halfDisk R) H) (hϑd : DifferentiableOn ℂ ϑ (ball 0 R))
    (hf : restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im) (chi k) g₂) :
    coordField (hCap 1) (fun z => (R : ℂ) * z) (fun _ => (((Real.log R : ℝ) : ℂ)).im) (chi k) g₁ =
      coordField (hCap 1) (fun z => G (R * z)) (fun z => (ϑ (R * z) + ((Real.log R : ℝ) : ℂ)).im) (chi k) g₂ := by
  have hV : points (hCap R) = halfDisk R := cap_pts R
  have hW : points (hCap 1) = halfDisk 1 := cap_pts 1
  have hVB : points (hCap R) ⊆ ball 0 R := by rw [hV]; exact inter_subset_right
  refine composite_field_read (V := hCap R) (W := hCap 1) (L₁ := fun z => z) (L₂ := G) (R := fun z => (R : ℂ) * z)
    (θ₁ := fun _ => 0) (θ₂ := fun z => (ϑ z).im) (a := fun _ => 0) differentiableOn_id (injOn_id _) (fun z hz => hCap_sub R hz)
    (hGd.mono hVB) (hGi.mono hVB) (fun z hz => hGH (hV ▸ hz)) (by fun_prop) (fun z _ z' _ h => ?_) (fun z hz => ?_)
    continuousOn_const (Complex.continuous_im.comp_continuousOn (hϑd.continuousOn.mono hVB)) continuousOn_const ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun z _ => by simp) (fun z _ => by simp)
  · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h
  · rw [hW] at hz
    rw [hV]
    have h1 : 0 < z.im := hz.1
    have h2 := mem_ball_zero_iff.1 hz.2
    refine ⟨show 0 < ((R : ℂ) * z).im by rw [Complex.im_ofReal_mul]; exact mul_pos hR h1, mem_ball_zero_iff.2 ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR h2
  · rw [← hf, ← N21_2.pullAdd_id_restrict (hCap_sub R)]
    unfold coordField
    simp only [mul_zero]
    rfl

/-- **Two samples compared through a real germ.** -/
theorem rigid_pair {U : Set Sample} (hready : ∀ p ∈ U, p.1.ready) (hgo : ∀ p ∈ U, Goes p.1 p.2.1)
    {Γ : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
    {Λ : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
    (hT : ∀ p ∈ U, ∀ᵐ x ∂gauss, ∀ i, (p.1, x) ∈ diskCodeValid ChartCodeGood primCode i →
      Γ i (openingWord p.1, E i (x, p.2.2)) = Λ i (x, p.2.1))
    (hC : ∀ i x (L : Launch), L.valid (diskRadiiNest i) →
      EqOn (primCode x) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z => (logCode x z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z ∈ closure (onSphere (diskRadiiNest i).outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun u => pt (primCode x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      (∀ c, c.start = pt 0 → c.trace ⊆ closure half → Λ i (x, c) = L.segment (diskRadiiNest i) c) ∧
        ∀ h, E i (x, h) = L.localField (diskRadiiNest i) k h) : Rigid k U := by
  intro w₁ w₂ c₁ c₂ g₁ g₂ h1 h2 hW G ϑ R hR hGd hGi hG0 hGH hϑd hϑe hre hcl₁ hcl₂ hf r hr
  obtain ⟨a1, a2, a3, a4⟩ := hgo _ h1
  obtain ⟨b1, b2, b3, -⟩ := hgo _ h2
  dsimp only at a1 a2 a3 a4 b1 b2 b3
  obtain ⟨q, hq, hqR⟩ := exists_rat_btwn hr.2
  have hq0 : (0 : ℝ) < q := hr.1.trans hq
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hn : ∀ z : ℂ, ‖(R : ℂ) * z‖ = R * ‖z‖ := fun z => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hm : MapsTo (fun z : ℂ => (R : ℂ) * z) (ball 0 1) (ball 0 R) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [hn]; exact mul_lt_of_lt_one_right hR hz
  have hmH : MapsTo (fun z : ℂ => (R : ℂ) * z) (halfDisk 1) (halfDisk R) := fun z hz =>
    ⟨show 0 < ((R : ℂ) * z).im by rw [Complex.im_ofReal_mul]; exact mul_pos hR hz.1, hm hz.2⟩
  have hmi : InjOn (fun z : ℂ => (R : ℂ) * z) (ball 0 1) := fun z _ z' _ h => mul_left_cancel₀ hRC h
  have hx : ∀ u : ℝ, |u| < 1 → |R * u| < R := fun u hu => by
    rw [abs_mul, abs_of_pos hR]; exact mul_lt_of_lt_one_right hR hu
  have hlogR : Complex.exp ((Real.log R : ℝ) : ℂ) = R := by rw [← Complex.ofReal_exp, Real.exp_log hR]
  have hθ₂d : DifferentiableOn ℂ (fun z => ϑ (R * z) + ((Real.log R : ℝ) : ℂ)) (ball 0 1) :=
    (hϑd.comp (by fun_prop) hm).add_const _
  obtain ⟨i, X, A, B, hA, hB, hseg, hAe, hBe, hcov, hX, hXg⟩ := actual_common_chart_launch (k := k) (hready _ h1) (hready _ h2)
    a1 b1 a2 b2 (h₁ := g₁) (h₂ := g₂) hW (hT _ h1) (hT _ h2) hC (L₁ := fun z => (R : ℂ) * z) (L₂ := fun z => G (R * z))
    (θ₁ := fun _ => ((Real.log R : ℝ) : ℂ)) (θ₂ := fun z => ϑ (R * z) + ((Real.log R : ℝ) : ℂ))
    (by fun_prop) (hGd.comp (by fun_prop) hm) hmi (hGi.comp hmi hm) (mul_zero _) (by rw [mul_zero, hG0])
    (fun z hz => (hmH hz).1) (fun z hz => hGH (hmH hz)) (differentiableOn_const _) hθ₂d
    (fun z _ => by rw [hlogR, deriv_const_mul_field]; simp)
    (fun z hz => by
      have h3 : HasDerivAt (fun z : ℂ => (R : ℂ) * z) R z := by simpa using (hasDerivAt_id z).const_mul (R : ℂ)
      have h4 := ((hGd.differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt.comp z h3).deriv
      rw [Complex.exp_add, hlogR, hϑe _ (hm hz)]; exact h4.symm)
    (real_jets (differentiableOn_const _) fun x _ => Complex.ofReal_im _)
    (real_jets hθ₂d fun x hx' => by
      have := (hre (R * x) (hx x hx')).2
      push_cast at this
      rw [Complex.add_im, this, Complex.ofReal_im, add_zero])
    (fun s y hy u hu he => hcl₁ s y hy (by
      rw [he, Complex.re_ofReal_mul, Complex.ofReal_re]; exact hx u (abs_lt.2 hu)))
    (fun s y hy u hu he => hcl₂ s y hy (R * u) (hx u (abs_lt.2 hu)) (by rw [he]; push_cast; rfl))
    (field_unit hR hGd hGi hGH hϑd hf) (r := q / R) (by positivity) ((div_lt_one hR).2 hqR)
  have ha0 : (0 : ℝ) < i.1.1 := by exact_mod_cast i.2.1
  have hac : (i.1.1 : ℝ) < i.1.2.2 := by exact_mod_cast i.2.2.1.trans i.2.2.2.1
  have hc1 : (i.1.2.2 : ℝ) < 1 := by exact_mod_cast i.2.2.2.2
  have hval : ∀ p ∈ closure (onSphere (diskRadiiNest i).outer.inside), value p ∈ ball (0 : ℂ) 1 := by
    change ∀ p ∈ closure (onSphere (hCap (i.1.2.2 : ℝ))), _
    rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi (ha0.trans hac)]
    rintro _ ⟨u, hu, rfl⟩
    exact mem_ball_zero_iff.2 (hu.2.trans_lt hc1)
  refine clock_of_launch (diskRadiiNest_valid i) hA hB a1 b1 a2 b2 a3 b3 hseg hr.1 hGd.continuousOn hGi hG0
    (fun p hp => ⟨_, hm (hX.mapsTo (hval p hp)), hAe hp, hBe hp⟩) (fun p hp z hz => ?_) fun z hz => ?_
  · have hpK : p ∈ closure (onSphere (diskRadiiNest i).outer.inside) := by
      apply N4_1.closure_inner_subset (diskRadiiNest_valid i)
      apply frontier_subset_closure
      rw [N4_1.frontier_of_valid (diskRadiiNest_valid i).1]
      exact Or.inl hp
    have h3 := hAe hpK
    rw [hz] at h3
    have h4 : z = (R : ℂ) * primCode X (value p) := OnePoint.coe_injective h3
    change p ∈ (N6_3Nest.arc (i.1.1 : ℝ)).trace at hp
    obtain ⟨u, -, hu⟩ := N6_3Nest.mem_arc_trace hp
    have hvn : ‖value p‖ = (i.1.1 : ℝ) := by rw [hu]; exact N6_3Nest.norm_arcF ha0.le u
    have h5 : (q : ℝ) / R < ‖primCode X (value p)‖ := by
      by_contra hn'
      obtain ⟨v, hv, he⟩ := hcov (mem_closedBall_zero_iff.2 (not_lt.1 hn'))
      have h6 := hXg.2.injOn (ball_subset_ball (hac.trans hc1).le hv) (hval p hpK) he
      rw [mem_ball_zero_iff, h6, hvn] at hv
      exact lt_irrefl _ hv
    rw [h4, hn]
    exact hq.trans ((div_lt_iff₀' hR).1 h5)
  · rcases a4 with h3 | h3
    · rw [hz] at h3; exact absurd h3 (OnePoint.coe_ne_infty z)
    · have h4 := h3 q fun s y hy hyI => hcl₁ s y hy ((abs_le.2 hyI).trans_lt hqR)
      rw [hz] at h4
      exact hq.trans_le h4

/-- **Step 1.** -/
theorem rigidStep (hk : flowing k) : RigidStep k := by
  obtain ⟨Γ, Λ, E, U, hU, hUr, hUf, hT, hC⟩ := exists_chart_uniform hk.1 (N4_1Final.n4_1 k hk.1).1
  obtain ⟨S₁, h1, h2⟩ := exists_read_carrier hk.1
  obtain ⟨S₂, h3, h4⟩ := exists_path_carrier ⟨hk.1, hk.2.le⟩
  refine ⟨U ∩ (S₁ ∩ S₂), ⟨hU.inter (h1.1.inter h3.1), fun p hp => hUr p hp.1, fun w hw => ?_⟩,
    rigid_pair (fun p hp => hUr p hp.1) (fun p hp => h4 p hp.2.2) (fun p hp => hT p hp.1) hC, fun p hp => h2 p hp.2.1⟩
  filter_upwards [hUf w hw, h1.2.2 w hw, h3.2.2 w hw] with z a b c using ⟨a, b, c⟩

end IGBlueprint.Lib.N62_8Fin
