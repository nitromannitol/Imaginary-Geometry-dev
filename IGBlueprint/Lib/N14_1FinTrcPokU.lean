import IGBlueprint.Lib.N14_1FinTrcPokFac
import IGBlueprint.Lib.N14_1FinTrcFwdRdg

/-!
# The function on the half plane for one pocket

`flat`: a function `u` is replaced by a function which vanishes near each zero of `u`; the energy grows by an absolute factor.
`fold_sep`: a path of the closed half plane from `0` to `∞` separates the two rays. `gateU`: the function `U` of the gate lemma, `u ∘ h` on the side of the path on
which the cut is and `0` on the other side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open QuantumZipper (H)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Flat zeros -/

/-- **A function which vanishes near the zeros of `u`.** The factor `K` is absolute. -/
theorem flat : ∃ K : ℝ, 0 < K ∧ ∀ (u : ℂ → ℝ) (E : ℝ), Tfn u E → ∃ u' : ℂ → ℝ, Tfn u' (K * E) ∧ (∀ p, ext u p < 1 / 3 → ext u' p = 0) ∧
    ∀ p, ext u p = 1 → ext u' p = 1 := by
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hψ
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 : ∀ t : ℝ, t ≤ 1 / 3 → ψ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ t : ℝ, 2 / 3 ≤ t → ψ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hd : Continuous (deriv ψ) := hs.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  have hb : ∀ t, ‖deriv ψ t‖ ≤ max M 1 := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hM t ht).trans (le_max_left _ _)
    · have : deriv ψ t = 0 := by
        rcases not_and_or.1 ht with h | h
        · have : ψ =ᶠ[𝓝 t] fun _ => 0 := by filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs using h0 s (by linarith [show s < 0 from hs])
          rw [this.deriv_eq, deriv_const]
        · have : ψ =ᶠ[𝓝 t] fun _ => 1 := by filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs using h1 s (by linarith [show 1 < s from hs])
          rw [this.deriv_eq, deriv_const]
      rw [this, norm_zero]; exact zero_le_one.trans (le_max_right _ _)
  have hK : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨max M 1 ^ 2, by positivity, fun u E hu => ⟨ψ ∘ u, ⟨hs.comp hu.smooth, hu.supp.comp_left (h0 0 (by norm_num)), ?_⟩, fun p hp => ?_, fun p hp => ?_⟩⟩
  · have hdu : Differentiable ℝ u := hu.smooth.differentiable (by simp)
    have hi : Integrable (fun z => ‖fderiv ℝ u z‖ ^ 2) := by
      refine Continuous.integrable_of_hasCompactSupport ((hu.smooth.continuous_fderiv (by simp)).norm.pow 2) ?_
      exact (hu.supp.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
    calc ∫ z, ‖fderiv ℝ (ψ ∘ u) z‖ ^ 2 ≤ ∫ z, max M 1 ^ 2 * ‖fderiv ℝ u z‖ ^ 2 := by
          refine integral_mono_of_nonneg (.of_forall fun z => by positivity) (hi.const_mul _) (.of_forall fun z => ?_)
          have h2 : fderiv ℝ (ψ ∘ u) z = deriv ψ (u z) • fderiv ℝ u z :=
            (((hs.differentiable (by simp)) (u z)).hasDerivAt.comp_hasFDerivAt z (hdu z).hasFDerivAt).fderiv
          show ‖fderiv ℝ (ψ ∘ u) z‖ ^ 2 ≤ _
          show _ ≤ max M 1 ^ 2 * ‖fderiv ℝ u z‖ ^ 2
          rw [h2, norm_smul, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)) 2
      _ = max M 1 ^ 2 * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hu.cost (by positivity)
  · induction p using OnePoint.rec with
    | infty => rfl
    | coe z => exact h0 _ (le_of_lt hp)
  · induction p using OnePoint.rec with
    | infty => exact absurd (show (0 : ℝ) = 1 from hp) (by norm_num)
    | coe z => exact h1 _ (by rw [show u z = 1 from hp]; norm_num)

/-! ### The path separates the rays -/

/-- The reflection of the lower half plane. -/
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem fold_cont : Continuous fold := by
  have : fold = fun z : ℂ => (z.re : ℂ) + (|z.im| : ℝ) * Complex.I := funext fun z => (Complex.mk_eq_add_mul_I _ _)
  rw [this]; fun_prop

theorem fold_id {z : ℂ} (hz : 0 ≤ z.im) : fold z = z := Complex.ext rfl (abs_of_nonneg hz)

/-- The plane off the path and its reflection. -/
def offp (G : Set Sph) : Set ℂ := {z | pt (fold z) ∉ G}

variable {γ : ℝ → Sph} {j : Side} {b : ℝ}

theorem offp_open {G : Set Sph} (hG : IsClosed G) : IsOpen (offp G) :=
  hG.isOpen_compl.preimage (OnePoint.continuous_coe.comp fold_cont)

/-- **A path from `0` to `∞` separates the two rays.** -/
theorem fold_sep (hc : ContinuousOn γ I) (hm : MapsTo γ I (closure half)) (h0 : γ 0 = pt 0) (h1 : γ 1 = pole) (hb : b ∈ j.ray) {r : ℝ}
    (hr : r = 0 ∨ r ∈ j.opp.ray) : (r : ℂ) ∉ connectedComponentIn (offp (γ '' I)) (b : ℂ) := by
  intro hn
  have hG : IsClosed (γ '' I) := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hW := connectedComponentIn_subset _ _ hn
  rcases hr with rfl | hr
  · refine hW ⟨0, i0, ?_⟩
    rw [h0, fold_id (by simp)]; simp
  have hbW : (b : ℂ) ∈ offp (γ '' I) := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hn; exact hn
  have hV : IsOpen (connectedComponentIn (offp (γ '' I)) (b : ℂ)) := (offp_open hG).connectedComponentIn
  have hj : JoinedIn (connectedComponentIn (offp (γ '' I)) (b : ℂ)) b r :=
    (hV.isConnected_iff_isPathConnected.1 ⟨⟨_, hn⟩, isPreconnected_connectedComponentIn⟩).joinedIn _ (mem_connectedComponentIn hbW) _ hn
  let δ := hj.somePath
  -- the path up to its first visit of `∞`
  have cT : IsCompact (I ∩ γ ⁻¹' {pole}) := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨T, ⟨hTI, hT⟩, hTm⟩ := cT.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hT : γ T = pole := hT
  have hTpos : 0 < T := lt_of_le_of_ne hTI.1 fun h => by rw [← h, h0] at hT; exact OnePoint.coe_ne_infty _ hT
  have hsub : Ico 0 T ⊆ I := fun t ht => ⟨ht.1, ht.2.le.trans hTI.2⟩
  have cδ : Continuous fun s => pt (fold (δ s)) := OnePoint.continuous_coe.comp (fold_cont.comp δ.continuous)
  have hM : ∀ x y : ℝ, (x = b ∧ y = r) ∨ (x = r ∧ y = b) → x < 0 → 0 < y → False := by
    intro x y hxy hx hy
    refine N67_2Fin.no_cross (M := range fun s => pt (fold (δ s))) (S := γ '' Ico 0 T) (a := x) (y := 0) (b := y) (isCompact_range cδ).isClosed
      (isPreconnected_range cδ) ?_ ?_ (isPreconnected_Ico.image _ (hc.mono hsub)) ?_ ?_ ?_ ?_ ?_ ?_ ⟨0, ⟨le_rfl, hTpos⟩, by rw [h0, realPt_zero]⟩ hx hy
    · rintro _ ⟨s, rfl⟩; exact closed_pt (abs_nonneg _)
    · rintro ⟨s, e⟩; exact OnePoint.coe_ne_infty _ e
    · rintro _ ⟨t, ht, rfl⟩; exact hm (hsub ht)
    · rintro ⟨t, ht, e⟩; exact (hTm ⟨hsub ht, e⟩).not_gt ht.2
    · have h2 : γ T ∈ closure (γ '' Ico 0 T) := ((hc T hTI).mono hsub).mem_closure_image (by
        rw [closure_Ico hTpos.ne]; exact ⟨hTpos.le, le_rfl⟩)
      rwa [hT] at h2
    · refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨s, e⟩
      exact connectedComponentIn_subset _ _ (hj.somePath_mem s) ⟨t, hsub ht, e.symm⟩
    · rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨0, by simp only [δ, Path.source]; rw [fold_id (by simp)]; rfl⟩
      · exact ⟨1, by simp only [δ, Path.target]; rw [fold_id (by simp)]; rfl⟩
    · rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨1, by simp only [δ, Path.target]; rw [fold_id (by simp)]; rfl⟩
      · exact ⟨0, by simp only [δ, Path.source]; rw [fold_id (by simp)]; rfl⟩
  cases j <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hb hr
  · exact hM b r (.inl ⟨rfl, rfl⟩) (by linarith) (by linarith)
  · exact hM r b (.inr ⟨rfl, rfl⟩) (by linarith) (by linarith)

/-! ### Connected pieces of the boundary -/

/-- The points of a ray beyond a distance, with `∞`. -/
theorem tail_conn (j : Side) (ρ : ℝ) : IsPreconnected (insert pole (realPt '' {x | x ∈ j.ray ∧ ρ ≤ |x|})) := by
  have hO : {x : ℝ | x ∈ j.ray ∧ ρ ≤ |x|} = (fun t => j.sign * t) '' {t | 0 < t ∧ ρ ≤ t} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨j.sign * x, ⟨h1, ?_⟩, by cases j <;> simp [Side.sign]⟩
      cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at h1 ⊢
      · rw [abs_of_neg (by linarith)] at h2; linarith
      · rw [abs_of_pos (by linarith)] at h2; linarith
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq]
      · exact ⟨by linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
      · exact ⟨by linarith, by rw [abs_of_pos (by linarith)]; linarith⟩
  have h1 : IsPreconnected (realPt '' {x | x ∈ j.ray ∧ ρ ≤ |x|}) := by
    rw [hO, ← image_comp]
    have h2 : IsPreconnected {t : ℝ | 0 < t ∧ ρ ≤ t} := ((convex_Ioi (0 : ℝ)).inter (convex_Ici ρ)).isPreconnected
    exact h2.image _ (Och.cont_real.comp (by fun_prop)).continuousOn
  refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine mem_closure_iff_nhds.2 fun O hO' => ?_
  obtain ⟨R, -, h3⟩ := N15_3Acc.far_of_nhds_pole hO'
  have h4 : 0 < max (max R ρ) 0 + 1 := by positivity
  have h5 : |j.sign * (max (max R ρ) 0 + 1)| = max (max R ρ) 0 + 1 := by cases j <;> simp only [Side.sign] <;> [rw [neg_one_mul, abs_neg]; rw [one_mul]] <;> exact abs_of_pos h4
  refine ⟨realPt (j.sign * (max (max R ρ) 0 + 1)), h3 _ ?_, ⟨_, ⟨?_, ?_⟩, rfl⟩⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, h5]; linarith [le_max_left (max R ρ) 0, le_max_left R ρ]
  · show 0 < j.sign * (j.sign * _); cases j <;> simp only [Side.sign] <;> linarith
  · rw [h5]; linarith [le_max_left (max R ρ) 0, le_max_right R ρ]

/-- The closed ray of the side `j`. -/
def cray (j : Side) : Set Sph := insert (pt 0) (insert pole (realPt '' {x | x ∈ j.ray ∧ 0 ≤ |x|}))

theorem cray_conn (j : Side) : IsPreconnected (cray j) := by
  refine (tail_conn j 0).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine closure_mono (subset_insert _ _) (mem_closure_iff_nhds.2 fun O hO' => ?_)
  have h1 : realPt ⁻¹' O ∈ 𝓝 (0 : ℝ) := Och.cont_real.continuousAt (by rw [realPt_zero]; exact hO')
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨realPt (j.sign * (ε / 2)), h2 ?_, ⟨_, ⟨?_, abs_nonneg _⟩, rfl⟩⟩
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]
    cases j <;> simp only [Side.sign] <;> [rw [neg_one_mul, abs_neg]; rw [one_mul]] <;> rw [abs_of_pos (by linarith)] <;> linarith
  · show 0 < j.sign * (j.sign * _); cases j <;> simp only [Side.sign] <;> linarith

theorem cray_real {j : Side} {p : Sph} (hp : p ∈ cray j) : p = pole ∨ ∃ r, p = realPt r ∧ (r = 0 ∨ r ∈ j.ray) := by
  rcases hp with rfl | rfl | ⟨x, hx, rfl⟩
  · exact .inr ⟨0, realPt_zero.symm, .inl rfl⟩
  · exact .inl rfl
  · exact .inr ⟨x, rfl, .inr hx.1⟩

end IGBlueprint.Lib.N14_1FinTrcPok
