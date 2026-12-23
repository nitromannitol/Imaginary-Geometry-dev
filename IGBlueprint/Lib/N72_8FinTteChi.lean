import IGBlueprint.Lib.N72_8FinTteStr
import IGBlueprint.Lib.N72_8FinTteOrd
import IGBlueprint.Lib.N37_4FinBda
import IGBlueprint.Lib.N4_1Refl

/-!
# Node 72.8, `TubeExists`: the map from the half-plane to the starlike domain

`exists_chi`: the closed half-plane goes to the closed starlike domain without one boundary point `w`, which is the value at infinity; the root goes to a given boundary point.
`flat_loc`: an injective map of the closed half-plane with real values on an open set of real points is holomorphic there, with a positive derivative.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn.Tte

open IGBlueprint IGBlueprint.Lib.N37_4Fin.Bd

variable {A : Set ℂ} {ε : ℝ}

theorem bom_real {q : ℂ} (hq : ‖q‖ = 1) (x : ℝ) : ‖bom q x‖ = 1 := by
  have h1 : ‖(x : ℂ) - Complex.I‖ = ‖(x : ℂ) + Complex.I‖ := by
    rw [← Complex.norm_conj ((x : ℂ) + Complex.I)]; simp [sub_eq_add_neg]
  have h2 : (x : ℂ) + Complex.I ≠ 0 := im_ne (by simp)
  rw [bom, norm_div, norm_mul, hq, one_mul, h1, div_self (norm_ne_zero_iff.2 h2)]

theorem bom_ne {q z : ℂ} (hq : q ≠ 0) (hz : z + Complex.I ≠ 0) : bom q z ≠ q := fun h => by
  rw [bom, div_eq_iff hz] at h
  have h1 := mul_left_cancel₀ hq h
  have h2 := congrArg Complex.im h1
  simp only [Complex.sub_im, Complex.add_im, Complex.I_im] at h2
  linarith

theorem bom_lim (q : ℂ) : Tendsto (bom q) (Bornology.cobounded ℂ ⊓ 𝓟 Pc) (𝓝 q) := by
  have h1 : Tendsto (fun z : ℂ => q - 2 * Complex.I * q * (z + Complex.I)⁻¹) (Bornology.cobounded ℂ) (𝓝 (q - 2 * Complex.I * q * 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
    refine Filter.tendsto_inv₀_cobounded.comp ?_
    exact tendsto_add_const_cobounded _
  rw [mul_zero, sub_zero] at h1
  refine (h1.mono_left inf_le_left).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self Pc)] with z hz
  have h2 : z + Complex.I ≠ 0 := im_ne hz
  rw [bom]; field_simp; ring

/-- **The map to the starlike domain.** -/
theorem exists_chi (hne : A.Nonempty) (hs : A ⊆ sphere 0 1) (hε : 0 < ε) (hε1 : ε < 1) {w a : ℂ} (hw : sg A ε w = 1) (ha : sg A ε a = 1) (haw : a ≠ w) :
    ∃ χ : ℂ → ℂ, ContinuousOn χ Pc ∧ InjOn χ Pc ∧ DifferentiableOn ℂ χ H ∧ χ '' H = Str A ε ∧ (∀ x : ℝ, sg A ε (χ x) = 1 ∧ χ x ≠ w) ∧
      (∀ v, sg A ε v = 1 → v ≠ w → ∃ x : ℝ, χ x = v) ∧ Tendsto χ (Bornology.cobounded ℂ ⊓ 𝓟 Pc) (𝓝 w) ∧ χ 0 = a := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := star_map hne hs hε hε1
  have hsph : ∀ v, sg A ε v = 1 → ∃ u : ℂ, ‖u‖ = 1 ∧ φ u = v := fun v hv => by
    obtain ⟨u, hu, e⟩ : v ∈ φ '' sphere 0 1 := by rw [h5]; exact hv
    exact ⟨u, mem_sphere_zero_iff_norm.1 hu, e⟩
  obtain ⟨q, hq, rfl⟩ := hsph w hw
  obtain ⟨u, hu, rfl⟩ := hsph a ha
  have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at hq; exact zero_ne_one hq
  have hmr : ∀ v : ℂ, ‖v‖ = 1 → v ≠ q → ((mob q v).re : ℂ) = mob q v := fun v hv hne => Complex.ext (by simp) (by
    rw [Complex.ofReal_im, mob_im hq hne, hv]; simp)
  have huq : u ≠ q := fun h => haw (by rw [h])
  let y₀ : ℝ := (mob q u).re
  have hP : ∀ z ∈ Pc, z + y₀ ∈ Pc := fun z hz => by
    have hz : 0 ≤ z.im := hz
    show 0 ≤ (z + y₀).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  have hHH : ∀ z ∈ H, z + y₀ ∈ H := fun z hz => by
    have hz : 0 < z.im := hz
    show 0 < (z + y₀).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  have hPb : ∀ z ∈ Pc, bom q z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rcases eq_or_lt_of_le (show 0 ≤ z.im from hz) with h | h
    · have : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
      rw [this]; exact mem_closedBall_zero_iff.2 (bom_real hq _).le
    · exact ball_subset_closedBall (bom_mem hq h)
  have hI : ∀ z ∈ Pc, z + Complex.I ≠ 0 := fun z hz => im_ne hz
  have hsh : Continuous fun z : ℂ => z + y₀ := continuous_id.add continuous_const
  refine ⟨fun z => φ (bom q (z + y₀)), ?_, ?_, ?_, ?_, fun x => ⟨?_, ?_⟩, fun v hv hne => ?_, ?_, ?_⟩
  · exact (h1.comp ((bom_diff q).continuousOn.mono hI) hPb).comp hsh.continuousOn hP
  · intro z hz z' hz' e
    have e1 := h2 (hPb _ (hP z hz)) (hPb _ (hP z' hz')) e
    have e2 := congrArg (mob q) e1
    rw [mob_bom hq0 (hI _ (hP z hz)), mob_bom hq0 (hI _ (hP z' hz'))] at e2
    exact add_right_cancel e2
  · exact (h3.comp ((bom_diff q).mono fun z hz => hI z (H_sub_Pc hz)) fun z hz => bom_mem hq hz).comp (differentiable_id.add_const _).differentiableOn hHH
  · rw [← h4]; ext v; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, bom_mem hq (hHH z hz), rfl⟩
    · rintro ⟨u', hu', rfl⟩
      have h6 : u' ≠ q := fun h => by rw [h, mem_ball_zero_iff, hq] at hu'; exact lt_irrefl _ hu'
      refine ⟨mob q u' - y₀, ?_, by dsimp only; rw [sub_add_cancel, bom_mob hq0 h6]⟩
      show 0 < (mob q u' - y₀).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, mob_im hq h6]
      have h7 : ‖u'‖ < 1 := mem_ball_zero_iff.1 hu'
      have h8 : 0 < ‖q - u'‖ := norm_pos_iff.2 (sub_ne_zero.2 h6.symm)
      have h9 : 0 < 1 - ‖u'‖ ^ 2 := by nlinarith [norm_nonneg u']
      positivity
  · have : φ (bom q ((x + y₀ : ℝ) : ℂ)) ∈ φ '' sphere 0 1 := ⟨_, mem_sphere_zero_iff_norm.2 (bom_real hq _), rfl⟩
    rw [h5, Complex.ofReal_add] at this; exact this
  · intro e
    have hx : (x : ℂ) + y₀ ∈ Pc := hP _ (by simp [Pc])
    exact bom_ne hq0 (hI _ hx) (h2 (hPb _ hx) (mem_closedBall_zero_iff.2 hq.le) e)
  · obtain ⟨u', hu', rfl⟩ := hsph v hv
    have h6 : u' ≠ q := fun h => hne (by rw [h])
    refine ⟨(mob q u').re - y₀, ?_⟩
    dsimp only
    rw [Complex.ofReal_sub, sub_add_cancel, hmr u' hu' h6, bom_mob hq0 h6]
  · have k1 : Tendsto (fun z : ℂ => z + y₀) (Bornology.cobounded ℂ ⊓ 𝓟 Pc) (Bornology.cobounded ℂ ⊓ 𝓟 Pc) := by
      refine tendsto_inf.2 ⟨(tendsto_add_const_cobounded _).mono_left inf_le_left, tendsto_principal.2 ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self Pc)] with z hz using hP z hz
    have k2 : Tendsto (bom q) (Bornology.cobounded ℂ ⊓ 𝓟 Pc) (𝓝[closedBall 0 1] q) := by
      refine tendsto_nhdsWithin_iff.2 ⟨bom_lim q, ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self Pc)] with z hz using hPb z hz
    exact ((h1 q (mem_closedBall_zero_iff.2 hq.le)).tendsto.comp k2).comp k1
  · dsimp only
    rw [zero_add, hmr u hu huq, bom_mob hq0 huq]

/-- **The flat points.** -/
theorem flat_loc {ψ : ℂ → ℂ} {J : Set ℝ} (hc : ContinuousOn ψ Pc) (hi : InjOn ψ Pc) (hm : MapsTo ψ H H) (hd : DifferentiableOn ℂ ψ H) (hJ : IsOpen J)
    (hr : ∀ x ∈ J, (ψ x).im = 0) {x : ℝ} (hx : x ∈ J) :
    (∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (x : ℂ) r) ∧ EqOn ψ g (Pc ∩ ball (x : ℂ) r) ∧ deriv g x ≠ 0) ∧ ∃ c : ℝ, 0 < c ∧ derivWithin ψ Pc x = c := by
  obtain ⟨r, hr0, h1⟩ := Metric.isOpen_iff.1 hJ x hx
  have hre : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (ψ z).im = 0 := fun z hz h0 => by
    have h2 : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h0)
    rw [h2] at hz ⊢
    refine hr _ (h1 ?_)
    rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hz
  obtain ⟨g, g1, g2, g3⟩ := N4_1.reflection_conj ψ x r hr0 (hc.mono inter_subset_right) (hd.mono inter_subset_right) hre
  have gi : InjOn g (ball (x : ℂ) r) := N4_1.injOn_reflection (fun z _ h => hm h) hre (hi.mono inter_subset_right) g2 g3
  have hB : ball (x : ℂ) r ∈ 𝓝 (x : ℂ) := ball_mem_nhds _ hr0
  have hne : deriv g x ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball g1 gi (mem_ball_self hr0)
  have he : EqOn ψ g (Pc ∩ ball (x : ℂ) r) := fun z hz => (g2 z hz.2 hz.1).symm
  refine ⟨⟨r, hr0, g, g1, he, hne⟩, ?_⟩
  have hD : HasDerivAt g (deriv g x) x := (g1.differentiableAt hB).hasDerivAt
  have hxP : (x : ℂ) ∈ Pc := by simp [Pc]
  have e1 : derivWithin ψ Pc x = deriv g x := by
    refine (hD.hasDerivWithinAt.congr_of_eventuallyEq ?_ (he ⟨hxP, mem_ball_self hr0⟩)).derivWithin
      (uniqueDiffOn_convex_of_isRCLikeNormedField Pc_convex ⟨Complex.I, mem_interior.2 ⟨H, H_sub_Pc, isOpen_H, show 0 < Complex.I.im by simp⟩⟩ _ hxP)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hB] with y h2 h3 using he ⟨h2, h3⟩
  set c := deriv g x with hcdef
  have hgx : (g x).im = 0 := by rw [← he ⟨hxP, mem_ball_self hr0⟩]; exact hr x hx
  -- the derivative is real
  have him : c.im = 0 := by
    have k1 : HasDerivAt (fun t : ℝ => (g t).im) c.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hD.comp_ofReal
    refine k1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hB] with t ht
    rw [← he ⟨by simp [Pc], ht⟩]; exact hre _ ht (by simp)
  -- and positive
  have hpos : 0 ≤ c.re := by
    have k0 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
    have k1 : HasDerivAt (fun t : ℝ => (g ((x : ℂ) + (t : ℂ) * Complex.I)).im) (c * Complex.I).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (HasDerivAt.comp (0 : ℝ) (h₂ := g) (by simpa using hD) k0)
    have k2 := (hasDerivAt_iff_tendsto_slope_zero.1 k1).mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))
    have k3 : (c * Complex.I).im = c.re := by simp
    rw [k3] at k2
    refine ge_of_tendsto k2 ?_
    have k4 : ∀ᶠ t : ℝ in 𝓝 0, (x : ℂ) + (t : ℂ) * Complex.I ∈ ball (x : ℂ) r := by
      refine (Continuous.continuousAt (by fun_prop) : ContinuousAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) 0).preimage_mem_nhds ?_
      simpa using hB
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds k4] with t ht h4
    have ht : 0 < t := ht
    have h5 : (x : ℂ) + (t : ℂ) * Complex.I ∈ H := by
      show 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im
      simpa using ht
    have h6 : 0 < (g ((x : ℂ) + (t : ℂ) * Complex.I)).im := by
      rw [← he ⟨H_sub_Pc h5, h4⟩]; exact hm h5
    have h7 : (g ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0 := by simpa using hgx
    rw [zero_add, h7, sub_zero, smul_eq_mul]; positivity
  have hcr : c = (c.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  refine ⟨c.re, lt_of_le_of_ne hpos fun h => hne ?_, by rw [e1]; exact hcr⟩
  rw [hcr, ← h, Complex.ofReal_zero]

end IGBlueprint.Lib.N72_8Fin.Tsn.Tte
