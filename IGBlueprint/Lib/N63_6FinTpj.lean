import IGBlueprint.Lib.N63_6FinTpf
import IGBlueprint.Lib.N62_1FinRdg

/-!
# Node 63.6: boundary values under the mirror and under translations

`bv_viewed`: the boundary values of a field, seen from a corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate ContDiff

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip flip_apply mir mir_apply sigma sigma_apply mp_sigma emb_sigma)

/-- **Boundary values under a symmetry of the half-plane.** -/
theorem bv_symm (Q : ℂ ≃ₜ ℂ) (hs : ContDiff ℝ ∞ Q) (hmp : MeasurePreserving Q volume volume)
    (hth : ∀ (Φ Ψ : PlaneTest) (n : ℕ), (∀ z, Ψ z = Φ (Q z)) → ∀ z, thinTest Ψ n z = thinTest Φ n (Q z))
    (hsob : ∀ Φ : PlaneTest, sobolevSq 3 (fun z => Φ (Q z)) = sobolevSq 3 Φ) {f g : HField} {c b : ℝ} {I J : Set ℝ}
    (hgf : ∀ φ ψ : HTest, (∀ z, ψ z = φ (Q z)) → g φ = c * f ψ) (hH : ∀ z, Q z ∈ H → z ∈ H) (hJ : ∀ z, (Q z).re ∈ J → z.re ∈ I)
    (h : boundaryValue f I b) : boundaryValue g J (c * b) := by
  intro K hK hKH hKJ Φ hΦ ⟨c₀, hc⟩
  have hK' : IsCompact (Q ⁻¹' K) := Q.isCompact_preimage.2 hK
  have hts : ∀ n, tsupport (fun z => Φ n (Q z)) = Q ⁻¹' tsupport (Φ n) := fun n => tsupport_comp_eq_preimage (Φ n) Q
  let Φ' : ℕ → PlaneTest := fun n => ⟨fun z => Φ n (Q z), (Φ n).contDiff.comp hs, by
    change IsCompact (tsupport (fun z => Φ n (Q z))); rw [hts]; exact Q.isCompact_preimage.2 (Φ n).hasCompactSupport, fun _ _ => trivial⟩
  have hK'H : Q ⁻¹' K ⊆ H := fun z hz => hH z (hKH hz)
  have hΦ' : ∀ n, tsupport (Φ' n) ⊆ Q ⁻¹' K := fun n => by
    show tsupport (fun z => Φ n (Q z)) ⊆ _; rw [hts]; exact preimage_mono (hΦ n)
  obtain ⟨-, h2⟩ := h _ hK' hK'H (by rintro _ ⟨z, hz, rfl⟩; exact hJ z (hKJ ⟨_, hz, rfl⟩)) Φ' hΦ' ⟨c₀, fun n => (hsob (Φ n)).trans_le (hc n)⟩
  refine ⟨Eventually.of_forall fun n => N62_1Fin.thin_sub hK hKH (hΦ n) n, ?_⟩
  have h3 := h2.const_mul c
  rw [mul_zero] at h3
  refine h3.congr fun n => ?_
  have e1 := hgf (asTest hWin (thinTest (Φ n) n)) (asTest hWin (thinTest (Φ' n) n)) fun z => by
    rw [N59_2Fin.asTest_thin (N62_1Fin.thin_sub hK hKH (hΦ n) n), N59_2Fin.asTest_thin (N62_1Fin.thin_sub hK' hK'H (hΦ' n) n)]
    exact hth _ _ n (fun _ => rfl) z
  have e2 : ∫ z, Φ' n z = ∫ z, Φ n z := hmp.integral_comp Q.measurableEmbedding (fun z => Φ n z)
  rw [e1, e2]; ring

theorem sob_mirror (φ : ℂ → ℝ) (s : ℝ) : sobolevSq s (fun z => φ (sigma z)) = sobolevSq s φ := by
  have h1 : ∀ ξ : ℂ, (∫ z : ℂ, (φ (sigma z) : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))) =
      ∫ z : ℂ, (φ z : ℂ) * cis (-((sigma ξ).re*z.re + (sigma ξ).im*z.im)) := fun ξ => by
    rw [← mp_sigma.integral_comp emb_sigma (fun z : ℂ => (φ z : ℂ) * cis (-((sigma ξ).re*z.re + (sigma ξ).im*z.im)))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [sigma_apply]
  unfold sobolevSq
  simp only [h1]
  rw [← mp_sigma.integral_comp emb_sigma (fun ξ : ℂ => (1 + ‖ξ‖^2)^s * ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp [sigma_apply]

theorem sob_trans (φ : ℂ → ℝ) (s P : ℝ) : sobolevSq s (fun z => φ (z - P)) = sobolevSq s φ := by
  unfold sobolevSq
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h1 : (∫ z : ℂ, (φ (z - P) : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))) =
      cis (-(ξ.re * P)) * ∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im)) := by
    rw [← integral_const_mul, ← integral_sub_right_eq_self (fun z : ℂ => cis (-(ξ.re * P)) * ((φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im)))) (P:ℂ)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h2 : cis (-(ξ.re*z.re + ξ.im*z.im)) = cis (-(ξ.re * P)) * cis (-(ξ.re*(z-P).re + ξ.im*(z-P).im)) := by
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      simp
      ring
    show (φ (z - P) : ℂ) * _ = _ * ((φ (z - P) : ℂ) * _)
    rw [h2]; ring
  have h3 : ‖cis (-(ξ.re * P))‖ = 1 := by unfold cis; exact norm_exp_ofReal_mul_I _
  simp only [h1, norm_mul, h3, one_mul]

theorem bv_flip {f : HField} {b : ℝ} {I J : Set ℝ} (hJ : ∀ x ∈ J, -x ∈ I) (h : boundaryValue f I b) : boundaryValue (flip f) J (-b) := by
  have := bv_symm sigma.toHomeomorph sigma.contDiff mp_sigma (fun Φ Ψ n h z => ?_) (fun Φ => sob_mirror Φ 3) (f := f) (g := flip f) (c := -1)
    (b := b) (I := I) (J := J) (fun φ ψ h => ?_) (fun z hz => (N43_3Fin.sigma_mem z).1 hz) (fun z hz => ?_) h
  · rwa [neg_one_mul] at this
  · simp only [thinTest]
    rw [h]
    congr 2
    apply Complex.ext <;> simp [sigma_apply]; ring
  · rw [flip_apply, neg_one_mul]
    congr 2
    exact DFunLike.ext _ _ fun z => (h z).symm
  · have h1 := hJ _ hz
    rwa [show -((sigma.toHomeomorph) z).re = z.re by simp [sigma_apply]] at h1

theorem bv_move {f : HField} {b P : ℝ} {I J : Set ℝ} (hJ : ∀ x ∈ J, P + x ∈ I) (h : boundaryValue f I b) :
    boundaryValue (moveField hWin (P:ℂ) 0 f) J b := by
  have := bv_symm (Homeomorph.subRight (P:ℂ)) (contDiff_id.sub contDiff_const) (measurePreserving_sub_right volume (P:ℂ)) (fun Φ Ψ n h z => ?_)
    (fun Φ => sob_trans Φ 3 P) (f := f) (g := moveField hWin (P:ℂ) 0 f) (c := 1)
    (b := b) (I := I) (J := J) (fun φ ψ h => ?_) (fun z hz => ?_) (fun z hz => ?_) h
  · rwa [one_mul] at this
  · simp only [thinTest]
    rw [h]
    congr 2
    apply Complex.ext <;> simp <;> ring
  · obtain ⟨Q, -, q2, -, q4⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := fun w => w + (P:ℂ)) (b := fun _ => 0) (by fun_prop)
      (fun u _ v _ h => add_right_cancel h) (fun v hv => by
        have hv' : 0 < v.im := hv
        show 0 < (v + (P:ℂ)).im; simpa using hv') continuousOn_const
    show pullAdd hWin _ _ f φ = _
    rw [q2]
    have e : Q φ = ψ := by
      refine DFunLike.ext _ _ fun w => ?_
      have hz0 : ∀ (χ : HTest) {y : ℂ}, y ∉ H → χ y = 0 := fun χ y hy => image_eq_zero_of_notMem_tsupport fun h => hy (χ.tsupport_subset h)
      have hw : ψ w = φ (w - P) := h w
      by_cases h1 : w - (P:ℂ) ∈ H
      · have h2 := q4 φ _ h1
        rw [((hasDerivAt_id' (w - (P:ℂ))).add_const (P:ℂ)).deriv, norm_one, one_pow, mul_one, sub_add_cancel] at h2
        rw [h2, hw]
      · rw [hw, hz0 _ h1]
        refine hz0 _ fun h3 => h1 ?_
        have h4 : 0 < w.im := h3
        show 0 < (w - (P:ℂ)).im; simpa using h4
    rw [e]; simp
  · have hz' : 0 < (z - (P:ℂ)).im := hz
    show 0 < z.im; simpa using hz'
  · have h1 := hJ _ hz
    rwa [show P + ((Homeomorph.subRight (P:ℂ)) z).re = z.re by simp] at h1

/-- **The boundary values seen from a corner.** -/
theorem bv_viewed {f : HField} {b P : ℝ} (s : Side) {I J : Set ℝ} (hJ : ∀ x ∈ J, P + s.sign * x ∈ I) (h : boundaryValue f I b) :
    boundaryValue (flp s (moveField hWin (P:ℂ) 0 f)) J (s.sign * b) := by
  cases s
  · simp only [Side.sign, neg_one_mul] at hJ ⊢
    exact bv_flip (I := {y | P + y ∈ I}) (fun x hx => hJ x hx) (bv_move (fun x hx => hx) h)
  · simp only [Side.sign, one_mul] at hJ ⊢
    exact bv_move hJ h

end IGBlueprint.Lib.N63_6Fin
