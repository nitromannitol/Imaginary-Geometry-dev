import IGBlueprint.Lib.N63_6FinTpe
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 63.6: fields seen from one corner

`mread`: the mirror rule for a field read in a symmetric window. `flp s`: the field with the mirror of one side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip flip_apply mir mir_apply sigma sigma_apply mp_sigma emb_sigma)

/-! ### The mirror -/

theorem sgl_deriv {F : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt F d (sg .left z)) :
    HasDerivAt (fun v => sg .left (F (sg .left v))) (conj d) z := by
  have h1 : HasDerivAt (fun u : ℂ => F (-u)) (-d) (conj z) := by
    have h2 : HasDerivAt (fun u : ℂ => -u) (-1) (conj z) := (hasDerivAt_id _).neg
    have h3 : HasDerivAt F d ((fun u : ℂ => -u) (conj z)) := h
    have := h3.comp (conj z) h2
    rwa [mul_neg_one] at this
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  have h3 := h2.neg
  rw [map_neg, neg_neg] at h3
  exact h3

theorem sg_argOf (s : Side) {F : ℂ → ℂ} {z : ℂ} {a : ℝ} (hd : DifferentiableAt ℂ F (sg s z)) (h : ArgOf a (deriv F (sg s z))) :
    ArgOf (s.sign * a) (deriv (fun v => sg s (F (sg s v))) z) := by
  cases s
  · rw [(sgl_deriv hd.hasDerivAt).deriv]
    refine ⟨(map_ne_zero _).2 h.1, ?_⟩
    have h1 := congrArg conj h.2
    rw [map_mul, conj_ofReal] at h1
    rw [norm_conj]
    refine h1.trans (congrArg _ ?_)
    show conj (Complex.exp _) = Complex.exp _
    rw [← Complex.exp_conj]
    congr 1
    simp [Side.sign]
  · simpa [Side.sign, sg] using h

theorem sg_lift (s : Side) {F : ℂ → ℂ} {β : ℂ → ℝ} {D : Set ℂ} (hDo : IsOpen D) (hD : ∀ z ∈ D, sg s z ∈ D) (hd : DifferentiableOn ℂ F D)
    (h : Lift D F β) : Lift D (fun v => sg s (F (sg s v))) (fun v => s.sign * β (sg s v)) :=
  ⟨continuousOn_const.mul (h.1.comp (sg_cont s).continuousOn hD), fun z hz =>
    sg_argOf s (hd.differentiableAt (hDo.mem_nhds (hD z hz))) (h.2 _ (hD z hz))⟩

/-- The mirrored test in a symmetric window. -/
theorem exists_mir {V : Window} (hV : ∀ z, sg .left z ∈ points V ↔ z ∈ points V) (φ : Test V) : ∃ ψ : Test V, ∀ z, ψ z = φ (sg .left z) := by
  have hs : ∀ z, sigma z = sg .left z := fun z => rfl
  refine ⟨⟨φ ∘ sigma, φ.contDiff.comp sigma.toContinuousLinearMap.contDiff, ?_, ?_⟩, fun z => rfl⟩
  · change IsCompact (tsupport (φ ∘ sigma.toHomeomorph))
    rw [tsupport_comp_eq_preimage φ sigma.toHomeomorph]
    exact sigma.toHomeomorph.isCompact_preimage.2 φ.hasCompactSupport
  · rw [show tsupport (φ ∘ sigma) = sigma ⁻¹' tsupport φ from tsupport_comp_eq_preimage φ sigma.toHomeomorph]
    exact fun z hz => (hV z).1 (φ.tsupport_subset hz)

/-- **The mirror rule.** -/
theorem mread {V : Window} (hV : ∀ z, sg .left z ∈ points V ↔ z ∈ points V) {F : ℂ → ℂ} {β : ℂ → ℝ} (hd : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) H) (hβ : ContinuousOn β (points V)) (χ : ℝ) (h : HField) {φ ψ : Test V}
    (hψ : ∀ z, ψ z = φ (sg .left z)) :
    coordField V (fun z => sg .left (F (sg .left z))) (fun z => -β (sg .left z)) χ (flip h) φ = -coordField V F β χ h ψ := by
  have hd' : DifferentiableOn ℂ (fun z => sg .left (F (sg .left z))) (points V) := (sg_diff .left V.isOpen hd).mono fun z hz => (hV z).2 hz
  have hi' : InjOn (fun z => sg .left (F (sg .left z))) (points V) := fun u hu v hv e =>
    sg_inj _ (hi ((hV u).2 hu) ((hV v).2 hv) (sg_inj _ e))
  have hsH : ∀ y : ℂ, y ∈ H → sg .left y ∈ H := fun y hy => by show 0 < (sg .left y).im; rw [sg_im]; exact hy
  have hm' : MapsTo (fun z => sg .left (F (sg .left z))) (points V) H := fun z hz => hsH _ (hm ((hV z).2 hz))
  have hb : ContinuousOn (fun z => -χ * β z) (points V) := continuousOn_const.mul hβ
  have hb' : ContinuousOn (fun z => -χ * -β (sg .left z)) (points V) :=
    continuousOn_const.mul (hβ.comp (sg_cont _).continuousOn fun z hz => (hV z).2 hz).neg
  obtain ⟨P, p1, p2, -, p4⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) hd hi hm hb
  obtain ⟨Q, q1, q2, -, q4⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) hd' hi' hm' hb'
  have hPQ : mir (Q φ) = P ψ := by
    refine DFunLike.ext _ _ fun w => ?_
    rw [mir_apply]
    show Q φ (sg .left w) = _
    by_cases hw : w ∈ F '' points V
    · obtain ⟨z, hz, rfl⟩ := hw
      have h1 := p4 ψ z hz
      have h2 := q4 φ (sg .left z) ((hV z).2 hz)
      have h3 : HasDerivAt F (deriv F z) (sg .left (sg .left z)) := by
        rw [sg_sg]; exact (hd.differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt
      simp only [sg_sg] at h2
      rw [(sgl_deriv h3).deriv, norm_conj, ← hψ, ← h1] at h2
      have h4 : ‖deriv F z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
      exact mul_right_cancel₀ h4 h2
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (p1 ψ h)]
      refine image_eq_zero_of_notMem_tsupport fun h => hw ?_
      obtain ⟨z, hz, e⟩ := q1 φ h
      exact ⟨_, (hV z).2 hz, sg_inj _ e⟩
  unfold coordField
  rw [q2, p2, flip_apply, hPQ]
  have h5 : ∫ z, -χ * -β (sg .left z) * φ z = -∫ z, -χ * β z * ψ z := by
    rw [← mp_sigma.integral_comp emb_sigma (fun z => -χ * β z * ψ z), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ = -(-χ * β (sg .left z) * ψ (sg .left z))
    rw [hψ, sg_sg]; ring
  rw [h5]; ring

/-- The field with the mirror of one side. -/
def flp (s : Side) (h : HField) : HField := s.select (flip h) h

theorem flp_flp (h : HField) : flip (flip h) = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [flip_apply, flip_apply, neg_neg, N43_3Fin.mir_mir]

theorem sg_win (s : Side) (z : ℂ) : sg s z ∈ points hWin ↔ z ∈ points hWin := by
  show 0 < (sg s z).im ↔ 0 < z.im; rw [sg_im]

/-- The mirrored reading in the whole half-plane. -/
theorem flp_read (s : Side) {F : ℂ → ℂ} {β : ℂ → ℝ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hm : MapsTo F H H)
    (hβ : ContinuousOn β H) (χ : ℝ) (h : HField) :
    flp s (coordField hWin F β χ h) = coordField hWin (fun z => sg s (F (sg s z))) (fun z => s.sign * β (sg s z)) χ (flp s h) := by
  cases s
  · refine DFunLike.ext _ _ fun φ => ?_
    have h1 := mread (V := hWin) (sg_win .left) hd hi hm hβ χ h (φ := φ) (ψ := mir φ) fun z => rfl
    simp only [Side.sign, neg_one_mul]
    exact ((flip_apply _ φ).trans h1.symm)
  · simp only [Side.sign, one_mul]; rfl

/-- Equal readings have equal mirrored readings. -/
theorem flp_eq (s : Side) {V : Window} (hV : ∀ z, sg .left z ∈ points V ↔ z ∈ points V) {F F' : ℂ → ℂ} {β β' : ℂ → ℝ}
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V)) (hm : MapsTo F (points V) H) (hβ : ContinuousOn β (points V))
    (hd' : DifferentiableOn ℂ F' (points V)) (hi' : InjOn F' (points V)) (hm' : MapsTo F' (points V) H) (hβ' : ContinuousOn β' (points V))
    {χ : ℝ} {h h' : HField} (he : coordField V F β χ h = coordField V F' β' χ h') :
    coordField V (fun z => sg s (F (sg s z))) (fun z => s.sign * β (sg s z)) χ (flp s h) =
      coordField V (fun z => sg s (F' (sg s z))) (fun z => s.sign * β' (sg s z)) χ (flp s h') := by
  cases s
  · refine DFunLike.ext _ _ fun φ => ?_
    obtain ⟨ψ, hψ⟩ := exists_mir hV φ
    simp only [Side.sign, neg_one_mul]
    exact (mread hV hd hi hm hβ χ h hψ).trans ((congrArg (fun g : Fld V => -g ψ) he).trans (mread hV hd' hi' hm' hβ' χ h' hψ).symm)
  · simp only [Side.sign, one_mul]; exact he

end IGBlueprint.Lib.N63_6Fin
