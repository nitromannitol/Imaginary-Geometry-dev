import IGBlueprint.S72Collision
import IGBlueprint.S72ThresholdData

/-!
# A06: the field of the cone cover is a constant (nodes 72.1, 72.8, 72.9)

`ConeProfile.coverField` and the field in node 72.9 are pull-backs of a disk field through the cover
`v ↦ exp (-i/v)` of the punctured disk by the half-plane. `PullAdd f g h k` asks that every test on
the source be `z ↦ ψ (f z) * ‖deriv f z‖ ^ 2`, so it has no solution for a map that identifies two
points (`not_pullAdd_twin`). Hence both fields are the default value of `Classical.epsilon`, the same
for every sample (`coverField_const`, `field72_9_const`), `bankGraph` does not depend on the sample
(`bankGraph_const`), and nodes 72.1 and 72.8 assert that the random banks are deterministic
(`n72_1_banks_const`, `n72_8_banks_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.DefectA06

variable {U V : Window}

/-- The default value of `Classical.epsilon` on fields. -/
def junkField (V : Window) : Fld V := Classical.epsilon fun _ => False

/-- A test on `V` with given values at two different points. -/
theorem exists_test {z w : ℂ} (hz : z ∈ points V) (hne : z ≠ w) : ∃ φ : Test V, φ z = 1 ∧ φ w = 0 := by
  have ho : IsOpen (points V \ {w}) := V.isOpen.sdiff isClosed_singleton
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho z ⟨hz, hne⟩
  let b : ContDiffBump z := ⟨r / 3, r / 2, by linarith, by linarith⟩
  have hs : tsupport b ⊆ points V \ {w} := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show r / 2 < r; linarith)).trans hb
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, fun x hx => (hs hx).1⟩, ?_, ?_⟩
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by show 0 ≤ r / 3; linarith))
  · exact image_eq_zero_of_notMem_tsupport fun h => (hs h).2 rfl

/-- No pull-back through a map that identifies two points of the window. -/
theorem not_pullAdd_twin {f : ℂ → ℂ} {z w : ℂ} (hz : z ∈ points V) (hw : w ∈ points V) (hne : z ≠ w)
    (hf : f z = f w) (hd : deriv f w ≠ 0) (g : ℂ → ℝ) (h : Fld U) (k : Fld V) :
    ¬ PullAdd f g h k := by
  intro H
  obtain ⟨φ, h1, h0⟩ := exists_test hz hne
  obtain ⟨ψ, -, hψ, -⟩ := H φ
  have e1 := hψ z hz
  have e0 := hψ w hw
  rw [h0, ← hf] at e0
  have : ψ (f z) = 0 := (mul_eq_zero.1 e0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hd))
  rw [this, h1, zero_mul] at e1
  exact zero_ne_one e1

/-- No pull-back when some point of the window is sent outside the target window. -/
theorem not_pullAdd_out {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ points V) (hf : f z ∉ points U)
    (g : ℂ → ℝ) (h : Fld U) (k : Fld V) : ¬ PullAdd f g h k := by
  intro H
  obtain ⟨φ, h1, -⟩ := exists_test hz (show z ≠ z + 1 by simp)
  obtain ⟨ψ, -, hψ, -⟩ := H φ
  have e1 := hψ z hz
  have : ψ (f z) = 0 := image_eq_zero_of_notMem_tsupport fun hx => hf (ψ.tsupport_subset hx)
  rw [this, h1, zero_mul] at e1
  exact zero_ne_one e1

theorem pullAdd_junk_of {f : ℂ → ℂ} {g : ℂ → ℝ} {h : Fld U}
    (H : ∀ k : Fld V, ¬ PullAdd f g h k) : pullAdd V f g h = junkField V := by
  unfold pullAdd junkField
  congr 1
  funext k
  exact propext ⟨fun hk => H k hk, False.elim⟩

/-! ## The cover -/

theorem coverDisk_pt {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    localCoord (coverDisk u) z = cis (2*u.arg) * Complex.exp (coverTurn z) := by
  show value (coverDisk u (pt z)) = _
  unfold coverDisk
  rw [ite_eq_right (show ¬ pt z = pt 0 from fun e => hz (OnePoint.coe_injective e))]
  rfl

/-- The second point over the image of `i`. -/
def twin : ℂ := (2*π - Complex.I)⁻¹

theorem two_pi_ne : (2*π - Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem twin_ne_zero : twin ≠ 0 := inv_ne_zero two_pi_ne

theorem twin_mem : twin ∈ points hWin := by
  show 0 < twin.im
  unfold twin
  rw [Complex.inv_im]
  have h1 : (0 : ℝ) < Complex.normSq (2*π - Complex.I) := Complex.normSq_pos.2 two_pi_ne
  have h2 : (2*π - Complex.I : ℂ).im = -1 := by simp
  rw [h2]
  simpa using h1

theorem I_mem : Complex.I ∈ points hWin := by show 0 < Complex.I.im; simp

theorem I_ne_twin : Complex.I ≠ twin := by
  intro h
  have h2 : (2*π - Complex.I : ℂ) * Complex.I = 1 := by
    conv_lhs => rw [show ((2*π - Complex.I : ℂ) * Complex.I) = (2*π - Complex.I) * twin by rw [← h]]
    exact mul_inv_cancel₀ two_pi_ne
  have := congrArg Complex.im h2
  simp [Real.pi_ne_zero] at this

theorem exp_twin : Complex.exp (coverTurn Complex.I) = Complex.exp (coverTurn twin) := by
  have h1 : coverTurn Complex.I = -1 := by
    unfold coverTurn; field_simp
  have h2 : coverTurn twin = -1 + (-1 : ℤ) * (2*π*Complex.I) := by
    unfold coverTurn twin
    rw [div_inv_eq_mul]
    have := Complex.I_mul_I
    push_cast
    linear_combination this
  rw [h1, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem hasDerivAt_cover (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (localCoord (coverDisk u))
      (cis (2*u.arg) * (Complex.exp (coverTurn z) * (Complex.I / z^2))) z := by
  have h1 : HasDerivAt coverTurn (Complex.I / z^2) z := by
    have := (hasDerivAt_inv hz).const_mul (-Complex.I)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · ring
    · exact Eventually.of_forall fun w => by simp [coverTurn, div_eq_mul_inv]
  refine (h1.cexp.const_mul (cis (2*u.arg))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw using coverDisk_pt hw u

theorem deriv_cover_ne (u : ℂ) {z : ℂ} (hz : z ≠ 0) : deriv (localCoord (coverDisk u)) z ≠ 0 := by
  rw [(hasDerivAt_cover u hz).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _)
    (div_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hz)))

theorem cover_twin (u : ℂ) :
    localCoord (coverDisk u) Complex.I = localCoord (coverDisk u) twin := by
  rw [coverDisk_pt Complex.I_ne_zero, coverDisk_pt twin_ne_zero, exp_twin]

theorem localCoord_cone (z : ℂ) :
    localCoord coneProjection z = -localCoord (coverDisk Complex.I) z := by
  show value (dilation (-1) (coverDisk Complex.I (pt z))) = -value (coverDisk Complex.I (pt z))
  unfold coverDisk
  split_ifs <;> simp [dilation, atInfinity, value, pt]

theorem not_pullAdd_cover (u : ℂ) (g : ℂ → ℝ) (h : Fld U) (k : HField) :
    ¬ PullAdd (localCoord (coverDisk u)) g h k :=
  not_pullAdd_twin I_mem twin_mem I_ne_twin (cover_twin u) (deriv_cover_ne u twin_ne_zero) g h k

theorem not_pullAdd_cone (g : ℂ → ℝ) (h : Fld U) (k : HField) :
    ¬ PullAdd (localCoord coneProjection) g h k := by
  refine not_pullAdd_twin I_mem twin_mem I_ne_twin ?_ ?_ g h k
  · rw [localCoord_cone, localCoord_cone, cover_twin]
  · rw [show localCoord coneProjection = fun z => -localCoord (coverDisk Complex.I) z from
      funext localCoord_cone, deriv.fun_neg]
    exact neg_ne_zero.2 (deriv_cover_ne _ twin_ne_zero)

/-! ## Consequences for section 72 -/

theorem coverField_junk (p : ConeProfile) (x : DiskPair) : p.coverField x = junkField hWin :=
  pullAdd_junk_of (not_pullAdd_cone _ _)

theorem coverField_const (p p' : ConeProfile) (x y : DiskPair) : p.coverField x = p'.coverField y := by
  rw [coverField_junk, coverField_junk]

theorem bankPassage_const (p : ConeProfile) (x y : DiskPair) (s : Side) (A : Curve) :
    p.bankPassage x s A ↔ p.bankPassage y s A := by
  unfold ConeProfile.bankPassage
  rw [coverField_const p p x y]

/-- The bank selected by node 72.1 is one fixed curve, whatever the sample. -/
theorem bankGraph_const (p : ConeProfile) (x y : DiskPair) (s : Side) :
    p.bankGraph x s = p.bankGraph y s := by
  unfold ConeProfile.bankGraph
  simp only [bankPassage_const p x y]

/-- The common value of `bankGraph p x` over all samples `x`. -/
def fixedBanks (p : ConeProfile) : BankPair :=
  fun s => Classical.epsilon fun B => ∃ x, p.bankGraph x s = B

theorem bankGraph_fixed (p : ConeProfile) (x : DiskPair) (s : Side) :
    p.bankGraph x s = fixedBanks p s := by
  obtain ⟨y, hy⟩ := Classical.epsilon_spec
    (show ∃ B, ∃ x, p.bankGraph x s = B from ⟨_, x, rfl⟩)
  exact (bankGraph_const p x y s).trans hy

/-- Node 72.1 asserts that the two random banks are deterministic curves. -/
theorem n72_1_banks_const (H : type_of% @IGBlueprint.n72_1) (p : ConeProfile) (hp : p.good)
    (hr : p.a₀ ≤ p.r) : ∀ᵐ x ∂p.law, p.banks x = fixedBanks p := by
  filter_upwards [(H p hp hr).2.1] with x hx
  funext s
  rw [← hx.2.2.1 s, bankGraph_fixed]

/-- So does the first clause of node 72.8. -/
theorem n72_8_banks_const (H : type_of% @IGBlueprint.n72_8) (p : ConeProfile)
    (hp : p.good) (hr : p.a₀ ≤ p.r) : ∀ᵐ x ∂p.law, p.banks x = fixedBanks p := by
  filter_upwards [(H p hp hr).1] with x hx
  funext s
  rw [hx s, bankGraph_fixed]

/-- With deterministic banks the third clause of 72.1 describes the unconditioned law. -/
theorem n72_1_component (H : type_of% @IGBlueprint.n72_1) (p : ConeProfile) (hp : p.good)
    (hr : p.a₀ ≤ p.r) (h0 : p.law ≠ 0) :
      ∃ J : Measure DiskPair, p.componentLaw (fixedBanks p) J ∧
        ∀ B, MeasurableSet B → p.law B = J B * p.law univ := by
  have hZ := n72_1_banks_const H p hp hr
  obtain ⟨K, ⟨hF, -, -, -, hK⟩, hR⟩ := (H p hp hr).2.2
  have h1 : ∀ᵐ x ∂p.law, p.componentLaw (p.banks x) (K (p.banks x)) := ae_of_ae_map hF hR
  have : NeZero p.law := ⟨h0⟩
  obtain ⟨x, hx, hxZ⟩ := (h1.and hZ).exists
  refine ⟨K (fixedBanks p), hxZ ▸ hx, fun B hB => ?_⟩
  have h2 := hK univ B MeasurableSet.univ hB
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, id] at h2
  rw [show p.law B = p.law {x | x ∈ B} from rfl, h2, lintegral_congr_ae
    (show (fun x => K (p.banks x) B) =ᵐ[p.law] fun _ => K (fixedBanks p) B by
      filter_upwards [hZ] with x hx using by rw [hx]), lintegral_const]

/-- The field through which node 72.9 draws its ray does not depend on the sample. -/
theorem field72_9_const (a : ℂ → ℝ) (σ : ℝ) (h h' : Fld U) :
    coordField hWin (localCoord (coverDisk Complex.I)) a σ h =
      coordField hWin (localCoord (coverDisk Complex.I)) a σ h' := by
  unfold coordField
  rw [pullAdd_junk_of (not_pullAdd_cover _ _ h), pullAdd_junk_of (not_pullAdd_cover _ _ h')]

end IGBlueprint.Lib.DefectA06
