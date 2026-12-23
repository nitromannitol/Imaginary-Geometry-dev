import IGBlueprint.Lib.N59_1FinCol

/-!
# Node 59.1: the coordinate change between two charts

`trans fA fB` is `fB⁻¹ ∘ fA` on the upper half-plane, its reflection on the lower half-plane and the limit on the real line. On an
open set `U` which is symmetric for the conjugation, where `fA` goes to the domain of `fB` on the upper half-plane and to its
boundary on the real line (`Over`), it is holomorphic and injective, with positive derivative on the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open QuantumZipper (Hbar)

/-- The coordinate change, extended by reflection. -/
def trans (fA fB : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then inv fB (fA z) else if z.im < 0 then conj (inv fB (fA (conj z))) else extendFrom H (fun w => inv fB (fA w)) z

/-- On `U` the chart `fA` runs over the domain of `fB`. -/
structure Over (fA fB : ℂ → ℂ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  symm : ∀ z ∈ U, conj z ∈ U
  up : ∀ z ∈ U, z ∈ H → fA z ∈ fB '' H
  real : ∀ x : ℝ, (x : ℂ) ∈ U → fA x ∉ fB '' H

variable {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {U : Set ℂ}

theorem trans_up {z : ℂ} (h : z ∈ H) : trans fA fB z = inv fB (fA z) := ite_eq_left h

theorem trans_low {z : ℂ} (h : z.im < 0) : trans fA fB z = conj (inv fB (fA (conj z))) := by
  unfold trans
  rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]

/-- **The coordinate change near a real point.** -/
theorem trans_local (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    ∃ δ > 0, ball (x : ℂ) δ ⊆ U ∧ RH (trans fA fB) x δ ∧ (∀ z ∈ ball (x : ℂ) δ, z ∈ Hbar → fB (trans fA fB z) = fA z) ∧
      ∀ z ∈ ball (x : ℂ) δ, 0 < (deriv (trans fA fB) z).re := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU.isOpen _ hx
  obtain ⟨G, δ, hδ, hδr, h1, h2, h3, h4, h5, h6⟩ := collar hB (ψ := fA) (p := x) hr (hA.cont.mono inter_subset_right)
    (hA.hol.mono inter_subset_right) (fun z hz => hU.up z (hrU hz.1) hz.2) (hA.inj.mono inter_subset_right)
    fun y hy => hU.real y (hrU hy)
  have he : EqOn (trans fA fB) G (ball (x : ℂ) δ) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [trans_low h, h6 z hz h]
    · unfold trans
      rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.ge)]
      refine extendFrom_eq (mem_closure_uh h.ge) ?_
      have h7 : Tendsto G (𝓝[H] z) (𝓝 (G z)) :=
        ((h1.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto).mono_left nhdsWithin_le_nhds
      refine h7.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw hw'
      exact h2 w hw' hw
    · rw [trans_up h, h2 z hz h]
  have he' : ∀ z ∈ ball (x : ℂ) δ, deriv (trans fA fB) z = deriv G z := fun z hz =>
    (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  refine ⟨δ, hδ, (ball_subset_ball hδr).trans hrU, ⟨h1.diff.congr he, fun y hy => by rw [he hy]; exact h1.real y hy⟩, ?_, ?_⟩
  · intro z hz h
    rw [he hz]; exact h4 z hz h
  · intro z hz
    rw [he' z hz]; exact h5 z hz

theorem trans_conj (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {z : ℂ} (hz : z ∈ U) :
    trans fA fB (conj z) = conj (trans fA fB z) := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ H := by show 0 < (conj z).im; rw [Complex.conj_im]; linarith
    rw [trans_low h, trans_up h1, Complex.conj_conj]
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    obtain ⟨δ, hδ, -, h1, -⟩ := trans_local hA hB hU (x := z.re) (hz' ▸ hz)
    have h2 := h1.real z.re (mem_ball_self hδ)
    rw [hz', Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.2 h2).symm
  · rw [trans_up h, trans_low (by rw [Complex.conj_im]; linarith), Complex.conj_conj]

theorem trans_mem (hU : Over fA fB U) {z : ℂ} (hz : z ∈ U) (h : z ∈ H) : trans fA fB z ∈ H := by
  rw [trans_up h]; exact inv_mem (hU.up z hz h)

/-- **The coordinate change lifts the charts.** -/
theorem trans_eq (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {z : ℂ} (hz : z ∈ U) (h : z ∈ Hbar) :
    fB (trans fA fB z) = fA z := by
  rcases (show (0 : ℝ) ≤ z.im from h).eq_or_lt with h1 | h1
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h1])
    obtain ⟨δ, hδ, -, -, h2, -⟩ := trans_local hA hB hU (x := z.re) (hz' ▸ hz)
    rw [hz']
    exact h2 _ (mem_ball_self hδ) (by show (0 : ℝ) ≤ ((z.re : ℝ) : ℂ).im; simp)
  · rw [trans_up h1]; exact inv_right (hU.up z hz h1)

theorem trans_real (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x : ℝ} (hx : (x : ℂ) ∈ U) : (trans fA fB x).im = 0 := by
  obtain ⟨δ, hδ, -, h1, -⟩ := trans_local hA hB hU hx
  exact h1.real x (mem_ball_self hδ)

theorem conj_diff {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F (conj z)) : DifferentiableAt ℂ (fun w => conj (F (conj w))) z := by
  have h1 := h.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at h1
  have h2 : Tendsto (fun t : ℂ => conj t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have h3 := (Complex.continuous_conj.tendsto _).comp (h1.comp h2)
  have h4 : HasDerivAt (fun w => conj (F (conj w))) (conj (deriv F (conj z))) z := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine h3.congr fun t => ?_
    simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]
  exact h4.differentiableAt

/-- **The coordinate change is holomorphic.** -/
theorem trans_diff (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) : DifferentiableOn ℂ (trans fA fB) U := by
  have hup : ∀ z ∈ U, z ∈ H → DifferentiableAt ℂ (fun w => inv fB (fA w)) z := fun z hz h =>
    ((inv_diff hB).differentiableAt ((open_image hB).mem_nhds (hU.up z hz h))).comp z
      (hA.hol.differentiableAt (isOpen_uh.mem_nhds h))
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ H := by show 0 < (conj z).im; rw [Complex.conj_im]; linarith
    refine (conj_diff (hup _ (hU.symm z hz) h1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
    exact trans_low hw
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    obtain ⟨δ, hδ, -, h1, -⟩ := trans_local hA hB hU (x := z.re) (hz' ▸ hz)
    rw [hz']
    exact h1.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  · refine (hup z hz h).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_uh.mem_nhds h] with w hw
    exact trans_up hw

/-- The derivative is positive on the real line. -/
theorem trans_deriv (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    0 < deriv (trans fA fB) (x : ℂ) := by
  obtain ⟨δ, hδ, -, h1, -, h2⟩ := trans_local hA hB hU hx
  rw [Complex.lt_def]
  exact ⟨by simpa using h2 _ (mem_ball_self hδ), by simpa using (h1.deriv.real x (mem_ball_self hδ)).symm⟩

theorem trans_inj_up (hA : Plate fA θA) (hU : Over fA fB U) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (h : z ∈ H) (h' : w ∈ H)
    (he : trans fA fB z = trans fA fB w) : z = w := by
  rw [trans_up h, trans_up h'] at he
  refine hA.inj h h' ?_
  rw [← inv_right (hU.up z hz h), he, inv_right (hU.up w hw h')]

theorem im_sign (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {z : ℂ} (hz : z ∈ U) :
    (0 < z.im ↔ 0 < (trans fA fB z).im) ∧ (z.im < 0 ↔ (trans fA fB z).im < 0) := by
  have h1 : ∀ z ∈ U, 0 < z.im → 0 < (trans fA fB z).im := fun z hz h => trans_mem hU hz h
  have h2 : ∀ z ∈ U, z.im < 0 → (trans fA fB z).im < 0 := fun z hz h => by
    have h3 := h1 _ (hU.symm z hz) (by rw [Complex.conj_im]; linarith)
    rw [trans_conj hA hB hU hz, Complex.conj_im] at h3
    linarith
  have h3 : z.im = 0 → (trans fA fB z).im = 0 := fun h => by
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    rw [hz']; exact trans_real hA hB hU (hz' ▸ hz)
  constructor <;> constructor <;> intro h
  · exact h1 z hz h
  · rcases lt_trichotomy z.im 0 with h4 | h4 | h4
    · linarith [h2 z hz h4]
    · linarith [h3 h4]
    · exact h4
  · exact h2 z hz h
  · rcases lt_trichotomy z.im 0 with h4 | h4 | h4
    · exact h4
    · linarith [h3 h4]
    · linarith [h1 z hz h4]

/-- **The coordinate change is injective.** -/
theorem trans_inj (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) : InjOn (trans fA fB) U := by
  intro z hz w hw he
  obtain ⟨a1, a2⟩ := im_sign hA hB hU hz
  obtain ⟨b1, b2⟩ := im_sign hA hB hU hw
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h' : w.im < 0 := b2.2 (he ▸ a2.1 h)
    have h1 := trans_inj_up hA hU (hU.symm z hz) (hU.symm w hw) (by show 0 < (conj z).im; rw [Complex.conj_im]; linarith)
      (by show 0 < (conj w).im; rw [Complex.conj_im]; linarith)
      (by rw [trans_conj hA hB hU hz, trans_conj hA hB hU hw, he])
    simpa using congrArg conj h1
  · have h' : w.im = 0 := by
      rcases lt_trichotomy w.im 0 with h1 | h1 | h1
      · have := a2.2 (he ▸ b2.1 h1); linarith
      · exact h1
      · have := a1.2 (he ▸ b1.1 h1); linarith
    by_contra hne
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h'])
    have hd := trans_diff hA hB hU
    have key : ∀ v ∈ U, v = (v.re : ℂ) → map (trans fA fB) (𝓝 v) = 𝓝 (trans fA fB v) := fun v hv hv' =>
      ((hd.analyticAt (hU.isOpen.mem_nhds hv)).hasStrictDerivAt).map_nhds_eq (by
        rw [hv']; exact (trans_deriv hA hB hU (hv' ▸ hv)).ne')
    obtain ⟨V, W, hV, hW, hzV, hwW, hVW⟩ := t2_separation hne
    have h1 : trans fA fB '' (V ∩ U) ∈ 𝓝 (trans fA fB z) := by
      rw [← key z hz hz']; exact image_mem_map (inter_mem (hV.mem_nhds hzV) (hU.isOpen.mem_nhds hz))
    have h2 : trans fA fB '' (W ∩ U) ∈ 𝓝 (trans fA fB z) := by
      rw [he, ← key w hw hw']; exact image_mem_map (inter_mem (hW.mem_nhds hwW) (hU.isOpen.mem_nhds hw))
    have h3 : trans fA fB z ∈ closure H := mem_closure_uh (by
      by_contra h4
      have := a2.2 (not_le.1 h4); linarith)
    obtain ⟨v, ⟨⟨v₁, hv₁, e1⟩, ⟨v₂, hv₂, e2⟩⟩, hv⟩ := mem_closure_iff_nhds.1 h3 _ (inter_mem h1 h2)
    have hv1 : v₁ ∈ H := (im_sign hA hB hU hv₁.2).1.2 (e1 ▸ hv)
    have hv2 : v₂ ∈ H := (im_sign hA hB hU hv₂.2).1.2 (e2 ▸ hv)
    have h5 := trans_inj_up hA hU hv₁.2 hv₂.2 hv1 hv2 (e1.trans e2.symm)
    exact disjoint_left.1 hVW hv₁.1 (h5 ▸ hv₂.1)
  · exact trans_inj_up hA hU hz hw h (b1.2 (he ▸ a1.1 h)) he

/-- **The change of the arguments.** -/
theorem trans_lift (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) :
    Lift (U ∩ H) (trans fA fB) fun z => θA z - θB (trans fA fB z) := by
  have ho : IsOpen (U ∩ H) := hU.isOpen.inter isOpen_uh
  have hd := trans_diff hA hB hU
  have hm : MapsTo (trans fA fB) (U ∩ H) H := fun z hz => trans_mem hU hz.1 hz.2
  refine ⟨(hA.lift.1.mono inter_subset_right).sub (hB.lift.1.comp (hd.continuousOn.mono inter_subset_left) hm), fun z hz => ?_⟩
  have h1 : fB ∘ trans fA fB =ᶠ[𝓝 z] fA := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact trans_eq hA hB hU hw.1 (H_sub hw.2)
  have hdz := hd.differentiableAt (hU.isOpen.mem_nhds hz.1)
  have h2 : deriv fA z = deriv fB (trans fA fB z) * deriv (trans fA fB) z := by
    rw [← h1.deriv_eq]
    exact deriv_comp z (hB.hol.differentiableAt (isOpen_uh.mem_nhds (hm hz))) hdz
  obtain ⟨a1, a2⟩ := hA.lift.2 z hz.2
  obtain ⟨b1, b2⟩ := hB.lift.2 _ (hm hz)
  have h3 : deriv (trans fA fB) z ≠ 0 := fun h => a1 (by rw [h2, h, mul_zero])
  refine ⟨h3, ?_⟩
  have h4 : deriv (trans fA fB) z = deriv fA z / deriv fB (trans fA fB z) := by rw [h2, mul_div_cancel_left₀ _ b1]
  have h5 : ‖deriv (trans fA fB) z‖ = ‖deriv fA z‖ / ‖deriv fB (trans fA fB z)‖ := by rw [h4, norm_div]
  have h6 : (‖deriv fB (trans fA fB z)‖ : ℂ) ≠ 0 := by simpa using b1
  have h7 : cis (θB (trans fA fB z)) ≠ 0 := Complex.exp_ne_zero _
  have h8 : cis (θA z - θB (trans fA fB z)) * cis (θB (trans fA fB z)) = cis (θA z) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h5, h4, div_eq_iff b1]
  generalize deriv fB (trans fA fB z) = β at *
  generalize ‖deriv fA z‖ = m at *
  generalize ‖β‖ = n at *
  rw [a2, b2, ← h8]
  push_cast
  field_simp

end IGBlueprint.Lib.N59_1Fin
