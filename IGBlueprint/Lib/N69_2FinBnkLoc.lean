import IGBlueprint.Lib.N59_1FinFld

/-!
# Node 69.2, `BankStep`: the coordinate change from a chart which is only known near the tip

`Loc U f θ`: `f` is a chart on the upper part of the open set `U`. The coordinate change `N59_1Fin.trans f fB` has the properties of `N59_1FinMap` if the first
chart is only a chart on `U` (there it is a chart of the half-plane).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open QuantumZipper (Hbar)

/-- A chart on the upper part of `U`. -/
structure Loc (U : Set ℂ) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  cont : ContinuousOn f (U ∩ Hbar)
  hol : DifferentiableOn ℂ f (U ∩ H)
  inj : InjOn f (U ∩ H)
  lift : Lift (U ∩ H) f θ

variable {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {U : Set ℂ}

/-- **The coordinate change near a real point.** -/
theorem loc_local (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    ∃ δ > 0, ball (x : ℂ) δ ⊆ U ∧ RH (N59_1Fin.trans fA fB) x δ ∧ (∀ z ∈ ball (x : ℂ) δ, z ∈ Hbar → fB (N59_1Fin.trans fA fB z) = fA z) ∧
      ∀ z ∈ ball (x : ℂ) δ, 0 < (deriv (N59_1Fin.trans fA fB) z).re := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU.isOpen _ hx
  obtain ⟨G, δ, hδ, hδr, h1, h2, h3, h4, h5, h6⟩ := collar hB (ψ := fA) (p := x) hr (hA.cont.mono (inter_subset_inter_left _ hrU))
    (hA.hol.mono (inter_subset_inter_left _ hrU)) (fun z hz => hU.up z (hrU hz.1) hz.2) (hA.inj.mono (inter_subset_inter_left _ hrU))
    fun y hy => hU.real y (hrU hy)
  have he : EqOn (N59_1Fin.trans fA fB) G (ball (x : ℂ) δ) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [trans_low h, h6 z hz h]
    · unfold N59_1Fin.trans
      rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.ge)]
      refine extendFrom_eq (mem_closure_uh h.ge) ?_
      have h7 : Tendsto G (𝓝[H] z) (𝓝 (G z)) :=
        ((h1.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto).mono_left nhdsWithin_le_nhds
      refine h7.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw hw'
      exact h2 w hw' hw
    · rw [trans_up h, h2 z hz h]
  have he' : ∀ z ∈ ball (x : ℂ) δ, deriv (N59_1Fin.trans fA fB) z = deriv G z := fun z hz =>
    (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  refine ⟨δ, hδ, (ball_subset_ball hδr).trans hrU, ⟨h1.diff.congr he, fun y hy => by rw [he hy]; exact h1.real y hy⟩, ?_, ?_⟩
  · intro z hz h
    rw [he hz]; exact h4 z hz h
  · intro z hz
    rw [he' z hz]; exact h5 z hz

theorem loc_conj (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {z : ℂ} (hz : z ∈ U) :
    N59_1Fin.trans fA fB (conj z) = conj (N59_1Fin.trans fA fB z) := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ H := by show 0 < (conj z).im; rw [Complex.conj_im]; linarith
    rw [trans_low h, trans_up h1, Complex.conj_conj]
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    obtain ⟨δ, hδ, -, h1, -⟩ := loc_local hA hB hU (x := z.re) (hz' ▸ hz)
    have h2 := h1.real z.re (mem_ball_self hδ)
    rw [hz', Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.2 h2).symm
  · rw [trans_up h, trans_low (by rw [Complex.conj_im]; linarith), Complex.conj_conj]

/-- **The coordinate change lifts the charts.** -/
theorem loc_eq (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {z : ℂ} (hz : z ∈ U) (h : z ∈ Hbar) :
    fB (N59_1Fin.trans fA fB z) = fA z := by
  rcases (show (0 : ℝ) ≤ z.im from h).eq_or_lt with h1 | h1
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h1])
    obtain ⟨δ, hδ, -, -, h2, -⟩ := loc_local hA hB hU (x := z.re) (hz' ▸ hz)
    rw [hz']
    exact h2 _ (mem_ball_self hδ) (by show (0 : ℝ) ≤ ((z.re : ℝ) : ℂ).im; simp)
  · rw [trans_up h1]; exact inv_right (hU.up z hz h1)

theorem loc_real (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x : ℝ} (hx : (x : ℂ) ∈ U) : (N59_1Fin.trans fA fB x).im = 0 := by
  obtain ⟨δ, hδ, -, h1, -⟩ := loc_local hA hB hU hx
  exact h1.real x (mem_ball_self hδ)

/-- **The coordinate change is holomorphic.** -/
theorem loc_diff (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) : DifferentiableOn ℂ (N59_1Fin.trans fA fB) U := by
  have hup : ∀ z ∈ U, z ∈ H → DifferentiableAt ℂ (fun w => inv fB (fA w)) z := fun z hz h =>
    ((inv_diff hB).differentiableAt ((open_image hB).mem_nhds (hU.up z hz h))).comp z
      (hA.hol.differentiableAt ((hU.isOpen.inter isOpen_uh).mem_nhds ⟨hz, h⟩))
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ H := by show 0 < (conj z).im; rw [Complex.conj_im]; linarith
    refine (conj_diff (hup _ (hU.symm z hz) h1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
    exact trans_low hw
  · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    obtain ⟨δ, hδ, -, h1, -⟩ := loc_local hA hB hU (x := z.re) (hz' ▸ hz)
    rw [hz']
    exact h1.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  · refine (hup z hz h).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_uh.mem_nhds h] with w hw
    exact trans_up hw

/-- The derivative is positive on the real line. -/
theorem loc_deriv (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    0 < deriv (N59_1Fin.trans fA fB) (x : ℂ) := by
  obtain ⟨δ, hδ, -, h1, -, h2⟩ := loc_local hA hB hU hx
  rw [Complex.lt_def]
  exact ⟨by simpa using h2 _ (mem_ball_self hδ), by simpa using (h1.deriv.real x (mem_ball_self hδ)).symm⟩

theorem loc_inj_up (hA : Loc U fA θA) (hU : Over fA fB U) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (h : z ∈ H) (h' : w ∈ H)
    (he : N59_1Fin.trans fA fB z = N59_1Fin.trans fA fB w) : z = w := by
  rw [trans_up h, trans_up h'] at he
  refine hA.inj ⟨hz, h⟩ ⟨hw, h'⟩ ?_
  rw [← inv_right (hU.up z hz h), he, inv_right (hU.up w hw h')]

theorem loc_sign (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) {z : ℂ} (hz : z ∈ U) :
    (0 < z.im ↔ 0 < (N59_1Fin.trans fA fB z).im) ∧ (z.im < 0 ↔ (N59_1Fin.trans fA fB z).im < 0) := by
  have h1 : ∀ z ∈ U, 0 < z.im → 0 < (N59_1Fin.trans fA fB z).im := fun z hz h => trans_mem hU hz h
  have h2 : ∀ z ∈ U, z.im < 0 → (N59_1Fin.trans fA fB z).im < 0 := fun z hz h => by
    have h3 := h1 _ (hU.symm z hz) (by rw [Complex.conj_im]; linarith)
    rw [loc_conj hA hB hU hz, Complex.conj_im] at h3
    linarith
  have h3 : z.im = 0 → (N59_1Fin.trans fA fB z).im = 0 := fun h => by
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    rw [hz']; exact loc_real hA hB hU (hz' ▸ hz)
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
theorem loc_inj (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) : InjOn (N59_1Fin.trans fA fB) U := by
  intro z hz w hw he
  obtain ⟨a1, a2⟩ := loc_sign hA hB hU hz
  obtain ⟨b1, b2⟩ := loc_sign hA hB hU hw
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h' : w.im < 0 := b2.2 (he ▸ a2.1 h)
    have h1 := loc_inj_up hA hU (hU.symm z hz) (hU.symm w hw) (by show 0 < (conj z).im; rw [Complex.conj_im]; linarith)
      (by show 0 < (conj w).im; rw [Complex.conj_im]; linarith)
      (by rw [loc_conj hA hB hU hz, loc_conj hA hB hU hw, he])
    simpa using congrArg conj h1
  · have h' : w.im = 0 := by
      rcases lt_trichotomy w.im 0 with h1 | h1 | h1
      · have := a2.2 (he ▸ b2.1 h1); linarith
      · exact h1
      · have := a1.2 (he ▸ b1.1 h1); linarith
    by_contra hne
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h'])
    have hd := loc_diff hA hB hU
    have key : ∀ v ∈ U, v = (v.re : ℂ) → map (N59_1Fin.trans fA fB) (𝓝 v) = 𝓝 (N59_1Fin.trans fA fB v) := fun v hv hv' =>
      ((hd.analyticAt (hU.isOpen.mem_nhds hv)).hasStrictDerivAt).map_nhds_eq (by
        rw [hv']; exact (loc_deriv hA hB hU (hv' ▸ hv)).ne')
    obtain ⟨V, W, hV, hW, hzV, hwW, hVW⟩ := t2_separation hne
    have h1 : N59_1Fin.trans fA fB '' (V ∩ U) ∈ 𝓝 (N59_1Fin.trans fA fB z) := by
      rw [← key z hz hz']; exact image_mem_map (inter_mem (hV.mem_nhds hzV) (hU.isOpen.mem_nhds hz))
    have h2 : N59_1Fin.trans fA fB '' (W ∩ U) ∈ 𝓝 (N59_1Fin.trans fA fB z) := by
      rw [he, ← key w hw hw']; exact image_mem_map (inter_mem (hW.mem_nhds hwW) (hU.isOpen.mem_nhds hw))
    have h3 : N59_1Fin.trans fA fB z ∈ closure H := mem_closure_uh (by
      by_contra h4
      have := a2.2 (not_le.1 h4); linarith)
    obtain ⟨v, ⟨⟨v₁, hv₁, e1⟩, ⟨v₂, hv₂, e2⟩⟩, hv⟩ := mem_closure_iff_nhds.1 h3 _ (inter_mem h1 h2)
    have hv1 : v₁ ∈ H := (loc_sign hA hB hU hv₁.2).1.2 (e1 ▸ hv)
    have hv2 : v₂ ∈ H := (loc_sign hA hB hU hv₂.2).1.2 (e2 ▸ hv)
    have h5 := loc_inj_up hA hU hv₁.2 hv₂.2 hv1 hv2 (e1.trans e2.symm)
    exact disjoint_left.1 hVW hv₁.1 (h5 ▸ hv₂.1)
  · exact loc_inj_up hA hU hz hw h (b1.2 (he ▸ a1.1 h)) he

/-- **The change of the arguments.** -/
theorem loc_lift (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) :
    Lift (U ∩ H) (N59_1Fin.trans fA fB) fun z => θA z - θB (N59_1Fin.trans fA fB z) := by
  have ho : IsOpen (U ∩ H) := hU.isOpen.inter isOpen_uh
  have hd := loc_diff hA hB hU
  have hm : MapsTo (N59_1Fin.trans fA fB) (U ∩ H) H := fun z hz => trans_mem hU hz.1 hz.2
  refine ⟨hA.lift.1.sub (hB.lift.1.comp (hd.continuousOn.mono inter_subset_left) hm), fun z hz => ?_⟩
  have h1 : fB ∘ N59_1Fin.trans fA fB =ᶠ[𝓝 z] fA := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact loc_eq hA hB hU hw.1 (H_sub hw.2)
  have hdz := hd.differentiableAt (hU.isOpen.mem_nhds hz.1)
  have h2 : deriv fA z = deriv fB (N59_1Fin.trans fA fB z) * deriv (N59_1Fin.trans fA fB) z := by
    rw [← h1.deriv_eq]
    exact deriv_comp z (hB.hol.differentiableAt (isOpen_uh.mem_nhds (hm hz))) hdz
  obtain ⟨a1, a2⟩ := hA.lift.2 z hz
  obtain ⟨b1, b2⟩ := hB.lift.2 _ (hm hz)
  have h3 : deriv (N59_1Fin.trans fA fB) z ≠ 0 := fun h => a1 (by rw [h2, h, mul_zero])
  refine ⟨h3, ?_⟩
  have h4 : deriv (N59_1Fin.trans fA fB) z = deriv fA z / deriv fB (N59_1Fin.trans fA fB z) := by rw [h2, mul_div_cancel_left₀ _ b1]
  have h5 : ‖deriv (N59_1Fin.trans fA fB) z‖ = ‖deriv fA z‖ / ‖deriv fB (N59_1Fin.trans fA fB z)‖ := by rw [h4, norm_div]
  have h6 : (‖deriv fB (N59_1Fin.trans fA fB z)‖ : ℂ) ≠ 0 := by simpa using b1
  have h7 : cis (θB (N59_1Fin.trans fA fB z)) ≠ 0 := Complex.exp_ne_zero _
  have h8 : cis (θA z - θB (N59_1Fin.trans fA fB z)) * cis (θB (N59_1Fin.trans fA fB z)) = cis (θA z) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h5, h4, div_eq_iff b1]
  generalize deriv fB (N59_1Fin.trans fA fB z) = β at *
  generalize ‖deriv fA z‖ = m at *
  generalize ‖β‖ = n at *
  rw [a2, b2, ← h8]
  push_cast
  field_simp

/-- **The field in the coordinate change.** -/
theorem loc_field (hA : Loc U fA θA) (hB : Plate fB θB) (hU : Over fA fB U) (c : ℝ) (g : HField) :
    coordField (upWin hU.isOpen) fA θA c g =
      coordField (upWin hU.isOpen) (N59_1Fin.trans fA fB) (fun z => θA z - θB (N59_1Fin.trans fA fB z)) c (coordField hWin fB θB c g) := by
  have hm : MapsTo (N59_1Fin.trans fA fB) (points (upWin hU.isOpen)) (points hWin) := fun z hz => trans_mem hU hz.1 hz.2
  have hl := loc_lift hA hB hU
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := upWin hU.isOpen) c hB.hol hB.inj hB.up hB.lift.1
    ((loc_diff hA hB hU).mono fun z (hz : z ∈ U ∩ H) => hz.1)
    ((loc_inj hA hB hU).mono fun z (hz : z ∈ U ∩ H) => hz.1) hm hl.1
    (fun z (hz : z ∈ U ∩ H) => loc_eq hA hB hU hz.1 (H_sub hz.2)) (fun z _ => by ring) g).symm

end IGBlueprint.Lib.N69_2Fin
