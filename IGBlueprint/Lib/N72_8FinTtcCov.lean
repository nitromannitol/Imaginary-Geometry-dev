import IGBlueprint.Lib.N72_8FinTtcClk
import IGBlueprint.Lib.N72_8FinTtcRef
import IGBlueprint.Lib.N72_8FinSlrCht
import IGBlueprint.Lib.CoverDeck
import IGBlueprint.Lib.N77_3FinInner

/-!
# Node 72.8, `TurnCone`: the cap in the chart of the cut

* `deck`: one turn `m` takes the cap of the stage into the image of the chart `f`, off the walk.
* `rbc_f`: near a point of the line in `O` the chart `f` is real on the line.
* `cover`: the map `G₁` of the half disc into the plane of the walk, `f ∘ G₁ = turn ∘ F`; on the base it is the walk itself, `G₁ x = A (n x)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N59_2Fin (sh)
open IGBlueprint.Lib.N72_5Fin (mE kE mE_mem mE_cont mE_kE kE_cont kE_maps kE_inj)
open IGBlueprint.Lib.N6_3Nest (cdisk)
open IGBlueprint.Lib.N13_1Fin (Sem)

theorem cone_shift (m : ℤ) (y : Sph) : coneProjection (coverShift m y) = coneProjection y := by
  rw [N72_3Fin.cone_eq]; exact CoverDeck.coverDisk_shift 1 m y

theorem turn_sh (m : ℤ) {v : ℂ} (hv : v ∈ H) : coverTurn (sh m v) = coverTurn v + 2 * π * m * Complex.I := by
  have h0 := ne0 hv
  have h1 := N59_2Fin.den_ne m (show 0 < v.im from hv)
  unfold coverTurn sh
  field_simp
  ring

theorem shift_uni {m m' : ℤ} {v : ℂ} (hv : v ∈ H) (h : coverShift m (pt v) = coverShift m' (pt v)) : m = m' := by
  rw [N59_2Fin.shift_H m hv, N59_2Fin.shift_H m' hv] at h
  have h1 := congrArg coverTurn (OnePoint.coe_injective h)
  rw [turn_sh m hv, turn_sh m' hv] at h1
  have h2 : (2 * π * Complex.I : ℂ) * m = 2 * π * Complex.I * m' := by linear_combination h1
  have h3 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  exact_mod_cast mul_left_cancel₀ h3 h2

variable {D : Dat}

namespace Dat.Ok

/-- The map of the receiver on the open half disc. -/
theorem F_up (h : D.Ok) {z : ℂ} (hz : z ∈ halfDisk D.R.radius) : ∃ v ∈ points D.W, v ∈ H ∧ D.R.F (pt z) = pt v := by
  obtain ⟨v, hv, e⟩ := h.st.into ⟨z, by rw [h.cap_eq]; exact hz, rfl⟩
  exact ⟨v, hv, h.st.up hv, e.symm⟩

theorem F_cont (h : D.Ok) : ContinuousOn (fun z : ℂ => D.R.F (pt z)) {z | 0 ≤ z.im ∧ ‖z‖ ≤ D.R.radius} :=
  h.st.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N62_8Fin.mem_rim h.st.rad hz.1 (by rw [h.st.ctr, Complex.ofReal_zero, sub_zero]; exact hz.2)

/-- **One turn takes the cap into the image of `f`.** -/
theorem deck (h : D.Ok) : ∃ m : ℤ, ∀ z ∈ halfDisk D.R.radius, ∃ y ∈ D.O ∩ half, y ∉ D.A.trace ∧ D.f y = coverShift m (D.R.F (pt z)) := by
  have h1 : ∀ z ∈ halfDisk D.R.radius, ∃ m : ℤ, ∃ y ∈ D.O ∩ half, y ∉ D.A.trace ∧ D.f y = coverShift m (D.R.F (pt z)) := fun z hz => by
    obtain ⟨v, -, hv, e⟩ := h.F_up hz
    obtain ⟨y, hy, hy1, hy2⟩ := h.inside _ ⟨pt z, ⟨z, by rw [h.cap_eq]; exact hz, rfl⟩, rfl⟩
    obtain ⟨u, hu, e2⟩ := h.sub (h.chart.1.1.2.2.1.mapsTo hy.2)
    rw [← e2, e] at hy2
    obtain ⟨m, -, hm⟩ := shift_cases hv hu hy2.symm
    exact ⟨m, y, hy, hy1, by rw [e, ← hm, e2]⟩
  choose! M hM using h1
  have hU : ∀ z ∈ halfDisk D.R.radius, coverShift (M z) (D.R.F (pt z)) ∈ D.U := fun z hz => by
    obtain ⟨y, hy, -, e⟩ := hM z hz
    rw [← e]; exact h.chart.1.1.2.2.1.mapsTo hy.2
  have hu : ∀ z ∈ halfDisk D.R.radius, ∀ m, coverShift m (D.R.F (pt z)) ∈ D.U → m = M z := fun z hz m hm => by
    obtain ⟨v, -, hv, e⟩ := h.F_up hz
    have h2 := h.inj hm (hU z hz) (by rw [cone_shift, cone_shift])
    rw [e] at h2; exact shift_uni hv h2
  have hopen := N26_2.isOpen_halfDisk D.R.radius
  have hpre : IsPreconnected (halfDisk D.R.radius) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hc : ContinuousOn M (halfDisk D.R.radius) := fun z hz => by
    have h3 : ContinuousOn (fun w : ℂ => coverShift (M z) (D.R.F (pt w))) (halfDisk D.R.radius) :=
      (N59_2Fin.continuous_coverShift _).comp_continuousOn (h.F_cont.mono fun w hw => ⟨le_of_lt hw.1, (mem_ball_zero_iff.1 hw.2).le⟩)
    have h4 := (h3 z hz).preimage_mem_nhdsWithin (h.chart.1.1.2.1.1.mem_nhds (hU z hz))
    refine (tendsto_const_nhds (x := M z)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, h4] with w hw hw' using hu w hw _ hw'
  have hz0 : (((D.R.radius / 2 : ℝ) : ℂ) * Complex.I) ∈ halfDisk D.R.radius := by
    have h5 := h.st.rad
    refine ⟨?_, ?_⟩
    · show 0 < (((D.R.radius / 2 : ℝ) : ℂ) * Complex.I).im
      simp [h5]
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  exact ⟨M (((D.R.radius / 2 : ℝ) : ℂ) * Complex.I), fun z hz => by rw [hpre.constant hc hz0 hz]; exact hM z hz⟩

theorem f_cl (h : D.Ok) : MapsTo D.f (closure half) (closure half) := fun y hy => by
  have h1 : MapsTo D.f half half := fun z hz => h.sub (h.chart.1.1.2.2.1.mapsTo hz)
  exact closure_mono h1.image_subset (h.chart.1.2.image_closure ⟨y, hy, rfl⟩)

/-- **The chart of the cut near a point of the line** in `O`. -/
theorem rbc_f (h : D.Ok) {c : ℝ} (hO : realPt c ∈ D.O) (h0 : D.f (realPt c) ≠ pt 0) (h1 : D.f (realPt c) ≠ pole) :
    ∃ δ > 0, IsRealBoundaryConformal (localCoord D.f) c δ ∧ ∀ z ∈ Hbar ∩ ball (c : ℂ) δ, pt z ∈ D.O ∧ D.f (pt z) = pt (localCoord D.f z) ∧ localCoord D.f z ≠ 0 := by
  obtain ⟨fp, Fd, Fm, Fi⟩ := N72_6Fin.Car.chart_facts h.chart h.sub
  have hcl : ∀ z ∈ Hbar, pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half hz
  have hfc : ContinuousOn (fun z : ℂ => D.f (pt z)) Hbar := h.chart.1.2.comp OnePoint.continuous_coe.continuousOn hcl
  have hc : (c : ℂ) ∈ Hbar := (Complex.ofReal_im c).ge
  have e0 : ∀ᶠ z : ℂ in 𝓝[Hbar] (c : ℂ), pt z ∈ D.O :=
    nhdsWithin_le_nhds (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (h.opn.mem_nhds hO))
  have e1 : ∀ᶠ z in 𝓝[Hbar] (c : ℂ), pt z ∈ D.O ∧ D.f (pt z) ≠ pt 0 ∧ D.f (pt z) ≠ pole :=
    e0.and (((hfc c hc).eventually (isOpen_ne.mem_nhds h0)).and ((hfc c hc).eventually (isOpen_ne.mem_nhds h1)))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 e1
  have k1 : ∀ z ∈ Hbar ∩ ball (c : ℂ) δ, pt z ∈ D.O ∧ D.f (pt z) = pt (localCoord D.f z) ∧ localCoord D.f z ≠ 0 := fun z hz => by
    obtain ⟨a1, a2, a3⟩ := hb ⟨hz.2, hz.1⟩
    have a4 : D.f (pt z) = pt (localCoord D.f z) := (N57_2Fin.pt_value a3).symm
    exact ⟨a1, a4, fun e => a2 (by rw [a4, e])⟩
  refine ⟨δ, hδ, ⟨Fd.mono inter_subset_left, fun z hz => ?_, fun z hz h2 => ?_, fun z hz => Fm hz.1, Fi.mono inter_subset_left⟩, k1⟩
  · have h3 := k1 z hz
    refine ContinuousWithinAt.mono (t := Hbar) ?_ inter_subset_left
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => D.f (pt z)) (N4_5.continuousAt_value (by rw [h3.2.1]; exact OnePoint.coe_ne_infty _)) (hfc z hz.1)
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h2)
    have h3 := k1 z ⟨h2.ge, hz⟩
    have h4 := h.bdr z.re (by show pt ((z.re : ℝ) : ℂ) ∈ D.O; rw [← e]; exact h3.1)
    have h5 : D.f (pt z) ∉ half := by
      rw [N1_2.isRegion_half.1.frontier_eq] at h4
      rw [e]; exact h4.2
    have h6 : D.f (pt z) ∈ closure half := h.f_cl (hcl z h2.ge)
    rw [h3.2.1] at h5
    rw [h3.2.1] at h6
    by_contra h7
    exact h5 ⟨_, lt_of_le_of_ne (N59_2Fin.closure_half_im h6) (Ne.symm h7), rfl⟩

end Dat.Ok

theorem kE_zero : kE 0 = pt 0 := by
  unfold N72_5Fin.kE
  rw [ite_eq_right Complex.I_ne_zero.symm, N72_5Fin.sE_eq, zero_div]

theorem sc_mem {r₁ : ℝ} (hr : 0 < r₁) {z : ℂ} (h1 : 0 ≤ z.im) (h2 : ‖z‖ ≤ r₁) : z / r₁ ∈ cdisk 1 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.div_ofReal_im]; exact div_nonneg h1 hr.le
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact (div_le_one hr).2 h2

theorem kE_half {r₁ : ℝ} (hr : 0 < r₁) {z : ℂ} (hz : z ∈ halfDisk r₁) : ∃ v ∈ H, kE (z / r₁) = pt v := by
  have hn : ‖z / r₁‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact (div_lt_one hr).2 (mem_ball_zero_iff.1 hz.2)
  have h1 : z / r₁ ≠ Complex.I := fun e => by rw [e, Complex.norm_I] at hn; exact lt_irrefl _ hn
  have h2 : 0 < (z / r₁).im := by rw [Complex.div_ofReal_im]; exact div_pos hz.1 hr
  refine ⟨N72_5Fin.sE (z / r₁), ?_, by unfold N72_5Fin.kE; exact ite_eq_right h1⟩
  show 0 < (N72_5Fin.sE (z / r₁)).im
  rw [N72_5Fin.sE_im]
  have h3 : 1 + (z / r₁) ^ 2 ≠ 0 := fun h => h1 ((N72_5Fin.den_zero h2.le).1 h)
  have h4 : 0 < Complex.normSq (1 + (z / r₁) ^ 2) := Complex.normSq_pos.2 h3
  have h5 : 0 < 1 - ‖z / r₁‖ ^ 2 := by nlinarith [norm_nonneg (z / r₁)]
  positivity

namespace Dat.Ok

/-- **The cap goes through the plane of the walk.** -/
theorem factor (h : D.Ok) {r₁ : ℝ} (hr : 0 < r₁) (hr1 : r₁ < D.R.radius) {m : ℤ}
    (hm : ∀ z ∈ halfDisk D.R.radius, ∃ y ∈ D.O ∩ half, y ∉ D.A.trace ∧ D.f y = coverShift m (D.R.F (pt z))) :
    ∃ φ : SphereMap, Sem φ ∧ (∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ r₁ → D.f (φ (kE (z / r₁))) = coverShift m (D.R.F (pt z))) ∧ ∀ y ∈ half, φ y ∈ D.O ∧ φ y ∉ D.A.trace := by
  set χ : SphereMap := fun y => coverShift m (D.R.F (pt (r₁ * mE y))) with hχ
  have s1 : ∀ y ∈ closure half, 0 ≤ (r₁ * mE y : ℂ).im ∧ ‖(r₁ * mE y : ℂ)‖ ≤ r₁ := fun y hy => Slr.small_im hr hy
  have s2 : ∀ z ∈ H, (r₁ * mE (pt z) : ℂ) ∈ halfDisk D.R.radius := fun z hz =>
    ⟨Slr.small_H hr hz, mem_ball_zero_iff.2 ((s1 _ (N4_5.pt_mem_closure_half (le_of_lt hz))).2.trans_lt hr1)⟩
  have hc : ContinuousOn χ (closure half) := (N59_2Fin.continuous_coverShift m).comp_continuousOn
    (h.F_cont.comp (continuousOn_const.mul mE_cont) fun y hy => ⟨(s1 y hy).1, (s1 y hy).2.trans hr1.le⟩)
  have hinj : InjOn χ half := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    have c1 := N4_5.pt_mem_closure_half (le_of_lt hz)
    have c2 := N4_5.pt_mem_closure_half (le_of_lt hz')
    have rm : ∀ z ∈ halfDisk D.R.radius, pt z ∈ D.R.rim := fun z hz => N62_8Fin.mem_rim h.st.rad (le_of_lt hz.1)
      (by rw [h.st.ctr, Complex.ofReal_zero, sub_zero]; exact (mem_ball_zero_iff.1 hz.2).le)
    have h1 := h.st.inj (rm _ (s2 z hz)) (rm _ (s2 z' hz')) (N59_2Fin.shift_inj m e)
    exact N72_5Fin.mE_inj c1 c2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (OnePoint.coe_injective h1))
  have hU : ∀ y ∈ half, χ y ∈ D.U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, -, e⟩ := hm _ (s2 z hz)
    rw [hχ]; dsimp only
    rw [← e]; exact h.chart.1.1.2.2.1.mapsTo hy.2
  have ev : ∀ z ∈ H, localCoord χ z = sh m (localCoord D.R.F (r₁ * mE (pt z))) := fun z hz => by
    obtain ⟨v, -, hv, e⟩ := h.F_up (s2 z hz)
    show value (coverShift m (D.R.F (pt (r₁ * mE (pt z))))) = sh m (value (D.R.F (pt (r₁ * mE (pt z)))))
    rw [e, N59_2Fin.shift_H m hv]; rfl
  have hd : DifferentiableOn ℂ (localCoord χ) H := by
    refine DifferentiableOn.congr ?_ ev
    have d1 : DifferentiableOn ℂ (fun z : ℂ => (r₁ * mE (pt z) : ℂ)) H := fun z hz => ((N72_5Fin.mE_diff hz).const_mul (r₁ : ℂ)).differentiableWithinAt
    have d2 : DifferentiableOn ℂ (fun z => localCoord D.R.F (r₁ * mE (pt z))) H := h.st.diff.comp d1 fun z hz => by rw [h.cap_eq]; exact s2 z hz
    intro z hz
    obtain ⟨v, -, hv, e⟩ := h.F_up (s2 z hz)
    have e2 : localCoord D.R.F (r₁ * mE (pt z)) = v := by show value (D.R.F _) = v; rw [e]; rfl
    refine (d2 z hz).div ((differentiableWithinAt_const _).sub ((d2 z hz).const_mul _)) ?_
    rw [e2]; exact N59_2Fin.den_ne m hv
  have hS : Sem χ := ⟨hc, hinj, fun y hy => h.sub (hU y hy), hd⟩
  obtain ⟨φ, hφ, he⟩ := N77_3Fin.Sup.factor_plane h.chart.1 (N77_3Fin.Sup.sem_cht hS).1 (image_subset_iff.2 hU) fun hp => N17_2Comp.pole_not_mem_half (h.sub hp)
  refine ⟨φ, hφ, fun z h1 h2 => ?_, ?_⟩
  · rw [he _ (kE_maps (sc_mem hr h1 h2))]
    show coverShift m (D.R.F (pt (r₁ * mE (kE (z / r₁))))) = _
    rw [mE_kE (sc_mem hr h1 h2), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hy1, e⟩ := hm _ (s2 z hz)
    have h1 : φ (pt z) = y := h.chart.1.1.2.2.1.injOn (hφ.up ⟨z, hz, rfl⟩) hy.2 ((he _ (N4_5.pt_mem_closure_half (le_of_lt hz))).trans e.symm)
    rw [h1]; exact ⟨hy.1, hy1⟩

end Dat.Ok

end IGBlueprint.Lib.N72_8Fin.Ttc
