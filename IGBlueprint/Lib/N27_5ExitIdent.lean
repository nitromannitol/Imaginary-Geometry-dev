import IGBlueprint.Traversals
import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5ExitFieldId
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N21_2PullRestrict

/-! The exit field read in a small disk of the target window. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N21_3 N29_1 N5_3LiftDivide

theorem exit_hasDerivAt_inv {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f W) (hi : InjOn f W) {w : ℂ} (hw : w ∈ W) :
    HasDerivAt (invFunOn f W) (deriv f w)⁻¹ (f w) := by
  have hs : HasStrictDerivAt f (deriv f w) w :=
    (hd.analyticAt (hW.mem_nhds hw)).hasStrictDerivAt
  have h0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hW hd hi hw
  set F := hs.hasStrictFDerivAt_equiv h0 with hF
  set G := F.localInverse f _ w with hG
  have h2 : ∀ᶠ y in 𝓝 (f w), f (G y) = y := F.eventually_right_inverse
  have h3 : ContinuousAt G (f w) := F.localInverse_continuousAt
  have h4 : G (f w) = w := F.localInverse_apply_image
  have h5 : HasDerivAt G (deriv f w)⁻¹ (f w) :=
    HasDerivAt.of_local_left_inverse h3 (by rw [h4]; exact hs.hasDerivAt) h0 h2
  refine h5.congr_of_eventuallyEq ?_
  have h6 : ∀ᶠ y in 𝓝 (f w), G y ∈ W := by
    have h7 := h3.tendsto
    rw [h4] at h7
    exact h7.eventually (hW.mem_nhds hw)
  filter_upwards [h2, h6] with y hy hyW
  have hm : ∃ a ∈ W, f a = y := ⟨G y, hyW, hy⟩
  exact hi (invFunOn_mem hm) hyW ((invFunOn_eq hm).trans hy.symm)

theorem exit_differentiableOn_inv {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f W) (hi : InjOn f W) :
    DifferentiableOn ℂ (invFunOn f W) (f '' W) := by
  rintro _ ⟨w, hw, rfl⟩
  exact (exit_hasDerivAt_inv hW hd hi hw).differentiableAt.differentiableWithinAt

theorem exit_argOf_inv {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  have hc : IGBlueprint.cis (-x) = (IGBlueprint.cis x)⁻¹ := by
    unfold IGBlueprint.cis
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  conv_lhs => rw [h.2]
  rw [hc, mul_inv, norm_inv, ofReal_inv]

theorem exit_harmonic_inv {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f W) (hi : InjOn f W) (hl : Lift W f α) (χ : ℝ)
    {E : Window} (hE : points E ⊆ f '' W) :
    Harmonic (points E) (fun y => χ * α (invFunOn f W y)) := by
  set g := invFunOn f W with hg
  have hgW : MapsTo g (points E) W := fun y hy => invFunOn_mem (hE hy)
  have hgd : DifferentiableOn ℂ g (points E) := (exit_differentiableOn_inv hW hd hi).mono hE
  have hlift : Lift (points E) g (fun y => -α (g y)) := by
    refine ⟨(hl.1.comp hgd.continuousOn hgW).neg, fun y hy => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hE hy
    have hgw : g (f w) = w := hi.leftInvOn_invFunOn hw
    have hdg : deriv g (f w) = (deriv f w)⁻¹ := (exit_hasDerivAt_inv hW hd hi hw).deriv
    change ArgOf (-α (g (f w))) (deriv g (f w))
    rw [hgw, hdg]
    exact exit_argOf_inv (hl.2 w hw)
  have h := N4_1.harmonicOnNhd_lift E.isOpen hgd hlift
  intro y hy
  have h' := (h y hy).const_smul (c := -χ)
  have e : (-χ) • (fun y => -α (g y)) = fun y => χ * α (g y) := by
    funext z
    simp
  rwa [e] at h'

/-- The field of a disk of the target window, as a pull of the exit field. -/
theorem exit_field_pull {U M D : Window} {F : ℂ → ℂ} {z0 : ℂ} {α βe β1 : ℂ → ℝ} {χ : ℝ}
    {W : Set ℂ} (hW : IsOpen W) (hWM : W ⊆ points M)
    (hF : DifferentiableOn ℂ F (points M)) (hFi : InjOn F (points M))
    (hFU : MapsTo F (points M) (points U)) (hβe : ContinuousOn βe (points M))
    (hDU : ∀ w ∈ points D, w - z0 ∈ points U) (hβ1 : ContinuousOn β1 (points D))
    (hl : Lift W (fun w => F w + z0) α)
    (hid : ∀ w ∈ W, F w + z0 ∈ points D → β1 (F w + z0) = βe w + χ * α w)
    {E : Window} (hE : points E ⊆ points D) (hEf : points E ⊆ (fun w => F w + z0) '' W)
    (T : Fld U) :
    restrictField E (pullAdd (U := U) D (fun w => w - z0) β1 T) =
      pullAdd (U := M) E (invFunOn (fun w => F w + z0) W)
        (fun y => χ * α (invFunOn (fun w => F w + z0) W y))
        (pullAdd (U := U) M F βe T) := by
  set f : ℂ → ℂ := fun w => F w + z0 with hf
  set g := invFunOn f W with hg
  have hfd : DifferentiableOn ℂ f W := (hF.mono hWM).add_const z0
  have hfi : InjOn f W := fun a ha b hb h => hFi (hWM ha) (hWM hb) (add_right_cancel h)
  have hgW : MapsTo g (points E) W := fun y hy => invFunOn_mem (hEf hy)
  have hfg : ∀ y ∈ points E, f (g y) = y := fun y hy => invFunOn_eq (hEf hy)
  have hgd : DifferentiableOn ℂ g (points E) := (exit_differentiableOn_inv hW hfd hfi).mono hEf
  have hgi : InjOn g (points E) := (invFunOn_injOn_image f W).mono hEf
  have hgM : MapsTo g (points E) (points M) := fun y hy => hWM (hgW hy)
  have hβc : ContinuousOn (fun y => χ * α (g y)) (points E) :=
    (hl.1.comp hgd.continuousOn hgW).const_mul χ
  have hsub : DifferentiableOn ℂ (fun w : ℂ => w - z0) (points D) :=
    differentiableOn_id.sub_const z0
  rw [N21_2.restrictField_pullAdd (U := U) (V := D) (W := E) hE
      hsub (fun a _ b _ h => sub_left_inj.1 h) hDU hβ1 T,
    N4_6FieldCompose.pullAdd_comp hF hFi hFU hβe hgd hgi hgM hβc T]
  refine N4_6FieldRead.pullAdd_congr_on T (fun y hy => ?_) (fun y hy => ?_)
  · have h := hfg y hy
    change y - z0 = F (g y)
    change F (g y) + z0 = y at h
    linear_combination -h
  · have h := hfg y hy
    have h' := hid (g y) (hgW hy) (by
      change f (g y) ∈ points D
      rw [h]
      exact hE hy)
    change β1 (f (g y)) = _ at h'
    rwa [h] at h'

/-- Pulling that field by the chart into a nest disk returns the exit field there. -/
theorem exit_field_coord {U M E A : Window} {F : ℂ → ℂ} {z0 : ℂ} {α : ℂ → ℝ} {χ : ℝ}
    {W : Set ℂ} (hW : IsOpen W) (hWM : W ⊆ points M) (hFM : DifferentiableOn ℂ F (points M))
    (hFi : InjOn F (points M)) (hl : Lift W (fun w => F w + z0) α)
    (hEf : points E ⊆ (fun w => F w + z0) '' W) (hA : points A ⊆ W)
    (hAE : MapsTo (fun w => F w + z0) (points A) (points E)) (T : Fld M) :
    coordField A (fun w => F w + z0) α χ
        (pullAdd (U := M) E (invFunOn (fun w => F w + z0) W)
          (fun y => χ * α (invFunOn (fun w => F w + z0) W y)) T) =
      restrictField A T := by
  have _ := hFM
  set f : ℂ → ℂ := fun w => F w + z0 with hf
  set g := invFunOn f W with hg
  have hfd : DifferentiableOn ℂ f W := (hFM.mono hWM).add_const z0
  have hfi : InjOn f W := fun a ha b hb h => hFi (hWM ha) (hWM hb) (add_right_cancel h)
  have hgW : MapsTo g (points E) W := fun y hy => invFunOn_mem (hEf hy)
  have hgd : DifferentiableOn ℂ g (points E) := (exit_differentiableOn_inv hW hfd hfi).mono hEf
  have hgi : InjOn g (points E) := (invFunOn_injOn_image f W).mono hEf
  have hgM : MapsTo g (points E) (points M) := fun y hy => hWM (hgW hy)
  have hβc : ContinuousOn (fun y => χ * α (g y)) (points E) :=
    (hl.1.comp hgd.continuousOn hgW).const_mul χ
  have hAM : A ≤ M := fun z hz => hWM (hA hz)
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp hgd hgi hgM hβc (hfd.mono hA) (hfi.mono hA) hAE
      ((hl.1.mono hA).const_mul (-χ)) T, ← N21_2.pullAdd_id_restrict hAM T]
  have hgf : ∀ z ∈ points A, g (f z) = z := fun z hz => hfi.leftInvOn_invFunOn (hA hz)
  refine N4_6FieldRead.pullAdd_congr_on T (fun z hz => ?_) (fun z hz => ?_)
  · exact hgf z hz
  · change χ * α (g (f z)) + -χ * α z = 0
    rw [hgf z hz]
    ring

theorem exit_continuousOn_log {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} {N : Nest} (hu : o.usable N) :
    ContinuousOn (exitLog e s o N) (points N.outer.inside) := by
  have h0 : (0 : ℂ) ∈ e.trace s := mem_insert _ _
  have hspec := N25_6.opening_sameBranch_specs o N hu
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hfc : ContinuousOn o.f (points N.outer.inside) := by
    intro w hw
    have hwH : 0 < w.im := exit_outer_subset hu.2.1 hw
    have hne : w - star o.z ≠ 0 := fun h => by
      have he := congrArg Complex.im h
      simp at he
      linarith
    have h1 : ContinuousAt (fun v => o.poleImage * (v - o.z) / (v - star o.z)) w :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hne
    exact h1.continuousWithinAt
  have hD : MapsTo o.f (points N.outer.inside) D := fun w hw => (exit_f_puncDisc hu hw).1
  have hne : ∀ w ∈ points N.outer.inside, ‖o.f w‖ ≠ 0 := fun w hw =>
    norm_ne_zero_iff.2 (exit_f_puncDisc hu hw).2
  have h1 : ContinuousOn (fun w => logAt D (diskB s (e.inv s)) 0 0 (o.f w))
      (points N.outer.inside) := (logAt_diskB hf h0).1.continuousOn.comp hfc hD
  have h2 : ContinuousOn (fun w => ((Real.log ‖o.f w‖ : ℝ) : ℂ)) (points N.outer.inside) :=
    continuous_ofReal.comp_continuousOn (hfc.norm.log hne)
  have h3 : ContinuousOn (fun w => (Opening.sameBranch N o.f o.a.w w : ℂ))
      (points N.outer.inside) :=
    continuous_ofReal.comp_continuousOn (hspec.1.1.mono subset_closure)
  exact ((h1.add continuousOn_const).sub h2).sub (h3.mul continuousOn_const)

/-- On a connected part of the nest reaching the tip, the sheet of the target disk is the marked
translate of the exit logarithm. -/
theorem exit_sheet_log {e : PlaneRay} {s : ℝ} (ht : e.atTip s) (hη : e.η s ≠ 0)
    {o : Opening} {N : Nest} {p : Seed} (ho : o.a = e.lifted p.ρ s) (hu : o.usable N)
    {D : Window} {l : Sheet} (hl : l.«over» D) {j : ℤ}
    (hmark : l.log (e.η s + l.z) = deck j (e.tipLog s)) (hmem : e.η s + l.z ∈ points D)
    {W : Set ℂ} (hWc : IsPreconnected W) (h0 : (0 : ℂ) ∈ closure W)
    (hWN : W ⊆ points N.outer.inside)
    (hWD : MapsTo (fun w => exitChart e s o w + l.z) W (points D)) :
    ∀ w ∈ W, l.log (exitChart e s o w + l.z) = deck j (exitLog e s o N w) := by
  have hf : reciprocalDisk (e.trace s) s (e.inv s) := ht.1
  set h : ℂ → ℂ := fun w => l.log (exitChart e s o w + l.z) - exitLog e s o N w with hh
  set T : Set ℂ := (AddSubgroup.zmultiples (2 * (π : ℂ) * I) : Set ℂ) with hT
  have hexp : ∀ w ∈ W, Complex.exp (exitLog e s o N w) = exitChart e s o w := fun w hw =>
    exit_exp_log hf hu (hWN hw)
  have hFc : ContinuousOn (exitChart e s o) W :=
    ((Complex.continuous_exp.comp_continuousOn ((exit_continuousOn_log hf hu).mono hWN))).congr
      fun w hw => (hexp w hw).symm
  have hhc : ContinuousOn h W :=
    (hl.1.continuousOn.comp (hFc.add continuousOn_const) hWD).sub
      ((exit_continuousOn_log hf hu).mono hWN)
  have hhT : MapsTo h W T := by
    intro w hw
    have h1 : Complex.exp (h w) = 1 := by
      rw [hh]
      dsimp only
      rw [Complex.exp_sub, hl.2 _ (hWD hw), hexp w hw, add_sub_cancel_right]
      refine div_self ?_
      rw [← hexp w hw]
      exact Complex.exp_ne_zero _
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [zsmul_eq_mul, hn]⟩
  have hdisc : IsDiscrete T :=
    ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * (π : ℂ) * I)))⟩
  intro w hw
  have hconst : ∀ v ∈ W, h v = h w := fun v hv =>
    hWc.constant_of_mapsTo (T := T) hdisc hhc hhT hv hw
  have hNB : NeBot (𝓝[W] (0 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 h0
  have hlog : Tendsto (exitLog e s o N) (𝓝[W] 0) (𝓝 (e.tipLog s)) :=
    (exit_tendsto_log ht hη ho hu).mono_left (nhdsWithin_mono 0 hWN)
  have hF : Tendsto (exitChart e s o) (𝓝[W] 0) (𝓝 (e.η s)) := by
    have h1 := (Complex.continuous_exp.tendsto _).comp hlog
    rw [exp_tipLog ht hη] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hexp v hv
  have hlc : ContinuousAt l.log (e.η s + l.z) :=
    (hl.1.differentiableAt (D.isOpen.mem_nhds hmem)).continuousAt
  have hlim : Tendsto h (𝓝[W] 0) (𝓝 (deck j (e.tipLog s) - e.tipLog s)) := by
    rw [← hmark]
    exact (hlc.tendsto.comp (hF.add_const l.z)).sub hlog
  have hlim2 : Tendsto h (𝓝[W] 0) (𝓝 (h w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (hconst v hv).symm
  have huniq := tendsto_nhds_unique hlim2 hlim
  have e1 : l.log (exitChart e s o w + l.z) = h w + exitLog e s o N w := by
    rw [hh]
    ring
  rw [e1, huniq]
  unfold deck
  ring

theorem exit_lift_turn {W : Set ℂ} {F : ℂ → ℂ} {z0 : ℂ} {α : ℂ → ℝ} (h : Lift W F α) (j : ℤ) :
    Lift W (fun w => F w + z0) (fun w => α w + j * fullTurn) := by
  refine ⟨h.1.add continuousOn_const, fun w hw => ?_⟩
  rw [deriv_add_const]
  have h1 := h.2 w hw
  refine ⟨h1.1, ?_⟩
  have hc : IGBlueprint.cis (α w + j * fullTurn) = IGBlueprint.cis (α w) := by
    unfold IGBlueprint.cis fullTurn
    push_cast
    rw [add_mul, Complex.exp_add,
      show (j : ℂ) * (2 * (π : ℂ)) * I = (j : ℂ) * (2 * (π : ℂ) * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hc]
  exact h1.2

/-- The singular term and the level of the target disk, in the nest coordinates. -/
theorem exit_beta_id {p : Seed} {l : Sheet} {j : ℤ} {L : ℂ} {a : ℝ} {v : ℂ}
    (h : l.log v = deck j L) :
    l.insertion p v + j * p.r =
      (-p.A * L.im - p.b * L.re - chi p.q * a) + chi p.q * (a + j * fullTurn) := by
  have him : (deck j L).im = L.im + fullTurn * j := by
    unfold deck
    simp
  have hre : (deck j L).re = L.re := by
    unfold deck
    simp
  have hft : fullTurn ≠ 0 := by
    unfold fullTurn
    positivity
  have hA : p.A * fullTurn = p.r - chi p.q * fullTurn := by
    unfold Seed.A Seed.σ
    field_simp
  unfold Sheet.insertion
  rw [h, him, hre]
  linear_combination (-(j : ℝ)) * hA

end IGBlueprint.Lib.N27_5
