import IGBlueprint.Lib.N37_4FinBnkB
import IGBlueprint.Lib.N37_4FinLawMeaH
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N4_6PullCongr

/-!
# Node 37.4: the step `ViewChange`

`bank_ac`: the field of a view with valid heights is absolutely continuous near the opening, for each law with the Green form of the face.
`trans_shift`: the chart parts of two views differ by the branch of the transition map. `viewChange`: the piece `ViewChange`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric

variable {C : Window} {p : Seed} {φ l r : ℝ} {M : Fld C} {J : Measure (Reply C)} {v c : SlitView} {L L' : ℂ → ℂ} {α α' : ℂ → ℝ} {N N' : Nest}

/-- **The field of a view near its opening.** -/
theorem bank_ac [IsProbabilityMeasure J] (hC : ZBAdmissible C) (hG : Greenian C) (hM : HarmonicDist M (points C))
    (hg : GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points C)) (hv : v.valid C) (hL : bankHeights v p φ l r L α M)
    (hN : N.valid) (hNI : N.outer.flat ⊆ v.I) :
    J.map (fun x => restrictField N.middle.inside (v.field p φ L α x.2)) ≪
      (paired p.q (Word.adjacent l r)).map (fun x => restrictField N.middle.inside x.2) := by
  obtain ⟨hL, hval⟩ := hL
  obtain ⟨hM₀, hG₀, hg₀⟩ := part_facts hC le_rfl measurable_snd hM hg
  rw [restrict_self] at hM₀ hg₀
  have hG₁ : GFF J (Prod.snd : Reply C → Fld C) (hvalue M) := by
    have := hG₀; simp only [restrict_self] at this; exact this
  have hg₁ : GreenGiven J ⊥ (Prod.snd : Reply C → Fld C) (fun _ => M) (fun _ => points C) := hg
  obtain ⟨g₀, hg1, hg2⟩ := id hM
  have hm₀ : Harmonic (points C) (hvalue M) := (harm_rep C.isOpen subset_rfl hM).1
  obtain ⟨Nn, Y, hNm, hYm, hYk, hsp, hgr⟩ := exists_code (W := v.W) hG hv.1 hm₀ hG₁
  have hGle : edgeGerm J (Prod.snd : Reply C → Fld C) v.W ≤ (inferInstance : MeasurableSpace (Reply C)) := (iInf_le _ 0).trans (N42_1Fin.readSigma_le _)
  set d : RootData := ⟨p.q, l, r, v.I⟩ with hd
  set κ := condDistrib id Y J with hκ
  have h0 : Given J Y id κ := given_condDistrib hYm aemeasurable_id
  have hVm := measurable_viewField (p := p) (φ := φ) hv hL
  have h2 : Given J Y Prod.snd fun y => (κ y).map Prod.snd := N73_1Fin.given_map_right h0 measurable_snd
  have hsY : ∀ {R : (ℕ → Bool) → Prop}, (∀ᵐ x ∂J, R (Y x)) → ∀ᵐ y ∂J.map Y, R y := fun {R} hR => by
    have h3 := N40_4Fin.trans_ae h0 (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id J) (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id _) (q := fun y _ => R y) hR
    filter_upwards [h3, h0.2.2.2.1] with y a1 a2
    exact a1.exists.choose_spec
  have c1 : ∀ᵐ y ∂J.map Y, HarmonicDist (Nn y) (points v.W) := hsY hsp.2.2.2.1
  have c2 := hsY (R := fun y => ∀ x ∈ v.I, ∃ r : ℝ, 0 < r ∧ oddAcross r fun w => hvalue (Nn y - M) (localCoord v.f (w + x)))
    (odd_all _ hGle measurable_snd hM hg₁ hv hsp)
  have c3 := hsY (R := fun y => ∀ ψ : Test C, ∫ k, cis (k ψ) ∂(κ y).map Prod.snd = charGaussian (Nn y ψ) (greenCov (points v.W) ψ ψ))
    (N27_3K1.fib_char hG.2 h2 (ae_of_all _ fun _ => ⟨v.W.isOpen, hv.1⟩) hgr)
  -- the law in the fibre
  have key : ∀ᵐ y ∂J.map Y, ∃ u, d.valid u ∧ ((κ y).map Prod.snd).map (viewField v p φ L α) = gffLaw hWin u := by
    filter_upwards [c1, c2, c3, h0.2.2.2.1] with y e1 e2 e3 e5
    have hp : IsProbabilityMeasure ((κ y).map (Prod.snd : Reply C → Fld C)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    refine ⟨hvalue (viewField v p φ L α (Nn y)), ?_, field_law hv hL e1 e3⟩
    obtain ⟨f1, -, f2⟩ := field_rep (p := p) (φ := φ) hv hL e1
    obtain ⟨-, -, f3⟩ := field_rep (p := p) (φ := φ) hv hL ⟨g₀, fun z hz => hg1 z (hv.1 hz), fun ψ _ => hg2 ψ ψ.tsupport_subset⟩
    refine valid_of_odd hval f1 fun x hx => ?_
    obtain ⟨ρ, hρ, h3⟩ := e2 x hx
    refine ⟨ρ, hρ, odd_congr h3 fun w hw => ?_⟩
    have hw' : w + (x : ℂ) ∈ H := N43_5Fin.shift_mem hw.1 x
    show _ = hvalue (viewField v p φ L α (Nn y)) (w + x) - hvalue (viewField v p φ L α M) (w + x)
    rw [f2 _ hw', f3 _ hw']
    obtain ⟨g, b1, b2⟩ := id e1
    have hz := (view_conf hv).2.mapsTo hw'
    rw [N27_3K1.hvalue_sub v.W.isOpen hv.1 b1 (fun z hz => hg1 z (hv.1 hz)) b2 (fun ψ _ => hg2 ψ ψ.tsupport_subset) hz,
      N26_2.hvalue_eq v.W.isOpen hv.1 b1 b2 hz, N26_2.hvalue_eq C.isOpen subset_rfl hg1 hg2 (hv.1 hz)]
    ring
  have hr : Measurable fun f : HField => restrictField N.middle.inside f := N37_3.measurable_restrict_middle hN
  have hT : Measurable fun x : Reply C => restrictField N.middle.inside (v.field p φ L α x.2) := hr.comp (hVm.comp measurable_snd)
  refine Measure.AbsolutelyContinuous.mk fun S hS h3 => ?_
  rw [Measure.map_apply hT hS]
  have hB : MeasurableSet ((fun k : Fld C => restrictField N.middle.inside (viewField v p φ L α k)) ⁻¹' S) := (hr.comp hVm) hS
  have h4 := h2.2.2.2.2 univ _ MeasurableSet.univ hB
  have h5 : ∀ᵐ y ∂J.map Y, ((κ y).map Prod.snd) ((fun k : Fld C => restrictField N.middle.inside (viewField v p φ L α k)) ⁻¹' S) = 0 := by
    filter_upwards [key] with y ⟨u, hu, hlaw⟩
    have h6 := half_ac hu hN hNI h3
    rwa [Measure.map_apply hr hS, ← hlaw, Measure.map_apply hVm (hr hS)] at h6
  have h6 := lintegral_congr_ae (ae_of_ae_map hYm h5)
  rw [preimage_univ, Measure.restrict_univ, h6, lintegral_zero] at h4
  have h7 : {x : Reply C | Y x ∈ univ ∧ x.2 ∈ (fun k : Fld C => restrictField N.middle.inside (viewField v p φ L α k)) ⁻¹' S} =
      (fun x : Reply C => restrictField N.middle.inside (v.field p φ L α x.2)) ⁻¹' S := by
    ext x; simp only [mem_univ, true_and, mem_ofPred_eq]; rfl
  rwa [h7] at h4

section Trans

variable {χ : SphereMap} {β : ℂ → ℝ}

/-- The transition map on the window of the nest. -/
theorem trans_facts (hv : v.valid C) (hc : c.valid C) (hN : N.valid) (hA : (lch l r χ β).valid N)
    (hf : ∀ z ∈ closure (onSphere N.outer.inside), v.f z = c.f (χ z)) :
    points N.outer.inside ⊆ H ∧ MapsTo (localCoord χ) (points N.outer.inside) H ∧
      ∀ z ∈ points N.outer.inside, localCoord v.f z = localCoord c.f (localCoord χ z) := by
  have hin : ∀ z ∈ points N.outer.inside, pt z ∈ closure (onSphere N.outer.inside) := fun z hz => subset_closure (mem_image_of_mem _ hz)
  have hpt : ∀ z ∈ points N.outer.inside, χ (pt z) = pt (localCoord χ z) := fun z hz => N4_1.embed_eq_pt_value hA (hin z hz)
  have hH : points N.outer.inside ⊆ H := N37_3.inside_le_hWin hN.2.2.1
  have hm : MapsTo (localCoord χ) (points N.outer.inside) H := fun z hz => by
    have h1 : χ (pt z) ∈ half := hA.2.2.2.2.1 (mem_image_of_mem _ hz)
    rw [hpt z hz] at h1
    obtain ⟨w, hw, he⟩ := h1
    rwa [OnePoint.coe_injective he] at hw
  refine ⟨hH, hm, fun z hz => ?_⟩
  have h1 := hf _ (hin z hz)
  rw [view_pt hv (hH hz), hpt z hz, view_pt hc (hm hz)] at h1
  exact OnePoint.coe_injective h1

/-- **The chart parts of two views differ by the branch of the transition map**, up to a constant. -/
theorem trans_shift (hv : v.valid C) (hc : c.valid C) (hvL : v.lifts L α) (hcL : c.lifts L' α') (hN : N.valid) (hA : (lch l r χ β).valid N)
    (hf : ∀ z ∈ closure (onSphere N.outer.inside), v.f z = c.f (χ z)) :
    ∃ c₀ : ℝ, ∀ z ∈ points N.outer.inside, viewShift p φ L α z = viewShift p φ L' α' (localCoord χ z) - chi p.q * β z + c₀ := by
  obtain ⟨hH, hm, he⟩ := trans_facts hv hc hN hA hf
  obtain ⟨⟨z₀, hz₀⟩, hpc⟩ := N37_3.isConnected_points hN.2.2.1
  have hO : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  have hχd : DifferentiableOn ℂ (localCoord χ) (points N.outer.inside) := hA.2.2.2.2.2.2.1
  have h1 : Lift (points N.outer.inside) (localCoord c.f ∘ localCoord χ) fun z => α' (localCoord χ z) + β z :=
    N14_1.lift_comp_on hO QuantumZipper.isOpen_H (view_conf hc).1 hχd hm hcL.2.2 hA.2.2.2.2.2.2.2.1
  have h2 : ∀ z ∈ points N.outer.inside, ArgOf (α z) (deriv (localCoord c.f ∘ localCoord χ) z) := fun z hz => by
    have h3 : localCoord c.f ∘ localCoord χ =ᶠ[𝓝 z] localCoord v.f := by
      filter_upwards [hO.mem_nhds hz] with w hw using (he w hw).symm
    rw [h3.deriv_eq]; exact hvL.2.2.2 z (hH hz)
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const hpc (hvL.2.2.1.mono hH) h1.1 h2 h1.2
  have hd : ContinuousOn (fun z => L z - L' (localCoord χ z)) (points N.outer.inside) :=
    (hvL.1.continuousOn.mono hH).sub (hcL.1.continuousOn.comp hχd.continuousOn hm)
  have h4 : ∀ z ∈ points N.outer.inside, L z - L' (localCoord χ z) = L z₀ - L' (localCoord χ z₀) := fun z hz =>
    N29_5Fin.const_of_exp_one hpc hd (fun w hw => by
      show Complex.exp (L w - L' (localCoord χ w)) = 1
      rw [Complex.exp_sub, hvL.2.1 w (hH hw), hcL.2.1 _ (hm hw), he w hw, div_self]
      rw [← hcL.2.1 _ (hm hw)]; exact Complex.exp_ne_zero _) hz hz₀
  set D := L z₀ - L' (localCoord χ z₀) with hD
  refine ⟨-p.A * D.im - p.b * D.re - p.σ * (j * (2 * π)), fun z hz => ?_⟩
  have h5 : L z = L' (localCoord χ z) + D := by rw [← h4 z hz]; ring
  unfold viewShift
  rw [h5, hj z hz, Complex.add_im, Complex.add_re]
  show _ = _ - p.σ * β z + _
  ring

/-- The boundary values of valid heights on the right side. -/
theorem valid_right {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {x : ℝ} (hx : x ∈ d.I) (h0 : 0 < x) :
    Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (lam d.k * (1 + d.r))) := by
  obtain ⟨ρ, hρ, h1⟩ := N37_3.tendsto_of_reflects hd.2.2.2.2.2.2.2 hx
  have h2 := h1 x ⟨by linarith, by linarith⟩
  have h3 := (N4_1.mean_spec' d.k d.word).2.2 x (by
    show x ∉ (Word.adjacent d.l d.r).marks
    rw [N6_3Nest.adj_marks]; exact h0.ne')
  have h4 : d.word.heights d.k x = lam d.k * (1 + d.r) := by
    show (Word.adjacent d.l d.r).heights d.k x = _
    rw [N15_5Fin.heights_adjacent d.k d.l d.r h0.ne', ite_eq_right (not_lt.2 h0.le)]
  rw [h4] at h3
  have h5 := h2.add h3
  rw [zero_add] at h5
  refine h5.congr fun z => ?_
  show u z - d.word.mean d.k z + d.word.mean d.k z = u z
  ring

/-- **The fields of two views near the opening.** -/
theorem trans_field (hM : HarmonicDist M (points C)) (hv : v.valid C) (hc : c.valid C) (hL : bankHeights v p φ l r L α M)
    (hL' : bankHeights c p φ l r L' α' M) (hN : N.valid) (hN' : N'.valid) (hNI : N.outer.flat ⊆ v.I) (hNI' : N'.outer.flat ⊆ c.I)
    (hA : (lch l r χ β).valid N) (hβ : ∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0))
    (hf : ∀ z ∈ closure (onSphere N.outer.inside), v.f z = c.f (χ z))
    (hm : MapsTo χ (closure (onSphere N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r)) (k : Fld C) :
    restrictField N.middle.inside (v.field p φ L α k) =
      lread N N' p.q χ β (restrictField N'.middle.inside (c.field p φ L' α' k)) := by
  obtain ⟨hH, hmH, he⟩ := trans_facts hv hc hN hA hf
  obtain ⟨c₀, h0⟩ := trans_shift (p := p) (φ := φ) hv hc hL.1 hL'.1 hN hA hf
  obtain ⟨-, -, k1⟩ := field_rep (p := p) (φ := φ) hv hL.1 (N30_2Fin.HD.mono hM hv.1)
  obtain ⟨-, -, k2⟩ := field_rep (p := p) (φ := φ) hc hL'.1 (N30_2Fin.HD.mono hM hc.1)
  -- a point of the right bank
  have hr0 : 0 < N.outer.r := hN.2.2.1.2.1
  set x : ℝ := N.outer.r / 2 with hxdef
  have hx0 : 0 < x := half_pos hr0
  have hx : x ∈ Ioo N.outer.l N.outer.r := ⟨hN.2.2.1.1.trans hx0, half_lt_self hr0⟩
  have hxf : x ∈ N.outer.flat := Ioo_subset_Icc_self hx
  have h0f : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hr0.le⟩
  set y : ℝ := (lch l r χ β).wall x with hydef
  have hyx : χ (realPt x) = realPt y := hA.2.2.2.2.2.2.2.2.2 x hxf
  have hy0 : 0 < y := by
    have h1 : χ (realPt 0) = realPt ((lch l r χ β).wall 0) := hA.2.2.2.2.2.2.2.2.2 0 h0f
    have h2 : realPt 0 = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
    rw [h2, show χ (pt 0) = pt 0 from hA.2.1] at h1
    have h3 : (lch l r χ β).wall 0 = 0 := Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h1).symm
    rw [← h3]; exact hA.2.2.2.2.2.2.2.2.1 h0f hxf hx0
  have hcl : realPt x ∈ closure (onSphere N.outer.inside) := N4_1.realPt_mem_closure hN.2.2.1 hxf
  have hyI : y ∈ c.I := by
    refine hNI' ?_
    rcases hm hcl with h1 | ⟨t, ht, h1⟩
    · obtain ⟨w, hw, h2⟩ := h1
      rw [hyx] at h2
      have h3 : w = (y : ℂ) := OnePoint.coe_injective h2
      have h4 : 0 < w.im := N37_3.inside_le_hWin hN'.1 hw
      rw [h3] at h4; exact absurd h4 (lt_irrefl _)
    · rw [hyx] at h1
      have h3 : t = y := Complex.ofReal_injective (OnePoint.coe_injective h1)
      obtain ⟨-, -, -, ⟨h4, h5, -, -⟩, ⟨h6, h7, -, -⟩⟩ := hN'
      exact h3 ▸ ⟨(h6.trans (h4.trans ht.1)).le, (ht.2.trans (h5.trans h7)).le⟩
  have hU : points N.outer.inside ∈ 𝓝[H] (x : ℂ) := by
    obtain ⟨ε, hε, h1, -⟩ := N4_1.nhd_inside hN.2.2.1 hxf (fun h => by
      rcases N4_1Chain.real_edge hN.2.2.1 h with h | h
      · exact hx.1.ne' h
      · exact hx.2.ne h)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)] with w hw hw'
    obtain ⟨w', h2, h3⟩ := h1 w hw' hw
    rwa [OnePoint.coe_injective h3] at h2
  have hle : 𝓝[H] (x : ℂ) ≤ 𝓝[points N.outer.inside] (x : ℂ) := nhdsWithin_le_of_mem hU
  have := Lfa.neBot_real x
  have t1 := valid_right hL.2 (hNI hxf) hx0
  have t2 := valid_right hL'.2 hyI hy0
  have t3 : Tendsto (localCoord χ) (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hU] with w hw using hmH hw⟩
    have h1 : Tendsto (fun w : ℂ => pt w) (𝓝[H] (x : ℂ)) (𝓝[closure (onSphere N.outer.inside)] (realPt x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hU] with w hw using subset_closure (mem_image_of_mem _ hw)
    have h2 := (hA.2.2.1 _ hcl).tendsto.comp h1
    have h3 : ContinuousAt value (χ (realPt x)) := by rw [hyx]; exact N1_1.continuousAt_value _
    have h4 := h3.tendsto.comp h2
    rw [hyx] at h4
    exact h4
  have t4 := t2.comp t3
  have t5 := ((hβ x hx).mono_left hle).const_mul (chi p.q)
  have hc0 : c₀ = 0 := by
    have h1 : Tendsto (hvalue (v.field p φ L α M)) (𝓝[H] (x : ℂ)) (𝓝 (lam p.q * (1 + r) - chi p.q * 0 + c₀)) := by
      refine ((t4.sub t5).add_const c₀).congr' ?_
      filter_upwards [hU] with w hw
      have e1 : hvalue (v.field p φ L α M) w = hvalue M (localCoord v.f w) + viewShift p φ L α w := k1 w (hH hw)
      have e2 : hvalue (c.field p φ L' α' M) (localCoord χ w) = hvalue M (localCoord c.f (localCoord χ w)) + viewShift p φ L' α' (localCoord χ w) :=
        k2 _ (hmH hw)
      show hvalue (c.field p φ L' α' M) (localCoord χ w) - chi p.q * β w + c₀ = _
      rw [e1, e2, h0 w hw, he w hw]; ring
    have h2 := tendsto_nhds_unique h1 t1
    have h3 : lam p.q * (1 + r) - chi p.q * 0 + c₀ = lam p.q * (1 + r) := h2
    linarith
  -- the two fields
  have hmo := N4_1.middle_subset_outer hN
  have hmW : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hv' := view_conf hv
  have hc' := view_conf hc
  have hvm : MapsTo (localCoord v.f) (points hWin) (points C) := hv'.2.mapsTo.mono_right hv.1
  have hcm : MapsTo (localCoord c.f) (points hWin) (points C) := hc'.2.mapsTo.mono_right hc.1
  have s1 : ContinuousOn (viewShift p φ L α) (points hWin) := fun z hz => (shift_harm hv hL.1 z hz).1.continuousAt.continuousWithinAt
  have s2 : ContinuousOn (viewShift p φ L' α') (points hWin) := fun z hz => (shift_harm hc hL'.1 z hz).1.continuousAt.continuousWithinAt
  obtain ⟨j1, j2, j3, j4⟩ := lch_coord hN hA hm
  have j5 : MapsTo (localCoord χ) (points N.middle.inside) (points hWin) := fun z hz => hmH (hmo hz)
  rw [lread_restrict hN hN' hA hm]
  have j6 : ContinuousOn (fun z => -chi p.q * β z) (points N.middle.inside) := continuousOn_const.mul j4
  have q1 : pullAdd N.middle.inside (localCoord χ) (fun z => -chi p.q * β z) (pullAdd hWin (localCoord c.f) (viewShift p φ L' α') k) =
      pullAdd N.middle.inside (localCoord c.f ∘ localCoord χ) (fun z => viewShift p φ L' α' (localCoord χ z) + -chi p.q * β z) k :=
    N4_6FieldCompose.pullAdd_comp hc'.1 hc'.2.injOn hcm s2 j1 j2 j5 j6 k
  have q2 : pullAdd N.middle.inside (fun z => z) (fun _ => (0 : ℝ)) (pullAdd hWin (localCoord v.f) (viewShift p φ L α) k) =
      pullAdd N.middle.inside (localCoord v.f ∘ fun z => z) (fun z => viewShift p φ L α z + 0) k :=
    N4_6FieldCompose.pullAdd_comp hv'.1 hv'.2.injOn hvm s1 differentiableOn_id (fun _ _ _ _ h => h) hmW continuousOn_const k
  have q3 := N37_3.pullAdd_id hmW (fun _ => (0 : ℝ)) (fun _ => rfl) (pullAdd hWin (localCoord v.f) (viewShift p φ L α) k)
  refine (q3.symm.trans q2).trans (Eq.trans ?_ q1.symm)
  refine N4_6FieldRead.pullAdd_congr_on k (fun z hz => he z (hmo hz)) fun z hz => ?_
  show viewShift p φ L α z + 0 = viewShift p φ L' α' (localCoord χ z) + -chi p.q * β z
  rw [h0 z (hmo hz), hc0]; ring

end Trans

/-- The closure of a cap. -/
theorem closure_cap {A : Cap} (hA : A.valid) : closure (onSphere A.inside) ⊆ half ∪ realPt '' A.flat := by
  rw [closure_eq_self_union_frontier, N4_1.frontier_of_valid hA]
  have h1 : onSphere A.inside ⊆ half := image_mono (N37_3.inside_le_hWin hA)
  rintro z (hz | hz | hz)
  · exact Or.inl (h1 hz)
  · obtain ⟨t, ht, rfl⟩ := hz
    have hlr : A.l ≤ A.r := (hA.1.trans hA.2.1).le
    obtain ⟨-, -, ⟨⟨-, h2, -, -⟩, -⟩, h3, h4, -⟩ := hA
    rcases eq_or_lt_of_le ht.1 with h5 | h5
    · right; rw [← h5]
      exact ⟨A.l, ⟨le_rfl, hlr⟩, h3.symm⟩
    rcases eq_or_lt_of_le ht.2 with h6 | h6
    · right; rw [h6]
      exact ⟨A.r, ⟨hlr, le_rfl⟩, h4.symm⟩
    · exact Or.inl (h2 (mem_image_of_mem _ ⟨h5, h6⟩))
  · exact Or.inr hz

/-- **The step `ViewChange`.** -/
theorem viewChange : ViewChange := by
  intro C p φ l r M J hJ hC hG hM hg c v hc hv N N' hN hNI hN' hNI' ⟨χ, β, hA, hβ, hf, hm⟩ L L' α α' hL hL' hT G hGo
  have hk : 0 < p.q := hL.2.1.1
  have hw : (Word.adjacent l r).ready := hA.1
  obtain ⟨G', hG'⟩ := N37_3.exists_atOpening hk hw hN'
  have h1 := bank_ac hC hG hM hg hc hL' hN' hNI'
  have h2 := h1.ae_le (opening_agr hk hw hN hN' hA hβ hm hGo hG')
  have hVm : Measurable fun x : Reply C => restrictField N'.middle.inside (c.field p φ L' α' x.2) :=
    (N37_3.measurable_restrict_middle hN').comp ((measurable_viewField (p := p) (φ := φ) hc hL'.1).comp measurable_snd)
  have h3 := ae_of_ae_map hVm.aemeasurable h2
  filter_upwards [h3, hT G' hG'] with x ⟨a1, a2, a3, a4⟩ ⟨i, hi⟩
  rw [trans_field hM hv hc hL hL' hN hN' hNI hNI' hA hβ hf hm x.2]
  set P := G (lread N N' p.q χ β (restrictField N'.middle.inside (c.field p φ L' α' x.2)))
  set Q := G' (restrictField N'.middle.inside (c.field p φ L' α' x.2))
  -- the chart on the larger nest
  have hfl : N'.inner.flat ⊆ c.I := N37_3Ed.inner_flat_subset (d := ⟨p.q, l, r, c.I⟩) hN' hNI'
  have hcc : ContinuousOn c.f (closure (onSphere N'.inner.inside)) :=
    hc.2.2.2.2.2.1.mono ((closure_cap hN'.1).trans (union_subset_union_right _ (image_mono hfl)))
  have hKo := N4_1.closure_inner_subset hN
  have hin : onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r ⊆ closure (onSphere N'.inner.inside) := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact subset_closure hz
    · exact N4_1.realPt_mem_closure hN'.1 (Ioo_subset_Icc_self ht)
  have e1 : (P.map χ).map c.f = P.map v.f := by
    refine (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact (a1.trans hKo) hA.2.2.1 (hm.mono_right hin) hcc).trans ?_
    exact N17_2Chart.map_congr (a1.trans hKo) fun z hz => (hf z hz).symm
  have e2 : (P.map v.f).Prefix (Q.map c.f) := by
    rw [← e1]; exact N11_1Rep.prefix_map a2 (hcc.mono a3)
  have h00 : pt 0 ∈ closure (onSphere N.outer.inside) := by
    have : pt 0 = realPt 0 := by unfold realPt; rw [Complex.ofReal_zero]
    rw [this]; exact N4_1.realPt_mem_closure hN.2.2.1 ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have e3 : v.f (pt 0) = c.f (pt 0) := by
    rw [hf _ h00]; exact congrArg c.f hA.2.1
  have e4 : (Q.map c.f).start = c.f (pt 0) := by
    have hK : IsCompact Q.trace := N37_3.isCompact_trace _
    rw [N17_2Chart.map_eq hK subset_rfl (hcc.mono a3), N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
    exact (congrArg c.f (N17_2Chart.run_coe _ 0).symm).trans (congrArg c.f a4)
  refine ⟨i, StrongMarkov.prefix_trans ?_ hi⟩
  rw [e3]
  exact join_prefix ((N42_1Fin.finish_const _).trans e4.symm) e2

end IGBlueprint.Lib.N37_4Fin
