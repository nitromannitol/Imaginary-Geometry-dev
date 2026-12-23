import IGBlueprint.Lib.N66_2FinRgt
import IGBlueprint.Lib.N20_2Mirror

/-!
# Node 66.2: reflection, and no force is read between the edges

`allGen_neg`: the chain of `-w` is generated with that of `w`. `Loc.neg`: a traversal read in the mirror. `coreStep`: the right case, its
mirror image, and `Loc.no_return` for the force a full turn away.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N20_2 (diskSol_conj conj_mem_closure_D cis_neg_eq_conj)

theorem conj_mem_D {v : ℂ} (hv : v ∈ D) : conj v ∈ D := by
  have := mem_ball_zero_iff.1 hv
  exact mem_ball_zero_iff.2 (by rwa [Complex.norm_conj])

section
variable {W : Angle} {t : ℝ≥0}

theorem domain_neg {z : ℂ} : z ∈ radialDomain (fun s => -W s) t ↔ conj z ∈ radialDomain W t := by
  constructor
  · rintro ⟨y, hy⟩
    have := diskSol_conj hy
    simp only [neg_neg] at this
    exact ⟨_, this⟩
  · rintro ⟨y, hy⟩
    have := diskSol_conj hy
    rw [Complex.conj_conj] at this
    exact ⟨_, this⟩

theorem inv_neg_D (hW : Continuous W) {v : ℂ} (hv : v ∈ D) : radialInv (fun s => -W s) t v = conj (radialInv W t (conj v)) := by
  obtain ⟨⟨y, hy⟩, h2⟩ := radialInv_spec (contW hW t) (conj_mem_D hv)
  have h3 := diskSol_conj hy
  have h4 : radialMap (fun s => -W s) t (conj (radialInv W t (conj v))) = v := by
    rw [radialMap_eq h3]
    rw [radialMap_eq hy] at h2
    rw [h2, Complex.conj_conj]
  have h5 := radialInv_radialMap (W := fun s => -W s) (T := t) ⟨_, h3⟩
  rw [h4] at h5
  exact h5

theorem inv_neg (hW : Continuous W) (hg : diskGenerated W t) {v : ℂ} (hv : v ∈ closure D) :
    radialInv (fun s => -W s) t v = conj (radialInv W t (conj v)) := by
  by_cases hvD : v ∈ D
  · exact inv_neg_D hW hvD
  · refine radialInv_eq_limit (W := fun s => -W s) hW.neg hv hvD ?_
    have h1 : Tendsto (fun v => conj (radialInv W t (conj v))) (𝓝[D] v) (𝓝 (conj (radialInv W t (conj v)))) := by
      refine (Complex.continuous_conj.tendsto _).comp ((hg.1 _ (conj_mem_closure_D hv)).tendsto.comp ?_)
      exact tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_conj.tendsto v).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun q hq => subset_closure (conj_mem_D hq)⟩
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (inv_neg_D hW hq).symm

theorem tip_neg (hW : Continuous W) (hg : diskGenerated W t) : radialTip (fun s => -W s) t = conj (radialTip W t) := by
  unfold radialTip
  rw [inv_neg hW hg (mem_closure_D_cis _), cis_neg_eq_conj, Complex.conj_conj]

theorem gen_neg (hW : Continuous W) (hg : ∀ s ≤ t, diskGenerated W s) : diskGenerated (fun s => -W s) t := by
  have hWn := contW (W := fun s => -W s) hW.neg t
  refine ⟨?_, radialInv_differentiableOn hWn, RadGen.bijOn_radialInv hWn, RadGen.invOn_radial hWn, RadGen.deriv_radialMap_zero hWn, ?_⟩
  · refine ContinuousOn.congr (f := fun v => conj (radialInv W t (conj v))) ?_ fun v hv => inv_neg hW (hg t le_rfl) hv
    exact Complex.continuous_conj.comp_continuousOn ((hg t le_rfl).1.comp Complex.continuous_conj.continuousOn fun v hv => conj_mem_closure_D hv)
  · have h1 : radialDomain (fun s => -W s) t = conj '' radialDomain W t := by
      ext z
      rw [domain_neg]
      exact ⟨fun h => ⟨_, h, Complex.conj_conj z⟩, by rintro ⟨q, hq, rfl⟩; rwa [Complex.conj_conj]⟩
    have h0 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain (contW hW t)
    have h2 := (hg t le_rfl).2.2.2.2.2
    have h3 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by rw [h2] at h0; exact connectedComponentIn_subset _ _ h0
    have h4 : conj '' (D \ radialTip W '' Icc 0 t) = D \ radialTip (fun s => -W s) '' Icc 0 t := by
      ext z
      constructor
      · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
        refine ⟨conj_mem_D hq, ?_⟩
        rintro ⟨s, hs, he⟩
        rw [tip_neg hW (hg s hs.2)] at he
        exact hn ⟨s, hs, (starRingEnd ℂ).injective he⟩
      · rintro ⟨hz, hn⟩
        refine ⟨conj z, ⟨conj_mem_D hz, ?_⟩, Complex.conj_conj z⟩
        rintro ⟨s, hs, he⟩
        exact hn ⟨s, hs, by rw [tip_neg hW (hg s hs.2), he, Complex.conj_conj]⟩
    rw [h1, h2, ← h4]
    have h5 := Complex.conjCLE.toHomeomorph.image_connectedComponentIn h3
    have e : ∀ S : Set ℂ, Complex.conjCLE.toHomeomorph '' S = conj '' S := fun S => rfl
    rw [e, e] at h5
    rw [h5]
    congr 1
    show conj (0 : ℂ) = 0
    simp

theorem allGen_neg (hA : AllGen W) : AllGen fun s => -W s where
  cont := hA.cont.neg
  gen s t := gen_neg (W := shiftW W s) (continuous_shiftW hA.cont s) (t := t) fun r _ => hA.gen s r
  tip s := (Complex.continuous_conj.comp (hA.tip s)).congr fun t => (tip_neg (W := shiftW W s) (continuous_shiftW hA.cont s) (hA.gen s t)).symm

theorem force_neg {v : Angle} (h : ForceEq W v) : ForceEq (fun s => -W s) fun s => 2 * π - v s where
  cont := continuous_const.sub h.cont
  mem s := ⟨by linarith [(h.mem s).2], by linarith [(h.mem s).1]⟩
  coll s := by
    obtain ⟨h1, h2, h3⟩ := h.coll s
    exact ⟨h1.mono fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩, h3, by simpa only [sub_sub_cancel] using h2⟩
  eqn s := by
    have := h.eqn s
    rw [N20_2.cotInt_reflect]; linarith

end

/-! ### The mirror image of a traversal -/

theorem neg_conj_ofReal (x : ℝ) : -conj (x : ℂ) = ((-x : ℝ) : ℂ) := by rw [Complex.conj_ofReal]; push_cast; rfl

theorem flow_neg {W : ℝ≥0 → ℝ} {s t : ℝ≥0} {X : ℝ → ℂ} (h : Flow (fun r => -W r) s t X) : Flow W s t fun r => -conj (X r) := by
  intro r hr
  obtain ⟨h1, h2⟩ := h r hr
  refine ⟨fun he => h1 ?_, ?_⟩
  · have := congrArg (fun z => -conj z) he
    simp only [map_neg, Complex.conj_conj, neg_neg, Complex.conj_ofReal] at this
    rw [this]; push_cast; rfl
  · have h3 := h2.star.neg
    simp only [Complex.star_def] at h3
    refine h3.congr_deriv ?_
    simp only [map_div₀, map_sub, map_neg, Complex.conj_ofReal, Complex.ofReal_neg, map_ofNat]
    rw [← div_neg]; congr 1; ring

theorem Loc.neg {W L R : ℝ≥0 → ℝ} {w : Angle} {σ : ℝ≥0 → ℝ≥0} {G : ℝ≥0 → ℂ → ℂ} (hL : Loc W L R w σ G) :
    Loc (fun t => -W t) (fun t => -R t) (fun t => -L t) (fun t => -w t) σ fun t z => conj (G t (-conj z)) where
  driver := hL.driver.neg
  gen := allGen_neg hL.gen
  clock := hL.clock
  clockC := hL.clockC
  cont t := Complex.continuous_conj.comp_continuousOn ((hL.cont t).comp Complex.continuous_conj.neg.continuousOn fun z hz => by
    show 0 ≤ (-conj z).im
    simpa using hz)
  diff t := fun z hz => by
    have hz' : -conj z ∈ H := by show 0 < (-conj z).im; simpa using (show 0 < z.im from hz)
    have h1 : DifferentiableAt ℂ (G t) (-conj z) := (hL.diff t).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')
    have h2 : DifferentiableAt ℂ (fun v => G t (-v)) (conj z) := h1.comp (conj z) differentiableAt_id.neg
    have h3 := h2.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableAt.differentiableWithinAt
  inD t z hz := conj_mem_D (hL.inD t (by show 0 < (-conj z).im; simpa using (show 0 < z.im from hz)))
  tip t := by
    have := hL.tip t
    rw [neg_conj_ofReal, neg_neg, this, cis_neg_eq_conj]
  step s t hst X hX hH := by
    have hY : ∀ r ∈ Icc (s : ℝ) t, -conj (X r) ∈ H := fun r hr => by
      show 0 < (-conj (X r)).im
      simpa using (show 0 < (X r).im from hH r hr)
    have h1 := hL.step s t hst _ (flow_neg hX) hY
    rw [h1]
    have h2 := inv_neg_D (W := shiftW w (σ s)) (t := σ t - σ s) (continuous_shiftW hL.gen.cont _)
      (conj_mem_D (hL.inD t (hY t ⟨NNReal.coe_le_coe.2 hst, le_rfl⟩)))
    rw [Complex.conj_conj] at h2
    exact h2.symm
  circ t y hy := by
    have h1 := hL.circ t (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [neg_conj_ofReal]
    rw [show circle = Metric.sphere (0 : ℂ) 1 from rfl, mem_sphere_zero_iff_norm] at h1 ⊢
    rw [Complex.norm_conj]; exact h1
  mid t := ⟨by linarith [(hL.mid t).2], by linarith [(hL.mid t).1]⟩
  start := by simp [hL.start.1, hL.start.2.1, hL.start.2.2]
  right := hL.left
  left s t hst X hX h := by
    simp only [neg_neg] at hX h ⊢
    exact hL.right s t hst X hX h

/-- **No force is read between the edges.** -/
theorem coreStep : CoreStep := by
  intro W L R w σ G hL v hv t ht y hy
  have hm := hv.mem (σ t)
  have hpi := Real.pi_pos
  have k1 : W t ≤ y → v (σ t) < 2 * π → G t y ≠ cis (w (σ t) + v (σ t)) := fun a b => hL.right_case hv hy a b
  have k2 : y ≤ W t → 0 < v (σ t) → G t y ≠ cis (w (σ t) + v (σ t)) := fun a b he => by
    refine hL.neg.right_case (force_neg hv) (T := t) (x₀ := -y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by linarith) (by linarith) ?_
    rw [neg_conj_ofReal, neg_neg, he, ← cis_neg_eq_conj, show -w (σ t) + (2 * π - v (σ t)) = -(w (σ t) + v (σ t)) + 2 * π * (1 : ℤ) by push_cast; ring,
      cis_turn]
  have k3 : y ≠ W t → v (σ t) = 0 ∨ v (σ t) = 2 * π → G t y ≠ cis (w (σ t) + v (σ t)) := fun a b => by
    have h1 := hL.no_return hy a
    have h2 : cis (w (σ t) + v (σ t)) = cis (w (σ t)) := by
      rcases b with b | b
      · rw [b, add_zero]
      · rw [b]; simpa using cis_turn (w (σ t)) 1
    rwa [h2]
  rcases lt_trichotomy y (W t) with h | h | h
  · rcases hm.1.eq_or_lt with e | e
    · exact k3 h.ne (Or.inl e.symm)
    · exact k2 h.le e
  · rcases lt_or_ge (v (σ t)) (2 * π) with e | e
    · exact k1 h.ge e
    · exact k2 h.le (by linarith)
  · rcases hm.2.lt_or_eq with e | e
    · exact k1 h.le e
    · exact k3 h.ne' (Or.inr e)

end IGBlueprint.Lib.N66_2Fin
