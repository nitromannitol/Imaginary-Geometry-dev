import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr33
import IGBlueprint.Lib.N79_1Dkr34
import IGBlueprint.Lib.N79_1Dkr35
import IGBlueprint.Lib.N79_1Dkr37
import IGBlueprint.Lib.N79_1Dkr38
import IGBlueprint.Lib.N79_1Dkr40
import IGBlueprint.Lib.N79_1Dkr41

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 39081 to 39736. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from ForceAngle.lean -/
section
set_option autoImplicit false

/- ForceAngle of x2's `CutRefRoot.lean`: the force point of the grown cut is the force point of the radial state.

The second mark `F'` of the inner edge of `J`, at the angle of the radial force point, satisfies the same two arm
conditions as `J.force`; two different marks would give a part of the edge lying on both arms. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.CutRefDriver
  IGBlueprint.RefRoot IGBlueprint.Root79Transport IGBlueprint.CutRefTurn IGBlueprint.CutRefRoot
open IGBlueprint.Lib.RadGen IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N23_1
open IGBlueprint.Lib.N79_1RingEdge hiding strip
open IGBlueprint.QGrow
open IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N79_1ForceSide

namespace IGBlueprint.Lib.N21_2Fin
open N20_1R RadTransfer

/-- the force equation and the generation of the radial reference -/
theorem ae_side_c3 {q μ w v ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ),
      AllGen r.W ∧ ForceEq r.W (fun s => r.V 0 s + 2 * π - r.W s) := by
  have hν := radialLaw_recip (q := q) (μ := μ) hρ hx
  set ν := radial q μ (CircleWord.reciprocal w v ρ)
  have hone : CircleWord.one w (w + (v + 2 * π - w)) ρ = a1 w (v + 2 * π) ρ 0 := by
    show (⟨w, [(w + (v + 2 * π - w), ρ, 0)]⟩ : CircleWord) = ⟨w, [(v + 2 * π, ρ, 0)]⟩
    rw [show w + (v + 2 * π - w) = v + 2 * π by ring]
  have h3 := radialLaw_shift (c := 2 * π) (k := 0) (k' := 1) (v := v + 2 * π) (by push_cast; ring)
      (show RadialLaw q μ (a1 w (v + 2 * π - 2 * π) ρ 1) ν by rw [add_sub_cancel_right]; exact hν)
  rw [← hone] at h3
  have key : ν.map (Sh (2 * π)) = OneRadial q ρ μ w (v + 2 * π - w) :=
    OneUnique.radialLaw_unique hρ hx h3 (OneUnique.radialLaw_radial hρ hx)
  have h : ∀ᵐ r ∂OneRadial q ρ μ w (v + 2 * π - w),
      AllGen r.W ∧ ForceEq r.W (fun s => r.V 0 s - r.W s) :=
    (IGBlueprint.Lib.N23_1Fin.ae_allGen hq hρ hx).and (IGBlueprint.Lib.N23_1Fin.ae_forceEq hq hρ hx)
  rw [← key] at h
  exact (ae_of_ae_map (measurable_Sh _).aemeasurable h).mono fun r hr => hr

end IGBlueprint.Lib.N21_2Fin

namespace IGBlueprint.ForceAngleC3

/-- No part of the inner edge of the grown cut lies on both arms. -/
theorem no_two_sides (I J : AnnularCut) (B : Curve) (Φ : ℂ → ℂ) (a b : ℝ) (hI : I.marked) (hJ : J.marked)
    (ho : J.outer = I.outer) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hs : J.stub = I.stub.join (B.map (I.logPoint ∘ value)))
    (αc : ContinuousOn (fun u => value (B.run u)) (Icc 0 1))
    (αi : InjOn (fun u => value (B.run u)) (Icc 0 1))
    (hre : ∀ u ∈ Icc (0 : ℝ) 1, (value (B.run u)).re ∈ Ico 0 I.modulus)
    (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) (hlt : a < b)
    (both : ∀ y ∈ Icc a b, ∃ z, Tendsto Φ (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 z) ∧
      ((∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u)) ∧
      ((∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) + τ)) : False := by
  have hR := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  choose! φ hφ using both
  have φc : ContinuousOn φ (Icc a b) := hR.continuousOn_edge fun y hy => (hφ y hy).1
  obtain ⟨u1, u2, hu, hsub, hr⟩ := retrace_interval αc αi (d := I.driver) (f := I.force) hlt φc
    (fun c c' hcc hsub b hb => hR.edge_not_const hcc (fun y hy => (hφ y (hsub hy)).1) hb)
    (fun y hy => (hφ y hy).2.1) (fun y hy => (hφ y hy).2.2)
  obtain ⟨j, hjs, hmove⟩ := joined_moves I B hfc hjoin
  obtain ⟨e, heg, he⟩ := hJ.2.2.2.2.2.2.2.1
  have hjr : Curve.ofRaw j = e.prefixTo J.time := by
    rw [hjs, ← he.1, hs]; rfl
  have hu1 : u1 ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hu.le⟩
  have hconst : ∀ u ∈ Icc u1 u2, I.logPoint (α u) = I.logPoint (α u1) := by
    intro u huu
    have huI := hsub huu
    obtain ⟨σ1, v1, i1⟩ := hmove ⟨u1, hu1⟩
    obtain ⟨σ, v, i⟩ := hmove ⟨u, huI⟩
    have heq : j '' Iic σ = j '' Iic σ1 := by
      rw [i, i1]
      apply Subset.antisymm
      · refine union_subset subset_union_left ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t u1 with h3 | h3
        · exact Or.inr ⟨t, ⟨ht.1, h3⟩, rfl⟩
        · have ht2 : t ∈ Icc u1 u2 := ⟨h3.le, le_trans ht.2 huu.2⟩
          rcases hr t ht2 with h4 | ⟨v, hv, n, h4⟩
          · exact Or.inl (sI.edge _ h4)
          · refine Or.inr ⟨v, hv, ?_⟩
            show I.logPoint (α v) = I.logPoint (α t)
            rw [h4, sI.per]
      · exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl huu.1))
    have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hjr heq
    rw [v1, v] at this
    exact this.symm
  refine hR.q_not_const_arc contQ hu (αc.mono hsub) (αi.mono hsub) (fun u huu => hre u (hsub huu))
    (b := value (I.logPoint (α u1))) fun u huu => ?_
  show value (I.logPoint (α u)) = value (I.logPoint (α u1))
  rw [hconst u huu]

/-! ### the logarithm of the disk coordinate on the strip with its inner edge -/
def slam (K : AnnularCut) (α : ℝ → ℝ) (w : ℂ) : ℂ :=
  if 0 < w.re then -(Complex.I * logStub K w) else (α w.im : ℂ)

/-- the strip with its inner edge -/
def cstrip (m : ℝ) : Set ℂ := {w | w.re ∈ Ico 0 m}

structure Edge (K : AnnularCut) (α : ℝ → ℝ) : Prop where
  F : CutFacts K α
  cont : Continuous α
  anti : StrictAnti α
  per : ∀ y, α (y + 2 * π) = α y - 2 * π
  force : refForce K = α K.force
  norm : ∀ y : ℝ, Tendsto (fun w => ‖stubMap K w‖) (𝓝[strip K.modulus] ((y : ℂ) * Complex.I)) (𝓝 1)

lemma edge_data {K : AnnularCut} (hK : K.marked) : ∃ α, Edge K α := by
  have ht : IGBlueprint.QLines.TipRead K := hK.2.2.2.2.2.2.2.1
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9⟩ := IGBlueprint.QLines.ref_strip hK ht
  obtain ⟨α, hc, ha, hp, hαd, hf, -, ⟨hac, haa, -, hap, hal⟩, hbL, -, hbp, hbl⟩ :=
    IGBlueprint.QLines.ref_data hK ht
  exact ⟨α, ⟨hK.2.2.2.1, h1, h2, h3, h4, h5, h9, hαd, hac, haa, hap, hal, hbL, hbp, hbl⟩,
    hc, ha, hp, hf, h8⟩
variable {K : AnnularCut} {α : ℝ → ℝ}

lemma lam_in {w : ℂ} (hw : w ∈ strip K.modulus) : slam K α w = -(Complex.I * logStub K w) :=
  if_pos hw.1

lemma lam_re {w : ℂ} (hw : w ∈ strip K.modulus) : (slam K α w).re = refArg K w := by
  rw [lam_in hw]; simp [logStub]

lemma lam_im {w : ℂ} (hw : w ∈ strip K.modulus) : (slam K α w).im = -Real.log ‖stubMap K w‖ := by
  rw [lam_in hw]; simp [logStub]

lemma lam_edge (y : ℝ) : slam K α ((y : ℂ) * Complex.I) = (α y : ℂ) := by
  unfold slam
  rw [if_neg (by simp)]
  simp

lemma lam_exp (E : Edge K α) {w : ℂ} (hw : w ∈ strip K.modulus) :
    Complex.exp (Complex.I * slam K α w) = stubMap K w := by
  rw [lam_in hw, show Complex.I * -(Complex.I * logStub K w) = logStub K w by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring]
  exact exp_logStub E.F hw

lemma lam_pos (E : Edge K α) {w : ℂ} (hw : w ∈ strip K.modulus) : 0 < (slam K α w).im := by
  rw [lam_im hw]
  exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 (E.F.ne w hw)) (E.F.lt w hw))

lemma edge_form {w : ℂ} (hw : w ∈ cstrip K.modulus) (h : ¬ 0 < w.re) : w = (w.im : ℂ) * Complex.I := by
  have h0 : w.re = 0 := le_antisymm (not_lt.1 h) hw.1
  apply Complex.ext <;> simp [h0]

/-- the limit of `slam` from the open strip at a point of the inner edge -/
lemma lam_lim (E : Edge K α) (y : ℝ) :
    Tendsto (slam K α) (𝓝[strip K.modulus] ((y : ℂ) * Complex.I)) (𝓝 (α y : ℂ)) := by
  have h1 : Tendsto (fun w => ((refArg K w : ℝ) : ℂ) - Complex.I * ((Real.log ‖stubMap K w‖ : ℝ) : ℂ))
      (𝓝[strip K.modulus] ((y : ℂ) * Complex.I)) (𝓝 (((α y : ℝ) : ℂ) - Complex.I * ((Real.log 1 : ℝ) : ℂ))) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp (E.F.argedge y)).sub (Tendsto.const_mul _ ?_)
    exact (Complex.continuous_ofReal.tendsto _).comp ((Real.continuousAt_log one_ne_zero).tendsto.comp (E.norm y))
  rw [Real.log_one, Complex.ofReal_zero, mul_zero, sub_zero] at h1
  refine h1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  rw [lam_in hw]
  unfold logStub
  rw [mul_add, ← mul_assoc, mul_comm Complex.I ((refArg K w : ℝ) : ℂ), mul_assoc, Complex.I_mul_I]
  ring

lemma lam_cont (E : Edge K α) : ContinuousOn (slam K α) (cstrip K.modulus) := by
  intro w hw
  by_cases h : 0 < w.re
  · have hws : w ∈ strip K.modulus := ⟨h, hw.2⟩
    have hc : ContinuousAt (fun v => -(Complex.I * logStub K v)) w :=
      (continuousAt_const.mul ((logStub_cont E.F).continuousAt ((strip_open _).mem_nhds hws))).neg
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [(strip_open _).mem_nhds hws] with v hv
    exact (lam_in hv).symm
  · have e := edge_form hw h
    have hsplit : cstrip K.modulus ⊆ strip K.modulus ∪ {v | v.re = 0} := by
      intro v hv
      rcases hv.1.lt_or_eq with h' | h'
      · exact Or.inl ⟨h', hv.2⟩
      · exact Or.inr h'.symm
    refine ContinuousWithinAt.mono ?_ hsplit
    have hval : slam K α w = (α w.im : ℂ) := if_neg h
    refine continuousWithinAt_union.2 ⟨?_, ?_⟩
    · change Tendsto (slam K α) (𝓝[strip K.modulus] w) (𝓝 (slam K α w))
      rw [hval]
      have := lam_lim E w.im
      rwa [← e] at this
    · have hc : ContinuousWithinAt (fun v : ℂ => ((α v.im : ℝ) : ℂ)) {v | v.re = 0} w :=
        (Complex.continuous_ofReal.comp (E.cont.comp Complex.continuous_im)).continuousWithinAt
      refine hc.congr (fun v hv => ?_) hval
      exact if_neg (by rw [show v.re = 0 from hv]; exact lt_irrefl 0)

lemma lam_inj (E : Edge K α) : InjOn (slam K α) (cstrip K.modulus) := by
  intro a ha b hb h
  have mixed : ∀ a b : ℂ, a ∈ cstrip K.modulus → b ∈ cstrip K.modulus → 0 < a.re → ¬ 0 < b.re →
      slam K α a ≠ slam K α b := by
    intro a b ha _ h1 h2 h
    have hp := lam_pos E (w := a) ⟨h1, ha.2⟩
    rw [h, show slam K α b = (α b.im : ℂ) from if_neg h2, Complex.ofReal_im] at hp
    exact lt_irrefl _ hp
  by_cases h1 : 0 < a.re <;> by_cases h2 : 0 < b.re
  · have has : a ∈ strip K.modulus := ⟨h1, ha.2⟩
    have hbs : b ∈ strip K.modulus := ⟨h2, hb.2⟩
    rw [lam_in has, lam_in hbs, neg_inj] at h
    exact logStub_inj E.F has hbs (mul_left_cancel₀ Complex.I_ne_zero h)
  · exact absurd h (mixed a b ha hb h1 h2)
  · exact absurd h.symm (mixed b a hb ha h2 h1)
  · rw [show slam K α a = (α a.im : ℂ) from if_neg h1, show slam K α b = (α b.im : ℂ) from if_neg h2] at h
    have := E.anti.injective (Complex.ofReal_injective h)
    rw [edge_form ha h1, edge_form hb h2, this]

lemma lam_per (E : Edge K α) {w : ℂ} (hw : w ∈ cstrip K.modulus) :
    slam K α (w + τ) = slam K α w - (2 * π : ℝ) := by
  have htau : (τ : ℂ) = (2 * π : ℝ) * Complex.I := by simp [τ]
  have hre : (w + τ).re = w.re := by rw [htau]; simp
  have him : (w + τ).im = w.im + 2 * π := by rw [htau]; simp
  by_cases h : 0 < w.re
  · have hws : w ∈ strip K.modulus := ⟨h, hw.2⟩
    have hws' : w + τ ∈ strip K.modulus := ⟨by rw [hre]; exact h, by rw [hre]; exact hw.2⟩
    rw [lam_in hws', lam_in hws, htau, logStub_per E.F hws]
    linear_combination (-(2 * π : ℝ) : ℂ) * (-(Complex.I_mul_I))
  · unfold slam
    rw [if_neg (by rw [hre]; exact h), if_neg h, him, E.per]
    push_cast; ring

/-! ### the force point -/
theorem force_angle_core (I J : AnnularCut) (r : Radial) (t : ℝ≥0) (B : Curve) (m : ℤ) (G : TurnGrown I J r t B m)
    (hA : AllGen r.W) (hF : ForceEq r.W (fun s => r.V 0 s + 2 * π - r.W s)) (hv0 : r.V 0 0 = refForce I) :
    cis (refForce J) = cis (r.V 0 t) ∧ r.V 0 t - r.W t ∈ Icc (-(2 * π)) 0 := by
  have hX := hF.mem t
  have hsecond : r.V 0 t - r.W t ∈ Icc (-(2 * π)) 0 := ⟨by linarith [hX.1], by linarith [hX.2]⟩
  refine ⟨?_, hsecond⟩
  obtain ⟨αI, EI⟩ := edge_data G.hI
  obtain ⟨αJ, EJ⟩ := edge_data G.hJ
  obtain ⟨hgt, hgen, hread⟩ := disk_read G
  obtain ⟨Φ, hR⟩ := (grownAlong_iff I B J).1 G.grown
  have hΦc : ContinuousOn Φ J.openStrip := hR.1
  have hΦ := hR.2.1
  have hΦd := hR.2.2.2.1
  have arms1 := hR.2.2.2.2.1
  have arms2 := hR.2.2.2.2.2
  have sI := strip_facts I G.hI
  have htau : (τ : ℂ) = (2 * π : ℝ) * Complex.I := by simp [τ]
  have hπ := Real.pi_pos
  -- the arc
  obtain ⟨ht0, Pt, hPc, hPi, hPu, hPint, hcov, hB⟩ := G.arc
  set P : ℝ → Sph := fun s => pt (Pt (s.toNNReal * t)) with hP
  have hPcont : ContinuousOn P unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (hPc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn
        fun s hs => IGBlueprint.CutRefStub.mul_mem_Icc t hs)
  have hPinj : InjOn P unitInterval := fun a ha b hb h => by
    have h1 := hPi (IGBlueprint.CutRefStub.mul_mem_Icc t ha) (IGBlueprint.CutRefStub.mul_mem_Icc t hb)
      (OnePoint.coe_injective h)
    have h3 := congrArg NNReal.toReal (mul_right_cancel₀ ht0.ne' h1)
    rwa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ hb.1] at h3
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param hPcont hPinj
  have hrun : ∀ v : unitInterval, B.run v = pt (Pt ((φ v : ℝ).toNNReal * t)) := by
    intro v
    rw [hB]; exact hφ v
  have hmem : ∀ u : unitInterval, (φ u : ℝ).toNNReal * t ∈ Icc 0 t :=
    fun u => IGBlueprint.CutRefStub.mul_mem_Icc t (φ u).2
  have hα : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), value (B.run u) = Pt ((φ ⟨u, hu⟩ : ℝ).toNNReal * t) := by
    intro u hu
    have := hrun ⟨u, hu⟩
    change B.run u = _ at this
    rw [this]; rfl
  have hsurj : ∀ s ∈ Icc (0 : ℝ≥0) t, ∃ u ∈ Icc (0 : ℝ) 1, value (B.run u) = Pt s := by
    intro s hs
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht0
    have hq : (s : ℝ) / t ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one ht').2 (by exact_mod_cast hs.2)⟩
    set u := φ.symm ⟨(s : ℝ) / t, hq⟩ with hu
    refine ⟨u, u.2, ?_⟩
    rw [hα u u.2]
    have : φ ⟨(u : ℝ), u.2⟩ = ⟨(s : ℝ) / t, hq⟩ := by
      rw [hu]; exact φ.apply_symm_apply _
    rw [this]
    change Pt (((s : ℝ) / t).toNNReal * t) = Pt s
    rw [← NNReal.coe_div, Real.toNNReal_coe, div_mul_cancel₀ _ ht0.ne']
  have hPm : ∀ s ∈ Icc (0 : ℝ≥0) t, Pt s ∈ cstrip I.modulus := fun s hs => (hPu s hs.2).1
  -- the lifted tip along the arc
  have htipeq : EqOn (fun s => slam I αI (Pt s)) (fun s => radialCoverTip r.W s) (Icc 0 t) := by
    refine EqOn.of_subset_closure (s := {u | u ∈ Icc 0 t ∧ ‖radialTip r.W u‖ < 1}) (fun s hs => ?_)
      ((lam_cont EI).comp hPc hPm) hcov.continuousOn (fun s hs => hs.1)
      (IGBlueprint.CutRefStub.dense_inside G.W hgen ht0)
    have hpos := hPint s hs.1.2 hs.2
    obtain ⟨h1, h2, h3⟩ := (hPu s hs.1.2).2 hpos
    have h1' : Pt s ∈ strip I.modulus := h1
    have hc := radialCoverTip_exp G.W (hgen s)
    have hn : ‖radialTip r.W s‖ = Real.exp (-(radialCoverTip r.W s).im) := by
      rw [← hc, Complex.norm_exp]; simp
    apply Complex.ext
    · change (slam I αI (Pt s)).re = _
      rw [lam_re h1', h3]
    · change (slam I αI (Pt s)).im = _
      rw [lam_im h1', h2, hn, Real.log_exp, neg_neg]
  have htip : ∀ s ∈ Icc (0 : ℝ≥0) t, slam I αI (Pt s) = radialCoverTip r.W s := fun s hs => htipeq hs
  have hW0 : r.W 0 = αI I.driver := by rw [G.r0, ← EI.F.αdriver]
  have hm : 0 < I.modulus := G.hI.2.2.2.1
  have hP0 : Pt 0 = (I.driver : ℂ) * Complex.I := by
    have h0 : (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) t := ⟨le_rfl, bot_le⟩
    refine lam_inj EI (hPm 0 h0) ⟨by simp, by simpa using hm⟩ ?_
    rw [htip 0 h0, lam_edge, ← hW0]
    unfold radialCoverTip
    exact radialCoverInv_zero G.W (hgen 0) (by simp)
  -- the facts of the curve
  have hφ0 : φ 0 = 0 := φ.map_bot
  have hBstart : B.start = pt ((I.driver : ℂ) * Complex.I) := by
    change B.run ((0 : unitInterval) : ℝ) = _
    rw [hrun 0, hφ0, ← hP0]
    simp
  have αc : ContinuousOn (fun u => value (B.run u)) (Icc 0 1) := by
    intro u hu
    have h1 : ContinuousOn (fun u => B.run u) (Icc 0 1) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
    have h2 : ContinuousAt value (B.run u) := by
      rw [hrun ⟨u, hu⟩ |> fun h => (h : B.run u = _)]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt (h1 u hu)
  have αi : InjOn (fun u => value (B.run u)) (Icc 0 1) := by
    intro a ha b hb h
    simp only [hα a ha, hα b hb] at h
    have h1 := hPi (hmem ⟨a, ha⟩) (hmem ⟨b, hb⟩) h
    have h3 := congrArg NNReal.toReal (mul_right_cancel₀ ht0.ne' h1)
    rw [Real.coe_toNNReal _ (φ ⟨a, ha⟩).2.1, Real.coe_toNNReal _ (φ ⟨b, hb⟩).2.1] at h3
    exact congrArg Subtype.val (φ.injective (Subtype.ext h3))
  have hre : ∀ u ∈ Icc (0 : ℝ) 1, (value (B.run u)).re ∈ Ico 0 I.modulus := by
    intro u hu
    rw [hα u hu]
    exact hPm _ (hmem ⟨u, hu⟩)
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    have h1 : ContinuousOn (I.logPoint ∘ value) (pt '' {w : ℂ | w.re ∈ Icc 0 I.modulus}) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
        ((logPoint_contJ I G.hI).congr fun w _ => rfl)
    refine h1.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, Ico_subset_Icc_self (hPm _ (hmem ⟨u, hu⟩)), (hrun ⟨u, hu⟩).symm⟩
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hfc, hBstart]
    exact G.hI.2.2.2.2.2.1.symm
  -- the arms in the words of the strip
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hrun ⟨u, hu⟩⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    rw [e]; rfl
  have hdf : I.driver ≤ I.force := by
    have := G.hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := G.hI.2.2.2.2.2.2.1.2
    linarith
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  have htauC : ∀ z : ℂ, (z + τ).re = z.re := fun z => by rw [htau]; simp
  have form1 : ∀ z : ℂ, ((∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u)) → z ∈ cstrip I.modulus := by
    rintro z (⟨s, -, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨by simp, by simpa using hm⟩
    · exact hre u hu
  have form2 : ∀ z : ℂ, ((∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) + τ) → z ∈ cstrip I.modulus := by
    rintro z (⟨s, -, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨by simp, by simpa using hm⟩
    · change (value (B.run u) + τ).re ∈ Ico 0 I.modulus
      rw [htauC]; exact hre u hu
  -- the lifted disk identity
  set h : ℂ → ℂ := radialCoverInv r.W t with hhdef
  have hspec := radialCoverInv_spec G.W (hgen t)
  have hhc : ContinuousOn h {z | 0 ≤ z.im} := hspec.1
  have hhexp : ∀ z : ℂ, 0 ≤ z.im → Complex.exp (Complex.I * h z) = radialInv r.W t (Complex.exp (Complex.I * z)) :=
    hspec.2.2.2.2.2.1
  have hhper : ∀ (z : ℂ) (n : ℤ), h (z + 2 * π * n) = h z + 2 * π * n :=
    fun z n => hspec.2.2.2.2.2.2 z n
  have hshift : ∀ (z : ℂ), 0 ≤ z.im → 0 ≤ (z - m * (2 * π)).im := fun z hz => by
    simpa using hz
  have hsJ : J.openStrip = strip J.modulus := rfl
  have hsI : I.openStrip = strip I.modulus := rfl
  set A1 : ℂ → ℂ := fun w => h (slam J αJ w - m * (2 * π)) with hA1
  set A2 : ℂ → ℂ := fun w => slam I αI (Φ w) with hA2
  have hA1c : ContinuousOn A1 (strip J.modulus) := by
    have hl : ContinuousOn (slam J αJ) (strip J.modulus) :=
      (lam_cont EJ).mono fun w hw => ⟨hw.1.le, hw.2⟩
    exact hhc.comp (hl.sub continuousOn_const) fun w hw => hshift _ (lam_pos EJ hw).le
  have hΦmaps : MapsTo Φ (strip J.modulus) (strip I.modulus) := fun w hw => (hΦ w hw).1
  have hA2c : ContinuousOn A2 (strip J.modulus) :=
    ((lam_cont EI).mono fun w hw => ⟨hw.1.le, hw.2⟩).comp hΦc hΦmaps
  have hexp : ∀ w ∈ strip J.modulus, Complex.exp (Complex.I * A1 w) = Complex.exp (Complex.I * A2 w) := by
    intro w hw
    have hrd := hread w hw _ (hΦ w hw).1 (hΦ w hw).2
    change Complex.exp (Complex.I * h (slam J αJ w - m * (2 * π))) = Complex.exp (Complex.I * slam I αI (Φ w))
    rw [hhexp _ (hshift _ (lam_pos EJ hw).le), lam_exp EI (hΦmaps hw), hrd.2]
    congr 1
    rw [mul_sub, Complex.exp_sub, lam_exp EJ hw,
      show Complex.I * (m * (2 * π)) = m * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hmJ : 0 < J.modulus := G.hJ.2.2.2.1
  have hsne : ∀ y : ℝ, (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)).NeBot := by
    intro y
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have e : strip J.modulus = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hmJ.ne]
    exact ⟨by simp, by simpa using hmJ.le⟩
  have hαJd : αJ J.driver = r.W t + m * (2 * π) := by
    rw [EJ.F.αdriver, G.word]; rfl
  have hhW : h (r.W t : ℂ) = radialCoverTip r.W t := rfl
  have hlim1 : ∀ y : ℝ, Tendsto A1 (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
      (𝓝 (h ((αJ y : ℂ) - m * (2 * π)))) := by
    intro y
    have h1 : Tendsto (fun w => slam J αJ w - m * (2 * π)) (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝[{z : ℂ | 0 ≤ z.im}] ((αJ y : ℂ) - m * (2 * π))) :=
      tendsto_nhdsWithin_iff.2 ⟨(lam_lim EJ y).sub_const _,
        eventually_nhdsWithin_of_forall fun w hw => hshift _ (lam_pos EJ hw).le⟩
    exact (hhc _ (by simp)).tendsto.comp h1
  have hlim2 : ∀ (y : ℝ) (z : ℂ), z ∈ cstrip I.modulus →
      Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 z) →
      Tendsto A2 (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 (slam I αI z)) := by
    intro y z hz hΦz
    have h1 : Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝[cstrip I.modulus] z) :=
      tendsto_nhdsWithin_iff.2 ⟨hΦz, eventually_nhdsWithin_of_forall fun w hw =>
        ⟨(hΦmaps hw).1.le, (hΦmaps hw).2⟩⟩
    exact (lam_cont EI z hz).tendsto.comp h1
  have heq : ∀ w ∈ strip J.modulus, A1 w = A2 w := by
    have hw0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ strip J.modulus := by
      change ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
    set w0 : ℂ := ((J.modulus / 2 : ℝ) : ℂ) with hw0d
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp w0 hw0)
    have hn' : A1 w0 = A2 w0 + n * (2 * π) :=
      mul_left_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)
    have hdiff : ∀ w ∈ strip J.modulus, A1 w = A2 w + n * (2 * π) := by
      intro w hw
      have hI1 := exp_logs_const (S := strip J.modulus) (strip_conn _)
        (a := fun w => Complex.I * A1 w) (b := fun w => Complex.I * (A2 w + n * (2 * π)))
        (continuousOn_const.mul hA1c) (continuousOn_const.mul (hA2c.add continuousOn_const))
        (fun v hv => by
          rw [hexp v hv, mul_add, Complex.exp_add,
            show Complex.I * (n * (2 * π)) = n * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I,
            mul_one]) hw0 hw (by simp only [hn'])
      exact mul_left_cancel₀ Complex.I_ne_zero hI1
    have hfin : value B.finish = Pt t := by
      change value (B.run ((1 : unitInterval) : ℝ)) = _
      rw [hrun 1, show φ 1 = 1 from φ.map_top]
      simp
    have htm : t ∈ Icc (0 : ℝ≥0) t := ⟨bot_le, le_rfl⟩
    have h1 := hlim1 J.driver
    have h2 := hlim2 J.driver (Pt t) (hPm t htm) (hfin ▸ hΦd)
    rw [hαJd, show ((r.W t + m * (2 * π) : ℝ) : ℂ) - m * (2 * π) = (r.W t : ℂ) by push_cast; ring, hhW] at h1
    rw [htip t htm] at h2
    haveI := hsne J.driver
    have h3 : Tendsto A1 (𝓝[strip J.modulus] ((J.driver : ℂ) * Complex.I))
        (𝓝 (radialCoverTip r.W t + n * (2 * π))) :=
      (h2.add_const _).congr' (eventually_nhdsWithin_of_forall fun w hw => (hdiff w hw).symm)
    have h4 : (n : ℂ) * (2 * π) = 0 := by
      have := tendsto_nhds_unique h1 h3
      linear_combination -this
    intro w hw
    rw [hdiff w hw, h4, add_zero]
  have hbdry : ∀ (y : ℝ) (z : ℂ), z ∈ cstrip I.modulus →
      Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 z) →
      h ((αJ y : ℂ) - m * (2 * π)) = slam I αI z := by
    intro y z hz hΦz
    haveI := hsne y
    exact tendsto_nhds_unique (hlim1 y)
      ((hlim2 y z hz hΦz).congr' (eventually_nhdsWithin_of_forall fun w hw => (heq w hw).symm))
  -- the two sides
  set X : ℝ≥0 → ℝ := fun s => r.V 0 s + 2 * π - r.W s with hXd
  have hX0 : r.W 0 + X 0 = refForce I + 2 * π := by
    rw [← hv0]; simp only [hXd]; ring
  have hXt : r.W t + X t = r.V 0 t + 2 * π := by simp only [hXd]; ring
  have hsur : ∀ a : ℝ, ∀ l u : ℝ, l ≤ u → αI u < a → a < αI l → ∃ y ∈ Icc l u, αI y = a := by
    intro a l u hlu h1 h2
    exact intermediate_value_Icc' hlu EI.cont.continuousOn ⟨h1.le, h2.le⟩
  have hplus : ∀ θ : ℝ, h ((θ + 2 * π : ℝ) : ℂ) = h (θ : ℂ) + 2 * π := by
    intro θ
    have := hhper (θ : ℂ) 1
    push_cast at this ⊢
    simpa using this
  have hper' : αI (I.driver + 2 * π) = r.W 0 - 2 * π := by rw [EI.per, hW0]
  have hforce : αI I.force = refForce I := EI.force.symm
  -- an angle between the radial force point and the tip is read on the first arm
  have side1 : ∀ θ : ℝ, r.V 0 t < θ → θ < r.W t → ∀ z ∈ cstrip I.modulus, slam I αI z = h (θ : ℂ) →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) := by
    intro θ h1 h2 z hz hzθ
    rcases side_high hA hF (t := t) (θ := θ + 2 * π) (by rw [hXt]; linarith) (by linarith)
      with ⟨s, hs, hb⟩ | ⟨a, ha1, ha2, hb⟩
    · have hsm : s ∈ Icc (0 : ℝ≥0) t := ⟨bot_le, hs⟩
      have hθ : h (θ : ℂ) = radialCoverTip r.W s := by
        have := hplus θ
        rw [show h ((θ + 2 * π : ℝ) : ℂ) = _ from hb] at this
        exact (add_right_cancel this).symm
      have hz' : z = Pt s := lam_inj EI hz (hPm s hsm) (by rw [hzθ, hθ, htip s hsm])
      obtain ⟨u, hu, e⟩ := hsurj s hsm
      exact Or.inr ⟨u, hu, by rw [hz', e]⟩
    · rw [hX0] at ha1
      have hθ : h (θ : ℂ) = ((a - 2 * π : ℝ) : ℂ) := by
        have := hplus θ
        rw [show h ((θ + 2 * π : ℝ) : ℂ) = _ from hb] at this
        push_cast
        linear_combination -this
      obtain ⟨y, hy, e⟩ := hsur (a - 2 * π) I.driver I.force hdf (by rw [hforce]; linarith)
        (by rw [← hW0]; linarith)
      have hz' : z = (y : ℂ) * Complex.I :=
        lam_inj EI hz ⟨by simp, by simpa using hm⟩ (by rw [hzθ, hθ, lam_edge, e])
      exact Or.inl ⟨y, hy, hz'⟩
  have side2 : ∀ θ : ℝ, r.W t - 2 * π < θ → θ < r.V 0 t → ∀ z ∈ cstrip I.modulus, slam I αI z = h (θ : ℂ) →
      (∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) + τ := by
    intro θ h1 h2 z hz hzθ
    rcases side_low hA hF (t := t) (θ := θ + 2 * π) (by linarith) (by rw [hXt]; linarith)
      with ⟨s, hs, hb⟩ | ⟨a, ha1, ha2, hb⟩
    · have hsm : s ∈ Icc (0 : ℝ≥0) t := ⟨bot_le, hs⟩
      have hθ : h (θ : ℂ) = radialCoverTip r.W s - (2 * π : ℝ) := by
        have := hplus θ
        rw [show h ((θ + 2 * π : ℝ) : ℂ) = _ from hb] at this
        push_cast
        linear_combination -this
      have hzm : Pt s + τ ∈ cstrip I.modulus := by
        change (Pt s + τ).re ∈ Ico 0 I.modulus
        rw [htauC]; exact hPm s hsm
      have hz' : z = Pt s + τ := lam_inj EI hz hzm (by rw [hzθ, hθ, lam_per EI (hPm s hsm), htip s hsm])
      obtain ⟨u, hu, e⟩ := hsurj s hsm
      exact Or.inr ⟨u, hu, by rw [hz', e]⟩
    · rw [hX0] at ha2
      have hθ : h (θ : ℂ) = ((a - 2 * π : ℝ) : ℂ) := by
        have := hplus θ
        rw [show h ((θ + 2 * π : ℝ) : ℂ) = _ from hb] at this
        push_cast
        linear_combination -this
      obtain ⟨y, hy, e⟩ := hsur (a - 2 * π) I.force (I.driver + 2 * π) hfd (by rw [hper']; linarith)
        (by rw [hforce]; linarith)
      have hz' : z = (y : ℂ) * Complex.I :=
        lam_inj EI hz ⟨by simp, by simpa using hm⟩ (by rw [hzθ, hθ, lam_edge, e])
      exact Or.inl ⟨y, hy, hz'⟩
  -- the second mark
  have hJf : J.force ∈ Icc J.driver (J.driver + 2 * π) := by
    have := G.hJ.2.2.2.2.2.2.1
    change J.force - J.driver ∈ Icc 0 (2 * π) at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨F, hFm, hFe⟩ : ∃ F ∈ Icc J.driver (J.driver + 2 * π), αJ F = r.V 0 t + m * (2 * π) := by
    refine intermediate_value_Icc' (by linarith) EJ.cont.continuousOn ⟨?_, ?_⟩
    · rw [EJ.per, hαJd]; linarith [hsecond.1]
    · rw [hαJd]; linarith [hsecond.2]
  have hmarks : J.force = F := by
    by_contra hne
    have hex : ∀ y ∈ Icc J.driver (J.driver + 2 * π), y ∈ Icc J.driver J.force →
        ∃ z, Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 z) ∧
          ((∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u)) := by
      intro y _ hy
      obtain ⟨z, mz, tz⟩ := arms1 y hy
      exact ⟨z, tz, arm1 z mz⟩
    have hex2 : ∀ y ∈ Icc J.force (J.driver + 2 * π),
        ∃ z, Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 z) ∧
          ((∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨
            ∃ u ∈ Icc (0 : ℝ) 1, z = value (B.run u) + τ) := by
      intro y hy
      obtain ⟨z, mz, tz⟩ := arms2 y hy
      exact ⟨z, tz, arm2 z mz⟩
    -- an interval strictly between the two marks
    obtain ⟨a, b, hab, hsub⟩ : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ Ioo (min J.force F) (max J.force F) := by
      have hlt : min J.force F < max J.force F := min_lt_max.2 hne
      exact ⟨(2 * min J.force F + max J.force F) / 3, (min J.force F + 2 * max J.force F) / 3, by linarith,
        Icc_subset_Ioo (by linarith) (by linarith)⟩
    refine no_two_sides I J B Φ a b G.hI G.hJ G.outer hΦc hΦ G.join αc αi hre hfc hjoin hab fun y hy => ?_
    have hy' := hsub hy
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hy'
      obtain ⟨z, tz, f2⟩ := hex2 y ⟨hy'.1.le, hy'.2.le.trans hFm.2⟩
      refine ⟨z, tz, ?_, f2⟩
      have hyd : J.driver < y := hJf.1.trans_lt hy'.1
      have h1 := EJ.anti hy'.2
      have h2 := EJ.anti hyd
      rw [hFe] at h1; rw [hαJd] at h2
      have hz := form2 z f2
      refine side1 (αJ y - m * (2 * π)) (by linarith) (by linarith) z hz ?_
      rw [← hbdry y z hz tz]; push_cast; rfl
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hy'
      obtain ⟨z, tz, f1⟩ := hex y ⟨hFm.1.trans hy'.1.le, hy'.2.le.trans hJf.2⟩
        ⟨hFm.1.trans hy'.1.le, hy'.2.le⟩
      refine ⟨z, tz, f1, ?_⟩
      have h1 := EJ.anti hy'.1
      have h2 := EJ.anti (hy'.2.trans_le hJf.2)
      rw [hFe] at h1; rw [EJ.per, hαJd] at h2
      have hz := form1 z f1
      refine side2 (αJ y - m * (2 * π)) (by linarith) (by linarith) z hz ?_
      rw [← hbdry y z hz tz]; push_cast; rfl
  rw [EJ.force, hmarks, hFe]
  have : cis (r.V 0 t + m * (2 * π)) = cis (r.V 0 t) := by
    unfold cis
    rw [show ((r.V 0 t + m * (2 * π) : ℝ) : ℂ) * Complex.I = (r.V 0 t : ℂ) * Complex.I + m * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact this

/-! ### almost surely -/
theorem force_angle (p : PairParameters) (hp : p.good) (hgl : RefGlue p) (hfm : ForceMem p) : ForceAngle p := by
  intro I hI hsep s _ τ' _ G' _ hJ
  have hmem := (hfm I hI hsep hI.2.2.2.2.2.2.2.1).1
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) :=
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have hl : 0 < IGBlueprint.lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have hr : 0 < p.r := hp.2.1.trans hp.2.2
    have e : p.ρ = p.r / IGBlueprint.lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith [div_pos hr hl]
  have h0 := IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hx
  have h1 := IGBlueprint.Lib.N21_2Fin.ae_side_c3 (μ := 0) hq hρ hx
  filter_upwards [hJ, hgl I hI hsep, h0, h1] with r hJr hr h0 h1 _
  obtain ⟨A, hA, ho, hm, -, -, -, hst, hgr⟩ := hJr
  obtain ⟨n, hn⟩ := (word_driver I (cutOf p I G' τ' r) hI hm r h0.2.1 h0.2.2.2.2.1 hr.1 hr.2 (τ' r) A hA hst).2
  have G : TurnGrown I (cutOf p I G' τ' r) r (τ' r) A n :=
    ⟨hI, hm, h0.2.1, h0.2.2.2.2.1, hr.1, hr.2, hA, ho, hst, hgr, hn⟩
  exact force_angle_core I _ r (τ' r) A n G h1.1 h1.2 h0.2.2.2.2.2

end IGBlueprint.ForceAngleC3

end

end
