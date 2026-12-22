import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N27_3CapCover
import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N27_1CapExit
import IGBlueprint.Lib.N21_3ExtLog

/-!
# The track as a prefix of the launched curve (node 27.3, own arm)
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Curve

/-- The point at infinity is in the closed half plane. -/
theorem pole_mem_closure_half : pole ∈ closure half := by
  have h : Tendsto (fun n : ℕ => pt (((n : ℝ) + 1 : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun n : ℕ => ‖(((n : ℝ) + 1 : ℂ) * Complex.I)‖) atTop atTop := by
      have e : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℂ) * Complex.I)‖) = fun n : ℕ => (n : ℝ) + 1 := by
        funext n
        rw [norm_mul, Complex.norm_I, mul_one,
          show (((n : ℝ) : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [e]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 := tendsto_norm_atTop_iff_cobounded.1 h1
    rw [Metric.cobounded_eq_cocompact] at h2
    have h3 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
      rw [← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    exact h3.comp h2
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ?_)
  refine ⟨_, ?_, rfl⟩
  show 0 < (_ : ℂ).im
  simp
  positivity

theorem opening_norm_poleImage (o : Opening) (hz : 0 < o.z.im) : ‖o.poleImage‖ = 1 := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  unfold Opening.poleImage cis
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul,
    div_self (norm_ne_zero_iff.2 hz0)]

/-- The inverse of the opening on the sphere: the pole image goes to infinity. -/
def openingBack (o : Opening) (v : ℂ) : Sph := if v = o.poleImage then pole else pt (o.inv v)

theorem continuous_openingBack (o : Opening) (hz : 0 < o.z.im) : Continuous (openingBack o) := by
  have hP := opening_norm_poleImage o hz
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = o.poleImage
  · subst hv
    rw [continuousAt_iff_punctured_nhds]
    have hval : openingBack o o.poleImage = pole := if_pos rfl
    rw [hval]
    have hnum : o.poleImage * star o.z - o.poleImage * o.z ≠ 0 := by
      rw [← mul_sub]
      refine mul_ne_zero (norm_ne_zero_iff.1 (by rw [hP]; exact one_ne_zero)) fun h => ?_
      have := congrArg Complex.im h
      rw [Complex.star_def, Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
      linarith
    have h1 : Tendsto (fun v : ℂ => ‖v * star o.z - o.poleImage * o.z‖) (𝓝[≠] o.poleImage)
        (𝓝 ‖o.poleImage * star o.z - o.poleImage * o.z‖) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun v : ℂ => ‖(v - o.poleImage)⁻¹‖) (𝓝[≠] o.poleImage) atTop := by
      have hsub : Tendsto (fun v : ℂ => v - o.poleImage) (𝓝[≠] o.poleImage) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h : Tendsto (fun v : ℂ => v - o.poleImage) (𝓝 o.poleImage)
              (𝓝 (o.poleImage - o.poleImage)) := (continuous_id.sub continuous_const).tendsto _
          rw [sub_self] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact sub_ne_zero.2 hv
      have := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hsub
      exact this
    have h3 : Tendsto (fun v => ‖o.inv v‖) (𝓝[≠] o.poleImage) atTop := by
      refine (h1.pos_mul_atTop (norm_pos_iff.2 hnum) h2).congr fun v => ?_
      rw [← norm_mul, ← div_eq_mul_inv]
      rfl
    have h4 := tendsto_norm_atTop_iff_cobounded.1 h3
    rw [Metric.cobounded_eq_cocompact] at h4
    have h5 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
      rw [← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine (h5.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (if_neg hw).symm
  · have he : openingBack o =ᶠ[𝓝 v] fun w => pt (o.inv w) := by
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      exact if_neg hw
    refine ContinuousAt.congr ?_ he.symm
    have hi : ContinuousAt o.inv v := by
      show ContinuousAt (fun w => (w * star o.z - o.poleImage * o.z) / (w - o.poleImage)) v
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 hv)
    exact OnePoint.continuous_coe.continuousAt.comp hi

/-- The inverse of the opening sends the closed disk into the closed half plane. -/
theorem openingBack_mem (o : Opening) (hz : 0 < o.z.im) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    openingBack o v ∈ closure half := by
  by_cases hP : v = o.poleImage
  · rw [openingBack, if_pos hP]
    exact pole_mem_closure_half
  rw [openingBack, if_neg hP]
  have him : 0 ≤ (o.inv v).im := by
    have hf := N27_1.OpeningLift.f_inv o hz hP
    set w := o.inv v with hw
    have hws : w ≠ star o.z := by
      intro h
      have hv0 : v = 0 := by
        rw [← hf, h]
        unfold Opening.f
        rw [sub_self, div_zero]
      have hz' : w = o.z := by
        have hP0 : o.poleImage ≠ 0 :=
          norm_ne_zero_iff.1 (by rw [opening_norm_poleImage o hz]; exact one_ne_zero)
        rw [hw, hv0]
        unfold Opening.inv
        rw [zero_mul, zero_sub, zero_sub, neg_div_neg_eq, mul_div_cancel_left₀ _ hP0]
      rw [hz'] at h
      have := congrArg Complex.im h
      rw [Complex.star_def, Complex.conj_im] at this
      linarith
    have hn : ‖w - o.z‖ ≤ ‖w - star o.z‖ := by
      have hpos : 0 < ‖w - star o.z‖ := norm_pos_iff.2 (sub_ne_zero.2 hws)
      have h := hv
      rw [← hf] at h
      unfold Opening.f at h
      rw [norm_div, norm_mul, opening_norm_poleImage o hz, one_mul, div_le_one hpos] at h
      exact h
    have h2 : Complex.normSq (w - o.z) ≤ Complex.normSq (w - star o.z) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Complex.normSq_apply, Complex.normSq_apply, Complex.star_def] at h2
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at h2
    nlinarith [h2, hz]
  have hc : o.inv v ∈ closure H := by
    have e : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [e]
    exact him
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hc, rfl⟩

/-- A real point strictly inside the flat side of a cap is not on its edge. -/
theorem real_notMem_edge {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ Ioo A.l A.r) :
    pt (x : ℂ) ∉ A.edge.trace := by
  rintro ⟨t, ht, h⟩
  obtain ⟨hcross, -⟩ := hA.2.2.1
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have hs : A.edge.start = pt (x : ℂ) := by rw [← h, ← h0]; rfl
    have := OnePoint.coe_injective (hs.symm.trans hA.2.2.2.1)
    have := Complex.ofReal_injective this
    exact (ne_of_gt hx.1) this
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have hs : A.edge.finish = pt (x : ℂ) := by rw [← h, h1]; rfl
    have := OnePoint.coe_injective (hs.symm.trans hA.2.2.2.2.1)
    have := Complex.ofReal_injective this
    exact (ne_of_lt hx.2) this
  have hopen : pt (x : ℂ) ∈ half := hcross.2.1 ⟨t, ⟨h0, h1⟩, h⟩
  obtain ⟨y, hy, he⟩ := hopen
  have : y = (x : ℂ) := OnePoint.coe_injective he
  rw [this] at hy
  change 0 < (x : ℂ).im at hy
  simp at hy

/-- No point of the relative cap lies on the edge of the cap. -/
theorem capRel_notMem_edge {A : Cap} (hA : A.valid) {w : ℂ} (hw : w ∈ capRel A) :
    pt w ∉ A.edge.trace := by
  rcases hw with hw | ⟨x, hx, rfl⟩
  · intro hE
    obtain ⟨z, -, he⟩ := hA.2.2.2.2.2.1
    have h : pt w ∈ onSphere A.inside := ⟨w, hw, rfl⟩
    rw [he] at h
    exact (connectedComponentIn_subset _ _ h).2 hE
  · exact real_notMem_edge hA hx

theorem mem_closure_of_pt {S : Set ℂ} {w : ℂ} (h : pt w ∈ closure (pt '' S)) : w ∈ closure S := by
  have e : closure S = pt ⁻¹' closure (pt '' S) :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.closure_eq_preimage_closure_image S
  rw [e]
  exact h

variable {k : ℝ}

/-- Piece 7 (prefix): any curve whose launch segment is the inward edge starts with the track. -/
theorem arm_prefix (b : PlaneRay) (s e T : ℝ) (hse : s < e) (heT : e ≤ T) (hsT : s < T)
    (hgeo : b.geometricTo T) (hrec : reciprocalDisk (b.trace s) s (b.inv s))
    (f : ℂ → ℂ) (hfm : MapsTo f H (b.exterior s)) (p : ℝ → ℂ) (x : ℝ)
    (hpc : ContinuousOn p (Icc s e)) (hpi : InjOn p (Icc s e)) (hp0 : p s = (x : ℂ))
    (hpH : ∀ t ∈ Ioc s e, p t - (x : ℂ) ∈ H ∧ f (p t - x) = b.η t)
    (o : Opening) (ho : o.a = b.lifted (Seed.flow k 0 0).ρ s) {N : Nest} (hN : o.usable N)
    {q : ℂ → ℂ} {r : ℝ} (hq : CollarMap q r) (hqf : ∀ u ∈ H, q u = o.inv (b.jCoord s (f u)))
    (hNq : closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-r) r))
    (hK : ∀ t ∈ Icc s e, q (p t - x) ∈ capRel N.inner)
    {Q : Set ℂ} (hQ : MapsTo (localCoord (b.inv s) ∘ o.f) (closure (points N.outer.inside)) Q)
    (hTQ : b.η T ∉ Q) (B : Launch) (hB : B.valid N)
    (hBq : ∀ u ∈ H ∪ Complex.ofReal '' Ioo (-r) r, q u ∈ closure (points N.outer.inside) →
      B.embed (pt (q u)) = pt u) :
    ∀ cv : Curve, cv.start = pt 0 → cv.trace ⊆ closure half →
      B.segment N cv = o.toEdge N (b.inward s) →
      (initialArc p s e).Prefix (cv.map (translate x)) := by
  intro cv h0 htr hseg
  have hNv : N.valid := hN.2.1
  have hz : 0 < o.z.im := by
    have h1 := hN.1.2.1
    have h2 := hN.1.2.2.1
    linarith
  set n := T - s with hn
  have hn0 : 0 < n := sub_pos.2 hsT
  set w0 := (e - s) / n with hw0
  have hw00 : 0 < w0 := div_pos (sub_pos.2 hse) hn0
  have hw01 : w0 ≤ 1 := (div_le_one hn0).2 (by simp only [hn]; linarith)
  have hsrc := hgeo.2.2.2 s hsT.le
  have htipc : ContinuousOn (b.inward s).tip {t : ℝ≥0 | s + t ≤ T} := hsrc.2.2.1
  have hstep : ∀ t : ℝ≥0, s + t ≤ T → b.step s t := hsrc.2.2.2
  have hmemT : ∀ u : unitInterval, s + ((n * (u : ℝ)).toNNReal : ℝ) ≤ T := by
    intro u
    rw [Real.coe_toNNReal _ (mul_nonneg hn0.le u.2.1)]
    have := mul_le_mul_of_nonneg_left u.2.2 hn0.le
    simp only [hn, mul_one] at this ⊢
    linarith
  have htipn : ∀ t : ℝ≥0, s + t ≤ T → ‖(b.inward s).tip t‖ ≤ 1 := by
    intro t ht
    obtain ⟨hc, -, hbij, -, -, hU⟩ := (hstep t ht).1
    have hcis : cis ((b.inward s).W t) ∈ closure D := by
      have e1 : closure D = closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
      rw [e1, mem_closedBall_zero_iff]
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    have h1 := hc.image_closure (mem_image_of_mem _ hcis)
    have h2 : radialInv (b.inward s).W t '' D ⊆ D := by
      rw [hbij.image_eq, hU]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have h3 : closure D = closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
    have h4 := closure_mono h2 h1
    rw [h3, mem_closedBall_zero_iff] at h4
    exact h4
  -- the sphere path of the inward edge
  have hγ : Continuous fun u : unitInterval => (b.inward s).tip ((n * (u : ℝ)).toNNReal) :=
    htipc.comp_continuous (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)) hmemT
  let d : RawCurve := ⟨fun u => openingBack o ((b.inward s).tip ((n * (u : ℝ)).toNNReal)),
    (continuous_openingBack o hz).comp hγ⟩
  have hd_apply : ∀ u : unitInterval,
      d u = openingBack o ((b.inward s).tip ((n * (u : ℝ)).toNNReal)) := fun u => rfl
  have hdH : ∀ u : unitInterval, d u ∈ closure half := fun u =>
    openingBack_mem o hz (htipn _ (hmemT u))
  -- the radius of the collar is positive
  have h0out : (0 : ℂ) ∈ closure (points N.outer.inside) := by
    refine mem_closure_of_pt ?_
    exact N4_1.realPt_mem_closure hNv.2.2.1 ⟨hNv.2.2.1.1.le, hNv.2.2.1.2.1.le⟩
  have hr : 0 < r := by
    obtain ⟨u, hu, hqu⟩ := hNq h0out
    rcases hu with hu | ⟨t, ht, rfl⟩
    · have := hq.mapsH hu
      rw [hqu] at this
      change 0 < (0 : ℂ).im at this
      simp at this
    · have := ht.1.trans ht.2
      linarith
  -- the collar reading of the track, after the cut
  have htime : ∀ u ∈ Icc 0 w0, s + n * u ∈ Icc s e := by
    intro u hu
    have h1 : n * u ≤ e - s := by
      have := mul_le_mul_of_nonneg_left hu.2 hn0.le
      rwa [hw0, mul_div_cancel₀ _ hn0.ne'] at this
    exact ⟨le_add_of_nonneg_right (mul_nonneg hn0.le hu.1), by linarith⟩
  have hqc : ContinuousOn q (H ∪ ball 0 r) := hq.diff.continuousOn
  have hpin : ∀ t ∈ Icc s e, p t - (x : ℂ) ∈ H ∪ ball 0 r := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · refine Or.inr ?_
      rw [← h, hp0, sub_self]
      exact mem_ball_self hr
    · exact Or.inl (hpH t ⟨h, ht.2⟩).1
  have hg2 : ContinuousOn (fun u : ℝ => pt (q (p (s + n * u) - x))) (Icc 0 w0) := by
    have h1 : ContinuousOn (fun u : ℝ => p (s + n * u) - (x : ℂ)) (Icc 0 w0) :=
      (hpc.comp (by fun_prop) htime).sub continuousOn_const
    exact OnePoint.continuous_coe.comp_continuousOn
      (hqc.comp h1 fun u hu => hpin _ (htime u hu))
  have hid : EqOn (fun u : ℝ => d (projIcc 0 1 zero_le_one u))
      (fun u : ℝ => pt (q (p (s + n * u) - x))) (Icc 0 w0) := by
    have hopen : EqOn (fun u : ℝ => d (projIcc 0 1 zero_le_one u))
        (fun u : ℝ => pt (q (p (s + n * u) - x))) (Ioc 0 w0) := by
      intro u hu
      have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.trans hw01⟩
      set t : ℝ≥0 := (n * u).toNNReal with ht
      have htr' : (t : ℝ) = n * u := Real.coe_toNNReal _ (mul_nonneg hn0.le hu.1.le)
      have hst : s + n * u ∈ Ioc s e :=
        ⟨lt_add_of_pos_right _ (mul_pos hn0 hu.1), (htime u ⟨hu.1.le, hu.2⟩).2⟩
      have hsT' : s + (t : ℝ) ≤ T := by rw [htr']; exact hst.2.trans heT
      have hinv : b.inv s (pt ((b.inward s).tip t)) = pt (b.η (s + n * u)) := by
        have := (hstep t hsT').2.1
        rwa [htr'] at this
      have hη : b.η (s + n * u) ∈ b.exterior s := by
        rw [← (hpH _ hst).2]
        exact hfm (hpH _ hst).1
      -- the tip is the coordinate of the track point
      have htj : (b.inward s).tip t = b.jCoord s (b.η (s + n * u)) := by
        set c := (b.inward s).tip t with hc
        have hcn : ‖c‖ ≤ 1 := htipn t hsT'
        have hc0 : c ≠ 0 := by
          intro h
          rw [h] at hinv
          rw [hrec.2.1] at hinv
          exact (OnePoint.coe_ne_infty _) hinv.symm
        let a : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
        have ha : ∀ m, 0 < a m ∧ a m < 1 := by
          intro m
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have h1 : 1 / ((m : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
          have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
          exact ⟨sub_pos.2 h1, sub_lt_self _ h2⟩
        have ha1 : Tendsto a atTop (𝓝 1) := by
          have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
            have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            refine h.congr fun m => ?_
            simp only [Function.comp]
            push_cast
            ring
          have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
          simpa [a] using this
        let c' : ℕ → ℂ := fun m => (a m : ℂ) * c
        have hc' : ∀ m, c' m ∈ (N21_3.puncDisc : Set ℂ) := by
          intro m
          refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (ha m).1.ne') hc0⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (ha m).1]
          exact (mul_le_of_le_one_right (ha m).1.le hcn).trans_lt (ha m).2
        have hc't : Tendsto c' atTop (𝓝 c) := by
          have := ((Complex.continuous_ofReal.tendsto 1).comp ha1).mul_const c
          simpa using this
        have hcl : ∀ z : ℂ, ‖z‖ ≤ 1 → pt z ∈ closure disc := by
          intro z hz1
          have e1 : closure D = closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
          have : z ∈ closure D := by rw [e1, mem_closedBall_zero_iff]; exact hz1
          exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, this, rfl⟩
        have hinvc : Tendsto (fun m => b.inv s (pt (c' m))) atTop (𝓝 (pt (b.η (s + n * u)))) := by
          have hcont : ContinuousOn (b.inv s) (closure disc) := hrec.1.2
          rw [← hinv]
          have h1 := (hcont (pt c) (hcl c hcn))
          refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨(OnePoint.continuous_coe.tendsto c).comp hc't, Eventually.of_forall fun m => ?_⟩)
          exact subset_closure ⟨_, (hc' m).1, rfl⟩
        have hchart : Tendsto (fun m => N21_3.chart (b.inv s) (c' m)) atTop
            (𝓝 (b.η (s + n * u))) := by
          rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff]
          refine hinvc.congr fun m => ?_
          exact N21_3.chart_spec hrec (hc' m)
        have hj : ContinuousAt (b.jCoord s) (b.η (s + n * u)) :=
          (N21_3.hasDerivAt_jCoord hrec hη).continuousAt
        have h2 : Tendsto c' atTop (𝓝 (b.jCoord s (b.η (s + n * u)))) :=
          (hj.tendsto.comp hchart).congr fun m => N21_3.jCoord_chart hrec (hc' m)
        exact tendsto_nhds_unique hc't h2
      have hj1 : ‖b.jCoord s (b.η (s + n * u))‖ < 1 := by
        have := (N21_3.jCoord_mem (e := b) (s := s) hrec hη).1
        rwa [mem_ball_zero_iff] at this
      have hne : (b.inward s).tip t ≠ o.poleImage := by
        intro h
        rw [htj] at h
        rw [h, opening_norm_poleImage o hz] at hj1
        exact lt_irrefl 1 hj1
      show d (projIcc 0 1 zero_le_one u) = _
      rw [projIcc_of_mem _ huI, hd_apply]
      show openingBack o ((b.inward s).tip t) = pt (q (p (s + n * u) - x))
      rw [openingBack, if_neg hne, htj, hqf _ (hpH _ hst).1, (hpH _ hst).2]
    have hdc : Continuous fun u : ℝ => d (projIcc 0 1 zero_le_one u) :=
      d.continuous.comp continuous_projIcc
    refine hopen.of_subset_closure hdc.continuousOn hg2 Ioc_subset_Icc_self ?_
    rw [closure_Ioc hw00.ne]
  have hidI : ∀ u : unitInterval, (u : ℝ) ≤ w0 → d u = pt (q (p (s + n * u) - x)) := by
    intro u hu
    have := hid (x := (u : ℝ)) ⟨u.2.1, hu⟩
    simpa [projIcc_of_mem zero_le_one u.2] using this
  have hd0 : d 0 = pt 0 := by
    rw [hidI 0 hw00.le]
    simp [hp0, hq.zero]
  -- the edge is reached
  have hEc : IsClosed N.inner.edge.trace := (N37_3.isCompact_trace N.inner.edge).isClosed
  have hstay : ∀ v : unitInterval, (∀ u ≤ v, d u ∉ N.inner.edge.trace) →
      d v ∈ closure (onSphere N.inner.inside) := by
    intro v hv
    let dv : RawCurve := ⟨fun u => d ⟨v * u, unitInterval.mul_mem v.2 u.2⟩,
      d.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩
    have h1 : (Curve.ofRaw dv).start = pt 0 := by
      rw [N4_3Rep.start_ofRaw]
      show d ⟨v * ((0 : unitInterval) : ℝ), _⟩ = pt 0
      rw [← hd0]
      exact congrArg d (Subtype.ext (by simp))
    have h2 : (Curve.ofRaw dv).trace ⊆ closure half := by
      rw [N37_3.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      exact hdH _
    have h3 : (1 : ℝ) ≤ (Curve.ofRaw dv).firstTime N.inner.edge.trace := by
      refine le_csInf (insert_nonempty _ _) fun t ht => ?_
      rcases ht with h | ⟨htI, hE⟩
      · exact h.ge
      exfalso
      have hmem : (Curve.ofRaw dv).run t ∈ (Curve.ofRaw dv).trace := ⟨t, htI, rfl⟩
      rw [N37_3.trace_ofRaw] at hmem
      obtain ⟨u, hu⟩ := hmem
      rw [← hu] at hE
      exact hv _ (Subtype.coe_le_coe.1 (mul_le_of_le_one_right v.2.1 u.2.2)) hE
    have h4 := N37_3.run_mem_closure hNv.1 h1 h2 zero_le_one h3
    have h5 : (Curve.ofRaw dv).run 1 = dv 1 := N4_3Rep.finish_ofRaw dv
    rw [h5] at h4
    have h6 : dv 1 = d v := congrArg d (Subtype.ext (by simp))
    rwa [h6] at h4
  have hexit : ∃ u : unitInterval, d u ∈ N.inner.edge.trace := by
    by_contra hcon
    push Not at hcon
    have h1 := hstay 1 fun u _ => hcon u
    have h2 : (b.inward s).tip n.toNNReal ≠ o.poleImage := by
      intro h
      have e1 : d 1 = pole := by
        rw [hd_apply, show n * ((1 : unitInterval) : ℝ) = n by simp, openingBack, if_pos h]
      rw [e1] at h1
      exact hNv.1.2.2.2.2.2.2.2 h1
    have h3 : d 1 = pt (o.inv ((b.inward s).tip n.toNNReal)) := by
      rw [hd_apply, show n * ((1 : unitInterval) : ℝ) = n by simp, openingBack, if_neg h2]
    rw [h3] at h1
    have h4 := mem_closure_of_pt (N4_1.closure_inner_subset hNv h1)
    have h5 := hQ h4
    have hnT : s + (n.toNNReal : ℝ) = T := by
      rw [Real.coe_toNNReal _ hn0.le, hn]
      ring
    have h6 := (hstep n.toNNReal hnT.le).2.1
    rw [hnT] at h6
    apply hTQ
    have h7 : (localCoord (b.inv s) ∘ o.f) (o.inv ((b.inward s).tip n.toNNReal)) = b.η T := by
      show value (b.inv s (pt (o.f (o.inv ((b.inward s).tip n.toNNReal))))) = b.η T
      rw [N27_1.OpeningLift.f_inv o hz h2, h6]
      rfl
    rwa [h7] at h5
  obtain ⟨u1, hu1E, hu1low⟩ := (hEc.preimage d.continuous).isCompact.exists_isLeast hexit
  have hw0I : w0 ∈ unitInterval := ⟨hw00.le, hw01⟩
  have hwu : w0 < (u1 : ℝ) := by
    by_contra h
    push Not at h
    have h1 := hidI u1 h
    change d u1 ∈ N.inner.edge.trace at hu1E
    rw [h1] at hu1E
    exact capRel_notMem_edge hNv.1 (hK _ (htime _ ⟨u1.2.1, h⟩)) hu1E
  have hu10 : 0 < (u1 : ℝ) := hw00.trans hwu
  have hin : ∀ u : unitInterval, u ≤ u1 → d u ∈ closure (onSphere N.inner.inside) := by
    have hlt : Iio u1 ⊆ d ⁻¹' closure (onSphere N.inner.inside) := by
      intro v hv
      exact hstay v fun u hu hE => not_lt_of_ge (hu1low hE) (lt_of_le_of_lt hu hv)
    have h0u : (0 : unitInterval) < u1 := hu10
    have hne : (Iio u1).Nonempty := ⟨0, h0u⟩
    have h := closure_minimal hlt (isClosed_closure.preimage d.continuous)
    rw [closure_Iio' hne] at h
    exact fun u hu => h hu
  have htip : ∀ u : unitInterval, u ≤ u1 →
      d u = pt (o.inv ((b.inward s).tip ((n * (u : ℝ)).toNNReal))) := by
    intro u hu
    have hne : (b.inward s).tip ((n * (u : ℝ)).toNNReal) ≠ o.poleImage := by
      intro h
      have h1 := hin u hu
      rw [hd_apply, openingBack, if_pos h] at h1
      exact hNv.1.2.2.2.2.2.2.2 h1
    rw [hd_apply, openingBack, if_neg hne]
  -- the exit clock of the inward edge
  have hclock : o.exitClock N (b.inward s) = (n * (u1 : ℝ)).toNNReal := by
    unfold Opening.exitClock
    refine IsLeast.csInf_eq ⟨?_, fun t ht => ?_⟩
    · show pt (o.inv ((b.inward s).tip ((n * (u1 : ℝ)).toNNReal))) ∈ N.inner.edge.trace
      rw [← htip u1 le_rfl]
      exact hu1E
    · by_contra hc
      push Not at hc
      have htn : (t : ℝ) < n * (u1 : ℝ) := by
        have := NNReal.coe_lt_coe.2 hc
        rwa [Real.coe_toNNReal _ (mul_nonneg hn0.le u1.2.1)] at this
      have hv : (t : ℝ) / n < u1 := by
        rw [div_lt_iff₀ hn0, mul_comm]
        exact htn
      let v : unitInterval := ⟨(t : ℝ) / n, div_nonneg t.2 hn0.le, hv.le.trans u1.2.2⟩
      have hvt : (n * (v : ℝ)).toNNReal = t := by
        show (n * ((t : ℝ) / n)).toNNReal = t
        rw [mul_div_cancel₀ _ hn0.ne', Real.toNNReal_coe]
      have hvu : v < u1 := Subtype.coe_lt_coe.1 hv
      have hE : d v ∈ N.inner.edge.trace := by
        rw [htip v hvu.le, hvt]
        exact ht
      exact not_lt_of_ge (hu1low hE) hvu
  -- the inward edge as a path
  let d1 : RawCurve := ⟨fun u => d ⟨u1 * u, unitInterval.mul_mem u1.2 u.2⟩,
    d.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩
  have hd1le : ∀ u : unitInterval, (⟨u1 * u, unitInterval.mul_mem u1.2 u.2⟩ : unitInterval) ≤ u1 :=
    fun u => Subtype.coe_le_coe.1 (mul_le_of_le_one_right u1.2.1 u.2.2)
  have htoEdge : o.toEdge N (b.inward s) = Curve.ofRaw d1 := by
    unfold Opening.toEdge
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    show d ⟨u1 * u, _⟩ = pt (o.inv ((b.inward s).tip
      (((o.exitClock N (b.inward s) : ℝ)) * (u : ℝ)).toNNReal))
    rw [htip _ (hd1le u), hclock, Real.coe_toNNReal _ (mul_nonneg hn0.le u1.2.1)]
    show pt (o.inv ((b.inward s).tip ((n * ((u1 : ℝ) * u)).toNNReal))) = _
    rw [mul_assoc]
  have hKo : IsCompact (closure (onSphere N.outer.inside)) := isClosed_closure.isCompact
  have hd1K : ∀ u, d1 u ∈ closure (onSphere N.outer.inside) := fun u =>
    N4_1.closure_inner_subset hNv (hin _ (hd1le u))
  have hBc : ContinuousOn B.embed (closure (onSphere N.outer.inside)) := hB.2.2.1
  let r2 : RawCurve := N17_2Chart.comp B.embed d1 hBc hd1K
  have hTc : ContinuousOn (translate (x : ℂ)) univ :=
    (by unfold translate atInfinity; exact (OnePoint.continuous_map (by fun_prop)
      (by
        rw [Filter.coclosedCompact_eq_cocompact]
        exact (Homeomorph.addRight (x : ℂ)).isClosedEmbedding.tendsto_cocompact)) :
      Continuous (translate (x : ℂ))).continuousOn
  have hthrough : cv.through (B.embed '' N.inner.edge.trace) = Curve.ofRaw r2 := by
    rw [← N5_4.segment_map_embed hNv hB h0 htr, hseg, htoEdge]
    exact N17_2Chart.map_ofRaw hKo hd1K hBc
  let r3 : RawCurve := N17_2Chart.comp (translate (x : ℂ)) r2 hTc fun _ => mem_univ _
  have hr3 : ∀ u : unitInterval, (u1 : ℝ) * u ≤ w0 → r3 u = pt (p (s + n * ((u1 : ℝ) * u))) := by
    intro u hu
    have hmem : (u1 : ℝ) * u ∈ Icc 0 w0 := ⟨mul_nonneg u1.2.1 u.2.1, hu⟩
    have ht := htime _ hmem
    have h1 : d1 u = pt (q (p (s + n * ((u1 : ℝ) * u)) - x)) := hidI _ hu
    have h2 : p (s + n * ((u1 : ℝ) * u)) - (x : ℂ) ∈ H ∪ Complex.ofReal '' Ioo (-r) r := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · refine Or.inr ⟨0, ⟨neg_neg_iff_pos.2 hr, hr⟩, ?_⟩
        rw [← h, hp0, sub_self, Complex.ofReal_zero]
      · exact Or.inl (hpH _ ⟨h, ht.2⟩).1
    have h3 : q (p (s + n * ((u1 : ℝ) * u)) - x) ∈ closure (points N.outer.inside) := by
      have h4 := hd1K u
      rw [h1] at h4
      exact mem_closure_of_pt h4
    show translate (x : ℂ) (B.embed (d1 u)) = _
    rw [h1, hBq _ h2 h3]
    show pt (p (s + n * ((u1 : ℝ) * u)) - x + x) = _
    rw [sub_add_cancel]
  -- the clock of the given curve
  have hcvu : ∀ z ∈ cv.trace, z ∈ (univ : Set Sph) := fun _ _ => mem_univ _
  let P : RawCurve := N17_2Chart.comp (translate (x : ℂ)) cv.rep hTc fun u => mem_univ _
  have hcvmap : cv.map (translate (x : ℂ)) = Curve.ofRaw P :=
    N17_2Chart.map_eq isCompact_univ (fun _ _ => mem_univ _) hTc
  set τ := cv.firstTime (B.embed '' N.inner.edge.trace) with hτ
  have hτI : τ ∈ unitInterval := N37_3.firstTime_mem _ _
  let dτ : RawCurve := ⟨fun u => cv.rep ⟨τ * u, unitInterval.mul_mem hτI u.2⟩,
    cv.rep.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩
  have hpart : cv.part 0 τ = Curve.ofRaw dτ := by
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    have hm : (0 : ℝ) + (τ - 0) * (u : ℝ) ∈ unitInterval := by
      rw [zero_add, sub_zero]
      exact unitInterval.mul_mem hτI u.2
    show cv.rep ⟨τ * u, _⟩ = cv.run (0 + (τ - 0) * u)
    unfold Curve.run
    rw [dif_pos hm]
    exact congrArg cv.rep (Subtype.ext (by ring))
  let dτ' : RawCurve := N17_2Chart.comp (translate (x : ℂ)) dτ hTc fun _ => mem_univ _
  have heq : Curve.ofRaw dτ' = Curve.ofRaw r3 := by
    have h1 : (Curve.ofRaw dτ).map (translate (x : ℂ)) = Curve.ofRaw dτ' :=
      N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hTc
    have h2 : (Curve.ofRaw r2).map (translate (x : ℂ)) = Curve.ofRaw r3 :=
      N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hTc
    have h3 : Curve.ofRaw dτ = Curve.ofRaw r2 := hpart.symm.trans hthrough
    rw [← h1, ← h2, h3]
  set lam := w0 / (u1 : ℝ) with hlam
  have hlamI : lam ∈ unitInterval := ⟨div_nonneg hw00.le u1.2.1, (div_le_one hu10).2 hwu.le⟩
  have hul : (u1 : ℝ) * lam = w0 := by rw [hlam, mul_div_cancel₀ _ hu10.ne']
  have hnw : n * w0 = e - s := by rw [hw0, mul_div_cancel₀ _ hn0.ne']
  have hr3ne : r3 0 ≠ r3 ⟨lam, hlamI⟩ := by
    have h0' : (u1 : ℝ) * ((0 : unitInterval) : ℝ) = 0 := by simp
    have h1 := hr3 0 (by rw [h0']; exact hw00.le)
    have h2 := hr3 ⟨lam, hlamI⟩ (le_of_eq hul)
    rw [h0', mul_zero, add_zero] at h1
    change r3 ⟨lam, hlamI⟩ = pt (p (s + n * ((u1 : ℝ) * lam))) at h2
    rw [hul, hnw, show s + (e - s) = e by ring] at h2
    rw [h1, h2]
    intro h
    exact hse.ne (hpi (left_mem_Icc.2 hse.le) (right_mem_Icc.2 hse.le)
      (OnePoint.coe_injective h))
  have hclk3 : 0 < Curve.clock r3 1 := N5_2.clock_pos_of_ne r3 hr3ne
  have hclkP : 0 < Curve.clock P 1 := by
    by_contra hcon
    have hconst : ∀ a c : unitInterval, P a = P c := by
      intro a c
      by_contra h
      exact hcon (N5_2.clock_pos_of_ne P h)
    have h1 : ∀ z ∈ range r3, z = P 0 := by
      intro z hz3
      rw [← N37_3.trace_ofRaw, ← heq, N37_3.trace_ofRaw] at hz3
      obtain ⟨u, rfl⟩ := hz3
      exact hconst ⟨τ * u, unitInterval.mul_mem hτI u.2⟩ 0
    exact hr3ne ((h1 _ (mem_range_self _)).trans (h1 _ (mem_range_self _)).symm)
  -- the two nested prefixes
  have hfirst : (Curve.ofRaw P).part 0 (StrongMarkov.phr P τ) = Curve.ofRaw r3 := by
    have h := StrongMarkov.part_ofRaw hclkP (α := 0) (β := τ) unitInterval.zero_mem hτI hτI.1
    rw [StrongMarkov.phr_zero hclkP] at h
    rw [h, ← heq]
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    have hm : (0 : ℝ) + (τ - 0) * (u : ℝ) ∈ unitInterval := by
      rw [zero_add, sub_zero]
      exact unitInterval.mul_mem hτI u.2
    show dτ' u = P (projIcc 0 1 zero_le_one (0 + (τ - 0) * (u : ℝ)))
    rw [projIcc_of_mem _ hm]
    exact congrArg P (Subtype.ext (by simp))
  have hsecond : (Curve.ofRaw r3).part 0 (StrongMarkov.phr r3 lam) = initialArc p s e := by
    have h := StrongMarkov.part_ofRaw hclk3 (α := 0) (β := lam) unitInterval.zero_mem hlamI
      hlamI.1
    rw [StrongMarkov.phr_zero hclk3] at h
    rw [h]
    refine N17_2Chart.ofFun_congr fun u => ?_
    have hm : (0 : ℝ) + (lam - 0) * (u : ℝ) ∈ unitInterval := by
      rw [zero_add, sub_zero]
      exact unitInterval.mul_mem hlamI u.2
    show r3 (projIcc 0 1 zero_le_one (0 + (lam - 0) * (u : ℝ))) = pt (p (s + (e - s) * u))
    rw [projIcc_of_mem _ hm]
    have he : (u1 : ℝ) * (0 + (lam - 0) * (u : ℝ)) = w0 * u := by
      rw [zero_add, sub_zero, ← mul_assoc, hul]
    have h2 := hr3 ⟨_, hm⟩ (by
      change (u1 : ℝ) * (0 + (lam - 0) * (u : ℝ)) ≤ w0
      rw [he]
      exact mul_le_of_le_one_right hw00.le u.2.2)
    change r3 ⟨_, hm⟩ = pt (p (s + n * ((u1 : ℝ) * (0 + (lam - 0) * (u : ℝ))))) at h2
    rw [h2, he, ← mul_assoc, hnw]
  refine ⟨StrongMarkov.phr P τ * StrongMarkov.phr r3 lam,
    unitInterval.mul_mem (StrongMarkov.phr_mem _ _) (StrongMarkov.phr_mem _ _), ?_⟩
  rw [hcvmap, ← N1_1.part_part _ (StrongMarkov.phr_mem _ _) (StrongMarkov.phr_mem _ _),
    hfirst, hsecond]

end IGBlueprint.Lib.N27_3
