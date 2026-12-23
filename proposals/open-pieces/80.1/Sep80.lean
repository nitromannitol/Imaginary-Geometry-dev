import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N7_3Pocket
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N4_3Rep

/-! # 80.1: a growth cut whose new tip is a free point of the strip is separated, and its tip is fresh

Both facts are deterministic. `grownAlong` reads the boundary of the new strip in the two arms of the held pair. A force
mark of the new cut at the driver (on either side) puts one boundary limit in both arms, and the arms meet only on the
base of the old strip or where the line meets one of its own lifts. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.QSep80

open IGBlueprint IGBlueprint.AnnularCut

theorem continuousOn_run (c : Curve) : ContinuousOn c.run unitInterval := by
  rw [continuousOn_iff_continuous_restrict]
  have h : unitInterval.domRestrict c.run = fun t => c.rep t := by
    funext t
    simp [Set.domRestrict, Curve.run, t.2]
  rw [h]
  exact c.rep.continuous

theorem continuous_timesI : Continuous (atInfinity (fun z : ℂ => z * Complex.I)) :=
  (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous

theorem continuous_deck (j : ℤ) : Continuous (atInfinity (deck j)) :=
  (Homeomorph.addRight ((fullTurn : ℂ) * j * Complex.I)).onePointCongr.continuous

theorem line_finish (x y : ℝ) : (linePiece x y).finish = realPt y := by
  have h : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
    OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const)))
  rw [show linePiece x y = Curve.ofFun (fun t => realPt (x + t * (y - x))) from rfl,
    IGBlueprint.Lib.N27_5.finish_ofFun' h.continuousOn]
  congr 1
  ring

theorem map_finish (c : Curve) {f : Sph → Sph} (hf : Continuous f) : (c.map f).finish = f c.finish := by
  rw [show c.map f = Curve.ofFun (f ∘ c.run) from rfl,
    IGBlueprint.Lib.N27_5.finish_ofFun' (hf.comp_continuousOn (continuousOn_run c))]
  rfl

theorem map_start (c : Curve) {f : Sph → Sph} (hf : Continuous f) : (c.map f).start = f c.start := by
  have h : (c.map f).run 0 = f (c.run 0) := by
    rw [show c.map f = Curve.ofFun (f ∘ c.run) from rfl]
    exact IGBlueprint.Lib.N4_3Rep.start_ofFun (hf.comp_continuousOn (continuousOn_run c))
  exact h

/-- the part of an arm off the base is on its arc -/
theorem arm_mem {x y : ℝ} {b : Curve} (hb : b.start = pt (y * Complex.I)) {z : ℂ} (hz : z.re ≠ 0)
    (h : pt z ∈ (((linePiece x y).map (atInfinity (fun w => w * Complex.I))).join b).trace) : pt z ∈ b.trace := by
  have hinc : ((linePiece x y).map (atInfinity (fun w => w * Complex.I))).finish = b.start := by
    rw [map_finish _ continuous_timesI, line_finish, hb]
    rfl
  rw [IGBlueprint.Lib.N7_3Pocket.trace_join hinc, IGBlueprint.Lib.N30_2Trace.trace_map _ continuous_timesI] at h
  rcases h with ⟨q, hq, he⟩ | h
  swap
  · exact h
  have hg : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
    OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const)))
  rw [show linePiece x y = Curve.ofFun (fun t => realPt (x + t * (y - x))) from rfl,
    IGBlueprint.Lib.N30_2Trace.trace_ofFun hg.continuousOn] at hq
  obtain ⟨t, -, rfl⟩ := hq
  have h2 : ((x + t * (y - x) : ℝ) : ℂ) * Complex.I = z := OnePoint.coe_injective he
  refine absurd ?_ hz
  rw [← h2]
  simp

theorem neBot_edge {m : ℝ} (hm : 0 < m) (y : ℝ) :
    (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((y : ℂ) * Complex.I)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  change _ ∈ closure (Complex.re ⁻¹' Ioo 0 m)
  rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  simp [hm.le]

theorem exp_mem_ring {m : ℝ} {z : ℂ} (hz : z.re ∈ Ioo 0 m) : Complex.exp (z - m) ∈ ring m := by
  have h : ‖Complex.exp (z - m)‖ = Real.exp (z.re - m) := by
    rw [Complex.norm_exp]
    simp
  refine ⟨?_, ?_⟩
  · rw [h]
    exact Real.exp_lt_exp.2 (by linarith [hz.1])
  · rw [h]
    exact Real.exp_lt_one_iff.2 (by linarith [hz.2])

/-- The reading of the new strip in the old one moves by whole turns under a turn. -/
theorem turn {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {Φ : ℂ → ℂ} (hc : ContinuousOn Φ J.openStrip)
    (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) :
    ∃ k : ℤ, ∀ w ∈ J.openStrip,
      Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + (2 * π * k : ℝ) * Complex.I := by
  have hmI : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have hinj : InjOn I.map (pt '' ring I.modulus) := hI.2.2.2.2.1.1.2.2.1.injOn
  have hshift : ∀ w ∈ J.openStrip, w + (2 * π : ℝ) * Complex.I ∈ J.openStrip := by
    intro w hw
    change (w + (2 * π : ℝ) * Complex.I).re ∈ Ioo 0 J.modulus
    simpa [openStrip] using hw
  have hint : ∀ w ∈ J.openStrip, ∃ n : ℤ,
      Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + (2 * π * n : ℝ) * Complex.I := by
    intro w hw
    have h1 := hΦ w hw
    have h2 := hΦ _ (hshift w hw)
    have hJp : J.logPoint (w + (2 * π : ℝ) * Complex.I) = J.logPoint w := by
      unfold AnnularCut.logPoint
      rw [show w + (2 * π : ℝ) * Complex.I - J.modulus = (w - J.modulus) + 2 * π * Complex.I by
        push_cast; ring, Complex.exp_periodic]
    have he : I.map (pt (Complex.exp (Φ (w + (2 * π : ℝ) * Complex.I) - I.modulus)))
        = I.map (pt (Complex.exp (Φ w - I.modulus))) := by
      have := h2.2.trans (hJp.trans h1.2.symm)
      exact this
    have h3 := hinj ⟨_, exp_mem_ring h2.1, rfl⟩ ⟨_, exp_mem_ring h1.1, rfl⟩ he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h3)
    refine ⟨n, ?_⟩
    have h4 : Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + n * (2 * π * Complex.I) := by linear_combination hn
    rw [h4]
    push_cast
    ring
  let f : ℂ → ℝ := fun w => (Φ (w + (2 * π : ℝ) * Complex.I) - Φ w).im / (2 * π)
  have hf : ContinuousOn f J.openStrip := by
    refine (Complex.continuous_im.comp_continuousOn ?_).div_const _
    exact (hc.comp (continuous_id.add continuous_const).continuousOn hshift).sub hc
  have hfn : ∀ w ∈ J.openStrip, ∀ n : ℤ,
      Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + (2 * π * n : ℝ) * Complex.I → f w = n := by
    intro w _ n hn
    have : (Φ (w + (2 * π : ℝ) * Complex.I) - Φ w).im = 2 * π * n := by
      rw [hn, add_sub_cancel_left]
      simp
    change (Φ (w + (2 * π : ℝ) * Complex.I) - Φ w).im / (2 * π) = n
    rw [this]
    field_simp
  have hpre : IsPreconnected J.openStrip := ((convex_Ioo 0 J.modulus).linear_preimage Complex.reLm).isPreconnected
  have h0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ J.openStrip := by
    change (((J.modulus / 2 : ℝ) : ℂ)).re ∈ Ioo 0 J.modulus
    rw [Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := hint _ h0
  refine ⟨k, fun w hw => ?_⟩
  obtain ⟨n, hn⟩ := hint w hw
  have hnk : n = k := by
    by_contra hne
    have hfw := hfn w hw n hn
    have hf0 := hfn _ h0 k hk
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hlt
      obtain ⟨c, hcm, hcv⟩ := hpre.intermediate_value hw h0 hf
        (show (n : ℝ) + 1 / 2 ∈ Icc (f w) (f ((J.modulus / 2 : ℝ) : ℂ)) by
          rw [hfw, hf0]; exact ⟨by linarith, by linarith⟩)
      obtain ⟨j, hj⟩ := hint c hcm
      have h2 : ((2 * j : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
        push_cast
        rw [← hfn c hcm j hj, hcv]
        ring
      have h3 : 2 * j = 2 * n + 1 := by exact_mod_cast h2
      omega
    · have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt hlt
      obtain ⟨c, hcm, hcv⟩ := hpre.intermediate_value h0 hw hf
        (show (k : ℝ) + 1 / 2 ∈ Icc (f ((J.modulus / 2 : ℝ) : ℂ)) (f w) by
          rw [hfw, hf0]; exact ⟨by linarith, by linarith⟩)
      obtain ⟨j, hj⟩ := hint c hcm
      have h2 : ((2 * j : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
        push_cast
        rw [← hfn c hcm j hj, hcv]
        ring
      have h3 : 2 * j = 2 * k + 1 := by exact_mod_cast h2
      omega
  rw [hn, hnk]

/-- **Separation at a free tip.** -/
theorem separated_of_free_tip {I J : AnnularCut} {B : Curve} (hI : I.marked) (hJ : J.marked) (hg : I.grownAlong B J)
    (hB : B.start = pt (I.driver * Complex.I)) (htip : B.finish ∈ I.strip)
    (hfree : ∀ k : ℤ, k ≠ 0 → B.finish ∉ (liftShift B k).trace) : J.separated := by
  obtain ⟨Φ, hc, hΦ, -, htipΦ, h1, h2⟩ := hg
  obtain ⟨z0, hz0, hz0e⟩ := htip
  have hv : value B.finish = z0 := by rw [← hz0e]; rfl
  rw [hv] at htipΦ
  have hfin : B.finish = pt z0 := hz0e.symm
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have hmark : J.force - J.driver ∈ Icc 0 fullTurn := hJ.2.2.2.2.2.2.1
  have hturn0 : fullTurn = 2 * π := rfl
  have hne : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := neBot_edge hmJ
  have hlift : ∀ j : ℤ, (liftShift B j).trace = atInfinity (deck j) '' B.trace := fun j =>
    IGBlueprint.Lib.N30_2Trace.trace_map _ (continuous_deck j)
  have hshift_mem : ∀ (j : ℤ) (z : ℂ), pt z ∈ B.trace → pt (z + (fullTurn : ℂ) * j * Complex.I) ∈ (liftShift B j).trace := by
    intro j z hz
    rw [hlift]
    exact ⟨pt z, hz, rfl⟩
  have hs1 : (liftShift B 1).start = pt ((I.driver + fullTurn : ℝ) * Complex.I) := by
    rw [liftShift, map_start _ (continuous_deck 1), hB]
    change pt (I.driver * Complex.I + (fullTurn : ℂ) * (1 : ℤ) * Complex.I) = _
    congr 1
    push_cast
    ring
  have arm1 : ∀ z : ℂ, z.re ≠ 0 → pt z ∈ (I.pieces B true).1.trace → pt z ∈ B.trace :=
    fun z hz h => arm_mem hB hz h
  have arm2 : ∀ z : ℂ, z.re ≠ 0 → pt z ∈ (I.pieces B true).2.trace → pt z ∈ (liftShift B 1).trace :=
    fun z hz h => arm_mem hs1 hz h
  have hz0re : z0.re ≠ 0 := (hz0.1).ne'
  have hnot1 : pt z0 ∉ (liftShift B 1).trace := hfin ▸ hfree 1 one_ne_zero
  by_contra hsep
  have hcases : J.force = J.driver ∨ J.force = J.driver + fullTurn := by
    by_contra h
    rw [not_or] at h
    exact hsep ⟨lt_of_le_of_ne hmark.1 (fun e => h.1 (by linarith)),
      lt_of_le_of_ne hmark.2 (fun e => h.2 (by linarith))⟩
  rcases hcases with hF | hF
  · obtain ⟨z, hz, ht⟩ := h2 J.driver ⟨hF.le, by rw [hturn0]; linarith [Real.pi_pos]⟩
    have := hne J.driver
    have e : z = z0 := tendsto_nhds_unique ht htipΦ
    rw [e] at hz
    exact hnot1 (arm2 z0 hz0re hz)
  · have hpos : (0 : ℝ) ≤ fullTurn := by rw [hturn0]; positivity
    obtain ⟨z1, hz1, ht1⟩ := h1 (J.driver + fullTurn) ⟨by linarith, hF.ge⟩
    obtain ⟨z2, hz2, ht2⟩ := h2 (J.driver + fullTurn) ⟨hF.le, le_rfl⟩
    have := hne (J.driver + fullTurn)
    have e12 : z2 = z1 := tendsto_nhds_unique ht2 ht1
    rw [e12] at hz2
    obtain ⟨k, hk⟩ := turn hI hJ hc hΦ
    have hmaps : Tendsto (fun w : ℂ => w - (2 * π : ℝ) * Complex.I)
        (𝓝[J.openStrip] (((J.driver + fullTurn : ℝ) : ℂ) * Complex.I))
        (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun w : ℂ => w - (2 * π : ℝ) * Complex.I) (𝓝 (((J.driver + fullTurn : ℝ) : ℂ) * Complex.I))
            (𝓝 (((J.driver + fullTurn : ℝ) : ℂ) * Complex.I - (2 * π : ℝ) * Complex.I)) :=
          (continuous_id.sub continuous_const).tendsto _
        have e : ((J.driver + fullTurn : ℝ) : ℂ) * Complex.I - (2 * π : ℝ) * Complex.I = (J.driver : ℂ) * Complex.I := by
          rw [hturn0]; push_cast; ring
        rw [e] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        change (w - (2 * π : ℝ) * Complex.I).re ∈ Ioo 0 J.modulus
        simpa [openStrip] using hw
    have ht3 : Tendsto Φ (𝓝[J.openStrip] (((J.driver + fullTurn : ℝ) : ℂ) * Complex.I))
        (𝓝 (z0 + (2 * π * k : ℝ) * Complex.I)) := by
      have h := (htipΦ.comp hmaps).add_const ((2 * π * k : ℝ) * Complex.I)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w - (2 * π : ℝ) * Complex.I ∈ J.openStrip := by
        change (w - (2 * π : ℝ) * Complex.I).re ∈ Ioo 0 J.modulus
        simpa [openStrip] using hw
      have := hk _ hw'
      rw [sub_add_cancel] at this
      exact this.symm
    have e3 : z1 = z0 + (2 * π * k : ℝ) * Complex.I := tendsto_nhds_unique ht1 ht3
    have hz1re : z1.re ≠ 0 := by
      rw [e3]
      simpa using hz0re
    have m1 := arm1 z1 hz1re hz1
    have m2 := arm2 z1 hz1re hz2
    by_cases hk0 : k = 0
    · have e : z1 = z0 := by rw [e3, hk0]; simp
      rw [e] at m2
      exact hnot1 m2
    · refine hfree (-k) (neg_ne_zero.2 hk0) ?_
      have h := hshift_mem (-k) z1 m1
      have e : z1 + (fullTurn : ℂ) * ((-k : ℤ) : ℂ) * Complex.I = z0 := by
        rw [e3, hturn0]
        push_cast
        ring
      rw [e] at h
      rw [hfin]
      exact h

/-- **The tip of the new cut is fresh.** -/
theorem fresh_of_free_tip {I J : AnnularCut} {B : Curve} (hI : I.marked) (hJ : J.marked) (hg : I.grownAlong B J)
    (htip : B.finish ∈ I.strip) : J.stub.finish ∉ I.fill := by
  obtain ⟨Φ, -, hΦ, -, htipΦ, -, -⟩ := hg
  obtain ⟨z0, hz0, hz0e⟩ := htip
  have hv : value B.finish = z0 := by rw [← hz0e]; rfl
  rw [hv] at htipΦ
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have : (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)).NeBot := neBot_edge hmJ J.driver
  have hextJ := hJ.2.2.2.2.1
  have hextI := hI.2.2.2.2.1
  have hstub : J.logPoint (J.driver * Complex.I) = J.stub.finish := hJ.2.2.2.2.2.1
  have hcont : ∀ m : ℝ, Continuous fun w : ℂ => pt (Complex.exp (w - m)) := fun m =>
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
  have hJlim : Tendsto J.logPoint (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 J.stub.finish) := by
    have hmaps : MapsTo (fun w : ℂ => pt (Complex.exp (w - J.modulus))) J.openStrip (pt '' ring J.modulus) :=
      fun w hw => ⟨_, exp_mem_ring hw, rfl⟩
    have hmem : pt (Complex.exp ((J.driver : ℂ) * Complex.I - J.modulus)) ∈ closure (pt '' ring J.modulus) :=
      mem_closure_of_tendsto (((hcont _).tendsto _).mono_left nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin hmaps)
    have h := (hextJ.2 _ hmem).mono_left (nhdsWithin_mono _ subset_closure)
    rw [← hstub]
    exact h.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((hcont _).tendsto _).mono_left nhdsWithin_le_nhds) (eventually_of_mem self_mem_nhdsWithin hmaps))
  have hIopen : IsOpen (pt '' ring I.modulus) := by
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzm : pt (Complex.exp (z0 - I.modulus)) ∈ pt '' ring I.modulus := ⟨_, exp_mem_ring hz0, rfl⟩
  have hIlim : Tendsto I.logPoint (𝓝 z0) (𝓝 (I.logPoint z0)) :=
    (hextI.1.2.2.2.1.continuousAt (hIopen.mem_nhds hzm)).tendsto.comp ((hcont _).tendsto _)
  have h2 : Tendsto J.logPoint (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (I.logPoint z0)) := by
    refine (hIlim.comp htipΦ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hΦ w hw).2
  have e : J.stub.finish = I.logPoint z0 := tendsto_nhds_unique hJlim h2
  have hreg : I.logPoint z0 ∈ I.region := hextI.1.2.2.1.mapsTo hzm
  rw [e]
  exact hreg.2

end IGBlueprint.QSep80

#print axioms IGBlueprint.QSep80.separated_of_free_tip
#print axioms IGBlueprint.QSep80.fresh_of_free_tip
