import IGBlueprint.S78AnnulusData
import InteractingSLE.Foundations.Harmonic.PoissonH
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N79_1RingUnique

/-! Node 78.1, the held mean: one fact about the extension of the edge angle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- The height made to take the values of the disk angle on the outer edge: `im w` plus the Poisson integral, in the
half plane `re w < modulus`, of the periodic part of the edge angle. It gains the same turns as `im (diskLift w)` and
has the same limits on the outer edge, but it stays at a bounded distance from `im w` everywhere. -/
def AnnularCut.edgeExt (I : AnnularCut) (w : ℂ) : ℝ :=
  w.im + ∫ u : ℝ, InteractingSLE.poissonKernelH (-Complex.I * (w - (I.modulus : ℂ))) u * (I.edgeAngle u - u)

namespace E3

theorem edgeExt_deck (I : AnnularCut) (hI : I.marked) (n : ℤ) (w : ℂ) (hw : w.re < I.modulus) :
    I.edgeExt (deck n w) = I.edgeExt w + fullTurn * n := by
  -- The local picture of the logarithm of the disk coordinate at the outer edge, its existence, and the
  -- basic facts about the disk coordinate on the strip.
  have EL := by open AnnularCut in exact @edge_local
  have SL := by open AnnularCut in exact @exists_strip_log
  have DL := by open AnnularCut in exact @diskLog_facts
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hfits := hI.2.2.2.2.2.2.2.2
  have hτ : 0 < fullTurn := by unfold fullTurn; positivity
  have hr : 0 < min I.modulus 1 := lt_min hM one_pos
  have hspec : DifferentiableOn ℂ I.diskLift I.openStrip ∧
      (∀ v ∈ I.openStrip, Complex.exp (I.diskLift v) = I.diskLog v) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (SL I hM (DL I hI).1 (fun v hv => ((DL I hI).2.1 v hv).2) hfits.1)
  -- A translation by one turn keeps the strip, and the disk coordinate does not see it.
  have shiftmem : ∀ v ∈ I.openStrip, v + (fullTurn : ℂ) * Complex.I ∈ I.openStrip := by
    intro v hv
    have e : (v + (fullTurn : ℂ) * Complex.I).re = v.re := by simp
    show (v + (fullTurn : ℂ) * Complex.I).re ∈ Ioo 0 I.modulus
    rw [e]; exact hv
  have hlog : ∀ v : ℂ, I.diskLog (v + (fullTurn : ℂ) * Complex.I) = I.diskLog v := by
    intro v
    have e : Complex.exp (v + (fullTurn : ℂ) * Complex.I - (I.modulus : ℂ)) =
        Complex.exp (v - (I.modulus : ℂ)) := by
      rw [show v + (fullTurn : ℂ) * Complex.I - (I.modulus : ℂ) = (v - (I.modulus : ℂ)) + 2 * π * Complex.I by
        unfold fullTurn; push_cast; ring]
      exact Complex.exp_periodic _
    unfold AnnularCut.diskLog AnnularCut.logPoint
    rw [e]
  -- Hence the logarithm gains a whole number of turns over one turn of the strip.
  have hint : ∀ v ∈ I.openStrip, ∃ m : ℤ,
      I.diskLift (v + (fullTurn : ℂ) * Complex.I) - I.diskLift v =
        (((m : ℝ) * fullTurn : ℝ) : ℂ) * Complex.I := by
    intro v hv
    have hne : I.diskLog v ≠ 0 := ((DL I hI).2.1 v hv).2
    have h1 : Complex.exp (I.diskLift (v + (fullTurn : ℂ) * Complex.I) - I.diskLift v) = 1 := by
      rw [Complex.exp_sub, hspec.2.1 _ (shiftmem v hv), hspec.2.1 v hv, hlog, div_self hne]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    exact ⟨m, by rw [hm]; unfold fullTurn; push_cast; ring⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ,
      F = fun v => (I.diskLift (v + (fullTurn : ℂ) * Complex.I) - I.diskLift v).im := ⟨_, rfl⟩
  have hFv : ∀ v, F v = (I.diskLift (v + (fullTurn : ℂ) * Complex.I) - I.diskLift v).im := fun v => by
    rw [hF]
  have hFm : ∀ v ∈ I.openStrip, ∃ m : ℤ, F v = m * fullTurn := by
    intro v hv
    obtain ⟨m, hm⟩ := hint v hv
    exact ⟨m, by rw [hFv, hm, Complex.mul_I_im, Complex.ofReal_re]⟩
  have hcont : ContinuousOn F I.openStrip := by
    have h1 : ContinuousOn I.diskLift I.openStrip := hspec.1.continuousOn
    have h2 : ContinuousOn (fun v => I.diskLift (v + (fullTurn : ℂ) * Complex.I)) I.openStrip :=
      h1.comp (continuous_id.add continuous_const).continuousOn (fun v hv => shiftmem v hv)
    rw [hF]
    exact Complex.continuous_im.comp_continuousOn (h2.sub h1)
  have hpc : IsPreconnected I.openStrip := by
    have e : I.openStrip = Complex.reLm ⁻¹' Ioo 0 I.modulus := rfl
    rw [e]
    exact ((convex_Ioo 0 I.modulus).linear_preimage Complex.reLm).isPreconnected
  -- The number of turns is the same everywhere on the connected strip.
  have key : ∀ a ∈ I.openStrip, ∀ b ∈ I.openStrip, ¬ F a < F b := by
    intro a ha b hb hlt
    obtain ⟨m1, h1⟩ := hFm a ha
    obtain ⟨m2, h2⟩ := hFm b hb
    have hlt' := hlt
    rw [h1, h2] at hlt'
    have hm : m1 < m2 := Int.cast_lt.1 (lt_of_mul_lt_mul_right hlt' hτ.le)
    have hm' : ((m1 : ℝ) + 1) ≤ m2 := by
      have := Int.add_one_le_iff.2 hm
      exact_mod_cast this
    obtain ⟨c, hc, hcv⟩ := hpc.intermediate_value ha hb hcont
      (show ((m1 : ℝ) + 1 / 2) * fullTurn ∈ Icc (F a) (F b) by
        rw [h1, h2]
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right hm' hτ.le])
    obtain ⟨m3, h3⟩ := hFm c hc
    have e : (m3 : ℝ) = m1 + 1 / 2 := mul_right_cancel₀ hτ.ne' (h3.symm.trans hcv)
    rcases le_or_gt m3 m1 with h | h
    · have : (m3 : ℝ) ≤ m1 := by exact_mod_cast h
      linarith
    · have := Int.add_one_le_iff.2 h
      have : (m1 : ℝ) + 1 ≤ m3 := by exact_mod_cast this
      linarith
  have hw0 : ((I.modulus / 2 : ℝ) : ℂ) ∈ I.openStrip := by
    show ((I.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 I.modulus
    rw [Complex.ofReal_re]; constructor <;> linarith
  obtain ⟨K, hK⟩ : ∃ K, K = F ((I.modulus / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hshift : ∀ v ∈ I.openStrip,
      I.diskLift (v + (fullTurn : ℂ) * Complex.I) - I.diskLift v = (K : ℂ) * Complex.I := by
    intro v hv
    have eq : F v = K := by
      rw [hK]; exact le_antisymm (not_lt.1 (key _ hw0 v hv)) (not_lt.1 (key v hv _ hw0))
    obtain ⟨m, hm⟩ := hint v hv
    have : F v = (m : ℝ) * fullTurn := by rw [hFv, hm, Complex.mul_I_im, Complex.ofReal_re]
    rw [hm, ← eq, this]
  -- Every point of the outer edge is a limit of points of the strip.
  have nb : ∀ y : ℝ, (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := by
    intro y
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have t : Tendsto (fun ε : ℝ => (I.modulus : ℂ) - ε + y * Complex.I) (𝓝[>] 0)
        (𝓝 ((I.modulus : ℂ) + y * Complex.I)) := by
      have : Tendsto (fun ε : ℝ => (I.modulus : ℂ) - ε + y * Complex.I) (𝓝 0)
          (𝓝 ((I.modulus : ℂ) - ((0 : ℝ) : ℂ) + y * Complex.I)) :=
        ((continuous_const.sub Complex.continuous_ofReal).add continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hM)] with ε
      (e0 : 0 < ε) (e1 : ε < I.modulus)
    have hre : ((I.modulus : ℂ) - ε + y * Complex.I).re = I.modulus - ε := by simp
    show ((I.modulus : ℂ) - ε + y * Complex.I).re ∈ Ioo 0 I.modulus
    rw [hre]; exact ⟨by linarith, by linarith⟩
  -- The logarithm has a limit at every point of the outer edge; the edge angle is its imaginary part.
  have tlim : ∀ y : ℝ, Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift)) := fun y =>
    tendsto_nhds_limUnder ((EL I hI y).2.1 y ⟨by linarith, by linarith⟩)
  have thdef : ∀ y : ℝ, I.edgeAngle y =
      (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift).im := fun y => rfl
  have th0 : I.edgeAngle 0 = 0 := by
    have := nb 0
    have e : (I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = I.modulus := by simp
    have t : Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) (𝓝 0) := by
      rw [e]; exact hspec.2.2
    rw [thdef 0, tendsto_nhds_unique (tlim 0) t, Complex.zero_im]
  -- The edge angle is continuous.
  have thcont : Continuous I.edgeAngle := by
    rw [continuous_iff_continuousAt]
    intro y0
    obtain ⟨-, -, g, hg, -, -, hgr, -⟩ := EL I hI y0
    have gc : ContinuousAt g (y0 : ℂ) := hg.continuousOn.continuousAt (Metric.ball_mem_nhds _ hr)
    have c1 : ContinuousAt (fun t : ℝ => (g t).re) y0 :=
      Complex.continuous_re.continuousAt.comp (gc.comp Complex.continuous_ofReal.continuousAt)
    refine c1.congr ?_
    filter_upwards [Ioo_mem_nhds (show y0 - min I.modulus 1 < y0 by linarith)
      (show y0 < y0 + min I.modulus 1 by linarith)] with t ht
    rw [hgr t ht, Complex.ofReal_re]
  -- One turn up the edge adds the same amount `K` to the edge angle.
  have hrel : ∀ y : ℝ, I.edgeAngle (y + fullTurn) = I.edgeAngle y + K := by
    intro y
    have := nb y
    have tshift : Tendsto (fun v => v + (fullTurn : ℂ) * Complex.I)
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + ((y + fullTurn : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun v hv => shiftmem v hv⟩
      have e : (I.modulus : ℂ) + ((y + fullTurn : ℝ) : ℂ) * Complex.I =
          (I.modulus : ℂ) + y * Complex.I + (fullTurn : ℂ) * Complex.I := by push_cast; ring
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have t1 := (tlim (y + fullTurn)).comp tshift
    have t2 : Tendsto (fun v => I.diskLift v + (K : ℂ) * Complex.I)
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + ((y + fullTurn : ℝ) : ℂ) * Complex.I))
          I.diskLift)) := by
      refine t1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have := hshift v hv
      show I.diskLift (v + (fullTurn : ℂ) * Complex.I) = I.diskLift v + (K : ℂ) * Complex.I
      linear_combination this
    have u := tendsto_nhds_unique t2 ((tlim y).add_const ((K : ℂ) * Complex.I))
    rw [thdef (y + fullTurn), thdef y, u, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
  -- Inside one turn of the edge the disk angle is never a whole turn.
  have NH : ∀ y ∈ Ioo 0 fullTurn, I.edgeAngle y ≠ 0 ∧ I.edgeAngle y ≠ fullTurn := by
    intro y hy
    obtain ⟨a, ha, hlim⟩ := hfits.2.2 y hy
    have := nb y
    have t1 := (Complex.continuous_exp.tendsto _).comp (tlim y)
    have t2 : Tendsto (Complex.exp ∘ I.diskLift) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (cis a)) :=
      hlim.congr' (eventually_mem_nhdsWithin.mono fun v hv => (hspec.2.1 v hv).symm)
    rw [thdef y]
    generalize limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift = L at t1 ⊢
    have e := tendsto_nhds_unique t1 t2
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    have c1 : (cis a).re = Real.cos a := by unfold cis; exact Complex.exp_ofReal_mul_I_re a
    have c2 : (cis a).im = Real.sin a := by unfold cis; exact Complex.exp_ofReal_mul_I_im a
    rw [Complex.exp_re, c1] at hre
    rw [Complex.exp_im, c2] at him
    have ha2 : a < 2 * π := ha.2
    have bad : ¬ (Real.sin L.im = 0 ∧ Real.cos L.im = 1) := by
      rintro ⟨s0, c0⟩
      rw [s0, mul_zero] at him
      rw [c0, mul_one] at hre
      have hcpos : 0 < Real.cos a := by rw [← hre]; exact Real.exp_pos _
      rcases lt_trichotomy a π with h | h | h
      · exact (Real.sin_pos_of_pos_of_lt_pi ha.1 h).ne' him.symm
      · rw [h, Real.cos_pi] at hcpos; linarith
      · have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h) (by linarith : a - π < π)
        rw [Real.sin_sub_pi] at this; linarith
    refine ⟨fun h0 => bad ?_, fun h1 => bad ?_⟩
    · rw [h0]; simp
    · rw [h1]; unfold fullTurn; simp
  -- The edge angle increases near height 0 and near height one turn.
  obtain ⟨δ, hδ0, hδr, hδτ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < min I.modulus 1 ∧ δ < fullTurn :=
    ⟨min (min I.modulus 1) fullTurn / 2, half_pos (lt_min hr hτ),
      by linarith [min_le_left (min I.modulus 1) fullTurn, lt_min hr hτ],
      by linarith [min_le_right (min I.modulus 1) fullTurn, lt_min hr hτ]⟩
  have hθτ : I.edgeAngle fullTurn = K := by
    have := hrel 0
    rw [zero_add, th0, zero_add] at this
    exact this
  obtain ⟨m, hm⟩ := hFm _ hw0
  rw [← hK] at hm
  have pos : 0 < I.edgeAngle fullTurn := by
    by_contra hneg'
    have hneg := not_lt.1 hneg'
    have s1 : I.edgeAngle 0 < I.edgeAngle δ :=
      (EL I hI 0).1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hδ0
    have s2 : I.edgeAngle (fullTurn - δ) < I.edgeAngle fullTurn :=
      (EL I hI fullTurn).1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [th0] at s1
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (a := δ) (b := fullTurn - δ) thcont.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨by linarith, s1.le⟩))
    have hz' : z ∈ Ioo 0 fullTurn := by
      rcases Set.mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    exact (NH z hz').1 hz0
  -- So the gain over one turn is exactly one turn.
  have hK1 : K = fullTurn := by
    have hmpos : (0 : ℝ) < m := by
      by_contra h'
      have h := not_lt.1 h'
      nlinarith [hθτ, hm, pos, hτ]
    have hm1 : (1 : ℝ) ≤ m := by
      have h0 : (0 : ℤ) < m := Int.cast_pos.1 hmpos
      have : (1 : ℤ) ≤ m := by omega
      exact_mod_cast this
    have hge : fullTurn ≤ I.edgeAngle fullTurn := by
      rw [hθτ, hm]; exact le_mul_of_one_le_left hτ.le hm1
    obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc hτ.le thcont.continuousOn
      (show fullTurn ∈ Icc (I.edgeAngle 0) (I.edgeAngle fullTurn) from ⟨by rw [th0]; exact hτ.le, hge⟩)
    rcases eq_or_lt_of_le hz.2 with h | h
    · rw [← hθτ]; rw [h] at hzv; exact hzv
    · have hz0 : z ≠ 0 := by
        rintro rfl
        rw [th0] at hzv
        linarith
      exact absurd hzv (NH z ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), h⟩).2
  -- The periodic part of the edge angle.
  have hP : Function.Periodic (fun u : ℝ => I.edgeAngle u - u) fullTurn := by
    intro u
    show I.edgeAngle (u + fullTurn) - (u + fullTurn) = I.edgeAngle u - u
    rw [hrel, hK1]; ring
  -- The Poisson kernel of the half plane commutes with real translations.
  have hk : ∀ (z : ℂ) (a u : ℝ), InteractingSLE.poissonKernelH (z + (a : ℂ)) u =
      InteractingSLE.poissonKernelH z (u - a) := by
    intro z a u
    unfold InteractingSLE.poissonKernelH
    rw [show z + (a : ℂ) - (u : ℂ) = z - ((u - a : ℝ) : ℂ) by push_cast; ring, Complex.add_im,
      Complex.ofReal_im, add_zero]
  have hz : -Complex.I * (w + (fullTurn : ℂ) * (n : ℂ) * Complex.I - (I.modulus : ℂ)) =
      -Complex.I * (w - (I.modulus : ℂ)) + (((n : ℝ) * fullTurn : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(fullTurn : ℂ) * (n : ℂ)) * Complex.I_sq
  have hInt : (∫ u : ℝ, InteractingSLE.poissonKernelH
        (-Complex.I * (w + (fullTurn : ℂ) * (n : ℂ) * Complex.I - (I.modulus : ℂ))) u * (I.edgeAngle u - u)) =
      ∫ u : ℝ, InteractingSLE.poissonKernelH (-Complex.I * (w - (I.modulus : ℂ))) u * (I.edgeAngle u - u) := by
    rw [hz]
    simp only [hk]
    rw [← integral_add_right_eq_self (fun u : ℝ => InteractingSLE.poissonKernelH
      (-Complex.I * (w - (I.modulus : ℂ))) (u - (n : ℝ) * fullTurn) * (I.edgeAngle u - u)) ((n : ℝ) * fullTurn)]
    congr 1
    ext u
    rw [add_sub_cancel_right]
    congr 1
    exact hP.int_mul n u
  have himw : (w + (fullTurn : ℂ) * (n : ℂ) * Complex.I).im = w.im + fullTurn * n := by simp
  unfold AnnularCut.edgeExt deck
  rw [himw, hInt]
  ring

/-- A point lies in the open strip exactly when its real part lies between zero and the modulus. -/
theorem ee_mem_strip (I : AnnularCut) (w : ℂ) : w ∈ I.openStrip ↔ 0 < w.re ∧ w.re < I.modulus := Iff.rfl

/-- The edge angle is continuous: near every height it is the boundary value of a holomorphic function. -/
theorem ee_continuous (I : AnnularCut) (hI : I.marked) : Continuous I.edgeAngle := by
  have hr : 0 < min I.modulus 1 := lt_min hI.2.2.2.1 one_pos
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨-, -, g, hg, -, -, hgr, -⟩ := AnnularCut.edge_local I hI t
  have gc : ContinuousAt g (t : ℂ) := hg.continuousOn.continuousAt (Metric.ball_mem_nhds _ hr)
  have h1 : ContinuousAt (fun s : ℝ => (g (s : ℂ)).re) t :=
    Complex.continuous_re.continuousAt.comp (gc.comp Complex.continuous_ofReal.continuousAt)
  refine h1.congr ?_
  filter_upwards [Ioo_mem_nhds (show t - min I.modulus 1 < t by linarith)
    (show t < t + min I.modulus 1 by linarith)] with s hs
  rw [hgr s hs]
  simp

/-- The defining properties of the lift of the disk coordinate. -/
theorem ee_lift_spec (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ I.diskLift I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  have hfits := hI.2.2.2.2.2.2.2.2
  exact Classical.epsilon_spec (AnnularCut.exists_strip_log I hI.2.2.2.1 (AnnularCut.diskLog_facts I hI).1
    (fun w hw => ((AnnularCut.diskLog_facts I hI).2.1 w hw).2) hfits.1)

/-- The disk coordinate does not change when the height moves by one full turn. -/
theorem ee_log_shift (I : AnnularCut) (w : ℂ) : I.diskLog (w + 2 * π * Complex.I) = I.diskLog w := by
  have h : Complex.exp (w + 2 * π * Complex.I - (I.modulus : ℂ)) = Complex.exp (w - (I.modulus : ℂ)) := by
    rw [show w + 2 * π * Complex.I - (I.modulus : ℂ) = (w - I.modulus) + 2 * π * Complex.I by ring]
    exact Complex.exp_periodic _
  simp only [AnnularCut.diskLog, AnnularCut.logPoint, h]

/-- Points that approach the outer edge horizontally stay in the strip for small distances. -/
theorem ee_ev_strip (I : AnnularCut) (hm : 0 < I.modulus) (t : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (I.modulus : ℂ) + Complex.I * ((t : ℂ) + (ε : ℂ) * Complex.I) ∈ I.openStrip := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hm)] with ε (e0 : 0 < ε) (e1 : ε < I.modulus)
  have re : ((I.modulus : ℂ) + Complex.I * ((t : ℂ) + ε * Complex.I)).re = I.modulus - ε := by
    simp [Complex.mul_re] <;> ring
  rw [ee_mem_strip, re]
  constructor <;> linarith

/-- Along the horizontal approach to the outer edge at height `t`, the lift tends to `i` times the edge angle. -/
theorem ee_limit (I : AnnularCut) (hI : I.marked) (t : ℝ) :
    Tendsto (fun ε : ℝ => I.diskLift ((I.modulus : ℂ) + Complex.I * ((t : ℂ) + ε * Complex.I))) (𝓝[>] 0)
      (𝓝 (Complex.I * (I.edgeAngle t : ℂ))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨-, -, g, hg, -, hgz, hgr, -⟩ := AnnularCut.edge_local I hI t
  have rp : 0 < min I.modulus 1 := lt_min hm one_pos
  set z : ℝ → ℂ := fun ε => (t : ℂ) + ε * Complex.I with hz
  have zc : Continuous z := by fun_prop
  have z0 : z 0 = t := by simp [hz]
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ Metric.ball (t : ℂ) (min I.modulus 1) ∧ 0 < (z ε).im := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds rp)] with ε (e0 : 0 < ε)
      (e1 : ε < min I.modulus 1)
    refine ⟨?_, by simpa [hz] using e0⟩
    rw [Metric.mem_ball, dist_eq_norm, hz]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos e0]
    exact e1
  have gc : ContinuousAt g (t : ℂ) := hg.continuousOn.continuousAt (Metric.ball_mem_nhds _ rp)
  have gy : g (t : ℂ) = (I.edgeAngle t : ℂ) := hgr t ⟨by linarith, by linarith⟩
  have c : Tendsto z (𝓝[>] 0) (𝓝 (t : ℂ)) := z0 ▸ (zc.tendsto 0).mono_left nhdsWithin_le_nhds
  have tt : Tendsto (fun ε => Complex.I * g (z ε)) (𝓝[>] 0) (𝓝 (Complex.I * (I.edgeAngle t : ℂ))) := by
    rw [← gy]
    exact (gc.tendsto.comp c).const_mul _
  refine tt.congr' (ev.mono fun ε h => ?_)
  exact (hgz _ h.1 h.2).1.symm

/-- Moving the height by one full turn adds a fixed integer multiple of `2πi` to the lift. -/
theorem ee_lift_shift (I : AnnularCut) (hI : I.marked) :
    ∃ n : ℤ, ∀ w ∈ I.openStrip,
      I.diskLift (w + 2 * π * Complex.I) = I.diskLift w + n * (2 * π * Complex.I) := by
  obtain ⟨hd, hexp, -⟩ := ee_lift_spec I hI
  have hne : ∀ w ∈ I.openStrip, I.diskLog w ≠ 0 := fun w hw => ((AnnularCut.diskLog_facts I hI).2.1 w hw).2
  have hS : IsOpen I.openStrip :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hconv : Convex ℝ I.openStrip := by
    have e : I.openStrip = {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < I.modulus} := by
      ext w
      exact ee_mem_strip I w
    rw [e]
    exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
  have hsh : ∀ w ∈ I.openStrip, w + 2 * π * Complex.I ∈ I.openStrip := by
    intro w hw
    rw [ee_mem_strip] at hw ⊢
    simpa using hw
  set h : ℂ → ℂ := fun w => I.diskLift (w + 2 * π * Complex.I) - I.diskLift w with hh
  have hdiff : DifferentiableOn ℂ h I.openStrip := by
    refine DifferentiableOn.sub ?_ hd
    exact hd.comp (differentiableOn_id.add_const _) hsh
  have hexp1 : ∀ w ∈ I.openStrip, Complex.exp (h w) = 1 := by
    intro w hw
    simp only [hh]
    rw [Complex.exp_sub, hexp _ (hsh w hw), hexp w hw, ee_log_shift, div_self (hne w hw)]
  have hder : I.openStrip.EqOn (deriv h) 0 := by
    intro w hw
    have hda : DifferentiableAt ℂ h w := (hdiff w hw).differentiableAt (hS.mem_nhds hw)
    have e1 := hda.hasDerivAt.cexp
    have e2 : HasDerivAt (fun v => Complex.exp (h v)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hS.mem_nhds hw) fun v hv => hexp1 v hv)
    have := e1.unique e2
    simpa [Complex.exp_ne_zero] using this
  obtain ⟨a, ha⟩ := hS.exists_is_const_of_deriv_eq_zero hconv.isPreconnected hdiff hder
  have hmid : ((I.modulus / 2 : ℝ) : ℂ) ∈ I.openStrip := by
    have hm : 0 < I.modulus := hI.2.2.2.1
    rw [ee_mem_strip, Complex.ofReal_re]
    constructor <;> linarith
  have h1 : Complex.exp a = 1 := by
    rw [← ha _ hmid]
    exact hexp1 _ hmid
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, fun w hw => ?_⟩
  have := ha w hw
  simp only [hh] at this
  rw [hn] at this
  linear_combination this

/-- Moving the height by one full turn adds a fixed integer number of turns to the edge angle. -/
theorem ee_shift (I : AnnularCut) (hI : I.marked) :
    ∃ n : ℤ, ∀ t : ℝ, I.edgeAngle (t + 2 * π) = I.edgeAngle t + 2 * π * n := by
  obtain ⟨n, hn⟩ := ee_lift_shift I hI
  refine ⟨n, fun t => ?_⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hev := ee_ev_strip I hm t
  have l3 := (ee_limit I hI t).add_const (n * (2 * π * Complex.I))
  have l4 : Tendsto (fun ε : ℝ => I.diskLift ((I.modulus : ℂ) + Complex.I * ((t : ℂ) + ε * Complex.I)) +
      n * (2 * π * Complex.I)) (𝓝[>] 0) (𝓝 (Complex.I * (I.edgeAngle (t + 2 * π) : ℂ))) := by
    refine (ee_limit I hI (t + 2 * π)).congr' (hev.mono fun ε hε => ?_)
    show I.diskLift _ = I.diskLift _ + _
    rw [← hn _ hε]
    congr 1
    push_cast
    ring
  have h1 := tendsto_nhds_unique l4 l3
  have h2 := congrArg Complex.im h1
  simp [Complex.mul_im, Complex.mul_re] at h2
  linear_combination h2

/-- The edge angle at height zero is zero, since the lift tends to zero there. -/
theorem ee_zero (I : AnnularCut) (hI : I.marked) : I.edgeAngle 0 = 0 := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨-, -, h0⟩ := ee_lift_spec I hI
  have hw : Tendsto (fun ε : ℝ => (I.modulus : ℂ) + Complex.I * (((0 : ℝ) : ℂ) + ε * Complex.I)) (𝓝[>] 0)
      (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ee_ev_strip I hm 0⟩
    have hc : Continuous (fun ε : ℝ => (I.modulus : ℂ) + Complex.I * (((0 : ℝ) : ℂ) + ε * Complex.I)) := by
      fun_prop
    convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 2
    simp
  have := tendsto_nhds_unique (ee_limit I hI 0) (h0.comp hw)
  simpa using this

/-- Strictly inside the first period of heights, the edge angle is never a whole number of turns. -/
theorem ee_not_turn (I : AnnularCut) (hI : I.marked) {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) (k : ℤ) :
    I.edgeAngle y ≠ 2 * π * k := by
  intro hk
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨-, hexp, -⟩ := ee_lift_spec I hI
  have hfits := hI.2.2.2.2.2.2.2.2
  obtain ⟨a, ha, hlim⟩ := hfits.2.2 y hy
  have hw : Tendsto (fun ε : ℝ => (I.modulus : ℂ) + Complex.I * ((y : ℂ) + ε * Complex.I)) (𝓝[>] 0)
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ee_ev_strip I hm y⟩
    have hc : Continuous (fun ε : ℝ => (I.modulus : ℂ) + Complex.I * ((y : ℂ) + ε * Complex.I)) := by
      fun_prop
    convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 2
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    ring
  have l1 : Tendsto (fun ε : ℝ => I.diskLog ((I.modulus : ℂ) + Complex.I * ((y : ℂ) + ε * Complex.I))) (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * (I.edgeAngle y : ℂ)))) :=
    ((Complex.continuous_exp.tendsto _).comp (ee_limit I hI y)).congr'
      ((ee_ev_strip I hm y).mono fun ε hε => hexp _ hε)
  have l2 := tendsto_nhds_unique l1 (hlim.comp hw)
  rw [hk] at l2
  have e1 : Complex.exp (Complex.I * ((2 * π * k : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  rw [e1] at l2
  have e2 : Complex.exp ((a : ℂ) * Complex.I) = 1 := l2.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e2
  have h3 : a = 2 * π * n := by
    have := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at this
    linear_combination this
  have hπ := Real.pi_pos
  obtain ⟨ha1, ha2⟩ := ha
  have ha2' : a < 2 * π := ha2
  rw [h3] at ha1 ha2'
  have n1 : (0 : ℝ) < n := by nlinarith
  have n2 : (n : ℝ) < 1 := by nlinarith
  have b1 : (0 : ℤ) < n := by exact_mod_cast n1
  have b2 : n < 1 := by exact_mod_cast n2
  omega

/-- If the edge angle passes a whole number of turns between two heights of the first period, we reach a
contradiction. -/
theorem ee_ivt (I : AnnularCut) (hI : I.marked) {a b : ℝ} (ha : a ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π))
    (k : ℤ) (h1 : I.edgeAngle a ≤ 2 * π * k) (h2 : 2 * π * k ≤ I.edgeAngle b) : False := by
  have hc := ee_continuous I hI
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_uIcc hc.continuousOn
    (show (2 * π * k : ℝ) ∈ uIcc (I.edgeAngle a) (I.edgeAngle b) from mem_uIcc.2 (Or.inl ⟨h1, h2⟩))
  have hcI : c ∈ Ioo 0 (2 * π) := by
    rcases mem_uIcc.1 hc1 with h | h
    · exact ⟨by linarith [ha.1], by linarith [hb.2]⟩
    · exact ⟨by linarith [hb.1], by linarith [ha.2]⟩
  exact ee_not_turn I hI hcI k hc2

/-- The edge angle gains exactly one full turn over one full turn of heights. -/
theorem ee_turn (I : AnnularCut) (hI : I.marked) (t : ℝ) : I.edgeAngle (t + 2 * π) = I.edgeAngle t + 2 * π := by
  obtain ⟨n, hn⟩ := ee_shift I hI
  suffices hn1 : n = 1 by
    rw [hn t, hn1]
    simp
  have hπ := Real.pi_pos
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hc := ee_continuous I hI
  have h0 := ee_zero I hI
  have rp : 0 < min I.modulus 1 := lt_min hm one_pos
  obtain ⟨mono0, -⟩ := AnnularCut.edge_local I hI 0
  obtain ⟨mono1, -⟩ := AnnularCut.edge_local I hI (2 * π)
  set r' := min (min I.modulus 1 / 2) π with hr'
  have r'p : 0 < r' := lt_min (by linarith) hπ
  have r'r : r' < min I.modulus 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have r'π : r' ≤ π := min_le_right _ _
  have hpos : 0 < I.edgeAngle r' := by
    have m0 : (0 : ℝ) ∈ Ioo (0 - min I.modulus 1) (0 + min I.modulus 1) := ⟨by linarith, by linarith⟩
    have mr : r' ∈ Ioo (0 - min I.modulus 1) (0 + min I.modulus 1) := ⟨by linarith, by linarith⟩
    have := mono0 m0 mr r'p
    rwa [h0] at this
  have hr'I : r' ∈ Ioo 0 (2 * π) := ⟨r'p, by linarith⟩
  have posI : ∀ y ∈ Ioo 0 (2 * π), 0 < I.edgeAngle y := by
    intro y hy
    by_contra hneg
    replace hneg := not_lt.1 hneg
    exact ee_ivt I hI hy hr'I 0 (by simpa using hneg) (by simpa using hpos.le)
  have ltI : ∀ y ∈ Ioo 0 (2 * π), I.edgeAngle y < 2 * π := by
    intro y hy
    by_contra hge
    replace hge := not_lt.1 hge
    have ht := hc.tendsto 0
    rw [h0] at ht
    have ev1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), I.edgeAngle x < 2 * π :=
      nhdsWithin_le_nhds (ht (Iio_mem_nhds (by linarith)))
    have ev2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < y := nhdsWithin_le_nhds (Iio_mem_nhds hy.1)
    have ev3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨s, hs1, hs2, hs3⟩ := (ev1.and (ev2.and ev3)).exists
    exact ee_ivt I hI ⟨hs3, by linarith [hy.2]⟩ hy 1 (by simpa using hs1.le) (by simpa using hge)
  have h2 : I.edgeAngle (2 * π) = 2 * π * n := by
    have := hn 0
    rw [zero_add, h0, zero_add] at this
    exact this
  have le1 : I.edgeAngle (2 * π) ≤ 2 * π := by
    have hl : Tendsto I.edgeAngle (𝓝[<] (2 * π)) (𝓝 (I.edgeAngle (2 * π))) :=
      (hc.tendsto _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 2 * π by linarith))]
      with x hx1 hx2
    exact (ltI x ⟨hx2, hx1⟩).le
  have gt0 : 0 < I.edgeAngle (2 * π) := by
    have m1 : 2 * π - r' ∈ Ioo (2 * π - min I.modulus 1) (2 * π + min I.modulus 1) := ⟨by linarith, by linarith⟩
    have m2 : 2 * π ∈ Ioo (2 * π - min I.modulus 1) (2 * π + min I.modulus 1) := ⟨by linarith, by linarith⟩
    have h3 := mono1 m1 m2 (by linarith)
    have h4 := posI (2 * π - r') ⟨by linarith, by linarith⟩
    linarith
  rw [h2] at le1 gt0
  have a1 : (0 : ℝ) < n := by nlinarith
  have a2 : (n : ℝ) ≤ 1 := by nlinarith
  have b1 : (0 : ℤ) < n := by exact_mod_cast a1
  have b2 : n ≤ 1 := by exact_mod_cast a2
  omega

/-- The periodic part of the edge angle is bounded. -/
theorem ee_bound (I : AnnularCut) (hI : I.marked) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |I.edgeAngle u - u| ≤ M := by
  have hp : Function.Periodic (fun u => I.edgeAngle u - u) (2 * π) := fun u => by
    show I.edgeAngle (u + 2 * π) - (u + 2 * π) = I.edgeAngle u - u
    rw [ee_turn I hI u]
    ring
  have hb := hp.isBounded_of_continuous (by positivity) ((ee_continuous I hI).sub continuous_id)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  have := hC _ ⟨u, rfl⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem edgeExt_harmonic (I : AnnularCut) (hI : I.marked) :
    Harmonic {w : ℂ | w.re < I.modulus} I.edgeExt ∧
      ∃ C : ℝ, ∀ w : ℂ, w.re < I.modulus → |I.edgeExt w - w.im| ≤ C := by
  obtain ⟨M, -, hM⟩ := ee_bound I hI
  have hc : Continuous fun u : ℝ => I.edgeAngle u - u := (ee_continuous I hI).sub continuous_id
  have hL : MemLp (fun u : ℝ => I.edgeAngle u - u) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hc.aestronglyMeasurable M (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  set φ := hL.toLp with hφ
  have key : ∀ w : ℂ, I.edgeExt w =
      w.im + InteractingSLE.poissonIntegralH φ (-Complex.I * (w - (I.modulus : ℂ))) := by
    intro w
    unfold AnnularCut.edgeExt InteractingSLE.poissonIntegralH
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hL.coeFn_toLp] with x hx
    rw [hx]
  have hmaps : ∀ w : ℂ, w.re < I.modulus → -Complex.I * (w - (I.modulus : ℂ)) ∈ QuantumZipper.H := by
    intro w hw
    show 0 < (-Complex.I * (w - (I.modulus : ℂ))).im
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  refine ⟨fun w hw => ?_, ⟨‖φ‖, fun w hw => ?_⟩⟩
  · have hfun : I.edgeExt = (fun v : ℂ => (id v).im) +
        (InteractingSLE.poissonIntegralH φ) ∘ (fun v : ℂ => -Complex.I * (v - (I.modulus : ℂ))) := by
      funext v
      rw [key v]
      rfl
    rw [hfun]
    refine ((analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) w).harmonicAt_im).add ?_
    refine IGBlueprint.Lib.N4_1.harmonicAt_comp
      (InteractingSLE.harmonicOnNhd_poissonIntegralH φ _ (hmaps w hw)) ?_
    fun_prop
  · rw [key w, add_sub_cancel_left]
    exact InteractingSLE.abs_poissonIntegralH_le φ (hmaps w hw)

namespace Piece

/-! ### The Poisson integral of the upper half plane -/

/-- The half-plane Poisson kernel in real coordinates. -/
theorem kernel_eq (z : ℂ) (u : ℝ) :
    InteractingSLE.poissonKernelH z u = z.im / (π * ((u - z.re) ^ 2 + z.im ^ 2)) := by
  unfold InteractingSLE.poissonKernelH
  rw [InteractingSLE.PoissonH.norm_sub_ofReal_sq]

/-- The Poisson integral at `z` is the integral of the kernel at `i` against the data moved to the scale of `z`. -/
theorem integral_rescale (f : ℝ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ∫ u, InteractingSLE.poissonKernelH z u * f u =
      ∫ v, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v) := by
  have h1 : ∫ u, InteractingSLE.poissonKernelH z u * f u =
      ∫ u, InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u) :=
    (integral_add_left_eq_self (μ := volume) (fun u => InteractingSLE.poissonKernelH z u * f u) z.re).symm
  have h2 : ∫ v, InteractingSLE.poissonKernelH z (z.re + z.im * v) * f (z.re + z.im * v) =
      z.im⁻¹ * ∫ u, InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u) := by
    have := Measure.integral_comp_mul_left
      (fun u => InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u)) z.im
    rw [abs_of_pos (inv_pos.2 hz), smul_eq_mul] at this
    exact this
  have h3 : ∀ v : ℝ, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v) =
      z.im * (InteractingSLE.poissonKernelH z (z.re + z.im * v) * f (z.re + z.im * v)) := by
    intro v
    rw [kernel_eq, kernel_eq, Complex.I_re, Complex.I_im]
    have hD : π * ((z.re + z.im * v - z.re) ^ 2 + z.im ^ 2) = z.im ^ 2 * (π * ((v - 0) ^ 2 + 1 ^ 2)) := by
      ring
    have hs : z.im ≠ 0 := hz.ne'
    have hD1 : π * ((v - 0) ^ 2 + 1 ^ 2) ≠ 0 := by positivity
    have key : ∀ F : ℝ, z.im * (z.im / (z.im ^ 2 * (π * ((v - 0) ^ 2 + 1 ^ 2))) * F) =
        1 / (π * ((v - 0) ^ 2 + 1 ^ 2)) * F := by
      intro F
      field_simp
    rw [hD, key]
  calc ∫ u, InteractingSLE.poissonKernelH z u * f u
      = ∫ u, InteractingSLE.poissonKernelH z (z.re + u) * f (z.re + u) := h1
    _ = z.im * ∫ v, InteractingSLE.poissonKernelH z (z.re + z.im * v) * f (z.re + z.im * v) := by
        rw [h2, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
    _ = ∫ v, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun v => (h3 v).symm)

/-- The Poisson integral of a bounded measurable function tends to its value at every boundary point where the
function is continuous. -/
theorem poisson_limit {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ u, |f u| ≤ M) {x : ℝ}
    (hx : ContinuousAt f x) :
    Tendsto (fun z : ℂ => ∫ u, InteractingSLE.poissonKernelH z u * f u)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (f x)) := by
  have hIH : Complex.I ∈ QuantumZipper.H := by show (0 : ℝ) < Complex.I.im; simp
  have hPnn : ∀ v, 0 ≤ InteractingSLE.poissonKernelH Complex.I v := fun v => by
    rw [kernel_eq, Complex.I_re, Complex.I_im]; positivity
  have hPform : InteractingSLE.poissonKernelH Complex.I = fun v : ℝ => 1 / (π * ((v - 0) ^ 2 + 1 ^ 2)) := by
    funext v; rw [kernel_eq, Complex.I_re, Complex.I_im]
  have hPc : Continuous (InteractingSLE.poissonKernelH Complex.I) := by
    rw [hPform]; exact continuous_const.div (by fun_prop) (fun v => by positivity)
  have hlim : Tendsto (fun z : ℂ => ∫ v, InteractingSLE.poissonKernelH Complex.I v * f (z.re + z.im * v))
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (∫ v, InteractingSLE.poissonKernelH Complex.I v * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => InteractingSLE.poissonKernelH Complex.I v * M) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z =>
        (hPc.measurable.mul (hf.comp (by fun_prop : Measurable fun v : ℝ => z.re + z.im * v))).aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPnn v)]
        exact mul_le_mul_of_nonneg_left (hb _) (hPnn v)
    · exact (InteractingSLE.integrable_poissonKernelH hIH).mul_const M
    · refine Eventually.of_forall fun v => ?_
      have hc0 : Tendsto (fun z : ℂ => z.re + z.im * v) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ).re + (x : ℂ).im * v)) :=
        (Complex.continuous_re.add (Complex.continuous_im.mul continuous_const)).tendsto _
      rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hc0
      exact (hx.tendsto.comp (hc0.mono_left nhdsWithin_le_nhds)).const_mul _
  have hval : ∫ v, InteractingSLE.poissonKernelH Complex.I v * f x = f x := by
    rw [integral_mul_const, InteractingSLE.integral_poissonKernelH hIH, one_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (integral_rescale f hz).symm

/-! ### The disk lift at the outer edge -/

/-- The defining properties of the chosen logarithm `diskLift` of the disk coordinate. -/
theorem lift_spec (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ I.diskLift I.openStrip ∧ (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
  Classical.epsilon_spec (AnnularCut.exists_strip_log I hI.2.2.2.1 (AnnularCut.diskLog_facts I hI).1
    (fun w hw => ((AnnularCut.diskLog_facts I hI).2.1 w hw).2) hI.2.2.2.2.2.2.2.2.1)

/-- Every point of the outer edge is a limit of points of the open strip. -/
theorem strip_neBot (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have ec : Continuous fun ε : ℝ => (I.modulus : ℂ) + y * Complex.I - ε := by fun_prop
  have el : Tendsto (fun ε : ℝ => (I.modulus : ℂ) + y * Complex.I - ε) (𝓝[>] 0)
      (𝓝 ((I.modulus : ℂ) + y * Complex.I)) := by
    have := (ec.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto el ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hm)] with ε h0 h1
  show ((I.modulus : ℂ) + y * Complex.I - ε).re ∈ Ioo 0 I.modulus
  have h0' : 0 < ε := h0
  have h1' : ε < I.modulus := h1
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact ⟨by linarith, by linarith⟩

/-- At every height of the outer edge the disk lift tends to `i` times the edge angle. -/
theorem lift_tendsto (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 (Complex.I * (I.edgeAngle y : ℂ))) := by
  obtain ⟨-, -, g, hg, -, hgz, hgr, -⟩ := AnnularCut.edge_local I hI y
  have hm : 0 < I.modulus := hI.2.2.2.1
  set r := min I.modulus 1 with hr
  have rp : 0 < r := lt_min hm one_pos
  have φc : Continuous fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)) := by fun_prop
  have φp : -Complex.I * (((I.modulus : ℂ) + y * Complex.I) - (I.modulus : ℂ)) = y := by
    rw [add_sub_cancel_left]; linear_combination (-(y : ℂ)) * Complex.I_sq
  have key : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I),
      I.diskLift w = Complex.I * g (-Complex.I * (w - (I.modulus : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ rp)] with w hw hb
    have hb' : -Complex.I * (w - (I.modulus : ℂ)) ∈ Metric.ball (y : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have e : -Complex.I * (w - (I.modulus : ℂ)) - (y : ℂ) =
          -Complex.I * (w - ((I.modulus : ℂ) + y * Complex.I)) := by
        linear_combination (-(y : ℂ)) * Complex.I_sq
      rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul, ← dist_eq_norm]
      exact hb
    have him : 0 < (-Complex.I * (w - (I.modulus : ℂ))).im := by
      have h' : w.re < I.modulus := hw.2
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add]
      linarith
    have hw' : (I.modulus : ℂ) + Complex.I * (-Complex.I * (w - (I.modulus : ℂ))) = w := by
      linear_combination (-(w - (I.modulus : ℂ))) * Complex.I_sq
    have := (hgz _ hb' him).1
    rw [hw'] at this
    exact this
  have gc : ContinuousAt g (y : ℂ) := hg.continuousOn.continuousAt (Metric.ball_mem_nhds _ rp)
  have hφt : Tendsto (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (y : ℂ)) := by
    have := (φc.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left
      (nhdsWithin_le_nhds (s := I.openStrip))
    rwa [φp] at this
  have t : Tendsto (fun w : ℂ => Complex.I * g (-Complex.I * (w - (I.modulus : ℂ))))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (Complex.I * (I.edgeAngle y : ℂ))) := by
    rw [← hgr y ⟨by linarith, by linarith⟩]
    exact (gc.tendsto.comp hφt).const_mul _
  exact t.congr' (key.mono fun w h => h.symm)

/-- At every height of the outer edge the disk coordinate tends to the point of the circle at the edge angle. -/
theorem log_tendsto (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 (Complex.exp (Complex.I * (I.edgeAngle y : ℂ)))) :=
  ((Complex.continuous_exp.tendsto _).comp (lift_tendsto I hI y)).congr'
    (eventually_mem_nhdsWithin.mono fun w hw => (lift_spec I hI).2.1 w hw)

/-- The disk coordinate does not change under a full turn of the strip. -/
theorem log_periodic (I : AnnularCut) (w : ℂ) : I.diskLog (w + fullTurn * Complex.I) = I.diskLog w := by
  have h : Complex.exp (w + fullTurn * Complex.I - I.modulus) = Complex.exp (w - I.modulus) := by
    rw [show w + (fullTurn : ℂ) * Complex.I - I.modulus = (w - I.modulus) + 2 * π * Complex.I by
      unfold fullTurn; push_cast; ring]
    exact Complex.exp_periodic _
  unfold AnnularCut.diskLog AnnularCut.logPoint
  rw [h]

/-- The edge angle vanishes at height `0`. -/
theorem angle_zero (I : AnnularCut) (hI : I.marked) : I.edgeAngle 0 = 0 := by
  have h1 := lift_tendsto I hI 0
  have h0 : (I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = I.modulus := by simp
  have := strip_neBot I hI 0
  have h2 := (lift_spec I hI).2.2
  rw [← h0] at h2
  have := tendsto_nhds_unique h1 h2
  simpa using this

/-- The point of the circle at the edge angle comes back after a full turn of the height. -/
theorem exp_angle_periodic (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Complex.exp (Complex.I * I.edgeAngle (y + fullTurn)) = Complex.exp (Complex.I * I.edgeAngle y) := by
  have := strip_neBot I hI y
  have h1 := log_tendsto I hI (y + fullTurn)
  have h2 := log_tendsto I hI y
  have shift : Tendsto (fun w : ℂ => w + (fullTurn : ℂ) * Complex.I)
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + ((y + fullTurn : ℝ) : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun w : ℂ => w + (fullTurn : ℂ) * Complex.I) := by fun_prop
      have e : (I.modulus : ℂ) + ((y + fullTurn : ℝ) : ℂ) * Complex.I =
          ((I.modulus : ℂ) + (y : ℂ) * Complex.I) + (fullTurn : ℂ) * Complex.I := by push_cast; ring
      rw [e]
      exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
    · refine eventually_mem_nhdsWithin.mono fun w hw => ?_
      have hw' : w.re ∈ Ioo 0 I.modulus := hw
      show (w + (fullTurn : ℂ) * Complex.I).re ∈ Ioo 0 I.modulus
      simpa using hw'
  have h3 := h1.comp shift
  rw [show I.diskLog ∘ (fun w : ℂ => w + (fullTurn : ℂ) * Complex.I) = I.diskLog from
    funext fun w => log_periodic I w] at h3
  exact tendsto_nhds_unique h3 h2

/-- A point `exp (i a)` is `1` exactly when `a` is a whole number of turns. -/
theorem exp_I_eq_one {a : ℝ} : Complex.exp (Complex.I * a) = 1 ↔ ∃ n : ℤ, a = fullTurn * n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : ((a : ℂ) - ((fullTurn * n : ℝ) : ℂ)) * Complex.I = 0 := by
      unfold fullTurn; push_cast; linear_combination hn
    rcases mul_eq_zero.1 h with h | h
    · exact Complex.ofReal_injective (sub_eq_zero.1 h)
    · exact absurd h Complex.I_ne_zero
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    unfold fullTurn; push_cast; ring

/-- Strictly inside the first turn the edge angle is not a whole number of turns. -/
theorem exp_angle_ne_one (I : AnnularCut) (hI : I.marked) {y : ℝ} (hy : y ∈ Ioo 0 fullTurn) :
    Complex.exp (Complex.I * I.edgeAngle y) ≠ 1 := by
  obtain ⟨a, ha, hlim⟩ := hI.2.2.2.2.2.2.2.2.2.2 y hy
  have := strip_neBot I hI y
  have e := tendsto_nhds_unique (log_tendsto I hI y) hlim
  rw [e]
  have hc : cis a = Complex.exp (Complex.I * a) := by rw [cis, mul_comm]
  rw [hc, ne_eq, exp_I_eq_one]
  rintro ⟨n, hn⟩
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at ha hn
  have ha1 : 0 < a := ha.1
  have ha2 : a < 2 * π := ha.2
  have h1 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
  have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-- The point of the circle at the edge angle comes back after any whole number of turns. -/
theorem exp_turns (I : AnnularCut) (hI : I.marked) (t : ℝ) (k : ℤ) :
    Complex.exp (Complex.I * I.edgeAngle (t + fullTurn * k)) = Complex.exp (Complex.I * I.edgeAngle t) := by
  induction k using Int.induction_on
  · simp
  next i hi =>
    rw [show t + fullTurn * (((i : ℤ) + 1 : ℤ) : ℝ) = t + fullTurn * ((i : ℤ) : ℝ) + fullTurn by push_cast; ring,
      exp_angle_periodic I hI]
    exact hi
  next i hi =>
    rw [← hi, show t + fullTurn * ((-(i : ℤ) : ℤ) : ℝ) = (t + fullTurn * ((-(i : ℤ) - 1 : ℤ) : ℝ)) + fullTurn by
      push_cast; ring, exp_angle_periodic I hI]

/-- The edge angle is a whole number of turns exactly at the heights which are whole numbers of turns. -/
theorem exp_one_iff (I : AnnularCut) (hI : I.marked) (t : ℝ) :
    Complex.exp (Complex.I * I.edgeAngle t) = 1 ↔ ∃ k : ℤ, t = fullTurn * k := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  constructor
  · intro h
    by_contra hk
    have hfl := Int.floor_le (t / fullTurn)
    have hfl2 := Int.lt_floor_add_one (t / fullTurn)
    rw [le_div_iff₀ hT] at hfl
    rw [div_lt_iff₀ hT] at hfl2
    have hs0 : 0 ≤ t - fullTurn * ⌊t / fullTurn⌋ := by linarith
    have hs1 : t - fullTurn * ⌊t / fullTurn⌋ < fullTurn := by linarith
    have hsne : t - fullTurn * ⌊t / fullTurn⌋ ≠ 0 := fun h0 => hk ⟨⌊t / fullTurn⌋, by linarith⟩
    have e := exp_turns I hI (t - fullTurn * ⌊t / fullTurn⌋) ⌊t / fullTurn⌋
    rw [sub_add_cancel] at e
    exact exp_angle_ne_one I hI ⟨lt_of_le_of_ne hs0 (Ne.symm hsne), hs1⟩ (e.symm.trans h)
  · rintro ⟨k, rfl⟩
    have e := exp_turns I hI 0 k
    rw [zero_add, angle_zero I hI] at e
    simpa using e

/-- A continuous strictly increasing function that is a whole number of turns exactly at the whole numbers of
turns, and vanishes at `0`, fixes every whole number of turns. -/
theorem fixes_turns {A : ℝ → ℝ} (hA : StrictMono A) (hcA : Continuous A)
    (hZ : ∀ t, (∃ n : ℤ, A t = fullTurn * n) ↔ ∃ k : ℤ, t = fullTurn * k) (h0 : A 0 = 0) (k : ℤ) :
    A (fullTurn * k) = fullTurn * k := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have between : ∀ (k : ℤ) (c : ℝ), fullTurn * k < c → c < fullTurn * k + fullTurn →
      ¬ ∃ m : ℤ, c = fullTurn * m := by
    rintro k c h1 h2 ⟨m, rfl⟩
    have a1 : (k : ℝ) < m := lt_of_mul_lt_mul_left h1 hT.le
    have a2 : (m : ℝ) < k + 1 :=
      lt_of_mul_lt_mul_left (by linarith : fullTurn * (m : ℝ) < fullTurn * ((k : ℝ) + 1)) hT.le
    have b1 : k < m := by exact_mod_cast a1
    have b2 : m < k + 1 := by exact_mod_cast a2
    omega
  have up : ∀ k : ℤ, A (fullTurn * (k : ℝ)) = fullTurn * k →
      A (fullTurn * ((k + 1 : ℤ) : ℝ)) = fullTurn * ((k + 1 : ℤ) : ℝ) := by
    intro k hk
    push_cast
    obtain ⟨n, hn⟩ := (hZ (fullTurn * ((k : ℝ) + 1))).2 ⟨k + 1, by simp⟩
    have hlt : fullTurn * (k : ℝ) < fullTurn * ((k : ℝ) + 1) := by linarith
    have h1 : A (fullTurn * k) < A (fullTurn * ((k : ℝ) + 1)) := hA hlt
    rw [hk, hn] at h1
    have kn : k < n := by
      have : (k : ℝ) < n := lt_of_mul_lt_mul_left h1 hT.le
      exact_mod_cast this
    have hnk : n = k + 1 := by
      by_contra hne
      have kn2 : k + 1 < n := by omega
      have r2 : fullTurn * ((k : ℝ) + 1) < fullTurn * n := by
        have : (k : ℝ) + 1 < n := by exact_mod_cast kn2
        exact mul_lt_mul_of_pos_left this hT
      obtain ⟨c, hc, hAc⟩ := intermediate_value_Ioo hlt.le hcA.continuousOn
        (show fullTurn * ((k : ℝ) + 1) ∈ Ioo (A (fullTurn * k)) (A (fullTurn * ((k : ℝ) + 1))) by
          rw [hk, hn]; exact ⟨hlt, r2⟩)
      exact between k c hc.1 (by linarith [hc.2]) ((hZ c).1 ⟨k + 1, by push_cast; exact hAc⟩)
    rw [hn, hnk]
    simp
  have down : ∀ k : ℤ, A (fullTurn * ((k + 1 : ℤ) : ℝ)) = fullTurn * ((k + 1 : ℤ) : ℝ) →
      A (fullTurn * (k : ℝ)) = fullTurn * k := by
    intro k hk
    push_cast at hk
    obtain ⟨n, hn⟩ := (hZ (fullTurn * (k : ℝ))).2 ⟨k, rfl⟩
    have hlt : fullTurn * (k : ℝ) < fullTurn * ((k : ℝ) + 1) := by linarith
    have h1 : A (fullTurn * k) < A (fullTurn * ((k : ℝ) + 1)) := hA hlt
    rw [hk, hn] at h1
    have nk : n < k + 1 := by
      have : (n : ℝ) < k + 1 := lt_of_mul_lt_mul_left h1 hT.le
      exact_mod_cast this
    have hnk : n = k := by
      by_contra hne
      have nk2 : n < k := by omega
      have r2 : fullTurn * (n : ℝ) < fullTurn * k :=
        mul_lt_mul_of_pos_left (by exact_mod_cast nk2) hT
      obtain ⟨c, hc, hAc⟩ := intermediate_value_Ioo hlt.le hcA.continuousOn
        (show fullTurn * (k : ℝ) ∈ Ioo (A (fullTurn * k)) (A (fullTurn * ((k : ℝ) + 1))) by
          rw [hk, hn]; exact ⟨r2, hlt⟩)
      exact between k c hc.1 (by linarith [hc.2]) ((hZ c).1 ⟨k, hAc⟩)
    rw [hn, hnk]
  induction k using Int.induction_on
  · simpa using h0
  next i hi => exact up _ hi
  next i hi => exact down _ (by rw [sub_add_cancel]; exact hi)

/-- A strictly increasing function fixing every whole number of turns stays within one turn of the identity. -/
theorem angle_bound {A : ℝ → ℝ} (hA : StrictMono A)
    (hfix : ∀ k : ℤ, A (fullTurn * k) = fullTurn * k) (u : ℝ) : |A u - u| ≤ fullTurn := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have hfl := Int.floor_le (u / fullTurn)
  have hfl2 := Int.lt_floor_add_one (u / fullTurn)
  rw [le_div_iff₀ hT] at hfl
  rw [div_lt_iff₀ hT] at hfl2
  have f1 := hfix ⌊u / fullTurn⌋
  have f2 := hfix (⌊u / fullTurn⌋ + 1)
  push_cast at f2
  have m1 : A (fullTurn * ⌊u / fullTurn⌋) ≤ A u := hA.monotone (by linarith)
  have m2 : A u ≤ A (fullTurn * ((⌊u / fullTurn⌋ : ℝ) + 1)) := hA.monotone (by linarith)
  rw [abs_le]
  constructor <;> linarith

end Piece

/-- On the outer edge, both the extension `edgeExt` and the imaginary part of the disk lift tend to the edge angle.
The edge angle gains exactly one turn per turn of the height, so `edgeAngle u - u` is bounded and continuous, and the
half-plane Poisson integral of it takes its values on the boundary. -/
theorem edgeExt_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.edgeExt (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.edgeAngle y)) ∧
      Tendsto (fun w => (I.diskLift w).im) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (I.edgeAngle y)) := by
  have hcont : Continuous I.edgeAngle := AnnularCut.edgeAngle_continuous I hI
  have hmono : StrictMono I.edgeAngle := AnnularCut.edgeAngle_mono I hI
  have hfix := Piece.fixes_turns hmono hcont
    (fun t => Piece.exp_I_eq_one.symm.trans (Piece.exp_one_iff I hI t)) (Piece.angle_zero I hI)
  have hbd : ∀ u, |I.edgeAngle u - u| ≤ fullTurn := Piece.angle_bound hmono hfix
  refine ⟨?_, ?_⟩
  · have hfc : Continuous fun u => I.edgeAngle u - u := hcont.sub continuous_id
    have hP := Piece.poisson_limit (f := fun u => I.edgeAngle u - u) hfc.measurable hbd
      (hfc.continuousAt (x := y))
    have hφ : Tendsto (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ))) := by fun_prop
        have e : -Complex.I * (((I.modulus : ℂ) + y * Complex.I) - (I.modulus : ℂ)) = y := by
          rw [add_sub_cancel_left]; linear_combination (-(y : ℂ)) * Complex.I_sq
        have := (hc.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left
          (nhdsWithin_le_nhds (s := I.openStrip))
        rwa [e] at this
      · refine eventually_mem_nhdsWithin.mono fun w hw => ?_
        show 0 < (-Complex.I * (w - (I.modulus : ℂ))).im
        have h' : w.re < I.modulus := hw.2
        simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add]
        linarith
    have him : Tendsto (fun w : ℂ => w.im) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 y) := by
      have := (Complex.continuous_im.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left
        (nhdsWithin_le_nhds (s := I.openStrip))
      simpa using this
    have h3 : Tendsto (fun w : ℂ => w.im + ∫ u, InteractingSLE.poissonKernelH (-Complex.I * (w - (I.modulus : ℂ))) u *
        (I.edgeAngle u - u)) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (y + (I.edgeAngle y - y))) := him.add (hP.comp hφ)
    rw [show y + (I.edgeAngle y - y) = I.edgeAngle y by ring] at h3
    exact h3
  · have h := (Complex.continuous_im.tendsto _).comp (Piece.lift_tendsto I hI y)
    have e : (Complex.I * (I.edgeAngle y : ℂ)).im = I.edgeAngle y := by simp
    rw [e] at h
    exact h

/-! ### The turning at the outer edge -/

namespace Turn

theorem isOpen_strip (I : AnnularCut) : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

theorem convex_openStrip (I : AnnularCut) : Convex ℝ I.openStrip :=
  (convex_Ioo (0 : ℝ) I.modulus).linear_preimage Complex.reCLM.toLinearMap

/-- The disk lift is locally injective, so its derivative does not vanish. -/
theorem deriv_lift_ne (I : AnnularCut) (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) :
    deriv I.diskLift w ≠ 0 := by
  obtain ⟨hd, he, -⟩ := Piece.lift_spec I hI
  obtain ⟨ρ, ρp, hρ⟩ := Metric.isOpen_iff.1 (isOpen_strip I) w hw
  have hsub : Metric.ball w (min ρ 1) ⊆ I.openStrip := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ
  refine IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn Metric.isOpen_ball (hd.mono hsub) ?_
    (Metric.mem_ball_self (lt_min ρp one_pos))
  intro a ha b hb hab
  have h1 : I.diskLog a = I.diskLog b := by rw [← he a (hsub ha), ← he b (hsub hb), hab]
  have h2 := (AnnularCut.diskLog_facts I hI).2.2 a (hsub ha) b (hsub hb) h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : a - b = (n : ℂ) * (2 * π * Complex.I) := by linear_combination hn
  have h4 : ‖a - b‖ < 2 := by
    rw [← dist_eq_norm]
    have h5 := dist_triangle_right a b w
    have h6 : dist a w < 1 := lt_of_lt_of_le ha (min_le_right _ _)
    have h7 : dist b w < 1 := lt_of_lt_of_le hb (min_le_right _ _)
    linarith
  rw [h3, norm_mul, Complex.norm_intCast] at h4
  have h8 : ‖(2 : ℂ) * π * Complex.I‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h8] at h4
  have h9 : n = 0 := by
    by_contra h0
    have h10 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h11 := Real.pi_gt_three
    nlinarith
  rw [h9, Int.cast_zero, zero_mul, sub_eq_zero] at h3
  exact h3

/-- At every height of the outer edge the derivative of the disk lift tends to a positive number. -/
theorem deriv_edge (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (deriv I.diskLift) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (c : ℂ)) := by
  obtain ⟨hmono, -, g, hg, hgi, hgz, hgr, -⟩ := AnnularCut.edge_local I hI y
  have hm : 0 < I.modulus := hI.2.2.2.1
  set r := min I.modulus 1 with hr
  have rp : 0 < r := lt_min hm one_pos
  have yb : (y : ℂ) ∈ Metric.ball (y : ℂ) r := Metric.mem_ball_self rp
  have yI : y ∈ Ioo (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have hgd : HasDerivAt g (deriv g y) (y : ℂ) := (hg.differentiableAt (Metric.isOpen_ball.mem_nhds yb)).hasDerivAt
  have hne : deriv g y ≠ 0 := IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn Metric.isOpen_ball hg hgi yb
  have hR : HasDerivAt (fun t : ℝ => g t) (deriv g y) y := hgd.comp_ofReal
  have hev : ∀ᶠ t : ℝ in 𝓝 y, g t = (I.edgeAngle t : ℂ) :=
    (show ∀ᶠ t in 𝓝 y, t ∈ Ioo (y - r) (y + r) from isOpen_Ioo.mem_nhds yI).mono fun t ht => hgr t ht
  have him : (deriv g y).im = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (g t).im) (deriv g y).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hR
    have h2 : HasDerivAt (fun t : ℝ => (g t).im) 0 y :=
      (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun t ht => by
        show (g t).im = 0
        rw [ht, Complex.ofReal_im])
    exact h1.unique h2
  have hre : 0 ≤ (deriv g y).re := by
    have h1 : HasDerivAt (fun t : ℝ => (g t).re) (deriv g y).re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hR
    have h2 : HasDerivAt I.edgeAngle (deriv g y).re y :=
      h1.congr_of_eventuallyEq (hev.mono fun t ht => by
        show I.edgeAngle t = (g t).re
        rw [ht, Complex.ofReal_re])
    have h3 := hmono.monotoneOn.derivWithin_nonneg (x := y)
    rwa [h2.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt yI)] at h3
  have hc : deriv g y = ((deriv g y).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  refine ⟨(deriv g y).re, lt_of_le_of_ne hre fun h => hne (by rw [hc, ← h, Complex.ofReal_zero]), ?_⟩
  rw [← hc]
  have φp : -Complex.I * (((I.modulus : ℂ) + y * Complex.I) - (I.modulus : ℂ)) = y := by
    rw [add_sub_cancel_left]; linear_combination (-(y : ℂ)) * Complex.I_sq
  have φc : Continuous fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)) := by fun_prop
  have hball : ∀ w ∈ Metric.ball ((I.modulus : ℂ) + y * Complex.I) r,
      -Complex.I * (w - (I.modulus : ℂ)) ∈ Metric.ball (y : ℂ) r := by
    intro w hb
    rw [Metric.mem_ball, dist_eq_norm]
    have e : -Complex.I * (w - (I.modulus : ℂ)) - (y : ℂ) =
        -Complex.I * (w - ((I.modulus : ℂ) + y * Complex.I)) := by
      linear_combination (-(y : ℂ)) * Complex.I_sq
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul, ← dist_eq_norm]
    exact hb
  have hrep : ∀ w ∈ I.openStrip, -Complex.I * (w - (I.modulus : ℂ)) ∈ Metric.ball (y : ℂ) r →
      I.diskLift w = Complex.I * g (-Complex.I * (w - (I.modulus : ℂ))) := by
    intro w hw hb
    have him' : 0 < (-Complex.I * (w - (I.modulus : ℂ))).im := by
      have h' : w.re < I.modulus := hw.2
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add]
      linarith
    have hw' : (I.modulus : ℂ) + Complex.I * (-Complex.I * (w - (I.modulus : ℂ))) = w := by
      linear_combination (-(w - (I.modulus : ℂ))) * Complex.I_sq
    have := (hgz _ hb him').1
    rwa [hw'] at this
  have key : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I),
      deriv I.diskLift w = deriv g (-Complex.I * (w - (I.modulus : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ rp)] with w hw hb
    have hz := hball w hb
    have h1 : HasDerivAt (fun u : ℂ => -Complex.I * (u - (I.modulus : ℂ))) (-Complex.I * 1) w :=
      ((hasDerivAt_id w).sub_const _).const_mul _
    have h2 : HasDerivAt g (deriv g (-Complex.I * (w - (I.modulus : ℂ)))) (-Complex.I * (w - (I.modulus : ℂ))) :=
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have h3 := (h2.comp w h1).const_mul Complex.I
    have h4 : I.diskLift =ᶠ[𝓝 w] fun u => Complex.I * g (-Complex.I * (u - (I.modulus : ℂ))) := by
      filter_upwards [(isOpen_strip I).mem_nhds hw,
        φc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz)] with u hu hub
      exact hrep u hu hub
    rw [(h3.congr_of_eventuallyEq h4).deriv]
    linear_combination (-(deriv g (-Complex.I * (w - (I.modulus : ℂ))))) * Complex.I_sq
  have gc : ContinuousAt (deriv g) (y : ℂ) :=
    (hg.deriv Metric.isOpen_ball).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds yb)
  have hφt : Tendsto (fun w : ℂ => -Complex.I * (w - (I.modulus : ℂ)))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (y : ℂ)) := by
    have := (φc.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left (nhdsWithin_le_nhds (s := I.openStrip))
    rwa [φp] at this
  exact (gc.tendsto.comp hφt).congr' (key.mono fun w h => h.symm)

/-- The choice of `diskTurn` is made: a continuous argument of the derivative which tends to 0 at `modulus` exists. -/
theorem turn_spec (I : AnnularCut) (hI : I.marked) :
    Lift I.openStrip I.diskLift I.diskTurn ∧ Tendsto I.diskTurn (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  refine Classical.epsilon_spec (p := fun a : ℂ → ℝ => Lift I.openStrip I.diskLift a ∧
    Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)) ?_
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hS : IGBlueprint.Lib.N79_1Edge.strip I.modulus = I.openStrip := rfl
  obtain ⟨c, cp, hc⟩ := deriv_edge I hI 0
  have h0 : (I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = I.modulus := by simp
  rw [h0] at hc
  have c0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 cp.ne'
  set F : ℂ → ℂ := fun w => deriv I.diskLift w / c with hF
  have hd : DifferentiableOn ℂ F I.openStrip :=
    ((Piece.lift_spec I hI).1.deriv (isOpen_strip I)).div_const _
  have hne : ∀ w ∈ I.openStrip, F w ≠ 0 := fun w hw => div_ne_zero (deriv_lift_ne I hI hw) c0
  have h1 : Tendsto F (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) := by
    have := hc.div_const (c : ℂ)
    rwa [div_self c0] at this
  obtain ⟨Λd, Λe, Λ0⟩ := IGBlueprint.Lib.N79_1Edge.lift_spec (F := F) hm (hS ▸ hd) (hS ▸ hne) (hS ▸ h1)
  rw [hS] at Λd Λe Λ0
  set Λ := IGBlueprint.Lib.N79_1Edge.lift F I.modulus with hΛ
  refine ⟨fun w => (Λ w).im, ⟨Complex.continuous_im.comp_continuousOn Λd.continuousOn, fun w hw => ?_⟩, ?_⟩
  · refine ⟨deriv_lift_ne I hI hw, ?_⟩
    have e : deriv I.diskLift w = ((c * Real.exp (Λ w).re : ℝ) : ℂ) * cis (Λ w).im := by
      have h2 : deriv I.diskLift w = (c : ℂ) * Complex.exp (Λ w) := by
        rw [Λe w hw]
        exact (mul_div_cancel₀ _ c0).symm
      rw [h2, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
      push_cast
      ring
    have en : ‖deriv I.diskLift w‖ = c * Real.exp (Λ w).re := by
      rw [e, norm_mul, Complex.norm_real, cis, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (mul_pos cp (Real.exp_pos _))]
    rw [en]
    exact e
  · have := (Complex.continuous_im.tendsto _).comp Λ0
    simpa [Function.comp_def] using this

/-- Near every point of the outer edge the turning has one limit, a multiple of a full turn. -/
theorem turn_local (I : AnnularCut) (hI : I.marked) (y : ℝ) : ∃ δ > 0, ∃ k : ℤ, ∀ y' ∈ Metric.ball y δ,
    Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) (𝓝 (2 * π * k)) := by
  have hL := (turn_spec I hI).1
  obtain ⟨c, cp, hc⟩ := deriv_edge I hI y
  have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 (c : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using cp)
  obtain ⟨ρ, ρp, hρ⟩ := Metric.mem_nhdsWithin_iff.1 (hc hmem)
  set U := Metric.ball ((I.modulus : ℂ) + y * Complex.I) ρ ∩ I.openStrip with hU
  have hUs : U ⊆ I.openStrip := inter_subset_right
  have hUc : IsPreconnected U := ((convex_ball _ _).inter (convex_openStrip I)).isPreconnected
  have hre : ∀ w ∈ U, 0 < (deriv I.diskLift w).re := fun w hw => hρ hw
  set f : ℂ → ℝ := fun w => (I.diskTurn w - (deriv I.diskLift w).arg) / (2 * π) with hf
  have p0 : (2 : ℝ) * π ≠ 0 := by positivity
  have hfc : ContinuousOn f U := by
    refine ((hL.1.mono hUs).sub ?_).div_const _
    have hd : ContinuousOn (deriv I.diskLift) U :=
      (((Piece.lift_spec I hI).1.deriv (isOpen_strip I)).continuousOn).mono hUs
    exact fun w hw => (Complex.continuousAt_arg (Or.inl (hre w hw))).comp_continuousWithinAt (hd w hw)
  have hfi : ∀ w ∈ U, ∃ n : ℤ, f w = n := by
    intro w hw
    obtain ⟨h0, h1⟩ := hL.2 w (hUs hw)
    have h2 := Complex.norm_mul_exp_arg_mul_I (deriv I.diskLift w)
    have h3 : Complex.exp ((I.diskTurn w : ℂ) * Complex.I) =
        Complex.exp (((deriv I.diskLift w).arg : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)) (h1.symm.trans h2.symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 := congrArg Complex.im hn
    simp at h4
    refine ⟨n, ?_⟩
    show (I.diskTurn w - (deriv I.diskLift w).arg) / (2 * π) = n
    rw [div_eq_iff p0]
    linarith
  have hconst : ∀ a ∈ U, ∀ b ∈ U, f a ≤ f b → f a = f b := by
    intro a ha b hb hab
    obtain ⟨n, hn⟩ := hfi a ha
    obtain ⟨m, hm⟩ := hfi b hb
    refine le_antisymm hab (not_lt.1 fun hlt => ?_)
    have hnm : n < m := by rw [hn, hm] at hlt; exact_mod_cast hlt
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    obtain ⟨w, hw, hwv⟩ := hUc.intermediate_value ha hb hfc
      (show (n : ℝ) + 1 / 2 ∈ Icc (f a) (f b) by rw [hn, hm]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨k, hk⟩ := hfi w hw
    rw [hk] at hwv
    have h1 : n < k := by exact_mod_cast (show (n : ℝ) < k by linarith)
    have h2 : k < n + 1 := by exact_mod_cast (show (k : ℝ) < n + 1 by linarith)
    omega
  have near : ∀ y' ∈ Metric.ball y ρ, ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I), w ∈ U := by
    intro y' hy'
    have h1 : (I.modulus : ℂ) + y' * Complex.I ∈ Metric.ball ((I.modulus : ℂ) + y * Complex.I) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show (I.modulus : ℂ) + y' * Complex.I -
        ((I.modulus : ℂ) + y * Complex.I) = ((y' - y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact hy'
    exact inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h1)) self_mem_nhdsWithin
  have := Piece.strip_neBot I hI y
  obtain ⟨w0, hw0⟩ := (near y (Metric.mem_ball_self ρp)).exists
  obtain ⟨k, hk⟩ := hfi w0 hw0
  refine ⟨ρ, ρp, k, fun y' hy' => ?_⟩
  obtain ⟨c', cp', hc'⟩ := deriv_edge I hI y'
  have harg : Tendsto (fun w => (deriv I.diskLift w).arg)
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (x := (c' : ℂ)) (Or.inl (by simpa using cp'))).tendsto.comp hc'
    rwa [Complex.arg_ofReal_of_nonneg cp'.le] at h
  have h1 := harg.add_const (2 * π * k)
  rw [zero_add] at h1
  refine h1.congr' ((near y' hy').mono fun w hw => ?_)
  have h2 : f w = f w0 := by
    rcases le_total (f w) (f w0) with h | h
    · exact hconst w hw w0 hw0 h
    · exact (hconst w0 hw0 w hw h).symm
  rw [hk] at h2
  have h3 : (I.diskTurn w - (deriv I.diskLift w).arg) / (2 * π) = k := h2
  rw [div_eq_iff p0] at h3
  linarith

end Turn

theorem diskTurn_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 0) := by
  set s : Set ℝ := {t | Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 0)} with hs
  have h0 : (0 : ℝ) ∈ s := by
    show Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) (𝓝 0)
    have h : (I.modulus : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = I.modulus := by simp
    rw [h]
    exact (Turn.turn_spec I hI).2
  have key : ∀ t, ∃ δ > 0, ∀ t' ∈ Metric.ball t δ, (t' ∈ s ↔ t ∈ s) := by
    intro t
    obtain ⟨δ, δp, k, hk⟩ := Turn.turn_local I hI t
    have iff0 : ∀ t' ∈ Metric.ball t δ, (t' ∈ s ↔ (2 : ℝ) * π * k = 0) := by
      intro t' ht'
      have := Piece.strip_neBot I hI t'
      refine ⟨fun h => tendsto_nhds_unique (hk t' ht') h, fun h => ?_⟩
      show Tendsto _ _ (𝓝 0)
      rw [← h]
      exact hk t' ht'
    exact ⟨δ, δp, fun t' ht' => (iff0 t' ht').trans (iff0 t (Metric.mem_ball_self δp)).symm⟩
  have ho : IsOpen s := Metric.isOpen_iff.2 fun t ht => by
    obtain ⟨δ, δp, h⟩ := key t
    exact ⟨δ, δp, fun t' ht' => (h t' ht').2 ht⟩
  have hc : IsOpen sᶜ := Metric.isOpen_iff.2 fun t ht => by
    obtain ⟨δ, δp, h⟩ := key t
    exact ⟨δ, δp, fun t' ht' hc => ht ((h t' ht').1 hc)⟩
  have hu : s = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hc, ho⟩ ⟨0, h0⟩
  show y ∈ s
  rw [hu]
  exact mem_univ y

end E3
end IGBlueprint

