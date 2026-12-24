import IGBlueprint.S78AnnulusData
import InteractingSLE.Foundations.Harmonic.PoissonH
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N4_1CorrA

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

theorem edgeExt_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.edgeExt (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.edgeAngle y)) ∧
      Tendsto (fun w => (I.diskLift w).im) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (I.edgeAngle y)) := by
  sorry

theorem diskTurn_outer (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    Tendsto I.diskTurn (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 0) := by
  sorry

end E3
end IGBlueprint

