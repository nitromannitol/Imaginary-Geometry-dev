import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N27_4LandingAngle

/-! Measurable angle lifts of the derivative and of the divided difference of a chart on the
half plane, normalized by principal arguments at `I`. -/

namespace IGBlueprint.Lib.N27_3

open Set Filter Topology MeasureTheory Complex Function
open scoped Classical
open IGBlueprint IGBlueprint.Lib.N4_6ChartCode IGBlueprint.Lib.N4_6FieldRandom
open IGBlueprint.Lib.N4_6LiftCode IGBlueprint.Lib.N5_3LiftBase
open IGBlueprint.Lib.N4_2 IGBlueprint.N27_4LandingAngle

theorem exists_chart_lifts {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) :
    ∃ (θ : Ω × ℂ → ℝ) (L : Ω × ℂ × ℂ → ℝ), Measurable θ ∧ Measurable L ∧
      ∀ ω, DifferentiableOn ℂ (F ω) QuantumZipper.H → InjOn (F ω) QuantumZipper.H →
        Lift QuantumZipper.H (F ω) (fun z => θ (ω,z)) ∧
        PairLift QuantumZipper.H (F ω) (fun z w => L (ω,z,w)) ∧
        ∀ z ∈ QuantumZipper.H,
          Tendsto (fun w => L (ω,z,w)) (𝓝[≠] z) (𝓝 (θ (ω,z))) := by
  obtain ⟨d,hd,hde⟩ := exists_joint_deriv hF
  let line (z : ℂ) (u : unitInterval) := (1-(u : ℝ)) • I + (u : ℝ) • z
  let Z (p : Ω × ℂ × ℂ) (u : unitInterval) :=
    if line p.2.1 u = line p.2.2 u then d (p.1,line p.2.1 u)
    else (F p.1 (line p.2.1 u) - F p.1 (line p.2.2 u)) / (line p.2.1 u - line p.2.2 u)
  let Q (p : Ω × ℂ × ℂ) (u : unitInterval) := Z p u / (‖Z p u‖ : ℂ)
  have hZm (u : unitInterval) : Measurable fun p => Z p u := by
    have h1 : Measurable fun p : Ω × ℂ × ℂ => line p.2.1 u :=
      measurable_const.add ((measurable_fst.comp measurable_snd).const_smul (u : ℝ))
    have h2 : Measurable fun p : Ω × ℂ × ℂ => line p.2.2 u :=
      measurable_const.add ((measurable_snd.comp measurable_snd).const_smul (u : ℝ))
    refine Measurable.ite (measurableSet_eq_fun h1 h2)
      (hd.comp (measurable_fst.prodMk h1)) ?_
    exact ((hF.comp (measurable_fst.prodMk h1)).sub
      (hF.comp (measurable_fst.prodMk h2))).div (h1.sub h2)
  have hQm (u : unitInterval) : Measurable fun p => Q p u :=
    (hZm u).div (Complex.continuous_ofReal.measurable.comp (hZm u).norm)
  obtain ⟨P,hPm,hPe⟩ := exists_continuous_code hQm
  let E := measurable_liftCode.measurableEmbedding injective_liftCode
  let A (p : Ω × ℂ × ℂ) := E.invFun (arg (d (p.1,I)),P p)
  have hAm : Measurable A := E.measurable_invFun.comp
    ((Complex.measurable_arg.comp (hd.comp (measurable_fst.prodMk measurable_const))).prodMk hPm)
  let L (p : Ω × ℂ × ℂ) := A p 1
  have hLm : Measurable L := (ContinuousMap.measurable_eval 1).comp hAm
  refine ⟨fun p => L (p.1,p.2,p.2), L,
    hLm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)), hLm, ?_⟩
  intro ω hdiff hinj
  have hO : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hconv : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
  have hI : I ∈ QuantumZipper.H := by change 0 < I.im; simp
  set f := F ω with hf
  have hne : ∀ z ∈ QuantumZipper.H, deriv f z ≠ 0 :=
    fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hO hdiff hinj hz
  set S : Set (ℂ × ℂ) := QuantumZipper.H ×ˢ QuantumZipper.H with hS
  have hSconv : Convex ℝ S := hconv.prod hconv
  have cs : ContinuousOn (fun q : ℂ × ℂ => dd f q.1 q.2) S := continuousOn_dd hO hdiff
  have ns : ∀ q ∈ S, dd f q.1 q.2 ≠ 0 := by
    intro q hq
    by_cases he : q.1 = q.2
    · rw [← he, dd_self]
      exact hne _ hq.1
    · rw [dd_of_ne he]
      exact div_ne_zero (sub_ne_zero.mpr (hinj.ne hq.1 hq.2 he)) (sub_ne_zero.mpr he)
  have hII : ((I, I) : ℂ × ℂ) ∈ S := ⟨hI, hI⟩
  obtain ⟨ℓ, h1, h0, h2⟩ := exists_arg_lift_convex hSconv cs ns hII
    (show ArgOf (arg (deriv f I)) (dd f I I) by
      rw [dd_self]
      exact ⟨hne I hI, (norm_mul_exp_arg_mul_I _).symm⟩)
  have hL : ∀ z ∈ QuantumZipper.H, ∀ w ∈ QuantumZipper.H, L (ω,z,w) = ℓ (z,w) := by
    intro z hz w hw
    have hline : ∀ v ∈ QuantumZipper.H, ∀ u : unitInterval, line v u ∈ QuantumZipper.H :=
      fun v hv u => hconv hI hv (sub_nonneg.2 u.2.2) u.2.1 (by ring)
    have hc : ∀ v : ℂ, Continuous (line v) := fun v => by unfold line; fun_prop
    have hmem : ∀ u : unitInterval, (line z u, line w u) ∈ S :=
      fun u => ⟨hline z hz u, hline w hw u⟩
    let b : C(unitInterval,ℝ) := ⟨fun u => ℓ (line z u, line w u),
      h1.comp_continuous ((hc z).prodMk (hc w)) hmem⟩
    have hZ (u : unitInterval) : Z (ω,z,w) u = dd f (line z u) (line w u) := by
      change (if line z u = line w u then d (ω,line z u)
        else (f (line z u) - f (line w u)) / (line z u - line w u)) = _
      split_ifs with he
      · rw [← he, dd_self, hf]
        exact hde ω _ (hdiff.differentiableAt (hO.mem_nhds (hline z hz u)))
      · rw [dd_of_ne he]
    have hQ (u : unitInterval) : Q (ω,z,w) u = exp ((b u : ℂ)*I) := by
      change Z (ω,z,w) u / (‖Z (ω,z,w) u‖ : ℂ) = _
      rw [hZ]
      have hh := h2 (line z u, line w u) (hmem u)
      have hn : (‖dd f (line z u) (line w u)‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.2 hh.1
      apply (div_eq_iff hn).2
      change dd f (line z u) (line w u) = exp ((ℓ (line z u, line w u) : ℂ)*I) * _
      rw [mul_comm]
      exact hh.2
    have hQc : Continuous (Q (ω,z,w)) := (continuous_exp.comp
      ((continuous_ofReal.comp b.continuous).mul continuous_const)).congr fun u => (hQ u).symm
    have hP : P (ω,z,w) = (liftCode b).2 :=
      ContinuousMap.ext fun u => (hPe (ω,z,w) hQc u).trans (hQ u)
    have hb0 : b 0 = arg (d (ω,I)) := by
      have hd0 := hde ω I (hdiff.differentiableAt (hO.mem_nhds hI))
      have hl0 : ∀ v : ℂ, line v 0 = I := fun v => by simp [line]
      change ℓ (line z 0, line w 0) = _
      rw [hl0, hl0, h0, hd0]
    have hB : A (ω,z,w) = b := by
      change E.invFun (arg (d (ω,I)),P (ω,z,w)) = b
      rw [← hb0,hP]
      exact E.leftInverse_invFun b
    change A (ω,z,w) 1 = ℓ (z,w)
    rw [hB]
    change ℓ (line z 1, line w 1) = _
    have hl1 : ∀ v : ℂ, line v 1 = v := fun v => by simp [line]
    rw [hl1, hl1]
  have hdsymm : ∀ z w, dd f w z = dd f z w := fun z w => by
    by_cases h : z = w
    · rw [h]
    · rw [dd_of_ne' h, dd_of_ne (Ne.symm h)]
  have hsymm : EqOn ℓ (fun q => ℓ (q.2, q.1)) S := by
    have hsw : ∀ q ∈ S, (q.2, q.1) ∈ S := fun q hq => ⟨hq.2, hq.1⟩
    refine arg_lifts_eqOn hSconv.isPreconnected
      (f := fun q : ℂ × ℂ => dd f q.1 q.2) h1
      (h1.comp (continuousOn_snd.prodMk continuousOn_fst) hsw) h2 (fun q hq => ?_) hII rfl
    have h4 : ArgOf (ℓ (q.2, q.1)) (dd f q.2 q.1) := h2 _ (hsw q hq)
    rwa [hdsymm q.1 q.2] at h4
  refine ⟨⟨?_, fun z hz => ?_⟩, ⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩, fun z hz => ?_⟩
  · refine ContinuousOn.congr (f := fun z => ℓ (z, z))
      (h1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => ⟨hz, hz⟩)
      fun z hz => hL z hz z hz
  · have h4 : ArgOf (ℓ (z, z)) (dd f z z) := h2 (z, z) ⟨hz, hz⟩
    rw [dd_self] at h4
    change ArgOf (L (ω,z,z)) (deriv f z)
    rwa [hL z hz z hz]
  · exact ContinuousOn.congr (f := ℓ) (h1.mono fun q hq => ⟨hq.1, hq.2.1⟩)
      fun q hq => hL _ hq.1 _ hq.2.1
  · have h4 : ArgOf (ℓ (z, w)) (dd f z w) := h2 (z, w) ⟨hz, hw⟩
    rw [dd_of_ne' hzw] at h4
    change ArgOf (L (ω,z,w)) ((f w - f z)/(w-z))
    rwa [hL z hz w hw]
  · change L (ω,z,w) = L (ω,w,z)
    rw [hL z hz w hw, hL w hw z hz]
    exact hsymm (x := (z, w)) ⟨hz, hw⟩
  · have h4 : ContinuousAt ℓ (z, z) := h1.continuousAt ((hO.prod hO).mem_nhds ⟨hz, hz⟩)
    have h5 : Tendsto (fun w => ℓ (z, w)) (𝓝 z) (𝓝 (ℓ (z, z))) :=
      Tendsto.comp (f := fun w : ℂ => (z, w)) (g := ℓ) h4
        (Continuous.tendsto (Continuous.prodMk continuous_const continuous_id) z)
    change Tendsto (fun w => L (ω,z,w)) (𝓝[≠] z) (𝓝 (L (ω,z,z)))
    rw [hL z hz z hz]
    refine (h5.mono_left nhdsWithin_le_nhds).congr' ?_
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (hO.mem_nhds hz)
      fun w hw => (hL z hz w hw).symm)

end IGBlueprint.Lib.N27_3
