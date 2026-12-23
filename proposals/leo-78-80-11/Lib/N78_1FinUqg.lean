import IGBlueprint.Lib.N78_1FinUqf

/-! Join of node 78.1, taken over from `proposals/open-pieces/78.1/CutUnique.lean` of the other group, l. 5219 to 6213, text and names unchanged, over the common
words `N78_1FinWrd`. -/

section
/-! The edge angle of a marked cut: `diskLift` has a limit at every height of the outer edge,
`edgeAngle` is strictly increasing, and the receivers are connected and relatively open.
The proofs are us. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace AnnularCut

open Metric

private theorem mem_ring {I : AnnularCut} {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ ring I.modulus := by
  have h : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
    rw [Complex.norm_exp]
    simp
  refine ⟨?_, ?_⟩
  · rw [h]
    exact Real.exp_lt_exp.2 (by linarith [hw.1])
  · rw [h]
    exact Real.exp_lt_one_iff.2 (by linarith [hw.2])

private theorem zero_mem_fill (I : AnnularCut) (hI : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, hgen, hstub, -⟩ := hI.2.2.2.2.2.2.2.1
  have hg := hgen I.time
  set f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (I.time + Real.log t)) with hf
  have hcont : ContinuousOn f unitInterval := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have hf0 : f 0 = pt 0 := by simp [hf]
      rw [ContinuousWithinAt, hf0]
      have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun t : ℝ => I.time + Real.log t) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        have h3 : Tendsto (fun t : ℝ => pt (e.η (I.time + Real.log t))) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (hg.1.comp h2)
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hf, not_le.2 (show (0 : ℝ) < s from hs)]
      have h4 : unitInterval ⊆ insert (0 : ℝ) (Ioi 0) := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ h1
      rw [← hf0]
      exact tendsto_pure_nhds f 0
    · have hlog : ContinuousWithinAt (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) t :=
        (continuousAt_const.add (Real.continuousAt_log h0.ne')).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) (Iic I.time) :=
        fun s hs => by
          have := Real.log_nonpos hs.1.le hs.2
          show I.time + Real.log s ≤ I.time
          linarith
      have h1 : ContinuousWithinAt (fun s : ℝ => pt (e.η (I.time + Real.log s))) (Ioc 0 1) t :=
        OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (hg.2.2.1 _ (hmaps ⟨h0, ht.2⟩)) hlog hmaps)
      have h2 : ContinuousWithinAt f (Ioc 0 1) t :=
        h1.congr (fun s hs => by simp [hf, not_le.2 hs.1]) (by simp [hf, not_le.2 h0])
      refine h2.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
  have h0 : pt 0 ∈ I.stub.trace := by
    have h : I.stub = Curve.ofFun f := hstub
    rw [h, IGBlueprint.Lib.N30_2Trace.trace_ofFun hcont]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hf]⟩
  intro hc
  exact (connectedComponentIn_subset _ _ hc) h0

private theorem pole_not_mem_region (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  refine h1 (Or.inl ?_)
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hI.1.1⟩

/-- What the edge argument needs from `diskLog`. -/
private theorem diskLog_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ I.diskLog I.openStrip ∧
    (∀ w ∈ I.openStrip, ‖I.diskLog w‖ < 1 ∧ I.diskLog w ≠ 0) ∧
    (∀ w1 ∈ I.openStrip, ∀ w2 ∈ I.openStrip, I.diskLog w1 = I.diskLog w2 →
      Complex.exp (w1 - (I.modulus : ℂ)) = Complex.exp (w2 - (I.modulus : ℂ))) := by
  have hzero := zero_mem_fill I hI
  have hpole := pole_not_mem_region I hI
  have hgood := hI.1
  have hchart0 : I.outer.diskChart (pt 0) = pt 0 := hgood.2.2.1
  have hchart : Extended I.outer.diskChart disc I.outer.region := hgood.2.2.2.1
  have hmap : Extended I.map (pt '' ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨-, -, hbij, -, hdiff⟩ := hchart.1
  obtain ⟨-, -, hbij', -, hdiff'⟩ := hmap.1
  set g : ℂ → ℂ := localCoord I.outer.diskChart with hgdef
  have hpt : ∀ v ∈ D, pt v ∈ disc := fun v hv => ⟨v, hv, rfl⟩
  have hfin : ∀ x ∈ I.outer.region, pt (value x) = x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe z => rfl
  have hne : ∀ x ∈ I.outer.region, x ≠ pole := fun x hx h => hpole (h ▸ hx)
  have hgpt : ∀ v ∈ D, pt (g v) = I.outer.diskChart (pt v) := fun v hv =>
    hfin _ (hbij.mapsTo (hpt v hv))
  have hginj : InjOn g D := by
    intro a ha b hb hab
    have h : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by
      rw [← hgpt a ha, ← hgpt b hb, hab]
    exact OnePoint.coe_injective (hbij.injOn (hpt a ha) (hpt b hb) h)
  have hgd : DifferentiableOn ℂ g D := fun v hv =>
    (hdiff v (hpt v hv) (hne _ (hbij.mapsTo (hpt v hv)))).differentiableWithinAt
  set x : ℂ → Sph := fun w => I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) with hxdef
  have hxr : ∀ w ∈ I.openStrip, x w ∈ I.region := fun w hw =>
    hbij'.mapsTo ⟨_, mem_ring hw, rfl⟩
  have hsurj : ∀ w ∈ I.openStrip, value (x w) ∈ g '' D := by
    intro w hw
    have h1 := (hxr w hw).1
    obtain ⟨p, ⟨v, hv, rfl⟩, hp⟩ := hbij.surjOn h1
    exact ⟨v, hv, by show value (I.outer.diskChart (pt v)) = value (x w); rw [hp]⟩
  have hlog : ∀ w ∈ I.openStrip, I.diskLog w = Function.invFunOn g D (value (x w)) := by
    intro w hw
    have h1 := (hxr w hw).1
    have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = x w := by
      obtain ⟨p, hp, h⟩ := hbij.surjOn h1
      exact ⟨p, hp, h⟩
    have hsp := Classical.epsilon_spec hex
    set p := Classical.epsilon (fun p => p ∈ disc ∧ I.outer.diskChart p = x w) with hpdef
    obtain ⟨v, hv, hvp⟩ := hsp.1
    have h2 : I.diskLog w = v := by
      show value (InverseOn I.outer.diskChart disc (pt (value (x w)))) = v
      rw [hfin _ h1]
      show value p = v
      rw [← hvp]
      rfl
    have h3 : g v = value (x w) := by
      show value (I.outer.diskChart (pt v)) = value (x w)
      rw [hvp, hsp.2]
    rw [h2, ← h3]
    exact (hginj.leftInvOn_invFunOn hv).symm
  have hmem : ∀ w ∈ I.openStrip, I.diskLog w ∈ D ∧ g (I.diskLog w) = value (x w) := by
    intro w hw
    rw [hlog w hw]
    exact ⟨Function.invFunOn_mem (hsurj w hw), Function.invFunOn_eq (hsurj w hw)⟩
  refine ⟨?_, ?_, ?_⟩
  · have hinv := IGBlueprint.Lib.N28_2.differentiableOn_invFunOn_ball hgd hginj
    have hf : DifferentiableOn ℂ (fun w => value (x w)) I.openStrip := by
      intro w hw
      have h1 : DifferentiableAt ℂ (localCoord I.map) (Complex.exp (w - (I.modulus : ℂ))) :=
        hdiff' _ ⟨_, mem_ring hw, rfl⟩ (hne _ (hxr w hw).1)
      have h2 : DifferentiableAt ℂ (fun w => Complex.exp (w - (I.modulus : ℂ))) w :=
        (differentiableAt_id.sub_const _).cexp
      exact (h1.comp w h2).differentiableWithinAt
    exact (hinv.comp hf hsurj).congr hlog
  · intro w hw
    refine ⟨by simpa [D] using (hmem w hw).1, fun h0 => ?_⟩
    have h1 := (hmem w hw).2
    rw [h0] at h1
    have h2 : x w = pt 0 := by
      have h3 : pt (g 0) = pt 0 := by
        rw [hgpt 0 (by simp [D]), hchart0]
      rw [← hfin _ (hxr w hw).1, ← h1]
      exact h3
    exact (hxr w hw).2 (by rw [h2]; exact hzero)
  · intro w1 h1 w2 h2 h
    have h3 : value (x w1) = value (x w2) := by
      rw [← (hmem w1 h1).2, ← (hmem w2 h2).2, h]
    have h4 : x w1 = x w2 := by
      rw [← hfin _ (hxr w1 h1).1, ← hfin _ (hxr w2 h2).1, h3]
    exact OnePoint.coe_injective (hbij'.injOn ⟨_, mem_ring h1, rfl⟩ ⟨_, mem_ring h2, rfl⟩ h4)

private theorem isOpen_openStrip (I : AnnularCut) : IsOpen I.openStrip :=
  isOpen_Ioo.preimage Complex.continuous_re

private theorem edge_neBot (I : AnnularCut) (hm : 0 < I.modulus) (y : ℝ) :
    (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
  simpa using hm.le

/-- A holomorphic logarithm of a nonvanishing function on the strip, tending to 0 at `modulus`. -/
private theorem exists_strip_log (I : AnnularCut) (hm : 0 < I.modulus)
    (hd : DifferentiableOn ℂ I.diskLog I.openStrip)
    (hne : ∀ w ∈ I.openStrip, I.diskLog w ≠ 0)
    (h1 : Tendsto I.diskLog (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1)) :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
      Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  set m := I.modulus with hmdef
  set c : ℂ := (m : ℂ) / π * Complex.I with hc
  have hmpos : (0 : ℝ) < m / π := div_pos hm Real.pi_pos
  set φ : ℂ → ℂ := fun u => (m : ℂ) / 2 + c * Complex.log ((1 + u) / (1 - u)) with hφ
  set ψ : ℂ → ℂ := fun w => (Complex.exp ((w - (m : ℂ) / 2) / c) - 1) /
    (Complex.exp ((w - (m : ℂ) / 2) / c) + 1) with hψ
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hden : ∀ u ∈ ball (0 : ℂ) 1, 1 - u ≠ 0 := fun u hu h => by
    have : u = 1 := (sub_eq_zero.1 h).symm
    simp [this] at hu
  have hre : ∀ u ∈ ball (0 : ℂ) 1, 0 < ((1 + u) / (1 - u)).re := by
    intro u hu
    have hu1 : Complex.normSq u < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have : ‖u‖ < 1 := by simpa using hu
      nlinarith [norm_nonneg u]
    have hpos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.2 (hden u hu)
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ hpos
    rw [Complex.normSq_apply] at hu1
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    nlinarith
  have hcim : ∀ z : ℂ, (c * z).re = -(m / π) * z.im := by
    intro z
    have h : c = ((m / π : ℝ) : ℂ) * Complex.I := by
      rw [hc]
      push_cast
      rfl
    rw [h]
    simp [Complex.mul_re]
  have hφmem : ∀ u ∈ ball (0 : ℂ) 1, φ u ∈ I.openStrip := by
    intro u hu
    have harg : |(Complex.log ((1 + u) / (1 - u))).im| < π / 2 := by
      rw [Complex.log_im]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre u hu))
    have h : (φ u).re = m / 2 - (m / π) * (Complex.log ((1 + u) / (1 - u))).im := by
      simp only [hφ]
      rw [Complex.add_re, hcim]
      simp
      ring
    have h2 : (m / π) * (π / 2) = m / 2 := by
      have := Real.pi_ne_zero
      field_simp
    obtain ⟨ha, hb⟩ := abs_lt.1 harg
    have h3 := mul_lt_mul_of_pos_left hb hmpos
    have h4 := mul_lt_mul_of_pos_left ha hmpos
    rw [mul_neg] at h4
    refine ⟨?_, ?_⟩
    · show 0 < (φ u).re
      linarith
    · show (φ u).re < m
      linarith
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro u hu
    have h1' : DifferentiableAt ℂ (fun u : ℂ => (1 + u) / (1 - u)) u :=
      ((differentiableAt_const 1).add differentiableAt_id).div
        ((differentiableAt_const 1).sub differentiableAt_id) (hden u hu)
    have h2' : DifferentiableAt ℂ φ u :=
      ((h1'.clog (Or.inl (hre u hu))).const_mul c).const_add _
    exact h2'.differentiableWithinAt
  have hψ1 : ∀ w ∈ I.openStrip, Complex.exp ((w - (m : ℂ) / 2) / c) + 1 ≠ 0 ∧
      ψ w ∈ ball (0 : ℂ) 1 ∧ φ (ψ w) = w := by
    intro w hw
    set s : ℂ := (w - (m : ℂ) / 2) / c with hs
    have hsim : |s.im| < π / 2 := by
      have h : w.re - m / 2 = -(m / π) * s.im := by
        rw [← hcim, hs, mul_div_cancel₀ _ hc0]
        simp
      have h2 : (m / π) * (π / 2) = m / 2 := by
        have := Real.pi_ne_zero
        field_simp
      have h3 : (m / π) * |s.im| < (m / π) * (π / 2) := by
        rw [h2, ← abs_of_pos hmpos, ← abs_mul, abs_lt]
        have hw1 : 0 < w.re := hw.1
        have hw2 : w.re < m := hw.2
        constructor <;> linarith
      exact lt_of_mul_lt_mul_left h3 hmpos.le
    have hE : 0 < (Complex.exp s).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hsim))
    have h1' : Complex.exp s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    refine ⟨h1', ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      show ‖(Complex.exp s - 1) / (Complex.exp s + 1)‖ < 1
      rw [norm_div, div_lt_one (norm_pos_iff.2 h1')]
      have h : ‖Complex.exp s - 1‖ ^ 2 < ‖Complex.exp s + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
          Complex.sub_im]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
    · have h2' : (1 + ψ w) / (1 - ψ w) = Complex.exp s := by
        have h3 : ψ w = (Complex.exp s - 1) / (Complex.exp s + 1) := rfl
        have h4 : 1 + ψ w = 2 * Complex.exp s / (Complex.exp s + 1) := by
          rw [h3]
          field_simp
          ring
        have h5 : 1 - ψ w = 2 / (Complex.exp s + 1) := by
          rw [h3]
          field_simp
          ring
        rw [h4, h5]
        field_simp
      have h6 : Complex.log (Complex.exp s) = s := by
        obtain ⟨ha, hb⟩ := abs_lt.1 hsim
        exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      show (m : ℂ) / 2 + c * Complex.log ((1 + ψ w) / (1 - ψ w)) = w
      rw [h2', h6, hs, mul_div_cancel₀ _ hc0]
      ring
  have hψd : DifferentiableOn ℂ ψ I.openStrip := by
    intro w hw
    have h2' : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((w - (m : ℂ) / 2) / c)) w :=
      ((differentiableAt_id.sub_const _).div_const c).cexp
    exact ((h2'.sub_const 1).div (h2'.add_const 1) (hψ1 w hw).1).differentiableWithinAt
  set a : ℂ := I.diskLog (φ 0) with ha
  have ha0 : a ≠ 0 := hne _ (hφmem 0 (by simp))
  set h : ℂ → ℂ := fun u => I.diskLog (φ u) / a with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (hd.comp hφd hφmem).div_const a
  obtain ⟨L, hLd, -, hL⟩ := IGBlueprint.Lib.N21_3.exists_log_ball hhd
    (fun u hu => div_ne_zero (hne _ (hφmem u hu)) ha0) (div_self ha0)
  set ζ₀ : ℂ → ℂ := fun w => L (ψ w) + Complex.log a with hζ₀
  have hζ₀d : DifferentiableOn ℂ ζ₀ I.openStrip :=
    (hLd.comp hψd (fun w hw => (hψ1 w hw).2.1)).add_const _
  have hexp : ∀ w ∈ I.openStrip, Complex.exp (ζ₀ w) = I.diskLog w := by
    intro w hw
    simp only [hζ₀]
    rw [Complex.exp_add, hL _ (hψ1 w hw).2.1, Complex.exp_log ha0]
    simp only [hh]
    rw [(hψ1 w hw).2.2, div_mul_cancel₀ _ ha0]
  have hbot : (𝓝[I.openStrip] (m : ℂ)).NeBot := by
    simpa [hmdef] using edge_neBot I hm 0
  have hlog : Tendsto (fun w => Complex.log (I.diskLog w)) (𝓝[I.openStrip] (m : ℂ)) (𝓝 0) := by
    simpa using h1.clog (by simp [Complex.slitPlane])
  -- near `modulus` the two logarithms differ by a constant
  have hsl : ∀ᶠ w in 𝓝[I.openStrip] (m : ℂ), I.diskLog w ∈ Complex.slitPlane :=
    h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.slitPlane]))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hsl
  set S : Set ℂ := ball (m : ℂ) r ∩ I.openStrip with hS
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_openStrip I)
  have hSc : Convex ℝ S := by
    refine (convex_ball _ _).inter ?_
    exact (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  have hSn : S ∈ 𝓝[I.openStrip] (m : ℂ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  set d : ℂ → ℂ := fun w => ζ₀ w - Complex.log (I.diskLog w) with hddef
  have hdS : DifferentiableOn ℂ d S :=
    (hζ₀d.mono inter_subset_right).sub
      ((hd.mono inter_subset_right).clog (fun w hw => hrsub hw))
  have hdexp : ∀ w ∈ S, Complex.exp (d w) = 1 := by
    intro w hw
    simp only [hddef]
    rw [Complex.exp_sub, hexp w hw.2, Complex.exp_log (hne w hw.2), div_self (hne w hw.2)]
  have hderiv : ∀ w ∈ S, deriv d w = 0 := by
    intro w hw
    have h2' : HasDerivAt d (deriv d w) w :=
      (hdS.differentiableAt (hSo.mem_nhds hw)).hasDerivAt
    have h3 : (fun z => Complex.exp (d z)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
      filter_upwards [hSo.mem_nhds hw] with z hz using hdexp z hz
    have h4 : Complex.exp (d w) * deriv d w = 0 :=
      (h2'.cexp.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const w (1 : ℂ))
    exact (mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨w₀, hw₀⟩ := hbot.nonempty_of_mem hSn
  have hconst : ∀ w ∈ S, d w = d w₀ := fun w hw =>
    hSo.is_const_of_deriv_eq_zero hSc.isPreconnected hdS hderiv hw hw₀
  set k : ℂ := d w₀ with hk
  have hk1 : Complex.exp k = 1 := hdexp w₀ hw₀
  refine ⟨fun w => ζ₀ w - k, hζ₀d.sub_const k, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hexp w hw, hk1, div_one]
  · refine hlog.congr' ?_
    filter_upwards [hSn] with w hw
    have h2' := hconst w hw
    simp only [hddef] at h2'
    linear_combination -h2'

/-- Reflection at the edge: near every height `edgeAngle` increases strictly and `diskLift` has a
limit within the strip. -/
private theorem edge_local (I : AnnularCut) (hI : I.marked) (y₀ : ℝ) :
    (StrictMonoOn I.edgeAngle (Ioo (y₀ - min I.modulus 1) (y₀ + min I.modulus 1)) ∧
      ∀ t ∈ Ioo (y₀ - min I.modulus 1) (y₀ + min I.modulus 1), ∃ L : ℂ,
        Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 L)) ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (y₀ : ℂ) (min I.modulus 1)) ∧
        InjOn g (ball (y₀ : ℂ) (min I.modulus 1)) ∧
        (∀ z ∈ ball (y₀ : ℂ) (min I.modulus 1), 0 < (g z).im → 0 < z.im) ∧
        (∀ z ∈ ball (y₀ : ℂ) (min I.modulus 1), 0 < z.im →
          (I.modulus : ℂ) + Complex.I * z ∈ I.openStrip ∧
          g z = -Complex.I * I.diskLift ((I.modulus : ℂ) + Complex.I * z)) ∧
        g y₀ = (I.edgeAngle y₀ : ℂ) := by
  obtain ⟨hd, hbd, hinj⟩ := diskLog_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfits : I.fits := hI.2.2.2.2.2.2.2.2
  set m := I.modulus with hmdef
  -- the logarithm chosen by `diskLift`
  have hζ : DifferentiableOn ℂ I.diskLift I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (exists_strip_log I hm hd (fun w hw => (hbd w hw).2) hfits.1)
  obtain ⟨hζd, hζe, -⟩ := hζ
  -- the modulus of `diskLog` tends to 1 on the edge
  have hper : ∀ (w : ℂ) (k : ℤ), I.diskLog (w + k * (2 * π * Complex.I)) = I.diskLog w := by
    intro w k
    have h : Complex.exp (w + k * (2 * π * Complex.I) - (I.modulus : ℂ)) =
        Complex.exp (w - (I.modulus : ℂ)) := by
      rw [show w + k * (2 * π * Complex.I) - (I.modulus : ℂ) =
        (w - (I.modulus : ℂ)) + k * (2 * π * Complex.I) by ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [diskLog, logPoint, h]
  have hnorm : ∀ y : ℝ, Tendsto (fun w => ‖I.diskLog w‖)
      (𝓝[I.openStrip] ((m : ℂ) + y * Complex.I)) (𝓝 1) := by
    intro y
    set k : ℤ := ⌊y / (2 * π)⌋ with hk
    set y' : ℝ := y - k * (2 * π) with hy'
    have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
    have hy0 : 0 ≤ y' := by
      have h := Int.floor_le (y / (2 * π))
      rw [le_div_iff₀ h2π] at h
      rw [hy', hk]
      linarith
    have hy1 : y' < 2 * π := by
      have h := Int.lt_floor_add_one (y / (2 * π))
      rw [div_lt_iff₀ h2π] at h
      rw [hy', hk]
      linarith
    have h' : Tendsto (fun w => ‖I.diskLog w‖)
        (𝓝[I.openStrip] ((m : ℂ) + y' * Complex.I)) (𝓝 1) := by
      rcases eq_or_lt_of_le hy0 with h0 | h0
      · rw [← h0]
        simpa [hmdef] using hfits.1.norm
      · obtain ⟨a, -, ha⟩ := hfits.2.2 y' ⟨h0, hy1⟩
        have h1 : ‖cis a‖ = 1 := by
          rw [cis, Complex.norm_exp_ofReal_mul_I]
        rw [← h1]
        exact ha.norm
    have hsh : Tendsto (fun w : ℂ => w + (-k : ℤ) * (2 * π * Complex.I))
        (𝓝[I.openStrip] ((m : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((m : ℂ) + y' * Complex.I)) := by
      have he : (m : ℂ) + y * Complex.I + (-k : ℤ) * (2 * π * Complex.I) =
          (m : ℂ) + y' * Complex.I := by
        rw [hy']
        push_cast
        ring
      rw [← he]
      refine ContinuousWithinAt.tendsto_nhdsWithin
        (continuous_id.add continuous_const).continuousWithinAt ?_
      intro w hw
      have h : (w + (-k : ℤ) * (2 * π * Complex.I)).re = w.re := by
        simp [Complex.mul_re]
      exact ⟨by rw [h]; exact hw.1, by rw [h]; exact hw.2⟩
    refine (h'.comp hsh).congr fun w => ?_
    simp only [Function.comp_apply, hper]
  -- reflection at each edge point
  set δ : ℝ := min m 1 with hδdef
  have hδ : 0 < δ := lt_min hm one_pos
  have hδm : δ ≤ m := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set τ : ℂ → ℂ := fun z => (m : ℂ) + Complex.I * z with hτ
  set Φ : ℂ → ℂ := fun z => -Complex.I * I.diskLift (τ z) with hΦ
  have hτre : ∀ z, (τ z).re = m - z.im := fun z => by simp [hτ, sub_eq_add_neg]
  have hτim : ∀ z, (τ z).im = z.re := fun z => by simp [hτ]
  have hU : ∀ z ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H, τ z ∈ I.openStrip := by
    intro z hz
    have h1 : 0 < z.im := hz.2
    have h2 : z.im < m := by
      have h3 : |z.im| ≤ ‖z - (y₀ : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z - (y₀ : ℂ))
      have h4 : ‖z - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hz.1
      linarith [le_abs_self z.im]
    refine ⟨?_, ?_⟩
    · show 0 < (τ z).re
      rw [hτre]
      linarith
    · show (τ z).re < I.modulus
      rw [hτre, ← hmdef]
      linarith
  have hΦim : ∀ z, (Φ z).im = -(I.diskLift (τ z)).re := fun z => by simp [hΦ]
  have hre : ∀ w ∈ I.openStrip, (I.diskLift w).re = Real.log ‖I.diskLog w‖ := by
    intro w hw
    rw [← hζe w hw, Complex.norm_exp, Real.log_exp]
  have hτd : Differentiable ℂ τ := (differentiable_id.const_mul Complex.I).const_add _
  have hdiff : DifferentiableOn ℂ Φ (ball (y₀ : ℂ) δ ∩ QuantumZipper.H) :=
    (hζd.comp hτd.differentiableOn hU).const_mul _
  have hpos : ∀ z ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H, 0 < (Φ z).im := by
    intro z hz
    have h1 := hbd _ (hU z hz)
    rw [hΦim, hre _ (hU z hz)]
    have := Real.log_neg (norm_pos_iff.2 h1.2) h1.1
    linarith
  have hΦinj : InjOn Φ (ball (y₀ : ℂ) δ ∩ QuantumZipper.H) := by
    intro a ha b hb hab
    have h1 : I.diskLift (τ a) = I.diskLift (τ b) := by
      have h2 : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
      exact mul_left_cancel₀ h2 hab
    have h3 : I.diskLog (τ a) = I.diskLog (τ b) := by
      rw [← hζe _ (hU a ha), ← hζe _ (hU b hb), h1]
    have h4 := hinj _ (hU a ha) _ (hU b hb) h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : Complex.I * (a - b) = n * (2 * π * Complex.I) := by
      have h6 : τ a - (m : ℂ) - (τ b - (m : ℂ)) = Complex.I * (a - b) := by
        simp only [hτ]
        ring
      rw [← h6, hn]
      ring
    have h7 : a - b = n * (2 * π) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      rw [h5]
      ring
    have h8 : ‖a - b‖ < 2 := by
      have h9 : ‖a - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using ha.1
      have h10 : ‖b - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hb.1
      have h11 := norm_sub_le (a - (y₀ : ℂ)) (b - (y₀ : ℂ))
      rw [sub_sub_sub_cancel_right] at h11
      linarith
    have h12 : n = 0 := by
      by_contra hn0
      have h13 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h14 : ‖a - b‖ = |(n : ℝ)| * (2 * π) := by
        rw [h7]
        simp [abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [h12] at h7
    exact sub_eq_zero.1 (by simpa using h7)
  have hlim : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ),
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H ∩ ball (y₀ : ℂ) δ] (t : ℂ)) (𝓝 0) := by
    intro t _
    have h1 : Tendsto τ (𝓝[QuantumZipper.H ∩ ball (y₀ : ℂ) δ] (t : ℂ))
        (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) := by
      have h2 : τ (t : ℂ) = (m : ℂ) + t * Complex.I := by
        simp only [hτ]
        ring
      rw [← h2]
      refine ContinuousWithinAt.tendsto_nhdsWithin hτd.continuous.continuousWithinAt ?_
      exact fun z hz => hU z ⟨hz.2, hz.1⟩
    have h3 := ((hnorm t).comp h1).log one_ne_zero
    rw [Real.log_one] at h3
    have h4 := h3.neg
    rw [neg_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hΦim, hre _ (hU z ⟨hz.2, hz.1⟩)] <;> rfl
  have hlim' : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ),
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have h1 : ball (y₀ : ℂ) δ ∈ 𝓝 (t : ℂ) := by
      refine isOpen_ball.mem_nhds ?_
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hlim t ht
    rwa [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds h1)] at h2
  obtain ⟨g, hgd, hgeq, hgreal, hgneg, hginj⟩ :=
    IGBlueprint.Lib.N27_4.exists_schwarz_inj_extension_of_im_zero hδ hdiff hpos hΦinj hlim'
  have hball : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), (t : ℂ) ∈ ball (y₀ : ℂ) δ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgat : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), DifferentiableAt ℂ g (t : ℂ) := fun t ht =>
    hgd.differentiableAt (isOpen_ball.mem_nhds (hball t ht))
  set e : ℝ → ℝ := fun t => (g (t : ℂ)).re with he
  have hed : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), HasDerivAt e (deriv g (t : ℂ)).re t := fun t ht =>
    (hgat t ht).hasDerivAt.real_of_complex
  have hder : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), 0 ≤ (deriv g (t : ℂ)).re := by
    intro t ht
    set v : ℝ → ℝ := fun s => (g ((t : ℂ) + s * Complex.I)).im with hv
    have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) + s * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (t : ℂ)
    have h2 : HasDerivAt g (deriv g (t : ℂ)) ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using (hgat t ht).hasDerivAt
    have h3 : HasDerivAt v (deriv g (t : ℂ) * Complex.I).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.comp (0 : ℝ) h1)
    have h4 : (deriv g (t : ℂ) * Complex.I).im = (deriv g (t : ℂ)).re := by simp
    rw [h4] at h3
    have h5 := h3.tendsto_slope_zero_right
    refine ge_of_tendsto h5 ?_
    have h6 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) + s * Complex.I ∈ ball (y₀ : ℂ) δ := by
      refine nhdsWithin_le_nhds (h1.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hball t ht)
    filter_upwards [h6, self_mem_nhdsWithin] with s hs hs0
    have hs' : (0 : ℝ) < s := hs0
    have h7 : (t : ℂ) + s * Complex.I ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H :=
      ⟨hs, show 0 < ((t : ℂ) + s * Complex.I).im by simpa using hs'⟩
    have h8 : 0 < v s := by
      show 0 < (g ((t : ℂ) + s * Complex.I)).im
      rw [hgeq h7]
      exact hpos _ h7
    have h9 : v 0 = 0 := by
      show (g ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0
      simpa using hgreal (t : ℂ) (hball t ht) (by simp)
    show 0 ≤ s⁻¹ • (v (0 + s) - v 0)
    rw [zero_add, h9, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs'.le) h8.le
  have hemono : MonotoneOn e (Ioo (y₀ - δ) (y₀ + δ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun t ht => (hed t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hed t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hder t (interior_subset ht))
  have heinj : InjOn e (Ioo (y₀ - δ) (y₀ + δ)) := by
    intro a ha b hb hab
    have h1 : g (a : ℂ) = g (b : ℂ) := by
      refine Complex.ext hab ?_
      rw [hgreal _ (hball a ha) (by simp), hgreal _ (hball b hb) (by simp)]
    exact_mod_cast hginj (hball a ha) (hball b hb) h1
  have hesm : StrictMonoOn e (Ioo (y₀ - δ) (y₀ + δ)) := fun a ha b hb hab =>
    lt_of_le_of_ne (hemono ha hb hab.le) fun h => hab.ne (heinj ha hb h)
  -- the limit of `diskLift` on the edge
  have hedge : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) +
      t * Complex.I))
        (𝓝 (Complex.I * g (t : ℂ))) := by
      intro t ht
      set κ : ℂ → ℂ := fun w => -Complex.I * (w - (m : ℂ)) with hκ
      have hκt : κ ((m : ℂ) + t * Complex.I) = (t : ℂ) := by
        simp only [hκ]
        linear_combination -(t : ℂ) * Complex.I_mul_I
      have hτκ : ∀ w, τ (κ w) = w := fun w => by
        simp only [hτ, hκ]
        linear_combination -(w - (m : ℂ)) * Complex.I_mul_I
      have hκc : Continuous κ := continuous_const.mul (continuous_id.sub continuous_const)
      have h2 : Tendsto (fun w => Complex.I * g (κ w))
          (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) (𝓝 (Complex.I * g (t : ℂ))) := by
        have h3 : Tendsto κ (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) (𝓝 (t : ℂ)) := by
          have h := (hκc.tendsto ((m : ℂ) + t * Complex.I)).mono_left
            (nhdsWithin_le_nhds (s := I.openStrip))
          rwa [hκt] at h
        exact ((hgat t ht).continuousAt.tendsto.comp h3).const_mul _
      refine h2.congr' ?_
      have h4 : ∀ᶠ w in 𝓝[I.openStrip] ((m : ℂ) + t * Complex.I), κ w ∈ ball (y₀ : ℂ) δ := by
        refine nhdsWithin_le_nhds (hκc.continuousAt.preimage_mem_nhds ?_)
        rw [hκt]
        exact isOpen_ball.mem_nhds (hball t ht)
      filter_upwards [h4, self_mem_nhdsWithin] with w hw hws
      have h5 : κ w ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H := by
        refine ⟨hw, ?_⟩
        have h6 : (κ w).im = m - w.re := by simp [hκ]
        show 0 < (κ w).im
        rw [h6]
        have h7 : w.re < m := hws.2
        linarith
      rw [hgeq h5]
      simp only [hΦ, hτκ]
      linear_combination -(I.diskLift w) * Complex.I_mul_I
  -- `edgeAngle` is `e`
  have heq : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), I.edgeAngle t = e t := by
    intro t ht
    have hbot := edge_neBot I hm t
    have h1 := hedge t ht
    show (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) I.diskLift).im = e t
    rw [h1.limUnder_eq]
    simp [he]
  have h0 : y₀ ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨⟨fun a ha b hb hab => ?_, fun t ht => ⟨_, hedge t ht⟩⟩, g, hgd, hginj, ?_, ?_, ?_⟩
  · rw [heq a ha, heq b hb]
    exact hesm ha hb hab
  · intro z hz h
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · exact absurd (hgneg z hz h1) (not_lt.2 h.le)
    · exact absurd (hgreal z hz h1) h.ne'
    · exact h1
  · intro z hz h
    exact ⟨hU z ⟨hz, h⟩, hgeq ⟨hz, h⟩⟩
  · rw [heq y₀ h0]
    exact Complex.ext (by simp [he]) (by simpa using hgreal _ (hball y₀ h0) (by simp))

theorem exists_edge_limit (I : AnnularCut) (hI : I.marked) (y : ℝ) : ∃ L : ℂ,
    Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 L) := by
  have hδ : 0 < min I.modulus 1 := lt_min hI.2.2.2.1 one_pos
  exact (edge_local I hI y).1.2 y ⟨by linarith, by linarith⟩

theorem edgeAngle_mono (I : AnnularCut) (hI : I.marked) : StrictMono I.edgeAngle := by
  set δ : ℝ := min I.modulus 1 with hδdef
  have hδ : 0 < δ := lt_min hI.2.2.2.1 one_pos
  have hlocal : ∀ y₀ : ℝ, StrictMonoOn I.edgeAngle (Ioo (y₀ - δ) (y₀ + δ)) := fun y₀ =>
    (edge_local I hI y₀).1.1
  intro a b hab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hn
  set s : ℝ := (b - a) / n with hs
  have hs0 : 0 < s := div_pos (by linarith) hn0
  have hsδ : s < δ := by
    rw [hs, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hstep : ∀ x : ℝ, I.edgeAngle x < I.edgeAngle (x + s) := fun x =>
    hlocal x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hmono : StrictMono (fun k : ℕ => I.edgeAngle (a + k * s)) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h : a + ((k + 1 : ℕ) : ℝ) * s = (a + k * s) + s := by
      push_cast
      ring
    simp only [h]
    exact hstep _
  have hn1 : 0 < n := by exact_mod_cast hn0
  have h := hmono hn1
  have h2 : a + (n : ℝ) * s = b := by
    rw [hs, mul_div_cancel₀ _ hn0.ne']
    ring
  simpa [h2] using h

theorem edgeAngle_continuous (I : AnnularCut) (hI : I.marked) : Continuous I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set line : ℝ → ℂ := fun y => (I.modulus : ℂ) + y * Complex.I with hline
  have hlc : Continuous line :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hsub : range line ⊆ closure I.openStrip := by
    rintro w ⟨y, rfl⟩
    have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simp [hline, hm.le]
  have hlim : ∀ w ∈ range line, ∃ L : ℂ, Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 L) := by
    rintro w ⟨y, rfl⟩
    exact exists_edge_limit I hI y
  exact Complex.continuous_im.comp
    ((continuousOn_extendFrom hsub hlim).comp_continuous hlc (fun y => mem_range_self y))

theorem receive_connected (I : AnnularCut) (hI : I.marked) (s : Bool) :
    IsPreconnected (I.receive s) := by
  set J : Set ℝ := {y | I.edgeAngle y - fullTurn * I.outer.offsets s ∈ I.outer.receivers s} with hJ
  have h : I.receive s = (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' J := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have hw' : (I.modulus : ℂ) + w.im * Complex.I = w := by
        have h1 : w.re = I.modulus := hw
        rw [← h1]
        exact Complex.re_add_im w
      exact ⟨w.im, hz, by simp only [hw']⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨_, by simp, rfl⟩, ?_⟩
      have h1 : (value (pt ((I.modulus : ℂ) + y * Complex.I))).im = y := by
        show ((I.modulus : ℂ) + y * Complex.I).im = y
        simp
      rw [h1]
      exact hy
  rw [h]
  have hmono : Monotone (fun y => I.edgeAngle y - fullTurn * I.outer.offsets s) := fun a b hab =>
    sub_le_sub_right ((edgeAngle_mono I hI).monotone hab) _
  have hJc : J.OrdConnected := (ordConnected_Ioo : (I.outer.receivers
      s).OrdConnected).preimage_mono hmono
  exact hJc.isPreconnected.image _ (OnePoint.continuous_coe.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn

theorem receive_relOpen (I : AnnularCut) (hI : I.marked) (s : Bool) :
    ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcont : Continuous I.edgeAngle := edgeAngle_continuous I hI
  set J : Set ℝ := {y | I.edgeAngle y - fullTurn * I.outer.offsets s ∈ I.outer.receivers s} with hJ
  have hJo : IsOpen J :=
    (isOpen_Ioo : IsOpen (I.outer.receivers s)).preimage (hcont.sub continuous_const)
  refine ⟨pt '' (Complex.im ⁻¹' J),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (hJo.preimage Complex.continuous_im), ?_⟩
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨⟨w, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
  · rintro ⟨⟨w, hw, rfl⟩, ⟨w', hw', h⟩⟩
    exact ⟨⟨w', hw', h⟩, hw⟩

/-- A continuous `φ` with `exp φ = 1` is constant on a preconnected open set. -/
private theorem const_of_exp_eq_one {V : Set ℂ} (hVc : IsPreconnected V) {φ : ℂ → ℂ}
    (hc : ContinuousOn φ V) (h1 : ∀ z ∈ V, Complex.exp (φ z) = 1) {x y : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) : φ x = φ y := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
  have hl : IsLocallyConstant (V.restrict φ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have h2 : ∀ᶠ b in 𝓝 a, ‖V.restrict φ b - V.restrict φ a‖ < 1 := by
      have h3 := (continuousOn_iff_continuous_restrict.1 hc).tendsto a
      exact (Metric.tendsto_nhds.1 h3 1 one_pos).mono fun b hb => by rwa [← dist_eq_norm]
    refine h2.mono fun b hb => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp (φ b - φ a) = 1 by rw [Complex.exp_sub, h1 _ b.2, h1 _ a.2, div_one])
    have h4 : n = 0 := by
      have h5 : ‖(n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)‖ < 1 := by rwa [← hn]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h5
      have h6 : |(n:ℝ)| < 1 := by
        nlinarith [abs_nonneg (n:ℝ), Real.pi_gt_three]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- The disk angle of the outer edge gains one turn over one turn. -/
theorem edgeAngle_one (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    I.edgeAngle (y + 2 * π) = I.edgeAngle y + 2 * π := by
  obtain ⟨hd, hbd, hinj⟩ := diskLog_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfits : I.fits := hI.2.2.2.2.2.2.2.2
  have hζ : DifferentiableOn ℂ I.diskLift I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (exists_strip_log I hm hd (fun w hw => (hbd w hw).2) hfits.1)
  obtain ⟨hζd, hζe, -⟩ := hζ
  set P : ℂ := 2 * π * Complex.I with hP
  have hPre : ∀ w : ℂ, (w + P).re = w.re := fun w => by simp [hP]
  have shift : ∀ w ∈ I.openStrip, w + P ∈ I.openStrip := fun w hw => by
    show (w + P).re ∈ Ioo 0 I.modulus
    rw [hPre]; exact hw
  have hper : ∀ w : ℂ, I.diskLog (w + P) = I.diskLog w := by
    intro w
    have h : Complex.exp (w + P - (I.modulus : ℂ)) = Complex.exp (w - (I.modulus : ℂ)) := by
      rw [show w + P - (I.modulus : ℂ) = (w - (I.modulus : ℂ)) + P by ring, hP,
        Complex.exp_periodic]
    simp only [diskLog, logPoint, h]
  set F : ℂ → ℂ := fun w => I.diskLift (w + P) - I.diskLift w with hF
  have Fc : ContinuousOn F I.openStrip :=
    (hζd.continuousOn.comp (continuous_id.add continuous_const).continuousOn shift).sub
      hζd.continuousOn
  have Fe : ∀ w ∈ I.openStrip, Complex.exp (F w) = 1 := by
    intro w hw
    show Complex.exp (I.diskLift (w + P) - I.diskLift w) = 1
    rw [Complex.exp_sub, hζe _ (shift w hw), hζe w hw, hper, div_self (hbd w hw).2]
  have conv : Convex ℝ I.openStrip := (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  set w0 : ℂ := ((I.modulus / 2 : ℝ) : ℂ) with hw0
  have hw0m : w0 ∈ I.openStrip := by
    show w0.re ∈ Ioo 0 I.modulus
    rw [hw0, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (Fe w0 hw0m)
  have const : ∀ w ∈ I.openStrip, I.diskLift (w + P) = I.diskLift w + (n : ℂ) * P := by
    intro w hw
    have h := const_of_exp_eq_one conv.isPreconnected Fc Fe hw hw0m
    rw [hn] at h
    have h' : I.diskLift (w + P) - I.diskLift w = (n : ℂ) * P := h
    rw [← h']; ring
  have edge : ∀ t : ℝ, I.edgeAngle (t + 2 * π) = I.edgeAngle t + 2 * π * n := by
    intro t
    haveI := edge_neBot I hm t
    haveI := edge_neBot I hm (t + 2 * π)
    obtain ⟨L, hL⟩ := exists_edge_limit I hI t
    obtain ⟨L', hL'⟩ := exists_edge_limit I hI (t + 2 * π)
    have move : Tendsto (fun w : ℂ => w + P) (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + (t + 2 * π : ℝ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => shift w hw⟩
      have e : (I.modulus : ℂ) + (t + 2 * π : ℝ) * Complex.I
          = (I.modulus : ℂ) + t * Complex.I + P := by
        rw [hP]; push_cast; ring
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have t1 : Tendsto (fun w => I.diskLift (w + P))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 L') := hL'.comp move
    have t2 : Tendsto (fun w => I.diskLift (w + P))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 (L + (n : ℂ) * P)) :=
      (hL.add_const _).congr' (eventually_mem_nhdsWithin.mono fun w hw => (const w hw).symm)
    have e := tendsto_nhds_unique t1 t2
    have a1 : I.edgeAngle t = L.im := by unfold edgeAngle; rw [hL.limUnder_eq]
    have a2 : I.edgeAngle (t + 2 * π) = L'.im := by unfold edgeAngle; rw [hL'.limUnder_eq]
    rw [a1, a2, e, hP]
    simp
    ring
  have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have n0 : 0 < n := by
    have h := edgeAngle_mono I hI (show (0 : ℝ) < 0 + 2 * π by linarith)
    rw [edge 0] at h
    have h' : (0 : ℝ) < (n : ℝ) := by
      refine lt_of_mul_lt_mul_left ?_ h2π.le
      rw [mul_zero]; linarith
    exact_mod_cast h'
  have n1 : n = 1 := by
    by_contra hne
    have n2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
    set φ := I.edgeAngle with hφ
    have big : φ 0 + 2 * π < φ (0 + 2 * π) := by
      rw [edge 0]
      nlinarith
    have mem : φ 0 + 2 * π ∈ Ioo (φ 0) (φ (0 + 2 * π)) := ⟨by linarith, big⟩
    obtain ⟨y1, hy1, hφ1⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 0 + 2 * π by linarith)
      (edgeAngle_continuous I hI).continuousOn mem
    rw [zero_add] at hy1
    obtain ⟨-, g0, g0d, g0i, -, g0v, g0c⟩ := edge_local I hI 0
    obtain ⟨-, g1, g1d, g1i, g1u, g1v, g1c⟩ := edge_local I hI y1
    set δ := min I.modulus 1 with hδ
    set r := min δ (min (y1 / 2) ((2 * π - y1) / 2)) with hr
    have r0 : 0 < r := lt_min (lt_min hm one_pos)
      (lt_min (by linarith [hy1.1]) (by linarith [hy1.2]))
    have rδ : r ≤ δ := min_le_left _ _
    have r1 : r ≤ y1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have r2 : r ≤ (2 * π - y1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have opn : ∀ (g : ℂ → ℂ) (c : ℝ), DifferentiableOn ℂ g (ball (c : ℂ) δ) →
        InjOn g (ball (c : ℂ) δ) → g '' ball (c : ℂ) r ∈ 𝓝 (g c) := by
      intro g c gd gi
      have hc : (c : ℂ) ∈ ball (c : ℂ) δ := mem_ball_self (r0.trans_le rδ)
      rcases (gd.analyticAt (isOpen_ball.mem_nhds hc)).eventually_constant_or_nhds_le_map_nhds
        with h | h
      · exfalso
        have h1 : ∀ᶠ z in 𝓝[≠] (c : ℂ), g z = g c ∧ z ∈ ball (c : ℂ) δ :=
          nhdsWithin_le_nhds (h.and (isOpen_ball.mem_nhds hc))
        obtain ⟨z, hz, hz'⟩ := (h1.and self_mem_nhdsWithin).exists
        exact hz' (gi hz.2 hc hz.1)
      · exact h (image_mem_map (ball_mem_nhds _ r0))
    have V0 := opn g0 0 g0d g0i
    have V1 := opn g1 y1 g1d g1i
    have c1 : g1 y1 = g0 ((0 : ℝ) : ℂ) + (2 * π : ℝ) := by
      rw [g1c, g0c, hφ1]; push_cast; ring
    have h0d : (((0 : ℝ) : ℂ)) ∈ ball (((0 : ℝ) : ℂ)) δ := mem_ball_self (r0.trans_le rδ)
    have up : Tendsto (fun s : ℝ => g0 ((s : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (g0 ((0 : ℝ) : ℂ))) := by
      have h1 : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) := by
        have hc : Continuous fun s : ℝ => (s : ℂ) * Complex.I := by fun_prop
        have e : ((0 : ℝ) : ℂ) * Complex.I = ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero, zero_mul]
        have h := hc.tendsto (0 : ℝ)
        rw [e] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact (g0d.differentiableAt (isOpen_ball.mem_nhds h0d)).continuousAt.tendsto.comp h1
    have e1 : ∀ᶠ s : ℝ in 𝓝[>] 0, g0 ((s : ℂ) * Complex.I) + (2 * π : ℝ) ∈ g1 '' ball (y1 : ℂ) r := by
      refine (up.add_const _).eventually ?_
      rw [← c1]; exact V1
    have e2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r := nhdsWithin_le_nhds (Iio_mem_nhds r0)
    obtain ⟨s, ⟨⟨z1, hz1, hz1e⟩, sr⟩, s0⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    have s0' : (0 : ℝ) < s := s0
    set z0 : ℂ := (s : ℂ) * Complex.I with hz0
    have z0r : ‖z0‖ < r := by
      rw [hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg s0'.le]
      exact sr
    have z0b : z0 ∈ ball (((0 : ℝ) : ℂ)) δ := by
      rw [Complex.ofReal_zero, mem_ball_zero_iff]
      exact z0r.trans_le rδ
    have z0i : 0 < z0.im := by simpa [hz0] using s0'
    obtain ⟨w0s, v0⟩ := g0v z0 z0b z0i
    have p0 : 0 < (g0 z0).im := by
      have h1 := hbd _ w0s
      have h2 := Real.log_neg (norm_pos_iff.2 h1.2) h1.1
      rw [← hζe _ w0s, Complex.norm_exp, Real.log_exp] at h2
      rw [v0]
      simpa using h2
    have z1b : z1 ∈ ball (y1 : ℂ) δ := ball_subset_ball rδ hz1
    have z1i : 0 < z1.im := by
      refine g1u z1 z1b ?_
      rw [hz1e]
      simpa using p0
    obtain ⟨w1s, v1⟩ := g1v z1 z1b z1i
    have lifts : I.diskLift ((I.modulus : ℂ) + Complex.I * z1)
        = I.diskLift ((I.modulus : ℂ) + Complex.I * z0) + P := by
      have h : -Complex.I * I.diskLift ((I.modulus : ℂ) + Complex.I * z1)
          = -Complex.I * I.diskLift ((I.modulus : ℂ) + Complex.I * z0) + (2 * π : ℝ) := by
        rw [← v1, ← v0]; exact hz1e
      rw [hP]
      push_cast at h
      linear_combination Complex.I * h + (I.diskLift ((I.modulus : ℂ) + Complex.I * z1)
        - I.diskLift ((I.modulus : ℂ) + Complex.I * z0)) * Complex.I_mul_I
    have dl : I.diskLog ((I.modulus : ℂ) + Complex.I * z1)
        = I.diskLog ((I.modulus : ℂ) + Complex.I * z0) := by
      rw [← hζe _ w1s, ← hζe _ w0s, lifts, hP, Complex.exp_periodic]
    have h3 := hinj _ w1s _ w0s dl
    rw [add_sub_cancel_left, add_sub_cancel_left] at h3
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 : z1 - z0 = (k : ℂ) * (2 * π) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      rw [mul_sub, hk]; ring
    have h5 : ‖z1 - (y1 : ℂ)‖ < r := by
      rw [← dist_eq_norm]; exact mem_ball.1 hz1
    have h6 : ‖(k : ℂ) * (2 * π) - (y1 : ℂ)‖ < 2 * r := by
      have e : (k : ℂ) * (2 * π) - (y1 : ℂ) = (z1 - (y1 : ℂ)) - z0 := by rw [← h4]; ring
      rw [e]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h7 : |(k : ℝ) * (2 * π) - y1| < 2 * r := by
      have e : (k : ℂ) * (2 * π) - (y1 : ℂ) = (((k : ℝ) * (2 * π) - y1 : ℝ) : ℂ) := by push_cast; ring
      rwa [e, Complex.norm_real, Real.norm_eq_abs] at h6
    obtain ⟨h8, h9⟩ := abs_lt.1 h7
    have k0 : (0 : ℝ) < k := by
      refine lt_of_mul_lt_mul_right ?_ h2π.le
      rw [zero_mul]; linarith
    have k1 : (k : ℝ) < 1 := by
      refine lt_of_mul_lt_mul_right ?_ h2π.le
      rw [one_mul]; linarith
    have k0' : 0 < k := by exact_mod_cast k0
    have k1' : k < 1 := by exact_mod_cast k1
    omega
  rw [edge y, n1, Int.cast_one, mul_one]

end AnnularCut

namespace E3

theorem edgeTurn : EdgeTurn := by
  intro I hI y k
  have one : ∀ t : ℝ, I.edgeAngle (t + fullTurn) = I.edgeAngle t + fullTurn := fun t =>
    AnnularCut.edgeAngle_one I hI t
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
      have e : y + fullTurn * ((j + 1 : ℤ) : ℝ) = y + fullTurn * ((j : ℤ) : ℝ) + fullTurn := by
        push_cast; ring
      rw [e, one, ih]
      push_cast; ring
  | pred j ih =>
      have e : y + fullTurn * ((-j : ℤ) : ℝ)
          = y + fullTurn * ((-j - 1 : ℤ) : ℝ) + fullTurn := by
        push_cast; ring
      rw [e, one] at ih
      have h : I.edgeAngle (y + fullTurn * ((-j - 1 : ℤ) : ℝ))
          = I.edgeAngle y + fullTurn * ((-j : ℤ) : ℝ) - fullTurn := by rw [← ih]; ring
      rw [h]
      push_cast; ring

/-- `CutUnique` from the one remaining part. -/
theorem cutUnique_of_liftShift (hL : LiftShift) : CutUnique :=
  cutUnique_of modulusUnique driverUnique forceUnique (turnUnique_of hL edgeTurn) (pairUnique_of hL)

end E3

end IGBlueprint
end
