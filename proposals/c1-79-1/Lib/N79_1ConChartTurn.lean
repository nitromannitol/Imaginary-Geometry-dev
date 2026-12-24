import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N79_1ConTurning
import IGBlueprint.Lib.N79_1EdgeReflect

/-!
# The disk chart of the grown cut in the old strip (79.1), at the old edge

The chart `Φ` of the strip of `J` in the strip of `I` carries the branches `diskLift`, `diskTurn` of `J` to those of `I`,
and near a piece of the old edge it is, in the coordinate of the half discs, a conformal boundary chart whose argument
`θ` vanishes on the real axis.
-/

set_option autoImplicit false
noncomputable section

open Complex Set Metric Filter Topology
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.R16
open QuantumZipper.CA (schwarzReflect)
open scoped Real

namespace IGBlueprint.ChartTurn

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Tail

theorem convex_re_Ioo (m : ℝ) : Convex ℝ (re ⁻¹' Ioo 0 m) :=
  (convex_Ioo (0 : ℝ) m).linear_preimage reLm

theorem neBot_right {m : ℝ} (hm : 0 < m) : (𝓝[re ⁻¹' Ioo 0 m] (m : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun e he => ?_)
  have h1 : 0 < min e m / 2 := by have := lt_min he hm; linarith
  have h2 : min e m / 2 < m := by linarith [min_le_right e m]
  refine ⟨((m - min e m / 2 : ℝ) : ℂ), ?_, ?_⟩
  · show ((m - min e m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [ofReal_re]
    exact ⟨by linarith, by linarith⟩
  · rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, sub_sub_cancel, abs_of_pos h1]
    linarith [min_le_left e m]

/-- The two branches of `J` are those of `I` read through `Φ`, up to the argument of `Φ'`. -/
theorem chart_turn (C J : AnnularCut) (hI : C.marked) (hJ : J.marked) (ho : J.outer = C.outer) {Φ : ℂ → ℂ}
    (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ C.openStrip ∧ C.logPoint (Φ w) = J.logPoint w)
    (hlim : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (C.modulus : ℂ))) :
    DifferentiableOn ℂ Φ J.openStrip ∧ InjOn Φ J.openStrip ∧
      (∀ w ∈ J.openStrip, J.diskLift w = C.diskLift (Φ w)) ∧
      Lift J.openStrip Φ (fun w => J.diskTurn w - C.diskTurn (Φ w)) ∧
      Tendsto (fun w => J.diskTurn w - C.diskTurn (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
  have R := IGBlueprint.QGrow.read_facts C J Φ hI hJ ho hc hv
  have hd : DifferentiableOn ℂ Φ J.openStrip := IGBlueprint.Lib.N79_1RingEdge.Read.differentiableOn R
  have hi : InjOn Φ J.openStrip := IGBlueprint.Lib.N79_1RingEdge.Read.injOn R
  obtain ⟨⟨hdI, heI, h0I⟩, -, -, hLI, hTI, -, -⟩ := IGBlueprint.QLines.cut_lift hI
  obtain ⟨⟨hdJ, heJ, h0J⟩, -, -, hLJ, hTJ, -, -⟩ := IGBlueprint.QLines.cut_lift hJ
  have hmI : MapsTo Φ J.openStrip C.openStrip := fun w hw => (hv w hw).1
  have hSJ : IsOpen J.openStrip := isOpen_Ioo.preimage continuous_re
  have hSI : IsOpen C.openStrip := isOpen_Ioo.preimage continuous_re
  have ht : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝[C.openStrip] (C.modulus : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, eventually_mem_nhdsWithin.mono hmI⟩
  have : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := neBot_right hJ.2.2.2.1
  have hlog : ∀ w ∈ J.openStrip, J.diskLog w = C.diskLog (Φ w) := by
    intro w hw
    unfold diskLog
    rw [ho, (hv w hw).2]
  have heq : ∀ w ∈ J.openStrip, J.diskLift w = C.diskLift (Φ w) := by
    intro w hw
    set f : ℂ → ℂ := fun w => J.diskLift w - C.diskLift (Φ w) with hf
    have hfc : ContinuousOn f J.openStrip :=
      hdJ.continuousOn.sub (hdI.continuousOn.comp hd.continuousOn hmI)
    have hf1 : ∀ z ∈ J.openStrip, exp (f z) = 1 := by
      intro z hz
      have h1 : exp (J.diskLift z) = J.diskLog z := heJ z hz
      have h2 : exp (C.diskLift (Φ z)) = C.diskLog (Φ z) := heI _ (hmI hz)
      simp only [hf, exp_sub]
      rw [h1, hlog z hz, ← h2, div_self (exp_ne_zero _)]
    have h0 : Tendsto f (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (0 - 0)) := h0J.sub (h0I.comp ht)
    have hcon : ∀ᶠ z in 𝓝[J.openStrip] (J.modulus : ℂ), f w = f z :=
      eventually_mem_nhdsWithin.mono fun z hz =>
        IGBlueprint.Lib.N79_1.eq_of_exp_eq_one_convex (convex_re_Ioo _) hfc hf1 hz hw
    have := tendsto_nhds_unique (tendsto_const_nhds.congr' hcon) h0
    rw [sub_zero] at this
    exact sub_eq_zero.1 this
  refine ⟨hd, hi, heq, ⟨?_, fun z hz => ?_⟩, ?_⟩
  · exact hLJ.1.sub (hLI.1.comp hd.continuousOn hmI)
  · have a : ArgOf (J.diskTurn z) (deriv J.diskLift z) := hLJ.2 z hz
    have b : ArgOf (C.diskTurn (Φ z)) (deriv C.diskLift (Φ z)) := hLI.2 _ (hmI hz)
    have hΦ' : HasDerivAt Φ (deriv Φ z) z := (hd.differentiableAt (hSJ.mem_nhds hz)).hasDerivAt
    have hI' : HasDerivAt C.diskLift (deriv C.diskLift (Φ z)) (Φ z) :=
      (hdI.differentiableAt (hSI.mem_nhds (hmI hz))).hasDerivAt
    have hchain : deriv J.diskLift z = deriv C.diskLift (Φ z) * deriv Φ z := by
      have h1 : J.diskLift =ᶠ[𝓝 z] fun w => C.diskLift (Φ w) := by
        filter_upwards [hSJ.mem_nhds hz] with w hw using heq w hw
      rw [h1.deriv_eq]
      exact (hI'.comp z hΦ').deriv
    have hq : deriv Φ z = deriv J.diskLift z / deriv C.diskLift (Φ z) := by
      rw [hchain, mul_div_cancel_left₀ _ b.1]
    have hne : deriv Φ z ≠ 0 := by
      rw [hq]
      exact div_ne_zero a.1 b.1
    refine ⟨hne, ?_⟩
    have hcis : cis (J.diskTurn z - C.diskTurn (Φ z)) = cis (J.diskTurn z) / cis (C.diskTurn (Φ z)) := by
      unfold cis
      rw [← exp_sub, ofReal_sub, sub_mul]
    rw [hcis, hq, norm_div, ofReal_div, div_mul_div_comm, ← a.2, ← b.2]
  · have h := hTJ.sub (hTI.comp ht)
    rw [sub_zero] at h
    exact h

/-- **The chart near a piece of the old edge.**  In the coordinate `ζ = i w` it is a conformal boundary chart `T` whose
argument `θ` vanishes on the real axis, and the branches of `J` at `-iζ` are those of `I` at `-i T ζ`, the turn up to `θ`. -/
theorem old_edge (C J : AnnularCut) (hI : C.marked) (hJ : J.marked) (ho : J.outer = C.outer) {Φ Φc : ℂ → ℂ}
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ C.openStrip ∧ C.logPoint (Φ w) = J.logPoint w)
    (hlim : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (C.modulus : ℂ)))
    (hCl : Closes C J Φ Φc) {y0 : ℝ} (hold : ∀ᶠ y : ℝ in 𝓝 y0, (Φc (y * I)).re = 0) :
    ∃ r > 0, ∃ φ : ℂ → ℂ, IsRealBoundaryConformal φ (-y0) r ∧
      ∃ θ : ℂ → ℝ, Lift (ball ((-y0 : ℝ) : ℂ) r) (schwarzReflect φ) θ ∧
        (∀ x : ℝ, (x : ℂ) ∈ ball ((-y0 : ℝ) : ℂ) r → θ x = 0) ∧
        ∀ ζ ∈ H ∩ ball ((-y0 : ℝ) : ℂ) r,
          -I * ζ ∈ J.openStrip ∧ Φ (-I * ζ) = -I * schwarzReflect φ ζ ∧
          J.diskLift (-I * ζ) = C.diskLift (-I * schwarzReflect φ ζ) ∧
          J.diskTurn (-I * ζ) = θ ζ + C.diskTurn (-I * schwarzReflect φ ζ) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set m : ℝ := J.modulus with hmdef
  set n : ℝ := C.modulus with hndef
  set S : Set ℂ := re ⁻¹' Ioo 0 m with hSdef
  have hJS : J.openStrip = S := rfl
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_re
  have hSC : S ⊆ closedStrip m := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hc : ContinuousOn Φ J.openStrip := (hCl.cont.mono hSC).congr fun w hw => (hCl.eq hw).symm
  obtain ⟨hd, hi, hlift, hΘ, hΘ0⟩ := chart_turn C J hI hJ ho hc hv hlim
  rw [hJS] at hd hi hlift hΘ hΘ0
  have hbdry : ∀ w ∈ closedStrip m, Tendsto Φ (𝓝[S] w) (𝓝 (Φc w)) := by
    intro w hw
    refine ((hCl.cont w hw).mono hSC).tendsto.congr' ?_
    exact eventually_mem_nhdsWithin.mono fun z hz => hCl.eq hz
  obtain ⟨r1, hr1, hold'⟩ := Metric.eventually_nhds_iff.1 hold
  set r : ℝ := min r1 (m / 3) with hrdef
  set rr : ℝ := m / 3 with hrrdef
  have hr : 0 < r := lt_min hr1 (by linarith)
  have hrr : 0 < rr := by simp only [hrrdef]; linarith
  have hrm : r ≤ m / 3 := min_le_right _ _
  -- the reflection at the old edge
  have hlimL : ∀ y : ℝ, |y - y0| < r → ∃ s : ℝ, Tendsto Φ (𝓝[S] (y * I)) (𝓝 (s * I)) := by
    intro y hy
    have h0 : (Φc (y * I)).re = 0 := hold' (by rw [Real.dist_eq]; exact hy.trans_le (min_le_left _ _))
    have hw : (y : ℂ) * I ∈ closedStrip m := by
      show ((y : ℂ) * I).re ∈ Icc 0 m
      simpa using hm.le
    refine ⟨(Φc (y * I)).im, ?_⟩
    have e : Φc (y * I) = ((Φc (y * I)).im : ℂ) * I := Complex.ext (by simp [h0]) (by simp)
    rw [← e]
    exact hbdry _ hw
  obtain ⟨φL, hφL, heL, -⟩ := IGBlueprint.Lib.N79_1EdgeReflect.edge_reflect (Φ := Φ) (m := m) (y0 := y0) (r := r)
    (by linarith) hd (hi.mono inter_subset_left) (fun w hw => (hv w hw.1).1.1) hlimL
  -- the reflection at the outer edge
  set Ψ : ℂ → ℂ := fun z => (n : ℂ) - Φ (m - z) with hΨ
  have hflip : MapsTo (fun z : ℂ => (m : ℂ) - z) S S := by
    intro z hz
    show ((m : ℂ) - z).re ∈ Ioo 0 m
    rw [sub_re, ofReal_re]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hlimR : ∀ y : ℝ, |y - 0| < rr → ∃ s : ℝ, Tendsto Ψ (𝓝[S] (y * I)) (𝓝 (s * I)) := by
    intro y _
    set w : ℂ := (m : ℂ) - y * I with hw
    have hwm : w.re = m := by simp [hw]
    have hwC : w ∈ closedStrip m := by
      show w.re ∈ Icc 0 m
      rw [hwm]
      exact ⟨hm.le, le_rfl⟩
    have h0 : (Φc w).re = n := (hCl.edge w hwC).1 hwm
    refine ⟨-(Φc w).im, ?_⟩
    have h1 : Tendsto (fun z : ℂ => (m : ℂ) - z) (𝓝[S] (y * I)) (𝓝[S] w) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono hflip⟩
    have e : (n : ℂ) - Φc w = ((-(Φc w).im : ℝ) : ℂ) * I := Complex.ext (by simp [h0]) (by simp)
    rw [← e]
    exact tendsto_const_nhds.sub ((hbdry w hwC).comp h1)
  obtain ⟨φR, hφR, heR, -⟩ := IGBlueprint.Lib.N79_1EdgeReflect.edge_reflect (Φ := Ψ) (m := m) (y0 := 0) (r := rr)
    (by simp only [hrrdef]; linarith)
    ((differentiableOn_const _).sub (hd.comp ((differentiableOn_const _).sub differentiableOn_id) hflip))
    (by
      intro z hz w hw h
      have h' : Φ (m - z) = Φ (m - w) := sub_right_injective h
      exact sub_right_injective (hi (hflip hz.1) (hflip hw.1) h'))
    (fun z hz => by
      have := (hv _ (hflip hz.1)).1.2
      simp only [hΨ, sub_re, ofReal_re]
      linarith)
    hlimR
  set eL : ℂ → ℂ := fun w => -I * schwarzReflect φL (I * w) with heLdef
  set eR : ℂ → ℂ := fun w => (n : ℂ) + I * schwarzReflect φR (I * (m - w)) with heRdef
  set BL : Set ℂ := ball ((y0 : ℂ) * I) r with hBL
  set BR : Set ℂ := ball (m : ℂ) rr with hBR
  have hdistL : ∀ w : ℂ, ‖I * w - ((-y0 : ℝ) : ℂ)‖ = ‖w - (y0 : ℂ) * I‖ := by
    intro w
    have e : I * w - ((-y0 : ℝ) : ℂ) = I * (w - (y0 : ℂ) * I) := by
      push_cast
      linear_combination (y0 : ℂ) * I_sq
    rw [e, norm_mul, norm_I, one_mul]
  have hmemL : ∀ w ∈ BL, I * w ∈ ball ((-y0 : ℝ) : ℂ) r := by
    intro w hw
    rw [mem_ball, dist_eq_norm, hdistL, ← dist_eq_norm]
    exact hw
  have hmemR : ∀ w ∈ BR, I * ((m : ℂ) - w) ∈ ball ((-0 : ℝ) : ℂ) rr := by
    intro w hw
    rw [mem_ball, dist_eq_norm, neg_zero, ofReal_zero, sub_zero, norm_mul, norm_I, one_mul, norm_sub_rev,
      ← dist_eq_norm]
    exact hw
  have agreeL : ∀ w ∈ S, w ∈ BL → eL w = Φ w := by
    intro w hwS hw
    have him : 0 < (I * w).im := by simpa using hwS.1
    have h1 : schwarzReflect φL (I * w) = φL (I * w) := by
      unfold schwarzReflect
      rw [if_pos him.le]
    have h2 := heL (I * w) ⟨him, hmemL w hw⟩
    have e : -I * (I * w) = w := by linear_combination (-w) * I_sq
    rw [e] at h2
    simp only [heLdef, h1, h2]
    linear_combination (-(Φ w)) * I_sq
  have agreeR : ∀ w ∈ S, w ∈ BR → eR w = Φ w := by
    intro w hwS hw
    have him : 0 < (I * ((m : ℂ) - w)).im := by
      have := hwS.2
      simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, sub_re, ofReal_re]
      linarith
    have h1 : schwarzReflect φR (I * (m - w)) = φR (I * (m - w)) := by
      unfold schwarzReflect
      rw [if_pos him.le]
    have h2 := heR (I * (m - w)) ⟨him, hmemR w hw⟩
    have e : -I * (I * ((m : ℂ) - w)) = m - w := by linear_combination (-((m : ℂ) - w)) * I_sq
    rw [e] at h2
    have e2 : Ψ (m - w) = n - Φ w := by simp only [hΨ, sub_sub_cancel]
    rw [e2] at h2
    simp only [heRdef, h1, h2]
    linear_combination ((n : ℂ) - Φ w) * I_sq
  have hdisj : ∀ w ∈ BL, w ∉ BR := by
    intro w hw hw'
    have h1 : dist ((y0 : ℂ) * I) (m : ℂ) < r + rr :=
      (dist_triangle_left _ _ w).trans_lt (add_lt_add hw hw')
    have h2 : m ≤ dist ((y0 : ℂ) * I) (m : ℂ) := by
      rw [dist_eq_norm]
      refine le_trans ?_ (abs_re_le_norm _)
      simp [abs_of_pos hm]
    simp only [hrrdef] at h1
    linarith
  classical
  set Φe : ℂ → ℂ := fun w => if w ∈ S then Φ w else if w ∈ BL then eL w else eR w with hΦe
  have onS : ∀ w ∈ S, Φe w = Φ w := fun w hw => if_pos hw
  have onL : ∀ w ∈ BL, Φe w = eL w := by
    intro w hw
    by_cases h : w ∈ S
    · rw [onS w h, agreeL w h hw]
    · simp only [hΦe, if_neg h, if_pos hw]
  have onR : ∀ w ∈ BR, Φe w = eR w := by
    intro w hw
    by_cases h : w ∈ S
    · rw [onS w h, agreeR w h hw]
    · have h' : w ∉ BL := fun h'' => hdisj w h'' hw
      simp only [hΦe, if_neg h, if_neg h']
  have evS : ∀ w ∈ S, Φe =ᶠ[𝓝 w] Φ := fun w hw => by
    filter_upwards [hS.mem_nhds hw] with z hz using onS z hz
  have evL : ∀ w ∈ BL, Φe =ᶠ[𝓝 w] eL := fun w hw => by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz using onL z hz
  have evR : ∀ w ∈ BR, Φe =ᶠ[𝓝 w] eR := fun w hw => by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz using onR z hz
  have dL : ∀ w ∈ BL, HasDerivAt eL (deriv (schwarzReflect φL) (I * w)) w := by
    intro w hw
    have h1 : HasDerivAt (schwarzReflect φL) (deriv (schwarzReflect φL) (I * w)) (I * w) :=
      (hφL.differentiableOn_schwarzReflect.differentiableAt (isOpen_ball.mem_nhds (hmemL w hw))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => I * z) I w := by simpa using (hasDerivAt_id w).const_mul I
    refine ((h1.comp w h2).const_mul (-I)).congr_deriv ?_
    linear_combination (-(deriv (schwarzReflect φL) (I * w))) * I_sq
  have dR : ∀ w ∈ BR, HasDerivAt eR (deriv (schwarzReflect φR) (I * (m - w))) w := by
    intro w hw
    have h1 : HasDerivAt (schwarzReflect φR) (deriv (schwarzReflect φR) (I * (m - w))) (I * (m - w)) :=
      (hφR.differentiableOn_schwarzReflect.differentiableAt (isOpen_ball.mem_nhds (hmemR w hw))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => I * ((m : ℂ) - z)) (-I) w := by
      simpa using ((hasDerivAt_id w).const_sub (m : ℂ)).const_mul I
    refine (((h1.comp w h2).const_mul I).const_add (n : ℂ)).congr_deriv ?_
    linear_combination (-(deriv (schwarzReflect φR) (I * (m - w)))) * I_sq
  have hU : IsOpen (S ∪ BL ∪ BR) := (hS.union isOpen_ball).union isOpen_ball
  have hΦed : DifferentiableOn ℂ Φe (S ∪ BL ∪ BR) := by
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hw with (hw | hw) | hw
    · exact (hd.differentiableAt (hS.mem_nhds hw)).congr_of_eventuallyEq (evS w hw)
    · exact (dL w hw).differentiableAt.congr_of_eventuallyEq (evL w hw)
    · exact (dR w hw).differentiableAt.congr_of_eventuallyEq (evR w hw)
  have hne : ∀ w ∈ S ∪ BL ∪ BR, deriv Φe w ≠ 0 := by
    intro w hw
    rcases hw with (hw | hw) | hw
    · rw [(evS w hw).deriv_eq]
      exact (hΘ.2 w hw).1
    · rw [(evL w hw).deriv_eq, (dL w hw).deriv]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hφL.differentiableOn_schwarzReflect
        hφL.injOn_schwarzReflect (hmemL w hw)
    · rw [(evR w hw).deriv_eq, (dR w hw).deriv]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hφR.differentiableOn_schwarzReflect
        hφR.injOn_schwarzReflect (hmemR w hw)
  have hm0 : (m : ℂ) ∈ BR := mem_ball_self hrr
  have hy : (y0 : ℂ) * I ∈ BL := mem_ball_self hr
  have hL := IGBlueprint.Lib.N79_1.left_turn_zero (s := m) (S := n) hm (U := S ∪ BL ∪ BR) hU (Φ := Φe) hΦed hne
    (fun z h1 h2 => Or.inl (Or.inl ⟨h1, h2⟩)) (Or.inr hm0) (y0 := y0) (Or.inl (Or.inr hy))
    (fun z h1 h2 => by
      have hz : z ∈ S := ⟨h1, h2⟩
      rw [onS z hz]
      exact (hv z hz).1)
    (show InjOn Φe S from hi.congr fun z hz => (onS z hz).symm)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrr] with y hy
      have hw : (m : ℂ) + y * I ∈ BR := by
        rw [hBR, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real]
        simpa using hy
      have e : I * ((m : ℂ) - ((m : ℂ) + y * I)) = (y : ℂ) := by linear_combination (-(y : ℂ)) * I_sq
      have hb := hmemR _ hw
      rw [e] at hb
      have h0 := (hφR.im_schwarzReflect hb).2.1 (ofReal_im y)
      rw [onR _ hw]
      simp only [heRdef, e, add_re, ofReal_re, mul_re, I_re, I_im, zero_mul, one_mul, h0, sub_zero, add_zero])
    (by
      filter_upwards [Metric.ball_mem_nhds y0 hr] with y hy'
      have hw : (y : ℂ) * I ∈ BL := by
        rw [hBL, mem_ball, dist_eq_norm, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real,
          ← dist_eq_norm]
        exact hy'
      have e : I * ((y : ℂ) * I) = ((-y : ℝ) : ℂ) := by
        push_cast
        linear_combination (y : ℂ) * I_sq
      have hb := hmemL _ hw
      rw [e] at hb
      have h0 := (hφL.im_schwarzReflect hb).2.1 (ofReal_im (-y))
      rw [onL _ hw]
      simp only [heLdef, e, neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, h0, zero_sub, neg_neg])
    (Θ := fun w => J.diskTurn w - C.diskTurn (Φ w)) hΘ.1
    (fun z h1 h2 => by
      have hz : z ∈ S := ⟨h1, h2⟩
      rw [(evS z hz).deriv_eq]
      exact (hΘ.2 z hz).2.symm)
    hΘ0
  obtain ⟨e1, he1, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hL
  set T : ℂ → ℂ := schwarzReflect φL with hT
  have hTd : DifferentiableOn ℂ T (ball ((-y0 : ℝ) : ℂ) r) := hφL.differentiableOn_schwarzReflect
  have hdT : ContinuousOn (deriv T) (ball ((-y0 : ℝ) : ℂ) r) := (hTd.deriv isOpen_ball).continuousOn
  have hc0 : ((-y0 : ℝ) : ℂ) ∈ ball ((-y0 : ℝ) : ℂ) r := mem_ball_self hr
  have hslit : deriv T ((-y0 : ℝ) : ℂ) ∈ slitPlane := Or.inl (hφL.deriv_schwarzReflect_pos hc0).2
  obtain ⟨e2, he2, hsl⟩ := Metric.mem_nhds_iff.1
    ((hdT.continuousAt (isOpen_ball.mem_nhds hc0)).eventually (isOpen_slitPlane.mem_nhds hslit))
  set r' : ℝ := min r (min e1 e2) with hr'def
  have hr' : 0 < r' := lt_min hr (lt_min he1 he2)
  have hsubr : ball ((-y0 : ℝ) : ℂ) r' ⊆ ball ((-y0 : ℝ) : ℂ) r := ball_subset_ball (min_le_left _ _)
  have hφ' : IsRealBoundaryConformal φL (-y0) r' :=
    ⟨hφL.1.mono (inter_subset_inter_right _ hsubr), hφL.2.1.mono (inter_subset_inter_right _ hsubr),
      fun z hz h => hφL.2.2.1 z (hsubr hz) h, fun z hz => hφL.2.2.2.1 ⟨hz.1, hsubr hz.2⟩,
      hφL.2.2.2.2.mono (inter_subset_inter_right _ hsubr)⟩
  have hsl' : ∀ z ∈ ball ((-y0 : ℝ) : ℂ) r', deriv T z ∈ slitPlane := fun z hz =>
    hsl (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
  refine ⟨r', hr', φL, hφ', fun ζ => (deriv T ζ).arg, ⟨fun z hz => ?_, fun z hz => ?_⟩, fun x hx => ?_,
    fun ζ hζ => ?_⟩
  · exact (continuousAt_arg (hsl' z hz)).comp_continuousWithinAt ((hdT.mono hsubr) z hz)
  · exact ⟨slitPlane_ne_zero (hsl' z hz), (norm_mul_exp_arg_mul_I (deriv T z)).symm⟩
  · have h := hφL.deriv_schwarzReflect_pos (hsubr hx)
    exact arg_eq_zero_iff.2 ⟨h.2.le, h.1⟩
  · set w : ℂ := -I * ζ with hw
    have hIw : I * w = ζ := by
      rw [hw]
      linear_combination (-ζ) * I_sq
    have hdist : dist w ((y0 : ℂ) * I) < r' := by
      have := mem_ball.1 hζ.2
      rwa [dist_eq_norm, ← hIw, hdistL, ← dist_eq_norm] at this
    have hwL : w ∈ BL := hdist.trans_le (min_le_left _ _)
    have hwS : w ∈ S := by
      have h1 : w.re = ζ.im := by simp [hw]
      refine ⟨h1 ▸ hζ.1, ?_⟩
      have h2 : |w.re| ≤ dist w ((y0 : ℂ) * I) := by
        have := abs_re_le_norm (w - (y0 : ℂ) * I)
        simpa [dist_eq_norm] using this
      have h3 : dist w ((y0 : ℂ) * I) < m := by
        have : r' ≤ m / 3 := (min_le_left _ _).trans hrm
        linarith
      exact (le_abs_self _).trans_lt (h2.trans_lt h3)
    have hTζ : -I * T ζ = Φ w := by
      have h := agreeL w hwS hwL
      simpa only [heLdef, hIw] using h
    have hturn : J.diskTurn w - C.diskTurn (Φ w) = (deriv Φe w).arg :=
      hsub ⟨hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hwS⟩
    rw [(evL w hwL).deriv_eq, (dL w hwL).deriv, hIw] at hturn
    refine ⟨hwS, hTζ.symm, ?_, ?_⟩
    · rw [hTζ]
      exact hlift w hwS
    · show J.diskTurn w = (deriv T ζ).arg + C.diskTurn (-I * T ζ)
      rw [hTζ, ← hturn, sub_add_cancel]

end IGBlueprint.ChartTurn
