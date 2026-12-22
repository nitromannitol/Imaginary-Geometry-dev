import IGBlueprint.Lib.N31_3FinDefs
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N26_3FinStop

/-!
# Node 31.3: the stopped trace is a function of the geometry

`exitFromGeometry : ExitFromGeometry`. A level of the exhaustion contains the closure of the window `A`. The trace up to the
exit from this level is a term of the geometry, moved back by the seed. Its part up to the first time outside `A` is the trace
up to the exit from `A` (`cutAt_prefix`), and this cut is a Borel function of the curve (`measurable_cutAt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_3Rep

/-- A curve up to its first time outside the window. -/
def cutAt (A : Window) (c : Curve) : Curve := c.part 0 (c.firstTime (pt '' points A)ᶜ)

theorem measurable_cutAt (A : Window) : Measurable (cutAt A) := by
  have hA : IsClosed (pt '' points A)ᶜ := (OnePoint.isOpenMap_coe _ A.isOpen).isClosed_compl
  exact CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const.prodMk (N6_1C.measurable_firstTime hA)))

/-- The first time in a set, in the clock of the curve. -/
theorem firstTime_ofRaw_set {p : RawCurve} (hL : 0 < Curve.clock p 1) {t₀ : unitInterval} {S : Set Sph}
    (hx : p t₀ ∈ S) (hmin : ∀ t : unitInterval, p t ∈ S → t₀ ≤ t) : (Curve.ofRaw p).firstTime S = Phi p t₀ := by
  unfold Curve.firstTime
  have hmem : (Phi p t₀ : ℝ) ∈ insert (1 : ℝ) {y ∈ unitInterval | (Curve.ofRaw p).run y ∈ S} :=
    Or.inr ⟨(Phi p t₀).2, by rw [N15_1.run_ofRaw_Phi hL]; exact hx⟩
  refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_)
  · rintro y (rfl | ⟨hy, -⟩)
    · exact zero_le_one
    · exact hy.1
  · rintro y (rfl | ⟨hy, hyx⟩)
    · exact (Phi p t₀).2.2
    · obtain ⟨w, hw⟩ := Phi_surj p hL ⟨y, hy⟩
      have h := Phi_mono p (hmin w (by rw [← N15_1.run_ofRaw_Phi hL, hw]; exact hyx))
      rw [hw] at h
      exact h

/-- **The trace up to the exit from an inner window is cut from the longer trace.** -/
theorem cutAt_prefix {e : PlaneRay} {A : Window} {T : ℝ} (hg : e.geometricTo T) (h0 : (0 : ℂ) ∈ points A)
    (hl : N22_1Fin.Leaves A e) (hT : e.exitTime A ≤ T) : cutAt A (e.prefixTo T) = e.prefixTo (e.exitTime A) := by
  let F : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))
  set τ := e.exitTime A with hτ
  have hF : ContinuousOn F unitInterval := by
    let q := N30_1PrefixParts.prefixRaw e.η 0 T hg.2.2.1 hg.1
    rw [continuousOn_iff_continuous_domRestrict]
    refine q.continuous.congr fun u => ?_
    show pt (N30_1PrefixParts.prefixParam e.η 0 T u) = F u
    unfold N30_1PrefixParts.prefixParam
    by_cases h : (u : ℝ) ≤ 0
    · simp [F, h]
    · simp [F, h]
  let p := N5_2.rawOf F
  have hp : ∀ u : unitInterval, p u = F u := N1_2.ofFun_spec hF
  have hpre : e.prefixTo T = Curve.ofRaw p := rfl
  let u : unitInterval := ⟨Real.exp (τ - T), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hu0 : (0 : ℝ) < u := Real.exp_pos _
  have hF0 : F 0 = pt 0 := ite_eq_left le_rfl
  have hFu : F u = pt (e.η τ) := by
    show (if (u : ℝ) ≤ 0 then _ else _) = _
    rw [ite_eq_right (not_le.2 hu0)]
    show pt (e.η (T + Real.log (Real.exp (τ - T)))) = _
    rw [Real.log_exp]; congr 2; ring
  have hmem : ∀ z : ℂ, pt z ∈ (pt '' points A)ᶜ ↔ z ∉ points A := fun z =>
    not_congr OnePoint.coe_injective.mem_set_image
  have hne : p 0 ≠ p u := by
    rw [hp, hp, hFu]
    intro h
    have h1 : (0 : ℂ) = e.η τ := OnePoint.coe_injective (hF0.symm.trans h)
    exact hl.1 (h1 ▸ h0)
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · refine absurd (eq_of_clock_eq p u.2.1 ?_) hne
      have h1 := clock_mono p (show u ≤ 1 from u.2.2)
      rw [clock_zero]
      exact le_antisymm (clock_nonneg p u) (h1.trans h.ge)
  have hPu : 0 < (Phi p u : ℝ) := by
    have := N15_1.Phi_lt_of hL (show (0 : unitInterval) ≤ u from u.2.1) hne
    rwa [Phi_zero p hL] at this
  have hft : (Curve.ofRaw p).firstTime (pt '' points A)ᶜ = Phi p u := by
    refine firstTime_ofRaw_set hL ?_ fun t ht => ?_
    · rw [hp, hFu, hmem]; exact hl.1
    · by_contra hlt
      rw [hp] at ht
      by_cases h : (t : ℝ) ≤ 0
      · rw [show F t = pt 0 from ite_eq_left h, hmem] at ht
        exact ht h0
      · rw [show F t = pt (e.η (T + Real.log t)) from ite_eq_right h, hmem] at ht
        refine ht (hl.2 _ ?_)
        have h1 : Real.log t < τ - T := (Real.log_lt_iff_lt_exp (not_le.1 h)).2 (not_le.1 hlt)
        show T + Real.log t < τ
        linarith
  unfold cutAt
  rw [hpre, hft]
  refine (N1_1J.part0_Phi hF hL u hPu).trans ?_
  refine N1_2.ofFun_congr fun x hx => ?_
  show (if (u : ℝ) * x ≤ 0 then pt 0 else pt (e.η (T + Real.log (u * x)))) = if x ≤ 0 then pt 0 else pt (e.η (τ + Real.log x))
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, mul_zero, ite_eq_left le_rfl, ite_eq_left le_rfl]
  · rw [ite_eq_right (not_le.2 (mul_pos hu0 h)), ite_eq_right (not_le.2 h), Real.log_mul hu0.ne' h.ne']
    show pt (e.η (T + (Real.log (Real.exp (τ - T)) + Real.log x))) = _
    rw [Real.log_exp]; congr 2; ring

/-- **The stopped trace is read from the geometry.** -/
theorem exitFromGeometry : ExitFromGeometry := by
  intro U A z hA
  by_cases hV : Exhausts (around U z) (exhauster (around U z))
  swap
  · exact ⟨fun _ => default, measurable_const, fun p g h => absurd h.ex hV⟩
  obtain ⟨n, hn⟩ := N25_1Fin.exists_level hV hA.2.2
  have hn' : points A ⊆ points (exhauster (around U z) n) := subset_closure.trans hn
  refine ⟨fun Z => cutAt A ((Z n).map (translate (-z))), (measurable_cutAt A).comp
    ((N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate _)).comp (measurable_pi_apply n)), fun p g h => ?_⟩
  have ha := h.adm n
  show cutAt A (((g n).exitPath (exhauster (around U z) n)).map (translate z) |>.map (translate (-z))) = _
  rw [N26_3Fin.translate_cancel, h.stop_eq hA.1 hA.2.2 hn']
  have hle := ha.le_exit hA.1 hn'
  have h1 : cutAt A ((g n).exitPath (exhauster (around U z) n)) = (g n).prefixTo ((g n).exitTime A) :=
    cutAt_prefix (ha.geometricTo_le le_rfl) hA.1 (ha.leaves_sub hA.1 hn') hle
  rw [h1]
  show _ = ((g n).exitRay A).prefixTo (((g n).exitRay A).exitTime A)
  rw [ha.exitTime_restrict hA.1 hn']
  refine (N26_1Fin.prefix_congr (ha.geometricTo_le hle) fun s hs => ?_).symm
  show (g n).η s = (g n).η (min ((g n).exitTime A) s)
  rw [min_eq_right hs]

end IGBlueprint.Lib.N31_3Fin
