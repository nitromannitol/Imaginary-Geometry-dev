import IGBlueprint.Lib.N80_3FinGrwTop
import IGBlueprint.Lib.N78_DiskLift
import IGBlueprint.Lib.N29_1ExteriorStep
import IGBlueprint.Lib.N80_5FinFixTw

/-!
# Node 80.5, lift along a growth step: the height of the driver

`cutHeight J e w`: the height (imaginary part of a logarithm) of `1 / j` at the point read by `w`, where `j` is the exterior coordinate of the ray
`e` at the time of `J`, lifted along the strip of the cut `J` with the logarithms normalized at the outer edge, at the centre and at infinity.
`OnLift J e k`: at the driver of the cut this height is the driver of the ray minus `k` turns. (`k = (U - Û) / 2π`.)
`height_spec`: along the strip the height is minus the real part of the chart `Θ`, up to one integer number of turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinGlt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin.Grw IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg

/-- The logarithm of `z j(z) / e^t` normalized at infinity, at the time of the cut. -/
def qLog (e : PlaneRay) (t : ℝ) : ℂ → ℂ := e.extLog t (fun x => x * e.jCoord t x / Real.exp t)

/-- The logarithm of `F u / u` for the disk chart `F`, real at `0`. -/
def rLog (M : OuterObservation) : ℂ → ℂ :=
  logRatio D (localCoord M.diskChart) (Real.log (deriv (localCoord M.diskChart) 0).re)

/-- The logarithm of `e^t / j` along the strip of the cut. -/
def cutLog (J : AnnularCut) (e : PlaneRay) (w : ℂ) : ℂ :=
  J.diskLift w + rLog J.outer (J.diskLog w) - qLog e J.time (value (J.logPoint w))

/-- The height of the driver, read along the strip. -/
def cutHeight (J : AnnularCut) (e : PlaneRay) (w : ℂ) : ℝ := (cutLog J e w).im

/-- **The integer of the lift**: at the driver of the cut the height is the driver of the ray minus `k` turns. -/
def OnLift (J : AnnularCut) (e : PlaneRay) (k : ℤ) : Prop :=
  Tendsto (cutHeight J e) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (e.U J.time - k * fullTurn))

/-! ### The height reads only the path and one value of the driver -/

theorem qLog_congr {e e' : PlaneRay} {T : ℝ} (h : ∀ t ≤ T, e.η t = e'.η t) : qLog e T = qLog e' T := by
  have h1 : e.trace T = e'.trace T := by
    unfold PlaneRay.trace
    rw [show e.η '' Iic T = e'.η '' Iic T from image_congr fun t ht => h t ht]
  have h2 : e.jCoord T = e'.jCoord T := by unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv; rw [h1]
  have h3 : e.exterior T = e'.exterior T := by unfold PlaneRay.exterior PlaneRay.domain; rw [h1]
  unfold qLog PlaneRay.extLog
  rw [h2, h3]

theorem onLift_congr {J : AnnularCut} {e e' : PlaneRay} {k n : ℤ} (h : ∀ t ≤ J.time, e.η t = e'.η t)
    (hU : e.U J.time = e'.U J.time + n * fullTurn) (hk : OnLift J e' k) : OnLift J e (k + n) := by
  have h1 : cutHeight J e = cutHeight J e' := by
    funext w; unfold cutHeight cutLog; rw [qLog_congr h]
  unfold OnLift at hk ⊢
  rw [h1, hU]
  convert hk using 2
  push_cast; ring

/-- The integer is unique. -/
theorem onLift_unique {J : AnnularCut} (hJ : 0 < J.modulus) {e : PlaneRay} {k n : ℤ} (h : OnLift J e k) (h' : OnLift J e n) : k = n := by
  have := strip_near hJ J.driver
  have h1 := tendsto_nhds_unique h h'
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have h3 : ((k : ℝ) - n) * fullTurn = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact_mod_cast sub_eq_zero.1 h4
  · exact absurd h4 h2.ne'

/-- Two rays on one path with the same integer have the same driver at the time of the cut. -/
theorem onLift_driver {J : AnnularCut} (hJ : 0 < J.modulus) {e e' : PlaneRay} {k : ℤ} (h : ∀ t ≤ J.time, e.η t = e'.η t)
    (h1 : OnLift J e k) (h2 : OnLift J e' k) : e.U J.time = e'.U J.time := by
  have := strip_near hJ J.driver
  have h3 : cutHeight J e = cutHeight J e' := by
    funext w; unfold cutHeight cutLog; rw [qLog_congr h]
  unfold OnLift at h1 h2
  rw [h3] at h1
  have := tendsto_nhds_unique h1 h2
  linarith

/-! ### The height along the strip -/

section
variable {J : AnnularCut} (hJ : J.marked) {e : PlaneRay} (he : e.generated) (hst : J.stub = e.prefixTo J.time)
include hJ he hst

theorem read_ext {w : ℂ} (hw : w ∈ J.openStrip) : value (J.logPoint w) ∈ e.exterior J.time := Pl_ext hJ he hst hw

omit he hst in
theorem jCoord_read {w : ℂ} (hw : w ∈ J.openStrip) : e.jCoord J.time (value (J.logPoint w)) = value (e.j J.time (J.logPoint w)) := by
  show value (e.j J.time (pt (value (J.logPoint w)))) = _
  rw [show pt (value (J.logPoint w)) = J.logPoint w from (pt_Pl hJ hw).1]

theorem cutLog_exp {w : ℂ} (hw : w ∈ J.openStrip) :
    Complex.exp (cutLog J e w) * value (e.j J.time (J.logPoint w)) = Real.exp J.time := by
  have hrd := rec_disk he J.time
  have hu : J.diskLog w ≠ 0 := (diskLog_mem hJ hw).1
  have hz : value (J.logPoint w) ≠ 0 := fun h => connectedComponentIn_subset _ _ (read_ext hJ he hst hw) (by
    rw [h]; exact ⟨0, N74_1Ray.zero_mem_trace e J.time, rfl⟩)
  have h1 := (N78_Member.diskLift_spec J hJ).2.1 w hw
  have h2 : Complex.exp (rLog J.outer (J.diskLog w)) = value (J.logPoint w) / J.diskLog w := by
    have h3 := (N80_5FinFix.logs_facts hJ.1).2.2.1 (J.diskLog w) (mem_ball_zero_iff.2 (diskLog_mem hJ hw).2) (diskLog_mem hJ hw).1
    rw [show value (J.logPoint w) = localCoord J.outer.diskChart (J.diskLog w) from (disk_spec hJ.1 (pt_Pl hJ hw).2.1).2.symm]
    exact h3
  have h4 := (N21_3.extLog_Q_spec hrd).2.2 _ (read_ext hJ he hst hw)
  have h5 := jCoord_read (e := e) hJ hw
  have h6 : value (e.j J.time (J.logPoint w)) ≠ 0 := by
    rw [← h5]; exact (N21_3.jCoord_mem hrd (read_ext hJ he hst hw)).2
  unfold cutLog
  rw [Complex.exp_sub, Complex.exp_add, h1, h2]
  unfold qLog
  rw [h4, h5]
  have h7 := Complex.ofReal_ne_zero.2 (Real.exp_pos J.time).ne'
  field_simp

theorem cutLog_cont : ContinuousOn (cutLog J e) J.openStrip := by
  have hP := (dif_Pl hJ).continuousOn
  have h1 : ContinuousOn J.diskLog J.openStrip := (dif_disk hJ.1).continuousOn.comp hP fun w hw => (pt_Pl hJ hw).2.1
  refine ((N78_Member.diskLift_spec J hJ).1.continuousOn.add ?_).sub ?_
  · exact (N80_5FinFix.logs_facts hJ.1).1.continuousOn.comp h1 fun w hw => mem_ball_zero_iff.2 (diskLog_mem hJ hw).2
  · exact (N21_3.extLog_Q_spec (rec_disk he J.time)).1.continuousOn.comp hP fun w hw => read_ext hJ he hst hw

/-- **The height along the strip** is minus the real part of the chart, up to one number of turns. -/
theorem height_spec {Θ : ℂ → ℂ} {θ : ℝ → ℝ} (S : StripC J e Θ θ) :
    ∃ n : ℤ, ∀ w ∈ J.openStrip, cutHeight J e w + (Θ w).re = n * (2 * π) := by
  have hO : J.openStrip ⊆ {w | w.re ∈ Ico 0 J.modulus} := fun w hw => Ioo_subset_Ico_self hw
  have hn : ∀ w ∈ J.openStrip, ∃ n : ℤ, cutHeight J e w + (Θ w).re = n * (2 * π) := fun w hw => by
    have h1 := cutLog_exp hJ he hst hw
    rw [← S.exp w hw, ← Complex.exp_add, Complex.ofReal_exp] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simpa [cutHeight] using h2
  have hc : ContinuousOn (fun w => cutHeight J e w + (Θ w).re) J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (cutLog_cont hJ he hst)).add (Complex.continuous_re.comp_continuousOn (S.cont.mono hO))
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have h0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ J.openStrip := by
    show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
    rw [Complex.ofReal_re]; constructor <;> linarith
  obtain ⟨n, h1⟩ := hn _ h0
  exact ⟨n, fun w hw => (N79_Arms.const_turns (N79_2.convex_strip J.modulus).isPreconnected hc hn hw h0).trans h1⟩

omit he hst in
/-- The limit of the height at the driver. -/
theorem height_lim {Θ : ℂ → ℂ} {θ : ℝ → ℝ} (S : StripC J e Θ θ) {n : ℤ}
    (h : ∀ w ∈ J.openStrip, cutHeight J e w + (Θ w).re = n * (2 * π)) (y : ℝ) :
    Tendsto (cutHeight J e) (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (n * (2 * π) - θ y)) := by
  have hO : J.openStrip ⊆ {w | w.re ∈ Ico 0 J.modulus} := fun w hw => Ioo_subset_Ico_self hw
  have hy : ((y : ℂ) * Complex.I).re ∈ Ico 0 J.modulus := by simpa using hJ.2.2.2.1
  have h1 := ((S.cont _ hy).mono hO).tendsto
  rw [S.edge] at h1
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  rw [Complex.ofReal_re] at h2
  refine (h2.const_sub (n * (2 * π))).congr' ?_
  exact eventually_nhdsWithin_of_forall fun w hw => by
    show (n : ℝ) * (2 * π) - (Θ w).re = _
    linarith [h w hw]

end

end IGBlueprint.Lib.N80_5FinGlt
