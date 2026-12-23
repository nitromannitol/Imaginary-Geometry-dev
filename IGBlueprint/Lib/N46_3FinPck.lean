import IGBlueprint.Lib.N46_3FinChn
import IGBlueprint.Lib.N48_4FinPck

/-!
# Node 46.3: the packed path of the traversal

`packed_lin`: the packed path of the traversal of a curve, in its own clock, is the curve. `phys_lin`: the physical image of the curve is the
inverted ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint InwardLift
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono exists_lt)
open IGBlueprint.Lib.N48_4Fin (strip packed_strip strip_phys deck_reE)

variable {d : InwardLift} {c : Curve}

theorem frac_eq (t : ℝ) : Real.exp t / (1 + Real.exp t) = Real.sigmoid t := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos t
  field_simp
  ring

theorem frac_mem (t : ℝ) : Real.exp t / (1 + Real.exp t) ∈ Ioo (0:ℝ) 1 := by
  rw [frac_eq]; exact ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

theorem frac_lt {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Real.exp (lt u) / (1 + Real.exp (lt u)) = u := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : Real.exp (lt u) = u / (1 - u) := Real.exp_log (div_pos hu.1 h1)
  rw [h2]; field_simp; ring

/-- The change of the parameter. -/
def prm (d : InwardLift) (u : ℝ) : ℝ := if u ∈ Ioo (0:ℝ) 1 then Real.exp (d.phys (lt u)) / (1 + Real.exp (d.phys (lt u))) else u

theorem prm_mem {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : prm d u ∈ Ioo (0:ℝ) 1 := by
  unfold prm; rw [ite_eq_left hu]; exact frac_mem _

theorem prm_out {u : ℝ} (hu : u ∉ Ioo (0:ℝ) 1) : prm d u = u := by unfold prm; rw [ite_eq_right hu]

theorem prm_mono (hc : d.clock) : Monotone (prm d) := fun u v h => by
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · by_cases hv : v ∈ Ioo (0:ℝ) 1
    · unfold prm
      rw [ite_eq_left hu, ite_eq_left hv, frac_eq, frac_eq]
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact Real.sigmoid_monotone (phys_mono hc (lt_strictMono hu hv h)).le
    · rw [prm_out hv]
      exact (prm_mem hu).2.le.trans (not_lt.1 fun h' => hv ⟨hu.1.trans_le h, h'⟩)
  · rw [prm_out hu]
    by_cases hv : v ∈ Ioo (0:ℝ) 1
    · exact (not_lt.1 fun h' => hu ⟨h', h.trans_lt hv.2⟩ : u ≤ 0).trans (prm_mem hv).1.le
    · rwa [prm_out hv]

theorem prm_surj (hc : d.clock) : Function.Surjective (prm d) := fun v => by
  by_cases hv : v ∈ Ioo (0:ℝ) 1
  · obtain ⟨s, hs⟩ := phys_surj hc (lt v)
    obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt s
    refine ⟨u, ?_⟩
    unfold prm
    rw [ite_eq_left hu, hs, frac_lt hv]
  · exact ⟨v, prm_out hv⟩

/-- **The packed path in its own clock.** -/
theorem packed_lin (E : Ends c) (hc : (lin c).clock) : (rpt (lin c)).packedPath = c := by
  have h0 : prm (lin c) 0 = 0 := prm_out fun h => lt_irrefl _ h.1
  have h1 : prm (lin c) 1 = 1 := prm_out fun h => lt_irrefl _ h.2
  have hm := prm_mono hc
  have hcont : Continuous (prm (lin c)) := hm.continuous_of_surjective (prm_surj hc)
  have key : Curve.ofFun (c.run ∘ prm (lin c)) = c := by
    rw [IGBlueprint.Lib.N5_2.ofFun_comp (N1_2.continuousOn_run c) (fun u hu => ⟨h0 ▸ hm hu.1, h1 ▸ hm hu.2⟩) hcont.continuousOn (hm.monotoneOn _) h0 h1]
    exact N42_1Fin.ofFun_run c
  refine Eq.trans ?_ key
  refine N1_2.ofFun_congr fun u hu => ?_
  rcases N29_5Fin.Icc_cases hu with rfl | rfl | h
  · rw [ite_eq_left le_rfl]
    show _ = c.run (prm (lin c) 0)
    rw [h0]; exact E.start.symm
  · rw [ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
    show _ = c.run (prm (lin c) 1)
    rw [h1]; exact E.finish.symm
  · rw [ite_eq_right (not_le.2 h.1), ite_eq_left h.2]
    obtain ⟨w, hw⟩ := E.inner _ (prm_mem (d := lin c) h)
    show packed (unpack (c.run (Real.exp ((lin c).phys (lt u)) / (1 + Real.exp ((lin c).phys (lt u)))))) = c.run (prm (lin c) u)
    have e : prm (lin c) u = Real.exp ((lin c).phys (lt u)) / (1 + Real.exp ((lin c).phys (lt u))) := by unfold prm; rw [ite_eq_left h]
    rw [← e, hw]
    exact Classical.epsilon_spec (p := fun z => packed z = packed w) ⟨w, rfl⟩

/-- **The physical image.** -/
theorem phys_lin (hd : d.valid) (hc : d.clock) {x : PlaneRay} {j : ℤ} (h : x.logInward j = rpt d) :
    (rpt d).packedPath.map expPacked = x.path.map invert := by
  have hX : ∀ s, (x.η s)⁻¹ = d.X (d.phys s) := fun s => congrFun (congrArg InwardLift.X h) s
  have hL : ∀ s, deck j (-x.tipLog s) = d.L (d.phys s) := fun s => congrFun (congrArg InwardLift.L h) s
  have hη : ∀ s, x.η s ≠ 0 := fun s e => (hd.2.2.2.2.1 (d.phys s)).2 (by rw [← hX, e, inv_zero])
  have hL' : ∀ s, x.tipLog s = -(d.L (d.phys s)) + fullTurn * j * Complex.I := fun s => by
    rw [← hL s]; unfold deck; ring
  have hexp : ∀ s, Complex.exp (x.tipLog s) = x.η s := fun s => by
    rw [hL' s, Complex.exp_add, Complex.exp_neg, (hd.2.2.2.2.1 _).1, ← hX, inv_inv, show (fullTurn : ℂ) * j * Complex.I = j * (2 * π * Complex.I) by
      unfold fullTurn; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hc' : Continuous x.tipLog := by
    rw [show x.tipLog = _ from funext hL']
    exact ((hd.2.2.2.1.comp (phys_cont hc)).neg).add continuous_const
  have hre : Complex.re ∘ x.tipLog = fun s => -Real.log ‖d.X (d.phys s)‖ := funext fun s => by
    show (x.tipLog s).re = _
    rw [← hX, norm_inv, Real.log_inv, neg_neg, ← hexp s, Complex.norm_exp, Real.log_exp]
  have hN := hd.2.1.comp (phys_bot hc)
  have hbot : Tendsto (fun s => ‖d.X (d.phys s)‖) atBot atTop := by
    refine tendsto_norm_cobounded_atTop.comp ?_
    have h1 := (N24_5.tendsto_cobounded_of_pt (hN.comp tendsto_neg_atTop_atBot)).comp tendsto_neg_atBot_atTop
    refine h1.congr fun s => ?_
    show d.X (d.phys (- -s)) = _
    rw [neg_neg]
  have htop : Tendsto (fun s => ‖d.X (d.phys s)‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => norm_pos_iff.2 (hd.2.2.2.2.1 _).2⟩
    have := (hd.2.2.1.comp (phys_top hc)).norm
    rwa [norm_zero] at this
  have lo : Tendsto (Complex.re ∘ x.tipLog) atBot atBot := by
    rw [hre]; exact tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp hbot)
  have hi : Tendsto (Complex.re ∘ x.tipLog) atTop atTop := by
    rw [hre]; exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp htop)
  rw [← h, packed_strip]
  exact strip_phys hc' lo hi hexp j continuous_id

end IGBlueprint.Lib.N46_3Fin
