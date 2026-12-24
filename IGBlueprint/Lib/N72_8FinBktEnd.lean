import IGBlueprint.Lib.N72_8FinBktRgt
import IGBlueprint.Lib.N72_8FinFscDefs
import IGBlueprint.Lib.N72_8FinHitFlw
import IGBlueprint.Lib.N65_4FinTrn
import IGBlueprint.Lib.N62_5FinVie
import IGBlueprint.Lib.N44_2FinTgt

/-!
# Node 72.8, `BackTurn`: the stage in the plane of the old program

`stgS_of` (not random): a strand which comes to `y`, seen from the target `-m` (`Come`), is a stage `StgS` in the old plane. Its chart is the chart of the state, followed by the map
`psi (-m)` of the target. Near `y` the first has a real part above `m`, so the second is regular and increasing there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Bkt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N44_2Fin (psi psi_val psi_real psi_cont psi_diff psi_injOn psi_H psi_inj targ_lift target_pt)
open IGBlueprint.Lib.N65_4Fin (LaunchAt)
open IGBlueprint.Lib.N72_8Fin.Fsc (StgS)
open QuantumZipper (Hbar)

variable {k θ m : ℝ} {h : HField}

theorem targ_psi {e : ℝ} {z : ℂ} (hz : z ≠ -e) : targetMap e (pt z) = pt (psi e z) := by rw [target_pt hz, psi_val hz]

/-- `psi (-m)` increases beyond `m`. -/
theorem psi_mono (hm : 0 < m) {x x' : ℝ} (hx : m < x) (hxx : x < x') : -m * x / (-m + x) < -m * x' / (-m + x') := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (mul_pos hm hm) (sub_pos.2 hxx)]

/-- **The field of the state in the old plane.** -/
theorem fld_comp (hm : 0 < m) {f₁ : ℂ → ℂ} {η₁ : ℂ → ℝ} (hp : N27_4Fin.Plate f₁ η₁) (c : ℝ) :
    coordField hWin f₁ η₁ (chi k) (shift (targetField k (-m) h) c) =
      coordField hWin (psi (-m) ∘ f₁) (fun z => targetArgument (-m) (f₁ z) + η₁ z) (chi k) (shift h c) := by
  have hm' : -m ≠ 0 := neg_ne_zero.2 hm.ne'
  have h1 : shift (targetField k (-m) h) c = pullAdd hWin (psi (-m)) (fun z => -chi k * targetArgument (-m) z) (shift h c) :=
    (Conf.pull_shift (N62_5Fin.conf_coord hm').1 (continuousOn_const.mul N33_1FinBd.cont_targetArgument) _ _).symm
  rw [h1]
  unfold coordField
  refine (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (a := fun z => -chi k * targetArgument (-m) z) (b := fun z => -chi k * η₁ z) (psi_diff _)
    (psi_injOn hm') (fun z hz => psi_H hm' hz) (continuousOn_const.mul N33_1FinBd.cont_targetArgument) hp.hol hp.inj hp.up (continuousOn_const.mul hp.lift.1) _).trans ?_
  exact N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun z _ => by ring

theorem stgS_of {b' : Steps} {V : BoundaryPlan} {s : Side} {n : ℕ} {T : ℝ≥0} {y q : ℝ} {P : Curve} {E : Set (Word × (Stage × HField))} (hm : 0 < m)
    (hP : Path k b' V (targetField k (-m) h)) (hi : V[(Outward.atStage k b' V (targetField k (-m) h) n).index]? = some (foreverTurn θ s))
    (hE : LaunchAt k θ E (Outward.atStage k b' V (targetField k (-m) h) n)) (hC : Come k θ m .right (Outward.atStage k b' V (targetField k (-m) h) n) T y q P)
    (hPs : P.Simple) (hP1 : P.run 1 = realPt q) :
    ∃ w Z G f η y ρ r₁, (w, (Z, G)) ∈ E ∧ StgS k θ h w Z G f η y q ρ r₁ P := by
  set C := Outward.atStage k b' V (targetField k (-m) h) n with hCd
  have hm' : -m ≠ 0 := neg_ne_zero.2 hm.ne'
  have esg : -(Side.right.sign * m) = -m := by simp [Side.sign]
  have hr := hC.run
  have g := ((hP.st n).live hr.1).1.geo
  have ok : StrandOK k (C.state.turn k θ) (C.state.strand k θ) := (hP.launch n _ hi hr).ok
  have hy' : 0 < y := by have := hC.side; have h1 : 0 < Side.right.sign * y := this; simpa [Side.sign] using h1
  obtain ⟨x, hx0, hx1, hx2⟩ := hC.at_
  have hx : m < x := by simpa [Side.sign] using hx0
  rw [esg] at hx2
  obtain ⟨ρ₁, hρ₁, wt⟩ := hC.wt
  have free : ∀ z : ℝ, m < z → realPt z ∉ C.state.past.trace := fun z hz => hC.free z (by simpa [Side.sign] using hz)
  -- the chart
  obtain ⟨f₁, η₁, W⟩ := N72_6Fin.views hP n
  have fc : ∀ z : ℂ, 0 ≤ z.im → pt (f₁ z) = C.state.chart (pt z) := fun z hz => W.eq z hz
  have fr : ∀ v z : ℝ, C.state.chart (realPt v) = realPt z → f₁ (v : ℂ) = z := fun v z hz => OnePoint.coe_injective ((fc v (by simp)).trans hz)
  have fy : f₁ (y : ℂ) = x := fr y x hx1
  have ne_m : ∀ w : ℂ, m < w.re → w ≠ -((-m : ℝ) : ℂ) := fun w hw h0 => by rw [h0] at hw; simp at hw
  -- near `y`
  have n0 : ∀ᶠ z in 𝓝[Hbar] (y : ℂ), m < (f₁ z).re :=
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt (W.plate.cont (y : ℂ) (show 0 ≤ ((y : ℂ)).im by simp))).eventually
      (lt_mem_nhds (by show m < (f₁ y).re; rw [fy]; simpa using hx))
  obtain ⟨ρ₂, hρ₂, n1⟩ := Metric.mem_nhdsWithin_iff.1 n0
  have hgc : Continuous fun x : ℝ => C.state.chart (realPt x) :=
    g.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N7_3Fin.realPt_mem x
  have hO' : IsOpen (C.state.past.traceᶜ) := (isCompact_Icc.image (N60_4Fin.run_cont C.state.past)).isClosed.isOpen_compl
  obtain ⟨ρ₃, hρ₃, n2⟩ := Metric.nhds_basis_ball.mem_iff.1
    (hgc.continuousAt.eventually (hO'.mem_nhds (show C.state.chart (realPt y) ∈ C.state.past.traceᶜ by rw [hx1]; exact free x hx)))
  obtain ⟨ρ, hρ, l1, l2, l3, l4⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ ρ < ρ₂ ∧ ρ < y ∧ ρ < ρ₃ := by
    obtain ⟨ρ, h1, h2⟩ := exists_between (lt_min (lt_min hρ₁ hρ₂) (lt_min hy' hρ₃))
    exact ⟨ρ, h1, (h2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _), (h2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _),
      (h2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _), (h2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)⟩
  have near : ∀ z : ℂ, 0 ≤ z.im → ‖z - y‖ ≤ ρ → m < (f₁ z).re := fun z hz hz' => n1 ⟨by rw [mem_ball, dist_eq_norm]; linarith, hz⟩
  have nr : ∀ v ∈ Icc (y - ρ) (y + ρ), |v - y| ≤ ρ ∧ 0 < v := fun v hv => ⟨abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, by linarith [hv.1]⟩
  have rl : ∀ v : ℝ, |v - y| ≤ ρ → 0 < v → ∃ z : ℝ, m < z ∧ C.state.chart (realPt v) = realPt z := fun v hv hv0 => by
    have h1 := near v (by simp) (by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hv)
    rcases g.bd .right v (show 0 < (1 : ℝ) * v by linarith) with h8 | ⟨z, -, h8⟩
    · exact absurd h8 (n2 (by rw [mem_ball, Real.dist_eq]; linarith))
    · exact ⟨z, by rw [fr v z h8] at h1; simpa using h1, h8⟩
  have rlf : ∀ v z : ℝ, m < z → C.state.chart (realPt v) = realPt z → psi (-m) (f₁ v) = ((-m * z / (-m + z) : ℝ) : ℂ) := fun v z hz h1 => by
    rw [fr v z h1, psi_real (by linarith)]
  have ey : psi (-m) (f₁ y) = q := by
    rw [fy]
    have h1 : targetMap (-m) (pt (x : ℂ)) = pt (q : ℂ) := hx2
    rw [targ_psi (ne_m _ (by simpa using hx))] at h1
    exact OnePoint.coe_injective h1
  -- the time
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock ok.reg ok.pos 0
  obtain ⟨r₁, hr₁, e1⟩ := R.surj T hC.lt
  have hr0 : 0 < r₁ := hr₁.1.lt_of_ne fun h0 => hC.pos.ne' (by rw [← e1, ← h0, R.zero])
  have zsub := N4_1.trace_path_subset ok.reg.gen
  have tip : (C.state.strand k θ).path.run r₁ = realPt y := by rw [hrun r₁ hr₁, e1, hC.tip]; rfl
  have hHb : H ∩ ball (y : ℂ) ρ ⊆ H := inter_subset_left
  have hdf : DifferentiableOn ℂ (psi (-m) ∘ f₁) H := (psi_diff (-m)).comp W.plate.hol W.plate.up
  have hlf : Lift H (psi (-m) ∘ f₁) (fun z => targetArgument (-m) (f₁ z) + η₁ z) :=
    N14_1.lift_comp_on hWin.isOpen hWin.isOpen (psi_diff (-m)) W.plate.hol W.plate.up (targ_lift hm') W.plate.lift
  have hinj : InjOn (psi (-m) ∘ f₁) H := (psi_injOn hm').comp W.plate.inj W.plate.up
  have hup : MapsTo (psi (-m) ∘ f₁) H H := fun z hz => psi_H hm' (W.plate.up hz)
  refine ⟨C.state.turn k θ, C.state.strand k θ, shift C.state.h (θ * chi k), psi (-m) ∘ f₁, fun z => targetArgument (-m) (f₁ z) + η₁ z, y, ρ, r₁, hE hr,
    ⟨N59_1Fin.reg_simple ok.reg ok.pos, zsub, ⟨hr0, hr₁.2⟩, tip, hρ, l3, fun v hv => wt v (by linarith [(nr v hv).1]), fun z hz => ?_, fun z hz z' hz' e => ?_,
      hdf.mono hHb, ⟨hlf.1.mono hHb, fun z hz => hlf.2 z hz.1⟩, fun z hz _ => hup hz, fun U hU => ?_, fun v hv => ?_, fun v hv v' hv' hvv => ?_, ey, fun r' hr' => ?_⟩⟩
  · exact (psi_cont (ne_m _ (near z hz.1 hz.2))).comp_continuousWithinAt ((W.plate.cont z hz.1).mono fun w hw => hw.1)
  · have h1 := psi_inj hm' (ne_m _ (near z hz.1 hz.2)) (ne_m _ (near z' hz'.1 hz'.2)) e
    have sn : ∀ w : ℂ, 0 ≤ w.im → ‖w - y‖ ≤ ρ → pt w ∈ N42_1Fin.Seen C.state.chart C.state.past := fun w hw hw' => by
      rcases hw.eq_or_lt with h2 | h2
      · have h3 : w = (w.re : ℂ) := Complex.ext rfl (by rw [← h2]; simp)
        have h4 : |w.re - y| ≤ ρ := by rw [h3, ← Complex.ofReal_sub, Complex.norm_real] at hw'; exact hw'
        have h5 : 0 < w.re := by linarith [(abs_le.1 h4).1]
        obtain ⟨z, h6, h7⟩ := rl w.re h4 h5
        have h8 : pt w = realPt w.re := congrArg pt h3
        refine Or.inr (Or.inr (Or.inr ⟨.right, w.re, show 0 < (1 : ℝ) * w.re by linarith, h8, ?_⟩))
        rw [h8, h7]; exact free z h6
      · exact Or.inl ⟨w, h2, rfl⟩
    exact OnePoint.coe_injective (g.inj_seen (sn z hz.1 hz.2) (sn z' hz'.1 hz'.2) (by show C.state.chart (pt z) = C.state.chart (pt z'); rw [← fc z hz.1, ← fc z' hz'.1, h1]))
  · have hUW : U ≤ hWin := fun z hz => (hU hz).1
    rw [← N72_8Fin.field_of W (θ * chi k), fld_comp hm W.plate]
    exact N21_2.restrictField_pullAdd (U := hWin) hUW hdf hinj hup (continuousOn_const.mul hlf.1) _
  · obtain ⟨h1, h2⟩ := nr v hv
    obtain ⟨z, h3, h4⟩ := rl v h1 h2
    exact ⟨_, rlf v z h3 h4⟩
  · obtain ⟨h1, h2⟩ := nr v hv
    obtain ⟨z, h3, h4⟩ := rl v h1 h2
    obtain ⟨h1', h2'⟩ := nr v' hv'
    obtain ⟨z', h3', h4'⟩ := rl v' h1' h2'
    show (psi (-m) (f₁ v)).re < (psi (-m) (f₁ v')).re
    rw [rlf v z h3 h4, rlf v' z' h3' h4', Complex.ofReal_re, Complex.ofReal_re]
    refine psi_mono hm h3 ?_
    have := g.mono' (s := .right) (show 0 < (1 : ℝ) * v by linarith) (by simp only [Side.sign]; linarith) h4 (free z h3) h4'
    simpa [Side.sign] using this
  -- the end
  have cP := N17_2Window.continuous_run P
  have cl : IsClosed (P.run '' Icc 0 r') := (isCompact_Icc.image cP).isClosed
  have ctm : Continuous (targetMap (-m)) := (N33_1FinBd.mob_target hm').cont
  have cz : ContinuousWithinAt (fun r => (C.state.strand k θ).path.run r) (Icc 0 1) r₁ := (N17_2Window.continuous_run _).continuousWithinAt
  have co : ContinuousWithinAt (fun r => targetMap (-m) (C.state.chart ((C.state.strand k θ).path.run r))) (Icc 0 1) r₁ :=
    ctm.continuousAt.comp_continuousWithinAt ((g.cont.comp (N17_2Window.continuous_run _).continuousOn fun r hr => zsub ⟨r, hr, rfl⟩) r₁ ⟨hr0.le, hr₁.2.le⟩)
  have nq : targetMap (-m) (C.state.chart ((C.state.strand k θ).path.run r₁)) ∈ (P.run '' Icc 0 r')ᶜ := by
    rw [tip, hx1, hx2, ← hP1]
    rintro ⟨a, ha, e2⟩
    have := hPs ⟨ha.1, ha.2.trans hr'.2.le⟩ ⟨zero_le_one, le_rfl⟩ e2
    linarith [ha.2, hr'.2]
  have n2 : ∀ᶠ r in 𝓝[<] r₁, targetMap (-m) (C.state.chart ((C.state.strand k θ).path.run r)) ∈ (P.run '' Icc 0 r')ᶜ :=
    (co.continuousAt (Icc_mem_nhds hr0 hr₁.2) |>.eventually (cl.isOpen_compl.mem_nhds nq)).filter_mono nhdsWithin_le_nhds
  have hO : IsOpen (pt '' ball (y : ℂ) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have n3 : ∀ᶠ r in 𝓝[<] r₁, (C.state.strand k θ).path.run r ∈ pt '' ball (y : ℂ) ρ :=
    ((cz.continuousAt (Icc_mem_nhds hr0 hr₁.2)).eventually (hO.mem_nhds (by show (C.state.strand k θ).path.run r₁ ∈ _; rw [tip]; exact ⟨(y : ℂ), mem_ball_self hρ, rfl⟩))).filter_mono nhdsWithin_le_nhds
  filter_upwards [n2, n3, Ioo_mem_nhdsLT hr0] with r h1 h3 h2
  have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨h2.1.le, h2.2.trans hr₁.2⟩
  have h4 : τ r ≤ T := by rw [← e1]; exact (R.mono hrI hr₁ h2.2).le
  have h5 : (C.state.strand k θ).path.run r = pt ((C.state.strand k θ).η (τ r)) := hrun r hrI
  have him : 0 ≤ ((C.state.strand k θ).η (τ r)).im := ok.reg.gen.2.1 _ ((ENNReal.coe_le_coe.2 h4).trans hC.lt.le)
  have hnr : ‖(C.state.strand k θ).η (τ r) - y‖ ≤ ρ := by
    rw [h5] at h3
    obtain ⟨w, hw, e2⟩ := h3
    rw [← OnePoint.coe_injective e2, ← dist_eq_norm]; exact (mem_ball.1 hw).le
  have h6 : pt ((psi (-m) ∘ f₁) (value ((C.state.strand k θ).path.run r))) = targetMap (-m) (C.state.chart ((C.state.strand k θ).path.run r)) := by
    rw [h5, ← fc _ him, targ_psi (ne_m _ (near _ him hnr))]; rfl
  rw [h6]
  have h7 := hC.tr (τ r) h4
  rw [esg, ← h5] at h7
  obtain ⟨a, ha, e3⟩ := h7
  exact ⟨a, ⟨(not_le.1 fun h8 => h1 ⟨a, ⟨ha.1, h8⟩, e3⟩).le, ha.2⟩, e3⟩

end IGBlueprint.Lib.N72_8Fin.Bkt
