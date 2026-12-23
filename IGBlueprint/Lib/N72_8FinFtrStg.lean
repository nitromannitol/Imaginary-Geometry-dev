import IGBlueprint.Lib.N72_7FinFdeFst
import IGBlueprint.Lib.N72_7FinFplTip
import IGBlueprint.Lib.N72_6FinWlkLeg
import IGBlueprint.Lib.N72_8FinHitFlw
import IGBlueprint.Lib.N65_4FinTrn
import IGBlueprint.Lib.N65_4FinIRcv

/-!
# Node 72.8, B2: the last strand of a program which comes to the line

`Stg`: a stage `Z` which comes at an inner time to the point `y` of its line, with a chart `f` to the plane of the program. `stg_of`: the last strand of a program which reaches the line
at `q` (`Arrives`), where the reading is `k - 4 > -2`, is such a stage; it lies in any given set in which all launched strands lie.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ftr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N65_4Fin (LaunchAt)
open IGBlueprint.Lib.N72_7Fin.Fot (up cu Arrives)
open IGBlueprint.Lib.N72_7Fin.Fot.Tu (Far)
open IGBlueprint.Lib.N7_3Fin (realPt_inj)

/-- **The stage `Z` comes at the time `r₁` to the point `y`** of the right line, where its word has the weight `k - 4`. The chart `f`, with the diagonal turn `η`, goes to the plane of
the field `h`; it is real and increasing near `y`, and takes `y` to `q`. Before `r₁` the image of the path is on the end of `P`. -/
structure Stg (k θ : ℝ) (h : HField) (w : Word) (Z : Stage) (G : HField) (f : ℂ → ℂ) (η : ℂ → ℝ) (y q ρ r₁ : ℝ) (P : Curve) : Prop where
  simple : Z.path.Simple
  sub : Z.path.trace ⊆ closure half
  time : r₁ ∈ Ioo (0 : ℝ) 1
  tip : Z.path.run r₁ = realPt y
  plate : Plate f η
  fld : G = coordField hWin f η (chi k) (shift h (θ * chi k))
  rad : 0 < ρ
  pos : ρ < y
  read : ∀ v ∈ Icc (y - ρ) (y + ρ), w.cum .right |v| = k - 4
  real : ∀ v ∈ Icc (y - ρ) (y + ρ), ∃ u : ℝ, f (v : ℂ) = u
  mono : ∀ v ∈ Icc (y - ρ) (y + ρ), ∀ v' ∈ Icc (y - ρ) (y + ρ), v < v' → (f (v : ℂ)).re < (f (v' : ℂ)).re
  at_ : f (y : ℂ) = q
  tail : ∀ r' ∈ Ico (0 : ℝ) 1, ∀ᶠ r in 𝓝[<] r₁, pt (f (value (Z.path.run r))) ∈ P.run '' Icc r' 1

variable {k θ m c q : ℝ} {s : Side} {b : Steps} {u : BoundaryPlan} {h : HField} {E : Set (Word × (Stage × HField))}

/-- **The last strand of the program.** -/
theorem stg_of (hk : flowing k) (hk2 : 2 < k) (hb : b.valid) (hv : (up u θ s).valid) (hm : 0 < m) (hF : Far k θ m b) (hP : Path k b (up u θ s) h) (hA : Arrives k b u θ s h m c q)
    (hE : ∀ n, LaunchAt k θ E (Outward.atStage k b (up u θ s) h n)) :
    ∃ w Z G f η y ρ r₁, (w, (Z, G)) ∈ E ∧ Stg k θ h w Z G f η y q ρ r₁ ((cu k b (up u θ s) h).part 0 c) := by
  obtain ⟨N, M, -, -, -, hS, hidx, hr, T, y, hTl, hTy, hyq, -, hPc⟩ := N72_7Fin.Fot.Tu.Fde.findStep k θ m c q s b u h hk hb hv hm hF hP hA
  obtain ⟨-, hmq, hq, ⟨c₀, hc₀, -⟩, hc1, -⟩ := hA
  set C := Outward.atStage k b (up u θ s) h M with hC
  obtain ⟨hfit, -⟩ := (hP.st M).live hS.1
  have hi : (up u θ s)[C.index]? = some (foreverTurn θ s) := by rw [hidx]; exact N72_7Fin.Fot.Tu.up_last
  have hg := hP.launch M _ hi hr
  have ok : StrandOK k (C.state.turn k θ) (C.state.strand k θ) := hg.ok
  have g := hfit.geo
  have hq0 : 0 < q := hm.trans hmq
  have hqn : realPt q ∉ C.state.past.trace := hS.2 q hmq.le
  obtain ⟨y', hy', e0⟩ := N72_7Fin.Fot.Tu.Fde.real_src g hq0 hqn (N7_3Fin.realPt_mem y) hyq
  obtain rfl : y = y' := realPt_inj e0
  -- near `y`
  have hgc : Continuous fun x : ℝ => C.state.chart (realPt x) :=
    g.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N7_3Fin.realPt_mem x
  have hO : IsOpen (C.state.past.traceᶜ ∩ pt '' {z : ℂ | m < z.re}) :=
    (isCompact_Icc.image (N60_4Fin.run_cont C.state.past)).isClosed.isOpen_compl.inter
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re))
  have n0 : ∀ᶠ v in 𝓝 y, 0 < v ∧ ∃ z : ℝ, m < z ∧ C.state.chart (realPt v) = realPt z := by
    filter_upwards [hgc.continuousAt.eventually (hO.mem_nhds (by show C.state.chart (realPt y) ∈ _; rw [hyq]; exact ⟨hqn, (q : ℂ), by simpa using hmq, rfl⟩)), lt_mem_nhds hy']
      with v ⟨h3, w, h4, h5⟩ h6
    refine ⟨h6, ?_⟩
    rcases g.bd .right v (show 0 < (1 : ℝ) * v by linarith) with h8 | ⟨z, -, h8⟩
    · exact absurd h8 h3
    · have h9 : w = z := OnePoint.coe_injective (h5.trans h8)
      rw [h9] at h4
      exact ⟨z, by simpa using h4, h8⟩
  obtain ⟨ρ₀, hρ₀, n1⟩ := Metric.nhds_basis_ball.mem_iff.1 n0
  have hρ : 0 < min (ρ₀ / 2) (y / 2) := lt_min (half_pos hρ₀) (half_pos hy')
  have nr : ∀ v ∈ Icc (y - min (ρ₀ / 2) (y / 2)) (y + min (ρ₀ / 2) (y / 2)), v ∈ ball y ρ₀ := fun v hv => by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith [hv.1, hv.2, min_le_left (ρ₀ / 2) (y / 2)]
  have ho : (C.state.turn k θ).ordered := turnW_ordered hfit.ord _
  have mk : ∀ v ∈ ball y ρ₀, v ∉ (C.state.turn k θ).marks := fun v hv hvm => by
    obtain ⟨h1, z, h2, h3⟩ := n1 hv
    rw [turn_eq, turnW_marks] at hvm
    exact (hF z h2.le).1 (hfit.mrk .right v (show 0 < (1 : ℝ) * v by linarith) hvm z h3 (hS.2 z h2.le))
  have rd : ∀ v ∈ ball y ρ₀, (C.state.turn k θ).cum .right |v| = k - 4 := fun v hv => by
    obtain ⟨S, hSf, h1⟩ := hfit.vis
    have hvp : v ∈ Side.right.ray := show 0 < (1 : ℝ) * v by linarith [(n1 hv).1]
    obtain ⟨v', ⟨h2, h3⟩, h4⟩ := (((N65_4Fin.cum_marks ho hvp (mk v hv)).and (isOpen_ball.mem_nhds hv)).filter_mono nhdsWithin_le_nhds |>.and (avoid_finite hSf v)).exists
    obtain ⟨h5, z, h6, h7⟩ := n1 h3
    have hvp' : v' ∈ Side.right.ray := show 0 < (1 : ℝ) * v' by linarith
    rw [← h2, cum_heights hk.1 ho hvp' (mk v' h3), turn_eq, turnW_heights hk.1 _ _ h5.ne', ← (hF z h6.le).2]
    unfold Steps.reading
    congr 3
    rw [← h1 .right v' hvp' h4 z h7 (hS.2 z h6.le)]; ring
  -- the time
  have T0 : 0 < T := by
    refine bot_lt_iff_ne_bot.2 fun h0 => hy'.ne' ?_
    have h1 := hTy
    rw [show T = 0 from h0, ok.reg.gen.1.1] at h1
    exact_mod_cast h1.symm
  have hlt : (T : ℝ≥0∞) < (C.state.strand k θ).life := by
    refine hTl.lt_of_ne fun h1 => ?_
    refine hg.thr (h1 ▸ ENNReal.coe_lt_top) ?_
    show ((C.state.strand k θ).reword (C.state.turn k θ) (C.state.strand k θ).life.toNNReal).ready
    rw [← h1, ENNReal.toNNReal_coe]
    refine (N72_7Fin.Fpl.ready_tip ok.reg ho T0 hTl (s := .right) (show 0 < (1 : ℝ) * y by linarith) hTy).2 ?_
    rw [rd y (mem_ball_self hρ₀)]; linarith
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock ok.reg ok.pos 0
  obtain ⟨r₁, hr₁, e1⟩ := R.surj T hlt
  have hr0 : 0 < r₁ := hr₁.1.lt_of_ne fun h0 => T0.ne' (by rw [← e1, ← h0, R.zero])
  have zsub := N4_1.trace_path_subset ok.reg.gen
  -- the chart
  obtain ⟨f, η, V⟩ := N72_6Fin.views hP M
  have fc : ∀ z : ℂ, 0 ≤ z.im → pt (f z) = C.state.chart (pt z) := fun z hz => V.eq z hz
  have fr : ∀ v : ℝ, ∀ z : ℝ, C.state.chart (realPt v) = realPt z → f (v : ℂ) = z := fun v z hz =>
    OnePoint.coe_injective ((fc v (by simp)).trans hz)
  have tip : (C.state.strand k θ).path.run r₁ = realPt y := by rw [hrun r₁ hr₁, e1, hTy]; rfl
  refine ⟨C.state.turn k θ, C.state.strand k θ, shift C.state.h (θ * chi k), f, η, y, min (ρ₀ / 2) (y / 2), r₁, hE M hr,
    ⟨N59_1Fin.reg_simple ok.reg ok.pos, zsub, ⟨hr0, hr₁.2⟩, tip, V.plate, (field_of V _).symm, hρ, (min_le_right _ _).trans_lt (by linarith), fun v hv => rd v (nr v hv),
      fun v hv => ?_, fun v hv v' hv' hvv => ?_, fr y q hyq, fun r' hr' => ?_⟩⟩
  · obtain ⟨-, z, -, h1⟩ := n1 (nr v hv); exact ⟨z, fr v z h1⟩
  · obtain ⟨h1, z, h2, h3⟩ := n1 (nr v hv)
    obtain ⟨z', h4, -, h5⟩ := g.mono .right v (show 0 < (1 : ℝ) * v by linarith) v' (by simp only [Side.sign]; linarith) z h3 (hS.2 z h2.le)
    rw [fr v z h3, fr v' z' h4, Complex.ofReal_re, Complex.ofReal_re]
    simp only [Side.sign] at h5; linarith
  -- the end
  have hU := hv.2.2
  set L := cu k b (up u θ s) h with hL
  have Lt : Tame L := by
    have : L = (Outward.atStage k b (up u θ s) h (bound b (up u θ s))).state.past := by rw [hL]; unfold cu; rw [result_eq hk hU hP]
    rw [this]; exact (hP.st _).tame
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc₀.1.trans hc₀.2.le, hc1.le⟩
  have Ls : L.Simple := Lt.simple ⟨L.start, ⟨0, N60_4Fin.i0, rfl⟩, L.run c, ⟨c, hcI, rfl⟩, by
    rw [Lt.start, hq]; exact fun h => hq0.ne (realPt_inj (N7_3Fin.realPt_zero.trans h))⟩
  have Ps : (L.part 0 c).Simple := N43_4Fin.part_simple Ls (hc₀.1.trans_lt hc₀.2) hc1.le
  have P1 : (L.part 0 c).run 1 = realPt q := by
    have : (L.part 0 c).finish = L.run c := N60_4Fin.part_finish _ _ _
    rw [← hq, ← this]; rfl
  have cP := N17_2Window.continuous_run (L.part 0 c)
  have hsub := N47_3Fin.seg_sub ok.reg hTl
  have hj : C.state.past.finish = (((C.state.strand k θ).segment T).map C.state.chart).start := by
    rw [(N7_3Fin.map_facts hsub g.cont).1, N47_3Fin.seg_start ok.reg, g.tip]
  have cl : IsClosed ((L.part 0 c).run '' Icc 0 r') := (isCompact_Icc.image cP).isClosed
  have nq : C.state.chart ((C.state.strand k θ).path.run r₁) ∈ ((L.part 0 c).run '' Icc 0 r')ᶜ := by
    rw [tip, hyq, ← P1]
    rintro ⟨a, ha, e2⟩
    have := Ps ⟨ha.1, ha.2.trans hr'.2.le⟩ ⟨zero_le_one, le_rfl⟩ e2
    linarith [ha.2, hr'.2]
  have co : ContinuousWithinAt (fun r => C.state.chart ((C.state.strand k θ).path.run r)) (Icc 0 1) r₁ :=
    (g.cont.comp (N17_2Window.continuous_run _).continuousOn fun r hr => zsub ⟨r, hr, rfl⟩) r₁ ⟨hr0.le, hr₁.2.le⟩
  have n2 : ∀ᶠ r in 𝓝[<] r₁, C.state.chart ((C.state.strand k θ).path.run r) ∈ ((L.part 0 c).run '' Icc 0 r')ᶜ :=
    (co.continuousAt (Icc_mem_nhds hr0 hr₁.2) |>.eventually (cl.isOpen_compl.mem_nhds nq)).filter_mono nhdsWithin_le_nhds
  filter_upwards [n2, Ioo_mem_nhdsLT hr0] with r h1 h2
  have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨h2.1.le, h2.2.trans hr₁.2⟩
  have h3 : τ r ≤ T := by rw [← e1]; exact (R.mono hrI hr₁ h2.2).le
  have h4 : (C.state.strand k θ).path.run r = pt ((C.state.strand k θ).η (τ r)) := hrun r hrI
  have h5 : pt (f (value ((C.state.strand k θ).path.run r))) = C.state.chart ((C.state.strand k θ).path.run r) := by
    rw [h4]; exact fc _ (ok.reg.gen.2.1 _ ((ENNReal.coe_le_coe.2 h3).trans hTl))
  rw [h5]
  have h6 : C.state.chart ((C.state.strand k θ).path.run r) ∈ (L.part 0 c).trace := by
    rw [hPc, N7_3Fin.trace_join hj, (N7_3Fin.map_facts hsub g.cont).2.2, h4]
    exact Or.inr ⟨_, mem_segment ok.reg T h3, rfl⟩
  obtain ⟨a, ha, e3⟩ := h6
  exact ⟨a, ⟨(not_le.1 fun h7 => h1 ⟨a, ⟨ha.1, h7⟩, e3⟩).le, ha.2⟩, e3⟩

end IGBlueprint.Lib.N72_8Fin.Ftr
