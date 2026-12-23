import IGBlueprint.Lib.N65_1FinPkt
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N40_3FinPerSlf

/-!
# Node 65.1: a line in a chart into the pocket of the first line

`pocket_follow`: a sample whose field is, in one chart, up to a constant the field of the first line in a chart `M` into the component on the side
`σ`, and whose heights near the root are the height of the turned line there, runs through `M` along the turned line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd)
open IGBlueprint.Lib.N5_3Fin (chart_cont chart_inj chart_zero chart_pole upper_finite)
open IGBlueprint.Lib.N27_4Fin (Clear markField markPath)
open QuantumZipper (Hbar)

/-- Two lifts of the argument and a shift of the field. -/
theorem two_lift {U V : Window} (hV : IsPreconnected (points V)) (hne : (points V).Nonempty) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U)) {α α' : ℂ → ℝ} (h1 : Lift (points V) F α) (h2 : Lift (points V) F α') (χ : ℝ) :
    ∃ κ : ℝ, ∀ (H : Fld U) (c : ℝ), coordField V F α χ (shift H c) = shift (coordField V F α' χ H) (c - κ) := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨χ * (α z₀ - α' z₀), fun H c => ?_⟩
  unfold coordField
  refine PlaneTurn.pullAdd_shift hd hi hm (g := fun z => -χ * α' z) (continuousOn_const.mul h2.1) c _ (fun z hz => ?_) H
  have := N29_1.arg_lifts_sub_const hV h1.1 h2.1 (fun z hz => ⟨h1.2 z hz, h2.2 z hz⟩) hz₀ hz
  show -χ * α z = -χ * α' z - χ * (α z₀ - α' z₀)
  rw [this]; ring

theorem side_marks {σ : Side} {q m x : ℝ} (hx : x ≠ 0) : x ∉ (sideWord σ q m).marks := by
  rw [N7_1H.mem_marks]
  rintro (h | ⟨p, hp, h⟩ | ⟨p, hp, h⟩)
  · exact hx h
  · rw [show (sideWord σ q m).left = [(0, σ.select q m)] from rfl, List.mem_singleton] at hp
    rw [hp] at h; exact hx h.symm
  · rw [show (sideWord σ q m).right = [(0, σ.select m q)] from rfl, List.mem_singleton] at hp
    rw [hp] at h; exact hx h.symm

theorem side_heights {k : ℝ} {σ : Side} {b : ℝ} (hl : 0 < lam k) (hb : 0 < b) (hb2 : b < 2 * lam k) {x : ℝ} (hx : x ≠ 0) :
    (sideWord σ (-(b / lam k)) (b / lam k - 2)).heights k x = σ.sign * (lam k - b) := by
  have h1 : 0 < b / lam k := div_pos hb hl
  have h2 : b / lam k < 2 := by rwa [div_lt_iff₀ hl]
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
    rcases hx.lt_or_gt with h | h
    · exact ⟨.left, by show 0 < -1 * x; linarith⟩
    · exact ⟨.right, by show 0 < 1 * x; linarith⟩
  rw [heights_cum (side_legal (by linarith) (by linarith)).1 hs (side_marks hx)]
  rcases N6_5Fin.side_or s σ with rfl | rfl
  · rw [side_self (abs_nonneg x)]; field_simp; ring
  · rw [side_opp (abs_nonneg x)]
    have : σ.opp.sign = -σ.sign := by cases σ <;> norm_num [Side.sign, Side.opp]
    rw [this]; field_simp; ring

variable {k b : ℝ} {σ : Side} {U : Set (Word × (Curve × HField))} {W : Word} {c : Curve} {h : HField}

/-- **A line in a chart into the pocket.** -/
theorem pocket_follow (hk : 0 < k) (hb : 0 < b) (hb2 : b < 2 * lam k) (hU : MarkSet k U) (hp : PairOK k σ b U W c h) {M : ℂ → ℂ} {μ : ℂ → ℝ}
    (hdM : DifferentiableOn ℂ M (halfDisk 1)) (hi : InjOn M (halfDisk 1)) (hcont : ContinuousOn M (ball 0 1 ∩ Hbar))
    (hM : ∀ z ∈ halfDisk 1, M z ∈ H ∧ pt (M z) ∉ c.trace) (hr : ∀ u ∈ Ioo (-1:ℝ) 1, pt (M u) ∈ c.trace ∨ ∃ y ∈ σ.ray, M u = (y:ℝ))
    (hbs : ∃ u ∈ Ioo (-1:ℝ) 1, ∃ y ∈ σ.ray, M u = (y:ℝ)) (h0 : M 0 = 0) (hμ : Lift (halfDisk 1) M μ)
    {v : Word} {β : Curve} {g : HField} (hv : (v, (β, g)) ∈ U) (hval : ∃ ε > 0, ∀ x : ℝ, x ≠ 0 → |x| < ε → x ∉ v.marks ∧ v.heights k x = σ.sign * (lam k - b))
    {L θ : ℂ → ℂ} (S : Sym L θ) {e : ℝ}
    (hf : coordField (hCap 1) L (fun u => (θ u).im) (chi k) g = coordField (hCap 1) M μ (chi k) (shift h e)) {r : ℝ} (hr1 : r ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ unitInterval) (hin : β.run '' Icc 0 t ⊆ (fun u => pt (L u)) '' hd r) :
    ∃ d : Curve, d.trace ⊆ pt '' hd r ∧ ContinuousOn d.run unitInterval ∧ d.map (lft L) = β.part 0 t ∧
      ∃ t' ∈ unitInterval, d.map (lft M) = (tp k σ b W h).part 0 t' := by
  have hl := lam_pos hk
  obtain ⟨P, hP, hs, -, hF⟩ := N27_4Fin.clear_pocket hp.clear
  obtain ⟨hin', ψ, θψ, S', hψ⟩ := pocket_sym hp.clear hp.miss hP hs hdM hi hcont hM hr hbs h0
  obtain ⟨f1, f2, f3, f4, f5⟩ := N4_5J.pocket_facts hP
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have hpre : IsPreconnected (halfDisk 1) :=
    (((convex_halfSpace_gt Complex.imLm.isLinear 0)).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hne : (halfDisk 1).Nonempty := ⟨(1/2:ℝ) * I, by
    show 0 < (((1/2:ℝ):ℂ) * I).im
    simp, by
    rw [mem_ball_zero_iff, norm_mul, norm_I, norm_real]; norm_num⟩
  have hψM : ∀ z ∈ halfDisk 1, localCoord P.chart (ψ z) = M z := fun z hz => by
    show value (P.chart (pt (ψ z))) = M z
    rw [hψ z hz.2 (show (0:ℝ) < z.im from hz.1).le]; rfl
  -- the lift of the composite
  have hν : Lift (halfDisk 1) M (fun z => P.arg (ψ z) + (θψ z).im) := by
    refine ⟨(f5.comp (S'.hol.continuousOn.mono inter_subset_right) S'.maps).add S'.lift.1, fun z hz => ?_⟩
    have d1 := (f1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (S'.maps hz))).hasDerivAt
    have d2 := (S'.hol.differentiableAt (isOpen_ball.mem_nhds hz.2)).hasDerivAt
    have hopen : IsOpen (halfDisk 1) := QuantumZipper.isOpen_H.inter isOpen_ball
    have h1 : deriv M z = deriv (localCoord P.chart) (ψ z) * deriv ψ z := by
      rw [← (d1.comp z d2).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hopen.mem_nhds hz] with y hy using (hψM y hy).symm
    rw [h1]
    exact N4_5X.argOf_mul (hP.2.2.2.2.2.2.2.2.2.1.2 _ (S'.maps hz)) (S'.lift.2 z hz)
  have hmaps : MapsTo M (halfDisk 1) (points hWin) := fun z hz => (hM z hz).1
  -- the field of the turned line in the pocket
  obtain ⟨κ, hκ⟩ := two_lift (U := hWin) (V := hCap 1) (by rw [hcap]; exact hpre) (by rw [hcap]; exact hne) (by rw [hcap]; exact hdM)
    (by rw [hcap]; exact hi) (by rw [hcap]; exact hmaps) (by rw [hcap]; exact hν) (by rw [hcap]; exact hμ) (chi k)
  obtain ⟨κ', hκ'⟩ := two_lift (U := hWin) (V := hCap 1) (by rw [hcap]; exact hpre) (by rw [hcap]; exact hne) (by rw [hcap]; exact hdM)
    (by rw [hcap]; exact hi) (by rw [hcap]; exact hmaps) (by rw [hcap]; exact hμ) (by rw [hcap]; exact hμ) (chi k)
  set m := markField k σ (c, tf σ b h) with hm
  have e1 : coordField (hCap 1) ψ (fun u => (θψ u).im) (chi k) m = coordField (hCap 1) M (fun z => P.arg (ψ z) + (θψ z).im) (chi k) (tf σ b h) := by
    rw [hm, N27_4Fin.markField_eq hP hs hF]
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) (chi k) f1 f3 f2 f5
      (by rw [hcap]; exact S'.hol.mono inter_subset_right) (by rw [hcap]; exact S'.inj.mono inter_subset_right) (by rw [hcap]; exact S'.maps)
      (by rw [hcap]; exact S'.lift.1) (by rw [hcap]; exact hψM) (fun _ _ => rfl) _
  have e2 : ∃ e', coordField (hCap 1) L (fun u => (θ u).im) (chi k) g = coordField (hCap 1) ψ (fun u => (θψ u).im) (chi k) (shift m e') := by
    refine ⟨(e - κ') + (σ.sign * b + κ), ?_⟩
    rw [hf, hκ', N40_3Fin.coord_shift (U := hWin) (V := hCap 1) (by rw [hcap]; exact S'.hol.mono inter_subset_right)
      (by rw [hcap]; exact S'.inj.mono inter_subset_right) (by rw [hcap]; exact S'.maps) (by rw [hcap]; exact S'.lift.1), e1]
    unfold tf
    rw [hκ, N21_2.shift_shift_window]
    congr 1; ring
  obtain ⟨e', e2⟩ := e2
  obtain ⟨a1, a2⟩ := hU.same _ hv _ hp.pock L θ ψ θψ e' S S' e2
  have he' : e' = 0 := by
    obtain ⟨ε, hε, h1⟩ := hval
    have hc : Tendsto (fun x : ℝ => (L x).re) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun x : ℝ => (L x).re) 0 := Complex.continuous_re.continuousAt.comp
        ((S.deriv_at (N63_6Fin.real_ball ⟨by norm_num, one_pos⟩)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
      have h3 := h2.tendsto
      rw [S.zero_re] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨u, h2, h3, h4⟩ := ((hc.eventually (Metric.ball_mem_nhds (0:ℝ) hε)).and
      ((eventually_lt_nhds (one_pos)).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    have h4' : (0:ℝ) < u := h4
    have hu : u ∈ Ioo (-1:ℝ) 1 := ⟨by linarith, h3⟩
    have h5 : (L u).re ≠ 0 := by
      have := S.mono (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num) hu h4'
      simp only at this
      rw [S.zero_re] at this; exact this.ne'
    have h6 : (ψ u).re ≠ 0 := by
      have := S'.mono (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num) hu h4'
      simp only at this
      rw [S'.zero_re] at this; exact this.ne'
    have h7 := h1 _ h5 (by rwa [Real.dist_eq, sub_zero] at h2)
    have h8 := a1 u hu h7.1 (side_marks h6)
    rw [h7.2] at h8
    have h9 : (sideWord σ (-(b / lam k)) (b / lam k - 2)).heights k (ψ u).re = σ.sign * (lam k - b) := side_heights hl hb hb2 h6
    have h10 : σ.sign * (lam k - b) = (sideWord σ (-(b / lam k)) (b / lam k - 2)).heights k (ψ u).re + e' := h8
    rw [h9] at h10; linarith
  obtain ⟨d, hd1, hd2, hd3, t', ht', hd4⟩ := a2 he' r hr1 t ht hin
  refine ⟨d, hd1, hd2, hd3, ?_⟩
  -- back from the pocket
  have hpast := N5_3Fin.pasted_of_reads hp.past
  have hgood := N5_3Fin.good_pasted hpast
  have hbr : (P.branch (tp k σ b W h)).map P.chart = tp k σ b W h :=
    N14_1.map_branch hP (miss_ends hp.clear hp.miss hP hs) hp.clear.1.2.1 hp.clear.1.2.2.1 hgood.1 hgood.2.1 hgood.2.2.1 (hpast.2.2.2.1 P hP hs)
  have hbg := N5_3Fin.branch_good hpast hP hs
  have hd4' : d.map (lft ψ) = (P.branch (tp k σ b W h)).part 0 t' := by
    rw [hd4, ← N27_4Fin.markPath_eq hgood hP hs hF hpast]
  have hbc : ContinuousOn P.chart (P.branch (tp k σ b W h)).trace := (chart_cont hP).mono hbg.2.2.2
  obtain ⟨φ, hφ, -, hφ2⟩ := N63_6Fin.exists_run hbc
  have hK := (N63_6Fin.hd_compact r).image OnePoint.continuous_coe
  have hup : MapsTo (lft ψ) (pt '' hd r) (closure half) := by
    rintro _ ⟨z, hz, rfl⟩
    exact N6_1.pt_mem_closure_half' (S'.up (mem_ball_zero_iff.2 (hz.2.trans_lt hr1.2)) hz.1)
  refine ⟨φ t', hφ.maps ht', ?_⟩
  rw [← hbr, ← hφ2 t' ht', ← hd4', N17_2Chart.map_map hK isClosed_closure.isCompact hd1 (N63_6Fin.lft_cont S'.hol.continuousOn hr1.2) hup (chart_cont hP)]
  refine N17_2Chart.map_congr hd1 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (hψ z (mem_ball_zero_iff.2 (hz.2.trans_lt hr1.2)) hz.1).symm

end IGBlueprint.Lib.N65_1Fin
