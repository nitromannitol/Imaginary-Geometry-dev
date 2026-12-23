import IGBlueprint.Lib.N79_1CmnOutTrn
import IGBlueprint.Lib.N79_1PosFsm
import IGBlueprint.Lib.N79_1PosTub

/-!
# Node 79.1, `CutMean`, part `OuterEdge`: the physical mean at the outer edge, read in the disk

`edgeVal p M x` is the outer datum plus the slope at the disk angle `x`; it depends only on the outer lines and has the period `2π`.
`read_lim`: `physicalMean` tends to it at the disk angle `θ`, if `θ` is outside a countable set. `read_bdd`: it is bounded near each disk angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_2 IGBlueprint.QLines
open scoped Real

namespace IGBlueprint.Lib.N79_1Cmn.Out

variable {I : AnnularCut}

/-- The boundary value at the disk angle `x`. -/
def edgeVal (p : PairParameters) (M : OuterObservation) (x : ℝ) : ℝ := M.height p x + AnnularCut.γ p * x

theorem edgeVal_turn (p : PairParameters) (M : OuterObservation) (x : ℝ) (k : ℤ) :
    edgeVal p M (x + k * (2 * π)) = edgeVal p M x := by
  have h2 := Real.two_pi_pos
  have hf : ⌊(x + k * (2 * π)) / (2 * π)⌋ = ⌊x / (2 * π)⌋ + k := by
    rw [add_div, mul_div_cancel_right₀ _ h2.ne', Int.floor_add_intCast]
  unfold edgeVal OuterObservation.height AnnularCut.γ fullTurn
  rw [hf]
  have e : x + k * (2 * π) - 2 * π * ((⌊x / (2 * π)⌋ + k : ℤ) : ℝ) = x - 2 * π * (⌊x / (2 * π)⌋ : ℤ) := by push_cast; ring
  rw [e]
  push_cast
  field_simp
  ring

/-- The physical mean read in the strip. -/
theorem mean_strip (p : PairParameters) (hI : I.marked) {w : ℂ} (hw : w ∈ strip I.modulus) :
    I.physicalMean p (phys I w) = I.regularMean p w + (AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w) := by
  have h : I.physicalMean p (phys I w) - AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w =
    I.regularMean p w - AnnularCut.γ p * w.im := N79_1PosSta.read_mean p hI hw
  linarith

/-- The correction at the outer edge. -/
theorem corr_edge (p : PairParameters) (hI : I.marked) (y : ℝ) :
    Tendsto (fun w => AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w)
      (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (AnnularCut.γ p * (I.edgeAngle y - y))) := by
  have hne : (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)).NeBot := neBot_edge hI.2.2.2.1 y
  obtain ⟨L, hL⟩ := AnnularCut.exists_edge_limit I hI y
  have hL' : Tendsto I.diskLift (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 L) := hL
  have he : L.im = I.edgeAngle y := by
    show _ = (limUnder (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift).im
    rw [hL'.limUnder_eq]
  have h1 := (Complex.continuous_im.tendsto L).comp hL'
  rw [he] at h1
  have h2 : Tendsto (fun w : ℂ => w.im) (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 y) := by
    have h := Complex.continuous_im.tendsto ((I.modulus : ℂ) + y * Complex.I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := ((h1.sub h2).const_mul (AnnularCut.γ p)).add ((turn_edge hI y).const_mul (chi p.q))
  rw [mul_zero, add_zero] at h3
  exact h3

theorem mean_edge (p : PairParameters) (hI : I.marked) {y : ℝ} (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) :
    Tendsto (fun w => I.physicalMean p (phys I w)) (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝 (edgeVal p I.outer (I.edgeAngle y))) := by
  have h1 : Tendsto (I.regularMean p) (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.rightHeight p y + AnnularCut.γ p * y)) :=
    N79_1Pos.Fsm.mean_right p hI hy
  have h2 := h1.add (corr_edge p hI y)
  have e : I.rightHeight p y + AnnularCut.γ p * y + AnnularCut.γ p * (I.edgeAngle y - y) = edgeVal p I.outer (I.edgeAngle y) := by
    unfold edgeVal
    rw [(N79_1Pos.right_height (p := p) hI hy).2.2]; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using (mean_strip p hI hw).symm

theorem mean_near (p : PairParameters) (hI : I.marked) (y : ℝ) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I), |I.physicalMean p (phys I w)| ≤ C := by
  obtain ⟨C, hC⟩ := (N79_1PosSta.mean_spec p hI).2.2.1
  have h := (corr_edge p hI y).abs.eventually_lt_const (lt_add_one _)
  refine ⟨C + (|AnnularCut.γ p * (I.edgeAngle y - y)| + 1), ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with w hw hwS
  rw [mean_strip p hI hwS]
  exact (abs_add_le _ _).trans (add_le_add (hC w hwS) hw.le)

/-- **Points of the window which go to the circle in the disk go to the outer edge in the strip.** -/
theorem near_edge (hI : I.marked) {U : Ultrafilter ℂ} (hU : points I.window ∈ U) {θ : ℝ}
    (hd : Tendsto (outChart I.outer) U (𝓝 (cis θ))) : ∃ (y : ℝ) (g : ℂ → ℂ), cis (I.edgeAngle y) = cis θ ∧
      Tendsto g U (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) ∧ ∀ᶠ z in U, phys I (g z) = z := by
  classical
  have hm : 0 < I.modulus := hI.2.2.2.1
  set m := I.modulus with hmd
  have hex : ∀ z : ℂ, ∃ w : ℂ, z ∈ points I.window → w ∈ strip m ∧ w.im ∈ Icc 0 (2 * π) ∧ phys I w = z := fun z => by
    by_cases hz : z ∈ points I.window
    · obtain ⟨w, h⟩ := phys_turn hI hz
      exact ⟨w, fun _ => h⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose g hg using hex
  have hK : IsCompact ((Icc 0 m) ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
  have hKU : (Icc 0 m) ×ℂ (Icc 0 (2 * π)) ∈ U.map g := by
    refine Ultrafilter.mem_map.2 (mem_of_superset hU fun z hz => ?_)
    exact ⟨Ioo_subset_Icc_self (hg z hz).1, (hg z hz).2.1⟩
  obtain ⟨w₀, hw₀, hlim⟩ := hK.ultrafilter_le_nhds' _ hKU
  have hgS : ∀ᶠ z in (U : Filter ℂ), g z ∈ strip m := mem_of_superset hU fun z hz => (hg z hz).1
  have hgz : ∀ᶠ z in (U : Filter ℂ), phys I (g z) = z := mem_of_superset hU fun z hz => (hg z hz).2.2
  have hgl : Tendsto g U (𝓝[strip m] w₀) := tendsto_nhdsWithin_iff.2 ⟨hlim, hgS⟩
  have hd' : Tendsto (fun z => I.diskLog (g z)) U (𝓝 (cis θ)) := by
    refine hd.congr' (hgz.mono fun z hz => ?_)
    show outChart I.outer z = I.diskLog (g z)
    rw [← disk_read, hz]
  have hw : w₀ = (w₀.re : ℂ) + w₀.im * Complex.I := (Complex.re_add_im w₀).symm
  have hr0 : w₀.re ∈ Icc 0 m := hw₀.1
  rcases hr0.2.eq_or_lt with h1 | h1
  · refine ⟨w₀.im, g, ?_, ?_, hgz⟩
    · rw [hw, h1] at hgl
      exact tendsto_nhds_unique ((diskLog_edge hI w₀.im).comp hgl) hd'
    · rwa [hw, h1] at hgl
  · exfalso
    have hin : ∃ b : ℂ, ‖b‖ < 1 ∧ Tendsto I.diskLog (𝓝[strip m] w₀) (𝓝 b) := by
      rcases hr0.1.eq_or_lt with h2 | h2
      · rw [hw, ← h2, Complex.ofReal_zero, zero_add]
        exact inner_lt hI w₀.im
      · have hwS : w₀ ∈ strip m := ⟨h2, h1⟩
        refine ⟨I.diskLog w₀, diskLog_lt hI hwS, ?_⟩
        obtain ⟨⟨hld, hle, -⟩, -⟩ := cut_lift hI
        have hc : ContinuousOn I.diskLog (strip m) := hld.cexp.continuousOn.congr fun w hw => (hle w hw).symm
        exact hc w₀ hwS
    obtain ⟨b, hb, hbl⟩ := hin
    have h3 := tendsto_nhds_unique (hbl.comp hgl) hd'
    rw [h3, norm_cis] at hb
    exact lt_irrefl _ hb

/-- The disk angles at which nothing is said. -/
def bad (I : AnnularCut) : Set ℝ := ⋃ c ∈ (I.rightBank.changes : Set ℝ), range fun k : ℤ => I.edgeAngle c + k * (2 * π)

theorem bad_countable (I : AnnularCut) : (bad I).Countable :=
  I.rightBank.changes.countable_toSet.biUnion fun _ _ => countable_range _

theorem good_of (hI : I.marked) {θ y : ℝ} (hθ : θ ∉ bad I) (h : cis (I.edgeAngle y) = cis θ) :
    y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes := fun hc => by
  obtain ⟨k, hk⟩ := cis_eq_cis h
  refine hθ (mem_biUnion hc ⟨⌊y / fullTurn⌋ - k, ?_⟩)
  have h1 := N79_1Pos.edge_turns hI y ⌊y / fullTurn⌋
  have h2 : (fullTurn : ℝ) = 2 * π := rfl
  show I.edgeAngle _ + _ = θ
  rw [h1, hk, h2]
  push_cast
  ring

/-- the points of the window near the disk angle `θ` -/
def spot (W : Window) (d : ℂ → ℂ) (θ : ℝ) : Filter ℂ := comap d (𝓝 (cis θ)) ⊓ 𝓟 (points W)

theorem spot_ultra {W : Window} {d : ℂ → ℂ} {θ : ℝ} {U : Ultrafilter ℂ} (h : ↑U ≤ spot W d θ) :
    points W ∈ U ∧ Tendsto d U (𝓝 (cis θ)) :=
  ⟨le_principal_iff.1 (h.trans inf_le_right), tendsto_iff_comap.2 (h.trans inf_le_left)⟩

/-- **The boundary value of the physical mean at a disk angle.** -/
theorem read_lim (p : PairParameters) (hI : I.marked) {θ : ℝ} (hθ : θ ∉ bad I) :
    Tendsto (I.physicalMean p) (spot I.window (outChart I.outer) θ) (𝓝 (edgeVal p I.outer θ)) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨h1, h2⟩ := spot_ultra hU
  obtain ⟨y, g, hy, hg, hgz⟩ := near_edge hI h1 h2
  have h3 := (mean_edge p hI (good_of hI hθ hy)).comp hg
  obtain ⟨k, hk⟩ := cis_eq_cis hy
  rw [hk, edgeVal_turn] at h3
  exact h3.congr' (hgz.mono fun z hz => congrArg _ hz)

theorem bdd_of_ultra {α : Type*} {l : Filter α} {f : α → ℝ}
    (h : ∀ U : Ultrafilter α, ↑U ≤ l → ∃ C, ∀ᶠ x in (U : Filter α), |f x| ≤ C) : ∃ C, ∀ᶠ x in l, |f x| ≤ C := by
  by_contra hn
  push Not at hn
  have h1 : (map (fun x => |f x|) l ⊓ atTop).NeBot := by
    rw [inf_neBot_iff_frequently_right]
    intro q hq
    obtain ⟨C, hC⟩ := eventually_atTop.1 hq
    exact frequently_map.2 ((hn C).mono fun x hx => hC _ hx.le)
  rw [← Filter.push_pull, map_neBot_iff] at h1
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (l ⊓ comap (fun x => |f x|) atTop)
  obtain ⟨C, hC⟩ := h U (hU.trans inf_le_left)
  have h2 : Tendsto (fun x => |f x|) (U : Filter α) atTop := tendsto_iff_comap.2 (hU.trans inf_le_right)
  obtain ⟨x, hx1, hx2⟩ := (hC.and (h2.eventually_gt_atTop C)).exists
  exact absurd hx1 (not_le.2 hx2)

theorem read_bdd (p : PairParameters) (hI : I.marked) (θ : ℝ) :
    ∃ C, ∀ᶠ z in spot I.window (outChart I.outer) θ, |I.physicalMean p z| ≤ C := by
  refine bdd_of_ultra fun U hU => ?_
  obtain ⟨h1, h2⟩ := spot_ultra hU
  obtain ⟨y, g, -, hg, hgz⟩ := near_edge hI h1 h2
  obtain ⟨C, hC⟩ := mean_near p hI y
  refine ⟨C, ?_⟩
  filter_upwards [hg.eventually hC, hgz] with z h3 h4
  rwa [h4] at h3

end IGBlueprint.Lib.N79_1Cmn.Out
