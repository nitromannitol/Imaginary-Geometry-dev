import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N55_1FinMov
import IGBlueprint.Lib.N45_1FinTip
import IGBlueprint.Lib.N45_1FinCuts
import IGBlueprint.Lib.N48_4FinPck

/-!
# Node 56.1: collisions are on the walls

At a tested cut the boundary point of the separator lies on two neighbouring sheets of the past of the strip path, so it is on the lower wall
(`cut_wall`). The tested cuts are dense and the charts move little in a short time (`Dr.near`), so this holds at every time for the closed wall
(`sep_wall`). At a collision the separator is at the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib InwardLift
open IGBlueprint.Lib.N55_1Fin (Wl Bd Dc)
open IGBlueprint.Lib.N45_1Fin (Dr drv chart drives_pre exp_cl impression_eq fin_cl test_copy turnIcc time_phys)
open IGBlueprint.Lib.N48_4Fin (strip stp stp_cont stp_mid packed_strip Str)
open IGBlueprint.Lib.N29_5Fin (pk pk_mem lineArc Adm lt)

variable {d : InwardLift} {w v : ℝ → ℝ} {a c : Passage}

theorem dr_of (hd : d.valid) (hw : d.drives w) : Dr d w := by
  refine ⟨hd, hw.1, hw.2.1, fun s t hst z hz => ?_⟩
  have h := (drives_pre hw).read s (t - s).toNNReal z (subset_closure hz)
  rw [Real.coe_toNNReal _ (by linarith), add_sub_cancel] at h
  exact congrArg value h

/-- The real part of the logarithm runs from one end to the other. -/
theorem re_ends (hd : d.valid) : Tendsto (Complex.re ∘ d.L) atBot atTop ∧ Tendsto (Complex.re ∘ d.L) atTop atBot := by
  have hre : Complex.re ∘ d.L = fun s => Real.log ‖d.X s‖ := funext fun s => by
    show (d.L s).re = _
    rw [← (hd.2.2.2.2.1 s).1, Complex.norm_exp, Real.log_exp]
  have hbot : Tendsto (fun s => ‖d.X s‖) atBot atTop := by
    refine tendsto_norm_cobounded_atTop.comp ?_
    have h1 := (N24_5.tendsto_cobounded_of_pt (hd.2.1.comp tendsto_neg_atTop_atBot)).comp tendsto_neg_atBot_atTop
    refine h1.congr fun s => ?_
    show d.X (- -s) = _
    rw [neg_neg]
  have htop : Tendsto (fun s => ‖d.X s‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => norm_pos_iff.2 (hd.2.2.2.2.1 _).2⟩
    have := hd.2.2.1.norm
    rwa [norm_zero] at this
  rw [hre]
  exact ⟨Real.tendsto_log_atTop.comp hbot, Real.tendsto_log_nhdsGT_zero.comp htop⟩

/-- The logarithm of the path is in the closed band. -/
theorem log_band {S : ℝ → ℂ} {Y : Curve} (cS : Continuous S) (h1 : Tendsto (Complex.re ∘ S) atBot atTop) (h2 : Tendsto (Complex.re ∘ S) atTop atBot)
    (hY : strip S = Y) (hT : Y.trace ⊆ pt '' Adm a.pos c.pos) (t : ℝ) : S t ∈ Bd a c := by
  obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt t
  have hc : ContinuousOn (fun u => pt (stp S u)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (stp_cont cS h1 h2)
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hc
  have huI := Ioo_subset_Icc_self hu
  have h3 : pt (stp S u) ∈ Y.trace := by
    rw [← hY]
    exact ⟨ψ u, hψ.maps huI, hψ.run u huI⟩
  obtain ⟨z, hz, e⟩ := hT h3
  rw [stp_mid S hu] at e
  have := N29_5Fin.Adm_iff (OnePoint.coe_injective e ▸ hz)
  exact ⟨this.2, this.1⟩

/-- The closed lower wall in the plane. -/
def Fw (a : Passage) : Set Sph := expPacked '' a.packedLine.trace

theorem fw_closed (S : Str a c) : IsClosed (Fw a) := by
  have h1 : a.packedLine.trace ⊆ pt '' Dc := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.packed_point S.la hx
    refine ⟨_, ?_, rfl⟩
    rcases N29_5Fin.Icc_cases hs with rfl | rfl | h
    · exact .inr (.inr N29_5Fin.lineArc_zero)
    · exact .inr (.inl N29_5Fin.lineArc_one)
    · exact .inl (N29_5Fin.lineArc_mem h)
  exact ((isCompact_Icc.image (N17_2Window.continuous_run _)).image_of_continuousOn (N55_1Fin.expPacked_on.mono h1)).isClosed

theorem fw_wall (S : Str a c) {z : ℂ} (hz : z ≠ 0) (h : pt z ∈ Fw a) : ∃ u ∈ Wl a c, z = Complex.exp u := by
  obtain ⟨q, hq, e⟩ := h
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.packed_point S.la hq
  rcases N29_5Fin.Icc_cases hs with rfl | rfl | h
  · rw [N29_5Fin.lineArc_zero, N42_4Fin.expPacked_neg] at e
    exact absurd (OnePoint.coe_injective e).symm hz
  · rw [N29_5Fin.lineArc_one, N42_4Fin.expPacked_one] at e
    exact absurd e.symm (OnePoint.coe_ne_infty _)
  · rw [N29_5Fin.lineArc_mid h, N34_5FinPrj.expPacked_pk] at e
    exact ⟨_, .inl ⟨_, rfl⟩, (OnePoint.coe_injective e).symm⟩

theorem wall_fw (S : Str a c) {u : ℂ} (hu : u ∈ range a.pos) : pt (Complex.exp u) ∈ Fw a :=
  ⟨packed u, N55_1Fin.line_on S.la hu, N34_5FinPrj.expPacked_pk u⟩

variable (hd : d.valid) (hw : d.drives w) (hb : ∀ s, Bornology.IsBounded (d.regionAt s)) (S : Str a c) (hL : ∀ t, d.L t ∈ Bd a c)
include hd hw hb S hL

/-- **At a tested cut the separator is on the lower wall.** -/
theorem cut_wall {s x : ℝ} (h : d.test s (w s) x) : d.f s (cpt x) ∈ Fw a := by
  have h0 : d.impression s x ∈ d.prefixCopy s 0 := test_copy (w := w) h ⟨by simp, by
    have : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
    push_cast; linarith⟩
  have h1 : d.impression s x ∈ d.prefixCopy s (-1) := test_copy (w := w) h ⟨by
    have : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
    push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨_, ⟨t0, -, rfl⟩, e0⟩ := h0
  obtain ⟨_, ⟨t1, -, rfl⟩, e1⟩ := h1
  have e1' : deck (0 + 1) (d.impression s x) = d.L t1 := by
    rw [← e1, N55_1Fin.deck_deck]; exact N55_1Fin.deck0 _
  have e0' : deck 0 (d.impression s x) = d.L t0 := by rw [N55_1Fin.deck0, ← e0, N55_1Fin.deck0]
  have h2 := (N55_1Fin.two_sheets S (d.impression s x) (n := 0) (e0' ▸ (hL t0).1) (e1' ▸ (hL t1).2)).1
  rw [N55_1Fin.deck0] at h2
  have h3 := (chart hw.1 s).lift_exp (z := (x : ℂ)) (by simp) (fin_cl hd hw.1 hb s (exp_cl (by simp)))
  rw [← impression_eq, N45_1Fin.cis_eq] at h3
  exact h3 ▸ wall_fw S h2


/-- **At every time the separator is on the closed lower wall.** -/
theorem sep_wall (hv : Continuous v) (hT : Dense {s | d.test s (w s) (v s)}) (s : ℝ) (he : cis (v s) = cis (w s)) :
    d.f s (cpt (w s)) ∈ Fw a := by
  have hD := dr_of hd hw
  set T := {s | d.test s (w s) (v s)} with hTd
  have hne : (𝓝[Ioi s ∩ T] s).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h1 : closure (Ioi s) ⊆ closure (Ioi s ∩ T) := closure_minimal (hT.open_subset_closure_inter isOpen_Ioi) isClosed_closure
    exact h1 (by rw [closure_Ioi]; exact self_mem_Ici)
  have hcis : Continuous cis := by unfold cis; fun_prop
  have h1 : Tendsto (fun u : ℝ => cis (v u)) (𝓝[Ioi s ∩ T] s) (𝓝 (cis (w s))) := by
    rw [← he]; exact ((hcis.comp hv).tendsto s).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u : ℝ => radialInv (drv w s) (u - s).toNNReal (cis (v u)) - cis (v u)) (𝓝[Ioi s ∩ T] s) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h3⟩ := hD.near s (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show s < s + δ by linarith)), self_mem_nhdsWithin] with u hu hu'
    rw [dist_zero_right]
    have hu : u < s + δ := hu
    have hs : s < u := hu'.1
    exact (h3 _ (by rw [Real.coe_toNNReal _ (by linarith)]; linarith) _ (RadSew.mem_closure_D_cis _)).trans_lt (half_lt_self hε)
  have h3 : Tendsto (fun u : ℝ => radialInv (drv w s) (u - s).toNNReal (cis (v u))) (𝓝[Ioi s ∩ T] s) (𝓝 (cis (w s))) := by
    simpa using h2.add h1
  have h4 : Tendsto (fun u : ℝ => d.f s (pt (radialInv (drv w s) (u - s).toNNReal (cis (v u))))) (𝓝[Ioi s ∩ T] s) (𝓝 (d.f s (pt (cis (w s))))) :=
    ((chart hw.1 s).cont_pt _ (RadSew.mem_closure_D_cis _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall fun u =>
      RadSew.radialInv_mem_closure (hD.drv_cont s) (hD.inv_cont s _) (RadSew.mem_closure_D_cis _)⟩)
  refine (fw_closed S).mem_of_tendsto h4 ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hs : s < u := hu.1
  have h5 := hD.read s (u - s).toNNReal (RadSew.mem_closure_D_cis (v u))
  rw [Real.coe_toNNReal _ (by linarith), add_sub_cancel] at h5
  rw [← h5]
  exact cut_wall hd hw hb S hL hu.2

omit hd hw hb S hL in
/-- **Step 2.** -/
theorem colStep : ColStep := by
  intro a c Y e S hT ⟨j, h⟩ s hs
  dsimp only at h
  obtain ⟨h1, hd, ht, hw, hsep⟩ := h
  have hL := fun t => log_band (a := a) (c := c) hd.2.2.2.1 (re_ends hd).1 (re_ends hd).2 ((packed_strip e j).symm.trans h1) hT t
  have hX : (e.logInward j).phys s = s := by
    have := time_phys hw.1 s
    rwa [ht] at this
  have hne := (hd.2.2.2.2.1 s).2
  have hgap : (-e.U s + j * fullTurn) - (-e.V s + j * fullTurn) = e.X s := by unfold PlaneRay.V; ring
  have hcis : cis (-e.V s + j * fullTurn) = cis (-e.U s + j * fullTurn) := by
    rcases hs with h0 | h0
    · rw [h0] at hgap; exact congrArg cis (by linarith)
    · have : -e.U s + j * fullTurn = (-e.V s + j * fullTurn) + fullTurn * ((1 : ℤ) : ℝ) := by rw [h0] at hgap; push_cast; linarith
      rw [this, N45_1Fin.cis_turn]
  obtain ⟨hode, -, ⟨-, h2⟩ | ⟨⟨hb, hden⟩, hval⟩⟩ := hsep
  · have := (h2 s).2
    rw [hgap] at this
    rcases hs with h0 | h0 <;> rw [h0] at this
    · exact absurd this.1 (lt_irrefl _)
    · exact absurd this.2 (lt_irrefl _)
  · have hv : Continuous fun s => -e.V s + j * fullTurn := continuousOn_univ.1 hode.2.1
    have h3 := sep_wall (a := a) (c := c) hd hw hb S hL hv (by
      refine hden.mono ?_
      rintro s ⟨x, hx⟩
      have e2 : -e.V s + j * fullTurn = x := hval s x hx
      show (e.logInward j).test s _ (-e.V s + j * fullTurn)
      rw [e2]; exact hx) s hcis
    rw [(hw.2.2 s).1, hX] at h3
    exact fw_wall S hne h3

end IGBlueprint.Lib.N56_1Fin
