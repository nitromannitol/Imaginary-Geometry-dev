import IGBlueprint.Lib.N80_5FinMlf
import IGBlueprint.Lib.N80_5FinBnkGap
import IGBlueprint.Lib.N50_2FinZSep
import IGBlueprint.Lib.N22_1PassiveUnique

/-!
# Node 80.5, `MeanLimitF`: the open piece `GapStep` is true

`gap_core'`, `gapMark'`: the proofs of `gap_core` and `gapMark` (`N80_5FinBnkGap`), taken over, without the premise `separated`: the force mark may
lie at the driver (gap 0) or one turn above it (gap one turn). Only the strict bounds of `xf` became weak ones, and the last two clauses are read from `gap_core'`.
`gapStep`: the passive gap along the continued path (`N50_2FinZ.exists_passive`) is the gap which `GapStep` asks for.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinMlf

section Taken

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin.Grw IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg
open IGBlueprint.Lib.N80_5FinLch (arc)
open IGBlueprint.Lib.N80_5FinBnk (ReadsForce far arms ray_match)

variable {J : AnnularCut} {e : PlaneRay} {Θ' : ℂ → ℂ} {θ' : ℝ → ℝ}

/-- The angle of the force mark, on the lift of the driver, is the driver minus the passive gap. -/
theorem gap_core' (hJ : J.marked) (he : e.generated) (h2 : J.stub = e.prefixTo J.time) (hp : e.passiveTo J.time)
    (hgrow : ∀ s : ℝ, ∃ (I : AnnularCut) (A : Curve), I.marked ∧ I.time ≤ s ∧ A.Simple ∧ A.start = I.start false ∧ A.trace ⊆ I.strip ∪ I.base ∧
      I.growthCut A J.modulus J) (S' : StripC J e Θ' θ') : θ' J.force = θ' J.driver + -e.X J.time := by
  have hπ := Real.two_pi_pos
  have hft : fullTurn = 2 * π := rfl
  have tip : ∀ {K : AnnularCut}, K.marked → K.stub = e.prefixTo K.time → K.readsTip e := fun {K} hK hs => by
    obtain ⟨f, hf, hs', htip⟩ := hK.2.2.2.2.2.2.2.1
    obtain ⟨-, i2, i3⟩ := same_end hf he (hs'.symm.trans hs)
    unfold AnnularCut.readsTip at htip ⊢; rw [← i2, ← i3]; exact htip
  have hX : e.X J.time ∈ Icc 0 fullTurn := ((he J.time).2.2.2 J.time le_rfl).1
  -- the angle of the force mark over the driver, one turn up; it does not depend on the chart
  have hdc : cis (θ' J.driver) = cis (e.w J.time) := by
    have := strip_near (J := J) hJ.2.2.2.1 J.driver
    exact tendsto_nhds_unique (S'.lim J.driver) (tip hJ h2)
  set xf : ℝ := θ' J.force + 2 * π - θ' J.driver with hxf
  have hfi : J.force - J.driver ∈ Icc 0 fullTurn := hJ.2.2.2.2.2.2.1
  have hx0 : 0 ≤ xf := by
    have := S'.anti.antitone (show J.force ≤ J.driver + 2 * π by have := hfi.2; rw [hft] at this; linarith)
    rw [S'.perθ] at this; linarith
  have hx1 : xf ≤ 2 * π := by have := S'.anti.antitone (show J.driver ≤ J.force by linarith [hfi.1]); linarith
  set xe : ℝ := e.cut J.time with hxe
  have hxe0 : 0 ≤ xe := by rw [hxe]; unfold PlaneRay.cut; linarith [hX.2]
  have hxe1 : xe ≤ 2 * π := by rw [hxe]; unfold PlaneRay.cut; linarith [hX.1]
  suffices h : xf = xe by
    have : xe = 2 * π - e.X J.time := rfl
    linarith
  by_contra hne
  set δ : ℝ := |xe - xf| with hδ
  have hδ0 : 0 < δ := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  -- a cut of an early time
  obtain ⟨s, hs1, hs2⟩ : ∃ s < J.time, Real.exp s * (2 * π) ^ 2 < Real.exp J.time * (δ / 2) ^ 2 := by
    have h3 : Tendsto (fun s => Real.exp s * (2 * π) ^ 2) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.mul_const ((2 * π) ^ 2)
    obtain ⟨s, a, b⟩ := ((eventually_lt_atBot J.time).and (h3.eventually (gt_mem_nhds
      (show 0 < Real.exp J.time * (δ / 2) ^ 2 by positivity)))).exists
    exact ⟨s, a, b⟩
  obtain ⟨I, A, hI, hIs, hA, hAs, hAt, hg⟩ := hgrow s
  have hstI := (N80_5FinStb.stub_on hI he (h2 ▸ hg.2.2.2.2.1.1)).2
  obtain ⟨-, -, -, ht, -, T, hT, hst, hgr⟩ := hg
  obtain ⟨σ, hC, hσ⟩ := piece_of hI he hstI h2 ht hA hAs hAt hT hst
  set t : ℝ≥0 := (J.time - I.time).toNNReal with htdef
  have htc : (t : ℝ) = J.time - I.time := Real.coe_toNNReal _ (sub_pos.2 ht).le
  have htJ : J.time = I.time + t := by rw [htc]; ring
  have hA' := N28_1Fin.inward_allGen he I.time
  set W := (e.inward I.time).W with hW
  have hcis : cis (W t) = cis (e.w J.time) := by rw [hW, N28_1Fin.cis_inward, cis_w, htJ]
  obtain ⟨Θ₀, θ₀, S₀, hθ₀⟩ := strip_chart_at hI he hstI (tip hI hstI) (c := e.w I.time) rfl
  -- the chart of the new cut with the driver on the path
  obtain ⟨n, hn⟩ := N79_Arms.cis_eq_turns (hcis.trans hdc.symm)
  have S₁ := S'.turn n
  have hd1 : θ' J.driver + n * (2 * π) = W t := by linarith
  obtain ⟨r1, r2⟩ := arms hI he hstI S₀ hJ S₁ htJ hθ₀ hC (hσ.trans htc.symm) hd1 hgr
  have hF : θ' J.force + n * (2 * π) = W t + xf - 2 * π := by rw [hxf]; linarith
  have r1' : ∀ y ∈ Icc (W t + xf - 2 * π) (W t), _ := fun y hy => r1 y (by rw [← hF] at hy; exact hy)
  have r2' : ∀ y ∈ Icc (W t - 2 * π) (W t + xf - 2 * π), _ := fun y hy => r2 y (by rw [← hF] at hy; exact hy)
  have htip : ∀ v ≤ t, ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverTip W v = Θ₀ (value ((A.part 0 T).run u)) := fun v hv => by
    have h3 : (v : ℝ) ∈ Icc (σ 0) (σ 1) := by rw [hC.zero, hσ, ← htc]; exact ⟨v.2, NNReal.coe_le_coe.2 hv⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc zero_le_one hC.cont h3
    have h4 := hC.lift_eq hI he hstI S₀ hθ₀ hu
    rw [huv, Real.toNNReal_coe] at h4
    exact ⟨u, hu, h4⟩
  have down : ∀ y : ℝ, N23_1.radialCoverInv W t (y : ℂ) = N23_1.radialCoverInv W t ((y + 2 * π : ℝ) : ℂ) - 2 * π := fun y => by
    have h3 := (N23_1.radialCoverInv_spec hA'.cont (hA'.gen0 t)).2.2.2.2.2.2 (y : ℂ) 1
    rw [Int.cast_one, mul_one, show (y : ℂ) + 2 * π = ((y + 2 * π : ℝ) : ℂ) by push_cast; ring] at h3
    rw [h3]; ring
  have hp' : e.passiveTo (I.time + t) := htJ ▸ hp
  -- a point far from the separator reads the path
  have key : ∀ x ∈ Ioo 0 (2 * π), δ / 2 ≤ |xe - x| → (x < xe ∧ ∃ a ≤ t, N23_1.radialCoverInv W t ((W t + x : ℝ) : ℂ) = N23_1.radialCoverTip W a) ∨
      (xe < x ∧ ∃ a ≤ t, N23_1.radialCoverInv W t ((W t + x : ℝ) : ℂ) = N23_1.radialCoverTip W a + 2 * π) := fun x hx hxd => by
    have e1 : W t + x - W t = x := by ring
    have hc : e.cut (I.time + t) = xe := by rw [← htJ]
    have hne' : x ≠ xe := by rintro rfl; rw [sub_self, abs_zero] at hxd; linarith
    have h3 := arc he hp' (S := I.time) (T := t) (y := W t + x) (by rw [← hW, e1]; exact hx) (by rw [← hW, e1, hc]; exact hne')
      (by rw [← htJ]; exact hX)
    rw [← hW, e1, hc] at h3
    rcases h3 with ⟨x₀, -, ho, -⟩ | h3 | h3
    · exfalso
      rw [← htJ] at ho
      have h4 := far ht hp ho
      have h5 : (δ / 2) ^ 2 ≤ (e.cut J.time - x) ^ 2 := by rw [← sq_abs (e.cut J.time - x)]; exact pow_le_pow_left₀ (by positivity) hxd 2
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos J.time).le
      have h7 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hIs) (sq_nonneg (2 * π))
      linarith
    · exact Or.inl h3
    · exact Or.inr h3
  rcases lt_or_gt_of_ne hne with h | h
  · -- the force mark is below the separator
    have hδe : δ = xe - xf := abs_of_pos (sub_pos.2 h)
    refine no_interval hI he hstI S₀ hC t (F := W t + (xf + δ / 4) - 2 * π) (F' := W t + (xf + δ / 2) - 2 * π) (by linarith)
      (fun y hy => r1' y ⟨by linarith [hy.1], by linarith [hy.2]⟩) fun y hy => Or.inr ?_
    have hy1 := hy.1
    have hy2 := hy.2
    rcases key (y + 2 * π - W t) ⟨by linarith, by linarith⟩ (by rw [abs_of_pos (by linarith)]; linarith) with ⟨-, a, ha, h3⟩ | ⟨h3, -⟩
    · obtain ⟨u, hu, h4⟩ := htip a ha
      refine ⟨u, hu, ?_⟩
      rw [down, ← h4, ← h3]; congr 3; push_cast; ring
    · linarith
  · -- the force mark is beyond the separator
    have hδe : δ = xf - xe := by rw [hδ, abs_sub_comm]; exact abs_of_pos (sub_pos.2 h)
    refine no_interval hI he hstI S₀ hC t (F := W t + (xf - δ / 2) - 2 * π) (F' := W t + (xf - δ / 4) - 2 * π) (by linarith)
      (fun y hy => Or.inr ?_) fun y hy => r2' y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hy1 := hy.1
    have hy2 := hy.2
    rcases key (y + 2 * π - W t) ⟨by linarith, by linarith⟩ (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) with ⟨h3, -⟩ | ⟨-, a, ha, h3⟩
    · linarith
    · obtain ⟨u, hu, h4⟩ := htip a ha
      refine ⟨u, hu, ?_⟩
      rw [down, ← h4, show ((y + 2 * π : ℝ) : ℂ) = ((W t + (y + 2 * π - W t) : ℝ) : ℂ) by push_cast; ring, h3]; ring

/-- **The force mark is the passive gap**, also for a cut which is not separated. -/
theorem gapMark' {J : AnnularCut} {e : PlaneRay} (hJ : J.marked) (he : e.canonicalTo J.time) (h2 : J.stub = e.prefixTo J.time)
    (hgrow : ∀ s : ℝ, ∃ (I : AnnularCut) (A : Curve), I.marked ∧ I.time ≤ s ∧ A.Simple ∧ A.start = I.start false ∧ A.trace ⊆ I.strip ∪ I.base ∧
      I.growthCut A J.modulus J) : ReadsForce J e := by
  obtain ⟨g, hgg, hgs⟩ := N80_5FinStb.marked_ray hJ
  obtain ⟨h3, n, h4⟩ := ray_match hgg he.1 (hgs.symm.trans h2)
  have hXI : ∀ s, e.X (min s J.time) ∈ Icc 0 fullTurn := fun s => (he.1.2.2.2 _ (min_le_right _ _)).1
  set f : PlaneRay := ⟨g.U, fun s => e.X (min s J.time), g.η⟩ with hf
  have hfg : f.generated := fun T => by
    obtain ⟨a, b, c, d⟩ := hgg T
    exact ⟨a, b, c, fun s hs => ⟨hXI s, (d s hs).2.1, (d s hs).2.2.1, (d s hs).2.2.2⟩⟩
  have hfs : J.stub = f.prefixTo J.time := hgs
  have hfp : f.passiveTo J.time := N26_1Fin.passiveTo_shift (e := e) (c := n * fullTurn) (fun u hu => h4 u hu)
    (fun u hu => by show e.X (min u J.time) = _; rw [min_eq_left hu]) he.2
  have tip : J.readsTip f := by
    obtain ⟨k, hk, hs', htip⟩ := hJ.2.2.2.2.2.2.2.1
    obtain ⟨-, i2, i3⟩ := same_end hk hfg (hs'.symm.trans hfs)
    unfold AnnularCut.readsTip at htip ⊢; rw [← i2, ← i3]; exact htip
  obtain ⟨Θ, θ, S, hθw⟩ := strip_chart_at hJ hfg hfs tip (c := f.w J.time) rfl
  have h50 := gap_core' hJ hfg hfs hfp hgrow S
  have hfX : f.X J.time = e.X J.time := by show e.X (min _ _) = _; rw [min_self]
  have h5 : cis (θ J.force) = cis (f.v J.time) := by rw [h50, hθw]; rfl
  have h6 := S.lim J.force
  have hj : f.j J.time = e.j J.time := by
    have h1 : f.trace J.time = e.trace J.time := by
      unfold PlaneRay.trace
      rw [show f.η '' Iic J.time = e.η '' Iic J.time from image_congr fun t ht => h3 ht]
    unfold PlaneRay.j PlaneRay.inv; rw [h1]
  have hv : cis (f.v J.time) = cis (e.v J.time) := by
    show cis (f.w J.time - f.X J.time) = cis (e.w J.time - e.X J.time)
    rw [sub_eq_add_neg, sub_eq_add_neg, show f.X J.time = e.X J.time by show e.X (min _ _) = _; rw [min_self]]
    refine cis_add_congr ?_ _
    rw [cis_w, cis_w, show f.U J.time = e.U J.time + n * fullTurn from h4 _ le_rfl,
      show -(e.U J.time + n * fullTurn) = -e.U J.time + ((-n : ℤ) : ℝ) * (2 * π) by unfold fullTurn; push_cast; ring, N79_Arms.cis_turns]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [h5, hv, hj] at h6; exact h6
  · rw [h, hfX] at h50; linarith
  · have hper := S.perθ J.driver
    rw [show J.driver + 2 * π = J.force by rw [h]; rfl] at hper
    rw [hper, hfX] at h50
    show e.X J.time = 2 * π
    linarith

end Taken

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5FinApf

/-- **`GapStep` holds.** -/
theorem gapStep (p : PairParameters) : GapStep p := by
  intro M s K V c a x _ h t ht e he hea
  have hU : Continuous e.U := by
    refine continuous_iff_continuousAt.2 fun r => ((he (r + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith)))
  obtain ⟨X, hX1, hX2, hX3⟩ := N50_2Fin.LastZ.exists_passive hU e.η
  have hfg : PlaneRay.generated ⟨e.U, X, e.η⟩ := fun T => by
    obtain ⟨h1, h2, h3, h4⟩ := he T
    exact ⟨h1, h2, h3, fun s hs => ⟨hX1 s, (h4 s hs).2.1, (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩
  have hac := N80_5FinApp.rayAt_cont (p.seed c) h.ray
  have hga : a.geometricTo t := N30_1PastGeometry.geometricTo_mono h.ray.2.1.1 ht
  obtain ⟨n, hn⟩ := N27_1.StoppedRead.U_shift_of_prefix_to (he t) hga fun r hr => hea r hr
  have hpa : (⟨e.U, a.X, e.η⟩ : PlaneRay).passiveTo t :=
    N26_1Fin.passiveTo_shift (e := a) (c := n * fullTurn) (fun u hu => hn u hu) (fun u _ => rfl) (passive_mono h.ray.2.1.2 ht)
  have hXa : ∀ r ≤ t, X r = a.X r := fun r hr =>
    N22_1.passive_separator_unique_to (e := ⟨e.U, X, e.η⟩) (f := ⟨e.U, a.X, e.η⟩) (hX3 t) hpa (fun _ _ => rfl) hU hU hX2 hac.2
      (fun u _ => hX1 u) (fun u hu => (hga.2.2.2 u hu).1) hr
  refine ⟨X, hX1, hXa, hX2.continuousWithinAt, fun i _ hst => ?_⟩
  refine gapMark' (h.st.1 i).1 ⟨hfg _, hX3 _⟩ hst fun r => ?_
  obtain ⟨j, hj⟩ := h.low r
  obtain ⟨A', -, hg'⟩ := h.gr j (max i.1.1 j.1.1) (le_max_right _ _)
  obtain ⟨A, hA, hg⟩ := h.gr i (max i.1.1 j.1.1) (le_max_left _ _)
  exact ⟨_, A, (h.good _).1, hg'.2.2.2.1.le.trans hj, hA.1, hA.2.1, hA.2.2.2, hg⟩

end IGBlueprint.Lib.N80_5FinMlf
