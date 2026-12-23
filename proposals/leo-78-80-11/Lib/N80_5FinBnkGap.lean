import IGBlueprint.Lib.N80_5FinBnkGeo
import IGBlueprint.Lib.N80_5FinBnkTxt
import IGBlueprint.Lib.N80_5FinLchCut
import IGBlueprint.Lib.N80_5FinStbRay
import IGBlueprint.Lib.N80_3FinGrwTop
import IGBlueprint.Lib.N26_1FinPas

/-!
# Node 80.5: the force mark of a cut is the passive gap of the ray

`GapMark`: a separated cut `J` on a ray which is canonical up to its time, grown along a line from cuts of arbitrarily early times, has its force
mark at the gap of the ray (`ReadsForce`).
`arms`: what `grownAlong` says about the two sides of the force mark, in the coordinates of the radial path after the time of `I`.
`far`: an old point is near the passive separator, if the time is long.
Proof: between the force mark and the separator there would be an interval of points which are not old (`far`); by passivity (`N80_5FinLch.arc`)
they read the path on one side, by `arms` on the other side; `N80_3Fin.Grw.no_interval` excludes this.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinBnk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin.Grw IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg
open IGBlueprint.Lib.N80_5FinLch (arc)

/-- **The force mark is the passive gap**, for a separated cut grown from cuts of arbitrarily early times. -/
def GapMark : Prop :=
  ∀ (J : AnnularCut) (e : PlaneRay), J.marked → J.separated → e.canonicalTo J.time → J.stub = e.prefixTo J.time →
    (∀ s : ℝ, ∃ (I : AnnularCut) (A : Curve), I.marked ∧ I.time ≤ s ∧ A.Simple ∧ A.start = I.start false ∧ A.trace ⊆ I.strip ∪ I.base ∧
      I.growthCut A J.modulus J) → ReadsForce J e

/-- An old point is near the passive separator. -/
theorem far {e : PlaneRay} {s t : ℝ} (hst : s < t) (hp : e.passiveTo t) {x y : ℝ} (h : e.oldPoint s t x y) :
    Real.exp t * (e.cut t - y) ^ 2 ≤ Real.exp s * (2 * π) ^ 2 := by
  have h1 := (hp.2 s t hst le_rfl ⟨y, x, h⟩).1
  refine closure_minimal (t := {v | Real.exp t * (v - y) ^ 2 ≤ Real.exp s * (2 * π) ^ 2}) ?_ (isClosed_le (by fun_prop) (by fun_prop)) h1
  rintro v ⟨x', g', a1, a2, a3⟩
  obtain ⟨g, b1, b2, b3⟩ := h
  have h2 := N21_3.old_path_contract hst.le b3 a3
  have c1 := (a3 s ⟨le_rfl, hst.le⟩).1
  have c2 := (b3 s ⟨le_rfl, hst.le⟩).1
  unfold fullTurn at c1 c2
  have h3 : (g' s - g s) ^ 2 ≤ (2 * π) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith [c1.1, c1.2, c2.1, c2.2]
  have h4 : g' t - g t = v - y := by linarith
  rw [h4] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _))

section
variable {I J : AnnularCut} {e : PlaneRay} {Θ Θ' : ℂ → ℂ} {θ θ' : ℝ → ℝ} {C : Curve} {σ : ℝ → ℝ}

/-- **The two sides of the force mark** in the coordinates of the radial path. -/
theorem arms (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ) (hJ : J.marked) (S' : StripC J e Θ' θ')
    {t : ℝ≥0} (ht : J.time = I.time + t) (hθ : θ I.driver = e.w I.time) (hC : Piece I e C σ) (h1 : σ 1 = t)
    (hθ' : θ' J.driver = (e.inward I.time).W t) (hgr : I.grownAlong C J) :
    (∀ y ∈ Icc (θ' J.force) ((e.inward I.time).W t),
      (∃ s ∈ Icc (e.w I.time - (e.w I.time - θ I.force)) (e.w I.time), N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = Θ (value (C.run u))) ∧
    (∀ y ∈ Icc ((e.inward I.time).W t - 2 * π) (θ' J.force),
      (∃ s ∈ Icc (e.w I.time - 2 * π) (e.w I.time - (e.w I.time - θ I.force)), N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = (s : ℂ)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, N23_1.radialCoverInv (e.inward I.time).W t (y : ℂ) = Θ (value (C.run u)) - 2 * π) := by
  have hm := hI.2.2.2.1
  have hIf := hI.2.2.2.2.2.2.1
  have hJf := hJ.2.2.2.2.2.2.1
  obtain ⟨Φ, hc, hΦ, -, hd, hl, hr⟩ := hgr
  have hg := glue hI he hst S hJ S' ht hθ hC h1 hθ' hc hΦ hd
  have hread := fun (y : ℝ) (z : ℂ) hz hl => read_edge he S hJ S' (y := y) (z := z) (fun w hw => (hΦ w hw).1) hg hz hl
  have h0m : ∀ s : ℝ, ((s : ℂ) * Complex.I).re ∈ Ico 0 I.modulus := fun s => by simpa using hm
  have h2π : fullTurn = 2 * π := rfl
  rw [sub_sub_cancel]
  have surj : ∀ a b : ℝ, a ≤ b → ∀ u ∈ Icc (θ' b) (θ' a), ∃ y ∈ Icc a b, θ' y = u := fun a b hab u hu =>
    intermediate_value_Icc' hab S'.contθ.continuousOn hu
  have hend : θ' (J.driver + fullTurn) = (e.inward I.time).W t - 2 * π := by rw [h2π, S'.perθ, hθ']
  constructor
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := surj J.driver J.force (by linarith [hJf.1]) u (by rwa [hθ'])
    obtain ⟨z, hz, hz'⟩ := hl y hy
    rcases arm_left hC.start hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [uIcc_of_ge (by linarith [hIf.1])] at hs
      refine Or.inl ⟨θ s, ⟨S.anti.antitone hs.2, ?_⟩, (hread y _ (h0m s) hz').trans (S.edge s)⟩
      rw [← hθ]; exact S.anti.antitone hs.1
    · exact Or.inr ⟨u, hu, hread y _ (hC.mem hm hu).1 hz'⟩
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := surj J.force (J.driver + fullTurn) (by linarith [hJf.2]) u (by rwa [hend])
    obtain ⟨z, hz, hz'⟩ := hr y hy
    rcases arm_right hC.start (fun u hu => (hC.mem hm hu).2) hz with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [uIcc_of_le (by linarith [hIf.2])] at hs
      refine Or.inl ⟨θ s, ⟨?_, S.anti.antitone hs.1⟩, (hread y _ (h0m s) hz').trans (S.edge s)⟩
      rw [← hθ, ← S.perθ]; exact S.anti.antitone hs.2
    · refine Or.inr ⟨u, hu, (hread y _ ?_ hz').trans (S.per _ (hC.mem hm hu).1)⟩
      simpa using (hC.mem hm hu).1

/-- **The core**: on a generated ray. -/
theorem gap_core (hJ : J.marked) (hs : J.separated) (he : e.generated) (h2 : J.stub = e.prefixTo J.time) (hp : e.passiveTo J.time)
    (hgrow : ∀ s : ℝ, ∃ (I : AnnularCut) (A : Curve), I.marked ∧ I.time ≤ s ∧ A.Simple ∧ A.start = I.start false ∧ A.trace ⊆ I.strip ∪ I.base ∧
      I.growthCut A J.modulus J) (S' : StripC J e Θ' θ') : cis (θ' J.force) = cis (e.v J.time) := by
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
  have hx0 : 0 < xf := by have := S'.anti (show J.force < J.driver + 2 * π by linarith [hs.2]); rw [S'.perθ] at this; linarith
  have hx1 : xf < 2 * π := by have := S'.anti (show J.driver < J.force by linarith [hs.1]); linarith
  set xe : ℝ := e.cut J.time with hxe
  have hxe0 : 0 ≤ xe := by rw [hxe]; unfold PlaneRay.cut; linarith [hX.2]
  have hxe1 : xe ≤ 2 * π := by rw [hxe]; unfold PlaneRay.cut; linarith [hX.1]
  suffices h : xf = xe by
    have h3 : θ' J.force = θ' J.driver + -e.X J.time := by
      have : xe = 2 * π - e.X J.time := rfl
      linarith
    rw [h3, cis_add_congr hdc]; rfl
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

end

/-- **THE FORCE MARK IS THE PASSIVE GAP.** -/
theorem gapMark : GapMark := by
  intro J e hJ hs he h2 hgrow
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
  obtain ⟨Θ, θ, S, -⟩ := strip_chart_at hJ hfg hfs tip (c := f.w J.time) rfl
  have h5 := gap_core hJ hs hfg hfs hfp hgrow S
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
  · have := hs.1; rw [h, sub_self] at this; exact absurd this (lt_irrefl _)
  · have := hs.2; rw [h, add_sub_cancel_left] at this; exact absurd this (lt_irrefl _)

end IGBlueprint.Lib.N80_5FinBnk
