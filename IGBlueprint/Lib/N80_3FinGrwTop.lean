import IGBlueprint.Lib.N80_3FinGrwFrc
import IGBlueprint.Lib.N80_3FinGrwDrv
import IGBlueprint.Lib.N80_3FinGrwClk
import IGBlueprint.Lib.N80_3FinGrwCom
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N20_0Driver

/-!
# Node 80.3: `GrowStep`

The cuts grown along the line lie on one ray. After the stub its driver is the driver of the given path (`driver`), its tip is the
driver mark of the new cut, and the marked point of the new cut is the marked point of the path (`force_mark`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg Col

/-- Two rays with one stub have one inverse chart and one driver angle at its end. -/
theorem same_end {e e' : PlaneRay} (h : e.generated) (h' : e'.generated) {s : ℝ} (hs : e.prefixTo s = e'.prefixTo s) :
    e.inv s = e'.inv s ∧ e.j s = e'.j s ∧ e.w s = e'.w s := by
  obtain ⟨-, h2, n, h3⟩ := ray_eq h h' hs
  have h4 : e.trace s = e'.trace s := by unfold PlaneRay.trace; rw [image_congr h2]
  have h5 : e.inv s = e'.inv s := by unfold PlaneRay.inv; rw [h4]
  refine ⟨h5, by unfold PlaneRay.j; rw [h5], ?_⟩
  unfold PlaneRay.w fracTurn
  rw [h3 s le_rfl, show e'.U s + n * fullTurn = e'.U s + n * (2 * π) from rfl, N79_Arms.cis_turns]

theorem cis_w (e : PlaneRay) (s : ℝ) : cis (e.w s) = cis (-e.U s) := by
  have he : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by simp [cis, Complex.exp_neg]
  unfold PlaneRay.w
  rw [he, he]; congr 1
  unfold fracTurn
  have h1 : ‖cis (e.U s)‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  have h2 := Complex.norm_mul_exp_arg_mul_I (cis (e.U s))
  rw [h1, Complex.ofReal_one, one_mul] at h2
  exact h2

theorem cis_add_congr {a b : ℝ} (h : cis a = cis b) (c : ℝ) : cis (a + c) = cis (b + c) := by
  obtain ⟨n, hn⟩ := N79_Arms.cis_eq_turns h
  rw [show a + c = b + c + n * (2 * π) by linarith, N79_Arms.cis_turns]

/-- The piece of the line of a growth cut runs along each ray which contains the new stub. -/
theorem piece_of {I J : AnnularCut} (hI : I.marked) {e : PlaneRay} (he : e.generated) (h1 : I.stub = e.prefixTo I.time)
    (h2 : J.stub = e.prefixTo J.time) (ht : I.time < J.time) {A : Curve} (hA : A.Simple) (hAs : A.start = I.start false)
    (hAt : A.trace ⊆ I.strip ∪ I.base) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1)
    (hst : J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value))) :
    ∃ σ, Piece I e (A.part 0 T) σ ∧ σ 1 = J.time - I.time := by
  have hsub : (A.part 0 T).trace ⊆ I.strip ∪ I.base := by
    rw [N60_4Fin.part_tr A le_rfl hT.1.le hT.2.le]
    rintro _ ⟨u, hu, rfl⟩
    exact hAt ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
  have hs : (A.part 0 T).start = I.start false := (N60_4Fin.part_start A 0 T).trans hAs
  obtain ⟨σ, m, c, z, o, h⟩ := ray_clock he (T₀ := I.time) (T₁ := J.time) (cont_read hI hsub)
    (by rw [← h1, ← hI.2.2.2.2.2.1, hs]; rfl) (by rw [← h1, ← hst, h2]) ht
  exact ⟨σ, ⟨N4_5B.simple_part hA le_rfl hT.1 hT.2.le, hsub, hs, m, c, z, h⟩, o⟩

/-- The marked edge point of the first cut in the chart. -/
theorem force_angle {I : AnnularCut} {e : PlaneRay} {Θ : ℂ → ℂ} {θ : ℝ → ℝ} (S : StripC I e Θ θ) (hm : 0 < I.modulus) (hs : I.separated)
    {x : ℝ} (hx : x ∈ Ioo 0 fullTurn) (hf : readsForce I e x) (hd : θ I.driver = e.w I.time) : θ I.force = e.w I.time - x := by
  have := strip_near (J := I) hm I.force
  obtain ⟨n, hn⟩ := N79_Arms.cis_eq_turns (tendsto_nhds_unique (S.lim I.force) hf)
  have h1 : θ I.force < θ I.driver := S.anti (by linarith [hs.1])
  have h2 : θ (I.driver + 2 * π) < θ I.force := S.anti (by have := hs.2; unfold fullTurn at this; linarith)
  rw [S.perθ, hd] at h2
  rw [hd] at h1
  have h3 : x < 2 * π := hx.2
  have h4 := hx.1
  have hπ := Real.two_pi_pos
  have h5 : n < 1 := by
    have : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hπ.le
  have h6 : -1 < n := by
    have : (-1 : ℝ) * (2 * π) < n * (2 * π) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hπ.le
  obtain rfl : n = 0 := by omega
  simp only [Int.cast_zero, zero_mul] at hn
  linarith

/-- The marks of a radial path are the marks for each driver which agrees with it. -/
theorem marks_congr {W R : Angle} {t : ℝ≥0} (h : EqOn W R (Iic t)) :
    N23_1.radialCoverInv W t = N23_1.radialCoverInv R t ∧ N23_1.radialCoverTip W '' Icc 0 t = N23_1.radialCoverTip R '' Icc 0 t := by
  have h1 : ∀ u ≤ t, N23_1.radialCoverInv W u = N23_1.radialCoverInv R u := fun u hu =>
    N28_1Fin.radialCoverInv_congr (N27_1.DiskCongr.radialInv_congr (h.mono (Iic_subset_Iic.2 hu)))
  refine ⟨h1 t le_rfl, image_congr fun u hu => ?_⟩
  unfold N23_1.radialCoverTip
  rw [h1 u hu.2, h hu.2]

/-- **`GrowStep`.** -/
theorem growStep : GrowStep := by
  intro p I e x h r J J' hp hI hIs hR hrun hM hone hJ hJ' hle
  obtain ⟨he, hst, htip, hx, hf⟩ := hR
  obtain ⟨A, hA, gA⟩ := hJ
  obtain ⟨B, hB, gB⟩ := hJ'
  obtain ⟨e', he', h1, h2, h3, h4⟩ := common hI hA.2.2.2.1 hB.2.2.2.1 hA.2.1 hB.2.1 (hone A B hA hB) gA gB
  obtain ⟨i1, i2, i3⟩ := same_end he he' (hst.symm.trans h1)
  obtain ⟨-, hJm, -, htJ, -, T, hT, hstJ, hgr⟩ := gA
  obtain ⟨eJ, heJ, hsJ, htipJ⟩ := hJm.2.2.2.2.2.2.2.1
  obtain ⟨-, k2, k3⟩ := same_end heJ he' (hsJ.symm.trans h2)
  have htip' : I.readsTip e' := by unfold AnnularCut.readsTip at htip ⊢; rw [← i2, ← i3]; exact htip
  have htipJ' : J.readsTip e' := by unfold AnnularCut.readsTip at htipJ ⊢; rw [← k2, ← k3]; exact htipJ
  have hf' : readsForce I e' x := by unfold readsForce at hf ⊢; rw [← i2, ← i3]; exact hf
  refine ⟨e', he', h1, i3.symm, h2, h3, h4, fun ht1 => ?_⟩
  obtain ⟨σ, hC, hσ⟩ := piece_of hI he' h1 h2 htJ hA.1 hA.2.1 hA.2.2.2.1 hT hstJ
  obtain ⟨Θ, θ, S, hθ⟩ := strip_chart_at hI he' h1 htip' (c := e'.w I.time) rfl
  obtain ⟨hr0, hrg, P, hP, hline⟩ := hrun
  have hP' : LiftsTip I e' r P := ⟨hP.1, hP.2.1, hP.2.2.1, fun u hu => ⟨(hP.2.2.2.1 u hu).1, by rw [← i1]; exact (hP.2.2.2.1 u hu).2⟩, hP.2.2.2.2⟩
  have hdr : ∀ v : ℝ≥0, (v : ℝ) ≤ J.time - I.time → (e'.inward I.time).W v = r.W v := fun v hv =>
    driver hI he' h1 S hM.1 (by rw [hr0, i3]) hrg hP' hC (fun v hv hre => by
      have h5 := parts_nested (hone A _ hA (hline v hv hre)) (a := T) (b := 1) ⟨hT.1.le, hT.2.le⟩ ⟨zero_le_one, le_rfl⟩
      rwa [N60_4Fin.part_all] at h5) (by rw [hσ]; exact ht1) (by rw [hσ]; exact hv)
  refine ⟨hdr, htipJ', ?_⟩
  set t : ℝ≥0 := (J.time - I.time).toNNReal with ht
  have htc : (t : ℝ) = J.time - I.time := Real.coe_toNNReal _ (sub_pos.2 htJ).le
  have ht1' : t ≤ 1 := Real.toNNReal_le_one.2 ht1
  have htJ' : J.time = I.time + t := by rw [htc]; ring
  have hEq : EqOn r.W (e'.inward I.time).W (Iic t) := fun u hu =>
    (hdr u (by rw [← htc]; exact NNReal.coe_le_coe.2 hu)).symm
  have hcis : cis ((e'.inward I.time).W t) = cis (e'.w J.time) := by
    rw [N28_1Fin.cis_inward, cis_w, htJ']
  obtain ⟨Θ', θ', S', hθ'⟩ := strip_chart_at hJm he' h2 htipJ' hcis
  obtain ⟨g0, g1, g2⟩ := hM.2.2.2.2 t ht1'
  obtain ⟨c1, c2⟩ := marks_congr hEq
  have hWt := hEq (show t ∈ Iic t from (le_rfl : t ≤ t))
  rw [c1, c2] at g1 g2
  rw [hWt] at g1 g2
  have hV : r.V 0 t = (e'.inward I.time).W t + r.oneGap t := by unfold Radial.oneGap; rw [← hWt]; ring
  have h2π : fullTurn = 2 * π := rfl
  rw [h2π] at g0
  have key := force_mark hI he' h1 S hJm S' htJ' hIs hθ i3.symm (by rw [i3]; exact force_angle S hI.2.2.2.1 hIs hx hf' hθ) hC
    (hσ.trans htc.symm) hθ' hgr (V := r.V 0 t) ⟨by rw [hV]; linarith [g0.2], by rw [hV]; linarith [g0.1]⟩ g1 g2
  have hl := S'.lim J.force
  rw [key, hV, cis_add_congr hcis] at hl
  unfold readsForce
  rw [sub_neg_eq_add]
  exact hl

end IGBlueprint.Lib.N80_3Fin.Grw
