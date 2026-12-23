import IGBlueprint.Lib.N80_5FinLchMrk
import IGBlueprint.Lib.N80_5FinBnkTxt
import IGBlueprint.Lib.N26_1FinPas

/-!
# Node 80.5, `LiftChoice`: the ray reads the force mark of a listed cut

`mark_near`: if `J` is grown from `I` and lies on a ray `e` with a passive separator, then the force mark of `J` is read at a distance at most
`2π exp (-(J.time - I.time)/2)` from the second mark of the ray.
`reads_of_deep`: hence, if `J` is grown from cuts of arbitrarily early times, the ray reads the force mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinBnk
open IGBlueprint.Lib.N80_3Fin.Grw IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg

/-- `J` is grown from `I` along some line, at some level. -/
def Grown (I J : AnnularCut) : Prop :=
  ∃ (A : Curve) (s : ℝ), A.Simple ∧ A.start = I.start false ∧ A.trace ⊆ I.strip ∪ I.base ∧ I.growthCut A s J

theorem cis_near (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h1 : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  have h2 : ‖cis b‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, norm_mul, h2, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem j_same {e e' : PlaneRay} {T : ℝ} (h : ∀ t ≤ T, e.η t = e'.η t) : e.j T = e'.j T := by
  have h1 : e.trace T = e'.trace T := by
    unfold PlaneRay.trace
    rw [show e.η '' Iic T = e'.η '' Iic T from image_congr fun t ht => h t ht]
  unfold PlaneRay.j PlaneRay.inv; rw [h1]

/-- A ray given up to the time of a cut on it extends to a generated ray with the same marks. -/
theorem extend {J : AnnularCut} (hJ : J.marked) {e : PlaneRay} (he : e.canonicalTo J.time) (h2 : J.stub = e.prefixTo J.time) :
    ∃ f : PlaneRay, f.generated ∧ J.stub = f.prefixTo J.time ∧ (∀ t ≤ J.time, f.η t = e.η t) ∧ f.passiveTo J.time ∧ (∀ t, f.X t ∈ Icc 0 fullTurn) ∧
      cis (f.v J.time) = cis (e.v J.time) := by
  obtain ⟨g, hgg, hgs⟩ := N80_5FinStb.marked_ray hJ
  obtain ⟨h3, n, h4⟩ := N80_5FinGlt.geo_match hgg he.1 (hgs.symm.trans h2)
  set f : PlaneRay := ⟨g.U, fun t => e.X (min t J.time), g.η⟩ with hf
  have hX : ∀ t, f.X t ∈ Icc 0 fullTurn := fun t => (he.1.2.2.2 _ (min_le_right t J.time)).1
  refine ⟨f, fun T => ?_, hgs, h3, ?_, hX, ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hgg T
    exact ⟨a1, a2, a3, fun s hs => ⟨hX s, (a4 s hs).2.1, (a4 s hs).2.2.1, (a4 s hs).2.2.2⟩⟩
  · exact N26_1Fin.passiveTo_shift (c := n * fullTurn) h4 (fun u hu => by show e.X (min u J.time) = _; rw [min_eq_left hu]) he.2
  · have h5 : cis (f.w J.time) = cis (e.w J.time) := by
      rw [cis_w, cis_w, show f.U J.time = e.U J.time + n * fullTurn from h4 _ le_rfl,
        show -(e.U J.time + n * fullTurn) = -e.U J.time + ((-n : ℤ) : ℝ) * (2 * π) by unfold fullTurn; push_cast; ring, N79_Arms.cis_turns]
    show cis (f.w J.time - e.X (min J.time J.time)) = cis (e.w J.time - e.X J.time)
    rw [min_self, sub_eq_add_neg, sub_eq_add_neg]
    exact cis_add_congr h5 _

/-- The cut `J` read along a ray `f` on which it lies: the tip is read. -/
theorem tip_on {J : AnnularCut} (hJ : J.marked) {f : PlaneRay} (hf : f.generated) (h : J.stub = f.prefixTo J.time) : J.readsTip f := by
  obtain ⟨g, hg, hs', htip⟩ := hJ.2.2.2.2.2.2.2.1
  obtain ⟨-, i2, i3⟩ := same_end hg hf (hs'.symm.trans h)
  unfold AnnularCut.readsTip at htip ⊢; rw [← i2, ← i3]; exact htip

/-- **One growth step.** The force mark of the grown cut is read near the second mark of the ray. -/
theorem mark_near {I J : AnnularCut} (hI : I.marked) (hIs : I.separated) (hg : Grown I J) {e : PlaneRay} (he : e.canonicalTo J.time)
    (h2 : J.stub = e.prefixTo J.time) :
    ∃ L : ℂ, Tendsto (fun w => value (e.j J.time (J.logPoint w))) (𝓝[J.openStrip] (J.force * Complex.I)) (𝓝 L) ∧
      ‖L - cis (e.v J.time)‖ ≤ 2 * π * Real.exp (-(J.time - I.time) / 2) := by
  obtain ⟨A, s, hA, hAs, hAt, -, hJ, -, htJ, hpre, T, hT, hstJ, hgr⟩ := hg
  obtain ⟨f, hf, hfs, hfη, hfp, hfX, hfv⟩ := extend hJ he h2
  have hst := (N80_5FinStb.stub_on hI hf (hfs ▸ hpre.1)).2
  obtain ⟨σ, hC, hσ⟩ := piece_of hI hf hst hfs htJ hA hAs hAt hT hstJ
  obtain ⟨Θ, θ, S, hθ⟩ := strip_chart_at hI hf hst (tip_on hI hf hst) (c := f.w I.time) rfl
  set t : ℝ≥0 := (J.time - I.time).toNNReal with ht
  have htc : (t : ℝ) = J.time - I.time := Real.coe_toNNReal _ (sub_pos.2 htJ).le
  have htJ' : J.time = I.time + t := by rw [htc]; ring
  have hcis : cis ((f.inward I.time).W t) = cis (f.w J.time) := by
    rw [N28_1Fin.cis_inward, cis_w, htJ']
  obtain ⟨Θ', θ', S', hθ'⟩ := strip_chart_at hJ hf hfs (tip_on hJ hf hfs) hcis
  have hcl := close hI hf hst S hJ S' htJ' hIs hθ rfl (x := f.w I.time - θ I.force) (by ring) hC (hσ.trans htc.symm) hθ' hgr
    (by rw [← htJ']; exact hfp) (hfX _)
  refine ⟨cis (θ' J.force), by have := S'.lim J.force; rwa [j_same hfη] at this, ?_⟩
  have h5 : cis ((f.inward I.time).W t - f.X (I.time + t)) = cis (e.v J.time) := by
    rw [← hfv, ← htJ', sub_eq_add_neg]
    exact cis_add_congr hcis _
  rw [← h5]
  refine (cis_near _ _).trans ?_
  rw [show Real.exp t = Real.exp (J.time - I.time) by rw [htc]] at hcl
  have h6 : 0 < Real.exp ((J.time - I.time) / 2) := Real.exp_pos _
  have h7 : Real.exp (J.time - I.time) = Real.exp ((J.time - I.time) / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h7, ← mul_pow] at hcl
  have h8 := abs_le_of_sq_le_sq hcl Real.two_pi_pos.le
  rw [abs_mul, abs_of_pos h6] at h8
  rw [show -(J.time - I.time) / 2 = -((J.time - I.time) / 2) by ring, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h6, mul_comm]
  exact h8

/-- **The ray reads the force mark** of a cut which is grown from cuts of arbitrarily early times. -/
theorem reads_of_deep {J : AnnularCut} (hJ : J.marked) (hJs : J.separated) {e : PlaneRay} (he : e.canonicalTo J.time) (h2 : J.stub = e.prefixTo J.time)
    (hdeep : ∀ b : ℝ, ∃ I : AnnularCut, I.marked ∧ I.separated ∧ I.time ≤ b ∧ Grown I J) : ReadsForce J e := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have hne : (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)).NeBot := near_edge' hJ.2.2.2.1 _
    obtain ⟨I0, a1, a2, -, a3⟩ := hdeep 0
    obtain ⟨L, hL, -⟩ := mark_near a1 a2 a3 he h2
    have h0 : ‖L - cis (e.v J.time)‖ ≤ 0 := by
      have hlim : Tendsto (fun b : ℝ => 2 * π * Real.exp (-(J.time - b) / 2)) atBot (𝓝 (2 * π * 0)) := by
        refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
        refine Tendsto.atBot_div_const two_pos ?_
        simpa [neg_sub, sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-J.time) tendsto_id
      rw [mul_zero] at hlim
      refine ge_of_tendsto' hlim fun b => ?_
      obtain ⟨I, b1, b2, b3, b4⟩ := hdeep b
      obtain ⟨L', hL', h3⟩ := mark_near b1 b2 b4 he h2
      rw [tendsto_nhds_unique hL hL']
      refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) Real.two_pi_pos.le)
    rw [← sub_eq_zero.1 (norm_le_zero_iff.1 h0)]
    exact hL
  · have := hJs.1; rw [h, sub_self] at this; exact absurd this (lt_irrefl _)
  · have := hJs.2; rw [h, add_sub_cancel_left] at this; exact absurd this (lt_irrefl _)

end IGBlueprint.Lib.N80_5FinLch
