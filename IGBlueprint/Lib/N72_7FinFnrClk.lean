import IGBlueprint.Lib.N72_3FinRooRea
import IGBlueprint.Lib.N72_3FinLapUni

/-!
# Node 72.7, `GlueStep`: the clock of the band from the root

`root_clock`: the curve of the band from the root runs through the lifted path in turns, by a strictly increasing change of clock. (`root_cv` states this for the points only; the first
part of the proof is the one there.) `cv_far`: the lifted path goes to infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def mem0 mem1 run_mem)
open IGBlueprint.Lib.N62_7Fin (Clocked Clk exists_clocked)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

theorem cv_cont (hA : AllGen r.W) : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _

theorem cv_exp (hA : AllGen r.W) (t : ℝ≥0) : cis (r.W 0) * Complex.exp (2 * π * Complex.I * cv r t) = r.tip t := by
  show _ = radialTip r.W t
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t)]
  unfold cis cv
  rw [← Complex.exp_add]; congr 1
  have := N72_3Fin.Lap.two_pi_ne
  unfold fullTurn; push_cast; field_simp; ring

theorem cv_far (hw : Whole r) (hA : AllGen r.W) : Tendsto (fun t => pt (cv r t)) atTop (𝓝 pole) := by
  refine N9_3Fin.tendsto_pt_pole.comp ?_
  have h1 : Tendsto (fun t => ‖r.tip t‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hw.lim.norm, Eventually.of_forall fun t => ?_⟩
    rw [← cv_exp hA]; exact norm_pos_iff.2 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  have h2 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  rw [← comap_norm_atTop, tendsto_comap_iff]
  refine tendsto_atTop_mono (fun t => ?_) (h2.atTop_div_const Real.two_pi_pos)
  have h3 : ‖r.tip t‖ = Real.exp (-(2 * π * (cv r t).im)) := by
    rw [← cv_exp hA, norm_mul, show ‖cis (r.W 0)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp]
    congr 1; simp [Complex.mul_re, Complex.mul_im]
  show -(Real.log ‖r.tip t‖) / (2 * π) ≤ ‖cv r t‖
  rw [h3, Real.log_exp, neg_neg, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

/-- The path of the lifted tip, on the unit interval. -/
def pathC (r : Radial) (u : ℝ) : Sph := if u < 1 then pt (cv r (u / (1 - u)).toNNReal) else pole

/-- **The clock of the band from the root.** -/
theorem root_clock (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) :
    ∃ β : ℝ≥0 → ℝ, Continuous β ∧ StrictMono β ∧ (∀ t, 0 ≤ β t ∧ β t < 1) ∧ (∀ v ∈ Ico (0 : ℝ) 1, ∃ t, β t = v) ∧ ∀ t, Y.run (β t) = pt (cv r t) := by
  have hft : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; push_cast; simp [Real.pi_ne_zero]
  let F : SphereMap := fun z => pt (cis (r.W 0) * value (ConeCollision.raw z))
  have hrawpt : ∀ x : Sph, ∃ z, ConeCollision.raw x = pt z := fun x => by unfold ConeCollision.raw; split_ifs; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have hF : ContinuousOn F Y.trace := by
    refine OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul fun x hx => ?_)
    have h1 : ContinuousAt value (ConeCollision.raw x) := by
      obtain ⟨z, hz⟩ := hrawpt x
      rw [hz]; exact N59_2Fin.continuousAt_value
    exact h1.comp_continuousWithinAt (h.cont.mono h.cover x hx)
  have hYc : ContinuousOn Y.run (Icc 0 1) := (N17_2Window.continuous_run Y).continuousOn
  obtain ⟨φ, hφ⟩ := exists_clocked hw.cont_path
  have hφs := hφ.strict (pathF_moves hw)
  obtain ⟨ψ, hψ⟩ := exists_clocked (F := F ∘ Y.run) (hF.comp hYc fun s hs => ⟨s, hs, rfl⟩)
  have hpath : Curve.ofFun (F ∘ Y.run) = Curve.ofFun (pathF r) := h.path
  let σ : ℝ → ℝ := fun v => Function.invFunOn φ (Icc 0 1) (ψ v)
  have hφim : φ '' Icc 0 1 = Icc 0 1 := subset_antisymm (by rintro _ ⟨u, hu, rfl⟩; exact hφ.maps hu) hφ.surj
  have hσm : ∀ v ∈ Icc (0 : ℝ) 1, σ v ∈ Icc (0 : ℝ) 1 ∧ φ (σ v) = ψ v := fun v hv =>
    ⟨Function.invFunOn_mem (hφ.surj (hψ.maps hv)), Function.invFunOn_eq (hφ.surj (hψ.maps hv))⟩
  have hσc : ContinuousOn σ (Icc 0 1) := by
    have h1 := N47_2FinLaw.inv_cont isCompact_Icc hφ.cont hφs.injOn
    rw [hφim] at h1
    exact h1.comp hψ.cont hψ.maps
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, F (Y.run v) = pathF r (σ v) := fun v hv => by
    rw [← hφ.run _ (hσm v hv).1, (hσm v hv).2, ← hpath, hψ.run v hv]; rfl
  -- the points in turns
  let y : ℝ → ℂ := fun v => value (Y.run v)
  have hnp : ∀ v ∈ Ico (0 : ℝ) 1, Y.run v ≠ pole := fun v hv he => by
    have h1 : v ∈ Y.times pole := ⟨⟨hv.1, hv.2.le⟩, he⟩
    rw [h.last] at h1; exact hv.2.ne h1
  have hy : ∀ v ∈ Ico (0 : ℝ) 1, Y.run v = pt (y v) := fun v hv => (N17_2Chart.pt_value (hnp v hv)).symm
  have hyc : ContinuousOn y (Ico 0 1) := fun v hv =>
    (N4_5.continuousAt_value (hnp v hv)).comp_continuousWithinAt ((hYc v ⟨hv.1, hv.2.le⟩).mono Ico_subset_Icc_self)
  have hFy : ∀ v ∈ Ico (0 : ℝ) 1, F (Y.run v) = pt (cis (r.W 0) * Complex.exp (fullTurn * Complex.I * y v)) := fun v hv => by
    show pt (_ * value (ConeCollision.raw (Y.run v))) = _
    rw [hy v hv, raw_pt, N59_2Fin.value_pt]
  have hσ1 : ∀ v ∈ Ico (0 : ℝ) 1, σ v < 1 := fun v hv => by
    by_contra hn
    have h1 := hrun v ⟨hv.1, hv.2.le⟩
    rw [hFy v hv] at h1; unfold pathF at h1; rw [ite_eq_right hn] at h1
    exact mul_ne_zero (N56_1Fin.cis_ne _) (Complex.exp_ne_zero _) (OnePoint.coe_injective h1)
  let τ : ℝ → ℝ≥0 := fun v => (σ v / (1 - σ v)).toNNReal
  have hτc : ContinuousOn τ (Ico 0 1) := by
    refine continuous_real_toNNReal.comp_continuousOn ?_
    exact (hσc.mono Ico_subset_Icc_self).div (continuousOn_const.sub (hσc.mono Ico_subset_Icc_self)) fun v hv => by linarith [hσ1 v hv]
  have hexp : ∀ v ∈ Ico (0 : ℝ) 1, cis (r.W 0) * Complex.exp (fullTurn * Complex.I * y v) = r.tip (τ v) := fun v hv => by
    have h1 := hrun v ⟨hv.1, hv.2.le⟩
    rw [hFy v hv] at h1; unfold pathF at h1; rw [ite_eq_left (hσ1 v hv)] at h1
    exact OnePoint.coe_injective h1
  have hσ0 : σ 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact hφs.injOn (hσm 0 h0).1 h0 (by rw [(hσm 0 h0).2, hψ.zero, hφ.zero])
  have hy0 : y 0 = 0 := by
    show value (Y.run 0) = 0
    rw [show Y.run 0 = realPt 0 from h.start]; show value (pt _) = _; rw [N59_2Fin.value_pt]; simp
  have key : ∀ v ∈ Ico (0 : ℝ) 1, y v = cv r (τ v) := fun v hv => by
    have hs : Icc 0 v ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hv.2⟩
    have h1 := N49_3Fin.lift_const (θ := fun u => Complex.I * radialCoverTip r.W (τ u)) (θ' := fun u => Complex.I * r.W 0 + fullTurn * Complex.I * y u) hv.1
      (continuousOn_const.mul ((continuous_coverTip hA).comp_continuousOn (hτc.mono hs))) (continuousOn_const.add (continuousOn_const.mul (hyc.mono hs)))
      (fun u hu => by
        rw [radialCoverTip_exp hA.cont (hA.gen0 _), Complex.exp_add, ← N23_1Fin.cis_eq_exp]
        exact (hexp u (hs hu)).symm) (show v ∈ Icc 0 v from ⟨hv.1, le_rfl⟩)
    have h2 : τ 0 = 0 := by show (σ 0 / (1 - σ 0)).toNNReal = 0; rw [hσ0]; simp
    simp only [h2, hy0, radialCoverTip_zero hA.cont (hA.gen0 0), mul_zero, add_zero, sub_self] at h1
    unfold cv
    rw [eq_div_iff hft]
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h1)
  have hσclk : Clk σ := by
    refine ⟨fun a ha b hb hab => ?_, fun v hv => (hσm v hv).1, fun u hu => ?_⟩
    · by_contra hn
      have h1 := hφs (hσm b hb).1 (hσm a ha).1 (not_le.1 hn)
      rw [(hσm a ha).2, (hσm b hb).2] at h1
      exact (hψ.mono ha hb hab).not_gt h1
    · obtain ⟨v, hv, hve⟩ := hψ.surj (hφ.maps hu)
      exact ⟨v, hv, hφs.injOn (hσm v hv).1 hu (by rw [(hσm v hv).2, hve])⟩
  -- the path in turns
  have hP1 : pathC r 1 = pole := by unfold pathC; exact ite_eq_right (lt_irrefl _)
  have hPc : ContinuousOn (pathC r) (Icc 0 1) := by
    intro u hu
    rcases hu.2.lt_or_eq with h1 | h1
    · have h2 : ContinuousAt (fun u : ℝ => pt (cv r (u / (1 - u)).toNNReal)) u :=
        (OnePoint.continuous_coe.comp ((cv_cont hA).comp continuous_real_toNNReal)).continuousAt.comp (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne')
      refine (h2.congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds h1] with v hv
      unfold pathC; exact (ite_eq_left hv).symm
    · rw [h1]
      show Tendsto (pathC r) (𝓝[Icc 0 1] 1) (𝓝 (pathC r 1))
      rw [hP1]
      have h3 : Icc (0 : ℝ) 1 = insert 1 (Ico 0 1) := (Ico_insert_right zero_le_one).symm
      rw [h3, nhdsWithin_insert, tendsto_sup]
      refine ⟨by rw [← hP1]; exact tendsto_pure_nhds _ _, ?_⟩
      have h4 : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[Ico 0 1] 1) atTop := by
        have h5 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[Ico 0 1] 1) atTop := by
          refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.2 hu.2
        refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) h5)
        filter_upwards [self_mem_nhdsWithin] with u hu
        have : 0 < 1 - u := sub_pos.2 hu.2
        refine le_of_eq ?_; field_simp; ring
      refine ((cv_far hw hA).comp (tendsto_real_toNNReal_atTop.comp h4)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      unfold pathC; exact (ite_eq_left hu.2).symm
  have hYP : Y = Curve.ofFun (pathC r) := by
    rw [← N62_7Fin.ofFun_run Y]
    refine N62_7Fin.ofFun_reparam hPc hσclk fun v hv => ?_
    rcases hv.2.lt_or_eq with h1 | h1
    · rw [hy v ⟨hv.1, h1⟩, key v ⟨hv.1, h1⟩]
      unfold pathC; exact ite_eq_left (hσ1 v ⟨hv.1, h1⟩)
    · have h2 : σ 1 = 1 := hφs.injOn (hσm 1 mem1).1 mem1 (by rw [(hσm 1 mem1).2, hψ.one, hφ.one])
      rw [h1, h2, hP1]; exact h.finish.symm
  obtain ⟨χ, hχ⟩ := exists_clocked hPc
  have hχs : StrictMonoOn χ (Icc 0 1) := hχ.strict fun a b ha hab hb => by
    obtain ⟨c, hc, h1⟩ := pathF_moves hw a b ha hab hb
    refine ⟨c, hc, fun h2 => h1 ?_⟩
    have ha1 : a < 1 := hab.trans_le hb
    unfold pathC at h2; unfold pathF
    rw [ite_eq_left ha1] at h2 ⊢
    by_cases hc1 : c < 1
    · rw [ite_eq_left hc1] at h2 ⊢
      rw [← cv_exp hA, ← cv_exp hA, OnePoint.coe_injective h2]
    · rw [ite_eq_right hc1] at h2; exact absurd h2.symm (OnePoint.coe_ne_infty _)
  set c : ℝ≥0 → ℝ := fun t => (t : ℝ) / (1 + t) with hc
  have c0 : ∀ t : ℝ≥0, (0 : ℝ) < 1 + t := fun t => by have := t.2; linarith
  have c1 : ∀ t, c t ∈ Icc (0 : ℝ) 1 ∧ c t < 1 := fun t => by
    have h1 : c t < 1 := (div_lt_one (c0 t)).2 (by linarith)
    exact ⟨⟨div_nonneg t.2 (c0 t).le, h1.le⟩, h1⟩
  have c2 : ∀ t, (c t / (1 - c t)).toNNReal = t := fun t => by
    have := (c0 t).ne'
    rw [hc]; simp only
    rw [show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t by field_simp; ring, Real.toNNReal_coe]
  have cc : Continuous c := NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => (c0 t).ne'
  have cm : StrictMono c := fun s t hst => by
    have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
    show (s : ℝ) / (1 + s) < t / (1 + t)
    rw [div_lt_div_iff₀ (c0 s) (c0 t)]; nlinarith
  refine ⟨fun t => χ (c t), hχ.cont.comp_continuous cc fun t => (c1 t).1, fun s t hst => hχs (c1 s).1 (c1 t).1 (cm hst), fun t => ⟨(hχ.maps (c1 t).1).1, ?_⟩, fun v hv => ?_, fun t => ?_⟩
  · have := hχs (c1 t).1 mem1 (c1 t).2
    rwa [hχ.one] at this
  · obtain ⟨u, hu, e1⟩ := hχ.surj ⟨hv.1, hv.2.le⟩
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h1 => by rw [h1, hχ.one] at e1; exact hv.2.ne e1.symm
    have h1 : 0 < 1 - u := sub_pos.2 hu1
    refine ⟨(u / (1 - u)).toNNReal, ?_⟩
    rw [← e1]
    show χ (c _) = χ u
    congr 1
    show ((u / (1 - u)).toNNReal : ℝ) / (1 + (u / (1 - u)).toNNReal) = u
    rw [Real.coe_toNNReal _ (div_nonneg hu.1 h1.le)]; field_simp; ring
  · rw [hYP]
    show (Curve.ofFun (pathC r)).run (χ (c t)) = _
    rw [hχ.run _ (c1 t).1]
    unfold pathC; rw [ite_eq_left (c1 t).2, c2]

end IGBlueprint.Lib.N72_7Fin.Fnr
