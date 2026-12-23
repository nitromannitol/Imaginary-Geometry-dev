import IGBlueprint.Lib.N72_3FinRooMea
import IGBlueprint.Lib.N72_3FinRooTrn
import IGBlueprint.Lib.N72_3FinLft
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N47_2FinLawEsc

/-!
# Node 72.3, `RootStep`: the foot read off the band

`root_cv`: the curve `Y` of a band from the root runs through the points of the lifted path in turns. `rf_of_root`: so the foot is the least real value of the
lifted path, and there is no real value in `(1 + q, 1]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def mem0 mem1 run_mem)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

/-- The path has no pause. -/
theorem pathF_moves (hw : Whole r) : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, pathF r c ≠ pathF r a := by
  intro a b ha hab hb
  have ha1 : a < 1 := hab.trans_le hb
  set b' := (a + b) / 2 with hb'
  have h1 : a < b' := by rw [hb']; linarith
  have h2 : b' < b := by rw [hb']; linarith
  have h3 : b' < 1 := h2.trans_le hb
  let f : ℝ → ℝ := fun u => u / (1 - u)
  have hf : ∀ u, 0 ≤ u → u < 1 → 0 ≤ f u := fun u h h' => div_nonneg h (by linarith)
  have hlt : (f a).toNNReal < (f b').toNNReal := by
    refine (Real.toNNReal_lt_toNNReal_iff_of_nonneg (hf a ha ha1)).2 ?_
    show a / (1 - a) < b' / (1 - b')
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  obtain ⟨x, hx, hne⟩ := hw.moves hlt
  have hx0 : (0 : ℝ) < 1 + x := by have := x.2; linarith
  refine ⟨x / (1 + x), ⟨?_, ?_⟩, fun he => hne ?_⟩
  · have h4 : f a ≤ x := by have := NNReal.coe_le_coe.2 hx.1; rwa [Real.coe_toNNReal _ (hf a ha ha1)] at this
    rw [show f a = a / (1 - a) from rfl, div_le_iff₀ (by linarith)] at h4
    rw [le_div_iff₀ hx0]; nlinarith
  · have h4 : (x : ℝ) ≤ f b' := by have := NNReal.coe_le_coe.2 hx.2; rwa [Real.coe_toNNReal _ (hf b' (ha.trans h1.le) h3)] at this
    rw [show f b' = b' / (1 - b') from rfl, le_div_iff₀ (by linarith)] at h4
    refine le_trans ?_ h2.le
    rw [div_le_iff₀ hx0]; nlinarith
  · have h4 : (x : ℝ) / (1 + x) < 1 := (div_lt_one hx0).2 (by linarith)
    unfold pathF at he
    rw [ite_eq_left h4, ite_eq_left ha1, show (x : ℝ) / (1 + x) / (1 - x / (1 + x)) = x by field_simp; ring, Real.toNNReal_coe] at he
    exact OnePoint.coe_injective he

/-- **The curve of the band and the lifted path.** -/
theorem root_cv (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) :
    (∀ v ∈ Ico (0 : ℝ) 1, ∃ t, Y.run v = pt (cv r t)) ∧ ∀ t, ∃ v ∈ Ico (0 : ℝ) 1, Y.run v = pt (cv r t) := by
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
  refine ⟨fun v hv => ⟨τ v, by rw [← key v hv]; exact hy v hv⟩, fun t => ?_⟩
  have ht0 : (0 : ℝ) < 1 + t := by have := t.2; linarith
  have hu : (t : ℝ) / (1 + t) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg t.2 ht0.le, ((div_lt_one ht0).2 (by linarith)).le⟩
  obtain ⟨v, hv, hve⟩ := hψ.surj (hφ.maps hu)
  have hσv : σ v = t / (1 + t) := hφs.injOn (hσm v hv).1 hu (by rw [(hσm v hv).2, hve])
  have hτv : τ v = t := by
    show (σ v / (1 - σ v)).toNNReal = t
    rw [hσv, show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t by field_simp; ring, Real.toNNReal_coe]
  have hv1 : v < 1 := by
    refine lt_of_le_of_ne hv.2 fun he => ?_
    have h1 := hrun v hv
    have h2 : Y.run v = pole := by rw [he]; exact h.finish
    have h3 : F (Y.run v) = pt 0 := by
      show pt (_ * value (ConeCollision.raw (Y.run v))) = _
      rw [h2, raw_pole, N59_2Fin.value_pt, mul_zero]
    rw [h3] at h1; unfold pathF at h1
    rw [ite_eq_left (by rw [hσv]; exact (div_lt_one ht0).2 (by linarith))] at h1
    have h4 := OnePoint.coe_injective h1
    have h5 := radialCoverTip_exp hA.cont (hA.gen0 (σ v / (1 - σ v)).toNNReal)
    exact Complex.exp_ne_zero _ (h5.trans h4.symm)
  exact ⟨v, ⟨hv.1, hv1⟩, by rw [hy v ⟨hv.1, hv1⟩, key v ⟨hv.1, hv1⟩, hτv]⟩

/-- **The foot is the least real value.** -/
theorem rf_of_root (hw : Whole r) (hA : AllGen r.W) (h : Root K e r Y Z q V) : Rfo r q := by
  obtain ⟨h1, h2⟩ := root_cv hw hA h
  have hq := h.foot
  have hre : ∀ {z : ℂ} {x : ℝ}, realPt x = pt z → z = x := fun he => (OnePoint.coe_injective he).symm
  refine ⟨hq, ?_, fun t y hy => ?_⟩
  · obtain ⟨v, hv, he⟩ := (h.walls .right).2.2.1 (show realPt q ∈ (Z .right).trace from ⟨1, mem1, h.endR⟩)
    have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun h3 => by
      rw [h3, show Y.run 1 = pole from h.finish] at he
      exact OnePoint.infty_ne_coe _ he
    obtain ⟨t, ht⟩ := h1 v ⟨hv.1, hv1⟩
    exact ⟨t, hre (he.symm.trans ht)⟩
  · obtain ⟨v, hv, he⟩ := h2 t
    rw [hy] at he
    have hc : realPt y ∈ (filled Z q).closed := h.cover ⟨v, ⟨hv.1, hv.2.le⟩, he⟩
    have key : ∀ s, realPt y ∈ (Z s).trace → q ≤ y ∧ (y ∈ Icc (0 : ℝ) 1 → y ≤ 1 + q) := fun s ⟨u, hu, hue⟩ => by
      rcases hu.1.eq_or_lt with h3 | h3
      · rw [← h3, show (Z s).run 0 = pole from (h.walls s).1] at hue
        exact absurd hue (OnePoint.infty_ne_coe _)
      rcases hu.2.eq_or_lt with h4 | h4
      · rw [h4] at hue
        cases s
        · have h5 : y = 0 := by have := OnePoint.coe_injective (hue.symm.trans h.endL); exact_mod_cast this
          rw [h5]; exact ⟨hq.2.le, fun _ => by linarith [hq.1]⟩
        · have h5 : y = q := by have := OnePoint.coe_injective (hue.symm.trans h.endR); exact_mod_cast this
          rw [h5]; exact ⟨le_rfl, fun h6 => by linarith [h6.1, hq.2]⟩
      · rcases h.real s u ⟨h3, h4⟩ ⟨y, hue.symm⟩ with ⟨j, hj, z, hz, hze⟩ | ⟨-, -, h5⟩
        · have h5 : z = y := by have := OnePoint.coe_injective (hze.trans hue); exact_mod_cast this
          rw [h5] at hz
          have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
          refine ⟨by linarith [hz.1, hq.2], fun h6 => ?_⟩
          rcases hj.eq_or_lt with h7 | h7
          · rw [← h7] at hz; push_cast at hz; linarith [hz.2]
          · have h8 : (2 : ℝ) ≤ j := by exact_mod_cast h7
            linarith [hz.1, h6.2]
        · rw [hue] at h5
          have h6 : (value (realPt y)).re = y := by show (value (pt (y : ℂ))).re = y; rw [N59_2Fin.value_pt]; simp
          rw [h6] at h5
          exact ⟨by linarith [h5.1, hq.2], fun _ => h5.2⟩
    rcases hc with hc | hc | hc
    · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 hc
      exact absurd (h.disks C hC h3) (N7_3Fin.realPt_not_half y)
    · exact key .left hc
    · have hl := N43_3Fin.line_facts hq.2
      rw [filled_right, N7_3Fin.trace_join (h.endR.trans hl.2.1.symm), hl.2.2.2] at hc
      rcases hc with hc | ⟨z, hz, hze⟩
      · exact key .right hc
      · have h5 : z = y := by have := OnePoint.coe_injective hze; exact_mod_cast this
        rw [h5] at hz
        exact ⟨hz.1, fun _ => by linarith [hz.2, hq.1]⟩

end IGBlueprint.Lib.N72_3Fin.Roo
