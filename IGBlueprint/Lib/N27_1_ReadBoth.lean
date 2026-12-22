import IGBlueprint.Lib.N27_1_ClockReader
import IGBlueprint.Lib.N27_1_AngleReader
import IGBlueprint.Lib.N27_1RayFacts
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N27_1_CoverExit
import IGBlueprint.Lib.N25_6StoppedEdgeRead

/-!
Piece 12j of node 27.1: measurable books reading the first exits of a regular ray from a nested
family of windows, on the physical side and on the wall side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

attribute [-instance] IGBlueprint.curveTopology
local instance : BorelSpace Sph := ⟨rfl⟩

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

namespace Transfer

section

variable {U : Window} {z : ℂ} {g : ℂ → ℂ}

/-- The exit front of a regular ray is its passage read along the exponential clock. -/
private theorem front_read_12j {γ : Ray} (h : regular U z γ) {k θ t : ℝ}
    (ht : t ∈ (Passage.ray U z γ k θ).I) :
    let F : ℝ → Sph := fun s =>
      if s ≤ 0 then pt z else pt ((Passage.ray U z γ k θ).pos (t + Real.log s))
    ContinuousOn F unitInterval ∧ Ray.front U z γ t = Curve.ofFun F := by
  intro F
  obtain ⟨hl, -⟩ := ArcSample h.2.2.2.2 k θ
  obtain ⟨ho, -, hIic, hc, hlim, -⟩ := hl
  have hle : ∀ s ∈ unitInterval, t + Real.log s ≤ t := fun s hs => by
    have := Real.log_nonpos hs.1 hs.2
    linarith
  have hF : ContinuousOn F unitInterval := by
    intro s hs
    rcases hs.1.lt_or_eq with h0 | h0
    · have hr : t + Real.log s ∈ (Passage.ray U z γ k θ).I := hIic t ht (hle s hs)
      have h1 : ContinuousAt (fun s => pt ((Passage.ray U z γ k θ).pos (t + Real.log s))) s :=
        OnePoint.continuous_coe.continuousAt.comp
          (ContinuousAt.comp (f := fun x : ℝ => t + Real.log x) (hc.continuousAt (ho.mem_nhds hr))
            (show ContinuousAt (fun x : ℝ => t + Real.log x) s from
              continuousAt_const.add (Real.continuousAt_log h0.ne')))
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [lt_mem_nhds h0] with x hx
      exact (if_neg (not_le.2 hx)).symm
    · have hF0 : F s = pt z := if_pos h0.symm.le
      have h1 : Tendsto F (𝓝[Ici 0] 0) (𝓝 (pt z)) := by
        have hu : Ici (0:ℝ) = {0} ∪ Ioi 0 := by
          rw [singleton_union, Ioi_insert]
        rw [hu, nhdsWithin_union, tendsto_sup]
        constructor
        · rw [nhdsWithin_singleton, tendsto_pure_left]
          intro W hW
          show F 0 ∈ W
          rw [show F 0 = pt z from if_pos le_rfl]
          exact mem_of_mem_nhds hW
        · have h2 : Tendsto (fun s => t + Real.log s) (𝓝[>] 0) atBot :=
            tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero
          refine ((OnePoint.continuous_coe.tendsto z).comp (hlim.comp h2)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact (if_neg (not_le.2 hx)).symm
      rw [← h0]
      show Tendsto F (𝓝[unitInterval] 0) (𝓝 (F 0))
      rw [show F 0 = pt z from if_pos le_rfl]
      exact h1.mono_left (nhdsWithin_mono _ fun x hx => hx.1)
  refine ⟨hF, ?_⟩
  set f : ℝ → Sph := fun s =>
    if s ≤ 0 then pt 0 else pt ((Ray.atClock (around U z) γ t).η (t + Real.log s)) with hf
  have hfront : Ray.front U z γ t = (Curve.ofFun f).map (translate z) := rfl
  have hfF : EqOn (translate z ∘ f) F unitInterval := by
    intro s hs
    by_cases h0 : s ≤ 0
    · show translate z (f s) = F s
      rw [show f s = pt 0 from if_pos h0, show F s = pt z from if_pos h0]
      show pt (0 + z) = pt z
      rw [zero_add]
    · show translate z (f s) = F s
      rw [show f s = pt ((Ray.atClock (around U z) γ t).η (t + Real.log s)) from if_neg h0,
        show F s = pt ((Passage.ray U z γ k θ).pos (t + Real.log s)) from if_neg h0]
      have hr : t + Real.log s ∈ (Passage.ray U z γ k θ).I := hIic t ht (hle s hs)
      obtain ⟨n, hn⟩ : Ray.live (around U z) γ t := ht
      have h' := h
      obtain ⟨hex, hcons, hreg, -, -⟩ := h'
      have h1 := (ReadLogStage (fun m => StageOrder hex hcons hreg m) (n := n) (t := t) hn).2
      have h2 : (Ray.atClock (around U z) γ t).η (t + Real.log s) =
          (γ n).η (t + Real.log s) := by
        rw [h1]
        show (γ n).η (min t (t + Real.log s)) = _
        rw [min_eq_right (hle s hs)]
      show pt ((Ray.atClock (around U z) γ t).η (t + Real.log s) + z) = _
      rw [h2, passage_pos h hr, atPoint_stage h ((hle s hs).trans hn)]
  have hfc : ContinuousOn f unitInterval := by
    have h1 : ContinuousOn (translate (-z) ∘ F) unitInterval :=
      (N30_2Trace.continuous_translate (-z)).comp_continuousOn hF
    refine h1.congr fun s hs => ?_
    have h2 := hfF hs
    show f s = translate (-z) (F s)
    rw [← h2]
    show f s = translate (-z) (translate z (f s))
    cases h3 : f s using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt w = pt (w + z + -z)
      rw [add_neg_cancel_right]
  rw [hfront, N4_1.map_ofFun_closed isCompact_univ
    (N30_2Trace.continuous_translate z).continuousOn hfc (mapsTo_univ _ _)]
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by rw [hfF u.2])

/-- The inverse read of `g` is continuous on the image of the closed disk. -/
private theorem back_continuousOn_12j (hg : ContinuousOn g (closure trialDisk))
    (hi : InjOn g (closure trialDisk)) :
    ContinuousOn (back g) (g '' closure trialDisk) ∧
    (∀ y ∈ g '' closure trialDisk, back g y ∈ closure trialDisk ∧ g (back g y) = y) ∧
    ∀ x ∈ closure trialDisk, back g (g x) = x := by
  have hspec : ∀ y ∈ g '' closure trialDisk,
      back g y ∈ closure trialDisk ∧ g (back g y) = y := by
    intro y hy
    exact Classical.epsilon_spec (p := fun w => w ∈ closure trialDisk ∧ g w = y) hy
  have hinv : ∀ x ∈ closure trialDisk, back g (g x) = x := fun x hx =>
    hi (hspec _ (mem_image_of_mem g hx)).1 hx (hspec _ (mem_image_of_mem g hx)).2
  refine ⟨?_, hspec, hinv⟩
  have hK : IsCompact (closure trialDisk) := TrialDisk.2.2.2.1
  haveI : CompactSpace (closure trialDisk) := isCompact_iff_compactSpace.1 hK
  set f := Equiv.Set.imageOfInjOn g (closure trialDisk) hi with hf
  have hfc : Continuous f :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 hg) _
  set H := hfc.homeoOfEquivCompactToT2 with hH
  rw [continuousOn_iff_continuous_restrict]
  have h1 : (g '' closure trialDisk).domRestrict (back g) =
      fun y => ((H.symm y : closure trialDisk) : ℂ) := by
    funext y
    have h2 : g ((H.symm y : closure trialDisk) : ℂ) = y := by
      have h3 := H.apply_symm_apply y
      exact congrArg Subtype.val h3
    show back g y = _
    rw [← h2]
    exact hinv _ (H.symm y).2
  rw [h1]
  exact continuous_subtype_val.comp H.symm.continuous

end

/-- A Borel reader of the first exit of a path from an open set. -/
theorem exit_reader (Y : Ray × ℝ → ℂ) (hY : Measurable Y) (T : Ray → ℕ → ℝ) (hT : Measurable T)
    (W : Set ℂ) (hW : IsOpen W) (hWne : Wᶜ.Nonempty) :
    ∃ τ : Ray → ℝ, Measurable τ ∧ ∀ v,
      ContinuousOn (fun s => Y (v,s)) {t | ∃ n, t ≤ T v n} →
      (∃ z0 ∈ W, Tendsto (fun s => Y (v,s)) atBot (𝓝 z0)) →
      (∀ᶠ s in atBot, ∃ n, s ≤ T v n) →
      (∃ s, (∃ n, s ≤ T v n) ∧ Y (v,s) ∉ W) →
      (∃ n, τ v ≤ T v n) ∧ Y (v, τ v) ∉ W ∧
        ∀ s, (∃ n, s ≤ T v n) → s < τ v → Y (v,s) ∈ W := by
  set D : ℚ → Ray → ℝ≥0∞ := fun c v => ⨅ q : ℚ, ⨅ _ : q ≤ c,
    if v ∈ {v | ∃ n, (q:ℝ) ≤ T v n} then ENNReal.ofReal (infDist (Y (v,q)) Wᶜ) else ⊤ with hD
  have hDm : ∀ c, Measurable (D c) := by
    intro c
    refine Measurable.iInf fun q => Measurable.iInf fun _ => ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {v : Ray | ∃ n, (q:ℝ) ≤ T v n} = ⋃ n, {v | (q:ℝ) ≤ T v n} := by
        ext v
        simp
      show MeasurableSet {v : Ray | ∃ n, (q:ℝ) ≤ T v n}
      rw [this]
      exact MeasurableSet.iUnion fun n =>
        measurableSet_le measurable_const ((measurable_pi_apply n).comp hT)
    · exact ((continuous_infDist_pt Wᶜ).measurable.comp
        (hY.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  set E : Ray → EReal := fun v => ⨅ c : ℚ, if D c v = 0 then ((c:ℝ):EReal) else ⊤ with hE
  have hEm : Measurable E :=
    Measurable.iInf fun c => Measurable.ite (hDm c (measurableSet_singleton 0))
      measurable_const measurable_const
  refine ⟨fun v => (E v).toReal, measurable_ereal_toReal.comp hEm, fun v hc htend hlive hex => ?_⟩
  set I : Set ℝ := {t | ∃ n, t ≤ T v n} with hI
  have hIlow : ∀ t ∈ I, Iic t ⊆ I := fun t ⟨n, hn⟩ s hs => ⟨n, le_trans hs hn⟩
  set f : ℝ → ℂ := fun s => Y (v,s) with hf
  set S : Set ℝ := {s | s ∈ I ∧ f s ∉ W} with hS
  have hSne : S.Nonempty := hex
  obtain ⟨z0, hz0, hlim⟩ := htend
  have hd0 : 0 < infDist z0 Wᶜ :=
    (hW.isClosed_compl.notMem_iff_infDist_pos hWne).1 (not_not.2 hz0)
  have hfar : ∀ᶠ s in atBot, infDist z0 Wᶜ/2 < infDist (f s) Wᶜ :=
    (((continuous_infDist_pt Wᶜ).tendsto z0).comp hlim).eventually
      (lt_mem_nhds (by linarith))
  obtain ⟨a0, ha0⟩ := eventually_atBot.1 (hfar.and hlive)
  have hbdd : BddBelow S := by
    refine ⟨a0, fun s hs => ?_⟩
    by_contra hcon
    have h1 := (ha0 s (not_le.1 hcon).le).1
    rw [infDist_zero_of_mem (show f s ∈ Wᶜ from hs.2)] at h1
    linarith
  set t0 := sInf S with ht0
  have ht0S : t0 ∈ S := by
    obtain ⟨e, he⟩ := hSne
    have hcl : IsClosed (Iic e ∩ f ⁻¹' Wᶜ) :=
      (hc.mono (hIlow e he.1)).preimage_isClosed_of_isClosed isClosed_Iic hW.isClosed_compl
    have h1 : sInf (Iic e ∩ f ⁻¹' Wᶜ) ∈ Iic e ∩ f ⁻¹' Wᶜ :=
      hcl.csInf_mem ⟨e, le_refl e, he.2⟩
        (hbdd.mono fun s hs => (⟨hIlow e he.1 hs.1, hs.2⟩ : s ∈ S))
    have h2 : t0 = sInf (Iic e ∩ f ⁻¹' Wᶜ) := by
      apply le_antisymm
      · exact csInf_le hbdd ⟨hIlow e he.1 h1.1, h1.2⟩
      · refine le_csInf ⟨e, he⟩ fun s hs => ?_
        rcases le_total s e with h | h
        · exact csInf_le ⟨a0, fun x hx => (mem_lowerBounds.1 hbdd.choose_spec x
            ⟨hIlow e he.1 hx.1, hx.2⟩) |> fun _ => by
              by_contra hcon
              have h3 := (ha0 x (not_le.1 hcon).le).1
              rw [infDist_zero_of_mem (show f x ∈ Wᶜ from hx.2)] at h3
              linarith⟩ ⟨h, hs.2⟩
        · exact h1.1.trans h
    rw [h2]
    exact ⟨hIlow e he.1 h1.1, h1.2⟩
  have hbefore : ∀ s ∈ I, s < t0 → f s ∈ W := by
    intro s hs hlt
    by_contra hcon
    exact absurd (csInf_le hbdd (show s ∈ S from ⟨hs, hcon⟩)) (not_le.2 hlt)
  have hiff : ∀ c : ℚ, D c v = 0 ↔ t0 ≤ c := by
    intro c
    constructor
    · intro h0
      by_contra hcon
      have hct : (c:ℝ) < t0 := not_le.1 hcon
      have hcI : (c:ℝ) ∈ I := hIlow t0 ht0S.1 hct.le
      obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ∀ s ≤ (c:ℝ), δ ≤ infDist (f s) Wᶜ := by
        have hsub : Icc a0 (c:ℝ) ⊆ I := fun s hs => hIlow _ hcI hs.2
        rcases (Icc a0 (c:ℝ)).eq_empty_or_nonempty with he | he
        · refine ⟨infDist z0 Wᶜ/2, by linarith, fun s hs => ?_⟩
          have h1 : (c:ℝ) < a0 := not_le.1 fun h => (nonempty_Icc.2 h).ne_empty he
          exact (ha0 s (hs.trans h1.le)).1.le
        · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn he
            ((continuous_infDist_pt Wᶜ).comp_continuousOn (hc.mono hsub))
          have hxW : f x ∈ W := hbefore x (hsub hx) (hx.2.trans_lt hct)
          have hxd : 0 < infDist (f x) Wᶜ :=
            (hW.isClosed_compl.notMem_iff_infDist_pos hWne).1 (not_not.2 hxW)
          refine ⟨min (infDist (f x) Wᶜ) (infDist z0 Wᶜ/2), lt_min hxd (by linarith),
            fun s hs => ?_⟩
          rcases le_total s a0 with h | h
          · exact (min_le_right _ _).trans (ha0 s h).1.le
          · exact (min_le_left _ _).trans (isMinOn_iff.1 hmin s ⟨h, hs⟩)
      have h1 : ENNReal.ofReal δ ≤ D c v := by
        refine le_iInf fun q => le_iInf fun hq => ?_
        split_ifs
        · exact ENNReal.ofReal_le_ofReal (hδb q (by exact_mod_cast hq))
        · exact le_top
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
      linarith
    · intro hle
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      have hcI : ContinuousWithinAt f (Iic t0) t0 :=
        (hc t0 ht0S.1).mono (hIlow t0 ht0S.1)
      have h1 : Tendsto (fun s => infDist (f s) Wᶜ) (𝓝[≤] t0) (𝓝 0) := by
        have h2 := ((continuous_infDist_pt Wᶜ).tendsto (f t0)).comp hcI
        rwa [infDist_zero_of_mem (show f t0 ∈ Wᶜ from ht0S.2)] at h2
      have h3 := h1.eventually (gt_mem_nhds (show (0:ℝ) < ε by exact_mod_cast hε))
      obtain ⟨l, hl, hlsub⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 h3
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < t0 from hl)
      have hqc : q ≤ c := by exact_mod_cast hq2.le.trans hle
      have h4 : D c v ≤ ENNReal.ofReal (infDist (f q) Wᶜ) := by
        refine (iInf₂_le q hqc).trans (le_of_eq (if_pos ?_))
        exact hIlow t0 ht0S.1 hq2.le
      rw [zero_add]
      refine h4.trans (ENNReal.ofReal_le_of_le_toReal ?_)
      exact (hlsub ⟨hq1, hq2.le⟩ : infDist (f q) Wᶜ < ε).le
  have hEv : E v = (t0 : EReal) := by
    apply le_antisymm
    · by_contra hcon
      obtain ⟨c, hc1, hc2⟩ := EReal.exists_rat_btwn_of_lt (not_le.1 hcon)
      have h1 : D c v = 0 := (hiff c).2 (EReal.coe_lt_coe_iff.1 hc1).le
      have h2 : E v ≤ ((c:ℝ):EReal) := (iInf_le _ c).trans (le_of_eq (if_pos h1))
      exact absurd h2 (not_le.2 hc2)
    · refine le_iInf fun c => ?_
      split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((hiff c).1 h)
      · exact le_top
  have hτ : (E v).toReal = t0 := by rw [hEv, EReal.toReal_coe]
  simp only [hτ]
  exact ⟨ht0S.1, ht0S.2, fun s hs hlt => hbefore s hs hlt⟩

/-- A strict bound on a continuous function on the unit interval is read on rationals. -/
theorem rat_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (r : ℝ) :
    (∃ δ : ℚ, 0 < δ ∧ ∀ l : ℚ, 0 ≤ l ∧ l ≤ 1 → f l ≤ r - δ) ↔ ∀ l ∈ Icc (0:ℝ) 1, f l < r := by
  constructor
  · rintro ⟨δ, hδ, h⟩ l hl
    have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
    have h1 : f l ≤ r - δ := by
      by_contra hcon
      have h2 : ∀ᶠ x in 𝓝[Icc 0 1] l, r - (δ:ℝ) < f x :=
        (hf l hl).eventually (lt_mem_nhds (not_le.1 hcon))
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
      obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ, max (l - ε) 0 < q ∧ (q:ℝ) < min (l + ε) 1 := by
        refine exists_rat_btwn (max_lt_iff.2 ⟨lt_min (by linarith) ?_, lt_min ?_ one_pos⟩)
        · linarith [hl.2]
        · linarith [hl.1]
      rw [max_lt_iff] at hq1
      rw [lt_min_iff] at hq2
      have hq0 : (0:ℚ) ≤ q := by exact_mod_cast hq1.2.le
      have hq1' : q ≤ 1 := by exact_mod_cast hq2.2.le
      have h3 : (q:ℝ) ∈ ball l ε ∩ Icc 0 1 := by
        refine ⟨?_, hq1.2.le, hq2.2.le⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact absurd (h q ⟨hq0, hq1'⟩) (not_le.2 (hsub h3))
    linarith
  · intro h
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hf
    obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn (sub_pos.2 (h x hx))
    refine ⟨δ, by exact_mod_cast hδ1, fun l hl => ?_⟩
    have hl' : (l:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast hl.1, by exact_mod_cast hl.2⟩
    have := isMaxOn_iff.1 hmax l hl'
    linarith

theorem readBook {k : ℝ} {U : Window} {z : ℂ} {θ : ℝ} {P : Measure Ray}
    (hP : ∀ᵐ v ∂P, regular U z v) (W : ℕ → Set ℂ) (hWo : ∀ m, IsOpen (W m))
    (hzW : ∀ m, z ∈ W m) (hWn : ∀ m, closure (W m) ⊆ W (m+1)) (K : Set ℂ) (hK : IsCompact K)
    (hWK : ∀ m, closure (W m) ⊆ K) (hWU : ∀ m, closure (W m) ⊆ points U) (V : ℕ → Window)
    (phys wall : ℂ → ℂ) (corr : ℂ → ℂ → ℝ) (hphys : ContinuousOn phys K)
    (hwall : ContinuousOn wall K)
    (hcorr : ContinuousOn (fun p : ℂ × ℂ => corr (wall p.1) (wall p.2))
      {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2})
    (hexit : ∀ m, ∀ x ∈ closure (W m), (phys x ∈ points (V m) ↔ x ∈ W m)) :
    ∃ b : Book, reads b P U z k θ V phys wall corr := by
  set A := around U z with hA
  obtain ⟨R, hR⟩ := WallReadout.clockReader A
  obtain ⟨Ang, hAng⟩ := WallReadout.angleReader hR
  set Y : Ray × ℝ → ℂ := fun p => Complex.exp (R.Z p) + z with hY
  have hYm : Measurable Y := (Complex.measurable_exp.comp hR.2.1).add_const z
  have hzK : z ∈ K := hWK 0 (subset_closure (hzW 0))
  have hWne : ∀ m, (W m)ᶜ.Nonempty := by
    intro m
    rw [nonempty_compl]
    intro h
    exact noncompact_univ ℂ (hK.of_isClosed_subset isClosed_univ
      (h ▸ (subset_closure.trans (hWK m))))
  choose τ hτm hτ using fun m => exit_reader Y hYm R.T hR.1 (W m) (hWo m) (hWne m)
  -- measurable versions of the two maps and of the correction
  set Φ : ℂ → ℂ := K.piecewise phys (fun _ => 0) with hΦ
  set Ψ : ℂ → ℂ := K.piecewise wall (fun _ => 0) with hΨ
  have hΦm : Measurable Φ :=
    hphys.measurable_piecewise continuousOn_const hK.isClosed.measurableSet
  have hΨm : Measurable Ψ :=
    hwall.measurable_piecewise continuousOn_const hK.isClosed.measurableSet
  have hΦe : ∀ x ∈ K, Φ x = phys x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hΨe : ∀ x ∈ K, Ψ x = wall x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  set Q : Set (ℂ × ℂ) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} with hQ
  have hQm : MeasurableSet Q := by
    have : Q = (K ×ˢ K) ∩ {p : ℂ × ℂ | p.1 ≠ p.2} := by
      ext p
      simp only [hQ, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [this]
    exact (hK.isClosed.prod hK.isClosed).measurableSet.inter
      (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  set H : ℂ × ℂ → ℝ := Q.piecewise (fun p => corr (wall p.1) (wall p.2)) (fun _ => 0) with hH
  have hHm : Measurable H := hcorr.measurable_piecewise continuousOn_const hQm
  -- the curves
  set f : ℕ → Ray → unitInterval → Sph := fun m v u =>
    if (u:ℝ) ≤ 0 then pt (wall z) else pt (Ψ (Y (v, τ m v + Real.log u))) with hf
  have hfm : ∀ m u, Measurable fun v => f m v u := by
    intro m u
    simp only [hf]
    split_ifs
    · exact measurable_const
    · exact OnePoint.continuous_coe.measurable.comp (hΨm.comp
        (hYm.comp (measurable_id.prodMk ((hτm m).add_const _))))
  -- the facts about a regular ray
  have hgood : ∀ v, regular U z v →
      (∀ m, τ m v ∈ (Passage.ray U z v k θ).I) ∧
      (∀ t ∈ (Passage.ray U z v k θ).I, Y (v,t) = (Passage.ray U z v k θ).pos t) ∧
      (∀ m, (Passage.ray U z v k θ).pos (τ m v) ∉ W m) ∧
      (∀ m, ∀ s ∈ (Passage.ray U z v k θ).I, s < τ m v →
        (Passage.ray U z v k θ).pos s ∈ W m) ∧
      (∀ s t : ℝ, s < t → t ∈ (Passage.ray U z v k θ).I →
        Ang (v,s,t) = (Passage.ray U z v k θ).arg s t) := by
    intro v hv
    have hv' := hv
    obtain ⟨hex, hc, hr, hat, hreg⟩ := hv'
    have hu : WallReadout.usable A v :=
      ⟨hreg, hr, fun m => StageOrder hex hc hr m, hat⟩
    obtain ⟨hTe, hZe⟩ := hR.2.2 v hu
    set B := Passage.ray U z v k θ with hB
    have hBI : B.I = {t | ∃ n, t ≤ R.T v n} := by
      rw [hTe]
      rfl
    have hpos : ∀ t ∈ B.I, Y (v,t) = B.pos t := by
      intro t ht
      have h1 : R.Z (v,t) = Ray.logPath A v t := hZe t ht
      show Complex.exp (R.Z (v,t)) + z =
        Complex.exp ((deck 0 ∘ Ray.logPath A v) t) + z
      rw [h1]
      simp [deck]
    obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
    have hlive : ∀ᶠ s in atBot, ∃ n, s ≤ R.T v n :=
      (eventually_le_atBot (R.T v 0)).mono fun s hs => ⟨0, hs⟩
    have hcont : ContinuousOn (fun s => Y (v,s)) {t | ∃ n, t ≤ R.T v n} := by
      rw [← hBI]
      exact hBl.2.2.2.1.congr hpos
    have htend : Tendsto (fun s => Y (v,s)) atBot (𝓝 z) := by
      have h1 : Tendsto (fun s => (v 0).η s + z) atBot (𝓝 (0 + z)) := (hr 0).2.add_const z
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_le_atBot (Ray.endTime A v 0)] with s hs
      have hsI : s ∈ B.I := ⟨0, hs⟩
      rw [hpos s hsI, passage_pos hv hsI, atPoint_stage hv hs]
    have hτv : ∀ m, (∃ n, τ m v ≤ R.T v n) ∧ Y (v, τ m v) ∉ W m ∧
        ∀ s, (∃ n, s ≤ R.T v n) → s < τ m v → Y (v,s) ∈ W m := by
      intro m
      refine hτ m v hcont ⟨z, hzW m, htend⟩ hlive ?_
      have hcK : IsCompact (closure (W m)) := hK.of_isClosed_subset isClosed_closure (hWK m)
      obtain ⟨n, hn⟩ := CoverExit (z := z) hex hcK (hWU m)
      refine ⟨R.T v n, ⟨n, le_rfl⟩, fun hmem => ?_⟩
      have hTn : R.T v n = Ray.endTime A v n := congrFun hTe n
      have hsI : R.T v n ∈ B.I := by
        rw [hBI]
        exact ⟨n, le_rfl⟩
      rw [hpos _ hsI, passage_pos hv hsI, hTn, atPoint_stage hv le_rfl] at hmem
      exact (hc n).1.1 (hn _ (subset_closure hmem))
    have hτI : ∀ m, τ m v ∈ B.I := fun m => by
      rw [hBI]
      exact (hτv m).1
    refine ⟨hτI, hpos, fun m => ?_, fun m s hs hlt => ?_, fun s t hst ht => ?_⟩
    · rw [← hpos _ (hτI m)]
      exact (hτv m).2.1
    · rw [← hpos s hs]
      exact (hτv m).2.2 s (by rwa [hBI] at hs) hlt
    · have h1 := hAng.2 v hu s t hst ht
      have hBIic := hBl.2.2.1
      have hsI : s ∈ B.I := hBIic t ht hst.le
      have h2 : deck 0 ∘ Ray.logPath A v = Ray.logPath A v := by
        funext x
        simp [deck]
      show Ang (v,s,t) = logSecants {t | Ray.live A v t} (deck 0 ∘ Ray.logPath A v) s t +
        expTurn ((deck 0 ∘ Ray.logPath A v) s) ((deck 0 ∘ Ray.logPath A v) t)
      rw [h2]
      exact h1
  -- the exit facts
  have hcl : ∀ v, regular U z v → ∀ m,
      (Passage.ray U z v k θ).pos (τ m v) ∈ closure (W m) := by
    intro v hv m
    obtain ⟨hτI, -, -, hbef, -⟩ := hgood v hv
    obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
    set B := Passage.ray U z v k θ with hB
    have hcat : ContinuousAt B.pos (τ m v) :=
      hBl.2.2.2.1.continuousAt (hBl.1.mem_nhds (hτI m))
    refine mem_closure_of_tendsto
      (hcat.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (τ m v)))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hbef m s (hBl.2.2.1 _ (hτI m) (show s ∈ Iic (τ m v) from le_of_lt (show s < τ m v from hs))) hs
  have hmono : ∀ v, regular U z v → StrictMono fun m => τ m v := by
    intro v hv
    obtain ⟨hτI, -, hout, hbef, -⟩ := hgood v hv
    refine strictMono_nat_of_lt_succ fun m => ?_
    have h1 := hWn m (hcl v hv m)
    rcases lt_trichotomy (τ m v) (τ (m+1) v) with h | h | h
    · exact h
    · exact absurd (h ▸ h1) (hout (m+1))
    · exact absurd (subset_closure (hbef m _ (hτI (m+1)) h) |> hWn m) (hout (m+1))
  have hK' : ∀ v, regular U z v → ∀ m, ∀ s ≤ τ m v,
      (Passage.ray U z v k θ).pos s ∈ K := by
    intro v hv m s hs
    obtain ⟨hτI, -, -, hbef, -⟩ := hgood v hv
    obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
    rcases hs.lt_or_eq with h | h
    · exact hWK m (subset_closure (hbef m s (hBl.2.2.1 _ (hτI m) h.le) h))
    · rw [h]
      exact hWK m (hcl v hv m)
  -- the stage sets
  set tM : ℕ → ℕ → Ray → ℝ → ℝ := fun i m v l => τ i v + l * (τ (max i m) v - τ i v) with htM
  have htMm : ∀ i m l, Measurable fun v => Y (v, tM i m v l) := fun i m l =>
    hYm.comp (measurable_id.prodMk ((hτm i).add (((hτm (max i m)).sub (hτm i)).const_mul l)))
  set c1 : BallQ → ℂ → Prop := fun q w =>
    0 < q.2.2 ∧ 10 * (q.2.2 : ℝ) < dist ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) w with hc1
  set bd : (ℂ → ℂ) → BallQ → ℕ → ℕ → Set Ray := fun φ q i m =>
    ⋃ δ : ℚ, ⋃ _ : 0 < δ, ⋂ l : ℚ, ⋂ _ : 0 ≤ l ∧ l ≤ 1,
      {v | dist (φ (Y (v, tM i m v l))) ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≤
        (q.2.2 : ℝ) - δ} with hbd
  have hbdm : ∀ φ : ℂ → ℂ, Measurable φ → ∀ q i m, MeasurableSet (bd φ q i m) := by
    intro φ hφ q i m
    refine MeasurableSet.iUnion fun δ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le ((hφ.comp (htMm i m l)).dist measurable_const) measurable_const
  set G : ℕ → ℕ → PairQ → Set Ray := fun i m q =>
    {_v | c1 q.1 (phys z) ∧ c1 q.2 Complex.I} ∩ bd Φ q.1 i m ∩ bd Ψ q.2 i m with hG
  have hGm : ∀ i m q, MeasurableSet (G i m q) := fun i m q =>
    ((MeasurableSet.const _).inter (hbdm Φ hΦm q.1 i m)).inter (hbdm Ψ hΨm q.2 i m)
  set F : ℕ → ℕ → PairQ → Set Ray := fun i m q => ⋂ m' ∈ Finset.range (m+1), G i m' q with hF
  have hFm : ∀ i m q, MeasurableSet (F i m q) := fun i m q =>
    Finset.measurableSet_biInter _ fun m' _ => hGm i m' q
  -- the stage sets of a regular ray
  have hGiff : ∀ v, regular U z v → ∀ i m q,
      let S := (Passage.ray U z v k θ).pos '' Icc (τ i v) (τ (max i m) v)
      (v ∈ G i m q ↔ encloses q.1 (phys z) (phys '' S) ∧ encloses q.2 Complex.I (wall '' S)) := by
    intro v hv i m q S
    obtain ⟨hτI, hpos, -, -, -⟩ := hgood v hv
    obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
    set B := Passage.ray U z v k θ with hB
    have hle : τ i v ≤ τ (max i m) v := (hmono v hv).monotone (le_max_left _ _)
    have hseg : ∀ l ∈ Icc (0:ℝ) 1, tM i m v l ∈ Icc (τ i v) (τ (max i m) v) := by
      intro l hl
      have h1 : 0 ≤ τ (max i m) v - τ i v := sub_nonneg.2 hle
      constructor
      · have := mul_nonneg hl.1 h1
        simp only [htM]
        linarith
      · have := mul_le_of_le_one_left h1 hl.2
        simp only [htM]
        linarith
    have hsurj : ∀ s ∈ Icc (τ i v) (τ (max i m) v), ∃ l ∈ Icc (0:ℝ) 1, tM i m v l = s := by
      intro s hs
      rcases hle.lt_or_eq with h | h
      · have h1 : 0 < τ (max i m) v - τ i v := sub_pos.2 h
        refine ⟨(s - τ i v)/(τ (max i m) v - τ i v), ⟨div_nonneg (sub_nonneg.2 hs.1) h1.le,
          (div_le_one h1).2 (by linarith [hs.2])⟩, ?_⟩
        simp only [htM]
        rw [div_mul_cancel₀ _ h1.ne']
        ring
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        simp only [htM]
        have := le_antisymm (h ▸ hs.2) hs.1
        rw [this]
        ring
    have hmemI : ∀ s ∈ Icc (τ i v) (τ (max i m) v), s ∈ B.I := fun s hs =>
      hBl.2.2.1 _ (hτI _) hs.2
    have hmemK : ∀ s ∈ Icc (τ i v) (τ (max i m) v), B.pos s ∈ K := fun s hs =>
      hK' v hv _ s hs.2
    have key : ∀ (φ φ' : ℂ → ℂ), ContinuousOn φ' K → (∀ x ∈ K, φ x = φ' x) →
        ∀ (q : BallQ) (w : ℂ), (c1 q w ∧ v ∈ bd φ q i m ↔ encloses q w (φ' '' S)) := by
      intro φ φ' hφ' he q w
      set w1 : ℂ := (q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I with hw1
      set h : ℝ → ℝ := fun l => dist (φ' (B.pos (tM i m v l))) w1 with hh
      have htc : Continuous fun l => tM i m v l := by
        simp only [htM]
        fun_prop
      have hhc : ContinuousOn h (Icc 0 1) := by
        have h1 : ContinuousOn (fun l => B.pos (tM i m v l)) (Icc 0 1) :=
          hBl.2.2.2.1.comp htc.continuousOn fun l hl => hmemI _ (hseg l hl)
        exact (continuous_id.dist continuous_const).comp_continuousOn
          (hφ'.comp h1 fun l hl => hmemK _ (hseg l hl))
      have h01 : ∀ l : ℚ, 0 ≤ l ∧ l ≤ 1 → dist (φ (Y (v, tM i m v l))) w1 = h l := by
        intro l hl
        have hl' : (l:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast hl.1, by exact_mod_cast hl.2⟩
        rw [hpos _ (hmemI _ (hseg _ hl')), he _ (hmemK _ (hseg _ hl'))]
      have h2 : v ∈ bd φ q i m ↔ ∀ l ∈ Icc (0:ℝ) 1, h l < q.2.2 := by
        rw [← rat_bound hhc]
        simp only [hbd, mem_iUnion, mem_iInter, mem_setOf_eq, exists_prop]
        refine exists_congr fun δ => and_congr_right fun _ => forall₂_congr fun l hl => ?_
        rw [← h01 l hl]
      have h3 : (∀ l ∈ Icc (0:ℝ) 1, h l < q.2.2) ↔ φ' '' S ⊆ ball w1 q.2.2 := by
        constructor
        · rintro H1 _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          obtain ⟨l, hl, hls⟩ := hsurj s hs
          have := H1 l hl
          simp only [hh, hls] at this
          exact this
        · intro H1 l hl
          exact H1 ⟨_, ⟨_, hseg l hl, rfl⟩, rfl⟩
      rw [h2, h3]
      simp only [hc1, encloses, and_assoc]
      rfl
    rw [← key Φ phys hphys hΦe, ← key Ψ wall hwall hΨe]
    simp only [hG, mem_inter_iff, mem_setOf_eq]
    tauto
  have hFiff : ∀ v, regular U z v → ∀ i m q, v ∈ F i m q ↔ v ∈ G i m q := by
    intro v hv i m q
    simp only [hF, mem_iInter, Finset.mem_range]
    refine ⟨fun h => h m (Nat.lt_succ_self m), fun h m' hm' => ?_⟩
    have hsub : (Passage.ray U z v k θ).pos '' Icc (τ i v) (τ (max i m') v) ⊆
        (Passage.ray U z v k θ).pos '' Icc (τ i v) (τ (max i m) v) :=
      image_mono (Icc_subset_Icc_right ((hmono v hv).monotone
        (max_le_max le_rfl (Nat.lt_succ_iff.1 hm'))))
    have e1 := hGiff v hv i m q
    have e2 := hGiff v hv i m' q
    dsimp only at e1 e2
    rw [e1] at h
    rw [e2]
    exact ⟨⟨h.1.1, h.1.2.1, (image_mono hsub).trans h.1.2.2⟩,
      ⟨h.2.1, h.2.2.1, (image_mono hsub).trans h.2.2.2⟩⟩
  -- the codes
  have hcurve : ∀ m, ∃ Rm : Ray → RawCurve, AEMeasurable Rm P ∧
      ∀ᵐ v ∂P, ∀ u, Rm v u = f m v u := by
    intro m
    refine N25_6.aemeasurable_raw_read ?_ fun u => (hfm m u).aemeasurable
    filter_upwards [hP] with v hv
    obtain ⟨hτI, hpos, -, -, -⟩ := hgood v hv
    obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
    obtain ⟨hFb, -⟩ := front_read_12j (k := k) (θ := θ) hv (hτI m)
    set B := Passage.ray U z v k θ with hB
    set Fb : ℝ → Sph := fun s => if s ≤ 0 then pt z else pt (B.pos (τ m v + Real.log s)) with hFbd
    have hle : ∀ u : unitInterval, τ m v + Real.log u ≤ τ m v := fun u => by
      have := Real.log_nonpos u.2.1 u.2.2
      linarith
    have hFbK : MapsTo Fb unitInterval (pt '' K) := by
      intro s hs
      by_cases h0 : s ≤ 0
      · rw [show Fb s = pt z from if_pos h0]
        exact ⟨z, hzK, rfl⟩
      · rw [show Fb s = pt (B.pos (τ m v + Real.log s)) from if_neg h0]
        exact ⟨_, hK' v hv m _ (hle ⟨s, hs⟩), rfl⟩
    have hwc : ContinuousOn (atInfinity wall) (pt '' K) := by
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
      exact OnePoint.continuous_coe.comp_continuousOn hwall
    have h1 : f m v = unitInterval.restrict (atInfinity wall ∘ Fb) := by
      funext u
      show f m v u = atInfinity wall (Fb u)
      simp only [hf, hFbd]
      split_ifs with h0
      · rfl
      · rw [hpos _ (hBl.2.2.1 _ (hτI m) (hle u)), hΨe _ (hK' v hv m _ (hle u))]
        rfl
    rw [h1]
    exact continuousOn_iff_continuous_restrict.1 (hwc.comp hFb hFbK)
  choose Rm hRm hRe using hcurve
  set X0 : ℕ → Ray → Code := fun i v =>
    (fun m => Curve.ofRaw (Rm m v),
      Ang (v, τ i v, τ (i+1) v) - H (Y (v, τ i v), Y (v, τ (i+1) v))) with hX0
  have hX0m : ∀ i, AEMeasurable (X0 i) P := by
    intro i
    refine AEMeasurable.prodMk ?_ (Measurable.aemeasurable ?_)
    · exact AEMeasurable.of_eval fun m =>
        CurveBorel.continuous_ofRaw.measurable.comp_aemeasurable (hRm m)
    · refine (hAng.1.comp (measurable_id.prodMk ((hτm i).prodMk (hτm (i+1))))).sub ?_
      exact hHm.comp ((hYm.comp (measurable_id.prodMk (hτm i))).prodMk
        (hYm.comp (measurable_id.prodMk (hτm (i+1)))))
  refine ⟨⟨fun i => (hX0m i).mk (X0 i), F⟩, fun i => ⟨(hX0m i).measurable_mk, ?_, fun m q =>
    ⟨hFm i m q, ?_⟩⟩, ?_⟩
  · exact MeasurableSet.iUnion fun q => MeasurableSet.iInter fun m => hFm i m q
  · intro v hv
    simp only [hF, mem_iInter, Finset.mem_range] at hv ⊢
    exact fun m' hm' => hv m' (Nat.lt_succ_of_lt hm')
  have hXe : ∀ᵐ v ∂P, ∀ i, X0 i v = (hX0m i).mk (X0 i) v :=
    ae_all_iff.2 fun i => (hX0m i).ae_eq_mk
  filter_upwards [hP, hXe, ae_all_iff.2 hRe] with v hv hX hRv i
  obtain ⟨hτI, hpos, hout, hbef, hang⟩ := hgood v hv
  obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
  have hsm := hmono v hv
  have hclv := hcl v hv
  have hKv := hK' v hv
  have hGv := hGiff v hv
  have hFv := hFiff v hv
  set B := Passage.ray U z v k θ with hB
  have hBIic := hBl.2.2.1
  have hex1 : ∀ m, phys (B.pos (τ m v)) ∉ points (V m) := fun m h =>
    hout m ((hexit m _ (hclv m)).1 h)
  have hex2 : ∀ m, ∀ s ∈ B.I, s < τ m v → phys (B.pos s) ∈ points (V m) := fun m s hs hlt =>
    (hexit m _ (subset_closure (hbef m s hs hlt))).2 (hbef m s hs hlt)
  have hfront : ∀ m, (Ray.front U z v (τ m v)).map (atInfinity wall) = Curve.ofRaw (Rm m v) := by
    intro m
    obtain ⟨hFb, hfb⟩ := front_read_12j (k := k) (θ := θ) hv (hτI m)
    set Fb : ℝ → Sph := fun s => if s ≤ 0 then pt z else pt (B.pos (τ m v + Real.log s)) with hFbd
    change Ray.front U z v (τ m v) = Curve.ofFun Fb at hfb
    change ContinuousOn Fb unitInterval at hFb
    have hle : ∀ u : unitInterval, τ m v + Real.log u ≤ τ m v := fun u => by
      have := Real.log_nonpos u.2.1 u.2.2
      linarith
    have hFbK : MapsTo Fb unitInterval (pt '' K) := by
      intro s hs
      by_cases h0 : s ≤ 0
      · rw [show Fb s = pt z from if_pos h0]
        exact ⟨z, hzK, rfl⟩
      · rw [show Fb s = pt (B.pos (τ m v + Real.log s)) from if_neg h0]
        exact ⟨_, hKv m _ (hle ⟨s, hs⟩), rfl⟩
    have hwc : ContinuousOn (atInfinity wall) (pt '' K) := by
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
      exact OnePoint.continuous_coe.comp_continuousOn hwall
    have hKc : IsCompact (pt '' K) := hK.image OnePoint.continuous_coe
    rw [hfb, N4_1.map_ofFun_closed hKc hwc hFb hFbK]
    refine N17_2Chart.ofFun_eq fun u => ?_
    rw [hRv m u]
    show f m v u = atInfinity wall (Fb u)
    simp only [hf, hFbd]
    split_ifs with h0
    · rfl
    · rw [hpos _ (hBIic _ (hτI m) (hle u)), hΨe _ (hKv m _ (hle u))]
      rfl
  have htail : v ∈ (⋃ q : PairQ, ⋂ m : ℕ, F i m q) ↔
      smallTail (phys z) (phys '' (B.pos '' (B.I ∩ Ici (τ i v) ∩ ⋃ m, Iic (τ m v)))) ∧
      smallTail Complex.I (wall '' (B.pos '' (B.I ∩ Ici (τ i v) ∩ ⋃ m, Iic (τ m v)))) := by
    set D := B.pos '' (B.I ∩ Ici (τ i v) ∩ ⋃ m, Iic (τ m v)) with hD
    set S : ℕ → Set ℂ := fun m => B.pos '' Icc (τ i v) (τ (max i m) v) with hS
    have hDS : D = ⋃ m, S m := by
      apply Set.Subset.antisymm
      · rintro _ ⟨s, ⟨⟨-, hs1⟩, hs2⟩, rfl⟩
        obtain ⟨m, hm⟩ := mem_iUnion.1 hs2
        exact mem_iUnion.2 ⟨m, s, ⟨hs1, le_trans hm (hsm.monotone (le_max_right _ _))⟩, rfl⟩
      · refine iUnion_subset fun m => image_mono fun s hs => ?_
        exact ⟨⟨hBIic _ (hτI _) hs.2, hs.1⟩, mem_iUnion.2 ⟨max i m, hs.2⟩⟩
    have hen : ∀ (φ : ℂ → ℂ) (q : BallQ) (w : ℂ),
        (∀ m, encloses q w (φ '' S m)) ↔ encloses q w (φ '' D) := by
      intro φ q w
      unfold encloses
      simp only [hDS, image_iUnion, iUnion_subset_iff]
      exact ⟨fun h => ⟨(h 0).1, (h 0).2.1, fun m => (h m).2.2⟩,
        fun h m => ⟨h.1, h.2.1, h.2.2 m⟩⟩
    have hsmall : ∀ (w : ℂ) (T : Set ℂ), smallTail w T ↔ ∃ q : BallQ, encloses q w T := by
      intro w T
      constructor
      · rintro ⟨a, b, r, h⟩
        exact ⟨(a, b, r), h⟩
      · rintro ⟨⟨a, b, r⟩, h⟩
        exact ⟨a, b, r, h⟩
    rw [mem_iUnion, hsmall, hsmall]
    constructor
    · rintro ⟨q, hq⟩
      have h1 : ∀ m, encloses q.1 (phys z) (phys '' S m) ∧ encloses q.2 Complex.I (wall '' S m) :=
        fun m => (hGv i m q).1 ((hFv i m q).1 (mem_iInter.1 hq m))
      exact ⟨⟨q.1, (hen _ _ _).1 fun m => (h1 m).1⟩, ⟨q.2, (hen _ _ _).1 fun m => (h1 m).2⟩⟩
    · rintro ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩
      refine ⟨(q1, q2), mem_iInter.2 fun m => (hFv i m _).2 ((hGv i m _).2 ?_)⟩
      exact ⟨(hen _ _ _).2 h1 m, (hen _ _ _).2 h2 m⟩
  refine ⟨?_, ?_⟩
  · show exitCode U z v k θ V phys wall corr i ((hX0m i).mk (X0 i) v)
      (v ∈ ⋃ q : PairQ, ⋂ m : ℕ, F i m q)
    rw [← hX i]
    refine ⟨fun m => τ m v, hsm, fun m => ⟨hτI m, hex1 m, hex2 m, (hfront m).symm⟩, ?_, htail⟩
    have hne : B.pos (τ i v) ≠ B.pos (τ (i+1) v) := by
      intro h
      exact hout (i+1) (h ▸ hWn i (hclv i))
    have hmem : (B.pos (τ i v), B.pos (τ (i+1) v)) ∈ Q :=
      ⟨hKv i _ le_rfl, hKv (i+1) _ le_rfl, hne⟩
    show Ang (v, τ i v, τ (i+1) v) - H (Y (v, τ i v), Y (v, τ (i+1) v)) = _
    rw [hpos _ (hτI i), hpos _ (hτI (i+1)), hang _ _ (hsm (Nat.lt_succ_self i)) (hτI (i+1)),
      show H (B.pos (τ i v), B.pos (τ (i+1) v)) =
        corr (wall (B.pos (τ i v))) (wall (B.pos (τ (i+1) v))) from
        piecewise_eq_of_mem _ _ _ hmem]
  · intro a t ht m q S
    have htτ : ∀ n, t n = τ n v := by
      intro n
      rcases lt_trichotomy (t n) (τ n v) with h | h | h
      · exact absurd (hex2 n _ (ht n).1 h) (ht n).2.1
      · exact h
      · exact absurd ((ht n).2.2 _ (hτI n) h) (hex1 n)
    have hS : S = B.pos '' Icc (τ i v) (τ (max i m) v) := by
      show B.pos '' Icc (t i) (t (max i m)) = _
      rw [htτ, htτ]
    rw [hS]
    exact (hFv i m q).trans (hGv i m q)

theorem readBoth {k : ℝ} {e : Side} {U : Window} {z : ℂ} {g : ℂ → ℂ} {a : ℂ → ℝ}
    {L : ℂ → ℂ → ℝ} {V : ℕ → Window} {P Q : Measure Ray}
    (h : capOK U k e z g a L) (hn : nestAt V z (g '' trialDisk))
    (ht : through U z g L V P Q) (θ : ℝ) :
    ∃ b d' : Book, reads b P U z k θ V id (back g) L ∧
      reads d' Q hWin Complex.I k 0 V g id (fun _ _ => 0) := by
  obtain ⟨hg, hgi, hmaps, hgI, -, hL, -⟩ := h
  obtain ⟨hbc, hbs, hbi⟩ := back_continuousOn_12j hg hgi
  have hDc : IsCompact (closure trialDisk) := TrialDisk.2.2.2.1
  have hVsub : ∀ m, points (V m) ⊆ g '' trialDisk := fun m => by
    rw [← hn.2]
    exact subset_iUnion (fun m => points (V m)) m
  have hVcl : ∀ m, closure (points (V m)) ⊆ points (V (m+1)) := fun m => (hn.1 m).2.2.2.2
  have hzV : ∀ m, z ∈ points (V m) := fun m => (hn.1 m).2.1
  have hclg : ∀ m, closure (points (V m)) ⊆ g '' trialDisk := fun m =>
    (hVcl m).trans (hVsub (m+1))
  have hbmem : ∀ x ∈ trialDisk, back g (g x) = x := fun x hx => hbi x (subset_closure hx)
  have hKg : IsCompact (g '' closure trialDisk) := hDc.image_of_continuousOn hg
  have hphys : ∃ b : Book, reads b P U z k θ V id (back g) L := by
    refine readBook ht.2.1 (fun m => points (V m)) (fun m => (V m).isOpen) hzV hVcl
      (g '' closure trialDisk) hKg
      (fun m => (hclg m).trans (image_mono subset_closure))
      (fun m => (hclg m).trans (image_subset_iff.2 fun x hx => hmaps (subset_closure hx)))
      V id (back g) L continuousOn_id hbc ?_ (fun m x _ => Iff.rfl)
    refine hL.1.comp (f := fun p : ℂ × ℂ => (back g p.1, back g p.2)) ?_ ?_
    · exact (hbc.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
        (hbc.comp continuous_snd.continuousOn fun p hp => hp.2.1)
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      refine ⟨(hbs x hx).1, (hbs y hy).1, fun hcon => hxy ?_⟩
      change back g x = back g y at hcon
      change x = y
      rw [← (hbs x hx).2, ← (hbs y hy).2, hcon]
  have hwall : ∃ d' : Book, reads d' Q hWin Complex.I k 0 V g id (fun _ _ => 0) := by
    set W : ℕ → Set ℂ := fun m => {y | y ∈ trialDisk ∧ g y ∈ points (V m)} with hW
    set C : ℕ → Set ℂ := fun m => back g '' closure (points (V m)) with hC
    have hCc : ∀ m, IsCompact (C m) := fun m =>
      (hn.1 m).2.2.2.1.image_of_continuousOn
        (hbc.mono ((hclg m).trans (image_mono subset_closure)))
    have hCD : ∀ m, C m ⊆ trialDisk := by
      rintro m _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hclg m hy
      rwa [hbmem x hx]
    have hWC : ∀ m, closure (W m) ⊆ C m := fun m =>
      closure_minimal (fun y hy => ⟨g y, subset_closure hy.2, hbmem y hy.1⟩) (hCc m).isClosed
    have hWo : ∀ m, IsOpen (W m) := fun m =>
      (hg.mono subset_closure).isOpen_inter_preimage TrialDisk.1 (V m).isOpen
    refine readBook ht.2.2.1 W hWo (fun m => ⟨TrialDisk.2.2.1, by rw [hgI]; exact hzV m⟩)
      (fun m x hx => ?_) (closure trialDisk) hDc
      (fun m => (hWC m).trans ((hCD m).trans subset_closure))
      (fun m x hx => (hCD m (hWC m hx)).1) V g id (fun _ _ => 0) hg continuousOn_id
      continuousOn_const (fun m x hx => ?_)
    · obtain ⟨y, hy, rfl⟩ := hWC m hx
      obtain ⟨x', hx', rfl⟩ := hclg m hy
      rw [hbmem x' hx']
      exact ⟨hx', hVcl m hy⟩
    · exact ⟨fun hm => ⟨hCD m (hWC m hx), hm⟩, fun hm => hm.2⟩
  obtain ⟨b, hb⟩ := hphys
  obtain ⟨d', hd⟩ := hwall
  exact ⟨b, d', hb, hd⟩

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
