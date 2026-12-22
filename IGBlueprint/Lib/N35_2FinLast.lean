import IGBlueprint.Lib.N35_2FinRetract
import IGBlueprint.Lib.N20_0RecordWord

/-!
# Node 35.2: the last fusion

`last_fusion` is the second clause of 35.2: below the collision threshold all marks fuse at an
almost surely finite stopping time, and from then on the path and the recharted field have the
disk kernel with one force of the total weight at the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib N21_2Fin LQGMetric
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

/-- A conditional law under a change of the output. -/
theorem given_output {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {Ψ : Y → Z} (hΨ : Measurable Ψ) {K' : X → Measure Z}
    (hK : AEMeasurable K' (P.map F)) (hp : ∀ z, IsProbabilityMeasure (K' z))
    (he : ∀ᵐ ω ∂P, K' (F ω) = (K (F ω)).map Ψ) : Given P F (fun ω => Ψ (G ω)) K' := by
  refine ⟨h.1, hΨ.comp_aemeasurable h.2.1, hK, Eventually.of_forall hp, fun A B hA hB => ?_⟩
  refine (h.2.2.2.2 A (Ψ ⁻¹' B) hA (hΨ hB)).trans ?_
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [he] with ω hω
  rw [hω, Measure.map_apply hΨ hB]

theorem measurable_oneWord (c : ℝ) : Measurable fun w : ℝ => CircleWord.one w w c := by
  have hl : Measurable fun w : ℝ => ([(w, c, (0 : ℤ))] : List (ℝ × ℝ × ℤ)) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
    rcases i with _ | i
    · exact RMk.measurable_some' (measurable_id.prodMk measurable_const)
    · simp only [Function.comp_apply, List.getElem?_cons_succ, List.getElem?_nil]
      exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 (measurable_id.prodMk hl)

variable {a d : CircleWord} {ε q b C : ℝ}

theorem fusedConstant_sib (h : Sib a d) : d.fusedConstant q C = a.fusedConstant q C := by
  unfold CircleWord.fusedConstant
  rw [h.sum_eq]; simp

/-- After the retraction the kernel at a fused word is the one-force kernel. -/
theorem kernel_retr (hq : 0 < q) (hc : -2 < a.total) (hd : Cls a ε d)
    (hd0 : ∀ i, d.gap i = 0) {F : Radial → Radial} (hF : Measurable F)
    (hFf : ∀ w, ∀ᵐ f ∂OneRadial q a.total (b/Real.sqrt q) w 0, F (fus a f) = f) :
    diskK q b (a.fusedConstant q C) (.one d.w d.w a.total) =
      (diskK q b C d).map fun x => (F x.1, x.2) := by
  have hdc : -2 < d.total := by rw [hd.sib.total_eq]; exact hc
  have hL := diskK_spec q b C hq
  have hL' := diskK_spec q b (a.fusedConstant q C) hq
  have how : ow d = .one d.w d.w a.total := by unfold ow; rw [hd.sib.total_eq]
  have m1 : Measurable fun x : DiskPair => (F x.1, x.2) :=
    (hF.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun x : DiskPair => (fus d x.1, x.2) :=
    ((measurable_fus d).comp measurable_fst).prodMk measurable_snd
  rw [kernel_fused hq hd.ord hd0 hdc hL (by rw [fusedConstant_sib hd.sib]; exact hL'),
    Measure.map_map m1 m2, ← how]
  have hprob := hL'.1.2 _ (ow_ordered d)
  have hfst : (diskK q b (a.fusedConstant q C) (ow d)).map Prod.fst =
      OneRadial q a.total (b/Real.sqrt q) d.w 0 := by
    rw [(hL'.2 _ (ow_ordered d)).1.1, radial_ow, hd.sib.total_eq]
  have h1 := hFf d.w
  rw [← hfst, ae_fst_iff] at h1
  have h2 : (fun x : DiskPair => (F x.1, x.2)) ∘ (fun x : DiskPair => (fus d x.1, x.2))
      =ᵐ[diskK q b (a.fusedConstant q C) (ow d)] id := by
    filter_upwards [h1] with x hx
    show (F (fus d x.1), x.2) = x
    rw [fus_sib hd.sib, hx]
  rw [Measure.map_congr h2, Measure.map_id]

/-- After the fusion time the path is one force path under all labels. -/
theorem fusedPath_of_good {μ : ℝ} {r : Radial} (h : Good a ε q μ r) (hf : ∃ t, r.fullFusion a t)
    {F : Radial → Radial} (hF : ∀ r ∈ Cset, (F r).W = r.W ∧ (F r).life = ⊤ ∧
      ∀ i : a.Idx, i.val = 0 → ∀ t, (F r).V 0 t = r.V 0 t + a.offset i) :
    r.fusedPath a (F (r.rest (r.fuseTime a))) := by
  set T := r.fuseTime a with hT
  have hsh : Continuous fun t : ℝ≥0 => T + t := continuous_const.add continuous_id
  have hY : r.rest T ∈ Cset := ⟨h.contW.comp hsh, fun i => (h.contV i).comp hsh⟩
  obtain ⟨h1, h2, h3⟩ := hF _ hY
  refine ⟨h.fuse_mem hf, h1.symm, ?_, fun i t => ?_⟩
  · rw [h2]
    show r.life - (T : ℝ≥0∞) = ⊤
    rw [h.life]; exact ENNReal.top_sub_coe
  · let i₀ : a.Idx := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩
    rw [h3 i₀ rfl t]
    obtain ⟨B, -, -, hr, -⟩ := h.run
    have h0 := (h.fuse_mem hf).1
    have h4 := hr.decay i i₀ (show T ≤ T + t from le_self_add)
    have e1 : r.gap a i T = 0 := h0 i
    have e2 : r.gap a i₀ T = 0 := h0 i₀
    rw [e1, e2, sub_zero, abs_zero, mul_zero] at h4
    have h5 := sub_eq_zero.1 (abs_nonpos_iff.1 h4)
    have h6 : r.V i.val (T + t) + a.offset i - r.W (T + t) =
      r.V 0 (T + t) + a.offset i₀ - r.W (T + t) := h5
    show r.V i.val (T + t) + a.offset i = r.V 0 (T + t) + a.offset i₀
    linarith

/-- **The last fusion.** -/
theorem last_fusion (hq : 0 < q) (ha : a.legal) (hc : -2 < a.total) (hc' : a.total < q / 2 - 2) :
    lastFusion q b C a := by
  obtain ⟨ε, hε, hcl⟩ := exists_cls ha
  set μ := b / Real.sqrt q with hμ
  have hgood := ae_good (μ := μ) hq hε hcl
  have hf := ae_fuse' (μ := μ) hq hε hc hc' hcl
  have hτ := recordStop_fuse (μ := μ) hq hε hcl hf
  obtain ⟨M, h⟩ := exists_data (diskK_spec q b C hq) ha.1 (hgood.mono fun _ h => h.1.life)
  have := h.prob
  obtain ⟨F, hFm, hFf, hFr⟩ := exists_retr (a := a) hq μ hc
  have hfst : (diskK q b C a).map Prod.fst = radial q μ a := h.fst
  have hall : ∀ᵐ x ∂diskK q b C a, Good a ε q μ x.1 ∧ ∃ t, x.1.fullFusion a t := by
    have := hgood.and hf
    rw [← hfst, ae_fst_iff] at this
    filter_upwards [this] with x hx
    exact ⟨hx.1.1, hx.2⟩
  have hrest : AEMeasurable (fun r : Radial => r.rest (r.fuseTime a)) (radial q μ a) := by
    have hG := N21_1Pair.radialMarkov_given_all hq ha.1 _ hτ
    rw [Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hgood] with r hr
      show _ < _
      rw [hr.1.life]; exact ENNReal.coe_lt_top)] at hG
    exact hG.2.1
  have hL' := diskK_spec q b (a.fusedConstant q C) hq
  have hone : ∀ w, (CircleWord.one w w a.total).ordered := fun w => by
    have := (one_legal (w := w) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ hc).1
    rwa [add_zero] at this
  refine ⟨by rw [hfst]; exact hτ, fun r => F (r.rest (r.fuseTime a)), ?_, ?_, ?_⟩
  · rw [hfst]; exact hFm.comp_aemeasurable hrest
  · filter_upwards [hall] with x hx
    exact fusedPath_of_good hx.1 hx.2 hFr
  · refine given_output (Ψ := fun y : DiskPair => (F y.1, y.2)) (h.given _ hτ)
      ((hFm.comp measurable_fst).prodMk measurable_snd) ?_ (fun z => hL'.1.2 _ (hone _)) ?_
    · obtain ⟨L₀, hL₀, heq⟩ := hL'.1.1
      have : (fun z : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord =>
          diskK q b (a.fusedConstant q C) (.one z.2.2.w z.2.2.w a.total)) =
          fun z => L₀ (.one z.2.2.w z.2.2.w a.total) := funext fun z => (heq (hone _)).symm
      rw [this]
      have hw : Measurable fun d : CircleWord => d.w := measurable_fst.comp (comap_measurable _)
      exact (hL₀.comp ((measurable_oneWord a.total).comp
        (hw.comp (measurable_snd.comp measurable_snd)))).aemeasurable
    · filter_upwards [hall] with x hx
      exact kernel_retr hq hc (hx.1.cut _) (hx.1.cut_fused hx.2) hFm hFf

end IGBlueprint.Lib.N35_2Fin
