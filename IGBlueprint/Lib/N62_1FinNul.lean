import IGBlueprint.S62JumpsData
import IGBlueprint.Lib.N62_1FinPos
import IGBlueprint.Lib.N49_3FinRun

/-!
# Node 62.1, first clause

`exists_cls_circ`: the circle word of a target of a word in the return range is in a class `Cls a ε` with `crit K < -2 + ε`.
`radial_null`: hence the radial path meets the circle in a set of length zero. `field_of_radial`: the law passes to the path which is
read from the field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3
open IGBlueprint.Lib.N35_2Fin (Cls)
open IGBlueprint.Lib.N35_4FinRad (Far measurable_far Fine ae_fine)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem branching_of (hK : narrow K) (hw : w.returnRange K) : w.branching K := by
  refine ⟨hw.1, fun s r hr => (hw.2 s r hr).2.trans ?_⟩
  unfold avoid; linarith [hK.1]

/-! ### The sided sums of the circle word -/

theorem wt_range (hK : narrow K) (hw : w.returnRange K) (s : Side) (p : ℝ → Prop)
    (hp : ∀ m ∈ w.atSide s, ∀ m' ∈ w.atSide s, p m.1 → |m'.1| ≤ |m.1| → p m'.1) :
    crit K < wt (w.atSide s) p ∧ wt (w.atSide s) p < avoid K := by
  rcases wt_down w s p hp with h | ⟨r, hr, h⟩
  · rw [h]; unfold crit avoid
    constructor <;> linarith [hK.1, hK.2]
  · rw [h]; exact hw.2 s r hr

theorem wt_right' (hK : narrow K) (hw : w.returnRange K) (p : ℝ → Prop) (hp : ∀ x y, 0 ≤ x → x ≤ y → p y → p x) :
    crit K < wt w.right p ∧ wt w.right p < avoid K := by
  refine wt_range hK hw .right p fun m hm m' hm' h1 h2 => ?_
  have a1 := N14_1.right_nonneg hw.1.1 hm
  have a2 := N14_1.right_nonneg hw.1.1 hm'
  rw [abs_of_nonneg a1, abs_of_nonneg a2] at h2
  exact hp _ _ a2 h2 h1

theorem wt_left' (hK : narrow K) (hw : w.returnRange K) (p : ℝ → Prop) (hp : ∀ x y, x ≤ 0 → y ≤ x → p y → p x) :
    crit K < wt w.left p ∧ wt w.left p < avoid K := by
  refine wt_range hK hw .left p fun m hm m' hm' h1 h2 => ?_
  have a1 := N14_1.left_nonpos hw.1.1 hm
  have a2 := N14_1.left_nonpos hw.1.1 hm'
  rw [abs_of_nonpos a1, abs_of_nonpos a2] at h2
  exact hp _ _ a2 (by linarith) h1

theorem circ_low' (hK : narrow K) (hw : w.returnRange K) (hu : u ∈ H) (t : ℝ) :
    crit K < wt w.right (fun x => loc u x - loc u 0 ≤ t) + (if fullTurn - loc u 0 ≤ t then w.balance K else 0) +
        wt w.left (fun x => loc u x + fullTurn - loc u 0 ≤ t) := by
  by_cases ht : fullTurn - loc u 0 ≤ t
  · have h1 : wt w.right (fun x => loc u x - loc u 0 ≤ t) = w.total .right := by
      rw [N7_1H.total_eq]
      exact wt_true fun m _ => by linarith [(loc_mem hu m.1).2]
    have h2 := wt_not w.left (fun x => loc u x + fullTurn - loc u 0 ≤ t)
    have h3 : (w.left.map Prod.snd).sum = w.total .left := (N7_1H.total_eq w .left).symm
    have h4 := (wt_left' hK hw (fun x => ¬loc u x + fullTurn - loc u 0 ≤ t)
      fun x y _ hyx hy hx => hy (by linarith [loc_mono hu hyx])).2
    have h5 : w.balance K = K-6-w.total .left-w.total .right := rfl
    rw [ite_yes ht, h1, h5]
    unfold crit; unfold avoid at h4; linarith
  · have h1 : wt w.left (fun x => loc u x + fullTurn - loc u 0 ≤ t) = 0 :=
      wt_false fun m _ hm => ht (by linarith [(loc_mem hu m.1).1])
    rw [ite_no ht, h1, add_zero, add_zero]
    exact (wt_right' hK hw _ fun x y _ hxy hy => by linarith [loc_mono hu hxy]).1

theorem circ_high' (hK : narrow K) (hw : w.returnRange K) (hu : u ∈ H) (t : ℝ) :
    crit K < wt w.right (fun x => t ≤ loc u x - loc u 0) + (if t ≤ fullTurn - loc u 0 then w.balance K else 0) +
        wt w.left (fun x => t ≤ loc u x + fullTurn - loc u 0) := by
  by_cases ht : t ≤ fullTurn - loc u 0
  · have h1 : wt w.left (fun x => t ≤ loc u x + fullTurn - loc u 0) = w.total .left := by
      rw [N7_1H.total_eq]
      exact wt_true fun m _ => by linarith [(loc_mem hu m.1).1]
    have h2 := wt_not w.right (fun x => t ≤ loc u x - loc u 0)
    have h3 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
    have h4 := (wt_right' hK hw (fun x => ¬t ≤ loc u x - loc u 0)
      fun x y _ hxy hy hx => hy (by linarith [loc_mono hu hxy])).2
    have h5 : w.balance K = K-6-w.total .left-w.total .right := rfl
    rw [ite_yes ht, h1, h5]
    unfold crit; unfold avoid at h4; linarith
  · have h1 : wt w.right (fun x => t ≤ loc u x - loc u 0) = 0 :=
      wt_false fun m _ hm => ht (by linarith [(loc_mem hu m.1).2])
    rw [ite_no ht, h1, zero_add, zero_add]
    exact (wt_left' hK hw _ fun x y _ hyx hy => by linarith [loc_mono hu hyx]).1

/-- Sums above a level are above it by a positive amount. -/
theorem exists_gap {ι : Type} [Fintype ι] (ρ : ι → ℝ) (p : ℝ → ι → Prop) {η : ℝ} (h : ∀ x, η < ∑ i, if p x i then ρ i else 0) :
    ∃ ε, η < -2 + ε ∧ ∀ x, -2 + ε ≤ ∑ i, if p x i then ρ i else 0 := by
  have hf : (range fun x => ∑ i, if p x i then ρ i else 0).Finite := by
    refine (finite_range fun s : Finset ι => ∑ i ∈ s, ρ i).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨Finset.univ.filter (p x), by simp [Finset.sum_filter]⟩
  obtain ⟨_, ⟨x, rfl⟩, hm⟩ := exists_min_image _ id hf ⟨_, mem_range_self 0⟩
  refine ⟨2 + ∑ i, if p x i then ρ i else 0, by linarith [h x], fun y => ?_⟩
  have := hm _ (mem_range_self y)
  simp only [id_eq] at this
  linarith

/-- **The circle word is in a class above the critical weight.** -/
theorem exists_cls_circ (hK : narrow K) (hw : w.returnRange K) (hu : u ∈ H) :
    ∃ ε, 0 < ε ∧ crit K < -2 + ε ∧ Cls (w.circular K u) ε (w.circular K u) := by
  obtain ⟨e1, h1, k1⟩ := exists_gap (w.circular K u).ρ (fun x i => (w.circular K u).gap i ≤ x) (η := crit K) fun x => by
    refine (circ_low' hK hw hu x).trans_eq (Eq.symm ?_)
    exact (Finset.sum_congr rfl fun i _ => ite_iff Iff.rfl _ _).trans (circ_sum w K u fun y => y ≤ x)
  obtain ⟨e2, h2, k2⟩ := exists_gap (w.circular K u).ρ (fun x i => x ≤ (w.circular K u).gap i) (η := crit K) fun x => by
    refine (circ_high' hK hw hu x).trans_eq (Eq.symm ?_)
    exact (Finset.sum_congr rfl fun i _ => ite_iff Iff.rfl _ _).trans (circ_sum w K u fun y => x ≤ y)
  have hc : -2 < crit K := by unfold crit; linarith [hK.1]
  refine ⟨min e1 e2, lt_min (by linarith) (by linarith), ?_, N35_2Fin.sib_refl _, circ_ordered hw.1.1 K hu, fun x => ?_, fun x => ?_⟩
  · rcases min_choice e1 e2 with h | h <;> rw [h] <;> assumption
  · linarith [k1 x, min_le_left e1 e2]
  · linarith [k2 x, min_le_right e1 e2]

/-! ### The path of the radial law -/

theorem null_dir (x : ℝ) : volume {t : ℝ | cis t = cis x} = 0 := by
  have h1 : {t : ℝ | cis t = cis x} ⊆ range fun n : ℤ => x + n * (2 * π) := by
    intro t ht
    have h2 : Complex.exp (t * Complex.I) = Complex.exp (x * Complex.I) := ht
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have h3 := congrArg Complex.im hn
    simp at h3
    exact h3.symm
  exact (Set.countable_range _).mono h1 |>.measure_zero _

/-- **The radial path meets the circle in a set of length zero.** -/
theorem radial_null (hK : narrow K) (hw : w.returnRange K) (hu : u ∈ H) :
    ∀ᵐ r ∂radial K 0 (w.circular K u), circleNull (r.path.trace ∩ unitCircle) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨ε, hε, hc, hcl⟩ := exists_cls_circ hK hw hu
  obtain ⟨hleg, htot, -⟩ := circular35 K w hK.1 (branching_of hK hw) u hu
  have : IsProbabilityMeasure (radial K 0 (w.circular K u)) := N24_2Fin.prob_radial hK0 hleg.1
  have hfine := ae_fine (μ := 0) hK0 hleg (by rw [htot]; linarith [hK.1])
  have hcis : Measurable cis := by unfold cis; fun_prop
  have hm : MeasurableSet {p : ℝ × Radial | ∀ n, Far n (cis p.1) p.2} := by
    have h1 : Measurable fun p : ℝ × Radial => (cis p.1, p.2) := (hcis.comp measurable_fst).prodMk measurable_snd
    have h2 : ∀ n : ℕ, MeasurableSet {p : ℂ × Radial | Far n p.1 p.2} := fun n => measurableSet_setOfPred.2 (measurable_far n)
    have h3 : {p : ℝ × Radial | ∀ n, Far n (cis p.1) p.2} =
        ⋂ n : ℕ, (fun p : ℝ × Radial => (cis p.1, p.2)) ⁻¹' {p : ℂ × Radial | Far n p.1 p.2} := by
      ext p; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [h3]
    exact MeasurableSet.iInter fun n => h1 (h2 n)
  have h1 : ∀ᵐ t : ℝ ∂volume, ∀ᵐ r ∂radial K 0 (w.circular K u), ∀ n, Far n (cis t) r := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_dir (w.circular K u).w)] with t ht
    filter_upwards [ae_circle_polar_cls hK0 hε hc hcl 0 (SectorSeparation.cis_mem_circle t) ht, hfine] with r h2 h3 n
    exact (h3.far_iff n _).2 fun s _ => h2 s
  filter_upwards [(Measure.ae_ae_comm (p := fun (t : ℝ) (r : Radial) => ∀ n, Far n (cis t) r) hm).1 h1, hfine] with r h2 h3
  unfold circleNull
  refine measure_eq_zero_iff_ae_notMem.2 (h2.mono fun t ht hmem => ?_)
  rcases h3.trace_subset (show pt (cis t) ∈ r.path.trace from hmem.1) with ⟨s, hs⟩ | h0
  · obtain ⟨n, hn⟩ := exists_nat_ge s
    exact (h3.far_iff n _).1 (ht n) s hn hs
  · have h4 := mem_sphere_zero_iff_norm.1 (SectorSeparation.cis_mem_circle t)
    rw [h0, norm_zero] at h4; exact zero_ne_one h4

/-! ### The path read from the field -/

/-- **A property of the radial law holds for the path read from the field**, for every version of the path. -/
theorem field_of_radial (hD : N49_3Fin.DiskLaw) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {F : DiskField → Radial}
    (hF : DiskVersion K 0 (w.diskConstant K u) (w.circular K u) F) {p : Radial → Prop} (h : ∀ᵐ r ∂radial K 0 (w.circular K u), p r) :
    ∀ᵐ g ∂w.field K, p (F (diskTargetField K u g)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc := circular35 K w hK.1 hw u hu
  have hl := hD K w hK.1 hw u hu hc
  have hs := ((N35_2Fin.diskK_spec K 0 (w.diskConstant K u) hK0).2 _ hc.1.1).1
  have h2 : (w.field K).map (fun g => F (diskTargetField K u g)) = radial K 0 (w.circular K u) := by
    have e1 := hs.1
    rw [zero_div] at e1
    have e2 : (w.field K).map (diskTargetField K u) = (diskK K 0 (w.diskConstant K u) (w.circular K u)).map Prod.snd :=
      hl.2.trans hs.2.symm
    rw [← e1, ← Measure.map_congr hF.2]
    show Measure.map (F ∘ diskTargetField K u) _ = Measure.map (F ∘ Prod.snd) _
    rw [← AEMeasurable.map_map_of_aemeasurable hF.1.aemeasurable hl.1, e2, Measure.map_map hF.1 measurable_snd]
  rw [← h2] at h
  exact ae_of_ae_map (hF.1.comp_aemeasurable hl.1) h

end IGBlueprint.Lib.N62_1Fin
