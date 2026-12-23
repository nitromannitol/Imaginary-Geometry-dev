import IGBlueprint.Lib.N40_3FinRecHit
import IGBlueprint.Lib.N24_2FinPath

/-!
# Node 40.3: times without marks at the tip

`run_off`: almost surely there are, as close as one likes after any time after the last change of a run, rational times at
which no mark is at the tip.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_1Pair (cutLabel cutLabel_gap)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

theorem off_cut {d : Radial} {a : CircleWord} {t : ℝ≥0} (h : ∀ i : a.Idx, d.gap a i t ∈ Ioo 0 (2 * π)) :
    Off (d.atCut a t) := by
  intro i
  obtain ⟨i, rfl⟩ := (cutLabel d a t).surjective i
  rw [cutLabel_gap]; exact h i

/-- A path of the equation is without marks at the tip at some time of every interval. -/
theorem exists_off_rec {q μ : ℝ} {a : CircleWord} {d : Radial} {B : Angle} (h : d.solves q μ a B) (hl : d.life = ⊤) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) : ∃ u : ℝ, s < u ∧ u < t ∧ Off (d.atCut a u.toNNReal) := by
  have ht : 0 ≤ t := hs.trans hst.le
  have h1 := (h.2 t.toNNReal (by rw [hl]; exact le_top)).2.2.1
  have h2 : ∀ᵐ u ∂volume.restrict (Icc 0 t), ∀ i : a.Idx, d.gap a i u.toNNReal ∈ Ioo 0 (2 * π) := by
    refine ae_all_iff.2 fun i => ?_
    have := (h1 i).1.1
    rwa [Real.coe_toNNReal t ht] at this
  have h3 : ∀ᵐ u ∂volume.restrict (Ioo s t), ∀ i : a.Idx, d.gap a i u.toNNReal ∈ Ioo 0 (2 * π) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs)) h2
  have h4 : (volume.restrict (Ioo s t)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
  have : NeZero (volume.restrict (Ioo s t)) := ⟨h4⟩
  obtain ⟨u, hu, hu'⟩ := (h3.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨u, hu'.1, hu'.2, off_cut hu⟩

/-- The set of the times without marks at the tip is open. -/
theorem open_offE {d : Radial} (hd : d ∈ N21_3.Cset) :
    IsOpen {u : ℝ | wd S (d.W u.toNNReal) (fun i => d.V i u.toNNReal) ∈ OffE S} := by
  have h : {u : ℝ | wd S (d.W u.toNNReal) (fun i => d.V i u.toNNReal) ∈ OffE S} =
      ⋂ i : Fin S.length, {u : ℝ | d.V i u.toNNReal + 2 * π * ((S.get i).2 : ℝ) - d.W u.toNNReal ∈ Ioo 0 (2 * π)} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter, OffE]
    refine forall_congr' fun i => ?_
    rw [pl_wd _ _ i.2]; rfl
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ?_
  exact (((hd.2 i).comp continuous_real_toNNReal).add continuous_const).sub (hd.1.comp continuous_real_toNNReal)

/-- The triples with an interval of rational times at which marks are at the tip. -/
def offZ (S : List (ℝ × ℤ)) (j : ℕ) : Set (St × DiskPair) :=
  ⋃ z : {z : ℚ × ℚ // 0 ≤ z.1 ∧ z.1 < z.2}, ⋂ r : {r : ℚ // z.1.1 < r ∧ r < z.1.2},
    {x | (ctS S j ((r.1 : ℝ).toNNReal) x.1 (radC x.2.1)).2.2.2.2 ∈ (OffE S)ᶜ}

theorem nul_offZ (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) : Nul3 p S j (offZ S j) := by
  refine ⟨MeasurableSet.iUnion fun z => MeasurableSet.iInter fun r =>
    (measurable_ctS (v := fun _ => ((r.1 : ℝ)).toNNReal) measurable_const).snd.snd.snd.snd (measurableSet_offE S).compl,
    fun y hy => ?_⟩
  obtain ⟨e, hy⟩ := hy
  have ho : y.2.2.2.2.ordered := hy.ord
  have hq := hp.2.2.1.1
  have h1 := N24_2Fin.ae_solves (μ := p.b / Real.sqrt p.q) hq ho (N24_2Fin.not_killed_of_legal (hs.strict hp hy.shp ho).legal)
  filter_upwards [ae_dlaw_fst hq ho ((hs.ae_from hp hy.shp ho).and h1)] with x hx hx'
  obtain ⟨h2, B, h3⟩ := hx
  obtain ⟨⟨⟨s, t⟩, hs0, hst⟩, h4⟩ := mem_iUnion.1 hx'
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_off_rec h3 h2.reg.life (s := s) (t := t) (by exact_mod_cast hs0) (by exact_mod_cast hst)
  have h5 : u ∈ {u : ℝ | wd S (x.1.W u.toNNReal) (fun i => x.1.V i u.toNNReal) ∈ OffE S} ∩ Ioo (s : ℝ) t := by
    refine ⟨?_, hu1, hu2⟩
    rw [mem_ofPred_eq, offE_iff (shape_wd _ _), ← atCut_eq_wd hy.shp]; exact hu3
  obtain ⟨r, hr1, hr2, hr3⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ((open_offE h2.reg.cont).inter isOpen_Ioo) ⟨u, h5⟩
  have h6 := mem_iInter.1 h4 ⟨r, by exact_mod_cast hr2, by exact_mod_cast hr3⟩
  refine h6 ?_
  rw [radC_of_mem h2.reg.cont]
  exact hr1

/-- **Times without marks at the tip.** -/
theorem run_off (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).stages ≠ [] → ∀ a : ℝ, (∀ i ∈ (runF F u p x.rep).stages, i.2 ≤ a) →
      ∀ ε > 0, ∃ q : ℚ, a < q ∧ q < a + ε ∧ Off ((runF F u p x.rep).marks q) ∧
        (runF F u p x.rep).e.X q ∈ Ioo 0 (2 * π) := by
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  have key := ae_all_iff.2 fun k => hW k _ (read_null hF hp (W k).stage (nul_offZ hp (W k).stage))
  filter_upwards [key, hE] with x h1 h2 hne a ha ε hε
  obtain ⟨⟨k, hk⟩, h3⟩ := h2
  obtain ⟨h4, hl⟩ := h3 k hk
  have h5 := h1 k
  set y := ((W k).X x).1 with hy
  set d := rd F ((W k).X x) with hd
  have hc : d ∈ N21_3.Cset := h4.ok.frm.reg.cont
  have ht : y.2.2.1 ≤ a := by
    obtain ⟨i, hi, h6⟩ := hl (h4.stages ▸ hne)
    rw [← h6]; exact ha i (h4.stages ▸ hi)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show a - y.2.2.1 < a + ε - y.2.2.1 by linarith)
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hs2
  have hs0 : (0 : ℝ) < s := by linarith
  have h6 : ∃ r : ℚ, s < r ∧ r < t ∧ wd (W k).S (d.W (r : ℝ).toNNReal) (fun i => d.V i (r : ℝ).toNNReal) ∈ OffE (W k).S := by
    by_contra hn
    push Not at hn
    refine h5 (mem_iUnion.2 ⟨⟨(s, t), by exact_mod_cast hs0.le, by exact_mod_cast ht1⟩, mem_iInter.2 fun r => ?_⟩)
    have := hn r.1 r.2.1 r.2.2
    show (ctS (W k).S (W k).j (r.1 : ℝ).toNNReal y (radC d)).2.2.2.2 ∈ (OffE (W k).S)ᶜ
    rw [radC_of_mem hc]; exact this
  obtain ⟨r, hr1, hr2, hr3⟩ := h6
  have h7 : IsOpen ((fun q : ℝ => q - y.2.2.1) ⁻¹'
      ({u : ℝ | wd (W k).S (d.W u.toNNReal) (fun i => d.V i u.toNNReal) ∈ OffE (W k).S} ∩ Ioo (s : ℝ) t)) :=
    ((open_offE hc).inter isOpen_Ioo).preimage (continuous_id.sub continuous_const)
  have hr1' : (s : ℝ) < r := by exact_mod_cast hr1
  have hr2' : (r : ℝ) < t := by exact_mod_cast hr2
  obtain ⟨q, hq1, hq2, hq3⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open h7 ⟨r + y.2.2.1, by
    rw [mem_preimage, add_sub_cancel_right]; exact ⟨hr3, hr1', hr2'⟩⟩
  have ht0 : 0 ≤ (q : ℝ) - y.2.2.1 := by linarith
  have h9 : wd (W k).S (d.W ((q : ℝ) - y.2.2.1).toNNReal) (fun i => d.V i ((q : ℝ) - y.2.2.1).toNNReal) ∈ OffE (W k).S := hq1
  have h10 := (offE_iff (shape_wd _ _)).1 h9
  refine ⟨q, by linarith, by linarith, ?_, ?_⟩
  · have h8 := h4.marks ((q : ℝ) - y.2.2.1).toNNReal
    rw [Real.coe_toNNReal _ ht0, atCut_eq_wd h4.held.shp, ← hy, add_sub_cancel] at h8
    rw [h8]; exact h10
  · have h11 := gap_of_off (W k).stage (Inv.later h4 (W k).stage ((q : ℝ) - y.2.2.1).toNNReal) h10
    have h12 : (ctS (W k).S (W k).j ((q : ℝ) - y.2.2.1).toNNReal y d).2.2.1 = q := by
      show y.2.2.1 + ((((q : ℝ) - y.2.2.1).toNNReal : ℝ≥0) : ℝ) = q
      rw [Real.coe_toNNReal _ ht0, add_sub_cancel]
    rwa [← hy, ← hd, h12] at h11

end IGBlueprint.Lib.N40_3Fin
