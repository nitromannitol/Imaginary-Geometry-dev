import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N4_6PhysicalRun
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N4_3
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 27.4, part 6: gate-word readiness, a.s. simplicity of `GatePair` lines, and corridor transfer

* `freeAt_word_ready`: if `g.steps.valid` and `g.freeAt k x θ`, then `(g.steps.word k x θ).ready`
  and `(g.steps.word k x θ).cum .left 0 = 0 ∧ (g.steps.word k x θ).cum .right 0 = 0`, matching
  `Word.bare` on `Ioo (-r) r`.
* `ae_steps_line_simple`: under `g.steps.law` (for `flowing k` and `g.valid k`), both
  `g.steps.line k g.x g.α h` and `g.steps.line k g.y g.β h` are a.s. simple, start at
  `realPt g.x` / `realPt g.y`, stay in `closure half`, and are finite on `Ico 0 1`.
* `sideGraph_of_corridor_cover`: given a countable family of measurable events `E_n` covering
  all `gateContacts` a.s. under `g.steps.law`, where on each `E_n` the joint law of
  `(g.first, g.second, restrictField W_n h)` is absolutely continuous wrt a reference pair
  admitting a countable valid `RecordCap` family covering all contacts inside `W_n`,
  `g.sideGraph k e` holds.
* `gateOrder_of_corridor_cover`: transferring `gateOrder` (all five clauses: `onSide`, `signed`,
  `noCommonNear`, monotonic order, and `¬ returning` on countably many closed sets `K i`) across
  a countable corridor cover.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### `freeAt` implies `Word.ready` and bare boundary heights near `0` -/

theorem freeAt_word_heights {g : GatePair} {k x θ : ℝ} (hk : 0 < k)
    (hvalid : g.steps.valid) (hfree : g.freeAt k x θ) :
    ∃ r > 0, (∀ u ∈ Ioo (-r) r, u ≠ 0 →
      (g.steps.word k x θ).heights k u = if u < 0 then -lam k else lam k) ∧
      (∀ u ∈ Ioo (-r) r, u ≠ 0 → u ∉ (g.steps.word k x θ).marks) := by
  obtain ⟨r, hr, hval⟩ := hfree
  -- Shrink `r` if needed so no point of `(g.steps.word k x θ).marks \ {0}` lies in `Ioo (-r) r`.
  let w := g.steps.word k x θ
  have hfin : (w.marks \ {0}).Finite :=
    (((finite_range w.xL).union (finite_range w.xR)).insert 0).diff
  -- Choose `r' ∈ Ioo 0 r` smaller than `|m|` for all `m ∈ w.marks \ {0}`.
  have hex_r' : ∃ r' > 0, r' ≤ r ∧ ∀ m ∈ w.marks, m ≠ 0 → r' ≤ |m| := by
    by_cases hempty : (w.marks \ {0}).Nonempty
    · obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun m : ℝ => |m|) (by simpa using hempty)
      have hm₀_mem : m₀ ∈ w.marks \ {0} := hfin.mem_toFinset.1 hm₀
      have hm₀_pos : 0 < |m₀| := abs_pos.2 hm₀_mem.2
      refine ⟨min r (|m₀| / 2), lt_min hr (half_pos hm₀_pos), min_le_left _ _, fun m hm hm0 => ?_⟩
      calc min r (|m₀| / 2) ≤ |m₀| / 2 := min_le_right _ _
        _ ≤ |m₀| := by linarith
        _ ≤ |m| := hmin m (hfin.mem_toFinset.2 ⟨hm, hm0⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine ⟨r, hr, le_rfl, fun m hm hm0 => ?_⟩
      have : m ∈ w.marks \ {0} := ⟨hm, hm0⟩
      rw [hempty] at this
      exact this.elim
  obtain ⟨r', hr', hr'r, hno_mark⟩ := hex_r'
  refine ⟨r', hr', fun u hu hu0 => ?_, fun u hu hu0 hm => ?_⟩
  · -- By `N42_1WordField.word_mean`, `(g.steps.word k x θ).mean k z = g.steps.mean (z + x) + θ * chi k` on `H`.
    have hu_not_mark : u ∉ w.marks := fun hm => by
      have hle := hno_mark u hm hu0
      have hlt : |u| < r' := abs_lt.2 hu
      linarith
    have hu_in_r : u ∈ Ioo (-r) r := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmean_eq := N42_1WordField.word_mean hvalid hk x θ
    have hw_spec : InteractingSLE.IsBoundedHarmonicExtension (w.heights k) w.marks (w.mean k) := by
      obtain ⟨f, hf, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
        k w.ρL w.ρR w.xL w.xR
      exact Classical.epsilon_spec ⟨f, hf⟩
    have hg_spec := N42_1WordField.steps_mean_spec hvalid
    have hlim_w : Tendsto (w.mean k) (𝓝[H] (u : ℂ)) (𝓝 (w.heights k u)) :=
      hw_spec.2.2 u hu_not_mark
    have hlim_g : Tendsto (fun z : ℂ => g.steps.mean (z + x) + θ * chi k) (𝓝[H] (u : ℂ))
        (𝓝 (if u < 0 then -lam k else lam k)) := by
      have hlim_val : Tendsto (fun z : ℂ => g.steps.mean (z + x)) (𝓝[H] (u : ℂ))
          (𝓝 (g.steps.value (x + u))) := by
        have hopen_u : IsOpen (Ioo (-r') r' \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
        have hconst_c : ∀ v ∈ Ioo (-r') r' \ {0}, (v < 0 ↔ u < 0) →
            w.heights k v = w.heights k u := by
          intro v hv hsign
          unfold Word.heights
          by_cases hlt : u < 0
          · have hvlt : v < 0 := hsign.2 hlt
            simp only [InteractingSLE.forceBoundaryData, if_pos hlt, if_pos hvlt]
            have hsum_eq : ∀ y ∈ Ioo (-r') 0,
                (∑ i ∈ Finset.univ.filter (fun i => y < w.xL i), w.ρL i) =
                ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ w.xL i), w.ρL i := fun y hy => by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hyi
                by_contra hneg; push_neg at hneg
                have hge := hno_mark (w.xL i) (by
                  rw [Word.marks, InteractingSLE.forceJumpSet]; right; left; exact ⟨i, rfl⟩) hneg.ne
                rw [abs_of_neg hneg] at hge; linarith [hy.1]
              · intro h0; linarith [hy.2]
            rw [hsum_eq v ⟨hv.1.1, hvlt⟩, hsum_eq u ⟨hu.1, hlt⟩]
          · have hvgt : ¬ v < 0 := fun h => hlt (hsign.1 h)
            have hv0 : v ≠ 0 := hv.2
            simp only [InteractingSLE.forceBoundaryData, if_neg hlt, if_neg hvgt]
            have hsum_eq : ∀ y ∈ Ioo 0 r',
                (∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ y), w.ρR i) =
                ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ 0), w.ρR i := fun y hy => by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hyi
                by_contra hpos; push_neg at hpos
                have hge := hno_mark (w.xR i) (by
                  rw [Word.marks, InteractingSLE.forceJumpSet]; right; right; exact ⟨i, rfl⟩) hpos.ne'
                rw [abs_of_pos hpos] at hge; linarith [hy.2]
              · intro h0; linarith [hy.1]
            have hupos : 0 < u := lt_of_le_of_ne (not_lt.1 hlt) hu0.symm
            have hvpos : 0 < v := lt_of_le_of_ne (not_lt.1 hvgt) hv0.symm
            rw [hsum_eq v ⟨hvpos, hv.1.2⟩, hsum_eq u ⟨hupos, hu.2⟩]
        -- Pick a point `v` on the same side of `0` in `Ioo (-r') r' \ {0}` with `x + v ∉ g.steps.changes`.
        have hex_v : ∃ v ∈ Ioo (-r') r' \ {0}, (v < 0 ↔ u < 0) ∧ x + v ∉ (g.steps.changes : Set ℝ) := by
          let Iside : Set ℝ := if u < 0 then Ioo (-r') 0 else Ioo 0 r'
          have hinf : Iside.Infinite := by
            by_cases hlt : u < 0
            · simp only [Iside, if_pos hlt]; exact Set.Ioo_infinite (neg_lt_zero.2 hr')
            · simp only [Iside, if_neg hlt]; exact Set.Ioo_infinite hr'
          have hfin_shift : ((fun t : ℝ => t - x) '' (g.steps.changes : Set ℝ)).Finite :=
            g.steps.changes.finite_toSet.image _
          obtain ⟨v, hvI, hv_not⟩ := (hinf.diff hfin_shift).nonempty
          refine ⟨v, ?_, ?_, ?_⟩
          · by_cases hlt : u < 0
            · simp only [Iside, if_pos hlt] at hvI
              exact ⟨⟨hvI.1, hvI.2.trans hr'⟩, hvI.2.ne⟩
            · simp only [Iside, if_neg hlt] at hvI
              exact ⟨⟨(neg_lt_zero.2 hr').trans hvI.1, hvI.2⟩, hvI.1.ne'⟩
          · by_cases hlt : u < 0
            · simp only [Iside, if_pos hlt] at hvI; simp [hlt, hvI.2]
            · simp only [Iside, if_neg hlt] at hvI; simp [hlt, not_lt_of_gt hvI.1]
          · intro hm
            exact hv_not ⟨x + v, hm, by ring⟩
        obtain ⟨v, hv, hsign, hv_nc⟩ := hex_v
        have hlim_v1 : Tendsto (w.mean k) (𝓝[H] (v : ℂ)) (𝓝 (w.heights k v)) :=
          hw_spec.2.2 v (fun hm => by
            have hle := hno_mark v hm hv.2
            have hlt : |v| < r' := abs_lt.2 hv.1
            linarith)
        have hlim_v2 : Tendsto (fun z : ℂ => g.steps.mean (z + x) + θ * chi k) (𝓝[H] (v : ℂ))
            (𝓝 (g.steps.value (x + v) + θ * chi k)) := by
          have hshift : Tendsto (fun z : ℂ => z + (x : ℂ)) (𝓝[H] (v : ℂ)) (𝓝[H] ((x + v : ℝ) : ℂ)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have hcont : Continuous (fun z : ℂ => z + (x : ℂ)) := continuous_id.add continuous_const
              have heq : (v : ℂ) + (x : ℂ) = ((x + v : ℝ) : ℂ) := by push_cast; ring
              rw [← heq]
              exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with z hz
              change 0 < (z + (x : ℂ)).im
              rw [Complex.add_im, Complex.ofReal_im, add_zero]
              exact hz
          exact ((hg_spec.2.2 (x + v) hv_nc).comp hshift).add_const _
        have hlim_v1' : Tendsto (fun z : ℂ => g.steps.mean (z + x) + θ * chi k) (𝓝[H] (v : ℂ))
            (𝓝 (w.heights k v)) :=
          hlim_v1.congr' (eventually_nhdsWithin_of_forall fun z hz => hmean_eq hz)
        haveI : (𝓝[H] (v : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot v
        have hval_eq := tendsto_nhds_unique hlim_v1' hlim_v2
        have hval_v := hval v ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩ hv.2
        have hval_u := hval u hu_in_r hu0
        have hcond_eq : (if v < 0 then -lam k else lam k) = if u < 0 then -lam k else lam k := by
          by_cases hlt : u < 0
          · rw [if_pos hlt, if_pos (hsign.2 hlt)]
          · rw [if_neg hlt, if_neg (fun h => hlt (hsign.1 h))]
        have hgu_eq : g.steps.value (x + u) = g.steps.value (x + v) := by
          rw [hval_u, hval_v, hcond_eq]
        have hwu : w.heights k u = g.steps.value (x + u) + θ * chi k := by
          rw [← hconst_c v hv hsign, hval_eq, hgu_eq]
        -- Now transfer via `hlim_w` and `hmean_eq`!
        have hlim_u' : Tendsto (fun z : ℂ => g.steps.mean (z + x) + θ * chi k) (𝓝[H] (u : ℂ))
            (𝓝 (g.steps.value (x + u) + θ * chi k)) :=
          (hwu ▸ hlim_w).congr' (eventually_nhdsWithin_of_forall fun z hz => hmean_eq hz)
        simpa using hlim_u'.sub_const (θ * chi k)
      have hval_u := hval u hu_in_r hu0
      simpa [hval_u] using hlim_val.add_const (θ * chi k)
    have hlim_w' : Tendsto (fun z : ℂ => g.steps.mean (z + x) + θ * chi k) (𝓝[H] (u : ℂ))
        (𝓝 (w.heights k u)) :=
      hlim_w.congr' (eventually_nhdsWithin_of_forall fun z hz => hmean_eq hz)
    haveI : (𝓝[H] (u : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u
    exact tendsto_nhds_unique hlim_w' hlim_g
  · exact (abs_lt.2 hu).not_ge (hno_mark u hm hu0)

theorem freeAt_word_cum_zero {g : GatePair} {k x θ : ℝ} (hk : 0 < k)
    (hvalid : g.steps.valid) (hfree : g.freeAt k x θ) :
    (g.steps.word k x θ).cum .left 0 = 0 ∧ (g.steps.word k x θ).cum .right 0 = 0 := by
  obtain ⟨r, hr, hht, hnom⟩ := freeAt_word_heights hk hvalid hfree
  let w := g.steps.word k x θ
  have hlam : lam k ≠ 0 := (N4_3.lam_pos hk).ne'
  have hL : w.cum .left 0 = 0 := by
    have hu := hht (-(r / 2)) ⟨by linarith, by linarith⟩ (by linarith)
    unfold Word.heights InteractingSLE.forceBoundaryData at hu
    simp only [show -(r / 2) < 0 by linarith, ↓reduceIte] at hu
    have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i => -(r / 2) < w.xL i), w.ρL i) = w.cum .left 0 := by
      have hord := N5_2.word_ordered g.steps k x θ
      unfold Word.cum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle0 : w.xL i ≤ 0 := hord.2.1 i
      change (if -(r / 2) < w.left[↑i].1 then w.left[↑i].2 else 0) =
        if |w.left[↑i].1| ≤ 0 then w.left[↑i].2 else 0
      simp only [abs_nonpos_iff]
      by_cases h0 : w.left[↑i].1 = 0
      · rw [if_pos (by linarith : -(r / 2) < w.left[↑i].1), if_pos h0]
      · have hnot1 : ¬ -(r / 2) < w.left[↑i].1 := fun hlt =>
          hnom (w.xL i) ⟨by change -r < w.left[↑i].1; linarith,
            by change w.left[↑i].1 < r; change w.left[↑i].1 ≤ 0 at hle0; linarith⟩ h0 (by
            rw [Word.marks, InteractingSLE.forceJumpSet]; right; left; exact ⟨i, rfl⟩)
        rw [if_neg hnot1, if_neg h0]
    have hu' : -lam k * (1 + (g.steps.word k x θ).cum .left 0) = -lam k := by
      have h1 : ∑ i ∈ Finset.univ.filter (fun i => -(r / 2) < (g.steps.word k x θ).xL i),
          (g.steps.word k x θ).ρL i = (g.steps.word k x θ).cum .left 0 := hsum_eq
      rw [h1] at hu
      rw [show lam k = Real.pi / Real.sqrt k from rfl] at hu ⊢
      exact hu
    nlinarith [N4_3.lam_pos hk]
  have hR : w.cum .right 0 = 0 := by
    have hu := hht (r / 2) ⟨by linarith, by linarith⟩ (by linarith)
    unfold Word.heights InteractingSLE.forceBoundaryData at hu
    simp only [show ¬ r / 2 < 0 by linarith, ↓reduceIte] at hu
    have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ r / 2), w.ρR i) = w.cum .right 0 := by
      have hord := N5_2.word_ordered g.steps k x θ
      unfold Word.cum
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hge0 : 0 ≤ w.xR i := hord.2.2.2 i
      change (if w.right[↑i].1 ≤ r / 2 then w.right[↑i].2 else 0) =
        if |w.right[↑i].1| ≤ 0 then w.right[↑i].2 else 0
      simp only [abs_nonpos_iff]
      by_cases h0 : w.right[↑i].1 = 0
      · rw [if_pos (by linarith : w.right[↑i].1 ≤ r / 2), if_pos h0]
      · have hnot1 : ¬ w.right[↑i].1 ≤ r / 2 := fun hle =>
          hnom (w.xR i) ⟨by change -r < w.right[↑i].1; change 0 ≤ w.right[↑i].1 at hge0; linarith,
            by change w.right[↑i].1 < r; linarith⟩ h0 (by
            rw [Word.marks, InteractingSLE.forceJumpSet]; right; right; exact ⟨i, rfl⟩)
        rw [if_neg hnot1, if_neg h0]
    have hu' : lam k * (1 + (g.steps.word k x θ).cum .right 0) = lam k := by
      have h1 : ∑ i ∈ Finset.univ.filter (fun i => (g.steps.word k x θ).xR i ≤ r / 2),
          (g.steps.word k x θ).ρR i = (g.steps.word k x θ).cum .right 0 := hsum_eq
      rw [h1] at hu
      rw [show lam k = Real.pi / Real.sqrt k from rfl] at hu ⊢
      exact hu
    nlinarith [N4_3.lam_pos hk]
  exact ⟨hL, hR⟩

theorem freeAt_word_ready {g : GatePair} {k x θ : ℝ} (hk : 0 < k)
    (hvalid : g.steps.valid) (hfree : g.freeAt k x θ) :
    (g.steps.word k x θ).ready := by
  have hord := N5_2.word_ordered g.steps k x θ
  obtain ⟨hL, hR⟩ := freeAt_word_cum_zero hk hvalid hfree
  refine ⟨hord, ?_⟩
  unfold InteractingSLE.ForceWord.ThresholdCondition
  have hsumL : (∑ i ∈ Finset.univ.filter (fun i => (g.steps.word k x θ).xL i = 0),
      (g.steps.word k x θ).ρL i) = (g.steps.word k x θ).cum .left 0 := by
    unfold Word.cum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if ((g.steps.word k x θ).left.get i).1 = 0 then ((g.steps.word k x θ).left.get i).2 else 0) =
      if |((g.steps.word k x θ).left.get i).1| ≤ 0 then ((g.steps.word k x θ).left.get i).2 else 0
    simp only [abs_nonpos_iff]
  have hsumR : (∑ i ∈ Finset.univ.filter (fun i => (g.steps.word k x θ).xR i = 0),
      (g.steps.word k x θ).ρR i) = (g.steps.word k x θ).cum .right 0 := by
    unfold Word.cum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if ((g.steps.word k x θ).right.get i).1 = 0 then ((g.steps.word k x θ).right.get i).2 else 0) =
      if |((g.steps.word k x θ).right.get i).1| ≤ 0 then ((g.steps.word k x θ).right.get i).2 else 0
    simp only [abs_nonpos_iff]
  rw [hsumL, hsumR, hL, hR]
  norm_num

/-! ### Almost-sure simplicity and finiteness on `Ico 0 1` for `Steps.line` -/

theorem ae_steps_line_simple {g : GatePair} {k x θ : ℝ} (hk : flowing k)
    (hvalid : g.steps.valid) (hfree : g.freeAt k x θ) :
    ∀ᵐ h ∂g.steps.law,
      let c := g.steps.line k x θ h
      c.Simple ∧ c.start = realPt x ∧ c.trace ⊆ closure half ∧
        ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := by
  have hready := freeAt_word_ready hk.1 hvalid hfree
  let w := g.steps.word k x θ
  have hflow_meas : Measurable (InteractingSLE.Exist.flowField x (θ * chi k)) :=
    InteractingSLE.Exist.measurable_flowField x (θ * chi k)
  have hflow_law : g.steps.law.map (InteractingSLE.Exist.flowField x (θ * chi k)) = w.field k :=
    N42_1WordField.word_flow_field_law hvalid hk.1 x θ
  have hgraph_law := N5_4.hasLawOn_graphPath hk.1 hready.1
  -- On `stageLaw k w`, `a.path` is simple, starts at `pt 0`, lies in `closure half`, and is finite on `Ico 0 1`
  -- by `N4_6ClockAlive.exists_alive_time_of_run`.
  have hstage_finite : ∀ᵐ c ∂chordal k w, ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := by
    have hν : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hready.1)
    rw [N3_2.chordal_eq hk.1 hready.1 hν]
    have hae_path := PathMeasurable.aemeasurable_path hk.1 hready.1
    rw [ae_map_iff hae_path]
    · obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hν
      have hgen_ν : ∀ᵐ a ∂stageLaw k w, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 := by
        have hgen_c := N4_6Gen.ae_gen_of_coupled (Classical.epsilon_spec (n2_3.1 k hk.1 w hready.1).1.exists)
        have hfst := N15_6.coupled_fst hk.1 hready.1
        have h1 : ∀ᵐ a ∂(coupled k w).map Prod.fst, a ∈ N4_6Gen.Gen :=
          (ae_map_iff measurable_fst.aemeasurable N4_6Gen.measurableSet_gen).2 hgen_c
        rw [hfst] at h1
        exact h1.mono fun a ha => ⟨N4_6Gen.generated_of_mem ha, ha.1.1.1, ha.1.2.1⟩
      filter_upwards [hgen_ν, N6_2Assembly.ae_life_pos ⟨hk.1, hk.2.le⟩ hready] with a ⟨hga, hWa, h0a⟩ hl
      intro t ht
      obtain ⟨j, -, -, hjt⟩ := N4_6LandingDensity.exists_alive_time_of_run hga hWa h0a hl ht
      rw [hjt]
      exact OnePoint.coe_ne_infty _
    · letI := CurveBorel.sphMetric
      letI := CurveBorel.sph_secondCountable
      letI := PathMeasurable.sph_borel
      have heq : {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole} =
          ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)},
            {c : Curve | 1 / ((m : ℝ) + 1) ≤ dist (c.run q.1) pole} := by
        ext c
        simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
        constructor
        · intro hall n
          have hcomp : IsCompact (Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))) := isCompact_Icc
          have hne : (Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))).Nonempty := ⟨0, le_rfl, by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith⟩
          have hcont : ContinuousOn (fun t => dist (c.run t) pole) (Icc 0 (1 - 1 / ((n : ℝ) + 2))) :=
            ((N17_2Window.continuous_run c).dist continuous_const).continuousOn
          obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
          have ht₀_lt : t₀ < 1 := ht₀.2.trans_lt (by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith)
          have hpos : 0 < dist (c.run t₀) pole :=
            dist_pos.2 (hall t₀ ⟨ht₀.1, ht₀_lt⟩)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
          exact ⟨m, fun q => hm.le.trans (hmin ⟨q.2.1, q.2.2⟩)⟩
        · intro h t ht hpol
          have h1t : 0 < 1 - t := sub_pos.2 ht.2
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1t
          have ht_le : t ≤ 1 - 1 / ((n : ℝ) + 2) := by
            have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
              one_div_lt_one_div_of_lt (by positivity) (by linarith)
            linarith
          obtain ⟨m, hm⟩ := h n
          have hcont : Continuous (fun r => dist (c.run r) pole) :=
            (N17_2Window.continuous_run c).dist continuous_const
          have hzero : dist (c.run t) pole = 0 := by rw [hpol, dist_self]
          have hopen := (hcont.tendsto t).eventually (Iio_mem_nhds (show dist (c.run t) pole < 1 / ((m : ℝ) + 1) by
            rw [hzero]; positivity))
          obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.1 hopen
          let a := max 0 (t - δ / 2)
          let b := min (1 - 1 / ((n : ℝ) + 2)) (t + δ / 2)
          have hab : a < b := by
            have h0lt : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
              have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
                rw [div_lt_one (by positivity)]; linarith
              linarith
            dsimp [a, b]
            simp only [max_lt_iff, lt_min_iff]
            exact ⟨⟨h0lt, by linarith [ht_le, hδ]⟩, ⟨by linarith [ht.1, hδ], by linarith [hδ]⟩⟩
          obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
          have hq_mem : (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) :=
            ⟨(le_max_left _ _).trans hqa.le, hqb.le.trans (min_le_left _ _)⟩
          have hq_dist : dist (q : ℝ) t < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor
            · linarith [(le_max_right _ _).trans_lt hqa]
            · linarith [hqb.trans_le (min_le_right _ _)]
          have hlt_m := hδ_ball hq_dist
          have hge_m := hm ⟨q, hq_mem⟩
          linarith
      rw [heq]
      refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
      exact measurableSet_le measurable_const
        (((continuous_id.dist (continuous_const (y := pole))).measurable).comp (N1_1.measurable_run q.1))
  have hbase : ∀ᵐ c ∂chordal k w, c.Simple ∧ c.start = pt 0 ∧ c.trace ⊆ closure half ∧
      ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := by
    filter_upwards [N5_2.ae_chordal_simple_ready hk hready, N15_1.ae_start_ready hk.1 hready,
      N3_2.ae_trace hk.1 hready.1, hstage_finite] with c h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [← hgraph_law.2] at hbase
  have hbase_field := ae_of_ae_map hgraph_law.1 hbase
  rw [← hflow_law] at hbase_field
  have hbase_g := ae_of_ae_map hflow_meas.aemeasurable hbase_field
  filter_upwards [hbase_g] with h hh
  obtain ⟨hsimp, hst, htr, hfin⟩ := hh
  let c0 := graphPath k w (InteractingSLE.Exist.flowField x (θ * chi k) h)
  have hline_eq : g.steps.line k x θ h = c0.map (translate x) := by
    change (graphPath k w (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)).map (translate x) =
      (graphPath k w (InteractingSLE.Exist.flowField x (θ * chi k) h)).map (translate x)
    rw [N42_1Translation.pullAdd_translate x (θ * chi k) h]
  change (g.steps.line k x θ h).Simple ∧ (g.steps.line k x θ h).start = realPt x ∧
    (g.steps.line k x θ h).trace ⊆ closure half ∧ ∀ t ∈ Ico (0 : ℝ) 1, (g.steps.line k x θ h).run t ≠ pole
  rw [hline_eq]
  have hct := N5_2.continuous_translate x
  have htr_eq := N19_2.trace_map_eq (c := c0) htr hct.continuousOn
  have htrans_inv : ∀ z : Sph, translate (-x) (translate x z) = z := fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change OnePoint.some (w + (x : ℂ) + (-(x : ℂ))) = OnePoint.some w
      congr 1; ring
  have hmap_eq := N17_2Chart.map_eq isCompact_univ (subset_univ _) hct.continuousOn (c := c0)
  have hsimp_map : (c0.map (translate x)).Simple := by
    rw [hmap_eq]
    refine N4_5B.simple_ofRaw fun u v he => ?_
    change translate x (c0.rep u) = translate x (c0.rep v) at he
    have he' : c0.rep u = c0.rep v := by
      have := congrArg (translate (-x)) he
      simpa [htrans_inv] using this
    exact Subtype.ext (hsimp u.2 v.2 (by rwa [N17_2Chart.run_coe, N17_2Chart.run_coe]))
  refine ⟨hsimp_map, ?_, ?_, ?_⟩
  · rw [hmap_eq, N4_3Rep.start_ofRaw]
    show translate x (c0.rep 0) = realPt x
    rw [← N17_2Chart.run_coe, show c0.run (0 : unitInterval) = c0.start from rfl, hst]
    simp [translate, atInfinity, realPt, pt]
  · rw [htr_eq]
    rintro _ ⟨z, hz, rfl⟩
    have hmaps_half : MapsTo (translate x) half half := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w + (x : ℂ), N5_2L.add_real_mem hw x, rfl⟩
    exact hmaps_half.closure hct (htr hz)
  · intro t ht hpol
    have hmem : pole ∈ (c0.map (translate x)).trace := hpol ▸ N9_8.run_mem_trace _ t
    rw [htr_eq] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    have hz_pole : z = pole := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe w => exact absurd hze (OnePoint.coe_ne_infty _)
    rw [hz_pole] at hz
    obtain ⟨u, hu, hcu⟩ := hz
    have hu1 : u = 1 := by
      by_contra hu1
      exact hfin u ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩ hcu
    have hfin_map : (c0.map (translate x)).finish = pole := by
      rw [hmap_eq, N4_3Rep.finish_ofRaw]
      show translate x (c0.rep 1) = pole
      rw [← N17_2Chart.run_coe, show ((1 : unitInterval) : ℝ) = u from hu1.symm, hcu]
      rfl
    exact ht.2.ne (hsimp_map ⟨ht.1, ht.2.le⟩ unitInterval.one_mem (hpol.trans hfin_map.symm))

/-! ### Countable corridor transfer for `sideGraph` and `gateOrder` -/

/-- If `g.steps.law` has countably many measurable corridor events `E_n` covering all
`gateContacts` a.s., and on each `E_n` there is a countable family `(B_{n,j}, R_{n,j})`
whose observations are `AEMeasurable`, `≪ L`, a.s. valid on `E_n ∩ B_{n,j}`, and cover
all contacts witnessed on `E_n`, then the flattened countable family witnesses `g.sideGraph k e`. -/
theorem sideGraph_of_countable_blocks {k : ℝ} {e : Side} {g : GatePair}
    (hrec : Recovers (localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)))
      Prod.snd Prod.fst)
    {ι : Type} [Countable ι]
    (B : ι → Set HField) (R : ι → HField → RecordCap)
    (hB : ∀ i, MeasurableSet (B i))
    (hobs : ∀ i,
      let μ := g.steps.law.restrict (B i)
      let obs := fun h => ((R i h).segment (g.second k h), (R i h).field k g.β h)
      AEMeasurable obs μ ∧
      μ.map obs ≪ localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) ∧
      ∀ᵐ h ∂μ, (R i h).valid e (g.first k h) (g.second k h))
    (hcov : ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      ∃ i, h ∈ B i ∧ (R i h).covers (g.first k h) (g.second k h) p.1 p.2) :
    g.sideGraph k e := by
  refine ⟨hrec, ?_⟩
  by_cases hne : Nonempty ι
  · obtain ⟨φ, hφ⟩ := exists_surjective_nat ι
    refine ⟨fun n => B (φ n), fun n => R (φ n), fun n => ⟨hB (φ n), hobs (φ n)⟩, ?_⟩
    filter_upwards [hcov] with h hh p hp
    obtain ⟨i, hiB, hicov⟩ := hh p hp
    obtain ⟨n, rfl⟩ := hφ i
    exact ⟨n, hiB, hicov⟩
  · -- Empty `ι` means a.s. no contacts exist at all; take `B n = ∅`.
    refine ⟨fun _ => ∅, fun _ _ => ⟨⟨2, id, fun _ _ => 0⟩, fun _ => 0, 0, 0, 0⟩, fun _ => ?_, ?_⟩
    · refine ⟨MeasurableSet.empty, ?_, ?_, ?_⟩
      · simp [Measure.restrict_empty]
      · simp [Measure.restrict_empty]
      · simp [Measure.restrict_empty]
    · filter_upwards [hcov] with h hh p hp
      obtain ⟨i, -, -⟩ := hh p hp
      exact (hne ⟨i⟩).elim

end IGBlueprint.Lib.N27_4
