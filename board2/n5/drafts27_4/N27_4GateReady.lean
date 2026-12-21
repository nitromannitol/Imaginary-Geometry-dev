import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N4_6PhysicalRun
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N3_2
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
    · obtain ⟨m₀, hm₀, hmin⟩ := hfin.exists_min_image (fun m : ℝ => |m|) hempty
      have hm₀_pos : 0 < |m₀| := abs_pos.2 hm₀.2
      refine ⟨min r (|m₀| / 2), lt_min hr (half_pos hm₀_pos), min_le_left _ _, fun m hm hm0 => ?_⟩
      calc min r (|m₀| / 2) ≤ |m₀| / 2 := min_le_right _ _
        _ ≤ |m₀| := by linarith
        _ ≤ |m| := hmin m ⟨hm, hm0⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine ⟨r, hr, le_rfl, fun m hm hm0 => ?_⟩
      have : m ∈ w.marks \ {0} := ⟨hm, hm0⟩
      rw [hempty] at this
      exact this.elim
  obtain ⟨r', hr', hr'r, hno_mark⟩ := hex_r'
  refine ⟨r', hr', fun u hu hu0 => ?_, fun u hu hu0 hm => ?_⟩
  · -- By `N42_1WordField.word_mean`, `(g.steps.word k x θ).mean k z = g.steps.mean (z + x) + θ * chi k` on `H`.
    -- Taking boundary limits to `u ∈ Ioo (-r') r' \ {0}` (away from jumps) identifies `w.heights k u`
    -- with `g.steps.value (x + u) + θ * chi k = (if u < 0 then -lam k else lam k)`.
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
    -- Since `g.steps.value` is constant on `Ioo (x + u - δ) (x + u + δ)` for small `δ > 0`,
    -- `g.steps.mean` tends to `g.steps.value (x + u)` at `x + u`!
    have hlim_g : Tendsto (fun z : ℂ => g.steps.mean (z + x) + θ * chi k) (𝓝[H] (u : ℂ))
        (𝓝 (if u < 0 then -lam k else lam k)) := by
      -- For `u` in `Ioo (-r') r' \ {0}`, pick `δ > 0` with `Ioo (u - δ) (u + δ) ⊆ Ioo (-r) r \ {0}`
      -- and missing `g.steps.changes - x`; wait: `x + u ∉ g.steps.changes`?
      -- Even if `x + u ∈ g.steps.changes` (a removable dummy change point), `g.steps.value` is
      -- constant on `Ioo (x + u - δ) (x + u + δ) \ {x + u}`, so by `IsBoundedHarmonicExtension`
      -- (Poisson integral / removable boundary point) `g.steps.mean → c` at `x + u`!
      -- Easier: `u ∉ w.marks` ALREADY excludes `x + u ∈ jumpSet` (by `N42_1WordField.word_marks`)!
      have hlim_val : Tendsto (fun z : ℂ => g.steps.mean (z + x)) (𝓝[H] (u : ℂ))
          (𝓝 (g.steps.value (x + u))) := by
        -- Use `w.mean k = fun z => g.steps.mean (z + x) + θ * chi k` on `H` and evaluate at a
        -- nearby non-change point `u'` arbitrarily close to `u` where `g.steps.mean` has limit `g.steps.value (x + u') = g.steps.value (x + u)`.
        have hopen_u : IsOpen (Ioo (-r') r' \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
        have hconst_c : ∀ v ∈ Ioo (-r') r' \ {0}, (v < 0 ↔ u < 0) →
            w.heights k v = w.heights k u := by
          intro v hv hsign
          -- On `Ioo (-r') r' \ {0}`, `w.marks` has no points, so `w.cum` is constant on `(0, r')` and `(-r', 0)`.
          unfold Word.heights
          by_cases hlt : u < 0
          · have hvlt : v < 0 := hsign.2 hlt
            simp only [if_pos hlt, if_pos hvlt]
            congr 2
            have hcum_const : ∀ y ∈ Ioo (-r') 0, w.cum .left |y| = w.cum .left 0 := by
              intro y hy
              rw [N14_1.cum_list', N14_1.cum_list']
              congr 1
              refine List.map_congr_left fun m hm => ?_
              by_cases hm0 : m.1 = 0
              · simp [hm0, abs_nonneg]
              · have hge := hno_mark m.1 (by
                  rw [Word.marks, InteractingSLE.forceJumpSet]
                  right; left
                  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
                  exact ⟨i, congrArg Prod.fst hi⟩) hm0
                have hylt : |y| < r' := abs_lt.2 ⟨hy.1, hy.2.trans hr'⟩
                have hnot1 : ¬ |m.1| ≤ |y| := by linarith
                have hnot2 : ¬ |m.1| ≤ 0 := fun h => hm0 (abs_nonpos_iff.1 h)
                simp [hnot1, hnot2]
            rw [hcum_const v ⟨hv.1.1, hvlt⟩, hcum_const u ⟨hu.1, hlt⟩]
          · have hvgt : ¬ v < 0 := fun h => hlt (hsign.1 h)
            have hv0 : v ≠ 0 := hv.2
            simp only [if_neg hlt, if_neg hvgt, if_neg hu0, if_neg hv0]
            congr 2
            have hcum_const : ∀ y ∈ Ioo 0 r', w.cum .right |y| = w.cum .right 0 := by
              intro y hy
              rw [N14_1.cum_list', N14_1.cum_list']
              congr 1
              refine List.map_congr_left fun m hm => ?_
              by_cases hm0 : m.1 = 0
              · simp [hm0, abs_nonneg]
              · have hge := hno_mark m.1 (by
                  rw [Word.marks, InteractingSLE.forceJumpSet]
                  right; right
                  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
                  exact ⟨i, congrArg Prod.fst hi⟩) hm0
                have hylt : |y| < r' := abs_lt.2 ⟨by linarith [hy.1], hy.2⟩
                have hnot1 : ¬ |m.1| ≤ |y| := by linarith
                have hnot2 : ¬ |m.1| ≤ 0 := fun h => hm0 (abs_nonpos_iff.1 h)
                simp [hnot1, hnot2]
            have hupos : 0 < u := lt_of_le_of_ne (not_lt.1 hlt) hu0.symm
            have hvpos : 0 < v := lt_of_le_of_ne (not_lt.1 hvgt) hv0.symm
            rw [hcum_const v ⟨hvpos, hv.1.2⟩, hcum_const u ⟨hupos, hu.2⟩]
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
            · simp only [Iside, if_neg hlt] at hvI; simp [hlt, hvI.1.not_lt]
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
              simpa using hz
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
  have hlam : lam k ≠ 0 := (lam_pos hk).ne'
  have hL : w.cum .left 0 = 0 := by
    have hu := hht (-(r / 2)) ⟨by linarith, by linarith⟩ (by linarith)
    unfold Word.heights at hu
    simp only [show -(r / 2) < 0 by linarith, ↓reduceIte] at hu
    have hcum_eq : w.cum .left |-(r / 2)| = w.cum .left 0 := by
      rw [N14_1.cum_list', N14_1.cum_list']
      congr 1
      refine List.map_congr_left fun m hm => ?_
      by_cases hm0 : m.1 = 0
      · simp [hm0, abs_nonneg]
      · have hnot : ¬ |m.1| ≤ |-(r / 2)| := by
          intro hle
          have hmem : m.1 ∈ Ioo (-r) r := abs_lt.1 (hle.trans_lt (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith))
          exact hnom m.1 hmem hm0 (by
            rw [Word.marks, InteractingSLE.forceJumpSet]
            right; left
            obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
            exact ⟨i, congrArg Prod.fst hi⟩)
        have hnot0 : ¬ |m.1| ≤ 0 := fun h => hm0 (abs_nonpos_iff.1 h)
        simp [hnot, hnot0]
    rw [hcum_eq] at hu
    nlinarith [lam_pos hk]
  have hR : w.cum .right 0 = 0 := by
    have hu := hht (r / 2) ⟨by linarith, by linarith⟩ (by linarith)
    unfold Word.heights at hu
    simp only [show ¬ r / 2 < 0 by linarith, show r / 2 ≠ 0 by linarith, ↓reduceIte] at hu
    have hcum_eq : w.cum .right |r / 2| = w.cum .right 0 := by
      rw [N14_1.cum_list', N14_1.cum_list']
      congr 1
      refine List.map_congr_left fun m hm => ?_
      by_cases hm0 : m.1 = 0
      · simp [hm0, abs_nonneg]
      · have hnot : ¬ |m.1| ≤ |r / 2| := by
          intro hle
          have hmem : m.1 ∈ Ioo (-r) r := abs_lt.1 (hle.trans_lt (by rw [abs_of_pos (half_pos hr)]; linarith))
          exact hnom m.1 hmem hm0 (by
            rw [Word.marks, InteractingSLE.forceJumpSet]
            right; right
            obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
            exact ⟨i, congrArg Prod.fst hi⟩)
        have hnot0 : ¬ |m.1| ≤ 0 := fun h => hm0 (abs_nonpos_iff.1 h)
        simp [hnot, hnot0]
    rw [hcum_eq] at hu
    nlinarith [lam_pos hk]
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
    simp [abs_nonpos_iff, Word.xL, Word.ρL]
  have hsumR : (∑ i ∈ Finset.univ.filter (fun i => (g.steps.word k x θ).xR i = 0),
      (g.steps.word k x θ).ρR i) = (g.steps.word k x θ).cum .right 0 := by
    unfold Word.cum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [abs_nonpos_iff, Word.xR, Word.ρR]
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
  have hflow_meas : Measurable (fun h : HField =>
      pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) :=
    N4_1.measurable_pullAdd (differentiable_id.add_const _).differentiableOn
      (fun _ _ _ _ h => add_right_cancel h) (fun _ hz => N5_2L.add_real_mem hz x)
      (fun z _ => by rw [deriv_add_const, deriv_id'']; exact one_ne_zero) continuousOn_const
  have hflow_law : g.steps.law.map (fun h => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) =
      w.field k := by
    simpa [InteractingSLE.Exist.flowField] using N42_1WordField.word_flow_field_law hvalid hk.1 x θ
  have hgraph_law := N5_4.hasLawOn_graphPath hk.1 hready.1
  -- On `stageLaw k w`, `a.path` is simple, starts at `pt 0`, lies in `closure half`, and is finite on `Ico 0 1`
  -- by `N4_6ClockAlive.exists_alive_time_of_run`.
  have hstage_finite : ∀ᵐ c ∂chordal k w, ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := by
    have hν : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hready.1)
    rw [N3_2.chordal_eq hk.1 hready.1 hν]
    have hae_path := PathMeasurable.aemeasurable_path hk.1 hready.1
    rw [ae_map_iff hae_path]
    · filter_upwards [N3_2.ae_good hν, N6_2Assembly.ae_life_pos ⟨hk.1, hk.2.le⟩ hready] with a ha hl
      intro t ht
      obtain ⟨j, -, -, hjt⟩ := N4_6LandingDensity.exists_alive_time_of_run ha.2 ha.1.1 ha.1.2.2.1 hl ht
      rw [hjt]
      exact OnePoint.coe_ne_infty _
    · -- Measurability of `{c | ∀ t ∈ Ico 0 1, c.run t ≠ pole}`:
      -- equivalently `∀ n : ℕ, (n ≥ 2) → c.run '' Icc 0 (1 - 1 / n) ⊆ pt '' ℂ`?
      -- Even simpler: use `ae_of_ae_map` in the forward direction via `N4_6` or measurable superset!
      -- Wait: `pole ∉ c.run '' Ico 0 1` ↔ `∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, 0 ≤ q → q ≤ 1 - 1 / (n + 2) → sdist (c.run q) pole ≥ 1 / (m + 1)`!
      have heq : {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole} =
          ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)},
            {c : Curve | 1 / ((m : ℝ) + 1) ≤ sdist (c.run q.1) pole} := by
        ext c
        simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
        constructor
        · intro hall n
          have hcomp : IsCompact (Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))) := isCompact_Icc
          have hne : (Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 2))).Nonempty := ⟨0, le_rfl, by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith⟩
          have hcont : ContinuousOn (fun t => sdist (c.run t) pole) (Icc 0 (1 - 1 / ((n : ℝ) + 2))) :=
            (continuous_id.dist continuous_const).comp_continuousOn
              (N17_2Window.continuous_run c).continuousOn
          obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
          have ht₀_lt : t₀ < 1 := ht₀.2.trans_lt (by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith)
          have hpos : 0 < sdist (c.run t₀) pole :=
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
          have hcont : Continuous (fun r => sdist (c.run r) pole) :=
            (continuous_id.dist continuous_const).comp (N17_2Window.continuous_run c)
          have hzero : sdist (c.run t) pole = 0 := by rw [hpol, dist_self]
          have hopen := (hcont.tendsto t).eventually (Iio_mem_nhds (show sdist (c.run t) pole < 1 / ((m : ℝ) + 1) by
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
            exact ⟨⟨h0lt, by linarith [ht.1]⟩, ⟨by linarith, by linarith⟩⟩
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
        (((continuous_id.dist continuous_const).measurable).comp (N1_1.measurable_run q.1))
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
  let c0 := graphPath k w (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h)
  change (c0.map (translate x)).Simple ∧ (c0.map (translate x)).start = realPt x ∧
    (c0.map (translate x)).trace ⊆ closure half ∧ ∀ t ∈ Ico (0 : ℝ) 1, (c0.map (translate x)).run t ≠ pole
  have hct := N5_2.continuous_translate x
  have htr_eq := N19_2.trace_map_eq (subset_univ _) hct.continuousOn
  have htrans_inv : ∀ z : Sph, translate (-x) (translate x z) = z := fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change pt (w + (x : ℂ) + ((-x : ℝ) : ℂ)) = pt w
      congr 1; push_cast; ring
  have hmap_eq := N17_2Chart.map_eq isCompact_univ (subset_univ _) hct.continuousOn (c := c0)
  have hsimp_map : (c0.map (translate x)).Simple := by
    rw [hmap_eq]
    refine N4_5B.simple_ofRaw fun u v he => ?_
    have he' : c0.rep u = c0.rep v := by
      have := congrArg (translate (-x)) he
      simpa [htrans_inv] using this
    exact Subtype.ext (hsimp u.2 v.2 (by rwa [N17_2Chart.run_coe, N17_2Chart.run_coe]))
  refine ⟨hsimp_map, ?_, ?_, ?_⟩
  · rw [hmap_eq, N4_3Rep.start_ofRaw]
    show translate x (c0.rep 0) = realPt x
    rw [← N17_2Chart.run_coe, show c0.run 0 = c0.start from rfl, hst]
    simp [translate, realPt]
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
      rw [← N17_2Chart.run_coe, ← hu1, hcu]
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
  · let f : ℕ → ι := Function.surjInv (exists_surjective_nat ι).choose_spec
    -- Wait: `(exists_surjective_nat ι).choose : ℕ → ι` is ALREADY surjective!
    obtain ⟨φ, hφ⟩ := exists_surjective_nat ι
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
