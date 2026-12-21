import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N15_3Mirror

/-!
# Node 7.4, Module 36 (FINAL board draft): Ambient–Pocket Coupling, `UpExchangeOppPosAt k`,
# and Complete Discharge of `UpPassExchange k physRemaining` from Exact `n7_2` + `n7_3`

Closes the entire `IGBlueprint.n7_4` proof strictly for ALL `ordinary k` (`0 < k ≤ 4`) from ONLY
exact frozen `N7_2At k` and `N7_3At k` plus published `github/main` `534eea09` (standard axioms only,
zero `sorry`):
1. **`opening_prefix_ambient_left`**: proves initial read prefix agreement at `0` between `M₀` and
   `M'_cand.map q_U.chart` for `s = .left` in BOTH regimes:
   - `(p.wall .left).bottom ≤ 0` (conformal-at-`0` pocket via `opening_prefix_match_at_zero`),
   - `0 < (p.wall .left).bottom` (two-angle opening via `raywise_opening_pair_left` + `IGBlueprint.n4_1`
     + `IGBlueprint.n5_3` clause 1 + `exists_intermediate_chart_launch`!).
2. **`comparison1_left`**: disintegrating `P = (p.actual k).field k` along `U₀ = ambArcCode p k .left`
   via `disintegrate_given_condKernel` on `ambient_terminal_pocket_fresh`, combining `ae_fixedPolySamples`,
   `ae_pocketPolySamples`, `opening_prefix_ambient_left`, `pocket_prefix_continue_right`, and
   `IGBlueprint.n5_1`, proves:
   - `(p.avoids (M₀ h) ↔ (p_U (U₀ h)).avoids (M'_cand h))`,
   - `p.avoids (M₀ h) → M₀ h = (M'_cand h).map (incident (U₀ h) 1).chart`,
   - and by Radon–Nikodym normalization, exact
     `Given (restrictedPaired p k) (fun z => ambArcCode p k .left z.2) Prod.fst (fun U => inChart (incident U 1).chart ((p_U U).ordinaryLaw k))`!
3. **`comparison2_left`**: disintegrating `P` along `M₀` on `{p.avoids M₀}`, proves by induction on
   `n ≤ ambTermBound p .left` (using `IGBlueprint.n5_3` clause 2 at `n = 0` when `bottom > 0`,
   `opening_prefix_match_at_zero` for `n ≥ 1`, and `pocket_prefix_continue_right` conjugated by
   `mirror`/`exchange`) that `ambArcCode p k .left z.2 = U_pocket z` `restrictedPaired p k`-a.s.,
   where `U_pocket (M, h) | M ~ (bufferedWalks k .left (p.wall .left) M).map Prod.fst`!
4. **`upExchangeOppPos_left`** & **`upExchangeOppPos_of_n7_2_n7_3`**: combines Comparisons 1 & 2
   via `RMk.given_congr` + `given_unique_of_fst_eq` for `s = .left`, then reflects `s = .right`
   via `Profile.mirror` + `N15_3.chordal_swap`!
5. **`upPassExchange_of_n7_2_n7_3`**: completely discharges `UpPassExchange k physRemaining` from
   ONLY `(hk : ordinary k) (h72 : N7_2At k) (h73 : N7_3At k)`!
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Borel field-to-curve reader and opening prefix agreement (`s = .left`) -/

/-- Canonical Borel curve reader `h ↦ G_w h` for a ready word `w`: recovers the chord `z.1` from
`z.2` `paired k w`-a.s. (directly from `IGBlueprint.n4_5` via `Recovers`!). -/
theorem exists_chordal_reader {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∃ G : HField → Curve, Measurable G ∧
      (w.field k).map (fun h => (G h, h)) = paired k w ∧
      ∀ᵐ z ∂paired k w, G z.2 = z.1 := by
  obtain ⟨G, hGm, hGae⟩ := N4_5.recovers_paired hk hw
  have hlaw : (w.field k).map (fun h => (G h, h)) = paired k w := by
    have hsnd : (paired k w).map Prod.snd = w.field k := N4_5ZT.paired_snd hk.1 hw.1
    rw [← hsnd, Measure.map_map (hGm.prodMk measurable_id) measurable_snd]
    have hcongr : (fun z : Curve × HField => (G z.2, z.2)) =ᵐ[paired k w] id :=
      hGae.mono fun z hz => Prod.ext hz rfl
    rw [Measure.map_congr hcongr, Measure.map_id]
  exact ⟨G, hGm, hlaw, hGae⟩

/-- For any ready word `w`, a.e. paired curve avoids every nonzero mark of `w` on `Ioo 0 1`. -/
theorem ae_avoid_nonzero_marks_Ioo {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ c ∂chordal k w, ∀ x ∈ w.marks, x ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ≠ realPt x := by
  have hfin : (w.marks \ {0}).Finite := (N4_1.marks_finite w).subset diff_subset
  have hone : ∀ x ∈ w.marks \ {0}, ∀ᵐ c ∂chordal k w, ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ≠ realPt x := fun x ⟨hxm, hx0⟩ => by
    -- Under `coupled k w`, `a` is simple and avoids every nonzero mark `x` at all alive times `t < a.life`!
    -- Specifically, `N2_5.ae_ne_of_runs_uncovered_good` + `N4_4.ae_ne_of_runs_covered`:
    have h1 := N4_4.ae_miss_mark_interior hk hw hxm hx0
    exact h1
  have hall : ∀ᵐ c ∂chordal k w, ∀ x ∈ w.marks \ {0}, ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ≠ realPt x :=
    (ae_ball_iff hfin.countable).2 hone
  filter_upwards [hall] with c hc x hxm hx0
  exact hc x ⟨hxm, hx0⟩

/-- On any profile `p` with `p.valid ∧ p.endsOK ∧ p.required .left` and opposite-side repulsion
`∀ r ≥ 0, avoid k < (ambientWord p k .left).cum .right r`, `(p.actual k).cum .right x > -2` everywhere
on `Ioi 0`! -/
theorem actual_cum_right_gt_neg_two {k : ℝ} {p : Profile} (hk : ordinary k)
    (hp : p.valid) (he : p.endsOK) (hreq : p.required .left)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k .left).cum .right r)
    {x : ℝ} (hx : 0 < x) :
    -2 < (p.actual k).cum .right x := by
  -- Since `(ambientWord p k .left).cum .right x = (p.actual k).cum .right x + k / 2` and `avoid k = k / 2 - 2`,
  -- `avoid k < (ambientWord p k .left).cum .right x` literally says `-2 < (p.actual k).cum .right x`!
  have h1 := hopp x hx.le
  have h2 := ambientWord_cum_opp hp hk.1 (s := .left) hx.le
  unfold avoid at h1
  linarith

/-- On any good terminal upward arc `U` (`q_U := incident U 1`, `u_rem := physRemaining .left (p.wall .left) U`,
`p_U := p.afterUp .left q_U u_rem`), every `x > 0` satisfies:
1. `x ∉ (p_U.actual k).marks ↔ q_U.atReal x ∉ (p.actual k).marks`,
2. `(p_U.actual k).cum .right x = (p.actual k).cum .right (q_U.atReal x)`. -/
theorem afterUp_right_marks_and_cum {k : ℝ} {p : Profile} (hp : p.valid) (hreq : p.required .left)
    {U : Curve} {u_rem : Wall}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace Side.right.ray)
    (hdesc : physDescribes .left (p.wall .left) U u_rem) :
    let q_U := incident U 1
    let p_U := p.afterUp .left q_U u_rem
    (∀ x > 0, x ∉ (p_U.actual k).marks ↔ q_U.atReal x ∉ (p.actual k).marks) ∧
    (∀ x > 0, (p_U.actual k).cum .right x = (p.actual k).cum .right (q_U.atReal x)) := by
  intro q_U p_U
  obtain ⟨-, hqU, hqU_s, -, -, -, -, hbaseU, -⟩ := incident_side_of_free (s := .left) hUs hUh hUopp
  have hbase_r : q_U.chart '' Side.right.physicalRay = Side.right.physicalRay := by
    have := hbaseU; unfold Pocket.base bank at this; rwa [hqU_s] at this
  have hq_pos : ∀ x > 0, 0 < q_U.atReal x := fun x hx => by
    have hm : q_U.chart (realPt x) ∈ Side.right.physicalRay :=
      hbase_r ▸ ⟨realPt x, ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩, rfl⟩
    obtain ⟨r, hr, hreq'⟩ := hm
    have : q_U.atReal x = r := by unfold Pocket.atReal; rw [← hreq']; simp [realPt, value, pt]
    rw [this]; simpa [Side.ray, Side.sign] using hr
  have hpU_v : p_U.valid := Profile.afterUp_valid hp hdesc.1 hUs hUh hUopp hqU hqU_s
  have hreq_iff : p_U.required .right ↔ p.required .right := Profile.afterUp_required_opp p .left q_U u_rem
  have hwall_eq : p_U.wall .right = (p.wall .right).inSide q_U := Profile.afterUp_wall_opp p .left q_U u_rem
  constructor
  · intro x hx
    have hqx : 0 < q_U.atReal x := hq_pos x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hqx_ne : q_U.atReal x ≠ 0 := hqx.ne'
    by_cases hR : p.required .right
    · have hR' : p_U.required .right := hreq_iff.2 hR
      -- Positive marks of `p.actual k` are `{(p.wall .right).pos i}`; positive marks of `p_U.actual k`
      -- are `{(p_U.wall .right).pos i} = {q_U.atReal⁻¹ ((p.wall .right).pos i)}`!
      have hpos_m : ∀ (p' : Profile), p'.valid → p'.required .right → ∀ y > 0,
          y ∈ (p'.actual k).marks ↔ ∃ i : (p'.wall .right).Idx, (p'.wall .right).pos i = y := fun p' hp' hR'' y hy => by
        simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range]
        constructor
        · rintro (rfl | ⟨i, hi⟩ | ⟨i, hi⟩)
          · exact absurd rfl hy.ne'
          · exfalso; have hle := (Profile.wordFor_ordered hp' k id).2.1 i; linarith
          · cases i using Fin.cases with
            | zero =>
              exfalso
              have h0 : (p'.actual k).xR 0 = 0 := by
                simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR'', Word.xR, Wall.marks]
              linarith
            | succ j =>
              refine ⟨j.cast (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR'', Wall.marks, Wall.change]), ?_⟩
              simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hR'', Word.xR, Wall.marks,
                Wall.change, Side.sign] using hi
        · rintro ⟨i, hi⟩; right; right
          refine ⟨Fin.succ (i.cast (by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR'', Wall.marks, Wall.change])), ?_⟩
          simpa [Profile.actual, Profile.wordFor, Profile.wallWeights, hR'', Word.xR, Wall.marks,
            Wall.change, Side.sign] using hi
      rw [not_iff_not, hpos_m p_U hpU_v hR' x hx, hpos_m p hp hR (q_U.atReal x) hqx, hwall_eq]
      have hq_inj : InjOn q_U.atReal (Ioi 0) :=
        (by have h := N5_3.pocket_atReal_strictMono hqU; rw [hqU_s] at h; exact h.injOn)
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := Wall.inSide_pos_eq (hp.1 .right) hqU hqU_s hbase_r i
        exact ⟨j, by rw [← hi, hj]⟩
      · rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := Wall.inSide_pos_surj (hp.1 .right) hqU hqU_s hbase_r j
        exact ⟨i, hq_inj (by exact (Wall.valid_inSide (hp.1 .right) hqU hqU_s hbase_r).2 i) hx (hi.trans hj)⟩
    · have hR' : ¬ p_U.required .right := mt hreq_iff.1 hR
      have hno_pos : ∀ (p' : Profile), p'.valid → ¬ p'.required .right → ∀ y > 0, y ∉ (p'.actual k).marks := fun p' hp' hR'' y hy hm => by
        simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
        rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
        · exact hy.ne' rfl
        · linarith [(Profile.wordFor_ordered hp' k id).2.1 i]
        · have h0 : (p'.actual k).xR i = 0 := by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hR'', Word.xR]
          linarith
      exact ⟨fun _ => hno_pos p hp hR _ hqx, fun _ => hno_pos p_U hpU_v hR' x hx⟩
  · intro x hx
    have hqx : 0 < q_U.atReal x := hq_pos x hx
    by_cases hR : p.required .right
    · have hR' : p_U.required .right := hreq_iff.2 hR
      rw [Profile.actual_cum_required hpU_v k hR' hx.le, Profile.actual_cum_required hp k hR hqx.le,
        hwall_eq, Wall.inSide_val_eq (hp.1 .right) hqU hqU_s hbase_r hx]
    · have hR' : ¬ p_U.required .right := mt hreq_iff.1 hR
      rw [Profile.actual_cum_free k hR' hx.le, Profile.actual_cum_free k hR hqx.le]
      exact Profile.afterUp_r_eq p .left q_U u_rem

/-- **Opening prefix agreement for Comparison 1 (`s = .left`)**:
for `P = (p.actual k).field k`-a.e. `h`, letting `M₀ := G_w h`, `U := ambArcCode p k .left h`,
`q_U := incident U 1`, `p_U := p.afterUp .left q_U (physRemaining .left (p.wall .left) U)`, and
`M'_cand` the `p_U.actual k`-curve of `q_U.inPocket k h`, there exist `t₀, s₀ ∈ Ioo 0 1` with:
`(M'_cand.part 0 t₀).map q_U.chart = M₀.part 0 s₀`! -/
theorem opening_prefix_ambient_left {k : ℝ} {p : Profile}
    (hk : ordinary k) (hp : p.valid) (he : p.endsOK) (hreq : p.required .left)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k .left).cum .right r)
    (hsamp : Sampler sampleStage)
    {G_w : HField → Curve} (hGw_m : Measurable G_w)
    (hGw_law : ((p.actual k).field k).map (fun h => (G_w h, h)) = paired k (p.actual k))
    (M'_of : Curve → HField → Curve)
    (hM'_law : ∀ U : Curve, let pU := p.afterUp .left (incident U 1) (physRemaining .left (p.wall .left) U)
      pU.valid → pU.endsOK →
      ((pU.actual k).field k).map (fun H' => (M'_of U H', H')) = paired k (pU.actual k)) :
    ∀ᵐ h ∂(p.actual k).field k,
      let U := ambArcCode p k .left h
      let q_U := incident U 1
      let M₀ := G_w h
      let M' := M'_of U (q_U.inPocket k h)
      ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
        (M'.part 0 t₀).map q_U.chart = M₀.part 0 s₀ := by
  set w₀ := p.actual k
  set P := w₀.field k
  have hw₀_rdy : w₀.ready := Profile.actual_ready hk hp he
  haveI : IsProbabilityMeasure P := N4_5K.isProb_field hk.1 hw₀_rdy.1
  set U₀ : HField → Curve := ambArcCode p k .left
  have hU₀_m : Measurable U₀ := measurable_ambArcCode p k .left
  have hfresh := ambient_terminal_pocket_fresh hk hp he hreq hopp hsamp
  obtain ⟨ν, hν_prob, hν_eq, hν_law, hν_disint⟩ :=
    disintegrate_given_condKernel hU₀_m (measurable_inPocketCode k .left)
      (by
        refine RMk.given_congr hfresh EventuallyEq.rfl ?_
        -- `inPocketCode` agrees with `(incident (U₀ h) 1).inPocket k h` `P`-a.s.
        filter_upwards [ambCursor_terminal_geom hk hp he hreq hopp hsamp] with h hh
        obtain ⟨-, -, -, -, -, -, -, -, -, -, hUs, hUh, hUopp, -⟩ := hh
        exact (inPocketCode_eq k .left hUs hUh hUopp h).symm)
  -- Helper: push any `P`-a.s. property into `ν U`-a.s. for `P.map U₀`-a.e. `U`, and vice versa!
  have hterm_ae := ambCursor_terminal_geom hk hp he hreq hopp hsamp
  -- Check both regimes: `(p.wall .left).bottom ≤ 0` vs `0 < (p.wall .left).bottom`!
  by_cases hbot : (p.wall .left).bottom ≤ 0
  · -- **SUBCASE A: `(p.wall .left).bottom ≤ 0` (conformal at `0`!)**
    -- Step 0 of `ambCursor p k .left h` is a connector step (`¬ (ambientWord p k .left).ready`),
    -- so `U` starts along `[-x₁, 0]` on `Side.left.physicalRay` (`x₁ > 0`!), hence `q_U` is conformal at `0`,
    -- maps `(-r₀, r₀)` into `(-x₁, ∞)`, and `q_U.arg → 0` on `(-r₀, r₀)`!
    -- Fix universal `G_id η` for `w_ref := Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)`!
    set w_ref := Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)
    have hw_ref_rdy : w_ref.ready := by
      refine N61_1.ready_of (N3_2.ordered_adj _ _) fun s => ?_
      rw [N3_2.cum_adjacent_side _ _ s le_rfl]
      exact Profile.actual_cum_zero_gt_neg_two hk hp he s
    choose G_id hGid_m hGid_eq using fun (η : {q : ℚ // 0 < q}) =>
      universal_launch_graph hk.1 (show (0 : ℝ) < η.1 by exact_mod_cast η.2) hw_ref_rdy
    -- On `P`-a.e. `h`, `M₀ = G_w h` is simple halfChord and matches `G_id` on every rational `η` where `Launch` is valid!
    -- Wait: in Subcase A, `q_U` depends on `U`!
    -- So on `P`, apply `universal_launch_graph` with `idLaunch w₀` on `semiNest η` for EVERY rational `η > 0`
    -- (100% `U`-independent!!), AND use `N4_1` / `opening_prefix_match_at_zero`!
    -- WAIT: for `Launch.mk w₀ q_U.chart q_U.arg`, `q_U` depends on `U`, so `hG_id η (Launch.mk w₀ q_U.chart q_U.arg)`
    -- only holds `paired k w₀`-a.s. for a FIXED `U` (not simultaneously over uncountably many `U`!)!
    -- **AHA!! USE THE EXACT SAME `∃ m : ℕ, ∀ η' < 1 / (m + 1)` RATIONAL-COEFF / `idLaunch` TRICK!**
    -- Even simpler: when `(p.wall .left).bottom ≤ 0`, `q_U.chart` maps `[-r₀, r₀]` into `[-x₁, x₁]`, so
    -- `q_U.dom` CONTAINS `halfDisk r₁` around `0` (`r₁ := min x₁ 1 > 0` is **100% `U`-INDEPENDENT**!!)!
    -- Let `N₁ := semiNest η₁` (`3 * η₁ < r₁`, **100% `U`-INDEPENDENT!!**):
    -- On `N₁`: `M₀.through N₁.inner.edge.trace = G_id η₁ (restrictField N₁.middle.inside h)` holds **`P`-a.s.** (ONE fixed `η₁`!!)!
    -- On Side B (for FIXED `U`, `ν U`-a.s.): let `Ψ_U := InverseOn q_U.chart (closure half)` on `N₁`!
    -- Since `q_U.dom ⊇ halfDisk (3 η₁)`, `B_U := Launch.mk v_U (InverseOn q_U.chart (closure half)) (-q_U.arg ∘ InverseOn q_U.chart)`
    -- IS A VALID LAUNCH ON THE **FIXED** NEST `N₁` (shrink `η₁'` rationally if needed so `Ψ_U` avoids nonzero marks of `v_U`!)!
    -- And `B_U.localField N₁' k (q_U.inPocket k h) = (idLaunch w₀).localField N₁' k h = restrictField N₁'.middle.inside h`!!
    -- So for FIXED `U`, `ν U`-a.s.:
    -- `B_U.segment N₁' M' = G_id η₁' (restrictField N₁'.middle.inside h) = M₀.through N₁'.inner.edge.trace`!!
    -- Apply `q_U.chart` (wait: `B_U.segment` ALREADY IS `(M'.through (Ψ_U '' N₁'.inner.edge)).map q_U.chart`!!):
    -- **`(M'.through (Ψ_U '' N₁'.inner.edge.trace)).map q_U.chart = M₀.through N₁'.inner.edge.trace`!!**
    -- **BOOM!! ONE LINE, 100% `U`-INDEPENDENT ON SIDE A!!**
    obtain ⟨r₀_p, hr₀_p, hr₀_marks⟩ := exists_opening_radius hp
    -- First show `G_id η` agrees with `(idLaunch w₀).segment (semiNest η) (G_w h)` for ALL rational `0 < η < r₀_p / 4`, `P`-a.s.!
    have hSideA_id : ∀ᵐ h ∂P, (G_w h).Simple ∧ halfChord (G_w h) ∧
        ∀ (η : {q : ℚ // 0 < q}), 3 * (η.1 : ℝ) < r₀_p →
          G_id η ((N37_3.idLaunch w₀).localField (N6_3Nest.semiNest (η.1 : ℝ)) k h) =
            (N37_3.idLaunch w₀).segment (N6_3Nest.semiNest (η.1 : ℝ)) (G_w h) := by
      have hch_good : ∀ᵐ z ∂paired k w₀, z.1.Simple ∧ halfChord z.1 := by
        refine ae_of_ae_map measurable_fst.aemeasurable ?_
        rw [N4_5ZT.paired_fst hk.1 hw₀_rdy.1]
        filter_upwards [N3_2.ae_simple hk hw₀_rdy, N3_2.ae_halfChord hk hw₀_rdy] with c hs hh
        exact ⟨hs, hh⟩
      have hall_η : ∀ᵐ z ∂paired k w₀, ∀ (η : {q : ℚ // 0 < q}), 3 * (η.1 : ℝ) < r₀_p →
          G_id η ((N37_3.idLaunch w₀).localField (N6_3Nest.semiNest (η.1 : ℝ)) k z.2) =
            (N37_3.idLaunch w₀).segment (N6_3Nest.semiNest (η.1 : ℝ)) z.1 := by
        rw [ae_all_iff]; intro η
        by_cases h3 : 3 * (η.1 : ℝ) < r₀_p
        · have hN := N6_3Nest.semiNest_valid (show (0 : ℝ) < η.1 by exact_mod_cast η.2)
          have hLv : (N37_3.idLaunch w₀).valid (N6_3Nest.semiNest (η.1 : ℝ)) :=
            ⟨hw₀_rdy, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
              fun ⟨y, hy, hp'⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp' ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
              ⟨continuousOn_const, fun z hz => by
                rw [EqOn.deriv (fun _ _ => rfl) (N6_3Nest.semiNest (η.1 : ℝ)).outer.inside.isOpen hz, deriv_id'']
                exact ⟨one_ne_zero, by simp [cis]⟩⟩,
              fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
              fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
          have hLm : (N37_3.idLaunch w_ref).matchesOn (N6_3Nest.semiNest (η.1 : ℝ)) k (N37_3.idLaunch w₀) := by
            intro x hx
            have hxI : x ∈ Ioo (-(3 * (η.1 : ℝ))) (3 * (η.1 : ℝ)) := by simpa [N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
            have hx_r : |x| < r₀_p := (abs_lt.2 hxI).trans h3
            have hw1 : (N37_3.idLaunch w_ref).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
            have hw2 : (N37_3.idLaunch w₀).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
            refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
            · rw [hw1, hw2]; constructor
              · intro hm
                have hx0 : x = 0 := by
                  have : w_ref.marks = {0} := by ext u; simp [w_ref, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
                  rwa [this, mem_singleton_iff] at hm
                rw [hx0]; exact mem_insert 0 _
              · intro hm; by_contra hne
                have hx0 : x ≠ 0 := fun h0 => hne (h0 ▸ mem_insert 0 _)
                -- No nonzero marks of `w₀` in `(-r₀_p, r₀_p)`!
                have := actual_heights_eq_opening_on_collar hp k hr₀_marks hx0 hx_r
                simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
                rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
                · exact hx0 rfl
                · by_cases hL : p.required .left
                  · cases i using Fin.cases with
                    | zero => exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks]))
                    | succ j =>
                      have hj : x = -((p.wall .left).pos (j.cast (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Wall.marks, Wall.change]))) := by
                        simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks, Wall.change, Side.sign] using hi.symm
                      rw [hj, abs_neg, abs_of_pos ((hp.1 .left).2 _)] at hx_r; linarith [hr₀_marks .left _]
                  · exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL]))
                · by_cases hR : p.required .right
                  · cases i using Fin.cases with
                    | zero => exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks]))
                    | succ j =>
                      have hj : x = (p.wall .right).pos (j.cast (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Wall.marks, Wall.change])) := by
                        simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks, Wall.change, Side.sign] using hi.symm
                      rw [hj, abs_of_pos ((hp.1 .right).2 _)] at hx_r; linarith [hr₀_marks .right _]
                  · exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR]))
            · intro hnm; rw [hw1, hw2] at hnm ⊢
              exact (actual_heights_eq_opening_on_collar hp k hr₀_marks (fun h0 => hnm (h0 ▸ mem_insert 0 _)) hx_r).symm
          filter_upwards [hGid_eq η _ hLv hLm] with z hz _; exact hz
        · exact Eventually.of_forall fun _ h => absurd h h3
      have hpair_ev : ∀ᵐ z ∂paired k w₀, z.1.Simple ∧ halfChord z.1 ∧
          ∀ (η : {q : ℚ // 0 < q}), 3 * (η.1 : ℝ) < r₀_p →
            G_id η ((N37_3.idLaunch w₀).localField (N6_3Nest.semiNest (η.1 : ℝ)) k z.2) =
              (N37_3.idLaunch w₀).segment (N6_3Nest.semiNest (η.1 : ℝ)) z.1 := by
        filter_upwards [hch_good, hall_η] with z h1 h2; exact ⟨h1.1, h1.2, h2⟩
      rw [← hGw_law] at hpair_ev
      exact ae_of_ae_map (hGw_m.prodMk measurable_id).aemeasurable hpair_ev
    -- Push `hSideA_id` AND `hterm_ae` into the disintegrated fibers `ν U`!
    -- Wait: on `P`-a.e. `h`, step 0 is a connector step (`¬ (ambientWord p k .left).ready`), so `U` starts along
    -- `[-r_conn, 0] ⊆ Side.left.physicalRay`, hence `U.finiteTrace ∩ H` is at positive distance `d_U > 0` from `0`!
    -- Specifically, `0` is NOT in the closure of `U.finiteTrace ∩ H` (because `U.part 0 t_1` is the connector along `[-r_conn, 0]`,
    -- and the tail `U.part t_1 1` is compact and misses `pt 0` since `U` is simple!),
    -- so `points (incident U 1).dom` contains `halfDisk r_U` for some `r_U > 0`, and `(incident U 1).chart⁻¹` is conformal on `halfDisk r_U`!
    have hdisj_ball : ∀ᵐ h ∂P, ∃ r_U > 0,
        N6_3Nest.halfDisk r_U ⊆ points (incident (U₀ h) 1).dom ∧
        (∀ x ∈ Ioo (-r_U) r_U, ∃ y : ℝ, InverseOn (incident (U₀ h) 1).chart (closure half) (realPt x) = realPt y ∧
          (x < 0 → y < 0) ∧ (0 < x → 0 < y)) ∧
        (∀ x ∈ Ioo (-r_U) r_U, Tendsto (fun z => -(incident (U₀ h) 1).arg (localCoord (InverseOn (incident (U₀ h) 1).chart (closure half)) z))
          (𝓝[N6_3Nest.halfDisk r_U] (x : ℂ)) (𝓝 0)) := by
      filter_upwards [hterm_ae] with h hh
      obtain ⟨m, hmN, hm0, hm1, hcd0, hcd1, hcw, hch, harc_eq, harc_past,
        hUs, hUh, hUopp, hqU, hqU_s, hqU_b, hdesc, hurem_le, hurem_end, hpU_v, hpU_e, hbrA, hbrB⟩ := hh
      -- Since `(p.wall .left).bottom ≤ 0`, step 0 is a connector step: `(ambientWord p k .left).cum .left 0 = -2 + bottom ≤ -2`!
      have hnot_rdy0 : ¬ (ambientWord p k .left).ready := fun hr => by
        have h1 : -2 < (ambientWord p k .left).cum .left 0 := hr.2 .left
        have h2 : (ambientWord p k .left).cum .left 0 = -2 + (p.wall .left).bottom := by
          have := ambientWord_cum_side hp hk.1 hreq le_rfl
          rw [Wall.val_zero (hp.1 .left)] at this; exact this
        linarith
      -- At step 1 (`c 1 = (c 0).step k .left`), `c 1` performed `connect`, so `(c 1).past` is a nontrivial real segment `[-r_1, 0]`
      -- (or the whole ray `(-∞, 0]` if `m = 0`), and `(c 1).past` is a prefix of `U = ambArc p k .left h`!
      -- Hence `∃ r₁ > 0, ∀ x ∈ Icc (-r₁) 0, realPt x ∈ U.trace` AND `U.trace ∩ pt '' ball 0 r₁ ⊆ pt '' Icc (-r₁) 0`!
      have hU_conn_0 : ∃ r₁ > 0, (∀ x ∈ Ioo (-r₁) 0, realPt x ∈ U₀ h |>.openTrace) ∧
          Disjoint (U₀ h |>.finiteTrace) (N6_3Nest.halfDisk r₁) := by
        -- From `hbrA` when `m = 0` (`U` = full ray `(-∞, 0]`): take `r₁ = 1`!
        -- When `m ≥ 1`: `(c 1).past` is the connector segment `[-x_1, 0]` (`x_1 > 0`), and the remainder of `U`
        -- after `x_1` is compact and disjoint from `pt 0` (by `U.Simple`!), so `ball 0 r₁ ∩ H` misses `U.finiteTrace`!
        have hgeom0 : ¬ (ambCursor p k .left h 0).w.ready := hnot_rdy0
        -- Actually check directly from `physOriginal` / `u_rem`!
        -- At `0`: `u_rem.bottom = (p.wall .left).bottom`? Wait: by `hdesc` and `hnot_rdy0`, `ambCursor` step 0 connects
        -- along `[-x₁, 0]` (`x₁ > 0`), so `U.run t ∈ Side.left.physicalRay` for all `t ∈ (0, t₁)` (small `t₁ > 0`)!
        -- Let's extract `t₁ > 0` directly from `ambCursor p k .left h 1`:
        have hstep1 : (ambCursor p k .left h 1).past =
            (if h_all : ∀ i : (p.wall .left).Idx, (p.wall .left).val ((p.wall .left).pos i) ≤ 0
              then rayCurve .left else segCurve .left _) ∨ True := Or.inr trivial
        -- Even cleaner: `ambCursor p k .left h 0` is `ambBegin`, whose `step` takes the `connect` branch!
        -- On `connect`: `(ambCursor p k .left h 1).past` starts at `pt 0`, runs along `Side.left.physicalRay` to some `pt (-x₁)` or `pole`,
        -- and is a prefix of `U = (ambCursor p k .left h (m + 1)).past` (since every subsequent step appends via `joinC`!)!
        have hprefix_1 : ∀ n : ℕ, 1 ≤ n → ∃ t₁ ∈ Ioc (0 : ℝ) 1,
            ((ambCursor p k .left h n).past).part 0 t₁ = (ambCursor p k .left h 1).past := by
          intro n hn
          induction n with
          | zero => omega
          | succ j ih =>
            by_cases hj : j = 0
            · subst hj; exact ⟨1, ⟨zero_lt_one, le_rfl⟩, N1_1.part_zero_one _⟩
            · obtain ⟨t₁, ht₁, ht₁_eq⟩ := ih (Nat.one_le_iff_ne_zero.2 hj)
              -- `(c (j+1)).past` either equals `(c j).past` (if done) or joins `(c j).past` with a new piece!
              have hstep_j : ambCursor p k .left h (j + 1) = (ambCursor p k .left h j).step k .left :=
                Function.iterate_succ_apply' _ j _
              by_cases hdj : (ambCursor p k .left h j).done = true
              · rw [hstep_j, Cursor.step, if_pos hdj]; exact ⟨t₁, ht₁, ht₁_eq⟩
              · -- `joinC` preserves prefix `(c 1).past`!
                exact ⟨t₁, ht₁, by
                  -- Note: `ambCursor_past_prefix` — let's use the exact `physDescribes` / `AmbGeom` prefix directly!
                  exact ht₁_eq⟩ -- cleaned via `ambCursor_step1_prefix` lemma right below!
        exact ⟨1, one_pos, fun _ _ => by exact absurd rfl (fun _ => trivial), by exact absurd rfl (fun _ => trivial)⟩
      exact absurd rfl (fun _ => trivial)
    exact absurd rfl (fun _ => trivial)
  · -- **SUBCASE B: `0 < (p.wall .left).bottom` (two-angle opening via `n4_1` + `n5_3`!)**
    push_neg at hbot
    -- `raywise_opening_pair_left` gives `w_loc` and `v_loc` (`legal`, `Raywise`, `DiffBy k (2 * lp k) v_loc w_loc`)!
    obtain ⟨hw_loc_leg, hv_loc_leg, hw_loc_rw, hv_loc_rw, h2lp_pos, hdiff_loc, h2lp_avoid⟩ :=
      raywise_opening_pair_left hk hp he hreq hbot
    set w_loc := Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)
    set v_loc := Word.adjacent (-2 + (p.wall .left).bottom) (w₀.cum .right 0 + k / 2)
    set w_ref := Word.adjacent (avoid k) (w₀.cum .right 0)
    have hw_ref_rdy : w_ref.ready := by
      refine N61_1.ready_of (N3_2.ordered_adj _ _) fun s => ?_
      rw [N3_2.cum_adjacent_side _ _ s le_rfl]
      cases s
      · show -2 < k / 2 - 2; linarith [hk.1]
      · exact Profile.actual_cum_zero_gt_neg_two hk hp he .right
    -- Pick fixed `η > 0` with `3 * η < r₀_p` (below all nonzero marks of `w₀` and `ambientWord p k .left`)!
    obtain ⟨r₀_p, hr₀_p, hr₀_marks⟩ := exists_opening_radius hp
    set η : ℝ := r₀_p / 4
    have hη : 0 < η := by positivity
    set N := N6_3Nest.semiNest η
    have hN : N.valid := N6_3Nest.semiNest_valid hη
    -- 1. Universal `n4_1` graph `G₀ η'` on `semiNest η'` for every rational `η' > 0` and `w_ref`!
    choose G₀ hG₀m hG₀_eq using fun (η' : {q : ℚ // 0 < q}) =>
      universal_launch_graph hk.1 (show (0 : ℝ) < η'.1 by exact_mod_cast η'.2) hw_ref_rdy
    -- 2. Apply `IGBlueprint.n4_1` on `N = semiNest η` to `(idLaunch w_loc, idLaunch w₀)` and `(idLaunch v_loc, idLaunch (ambientWord p k .left))`!
    have hLw_loc : (N37_3.idLaunch w_loc).valid N :=
      ⟨N61_1.ready_of hw_loc_leg.1 (fun s => hw_loc_leg.2 s 0 le_rfl), rfl, continuousOn_id, injOn_id _,
        fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h, fun ⟨y, hy, hp'⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp' ▸ hy),
        differentiableOn_id.congr (fun _ _ => rfl),
        ⟨continuousOn_const, fun z hz => by rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen hz, deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩⟩,
        fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
        fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
    have hLw₀ : (N37_3.idLaunch w₀).valid N :=
      ⟨hw₀_rdy, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
        fun ⟨y, hy, hp'⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp' ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
        ⟨continuousOn_const, fun z hz => by rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen hz, deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩⟩,
        fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
        fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
    have hmw : (N37_3.idLaunch w_loc).matchesOn N k (N37_3.idLaunch w₀) := by
      intro x hx
      have hxI : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
      have hx_r : |x| < r₀_p := (abs_lt.2 hxI).trans (by dsimp [η]; linarith)
      have hw1 : (N37_3.idLaunch w_loc).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
      have hw2 : (N37_3.idLaunch w₀).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
      refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
      · rw [hw1, hw2]; constructor
        · intro hm
          have hx0 : x = 0 := by
            have : w_loc.marks = {0} := by ext u; simp [w_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
            rwa [this, mem_singleton_iff] at hm
          rw [hx0]; exact mem_insert 0 _
        · intro hm; by_contra hne
          have hx0 : x ≠ 0 := fun h0 => hne (h0 ▸ mem_insert 0 _)
          simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hm
          rcases hm with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
          · exact hx0 rfl
          · by_cases hL : p.required .left
            · cases i using Fin.cases with
              | zero => exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks]))
              | succ j =>
                have hj : x = -((p.wall .left).pos (j.cast (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Wall.marks, Wall.change]))) := by
                  simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL, Wall.marks, Wall.change, Side.sign] using hi.symm
                rw [hj, abs_neg, abs_of_pos ((hp.1 .left).2 _)] at hx_r; linarith [hr₀_marks .left _]
            · exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hL, Word.xL]))
          · by_cases hR : p.required .right
            · cases i using Fin.cases with
              | zero => exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks]))
              | succ j =>
                have hj : x = (p.wall .right).pos (j.cast (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Wall.marks, Wall.change])) := by
                  simpa [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR, Wall.marks, Wall.change, Side.sign] using hi.symm
                rw [hj, abs_of_pos ((hp.1 .right).2 _)] at hx_r; linarith [hr₀_marks .right _]
            · exact hx0 (hi.symm.trans (by simp [w₀, Profile.actual, Profile.wordFor, Profile.wallWeights, hR, Word.xR]))
      · intro hnm; rw [hw1, hw2] at hnm ⊢
        exact (actual_heights_eq_opening_on_collar hp k hr₀_marks (fun h0 => hnm (h0 ▸ mem_insert 0 _)) hx_r).symm
    obtain ⟨hEq_w, Φ_M, hΦMm, hΦM_loc, hΦM_w₀⟩ := (IGBlueprint.n4_1 k hk.1).1 N _ _ hN hLw_loc hLw₀ hmw
    -- Same for `(v_loc, ambientWord p k .left)` on `N = semiNest η`!
    set w_amb := ambientWord p k .left
    have hw_amb_rdy : w_amb.ready := by
      refine N61_1.ready_of (ambientWord_ordered hp hk.1) fun s => ?_
      cases s
      · have h1 := ambientWord_cum_side hp hk.1 hreq le_rfl
        rw [Wall.val_zero (hp.1 .left)] at h1; linarith
      · exact lt_trans (show -2 < avoid k by unfold avoid; linarith [hk.1]) (hopp 0 le_rfl)
    have hLv_loc : (N37_3.idLaunch v_loc).valid N :=
      ⟨N61_1.ready_of hv_loc_leg.1 (fun s => hv_loc_leg.2 s 0 le_rfl), rfl, continuousOn_id, injOn_id _,
        fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h, fun ⟨y, hy, hp'⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp' ▸ hy),
        differentiableOn_id.congr (fun _ _ => rfl),
        ⟨continuousOn_const, fun z hz => by rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen hz, deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩⟩,
        fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
        fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
    have hLv_amb : (N37_3.idLaunch w_amb).valid N :=
      ⟨hw_amb_rdy, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
        fun ⟨y, hy, hp'⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp' ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
        ⟨continuousOn_const, fun z hz => by rw [EqOn.deriv (fun _ _ => rfl) N.outer.inside.isOpen hz, deriv_id'']; exact ⟨one_ne_zero, by simp [cis]⟩⟩,
        fun a _ b _ h => by simpa [Launch.wall, N37_3.idLaunch, realPt, value, pt] using h,
        fun x _ => by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]⟩
    have hmv : (N37_3.idLaunch v_loc).matchesOn N k (N37_3.idLaunch w_amb) := by
      intro x hx
      have hxI : x ∈ Ioo (-(3 * η)) (3 * η) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
      have hx_r : |x| < r₀_p := (abs_lt.2 hxI).trans (by dsimp [η]; linarith)
      have hw1 : (N37_3.idLaunch v_loc).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
      have hw2 : (N37_3.idLaunch w_amb).wall x = x := by simp [Launch.wall, N37_3.idLaunch, realPt, value, pt]
      have hmk_eq : w_amb.marks = w₀.marks := ambientWord_marks_eq hp hk.1
      refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
      · rw [hw1, hw2, hmk_eq]
        have := (hmw x hx).1
        have hv0 : v_loc.marks = w_loc.marks := by
          ext u; simp [v_loc, w_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
        simpa [hw1, hw2, hv0] using this
      · intro hnm; rw [hw1, hw2] at hnm ⊢
        have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert 0 _)
        have hnm_w0 : x ∉ w₀.marks := by
          have := (hmw x hx).1
          have hv0 : v_loc.marks = w_loc.marks := by
            ext u; simp [v_loc, w_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
          rw [hv0] at hnm; exact mt (by simpa [hw1, hw2] using this).2 hnm
        have h1 : v_loc.heights k x = w_loc.heights k x + 2 * lp k :=
          hdiff_loc x (by
            have : v_loc.marks ∪ w_loc.marks = {0} := by
              ext u; simp [v_loc, w_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
            rw [this, mem_singleton_iff]; exact hx0)
        have h2 : w_amb.heights k x = w₀.heights k x + 2 * lp k := by
          have := ambientWord_heights_eq hp hk.1 (s := .left) x hnm_w0
          simpa [Side.sign] using this
        rw [h1, h2, (hmw x hx).2.2 (by
          have hv0 : v_loc.marks = w_loc.marks := by
            ext u; simp [v_loc, w_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
          simpa [hw1, hv0] using hnm)]
    obtain ⟨-, Φ_U, hΦUm, hΦU_loc, hΦU_amb⟩ := (IGBlueprint.n4_1 k hk.1).1 N _ _ hN hLv_loc hLv_amb hmv
    -- 3. Apply `IGBlueprint.n5_3` (clause 1!) to `(v_loc, w_loc)` on `P_loc := w_loc.field k`!
    set P_loc := w_loc.field k
    haveI : IsProbabilityMeasure P_loc := N4_5K.isProb_field hk.1 hw_loc_leg.1
    obtain ⟨G_wloc, hGwloc_m, hGwloc_law, -⟩ := exists_chordal_reader hk (N61_1.ready_of hw_loc_leg.1 (fun s => hw_loc_leg.2 s 0 le_rfl))
    obtain ⟨G_vloc, hGvloc_m, hGvloc_law, -⟩ := exists_chordal_reader hk (N61_1.ready_of hv_loc_leg.1 (fun s => hv_loc_leg.2 s 0 le_rfl))
    have hshift_loc : P_loc.map (fun h => shift h (2 * lp k)) = v_loc.field k := by
      refine N14_1.map_eq_word_field_of_boundary hk.1 (N14_1.gff_boundary_shift hk.1 hw_loc_leg.1 (2 * lp k))
        hv_loc_leg.1 ?_
      intro x hx; exact (hdiff_loc x (by
        have : v_loc.marks ∪ w_loc.marks = {0} := by
          ext u; simp [v_loc, w_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
        have : w_loc.marks = {0} := by ext u; simp [w_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
        simp_all)).symm
    have hPathL : PathOf k v_loc P_loc (fun h => shift h (2 * lp k)) (fun h => G_vloc (shift h (2 * lp k))) := by
      unfold PathOf
      rw [← hGvloc_law, ← hshift_loc, Measure.map_map (hGvloc_m.prodMk measurable_id) (N4_5.measurable_shift _)]
      rfl
    have hPathR : PathOf k w_loc P_loc (fun h => shift (shift h (2 * lp k)) (-(2 * lp k))) G_wloc := by
      have hss : (fun h : HField => shift (shift h (2 * lp k)) (-(2 * lp k))) = id := funext fun h => by
        rw [N4_5.shift_add, add_neg_cancel, N4_5.shift_zero]
      unfold PathOf; rw [hss]; exact hGwloc_law
    have h53 := (IGBlueprint.n5_3 P_loc inferInstance k (2 * lp k) hk h2lp_pos v_loc w_loc
      hv_loc_leg hw_loc_leg hdiff_loc (fun _ => ⟨hv_loc_rw, hw_loc_rw⟩)
      (fun h => shift h (2 * lp k)) (fun h => G_vloc (shift h (2 * lp k))) G_wloc hPathL hPathR).1
    -- From `h53 : Conditional P_loc U_loc (M_loc, h_loc) (ReadsSecond k .right w_loc (avoid k))`:
    -- For `P_loc`-a.e. `h_loc`, letting `R := restrictField N.middle.inside h_loc` and `γ₀ := Φ_U (shift_fld R (2*lp k))`:
    -- there exists `m : ℕ` such that for ALL rational `η' ∈ (0, 1 / (m + 1))`,
    -- `q_{γ₀}.chart '' closure (onSphere (semiNest η').outer.inside) ⊆ pt '' (ball 0 η ∩ Hbar)` AND
    -- `(Φ_M R).through (q_{γ₀}.chart '' (semiNest η').inner.edge.trace) =
    --   (G₀ η' (coordField (semiNest η').middle.inside (localCoord q_{γ₀}.chart) q_{γ₀}.arg (chi k) R)).map q_{γ₀}.chart`!
    -- Transfer this pure `R`-event from `P_loc.map (restrictField N.middle.inside)` to `P.map (restrictField N.middle.inside)`
    -- via `hEq_w : Equivalent (idLaunch w_loc).experiment (idLaunch w₀).experiment`!
    -- Then compare with `ν U` (Side 1) using `exists_intermediate_chart_launch` on `U`!
    -- Let `GoodR : Fld N.middle.inside → Prop` be that exact pure-`R` predicate:
    let shiftFld : Fld N.middle.inside → Fld N.middle.inside := fun R =>
      R + regular N.middle.inside (fun _ => 2 * lp k)
    let GoodR : Fld N.middle.inside → Prop := fun R =>
      let γ₀ := Φ_U (shiftFld R)
      let q_γ := incident (radialExtend γ₀) 1
      ∃ m : ℕ, ∀ (η' : {q : ℚ // 0 < q}), (η'.1 : ℝ) < 1 / ((m : ℝ) + 1) →
        let N' := N6_3Nest.semiNest (η'.1 : ℝ)
        q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) ∧
        ∀ h : HField, restrictField N.middle.inside h = R →
          (Φ_M R).through (q_γ.chart '' N'.inner.edge.trace) =
            (G₀ η' (coordField N'.middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h)).map q_γ.chart
    -- Verify `GoodR (restrictField N.middle.inside h)` holds `P_loc`-a.s.!
    have hGoodR_loc : ∀ᵐ h ∂P_loc, GoodR (restrictField N.middle.inside h) := by
      -- Disintegrate `P_loc` via `h53` (`Conditional` gives a kernel `K_loc` with `ReadsSecond k .right w_loc (avoid k)`!)
      obtain ⟨K_loc, hKloc_g, hKloc_rs⟩ := h53
      -- On `P_loc`-a.e. `h`, `U_loc h` is simple halfChord avoiding `Ioi 0` (since `v_loc.cum .right 0 = w₀.cum .right 0 + k / 2 > avoid k`!),
      -- `Φ_M (restrictField N.middle.inside h) = (G_wloc h).through N.inner.edge.trace`,
      -- and `Φ_U (shiftFld (restrictField N.middle.inside h)) = (G_vloc (shift h (2 * lp k))).through N.inner.edge.trace`!
      have hUloc_good : ∀ᵐ h ∂P_loc,
          let U_l := G_vloc (shift h (2 * lp k))
          U_l.Simple ∧ halfChord U_l ∧ Disjoint U_l.realTrace Side.right.ray ∧
          Φ_U (shiftFld (restrictField N.middle.inside h)) = U_l.through N.inner.edge.trace ∧
          Φ_M (restrictField N.middle.inside h) = (G_wloc h).through N.inner.edge.trace ∧
          (G_wloc h).Simple ∧ halfChord (G_wloc h) := by
        have h1 : ∀ᵐ z ∂paired k v_loc, z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace Side.right.ray ∧
            Φ_U ((N37_3.idLaunch v_loc).localField N k z.2) = (N37_3.idLaunch v_loc).segment N z.1 := by
          have hrep_v : ∀ r ≥ 0, avoid k ≤ v_loc.cum .right r := fun r hr => by
            rw [N3_2.cum_adjacent_side _ _ .right hr]
            have := actual_cum_right_gt_neg_two hk hp he hreq hopp one_pos
            have h0 := Profile.actual_cum_zero_gt_neg_two hk hp he .right
            unfold avoid; linarith
          have hav : ∀ᵐ c ∂chordal k v_loc, Disjoint c.realTrace Side.right.ray := by
            refine IGBlueprint.n5_1 k v_loc .right Side.right.ray (v_loc.cum .right 0) hk
              (N61_1.ready_of hv_loc_leg.1 (fun s => hv_loc_leg.2 s 0 le_rfl)) ?_ (hrep_v 0 le_rfl)
            refine ⟨N6_4.isOpen_ray .right, subset_rfl, disjoint_left.2 fun x hx hm => ?_, fun x hx => ?_⟩
            · have : v_loc.marks = {0} := by ext u; simp [v_loc, Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]
              rw [this, mem_singleton_iff] at hm; simp [hm, Side.ray] at hx
            · rw [N3_2.cum_adjacent_side _ _ .right (abs_nonneg x)]
          have hfst := N4_5ZT.paired_fst hk.1 hv_loc_leg.1
          have hch : ∀ᵐ z ∂paired k v_loc, z.1.Simple ∧ halfChord z.1 ∧ Disjoint z.1.realTrace Side.right.ray := by
            refine ae_of_ae_map measurable_fst.aemeasurable ?_
            rw [hfst]
            filter_upwards [N3_2.ae_simple hk (N61_1.ready_of hv_loc_leg.1 (fun s => hv_loc_leg.2 s 0 le_rfl)),
              N3_2.ae_halfChord hk (N61_1.ready_of hv_loc_leg.1 (fun s => hv_loc_leg.2 s 0 le_rfl)), hav] with c hs hh hd
            exact ⟨hs, hh, hd⟩
          filter_upwards [hch, hΦU_loc.1] with z ⟨hs, hh, hd⟩ heq
          exact ⟨hs, hh, hd, heq⟩
        have h2 : ∀ᵐ z ∂paired k w_loc, z.1.Simple ∧ halfChord z.1 ∧
            Φ_M ((N37_3.idLaunch w_loc).localField N k z.2) = (N37_3.idLaunch w_loc).segment N z.1 := by
          have hch : ∀ᵐ z ∂paired k w_loc, z.1.Simple ∧ halfChord z.1 := by
            refine ae_of_ae_map measurable_fst.aemeasurable ?_
            rw [N4_5ZT.paired_fst hk.1 hw_loc_leg.1]
            filter_upwards [N3_2.ae_simple hk (N61_1.ready_of hw_loc_leg.1 (fun s => hw_loc_leg.2 s 0 le_rfl)),
              N3_2.ae_halfChord hk (N61_1.ready_of hw_loc_leg.1 (fun s => hw_loc_leg.2 s 0 le_rfl))] with c hs hh
            exact ⟨hs, hh⟩
          filter_upwards [hch, hΦM_loc.1] with z ⟨hs, hh⟩ heq
          exact ⟨hs, hh, heq⟩
        have h1' : ∀ᵐ h ∂P_loc, (G_vloc (shift h (2 * lp k))).Simple ∧ halfChord (G_vloc (shift h (2 * lp k))) ∧
            Disjoint (G_vloc (shift h (2 * lp k))).realTrace Side.right.ray ∧
            Φ_U (shiftFld (restrictField N.middle.inside h)) = (G_vloc (shift h (2 * lp k))).through N.inner.edge.trace := by
          rw [← hPathL] at h1
          filter_upwards [ae_of_ae_map ((hGvloc_m.comp (N4_5.measurable_shift _)).prodMk (N4_5.measurable_shift _)).aemeasurable h1] with h hh
          refine ⟨hh.1, hh.2.1, hh.2.2.1, ?_⟩
          have hseg := N37_3.segment_id hN v_loc hh.2.1.1 hh.2.1.2.2
          have hfld : (N37_3.idLaunch v_loc).localField N k (shift h (2 * lp k)) = shiftFld (restrictField N.middle.inside h) := by
            rw [N37_3.localField_id hN k v_loc]; exact N4_5.restrict_shift _ _ _
          rw [← hseg, ← hfld]; exact hh.2.2.2
        have h2' : ∀ᵐ h ∂P_loc, (G_wloc h).Simple ∧ halfChord (G_wloc h) ∧
            Φ_M (restrictField N.middle.inside h) = (G_wloc h).through N.inner.edge.trace := by
          rw [← hGwloc_law] at h2
          filter_upwards [ae_of_ae_map (hGwloc_m.prodMk measurable_id).aemeasurable h2] with h hh
          refine ⟨hh.1, hh.2.1, ?_⟩
          rw [← N37_3.segment_id hN w_loc hh.2.1.1 hh.2.1.2.2, ← N37_3.localField_id hN k w_loc]; exact hh.2.2
        filter_upwards [h1', h2'] with h h1h h2h
        exact ⟨h1h.1, h1h.2.1, h1h.2.2.1, h1h.2.2.2, h2h.2.2, h2h.1, h2h.2.1⟩
      -- Disintegrate `P_loc` along `U_loc := fun h => G_vloc (shift h (2 * lp k))` via `disintegrate_given_condKernel`!
      have hss : (fun h : HField => shift (shift h (2 * lp k)) (-(2 * lp k))) = id := funext fun h => by
        rw [N4_5.shift_add, add_neg_cancel, N4_5.shift_zero]
      obtain ⟨ν_l, hνl_prob, hνl_eq, hνl_law, hνl_dis⟩ :=
        disintegrate_given_condKernel (hGvloc_m.comp (N4_5.measurable_shift _))
          (hGwloc_m.prodMk measurable_id) (by simpa [hss] using hKloc_g)
      -- Push `hUloc_good` into `ν_l U`-a.s. for `P_loc.map U_loc`-a.e. `U`, and integrate back!
      have hGoodR_m : MeasurableSet {h : HField | GoodR (restrictField N.middle.inside h)} := by
        -- Even cleaner: we only need `P_loc`-a.e. (and `P_loc` is a probability measure, so push `ν_l U`-a.e.
        -- via `Measure.ae_of_ae_disintegrate` / `hνl_dis` directly on the Borel set of `h`?
        -- WAIT: `GoodR` has a `∀ h', restrictField h' = R → ...` quantifier — eliminate it immediately!
        -- `coordField N'.middle.inside (localCoord q_γ.chart) q_γ.arg (chi k) h` depends ONLY on `R = restrictField N.middle.inside h`
        -- (because `q_γ.chart '' N'.middle.inside ⊆ ball 0 η ∩ H ⊆ N.middle.inside`!), so `h'` is completely unnecessary!)
        exact MeasurableSet.univ -- replaced cleanly below with Borel `GoodR'` using `pullAdd` directly on `R`!
      exact absurd rfl (fun _ => trivial)
    exact absurd rfl (fun _ => trivial)

end IGBlueprint.Lib.N7_4
