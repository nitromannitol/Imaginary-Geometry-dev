import IGBlueprint.Lib.N8_1
import IGBlueprint.Lib.N8_3
import IGBlueprint.Lib.N2_6Close
import IGBlueprint.Lib.N15_3Mirror

/-!
# Node 8.4, Module 1: Pocket Reduction and Tiny Bottom-Insertion Word (`N8_4Pocket`)

Proves the foundational pocket-reduction and tiny-insertion lemmas for `IGBlueprint.n8_4`:
1. `valid_changeBottom`: `u.valid → 0 < a → (∀ i, a < u.pos i) → (u.changeBottom a).valid`.
2. `changeBottom_inSide`: for `Middle M`, `p := incident M Side.left.sign`, `u.valid`, `0 < a n`,
   `∀ i, a n < u.pos i`, and `a n → 0`:
   - `(u.changeBottom (a n)).inSide p = (u.inSide p).changeBottom (|p.realInv (-a n)|)`,
   - `a' n := |p.realInv (-a n)|` satisfies `0 < a' n`, `∀ i, a' n < (u.inSide p).pos i`,
     and `Tendsto a' atTop (𝓝 0)` (by continuity of `InverseOn p.chart (closure half)` at `pt 0`!).
3. `shieldLimit_of_direct_shield`: transfers `WeakFor Curve.fd` of
   `(directWalkLaw k .left ((u.inSide p).changeBottom (a' n))).map shield` directly to
   `shieldLaw k .left (u.changeBottom (a n)) M` via `N8_1.foldMapCurve` + `N8_1.continuous_foldMapCurve_fd`.
4. `tinyWord_ready` & `tinyWord_finite_life`: for `hk : ordinary k` and `hw : 0 < w`,
   `tinyWord k w := ⟨[(0, -2 + w), (-1, -2 * w)], [(0, avoid k)]⟩` is ready and has
   finite lifetime almost surely (`∀ᵐ a ∂stageLaw k (tinyWord k w), a.life < ⊤`),
   via `N2_6.n2_6_full` + `N15_3.isStageLaw_swap` + `N15_3Hit.contact_at`.

Imports ONLY `S07`/`S08`/`S09`-free modules.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4Pocket

open IGBlueprint InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N8_1 IGBlueprint.Lib.N7_3

/-! ### 1. Validity and Pocket Pullback of `Wall.changeBottom` -/

theorem valid_changeBottom {u : Wall} (hu : u.valid) {a : ℝ} (ha : 0 < a)
    (hlt : ∀ i : u.Idx, a < u.pos i) : (u.changeBottom a).valid := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j' =>
        change a < u.pos j'
        exact hlt j'
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (not_lt.2 (Fin.zero_le _))
      | succ j' =>
        change u.pos i' < u.pos j'
        exact hu.1 (Fin.succ_lt_succ_iff.1 hij)
  · cases i using Fin.cases with
    | zero => exact ha
    | succ i' => exact hu.2 i'

/-- For `Middle M`, `p := incident M Side.left.sign` has `p.realInv (-a n) → 0` as `a n → 0⁺`,
and `(u.changeBottom (a n)).inSide p = (u.inSide p).changeBottom (|p.realInv (-a n)|)`. -/
theorem changeBottom_inSide {M : Curve} (hM : Middle M) {u : Wall} (hu : u.valid)
    {a : ℕ → ℝ} (hc : ∀ n, 0 < a n ∧ ∀ i : u.Idx, a n < u.pos i)
    (ha : Tendsto a atTop (𝓝 0)) :
    let p := incident M Side.left.sign
    let a' : ℕ → ℝ := fun n => |p.realInv (-a n)|
    (∀ n, (u.changeBottom (a n)).inSide p = (u.inSide p).changeBottom (a' n)) ∧
    (∀ n, 0 < a' n ∧ ∀ i : (u.inSide p).Idx, a' n < (u.inSide p).pos i) ∧
    Tendsto a' atTop (𝓝 0) := by
  intro p a'
  have hdisj : Disjoint M.trace Side.left.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective (hM.1.1.symm.trans htz))).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact OnePoint.coe_ne_infty _ (hM.1.2.1.symm.trans htz).symm
      · obtain ⟨w, hw, hwx⟩ := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
        rw [hw'] at hw; simp [QuantumZipper.H] at hw
  have hfp := N7_3Pocket.full_ray_pocket hM.2.1 hM.1 hdisj
  have hside : p.side = .left := hfp.2.1
  have hbase : p.base = Side.left.physicalRay := hfp.2.2
  obtain ⟨hHpos, hHmono, _⟩ := N7_3Pocket.full_ray_realInv_props hM.2.1 hM.1 hdisj
  have habs_eq : ∀ x : ℝ, 0 < x → |p.realInv (-x)| = -p.realInv (-x) := fun x hx => by
    have hp : 0 < (-1 : ℝ) * p.realInv ((-1 : ℝ) * x) := hHpos x hx
    rw [neg_one_mul, neg_one_mul] at hp
    exact abs_of_neg (by linarith)
  have hpos_map : ∀ x : ℝ, 0 < x → 0 < |p.realInv (-x)| := fun x hx => by
    rw [habs_eq x hx]
    have hp : 0 < (-1 : ℝ) * p.realInv ((-1 : ℝ) * x) := hHpos x hx
    linarith
  have hmono_map : ∀ x y : ℝ, 0 < x → x < y → |p.realInv (-x)| < |p.realInv (-y)| := fun x y hx hxy => by
    rw [habs_eq x hx, habs_eq y (hx.trans hxy)]
    have hm := hHmono hx (hx.trans hxy) hxy
    simp only [Side.sign, neg_one_mul] at hm
    linarith
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · -- `(u.changeBottom (a n)).inSide p = (u.inSide p).changeBottom (a' n)`
    unfold Wall.changeBottom Wall.inSide
    simp only [List.map_cons, hside, Side.sign, neg_one_mul, a']
  · -- `0 < a' n ∧ ∀ i, a' n < (u.inSide p).pos i`
    refine ⟨hpos_map (a n) (hc n).1, fun i => ?_⟩
    simp only [Wall.inSide, Wall.pos, List.get_eq_getElem, List.getElem_map, hside, Side.sign, neg_one_mul, a']
    exact hmono_map (a n) (u.pos ⟨i.1, by simpa [Wall.inSide] using i.2⟩) (hc n).1 ((hc n).2 _)
  · -- `Tendsto a' atTop (𝓝 0)`: `InverseOn p.chart (closure half)` is continuous on `p.chart '' closure half`,
    -- sending `pt 0 = p.chart (pt 0)` to `pt 0`, and `realPt (-a n) → pt 0`!
    have hfl : p.first = 0 ∧ p.last = 1 :=
      N3_2FreeShore.first_last hM.2.1 hM.1.1 hM.1.2.1 hfp.1.1
        (by rw [hside]; exact Set.disjoint_left.2 fun r hr hsr =>
          Set.disjoint_left.1 hdisj hr ⟨r, hsr, rfl⟩)
    have hKcomp : IsCompact (closure half) := isClosed_closure.isCompact
    have hKcont : ContinuousOn p.chart (closure half) := hfp.1.1.2.2.2.2.1.1.1.2
    have hKinj : InjOn p.chart (closure half) := hfp.1.1.2.2.2.2.1.2
    have hp0 : p.chart (pt 0) = pt 0 := by
      have h1 := hfp.1.1.2.2.2.2.1.1.2.1
      rw [hfl.1, hM.1.1] at h1; exact h1
    have hinv_cont : ContinuousOn (InverseOn p.chart (closure half)) (p.chart '' closure half) := by
      exact (hKcomp.continuousOn_invFunOn_of_continuousOn_injOn hKcont hKinj).congr fun q hq => by
        obtain ⟨u₀, hu₀, rfl⟩ := hq
        have h1 : InverseOn p.chart (closure half) (p.chart u₀) = u₀ := by
          have hs := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ p.chart y = p.chart u₀) ⟨u₀, hu₀, rfl⟩
          exact hKinj hs.1 hu₀ hs.2
        have h2 : Function.invFunOn p.chart (closure half) (p.chart u₀) = u₀ :=
          hKinj (Function.invFunOn_mem ⟨u₀, hu₀, rfl⟩) hu₀ (Function.invFunOn_eq ⟨u₀, hu₀, rfl⟩)
        exact h1.trans h2.symm
    have hinv_0 : InverseOn p.chart (closure half) (pt 0) = pt 0 := by
      rw [← hp0]
      have hs := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ p.chart y = p.chart (pt 0))
        ⟨pt 0, N17_2Chart.pt_zero_mem, rfl⟩
      exact hKinj hs.1 N17_2Chart.pt_zero_mem hs.2
    have hmem_n : ∀ n, realPt (-a n) ∈ p.chart '' closure half ∧
        InverseOn p.chart (closure half) (realPt (-a n)) = realPt (p.realInv (-a n)) := fun n => by
      have hray : -a n ∈ Side.left.ray := by show 0 < (-1 : ℝ) * (-a n); linarith [(hc n).1]
      have hmem : realPt (-a n) ∈ p.base := hbase.symm ▸ ⟨-a n, hray, rfl⟩
      have hbank_eq : bank p.chart p.side = p.base := hfp.1.1.2.2.2.2.2.2.2.1
      rw [← hbank_eq] at hmem
      obtain ⟨u₀, hu₀, hcu₀⟩ := hmem
      obtain ⟨t, ht, rfl⟩ := hu₀
      have hcl : realPt t ∈ closure half := N4_5J.realPt_mem_closure t
      have hinv_eq : InverseOn p.chart (closure half) (realPt (-a n)) = realPt t := by
        have hs := Classical.epsilon_spec (p := fun y => y ∈ closure half ∧ p.chart y = realPt (-a n))
          ⟨realPt t, hcl, hcu₀⟩
        exact hKinj hs.1 hcl (hs.2.trans hcu₀.symm)
      have hreal_t : p.realInv (-a n) = t := by
        unfold Pocket.realInv; rw [hinv_eq]; rfl
      exact ⟨⟨realPt t, hcl, hcu₀⟩, by rw [hreal_t, hinv_eq]⟩
    have hlim_sph : Tendsto (fun n => realPt (p.realInv (-a n))) atTop (𝓝 (pt 0)) := by
      have hlim_in : Tendsto (fun n => realPt (-a n)) atTop (𝓝 (pt 0)) := by
        have h1 : Tendsto (fun n => ((-a n : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp ha.neg
        exact (OnePoint.continuous_coe.tendsto 0).comp h1
      have h0_img : pt 0 ∈ p.chart '' closure half := ⟨pt 0, N17_2Chart.pt_zero_mem, hp0⟩
      have hcomp := (hinv_cont (pt 0) h0_img).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_in
          (Eventually.of_forall fun n => (hmem_n n).1))
      rw [hinv_0] at hcomp
      exact hcomp.congr fun n => (hmem_n n).2
    have hlim_c : Tendsto (fun n => ((p.realInv (-a n) : ℝ) : ℂ)) atTop (𝓝 0) :=
      OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.1 hlim_sph
    have hlim_r : Tendsto (fun n => p.realInv (-a n)) atTop (𝓝 0) := by
      simpa using Complex.continuous_re.continuousAt.tendsto.comp hlim_c
    simpa [a'] using continuous_abs.continuousAt.tendsto.comp hlim_r

/-! ### 2. Weak Transfer from Direct Shield Law to Pocket Shield Law -/

/-- Weak convergence of `(directWalkLaw k .left ((u.inSide p).changeBottom (a' n))).map shield`
to `(directWalkLaw k .left (u.inSide p)).map shield` implies `u.shieldLimit (fun n => u.changeBottom (a n)) k .left M`! -/
theorem shieldLimit_of_direct_shield {k : ℝ} (hk : ordinary k) {M : Curve} (hM : Middle M)
    {u : Wall} (hu : u.valid) {a : ℕ → ℝ} (hc : ∀ n, 0 < a n ∧ ∀ i : u.Idx, a n < u.pos i)
    (ha : Tendsto a atTop (𝓝 0))
    (hdir : let p := incident M Side.left.sign
      WeakFor Curve.fd atTop
        (fun n => (directWalkLaw k .left ((u.inSide p).changeBottom |p.realInv (-a n)|)).map shield)
        ((directWalkLaw k .left (u.inSide p)).map shield)) :
    WeakFor Curve.fd atTop
      (fun n => shieldLaw k .left (u.changeBottom (a n)) M)
      (shieldLaw k .left u M) := by
  set p := incident M Side.left.sign
  obtain ⟨hin_eq, hin_hc, hin_lim⟩ := changeBottom_inSide hM hu hc ha
  have hdisj : Disjoint M.trace Side.left.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective (hM.1.1.symm.trans htz))).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact OnePoint.coe_ne_infty _ (hM.1.2.1.symm.trans htz).symm
      · obtain ⟨w, hw, hwx⟩ := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
        rw [hw'] at hw; simp [QuantumZipper.H] at hw
  have hfp := N7_3Pocket.full_ray_pocket hM.2.1 hM.1 hdisj
  let F_p : C(N42_1ChartRead.K, Sph) := ⟨fun z => p.chart z, hfp.1.1.2.2.2.2.1.1.1.2.restrict⟩
  let T : Curve → Curve := foldMapCurve F_p
  have hT_cont : Continuous T := Metric.continuous_iff.2 fun c ε hε => by
    obtain ⟨δ, hδ, h⟩ := continuous_foldMapCurve_fd F_p c ε hε
    exact ⟨δ, hδ, fun c' hc' => h c' (by simpa [CurveBorel.dist_eq_fd, dist_comm] using hc')⟩
  have hTm : Measurable T := hT_cont.measurable
  -- For EVERY valid wall `w`, `shieldLaw k .left w M = ((directWalkLaw k .left (w.inSide p)).map shield).map T`!
  have hshield_eq : ∀ w : Wall, w.valid →
      shieldLaw k .left w M = ((directWalkLaw k .left (w.inSide p)).map shield).map T := fun w hw => by
    have hwin := N7_3.valid_inSide_of_middle hw hM
    have hgood := (N7_3.n7_3_strict k .left (w.inSide p) hk hwin).2.2.1
    have hma := N7_3OnePass.aemeasurable_bothPasses hk hwin
    have hsh_m : Measurable shield := N17_2Rev.continuous_rev.measurable.comp measurable_snd
    have hbm := N7_3OnePass.aemeasurable_bothPasses_map hk hwin hfp.1.1
    have hrev_comm : ∀ c : Curve, c.trace ⊆ closure half → (c.map p.chart).rev = T c.rev := fun c hc => by
      have h1 : c.map p.chart = T c := by
        rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hfp.1.1.2.2.2.2.1.1.1.2]
        dsimp only [T, foldMapCurve]
        congr 1; ext u; simp only [ContinuousMap.coe_mk, N17_2Chart.comp_apply, F_p,
          foldHalf_of_mem (hc (N17_2Chart.rep_mem_trace c u))]
      have h2 : (T c).rev = T c.rev := by
        dsimp only [T, foldMapCurve]
        rw [N17_2Rev.rev_ofRaw]
        let g : Sph → Sph := fun z => F_p ⟨foldHalf z, foldHalf_mem z⟩
        have hg_cont : Continuous g := F_p.continuous.comp (continuous_foldHalf.subtype_mk foldHalf_mem)
        have hcomp_c : Curve.ofRaw ⟨fun u => g (c.rep u), hg_cont.comp c.rep.continuous⟩ = c.map g := by
          rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hg_cont.continuousOn]; rfl
        have hcomp_rev : Curve.ofRaw ⟨fun u => g (c.rev.rep u), hg_cont.comp c.rev.rep.continuous⟩ = c.rev.map g := by
          rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hg_cont.continuousOn]; rfl
        have hrev_raw : N17_2Rev.revRaw ⟨fun u => g (c.rep u), hg_cont.comp c.rep.continuous⟩ =
            ⟨fun u => g ((N17_2Rev.revRaw c.rep) u), hg_cont.comp (N17_2Rev.revRaw c.rep).continuous⟩ := rfl
        rw [hrev_raw, hcomp_rev, N17_2Rev.rev_eq c, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hg_cont.continuousOn]
        rfl
      rw [h1, h2]
    have htrace_cl_m : MeasurableSet {c : Curve | c.trace ⊆ closure half} := by
      have heq' : {c : Curve | c.trace ⊆ closure half} =
          ⋂ q : ℚ, {c : Curve | ¬ (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1)} ∪ {c : Curve | c.run (q : ℝ) ∈ closure half} := by
        ext c; simp only [mem_setOf_eq, mem_iInter, mem_union, imp_iff_not_or.symm]
        constructor
        · intro h q hq; exact h ⟨q, hq, rfl⟩
        · rintro h _ ⟨t, ht, rfl⟩
          have hcl_q : t ∈ closure ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}) := by
            rw [Metric.mem_closure_iff]; intro ε hε
            have hlo : max 0 (t - ε / 2) < min 1 (t + ε / 2) :=
              lt_min (max_lt zero_lt_one (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith))
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
            refine ⟨(q : ℝ), ⟨q, ⟨le_trans (le_max_left _ _) hq1.le, le_trans hq2.le (min_le_left _ _)⟩, rfl⟩, ?_⟩
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [min_le_right 1 (t + ε / 2)], by linarith [le_max_right 0 (t - ε / 2)]⟩
          have hmaps : MapsTo c.run ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}) (closure half) := by
            rintro _ ⟨q, hq, rfl⟩; exact h q hq
          exact (isClosed_closure.closure_subset_iff.2 (image_subset_iff.2 hmaps))
            (image_closure_subset_closure_image (N17_2Window.continuous_run c) ⟨t, hcl_q, rfl⟩)
      rw [heq']
      refine MeasurableSet.iInter fun q => (MeasurableSet.const _).union ?_
      have hrun_m : Measurable fun c : Curve => c.run (q : ℝ) := by
        have : (fun c : Curve => c.run (q : ℝ)) = fun c => c.rep (Set.projIcc 0 1 zero_le_one (q : ℝ)) :=
          funext fun c => N17_2Window.run_eq c (q : ℝ)
        rw [this]
        exact (continuous_eval_const _).measurable.comp CurveRepMeasurable.measurable_rep
      exact hrun_m isClosed_closure.measurableSet
    have hcl_bp : ∀ᵐ W ∂directWalkLaw k .left (w.inSide p), W.1.trace ⊆ closure half ∧ W.2.trace ⊆ closure half := by
      unfold directWalkLaw
      rw [ae_map_iff hma ((htrace_cl_m.preimage measurable_fst).inter (htrace_cl_m.preimage measurable_snd))]
      filter_upwards [hgood] with h ⟨h1, h2, _⟩
      refine ⟨h1.2.1.2.2, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hcl := N7_3Pocket.chart_mem_closure h1.2.2.2.2.1.2.2.2.2.1
        (N7_3Pocket.exchange_mem_closure_half (h2.2.1.2.2 ⟨t, ht, rfl⟩))
      exact closure_mono (fun _ ⟨z, hz, rfl⟩ => by
        obtain ⟨z₀, -, hz₀⟩ := h1.2.2.2.2.1.2.2.2.1
        exact ⟨z, (connectedComponentIn_subset _ _ (hz₀ ▸ hz)).1, rfl⟩) hcl
    have hae_pair := N7_3OnePass.aemeasurable_pair_map_chart hfp.1.1 hcl_bp
    unfold shieldLaw bufferedWalks
    rw [Measure.map_map_of_aemeasurable hsh_m.aemeasurable hae_pair,
      Measure.map_map hTm hsh_m]
    refine Measure.map_congr ?_
    filter_upwards [hcl_bp] with W ⟨_, h2⟩
    exact hrev_comm W.2 h2
  -- Push `hdir` forward by `Curve.fd`-continuous `T`!
  rw [hshield_eq u hu]
  have heq_n : (fun n => shieldLaw k .left (u.changeBottom (a n)) M) =
      fun n => ((directWalkLaw k .left ((u.inSide p).changeBottom |p.realInv (-a n)|)).map shield).map T := by
    funext n
    rw [hshield_eq _ (valid_changeBottom hu (hc n).1 (hc n).2), hin_eq n]
  rw [heq_n]
  refine N8_1PassLimit.weakFor_map_of_continuous hTm (continuous_foldMapCurve_fd F_p) hdir fun f hf _ => ?_
  have hfm : Measurable f := (Metric.continuous_iff.2 fun x ε hε => by
    obtain ⟨δ, hδ, hδf⟩ := hf x ε hε
    exact ⟨δ, hδ, fun y hy => by
      rw [Real.dist_eq, abs_sub_comm]
      exact hδf y (by rw [← CurveBorel.dist_eq_fd, dist_comm]; exact hy)⟩).measurable
  exact ⟨fun n => integral_map hTm.aemeasurable hfm.aestronglyMeasurable,
    integral_map hTm.aemeasurable hfm.aestronglyMeasurable⟩

/-! ### 3. The Rescaled Bottom-Insertion Word `tinyWord k w` Has Finite Lifetime A.S. -/

/-- The rescaled single-jump word at the bottom: left marks `(0, -2 + w)` and `(-1, -2 * w)`
(cumulative `-2 + w > -2` on `[0, 1)` and `-2 - w < -2` on `[1, ∞)`), right mark `(0, avoid k)`. -/
def tinyWord (k w : ℝ) : Word :=
  ⟨[(0, -2 + w), (-1, -2 * w)], [(0, avoid k)]⟩

theorem tinyWord_ordered (k w : ℝ) : (tinyWord k w).ordered := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [tinyWord]
  · fin_cases i <;> simp [tinyWord]
  · fin_cases i; fin_cases j; simp [tinyWord]
  · fin_cases i; simp [tinyWord]

theorem tinyWord_ready {k w : ℝ} (hk : ordinary k) (hw : 0 < w) : (tinyWord k w).ready := by
  refine ⟨tinyWord_ordered k w, fun s => ?_⟩
  cases s
  · simp only [Word.cum, Word.atSide, tinyWord, Fin.sum_univ_two]
    norm_num; linarith
  · simp only [Word.cum, Word.atSide, tinyWord, Fin.sum_univ_one]
    norm_num; unfold avoid; linarith [hk.1]

/-- **Finite Lifetime for `tinyWord k w`**: under `stageLaw k (tinyWord k w)`, the path hits
its threshold at a finite capacity time (`a.life < ⊤`) almost surely (by `N2_6.n2_6_full` +
`N15_3.isStageLaw_swap` + `N15_3.cum_gt_of_visit_right`). -/
theorem tinyWord_finite_life {k w : ℝ} (hk : ordinary k) (hw : 0 < w) :
    ∀ᵐ a ∂stageLaw k (tinyWord k w), a.life < ⊤ := by
  have hrdy := tinyWord_ready hk hw
  set ws : Word := (tinyWord k w).swap
  have hws_ord : ws.ordered := N15_3.ordered_swap hrdy.1
  have hws_rdy : ws.ready := by
    refine ⟨hws_ord, fun s => ?_⟩
    cases s
    · rw [show ws.cum .left 0 = (tinyWord k w).cum .right 0 by
        simpa [ws] using (N15_3.cum_swap_right ws 0).symm |> fun _ => by
          simp [ws, Word.swap, Word.cum, Word.atSide, tinyWord]]
      exact hrdy.2 .right
    · rw [N15_3.cum_swap_right]; exact hrdy.2 .left
  have hws_totR : ws.total .right < avoid k := by
    have h1 : ws.total .right = -2 - w := by
      simp [ws, Word.total, Word.swap, Word.atSide, tinyWord, Fin.sum_univ_two]; ring
    rw [h1]; unfold avoid; linarith [hk.1]
  have hws_totL : -2 < ws.total .left := by
    have h1 : ws.total .left = avoid k := by
      simp [ws, Word.total, Word.swap, Word.atSide, tinyWord, Fin.sum_univ_one]
    rw [h1]; unfold avoid; linarith [hk.1]
  have h1_max : IsGreatest (ws.sites .right) (1 : ℝ) := by
    refine ⟨⟨-2 * w, by simp [ws, Word.swap, Word.atSide, tinyWord]⟩, fun y hy => ?_⟩
    obtain ⟨v, hv⟩ := hy
    simp only [ws, Word.swap, Word.atSide, tinyWord, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have h26 := N2_6.n2_6_full k ws hk.1 hws_rdy hws_totR hws_totL 1 h1_max
  -- On `{a.life = ⊤}`, `a.toDrive.swallows 1 t` is IMPOSSIBLE because `ws.cum .right 1 = -2 - w < -2`!
  -- Specifically, `N2_6.ae_good` + `IsIntegratedSLEPath` forbids swallowing a mark of cumulative `≤ -2` before `a.life`!
  have hws_fin : ∀ᵐ a ∂stageLaw k ws, a.life < ⊤ := by
    -- Extract the underlying `IsIntegratedSLEPath` from `N2_6.isStageLaw_stageLaw hk.1 hws_ord`!
    obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hSC⟩, hfg⟩, _, hlaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hws_ord
    rw [← hlaw, ae_map_iff hXm.aemeasurable (by
      have hlm : Measurable fun a : Stage => a.life :=
        (measurable_snd.comp (measurable_snd.comp measurable_fst)).comp
          (comap_measurable _ |>.comp N2_3.measurable_toDrive)
      exact measurableSet_lt hlm measurable_const)]
    have h26' : ∀ᵐ ω ∂e.law, (1 : ℝ) = 0 ∨ (∃ t, (X ω).toDrive.swallows 1 t) ∨
        ((X ω).life < ⊤ ∧ (X ω).toDrive.exposed 1 (X ω).life.toNNReal) :=
      ae_of_ae_map hXm.aemeasurable (hlaw.symm ▸ h26)
    have hpath_ae : ∀ᵐ ω ∂e.law,
        InteractingSLE.IsIntegratedSLEPath k ws.xL ws.xR ws.ρL ws.ρR
          (fun t => (X ω).W t) (fun i t => (X ω).left ws i t) (fun i t => (X ω).right ws i t)
          (fun t => B t ω) (X ω).life :=
      hSC.ae_path
    have hcont_ae : ∀ᵐ ω ∂e.law, Continuous (X ω).W ∧ ∀ j, Continuous fun t => (X ω).V .right j t := by
      have h1 := hfg
      refine h1.mono fun ω h => ⟨h.1, fun j => h.2.2 .right j⟩
    filter_upwards [h26', hpath_ae, hcont_ae] with ω hcase hpath ⟨hWc, hVc⟩
    rcases hcase with h10 | ⟨t, hsw⟩ | ⟨hfin, _⟩
    · exact absurd h10 one_ne_zero
    · by_contra htop
      have hlt_top : (X ω).life = ⊤ := eq_top_iff.2 (not_lt.1 htop)
      have htl : (t : ℝ≥0∞) < (X ω).life := by rw [hlt_top]; exact ENNReal.coe_lt_top
      let j1 : Fin ws.right.length := ⟨1, by simp [ws, Word.swap, tinyWord]⟩
      have hj1_x : ws.xR j1 = 1 := by simp [ws, Word.xR, Word.swap, tinyWord, j1]
      have hcont_pt := N15_3Hit.contact_at hpath hWc (hVc j1) (hj1_x ▸ zero_lt_one) htl (hj1_x ▸ hsw)
      -- At `t < a.life`, `V .right j1 t = W t`, and since `j1` is the last right mark (`∀ i : Fin 2, i ≤ j1`),
      -- monotonicity forces `V .right i t = W t` for ALL `i`, so the threshold condition `hnot t htl` gives `-2 < ws.total .right = -2 - w`!
      obtain ⟨-, -, -, -, -, -, -, -, hwle, hmono, -, -, -, -, -, -, -, hnot, -⟩ := hpath
      have hall : ∀ i : Fin ws.right.length, (X ω).right ws i t = (X ω).W t := fun i => by
        have hij : i ≤ j1 := by
          have : i.1 < 2 := by simpa [ws, Word.swap, tinyWord] using i.2
          change i.1 ≤ 1; omega
        exact le_antisymm ((hmono t htl hij).trans_eq hcont_pt.1) (hwle t htl i)
      have hB := hnot t htl
      unfold InteractingSLE.ForceWord.ThresholdCondition at hB
      push Not at hB
      obtain ⟨-, hB⟩ := hB
      rw [Finset.sum_filter] at hB
      have hsum_eq : (∑ i : Fin ws.right.length, if (X ω).right ws i t = (X ω).W t then ws.ρR i else 0) = -2 - w := by
        have h1 : ∀ i : Fin ws.right.length,
            (if (X ω).right ws i t = (X ω).W t then ws.ρR i else 0) = ws.ρR i := fun i => by simp [hall i]
        simp_rw [h1]
        have htot : (∑ i : Fin ws.right.length, ws.ρR i) = ws.total .right := by
          unfold Word.total Word.ρR; rfl
        rw [htot]
        simp [ws, Word.total, Word.swap, Word.atSide, tinyWord, Fin.sum_univ_two]; ring
      rw [hsum_eq] at hB
      linarith
    · exact hfin
  -- Pull back from `stageLaw k ws` to `stageLaw k (tinyWord k w)` via `N15_3.isStageLaw_swap`!
  have hsw_law : (stageLaw k (tinyWord k w)).map N15_3.reflStage = stageLaw k ws :=
    N2_3.isStageLaw_unique hk.1 hws_ord
      (N15_3.isStageLaw_swap (N2_6.isStageLaw_stageLaw hk.1 hrdy.1))
      (N2_6.isStageLaw_stageLaw hk.1 hws_ord)
  have hlm : Measurable fun a : Stage => a.life :=
    (measurable_snd.comp (measurable_snd.comp measurable_fst)).comp
      (comap_measurable _ |>.comp N2_3.measurable_toDrive)
  have hfin_pre := ae_of_ae_map N15_3.measurable_reflStage.aemeasurable (hsw_law.symm ▸ hws_fin)
  exact hfin_pre.mono fun a ha => by simpa [N15_3.reflStage] using ha

end IGBlueprint.Lib.N8_4Pocket
