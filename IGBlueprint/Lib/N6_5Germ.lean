import IGBlueprint.Lib.N6_5FirstCase
import IGBlueprint.Lib.N6_3
import IGBlueprint.Lib.N6_3Iso
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Node 6.5, part 8: joint-germ triviality under the mixture `M_X` and a.e. constancy of `g`

Implements `IG.tex` 2652–2664 (100% strict, taking `Input6_3` as explicit premise):
* `endTrivial_mixture`: from `Input6_3` applied to `w` and `w.check`, every `JointGerm (twoEnds M_X)`
  event has measure `0` or `1` under `twoEnds M_X` (via the Borel limsup set `E` and the
  end-exchange isomorphism `T (c₁, c₂) = (c₂.map exchange, c₁.map exchange)`).
* `ae_const_of_stub_eq`: if `g : Curve → ℝ` is bounded Borel (`0 ≤ g ≤ 1`) and constant on fibers
  of `stubs r (x, x.rev)` on a full-`M_X`-measure set `G_X` for every small `r > 0`, then
  `∀ t, JointGerm (twoEnds M_X) {p | g p.1 ≤ t}`, hence by `endTrivial_mixture`,
  `∃ c : ℝ, ∀ᵐ x ∂M_X, g x = c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-! ### The end-exchange isomorphism on `Curve × Curve` -/

/-- The end-exchange map `(c₁, c₂) ↦ (c₂.map exchange, c₁.map exchange)` on `Curve × Curve`. -/
def swapExchange (p : Curve × Curve) : Curve × Curve :=
  (p.2.map exchange, p.1.map exchange)

theorem measurable_swapExchange : Measurable swapExchange :=
  ((N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable.comp measurable_snd).prodMk
    ((N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable.comp measurable_fst)

theorem swapExchange_invol (p : Curve × Curve) : swapExchange (swapExchange p) = p := by
  unfold swapExchange
  have h1 : ∀ c : Curve, (c.map exchange).map exchange = c := fun c => by
    rw [N1_1.map_eq_cmap N6_3.iso_exchange, N1_1.map_eq_cmap N6_3.iso_exchange]
    exact N1_1.cmap_invol N6_3.iso_exchange N3_2.exchange_exchange c
  exact Prod.ext (h1 p.1) (h1 p.2)

theorem rev_map_exchange (c : Curve) : (c.map exchange).rev = c.rev.map exchange := by
  have hex := N17_2Rev.continuous_exchange
  have h1 : c.map exchange = Curve.ofRaw (N17_2Chart.comp exchange c.rep hex.continuousOn (fun _ => mem_univ _)) :=
    N17_2Chart.map_eq isCompact_univ (fun _ _ => mem_univ _) hex.continuousOn
  have h2 : c.rev.map exchange = Curve.ofRaw (N17_2Chart.comp exchange (N17_2Rev.revRaw c.rep) hex.continuousOn (fun _ => mem_univ _)) := by
    rw [N17_2Rev.rev_eq c]
    exact N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) hex.continuousOn
  rw [h1, N17_2Rev.rev_ofRaw, h2]
  rfl

theorem rev_rev (c : Curve) : c.rev.rev = c := by
  rw [N17_2Rev.rev_eq c, N17_2Rev.rev_ofRaw]
  have h : N17_2Rev.revRaw (N17_2Rev.revRaw c.rep) = c.rep := by
    ext u
    simp [N17_2Rev.revRaw, unitInterval.symm_symm]
  rw [h, N17_2Chart.ofRaw_rep]

theorem twoEnds_reverseLaw (μ : Measure Curve) :
    (twoEnds μ).map swapExchange = twoEnds (reverseLaw μ) := by
  unfold twoEnds reverseLaw
  have hm_rev : Measurable (fun c : Curve => (c, c.rev)) :=
    measurable_id.prodMk N17_2Rev.continuous_rev.measurable
  rw [Measure.map_map measurable_swapExchange hm_rev,
    Measure.map_map hm_rev N17_2Rev.measurable_changeEnds]
  congr 1
  funext c
  simp only [Function.comp_apply, swapExchange, changeEnds]
  refine Prod.ext rfl ?_
  rw [rev_map_exchange, rev_rev]

theorem endReference_swapExchange {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (endReference k w).map swapExchange = endReference k w.check := by
  -- Check the four endpoint cumulatives of `w.check`:
  -- `w.check.cum .left 0 = w.total .right`, `w.check.cum .right 0 = w.total .left`,
  -- `w.check.total .right = w.cum .left 0`, `w.check.total .left = w.cum .right 0`.
  have hcl : w.check.cum .left 0 = w.total .right := by
    have he : w.check.atSide .left = w.checkSide .right := rfl
    rw [N14_1.cum_list', he, N7_1K.cum_checkSide w .right le_rfl, N7_1H.total_eq]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    by_cases h0 : m.1 = 0
    · simp [h0]
    · simp [h0, inv_pos.2 (abs_pos.2 h0)]
  have hcr : w.check.cum .right 0 = w.total .left := by
    have he : w.check.atSide .right = w.checkSide .left := rfl
    rw [N14_1.cum_list', he, N7_1K.cum_checkSide w .left le_rfl, N7_1H.total_eq]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    by_cases h0 : m.1 = 0
    · simp [h0]
    · simp [h0, inv_pos.2 (abs_pos.2 h0)]
  have htr : w.check.total .right = w.cum .left 0 := by
    rw [N7_1H.total_eq, N14_1.cum_list']
    show (w.checkSide .left |>.map Prod.snd).sum = _
    unfold Word.checkSide
    rw [List.map_cons, List.sum_cons, List.map_map, List.map_reverse, List.sum_reverse,
      N7_1H.total_eq]
    have hadd : ∀ l : Marks,
        (l.map Prod.snd).sum + ((l.filter fun m => m.1 ≠ 0).map fun m => -m.2).sum =
        (l.map fun m => if |m.1| ≤ 0 then m.2 else 0).sum := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, abs_nonpos_iff] at ih ⊢
        by_cases ha : a.1 = 0
        · simp [ha] at ih ⊢; linarith
        · simp [ha] at ih ⊢; linarith
    exact hadd (w.atSide .left)
  have htl : w.check.total .left = w.cum .right 0 := by
    rw [N7_1H.total_eq, N14_1.cum_list']
    show (w.checkSide .right |>.map Prod.snd).sum = _
    unfold Word.checkSide
    rw [List.map_cons, List.sum_cons, List.map_map, List.map_reverse, List.sum_reverse,
      N7_1H.total_eq]
    have hadd : ∀ l : Marks,
        (l.map Prod.snd).sum + ((l.filter fun m => m.1 ≠ 0).map fun m => -m.2).sum =
        (l.map fun m => if |m.1| ≤ 0 then m.2 else 0).sum := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, abs_nonpos_iff] at ih ⊢
        by_cases ha : a.1 = 0
        · simp [ha] at ih ⊢; linarith
        · simp [ha] at ih ⊢; linarith
    exact hadd (w.atSide .right)
  unfold endReference
  rw [hcl, hcr, htr, htl]
  set α := adjLaw k (w.cum .left 0) (w.cum .right 0)
  set β := adjLaw k (w.total .right) (w.total .left)
  haveI : IsProbabilityMeasure α := StageLaw.isProbabilityMeasure_chordal hk (N6_3.ordered_adjacent _ _)
  haveI : IsProbabilityMeasure β := StageLaw.isProbabilityMeasure_chordal hk (N6_3.ordered_adjacent _ _)
  have hm_ex : Measurable fun c : Curve => c.map exchange :=
    (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).measurable
  have hinv_ex : (inChart exchange β).map (fun c : Curve => c.map exchange) = β := by
    unfold inChart
    rw [Measure.map_map hm_ex hm_ex]
    have hcomp : ((fun c : Curve => c.map exchange) ∘ fun c : Curve => c.map exchange) = id :=
      funext fun c => by
        show (c.map exchange).map exchange = c
        rw [N1_1.map_eq_cmap N6_3.iso_exchange, N1_1.map_eq_cmap N6_3.iso_exchange]
        exact N1_1.cmap_invol N6_3.iso_exchange N3_2.exchange_exchange c
    rw [hcomp, Measure.map_id]
  haveI : IsProbabilityMeasure (inChart exchange β) :=
    (Measure.isProbabilityMeasure_map_iff hm_ex.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (inChart exchange α) :=
    (Measure.isProbabilityMeasure_map_iff hm_ex.aemeasurable).2 inferInstance
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply measurable_swapExchange (hA.prod hB)]
  have hpre : swapExchange ⁻¹' (A ×ˢ B) =
      ((fun c : Curve => c.map exchange) ⁻¹' B) ×ˢ ((fun c : Curve => c.map exchange) ⁻¹' A) := by
    ext p; simp [swapExchange, and_comm]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, mul_comm,
    ← Measure.map_apply hm_ex hA, ← Measure.map_apply hm_ex hB, hinv_ex]
  rfl

theorem stubs_swapExchange (r : ℝ) (p : Curve × Curve) :
    stubs r (swapExchange p) = swapExchange (stubs r p) := by
  unfold stubs swapExchange
  refine Prod.ext ?_ ?_
  · show (p.2.map exchange).stub r = (p.2.stub r).map exchange
    simp only [N1_1.map_eq_cmap N6_3.iso_exchange]
    exact N6_3.stub_cmap N6_3.iso_exchange p.2 r
  · show (p.1.map exchange).stub r = (p.1.stub r).map exchange
    simp only [N1_1.map_eq_cmap N6_3.iso_exchange]
    exact N6_3.stub_cmap N6_3.iso_exchange p.1 r

/-- **Joint-germ triviality under the mixture `M_X`**: from `Input6_3` for `w` and `w.check`,
every `JointGerm (twoEnds M_X)` set has measure `0` or `1` under `twoEnds M_X`. -/
theorem endTrivial_mixture {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (h63 : Input6_3) :
    let μX := chordal k w.check
    let νX := reverseLaw (chordal k w)
    let MX := (1 / 2 : ℝ≥0∞) • (μX + νX)
    EndTrivial MX := by
  intro μX νX MX A hA
  have hchk := N7_1K.legal_check hw
  have h63_chk := (h63 k w.check hk hchk).2
  have h63_w := (h63 k w hk hw).2
  -- Build a strict Borel limsup set `E` equal to `A` `twoEnds MX`-a.e. and strictly measurable
  -- in `observed (stubs r)` for every `r > 0`!
  have hC : ∀ n : ℕ, ∃ C : Set (Curve × Curve), MeasurableSet C ∧
      ∀ᵐ p ∂twoEnds MX, p ∈ A ↔ stubs (N6_3.rad n) p ∈ C := fun n => by
    obtain ⟨B, hB, hAB⟩ := hA (N6_3.rad n) (N6_3.rad_pos n)
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    exact ⟨C, hC, hAB⟩
  choose C hCm hAC using hC
  set E : Set (Curve × Curve) := {p | ∃ᶠ n in atTop, stubs (N6_3.rad n) p ∈ C n} with hEdef
  have hEm : MeasurableSet E :=
    N6_3.measurableSet_frequently fun n =>
      (hCm n).preimage (((N6_3.measurable_stub _).comp measurable_fst).prodMk
        ((N6_3.measurable_stub _).comp measurable_snd))
  have hAE : A =ᵐ[twoEnds MX] E := by
    filter_upwards [ae_all_iff.2 hAC] with p hp
    show (p ∈ A) = (p ∈ E)
    apply propext
    have h1 : (∃ᶠ n in atTop, stubs (N6_3.rad n) p ∈ C n) ↔ ∃ᶠ _ in atTop, p ∈ A :=
      frequently_congr (Eventually.of_forall fun n => (hp n).symm)
    simp only [hEdef, mem_setOf_eq, h1, frequently_const]
  -- `E` is strictly measurable in `observed (stubs r)` for EVERY `r > 0`!
  have hE_obs : ∀ r : ℝ, 0 < r → MeasurableSet[observed (stubs r)] E := by
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    have hradN : N6_3.rad N ≤ r := hN.le
    have hEeq : E = stubs r ⁻¹' {q | ∃ᶠ n in atTop,
        q ∈ (if N ≤ n then (stubs (N6_3.rad n)) ⁻¹' C n else ∅)} := by
      ext p
      simp only [hEdef, mem_setOf_eq, mem_preimage]
      rw [← N6_3.frequently_and_le_iff N (p := fun n => stubs (N6_3.rad n) p ∈ C n),
        ← N6_3.frequently_and_le_iff N]
      refine frequently_congr (Eventually.of_forall fun n => ?_)
      by_cases hn : N ≤ n
      · simp only [hn, true_and, if_true, mem_preimage]
        have hle : N6_3.rad n ≤ r := (N6_3.rad_anti hn).trans hradN
        have hss : stubs (N6_3.rad n) (stubs r p) = stubs (N6_3.rad n) p := by
          unfold stubs
          exact Prod.ext (N6_3.stub_stub p.1 (N6_3.rad_pos n) hle)
            (N6_3.stub_stub p.2 (N6_3.rad_pos n) hle)
        rw [hss]
      · simp [hn]
    rw [hEeq]
    refine MeasurableSpace.measurableSet_comap.2 ⟨_, N6_3.measurableSet_frequently fun n => ?_, rfl⟩
    split_ifs
    · exact (hCm n).preimage (((N6_3.measurable_stub _).comp measurable_fst).prodMk
        ((N6_3.measurable_stub _).comp measurable_snd))
    · exact MeasurableSet.empty
  -- Hence `JointGerm m E` holds for EVERY measure `m`!
  have hE_germ : ∀ m : Measure (Curve × Curve), JointGerm m E := fun m r hr =>
    ⟨E, hE_obs r hr, ae_of_all _ fun _ => Iff.rfl⟩
  -- Also `JointGerm m (swapExchange ⁻¹' E)` holds for EVERY measure `m`!
  have hE_swap_germ : ∀ m : Measure (Curve × Curve), JointGerm m (swapExchange ⁻¹' E) := by
    intro m r hr
    obtain ⟨D, hD, hDeq⟩ := MeasurableSpace.measurableSet_comap.1 (hE_obs r hr)
    refine ⟨swapExchange ⁻¹' E, ?_, ae_of_all _ fun _ => Iff.rfl⟩
    have hpre : swapExchange ⁻¹' E = stubs r ⁻¹' (swapExchange ⁻¹' D) := by
      rw [← hDeq]
      ext p
      simp only [mem_preimage, stubs_swapExchange]
    rw [hpre]
    exact MeasurableSpace.measurableSet_comap.2 ⟨swapExchange ⁻¹' D, measurable_swapExchange hD, rfl⟩
  -- Apply `CommonGerm` to `E` for `w.check` and to `swapExchange ⁻¹' E` for `w`!
  obtain ⟨h1_eq, h1_01⟩ := h63_chk E (hE_germ _)
  obtain ⟨h2_eq, -⟩ := h63_w (swapExchange ⁻¹' E) (hE_swap_germ _)
  have hν_E : twoEnds νX E = endReference k w.check E := by
    rw [← twoEnds_reverseLaw (chordal k w), ← endReference_swapExchange hk.1 hw.1,
      Measure.map_apply measurable_swapExchange hEm, Measure.map_apply measurable_swapExchange hEm]
    exact h2_eq
  have hMX_two : twoEnds MX = (1 / 2 : ℝ≥0∞) • (twoEnds μX + twoEnds νX) := by
    have hm_two : Measurable (fun c : Curve => (c, c.rev)) :=
      measurable_id.prodMk N17_2Rev.continuous_rev.measurable
    unfold twoEnds
    rw [show MX = (1 / 2 : ℝ≥0∞) • (μX + νX) from rfl,
      Measure.map_smul, Measure.map_add _ _ hm_two]
    exact hm_two.aemeasurable
  unfold ZeroOne
  rw [measure_congr hAE, hMX_two, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    hν_E, ← h1_eq]
  rcases h1_01 with h0 | h1
  · left; rw [h0]; simp
  · right
    rw [h1, one_div, show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-! ### From stub-fiber constancy to `JointGerm` and a.e. constancy -/

/-- If `g : Curve → ℝ` is measurable and bounded (`0 ≤ g ≤ 1`), and on a full-`MX`-measure set `GX`,
matching stubs at every small `r > 0` implies `g x₁ = g x₂`, then `∀ t, JointGerm (twoEnds MX) {p | g p.1 ≤ t}`. -/
theorem jointGerm_of_stub_eq {MX : Measure Curve} [IsProbabilityMeasure MX]
    {g : Curve → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {GX : Set Curve} (hGXm : MeasurableSet GX) (hGX0 : MX GXᶜ = 0)
    {r0 : ℝ} (hr0 : 0 < r0)
    (hstub : ∀ r : ℝ, 0 < r → r < r0 → ∀ x₁ ∈ GX, ∀ x₂ ∈ GX,
      x₁.stub r = x₂.stub r → x₁.rev.stub r = x₂.rev.stub r → g x₁ = g x₂)
    (t : ℝ) :
    JointGerm (twoEnds MX) {p | g p.1 ≤ t} := by
  -- For any `r > 0`, shrink to `r' := min r (r0 / 2) < r0`.
  -- Disintegrate `MX` along `S : Curve → Curve × Curve := fun x => (x.stub r', x.rev.stub r')`
  -- using `Measure.condKernel` on `MX.map (fun x => (S x, x))` (Curve is StandardBorel!).
  intro r hr
  set r' := min r (r0 / 2) with hr'def
  have hr'_pos : 0 < r' := lt_min hr (half_pos hr0)
  have hr'_le : r' ≤ r := min_le_left _ _
  have hr'_lt : r' < r0 := (min_le_right _ _).trans_lt (half_lt_self hr0)
  let S : Curve → Curve × Curve := fun x => (x.stub r', x.rev.stub r')
  have hSm : Measurable S :=
    (N6_3.measurable_stub r').prodMk ((N6_3.measurable_stub r').comp N17_2Rev.continuous_rev.measurable)
  set J : Measure ((Curve × Curve) × Curve) := MX.map (fun x => (S x, x)) with hJdef
  haveI hJprob : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hSm.prodMk measurable_id).aemeasurable).2 inferInstance
  have hJfst : J.fst = MX.map S := by
    have hpair_m : Measurable (fun x : Curve => (S x, x)) := hSm.prodMk measurable_id
    rw [Measure.fst, hJdef, Measure.map_map measurable_fst hpair_m]; rfl
  let κ : Kernel (Curve × Curve) Curve := J.condKernel
  have hJcomp : J = J.fst ⊗ₘ κ := J.disintegrate κ |>.symm
  -- Under `J`, `p.1 = S p.2` a.s. and `p.2 ∈ GX` a.s.
  have hJ_good : ∀ᵐ p ∂J, p.1 = S p.2 ∧ p.2 ∈ GX := by
    have hpair_m : Measurable (fun x : Curve => (S x, x)) := hSm.prodMk measurable_id
    have hEm : MeasurableSet {p : (Curve × Curve) × Curve | p.1 = S p.2 ∧ p.2 ∈ GX} :=
      (measurableSet_eq_fun measurable_fst (hSm.comp measurable_snd)).inter (measurable_snd hGXm)
    rw [hJdef, ae_map_iff hpair_m.aemeasurable hEm]
    have hGX_ae : ∀ᵐ x ∂MX, x ∈ GX := by
      rw [ae_iff]; exact hGX0
    filter_upwards [hGX_ae] with x hx
    exact ⟨rfl, hx⟩
  -- Hence for `J.fst`-a.e. `u`, `κ u`-a.e. `x` satisfies `S x = u ∧ x ∈ GX`.
  have hκ_good : ∀ᵐ u ∂J.fst, ∀ᵐ x ∂κ u, u = S x ∧ x ∈ GX := by
    have hEm : MeasurableSet {p : (Curve × Curve) × Curve | p.1 = S p.2 ∧ p.2 ∈ GX} :=
      (measurableSet_eq_fun measurable_fst (hSm.comp measurable_snd)).inter (measurable_snd hGXm)
    rw [hJcomp, Measure.ae_compProd_iff (p := fun p => p.1 = S p.2 ∧ p.2 ∈ GX) hEm] at hJ_good
    exact hJ_good
  -- Define Borel measurable `φ u := ∫ x, g x ∂κ u`.
  let φ : Curve × Curve → ℝ := fun u => ∫ x, g x ∂κ u
  have hφm : Measurable φ := by
    -- `g ≥ 0` and `g ≤ 1`, so `φ u = (∫⁻ x, ENNReal.ofReal (g x) ∂κ u).toReal`!
    have hφ_eq : φ = fun u => (∫⁻ x, ENNReal.ofReal (g x) ∂κ u).toReal := by
      funext u
      have hIg : Integrable g (κ u) :=
        Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hg1 x)
      rw [← ofReal_integral_eq_lintegral_ofReal hIg (ae_of_all _ hg0),
        ENNReal.toReal_ofReal (integral_nonneg hg0)]
    rw [hφ_eq]
    exact (Measurable.lintegral_kernel_prod_right' (f := fun p : (Curve × Curve) × Curve =>
      ENNReal.ofReal (g p.2)) (hgm.comp measurable_snd).ennreal_ofReal).ennreal_toReal
  -- For `J.fst`-a.e. `u`, `g x = φ u` for `κ u`-a.e. `x`!
  have hκ_const : ∀ᵐ u ∂J.fst, ∀ᵐ x ∂κ u, g x = φ u := by
    filter_upwards [hκ_good] with u hu
    obtain ⟨x0, hx0S, hx0G⟩ := hu.exists
    have hconst_u : ∀ᵐ x ∂κ u, g x = g x0 := by
      filter_upwards [hu] with x ⟨hxS, hxG⟩
      have hSeq : S x = S x0 := hxS.symm.trans hx0S
      exact hstub r' hr'_pos hr'_lt x hxG x0 hx0G (congrArg Prod.fst hSeq) (congrArg Prod.snd hSeq)
    have hφu : φ u = g x0 := by
      dsimp [φ]
      rw [integral_congr_ae hconst_u, integral_const, probReal_univ, one_smul]
    filter_upwards [hconst_u] with x hx
    exact hx.trans hφu.symm
  -- Pull back to `J` and then to `MX`: `∀ᵐ x ∂MX, g x = φ (S x)`.
  have hg_eq : ∀ᵐ x ∂MX, g x = φ (S x) := by
    have hEm : MeasurableSet {p : (Curve × Curve) × Curve | g p.2 = φ p.1} :=
      measurableSet_eq_fun (hgm.comp measurable_snd) (hφm.comp measurable_fst)
    have hJeq : ∀ᵐ p ∂J, g p.2 = φ p.1 := by
      rw [hJcomp, Measure.ae_compProd_iff (p := fun p => g p.2 = φ p.1) hEm]
      exact hκ_const
    have hpair_m : Measurable (fun x : Curve => (S x, x)) := hSm.prodMk measurable_id
    rw [hJdef, ae_map_iff hpair_m.aemeasurable hEm] at hJeq
    exact hJeq
  -- Express `S x = stubs r' (x, x.rev) = stubs r' (stubs r (x, x.rev))`!
  let D : Set (Curve × Curve) := {q | φ (stubs r' q) ≤ t}
  have hDm : MeasurableSet D :=
    measurableSet_le (hφm.comp (((N6_3.measurable_stub r').comp measurable_fst).prodMk
      ((N6_3.measurable_stub r').comp measurable_snd))) measurable_const
  refine ⟨stubs r ⁻¹' D, MeasurableSpace.measurableSet_comap.2 ⟨D, hDm, rfl⟩, ?_⟩
  unfold twoEnds
  have hm2 : Measurable (fun x : Curve => (x, x.rev)) :=
    measurable_id.prodMk N17_2Rev.continuous_rev.measurable
  have hset_eq : MeasurableSet {p : Curve × Curve | (g p.1 ≤ t) ↔ p ∈ stubs r ⁻¹' D} := by
    have h1 : MeasurableSet {p : Curve × Curve | g p.1 ≤ t} :=
      measurableSet_le (hgm.comp measurable_fst) measurable_const
    have h2 : MeasurableSet (stubs r ⁻¹' D) :=
      (((N6_3.measurable_stub r).comp measurable_fst).prodMk
        ((N6_3.measurable_stub r).comp measurable_snd)) hDm
    exact (h1.inter h2).union (h1.compl.inter h2.compl) |>.congr (by
      ext p; simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq]; tauto)
  change ∀ᵐ p ∂MX.map (fun x : Curve => (x, x.rev)), (g p.1 ≤ t) ↔ p ∈ stubs r ⁻¹' D
  rw [ae_map_iff hm2.aemeasurable hset_eq]
  filter_upwards [hg_eq] with x hx
  show (g x ≤ t) ↔ φ (stubs r' (stubs r (x, x.rev))) ≤ t
  have hss : stubs r' (stubs r (x, x.rev)) = S x := by
    unfold stubs S
    exact Prod.ext (N6_3.stub_stub x hr'_pos hr'_le) (N6_3.stub_stub x.rev hr'_pos hr'_le)
  rw [hss, hx]

/-- A `[0, 1]`-valued function whose sublevel sets are all `0-1` under a probability measure `MX`
is `MX`-almost everywhere constant. -/
theorem ae_const_of_zeroOne_sublevel {MX : Measure Curve} [IsProbabilityMeasure MX]
    {g : Curve → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (h01 : ∀ t : ℝ, MX {x | g x ≤ t} = 0 ∨ MX {x | g x ≤ t} = 1) :
    ∃ c : ℝ, ∀ᵐ x ∂MX, g x = c := by
  let S : Set ℝ := {t : ℝ | MX {x | g x ≤ t} = 1}
  have h1S : (1 : ℝ) ∈ S := by
    show MX {x | g x ≤ 1} = 1
    have : {x | g x ≤ 1} = univ := eq_univ_of_forall hg1
    rw [this, measure_univ]
  have hbdd : BddBelow S := by
    refine ⟨-1, fun t ht => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hempty : {x | g x ≤ t} = ∅ := by
      ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [hg0 x]
    have h0 : MX {x | g x ≤ t} = 0 := by rw [hempty, measure_empty]
    have h1 : MX {x | g x ≤ t} = 1 := ht
    rw [h0] at h1
    exact zero_ne_one h1
  set c := sInf S with hcdef
  refine ⟨c, ?_⟩
  have hle : ∀ n : ℕ, MX {x | g x ≤ c + 1 / ((n : ℝ) + 1)} = 1 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, htS, htc⟩ := Real.lt_sInf_add_pos ⟨1, h1S⟩ hpos
    have hsub : {x | g x ≤ t} ⊆ {x | g x ≤ c + 1 / ((n : ℝ) + 1)} :=
      fun x hx => hx.trans htc.le
    exact le_antisymm (prob_le_one) ((htS ▸ measure_mono hsub : (1 : ℝ≥0∞) ≤ _))
  have hgt : ∀ n : ℕ, MX {x | g x ≤ c - 1 / ((n : ℝ) + 1)} = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases h01 (c - 1 / ((n : ℝ) + 1)) with h0 | h1
    · exact h0
    · exfalso
      have hle_c := csInf_le hbdd h1
      linarith
  have hae_le : ∀ᵐ x ∂MX, ∀ n : ℕ, g x ≤ c + 1 / ((n : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    exact ae_iff.2 ((prob_compl_eq_zero_iff (measurableSet_le hgm measurable_const)).2 (hle n))
  have hae_gt : ∀ᵐ x ∂MX, ∀ n : ℕ, c - 1 / ((n : ℝ) + 1) < g x := by
    rw [ae_all_iff]
    intro n
    have := measure_eq_zero_iff_ae_notMem.1 (hgt n)
    exact this.mono fun x hx => not_le.1 hx
  filter_upwards [hae_le, hae_gt] with x h1 h2
  refine le_antisymm ?_ ?_
  · exact le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h1 n]
  · exact le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h2 n]

/-- Combined germ-constancy theorem: if `g` is constant on small-stub fibers on `GX`, then
`g` is `MX`-a.e. constant. -/
theorem ae_const_of_stub_eq_mixture {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (h63 : Input6_3)
    {g : Curve → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {GX : Set Curve} (hGXm : MeasurableSet GX)
    (hGX0 : ((1 / 2 : ℝ≥0∞) • (chordal k w.check + reverseLaw (chordal k w))) GXᶜ = 0)
    {r0 : ℝ} (hr0 : 0 < r0)
    (hstub : ∀ r : ℝ, 0 < r → r < r0 → ∀ x₁ ∈ GX, ∀ x₂ ∈ GX,
      x₁.stub r = x₂.stub r → x₁.rev.stub r = x₂.rev.stub r → g x₁ = g x₂) :
    ∃ c : ℝ, ∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • (chordal k w.check + reverseLaw (chordal k w))), g x = c := by
  set MX := (1 / 2 : ℝ≥0∞) • (chordal k w.check + reverseLaw (chordal k w))
  haveI : IsProbabilityMeasure (chordal k w.check) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (N7_1K.ordered_check hw.1)
  haveI : IsProbabilityMeasure (chordal k w) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  haveI : IsProbabilityMeasure (reverseLaw (chordal k w)) :=
    (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure MX := by
    refine ⟨?_⟩
    show ((1 / 2 : ℝ≥0∞) • (chordal k w.check + reverseLaw (chordal k w))) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, measure_univ,
      one_div, show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have htriv := endTrivial_mixture hk hw h63
  refine ae_const_of_zeroOne_sublevel hgm hg0 hg1 fun t => ?_
  have hJ := jointGerm_of_stub_eq hgm hg0 hg1 hGXm hGX0 hr0 hstub t
  have h01 := htriv {p | g p.1 ≤ t} hJ
  have hmeas : MeasurableSet {p : Curve × Curve | g p.1 ≤ t} :=
    measurableSet_le (hgm.comp measurable_fst) measurable_const
  have heq : twoEnds MX {p | g p.1 ≤ t} = MX {x | g x ≤ t} := by
    have hm_two : Measurable (fun c : Curve => (c, c.rev)) :=
      measurable_id.prodMk N17_2Rev.continuous_rev.measurable
    unfold twoEnds
    rw [Measure.map_apply hm_two hmeas]
    rfl
  rwa [ZeroOne, heq] at h01

end IGBlueprint.Lib.N6_5
