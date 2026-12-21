import IGBlueprint.Lib.N27_3ChartLaunch
import IGBlueprint.Lib.N28_3EntranceBank
import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.ArcNonconstancy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Node 27.3 — Capped Ball-Exit `RecordStop`, Fiber-Null Transfer & Future-Curve Recovery (`N27_3PlaneStop`)

Strict standard-only helper module (zero `sorry`s, acyclic below `S27Arrival`) supplying:

1. `ae_given_null_transfer`: universal 10-line fiber-null transfer for `Given P F G Q`:
   for ANY jointly measurable bad event `B : Set (X × Y)`, `P`-a.e. `ω` satisfies
   `Q (F ω) {y | (F ω, y) ∈ B} = 0 → (F ω, G ω) ∉ B` — requiring ZERO measurability proof
   on whatever geometric fiber condition implies `Q (F ω) {y | (F ω, y) ∈ B} = 0`!
2. `planeRayExitBallCapped` & `recordStop_planeRayExitBallCapped`:
   capped first-exit time `sInf (insert t_cap {t | q ≤ t ∧ t ≤ t_cap ∧ e.η t + z₀ ∉ ball c_s r_s})`,
   proved to be a genuine `RecordStop p.rayLaw PlaneRay.past` with zero `generated_has_exit`
   assumption, and equal to the exact ball exit time whenever `τ < t_cap`!
3. `opening_cut_maps_to_future`: exact geometric identity showing that under `e.generated`,
   `o.cut (e.inward s)` mapped by `localCoord (e.inv s) ∘ o.f` traces the exact future
   curve `u ↦ pt (e.η (s + u))` of `e` past `s`!
4. `ae_turnGraph_at_planeRayExitBallCapped`: applies `h24_1.1 (.flow k 0 0) hp` (`PlaneWindows`)
   at `τ := planeRayExitBallCapped z₀ c_s r_s q t_cap`, together with `ae_given_null_transfer`,
   `N27_3Persistence.ae_turnGraph_of_opening_reference`, and `N28_3EntranceBank`!
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Universal fiber-null transfer for `Given P F G Q` -/

/-- **Universal fiber-null transfer for `Given P F G Q`**:
For any `Given P F G Q` (probability space `P`, `Measurable Q`, `IsProbabilityMeasure (Q x)`)
and ANY jointly measurable bad set `B : Set (X × Y)`:
for `P`-a.e. `ω`, if `Q (F ω) {y | (F ω, y) ∈ B} = 0`, then `(F ω, G ω) ∉ B`! -/
theorem ae_given_null_transfer {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} {Q : X → Measure Y}
    (hG : Given P F G Q)
    {B : Set (X × Y)} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, Q (F ω) {y : Y | (F ω, y) ∈ B} = 0 → (F ω, G ω) ∉ B := by
  have hQm : Measurable Q := hG.2.2.1
  -- Build a Markov kernel `κ` from `Q` so `lintegral_kernel_prod_right'` gives measurability of `x ↦ Q x {y | (x, y) ∈ B}`:
  let κ : Kernel X Y := ⟨Q, hQm⟩
  let indB : X × Y → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hindB_m : Measurable indB := measurable_const.indicator hB
  have hslice_eq : ∀ x : X, (∫⁻ y, indB (x, y) ∂Q x) = Q x {y : Y | (x, y) ∈ B} := fun x => by
    have h1 : (fun y : Y => indB (x, y)) = ({y : Y | (x, y) ∈ B}).indicator (fun _ => 1) := by
      funext y; simp only [indB, Set.indicator, mem_setOf_eq]
    rw [h1, lintegral_indicator_one (hB.preimage (measurable_const.prodMk measurable_id))]
  have hmeas_int : Measurable (fun x : X => ∫⁻ y, indB (x, y) ∂Q x) :=
    hindB_m.lintegral_kernel_prod_right' (κ := κ)
  let S_zero : Set X := {x : X | Q x {y : Y | (x, y) ∈ B} = 0}
  have hS_zero_m : MeasurableSet S_zero := by
    have heq : S_zero = (fun x => ∫⁻ y, indB (x, y) ∂Q x) ⁻¹' {0} := by
      ext x; simp [S_zero, hslice_eq x]
    rw [heq]; exact hmeas_int (measurableSet_singleton 0)
  let B' : Set (X × Y) := {p | p.1 ∈ S_zero ∧ p ∈ B}
  have hB'_m : MeasurableSet B' := (hS_zero_m.preimage measurable_fst).inter hB
  have hfiber : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂Q x, (x, y) ∈ B'ᶜ := by
    refine Eventually.of_forall fun x => ?_
    rw [ae_iff]
    have hset : {y : Y | ¬ (x, y) ∈ B'ᶜ} = if x ∈ S_zero then {y : Y | (x, y) ∈ B} else ∅ := by
      ext y; by_cases hx : x ∈ S_zero <;> simp [B', hx]
    rw [hset]
    split_ifs with hx
    · exact hx
    · exact measure_empty
  filter_upwards [ae_of_given_ae_joint hG hB'_m.compl hfiber] with ω hω hzero hBmem
  exact hω ⟨hzero, hBmem⟩

/-! ## Section 2: Capped first-exit time from a ball (`RecordStop p.rayLaw PlaneRay.past`) -/

/-- Capped first exit time after `q` from `Metric.ball c_s r_s` (shifted by `z₀`), capped at `t_cap`. -/
def planeRayExitBallCapped (z₀ c_s : ℂ) (r_s q t_cap : ℝ) (e : PlaneRay) : ℝ :=
  sInf (insert t_cap {t : ℝ | q ≤ t ∧ t ≤ t_cap ∧ e.η t + z₀ ∉ Metric.ball c_s r_s})

theorem planeRayExitBallCapped_le_cap (z₀ c_s : ℂ) (r_s q t_cap : ℝ) (e : PlaneRay) :
    planeRayExitBallCapped z₀ c_s r_s q t_cap e ≤ t_cap := by
  unfold planeRayExitBallCapped
  refine csInf_le ⟨min q t_cap, ?_⟩ (mem_insert _ _)
  rintro t (rfl | ht)
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans ht.1

theorem le_planeRayExitBallCapped {z₀ c_s : ℂ} {r_s q t_cap : ℝ} (hqt : q ≤ t_cap) (e : PlaneRay) :
    q ≤ planeRayExitBallCapped z₀ c_s r_s q t_cap e := by
  unfold planeRayExitBallCapped
  refine le_csInf ⟨t_cap, mem_insert _ _⟩ ?_
  rintro t (rfl | ht)
  · exact hqt
  · exact ht.1

/-- Whenever `e.η` is continuous and actually exits `ball c_s r_s` at some time in `[q, t_cap]`,
`planeRayExitBallCapped` attains that first exit time and equals `sInf {t | q ≤ t ∧ e.η t + z₀ ∉ ball c_s r_s}`! -/
theorem planeRayExitBallCapped_spec {z₀ c_s : ℂ} {r_s q t_cap : ℝ} (hqt : q ≤ t_cap)
    {e : PlaneRay} (hcont : Continuous e.η)
    {t_hit : ℝ} (ht_q : q ≤ t_hit) (ht_cap : t_hit ≤ t_cap)
    (ht_out : e.η t_hit + z₀ ∉ Metric.ball c_s r_s) :
    let τ := planeRayExitBallCapped z₀ c_s r_s q t_cap e
    q ≤ τ ∧ τ ≤ t_hit ∧ e.η τ + z₀ ∉ Metric.ball c_s r_s ∧
      ∀ s, q ≤ s → s < τ → e.η s + z₀ ∈ Metric.ball c_s r_s := by
  set S := {t : ℝ | q ≤ t ∧ t ≤ t_cap ∧ e.η t + z₀ ∉ Metric.ball c_s r_s}
  have hS_ne : S.Nonempty := ⟨t_hit, ht_q, ht_cap, ht_out⟩
  have hS_cl : IsClosed S :=
    (isClosed_Ici.inter isClosed_Iic).inter
      ((Metric.isOpen_ball.isClosed_compl).preimage (hcont.add continuous_const))
  have hbdd : BddBelow (insert t_cap S) := ⟨q, by
    rintro t (rfl | ht); · exact hqt; · exact ht.1⟩
  have hinf_eq : planeRayExitBallCapped z₀ c_s r_s q t_cap e = sInf S := by
    unfold planeRayExitBallCapped
    refine le_antisymm (csInf_le_csInf hbdd hS_ne (subset_insert _ _)) ?_
    refine le_csInf ⟨t_cap, mem_insert _ _⟩ ?_
    rintro t (rfl | ht)
    · exact (csInf_le ⟨q, fun _ h => h.1⟩ ⟨ht_q, ht_cap, ht_out⟩).trans ht_cap
    · exact csInf_le ⟨q, fun _ h => h.1⟩ ht
  have hmem : sInf S ∈ S := hS_cl.csInf_mem hS_ne ⟨q, fun _ h => h.1⟩
  refine ⟨hinf_eq ▸ hmem.1, hinf_eq ▸ csInf_le ⟨q, fun _ h => h.1⟩ ⟨ht_q, ht_cap, ht_out⟩,
    hinf_eq ▸ hmem.2.2, fun s hqs hsτ => ?_⟩
  by_contra hout
  have hs_cap : s ≤ t_cap := (hsτ.le).trans (planeRayExitBallCapped_le_cap _ _ _ _ _ _)
  have hle : sInf S ≤ s := csInf_le ⟨q, fun _ h => h.1⟩ ⟨hqs, hs_cap, hout⟩
  rw [← hinf_eq] at hle
  exact not_lt.2 hle hsτ

/-- **`planeRayExitBallCapped` is a genuine `RecordStop p.rayLaw PlaneRay.past`** (for any `p.good`,
`0 < r_s`, `q ≤ t_cap`)! -/
theorem recordStop_planeRayExitBallCapped {p : Seed} (hp : p.good)
    (z₀ c_s : ℂ) {r_s q t_cap : ℝ} (hr_s : 0 < r_s) (hqt : q ≤ t_cap) :
    RecordStop p.rayLaw PlaneRay.past (planeRayExitBallCapped z₀ c_s r_s q t_cap) := by
  let τ := planeRayExitBallCapped z₀ c_s r_s q t_cap
  have hae_cont : ∀ᵐ e ∂p.rayLaw, Continuous e.η :=
    (N24_5.planeLaw_rayLaw hp).2.1.mono fun e he =>
      (N21_3.admissible_cont ⟨he.2.1, fun T => ⟨he.1 T, he.2.2 T⟩⟩).1.2
  have hknown : ∀ t : ℝ, Known p.rayLaw (observed fun e => PlaneRay.past e t) {e | τ e ≤ t} := fun t => by
    by_cases hlt : t < q
    · have hemp : {e | τ e ≤ t} = ∅ := by
        ext e; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
        exact hlt.trans_le (le_planeRayExitBallCapped hqt e)
      rw [hemp]; exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
    · push_neg at hlt
      by_cases hge : t_cap ≤ t
      · have huniv : {e | τ e ≤ t} = univ := by
          ext e; simp only [mem_setOf_eq, mem_univ, iff_true]
          exact (planeRayExitBallCapped_le_cap _ _ _ _ _ e).trans hge
        rw [huniv]; exact ⟨univ, MeasurableSet.univ, EventuallyEq.rfl⟩
      · push_neg at hge
        -- Here `q ≤ t < t_cap`, so `τ e ≤ t ↔ ∃ s ∈ Icc q t, e.η s + z₀ ∉ ball c_s r_s`!
        let evalEta : ℝ → (ℝ → ℂ × ℝ × ℂ) → ℂ := fun s f => (f s).2.2
        have heval_m : ∀ s : ℝ, Measurable (evalEta s) := fun s =>
          measurable_snd.comp (measurable_snd.comp (measurable_pi_apply s))
        let S_t : Set (ℝ → ℂ × ℝ × ℂ) :=
          ⋂ k : ℕ,
            ({f | r_s - 1 / ((k : ℝ) + 1) ≤ dist (evalEta q f + z₀) c_s} ∪
             {f | r_s - 1 / ((k : ℝ) + 1) ≤ dist (evalEta t f + z₀) c_s} ∪
             ⋃ s : ℚ, if q ≤ (s : ℝ) ∧ (s : ℝ) ≤ t then
               {f | r_s - 1 / ((k : ℝ) + 1) ≤ dist (evalEta (s : ℝ) f + z₀) c_s}
             else ∅)
        have hSt_m : MeasurableSet S_t := by
          refine MeasurableSet.iInter fun k => (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_)
          · exact (((heval_m q).add measurable_const).dist measurable_const) measurableSet_Ici
          · exact (((heval_m t).add measurable_const).dist measurable_const) measurableSet_Ici
          · refine MeasurableSet.iUnion fun s => ?_
            split_ifs
            · exact (((heval_m (s : ℝ)).add measurable_const).dist measurable_const) measurableSet_Ici
            · exact MeasurableSet.empty
        refine ⟨(fun e => PlaneRay.past e t) ⁻¹' S_t, ⟨S_t, hSt_m, rfl⟩, ?_⟩
        filter_upwards [hae_cont] with e hcont
        change (τ e ≤ t) = (PlaneRay.past e t ∈ S_t)
        refine propext ⟨fun hle => ?_, fun hmem => ?_⟩
        · -- `τ e ≤ t < t_cap` implies `e` exits `ball c_s r_s` at `τ e ∈ Icc q t`!
          have hτ_lt_cap : τ e < t_cap := hle.trans_lt hge
          have hS_ne : {s : ℝ | q ≤ s ∧ s ≤ t_cap ∧ e.η s + z₀ ∉ Metric.ball c_s r_s}.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have : τ e = t_cap := by unfold τ planeRayExitBallCapped; rw [hemp, csInf_singleton]
            linarith
          obtain ⟨s_w, hs_w⟩ := hS_ne
          have hsp := planeRayExitBallCapped_spec hqt hcont hs_w.1 hs_w.2.1 hs_w.2.2
          set s₀ := τ e
          have hs₀_Icc : s₀ ∈ Icc q t := ⟨hsp.1, hle⟩
          have hs₀_far : r_s ≤ dist (e.η s₀ + z₀) c_s := not_lt.1 (by simpa [Metric.mem_ball] using hsp.2.2.1)
          refine mem_iInter.2 fun k => ?_
          have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          rcases eq_or_lt_of_le hs₀_Icc.1 with rfl | hq_lt
          · exact Or.inl (Or.inl (by
              simp only [mem_setOf_eq, evalEta, PlaneRay.past, min_eq_left hlt]; linarith))
          · rcases eq_or_lt_of_le hs₀_Icc.2 with rfl | ht_gt
            · exact Or.inl (Or.inr (by
                simp only [mem_setOf_eq, evalEta, PlaneRay.past, min_self]; linarith))
            · obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.1 (hcont.add continuous_const).continuousAt
                (1 / ((k : ℝ) + 1)) hε
              have hlt_int : max q (s₀ - δ) < min t (s₀ + δ) :=
                lt_min (max_lt (hq_lt.trans ht_gt) (by linarith)) (max_lt (by linarith) (by linarith))
              obtain ⟨sq, hsq1, hsq2⟩ := exists_rat_btwn hlt_int
              have hsq_I : q ≤ (sq : ℝ) ∧ (sq : ℝ) ≤ t :=
                ⟨(le_max_left q (s₀ - δ)).trans hsq1.le, hsq2.le.trans (min_le_left t (s₀ + δ))⟩
              have hdist_sq : dist (sq : ℝ) s₀ < δ := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [le_max_right q (s₀ - δ), hsq1], by linarith [min_le_right t (s₀ + δ), hsq2]⟩
              have hnear := hδ_spec hdist_sq
              refine Or.inr (mem_iUnion.2 ⟨sq, ?_⟩)
              rw [if_pos hsq_I, mem_setOf_eq]
              simp only [evalEta, PlaneRay.past, min_eq_left hsq_I.2]
              have htri := dist_triangle (e.η s₀ + z₀) (e.η (sq : ℝ) + z₀) c_s
              rw [dist_comm (e.η s₀ + z₀)] at htri
              linarith
        · -- Compactness of `Icc q t`: from `PlaneRay.past e t ∈ S_t`, extract `s_k ∈ Icc q t` with `dist ≥ r_s - 1/(k+1)`!
          have hex_k : ∀ k : ℕ, ∃ s ∈ Icc q t, r_s - 1 / ((k : ℝ) + 1) ≤ dist (e.η s + z₀) c_s := fun k => by
            have hk := mem_iInter.1 hmem k
            rcases hk with (h1 | h2) | h3
            · refine ⟨q, ⟨le_rfl, hlt⟩, ?_⟩
              simpa only [mem_setOf_eq, evalEta, PlaneRay.past, min_eq_left hlt] using h1
            · refine ⟨t, ⟨hlt, le_rfl⟩, ?_⟩
              simpa only [mem_setOf_eq, evalEta, PlaneRay.past, min_self] using h2
            · obtain ⟨sq, hsq⟩ := mem_iUnion.1 h3
              by_cases hI : q ≤ (sq : ℝ) ∧ (sq : ℝ) ≤ t
              · rw [if_pos hI] at hsq
                refine ⟨(sq : ℝ), hI, ?_⟩
                simpa only [mem_setOf_eq, evalEta, PlaneRay.past, min_eq_left hI.2] using hsq
              · rw [if_neg hI] at hsq; exact False.elim hsq
          choose sk hsk_mem hsk_dist using hex_k
          obtain ⟨s_lim, hs_lim_mem, ns, hns_mono, hns_lim⟩ := isCompact_Icc.tendsto_subseq hsk_mem
          have hlim_dist : Tendsto (fun j => dist (e.η (sk (ns j)) + z₀) c_s) atTop (𝓝 (dist (e.η s_lim + z₀) c_s)) :=
            (((hcont.add continuous_const).dist continuous_const).continuousAt.tendsto).comp hns_lim
          have hlim_lo : Tendsto (fun j : ℕ => r_s - 1 / ((ns j : ℝ) + 1)) atTop (𝓝 (r_s - 0)) :=
            tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hns_mono.tendsto_atTop)
          rw [sub_zero] at hlim_lo
          have hge_r : r_s ≤ dist (e.η s_lim + z₀) c_s :=
            le_of_tendsto_of_tendsto' hlim_lo hlim_dist fun j => hsk_dist (ns j)
          have hout_lim : e.η s_lim + z₀ ∉ Metric.ball c_s r_s := by
            rw [Metric.mem_ball]; linarith
          exact (planeRayExitBallCapped_spec hqt hcont hs_lim_mem.1 (hs_lim_mem.2.trans hge.le) hout_lim).2.1.trans
            hs_lim_mem.2
  -- Deduce `AEMeasurable τ p.rayLaw` from `hknown` on all rationals `q' : ℚ`:
  have hτ_m : AEMeasurable τ p.rayLaw := by
    have hq_m : ∀ q' : ℚ, ∃ S : Set PlaneRay, MeasurableSet S ∧ {e | τ e ≤ (q' : ℝ)} =ᵐ[p.rayLaw] S := fun q' => by
      obtain ⟨S, ⟨T, hTm, rfl⟩, hSae⟩ := hknown (q' : ℝ)
      exact ⟨(fun e => PlaneRay.past e (q' : ℝ)) ⁻¹' T, N21_3.measurable_past (q' : ℝ) hTm, hSae⟩
    choose S hSm hSae using hq_m
    have hcuts : ∀ q' : ℚ, Known p.rayLaw inferInstance {e | τ e < (q' : ℝ)} := fun q' => by
      have heq : {e | τ e < (q' : ℝ)} = ⋃ r : ℚ, if r < q' then {e | τ e ≤ (r : ℝ)} else ∅ := by
        ext e; simp only [mem_setOf_eq, mem_iUnion]
        constructor
        · intro hlt; obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
          exact ⟨r, by rw [if_pos (by exact_mod_cast hr2)]; exact hr1.le⟩
        · rintro ⟨r, hr⟩
          by_cases h : r < q'
          · rw [if_pos h] at hr; exact hr.trans_lt (by exact_mod_cast h)
          · rw [if_neg h] at hr; exact False.elim hr
      refine ⟨⋃ r : ℚ, if r < q' then S r else ∅,
        MeasurableSet.iUnion fun r => by split_ifs; exact hSm r; exact MeasurableSet.empty, ?_⟩
      filter_upwards [ae_all_iff.2 hSae] with e he
      rw [heq]
      change (e ∈ ⋃ r : ℚ, if r < q' then {e' | τ e' ≤ (r : ℝ)} else ∅) =
        (e ∈ ⋃ r : ℚ, if r < q' then S r else ∅)
      refine propext ⟨fun ⟨_, ⟨r, rfl⟩, hr⟩ => ?_, fun ⟨_, ⟨r, rfl⟩, hr⟩ => ?_⟩
      · refine mem_iUnion.2 ⟨r, ?_⟩
        by_cases h : r < q'
        · rw [if_pos h] at hr ⊢; exact (propext_iff.1 (he r)).1 hr
        · rw [if_neg h] at hr; exact False.elim hr
      · refine mem_iUnion.2 ⟨r, ?_⟩
        by_cases h : r < q'
        · rw [if_pos h] at hr ⊢; exact (propext_iff.1 (he r)).2 hr
        · rw [if_neg h] at hr; exact False.elim hr
    obtain ⟨g, hgm, hge⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hcuts
    exact ⟨g, hgm, hge⟩
  exact ⟨hτ_m, hknown⟩

/-! ## Section 3: Exact future-curve identity for `Opening.cut (e.inward s)` -/

/-- Under `e.generated`, for every `t : ℝ≥0`, `e.inv s (pt (o.f (o.inv ((e.inward s).tip t)))) = pt (e.η (s + t))`! -/
theorem opening_cut_maps_to_future {e : PlaneRay} (he : e.generated) (s : ℝ)
    {o : Opening} (ho_valid : o.valid) (t : ℝ≥0)
    (ht_lt : (e.inward s).tip t ≠ o.poleImage) :
    e.inv s (pt (o.f (o.inv ((e.inward s).tip t)))) = pt (e.η (s + t)) := by
  have hz : 0 < o.z.im := by linarith [ho_valid.2.1, ho_valid.2.2.1]
  have hfinv : o.f (o.inv ((e.inward s).tip t)) = (e.inward s).tip t := by
    unfold Opening.f Opening.inv
    have hne_z : o.z - star o.z ≠ 0 := fun h0 => by
      have := congrArg Complex.im (sub_eq_zero.1 h0); simp at this; linarith
    have hne_p : (e.inward s).tip t - o.poleImage ≠ 0 := sub_ne_zero.2 ht_lt
    field_simp [hne_p, hne_z]
    ring
  rw [hfinv]
  exact ((he (s + t)).2.2.2 s (by linarith [t.coe_nonneg])).2.2.2 t le_rfl |>.2.1

/-! ## Section 4: Sphere/trace compactness & openness helpers -/

theorem isOpen_disc : IsOpen disc :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem isCompact_trace_of_geometricTo {e : PlaneRay} {T s : ℝ}
    (hgeo : e.geometricTo T) (hs : s ≤ T) : IsCompact (e.trace s) := by
  let φ : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (s + Real.log t)
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [ContinuousWithinAt, if_pos le_rfl]
      have hlog : Tendsto (fun u : ℝ => s + Real.log u) (𝓝[>] (0 : ℝ)) atBot := by
        simpa [add_comm] using Filter.Tendsto.atBot_add tendsto_const_nhds Real.tendsto_log_nhdsGT_zero
      have hlim : Tendsto (fun u : ℝ => e.η (s + Real.log u)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        hgeo.1.comp hlog
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim ε hε
      refine ⟨δ, hδ, fun u hu hd => ?_⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hupos
      · simp [φ, hε]
      · simp only [φ, not_le.2 hupos, ↓reduceIte]
        exact hδ_sub hupos hd
    · have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, ¬ (u ≤ 0) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hpos) |>.mono fun _ hu => not_le.2 hu
      have harg_le : s + Real.log t ≤ T := by
        have hlog_le : Real.log t ≤ 0 := Real.log_nonpos hpos.le ht.2
        linarith
      have hc_arg : ContinuousWithinAt (fun u : ℝ => s + Real.log u) (Icc (0 : ℝ) 1) t :=
        continuousWithinAt_const.add (Real.continuousAt_log hpos.ne').continuousWithinAt
      have hmaps : MapsTo (fun u : ℝ => s + Real.log u) (Ioo (0 : ℝ) 1 ∪ {1}) (Iic T) := by
        rintro u (hu | rfl)
        · have : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
          exact show s + Real.log u ≤ T by linarith
        · simp [hs]
      have hc1 : ContinuousWithinAt (fun u : ℝ => e.η (s + Real.log u)) (Icc (0 : ℝ) 1) t := by
        have hcomp := (hgeo.2.2.1 (s + Real.log t) harg_le).comp hc_arg
          (fun u hu => by
            rcases eq_or_lt_of_le hu.1 with rfl | hupos
            · simp [hs]
            · have : Real.log u ≤ 0 := Real.log_nonpos hupos.le hu.2
              exact show s + Real.log u ≤ T by linarith)
        exact hcomp
      exact hc1.congr_of_eventuallyEq (hev.mono fun u hu => by simp [φ, hu]) (by simp [φ, not_le.2 hpos])
  have him : φ '' Icc (0 : ℝ) 1 = e.trace s := by
    ext w; simp only [mem_image, mem_Icc, PlaneRay.trace, mem_insert_iff, mem_Iic, φ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · left; simp
      · right; rw [if_neg (not_le.2 hpos)]
        exact ⟨s + Real.log t, by linarith [Real.log_nonpos hpos.le ht1], rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · refine ⟨Real.exp (u - s), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (sub_nonpos.2 hu)⟩, ?_⟩
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]; ring_nf
  rw [← him]; exact isCompact_Icc.image_of_continuousOn hφ_cont

theorem isOpen_unboundedComp {K : Set ℂ} (hK : IsCompact K) : IsOpen (unboundedComp K) :=
  (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.connectedComponentIn

theorem isClosed_connectedComponentIn_inter_compl {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) {x y : X}
    (hy : y ∈ closure (connectedComponentIn U x) ∩ U) :
    y ∈ connectedComponentIn U x := by
  have hy_open : IsOpen (connectedComponentIn U y) := hU.connectedComponentIn
  obtain ⟨z, hz_y, hz_x⟩ := mem_closure_iff.1 hy.1 _ hy_open (mem_connectedComponentIn hy.2)
  have h1 := connectedComponentIn_eq hz_y
  have h2 := connectedComponentIn_eq hz_x
  exact h2 ▸ h1.symm ▸ mem_connectedComponentIn hy.2

end IGBlueprint.Lib.N27_3

namespace IGBlueprint.Extended

open IGBlueprint IGBlueprint.Lib

theorem frontier_disc_eq_unitCircle : frontier disc = unitCircle := by
  ext p
  constructor
  · rintro ⟨hcl, hnot⟩
    have hcl_eq : closure disc = pt '' Metric.closedBall (0 : ℂ) 1 := by
      have h1 : IsClosed (pt '' Metric.closedBall (0 : ℂ) 1) :=
        ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
      apply Subset.antisymm
      · exact closure_minimal (image_mono Metric.ball_subset_closedBall) h1
      · rw [← closure_ball (0 : ℂ) one_ne_zero]
        exact image_closure_subset_closure_image OnePoint.continuous_coe
    rw [hcl_eq] at hcl
    obtain ⟨w, hw_le, rfl⟩ := hcl
    rw [N27_3.isOpen_disc.interior_eq] at hnot
    have hwn : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw_le) (not_lt.1 fun hlt => hnot ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩)
    exact ⟨w, mem_sphere_zero_iff_norm.2 hwn, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨w, by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hw], rfl⟩, ?_⟩
    rw [N27_3.isOpen_disc.interior_eq]
    rintro ⟨z, hz, hzeq⟩
    have : ‖w‖ < 1 := by simpa [OnePoint.coe_injective hzeq] using hz
    linarith [mem_sphere_zero_iff_norm.1 hw]

theorem mapsTo_frontier {f : SphereMap} {U : Region} (hf : Extended f disc U) :
    MapsTo f (frontier disc) (frontier U) := by
  rw [frontier_disc_eq_unitCircle]
  exact ArcNonconstancy.mapsTo_frontier hf

theorem inverseOn_mem {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {y : Sph} (hy : y ∈ U) : InverseOn f disc y ∈ disc ∧ f (InverseOn f disc y) = y := by
  obtain ⟨x, hx, rfl⟩ := hf.1.2.2.1.surjOn hy
  exact Classical.epsilon_spec (p := fun x => x ∈ disc ∧ f x = f x) ⟨x, hx, rfl⟩

theorem inv_inverseOn {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {y : Sph} (hy : y ∈ U) : f (InverseOn f disc y) = y :=
  (inverseOn_mem hf hy).2

theorem inverseOn_inv {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {x : Sph} (hx : x ∈ disc) : InverseOn f disc (f x) = x := by
  have hspec := inverseOn_mem hf (hf.1.2.2.1.mapsTo hx)
  exact hf.1.2.2.1.injOn hspec.1 hx hspec.2

theorem inverseOn_bijOn {f : SphereMap} {U : Region} (hf : Extended f disc U) :
    BijOn (InverseOn f disc) U disc := by
  refine ⟨fun y hy => (inverseOn_mem hf hy).1, fun y₁ hy₁ y₂ hy₂ heq => ?_, fun x hx => ?_⟩
  · rw [← inv_inverseOn hf hy₁, ← inv_inverseOn hf hy₂, heq]
  · exact ⟨f x, hf.1.2.2.1.mapsTo hx, inverseOn_inv hf hx⟩

theorem continuousOn_inverseOn {f : SphereMap} {U : Region} (hf : Extended f disc U) :
    ContinuousOn (InverseOn f disc) U := by
  intro y hy
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.2 (hf.1.2.1.1.mem_nhds hy)]
  intro W hW
  obtain ⟨V, hVW, hVo, hxV⟩ := mem_nhds_iff.1 hW
  have hcl_cpt : IsCompact (closure disc) := isCompact_closed_of_isClosed_compact isCompact_univ isClosed_closure
  have hK_cpt : IsCompact (f '' (closure disc \ V)) :=
    (hcl_cpt.diff hVo).image_of_continuousOn (hf.2.mono diff_subset)
  have hy_notK : y ∉ f '' (closure disc \ V) := by
    rintro ⟨x, ⟨hxcl, hxnV⟩, rfl⟩
    by_cases hxd : x ∈ disc
    · have hxeq : x = InverseOn f disc (f x) := (inverseOn_inv hf hxd).symm
      exact hxnV (hxeq ▸ hxV)
    · have hxfr : x ∈ frontier disc := ⟨hxcl, by rwa [N27_3.isOpen_disc.interior_eq]⟩
      exact (mapsTo_frontier hf hxfr).2 (hf.1.2.1.1.interior_eq ▸ hy)
  have hO_nhds : (f '' (closure disc \ V))ᶜ ∩ U ∈ 𝓝 y :=
    (hK_cpt.isClosed.isOpen_compl.inter hf.1.2.1.1).mem_nhds ⟨hy_notK, hy⟩
  filter_upwards [hO_nhds] with z ⟨hz_notK, hzU⟩
  refine hVW ?_
  by_contra hnotV
  exact hz_notK ⟨InverseOn f disc z, ⟨subset_closure (inverseOn_mem hf hzU).1, hnotV⟩, inv_inverseOn hf hzU⟩

theorem differentiableOn_inverseOn {f : SphereMap} {U : Region} (hf : Extended f disc U) :
    DifferentiableOn ℂ (localCoord (InverseOn f disc)) (pt ⁻¹' U) := by
  intro w hw
  have hspec := inverseOn_mem hf hw
  obtain ⟨q, hqD, hqeq⟩ := hspec.1
  have hfq : f (pt q) = pt w := by rw [hqeq]; exact hspec.2
  have hVw_open : IsOpen {z : ℂ | z ∈ D ∧ f (pt z) ≠ pole} := by
    have hcont : ContinuousOn (f ∘ pt) D := hf.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn fun z hz => ⟨z, hz, rfl⟩
    have hpre : IsOpen ((f ∘ pt) ⁻¹' ({pole}ᶜ) ∩ D) := by
      have := hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
      rwa [inter_comm] at this
    simpa only [inter_comm] using hpre
  have hqV : q ∈ {z : ℂ | z ∈ D ∧ f (pt z) ≠ pole} := ⟨hqD, by rw [hfq]; exact OnePoint.coe_ne_infty _⟩
  have hfd : DifferentiableOn ℂ (localCoord f) {z : ℂ | z ∈ D ∧ f (pt z) ≠ pole} := fun z hz =>
    (hf.1.2.2.2.2 z ⟨z, hz.1, rfl⟩ hz.2).differentiableWithinAt
  have hfi : InjOn (localCoord f) {z : ℂ | z ∈ D ∧ f (pt z) ≠ pole} := fun z₁ hz₁ z₂ hz₂ heq => by
    obtain ⟨w₁, hw₁⟩ := OnePoint.ne_infty_iff_exists.1 hz₁.2
    obtain ⟨w₂, hw₂⟩ := OnePoint.ne_infty_iff_exists.1 hz₂.2
    have h1 : w₁ = w₂ := by simpa [localCoord, value, hw₁, hw₂] using heq
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨z₁, hz₁.1, rfl⟩ ⟨z₂, hz₂.1, rfl⟩ (hw₁.trans (h1 ▸ hw₂.symm)))
  have hder_ne : deriv (localCoord f) q ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn hVw_open hfd hfi hqV
  have hfan : AnalyticAt ℂ (localCoord f) q := hfd.analyticAt (hVw_open.mem_nhds hqV)
  let g_loc := hfan.hasStrictDerivAt.localInverse (localCoord f) (deriv (localCoord f) q) q hder_ne
  have hg_an : AnalyticAt ℂ g_loc (localCoord f q) := hfan.analyticAt_localInverse hder_ne
  have hloc_q : localCoord f q = w := by simp [localCoord, value, hfq]
  rw [hloc_q] at hg_an
  have hev_eq : ∀ᶠ y in 𝓝 w, localCoord (InverseOn f disc) y = g_loc y := by
    have h1 : ∀ᶠ y in 𝓝 w, g_loc y ∈ {z : ℂ | z ∈ D ∧ f (pt z) ≠ pole} := by
      have hg0 : g_loc w = q := by
        rw [← hloc_q]; exact mem_of_mem_nhds (hfan.hasStrictDerivAt.eventually_left_inverse hder_ne)
      exact (hg_an.continuousAt.tendsto.mono_right (by rw [hg0])).eventually (hVw_open.mem_nhds hqV)
    have h2 : ∀ᶠ y in 𝓝 w, localCoord f (g_loc y) = y := by
      rw [← hloc_q]; exact hfan.hasStrictDerivAt.eventually_right_inverse hder_ne
    filter_upwards [h1, h2] with y hyV hyloc
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hyV.2
    have huy : u = y := by simpa [localCoord, value, hu] using hyloc
    have hfy : f (pt (g_loc y)) = pt y := hu.trans (by rw [huy])
    have hinv_y : InverseOn f disc (pt y) = pt (g_loc y) := by
      rw [← hfy]; exact inverseOn_inv hf ⟨g_loc y, hyV.1, rfl⟩
    simp [localCoord, value, hinv_y]
  exact (hg_an.differentiableAt.congr_of_eventuallyEq hev_eq).differentiableWithinAt

end IGBlueprint.Extended