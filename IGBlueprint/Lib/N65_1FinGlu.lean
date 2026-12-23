import IGBlueprint.Lib.N65_1FinGluA
import IGBlueprint.Lib.N65_1FinGluC

/-!
# Node 65.1: the step `GlueStep`

All clauses of the witness from the data of the other steps. The run of the plan `[cut, held turn]`: `run_one`, `run_two`. The real point `v` is the point of the line
behind the cut whose image is the contact (`visit_point`); the line does not meet marks and meets the real line only below the threshold, which gives the bound on `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (zipMap)
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK Geo mem_segment)
open IGBlueprint.Lib.N47_2Fin (dual_flowing consts)
open IGBlueprint.Lib.N47_3Fin (mem_cl seg_sub)

variable {d : Fusion} {c : Candidate}

/-- The path of a regular strand stays in the closed half-plane and starts at the root. -/
theorem path_cl {k : ℝ} {v : Word} {a : Stage} {s : Side} (h : SideOK k s v a) : a.path.trace ⊆ closure half ∧ a.path.start = pt 0 :=
  ⟨N4_1.trace_path_subset h.reg.gen, N4_3Start.path_start h.reg.gen⟩

/-- **The visit of the line at a real point**: no mark there, and the cumulative is below the threshold. -/
theorem visit_at {k : ℝ} {w : Word} {a : Stage} {s : Side} (h : SideOK k s w a) {v : ℝ} (hv : v ∈ s.ray) (hm : realPt v ∈ a.path.trace) :
    v ∉ w.sites s ∧ w.cum s |v| < avoid k := by
  obtain ⟨r, hr, e⟩ := N62_8Fin.trace_time h.reg.gen hm
  refine h.visit r (pos_iff_ne_zero.2 ?_) hr v hv e
  rintro rfl
  rw [h.reg.gen.1.1] at e
  have h1 : v = 0 := (Complex.ofReal_eq_zero.1 e.symm)
  exact N7_2Fin.ray_ne hv h1

/-- A real point of the side `s` which is no mark of the turned word is no mark of the word. -/
theorem not_mark {q : SwitchState} {k θ : ℝ} (ho : q.w.ordered) {s : Side} {v : ℝ} (hv : v ∈ s.ray) (h : v ∉ (q.turn k θ).sites s) : v ∉ q.w.marks := by
  intro hm
  have h0 : 0 < s.sign * v := hv
  rcases (N7_1H.mem_marks _ _).1 hm with h1 | ⟨p, hp, h1⟩ | ⟨p, hp, h1⟩
  · exact N7_2Fin.ray_ne hv h1
  · have h2 := N14_1.left_nonpos ho hp
    cases s with
    | left => exact h ⟨p.2, by rw [← h1]; exact List.mem_cons_of_mem _ hp⟩
    | right => simp only [Side.sign] at h0; linarith
  · have h2 := N14_1.right_nonneg ho hp
    cases s with
    | left => simp only [Side.sign] at h0; linarith
    | right => exact h ⟨p.2, by rw [← h1]; exact List.mem_cons_of_mem _ hp⟩

theorem word_ordered_of_turn {k θ : ℝ} {q : SwitchState} (h : (q.turn k θ).ordered) : q.w.ordered :=
  ⟨fun _ _ hij => h.1 (Fin.succ_le_succ_iff.2 hij), fun i => h.2.1 i.succ, fun _ _ hij => h.2.2.1 (Fin.succ_le_succ_iff.2 hij), fun i => h.2.2.2 i.succ⟩

/-- The bound on `s` is the threshold. -/
theorem bound_of {k b l s x y : ℝ} (hk : 0 < k) (hl : 0 < l) (h1 : x = b / l + y) (h2 : y = avoid k + k * s / 4) (h : x < avoid k) :
    x = avoid k + k * s / 4 + b / l ∧ s < -4 * b / (k * l) := by
  refine ⟨by rw [h1, h2]; ring, ?_⟩
  have h3 : k * s / 4 < -(b / l) := by linarith
  have h4 : s = 4 / k * (k * s / 4) := by field_simp
  have h5 : -4 * b / (k * l) = 4 / k * (-(b / l)) := by field_simp
  rw [h4, h5]
  exact mul_lt_mul_of_pos_left h3 (by positivity)

/-- **All clauses of the witness from the data of the other steps.** -/
theorem glueStep : GlueStep := by
  intro d e t c m T t₁ t' y₀ p₀ ρ₀ e₀ ξ E₀ θ₀ X b hK hG hF hA ht hb hb2 hy hyr hC ⟨x', hx', he⟩ ht' hcut hzip hξ hR ⟨p, hp, l, hl, hsub⟩
  set σ := Fusion.side d with hσ
  set k := dual d.K with hk
  have hk0 : 0 < k := (dual_flowing hK.1).1
  have hlam : 0 < lam k := (consts hK.1).2.2
  have hTl : (T : ℝ≥0∞) < (str d c).life := (ENNReal.coe_lt_coe.2 hC.lt).trans hC.life
  have htl : (t' : ℝ≥0∞) < (str d c).life := (ENNReal.coe_lt_coe.2 ht').trans hTl
  have hreg := hF.ok.reg
  -- the state behind the cut
  have hq : Cutd d c t' (run d c m b 1) := run_one hF hcut htl
  set q := run d c m b 1 with hqd
  obtain ⟨hr2, hpast⟩ := run_two hq hqd.symm hR.runs hR.ok
  set β := q.state.strand k (heldT d b).θ with hβ
  have hz : Geo ((str d c).zipChart t') ((str d c).segment t') := hreg.geo hcut.pos htl.le
  obtain ⟨hβc, hβ0⟩ := path_cl hR.ok
  have hPc := place_cont hF
  have hχ : ContinuousOn q.state.chart (closure half) := by rw [hq.chart]; exact hz.cont
  have hχm : MapsTo q.state.chart (closure half) (closure half) := by rw [hq.chart]; exact hz.maps
  have hPχ : ContinuousOn (place d c ∘ q.state.chart) (closure half) := hPc.comp hχ hχm
  have hsegc : ((str d c).segment t').trace ⊆ closure half := seg_sub hreg htl.le
  -- the image of the contact
  have e0 : outChart d (realPt y₀) = place d c (pt ((str d c).η T)) := by
    have h1 := hC.chart 0 (mem_ball_self one_pos) le_rfl
    rw [mul_zero, add_zero, hC.sym.zero, add_zero, hC.hit] at h1
    exact h1
  have hreal : place d c (pt ((str d c).η T)) ∈ range realPt := e0 ▸ hyr
  have hcl : (rootedArm d e).run t ∈ closure half := hA.sub ⟨t, ⟨ht.1.1.1.le, ht.1.1.2.le⟩, rfl⟩
  have ex : coverOut d.u (upp d ((rootedArm d e).run t)) = place d c (pt ((str d c).η T)) := by rw [seen_out hG hcl, hy, e0]
  -- the piece of the bank
  have hl1 : l ≤ 1 := hl.2.trans (by
    cases e with
    | left => exact le_rfl
    | right => exact (N15_4Fin.ft_mem _ _).2)
  have hpl : p < l := hp.2.trans hl.1
  have htr : ((rootedArm d e).part p l).trace = (rootedArm d e).run '' Icc p l := N60_4Fin.part_tr _ hp.1.le hpl.le hl1
  have hArm : ((rootedArm d e).part p l).trace ⊆ closure half := by
    rw [htr]; rintro _ ⟨r, hr, rfl⟩; exact hA.sub ⟨r, ⟨hp.1.le.trans hr.1, hr.2.trans hl1⟩, rfl⟩
  have hArm0 : pt 0 ∉ ((rootedArm d e).part p l).trace := by
    rw [htr]; rintro ⟨r, hr, h1⟩
    have h2 := hA.simple ⟨hp.1.le.trans hr.1, hr.2.trans hl1⟩ ⟨le_rfl, zero_le_one⟩ (h1.trans hA.start.symm)
    linarith [hp.1, hr.1]
  obtain ⟨s, hs, hsame⟩ := hR.same
  have hpart : (β.path.part 0 s).subarc β.path := ⟨0, ⟨le_rfl, zero_le_one⟩, s, ⟨hs.1, hs.2⟩, rfl⟩
  have hsub2 : ((((rootedArm d e).part p l).map (upp d)).map (coverOut d.u)).subarc (β.path.map (place d c ∘ q.state.chart)) := by
    rw [arm_images hG hArm hArm0]
    have h1 := N60_1Fin.subarc_map hsub ((outChart_cont hG).mono hR.sub)
    rw [hsame] at h1
    exact N63_1Fin.subarc_trans h1 (N60_1Fin.subarc_map hpart (hPχ.mono hβc))
  -- the point `v`
  obtain ⟨v, hv, hvβ, hvx⟩ : ∃ v ∈ σ.opp.ray, realPt v ∈ β.path.trace ∧ place d c (q.state.chart (realPt v)) = place d c (pt ((str d c).η T)) := by
    have h1 : place d c (pt ((str d c).η T)) ∈ ((((rootedArm d e).part p l).map (upp d)).map (coverOut d.u)).trace := by
      rw [arm_images hG hArm hArm0, img_trace, img_trace (seen_cont hArm0)]
      · refine ⟨_, ⟨(rootedArm d e).run t, ?_, rfl⟩, ?_⟩
        · rw [htr]; exact ⟨t, ⟨hp.2.le, hl.1.le⟩, rfl⟩
        · rw [hy, e0]
      · rw [img_trace (seen_cont hArm0)]
        refine (outChart_cont hG).mono ?_
        rintro _ ⟨x, hx, rfl⟩
        exact seen_cl (hArm hx) fun e => hArm0 (e ▸ hx)
    obtain ⟨r, hr, r', hr', h2⟩ := hsub2
    rw [← h2, N60_4Fin.part_tr _ hr.1 hr'.1 hr'.2] at h1
    have h3 : place d c (pt ((str d c).η T)) ∈ (β.path.map (place d c ∘ q.state.chart)).trace := by
      obtain ⟨j, hj, h4⟩ := h1; exact ⟨j, ⟨hr.1.trans hj.1, hj.2.trans hr'.2⟩, h4⟩
    rw [img_trace (hPχ.mono hβc)] at h3
    obtain ⟨y, hyβ, h4⟩ := h3
    have h5 : place d c ((str d c).zipChart t' y) = place d c (pt ((str d c).η T)) := by rw [← h4, ← hq.chart]; rfl
    obtain ⟨v, hv, rfl⟩ := back hF hcut.pos hTl hreal hx' he ht' (hβc hyβ) h5
    exact ⟨v, hv, hyβ, h4⟩
  obtain ⟨hsite, hthr⟩ := visit_at hR.ok hv hvβ
  have hord : q.state.w.ordered := word_ordered_of_turn hR.runs.2.1
  have hmark : v ∉ q.state.w.marks := not_mark hord hv hsite
  have hcum := bound_of hk0 hlam (held_cum (σ := σ) hK.1 hq.last b |v| (abs_nonneg _)) (tip_cum hK.1 hord hq.last hv hmark) hthr
  -- the old past
  have hH : q.state.past.map (place d c) = ((str d c).segment t').map (place d c) := by rw [hq.past]
  have hoff : place d c (pt ((str d c).η T)) ∉ (q.state.past.map (place d c)).trace := by rw [hH]; exact early_off hF hTl hreal hx' he ht'
  have hjoin : q.state.past.finish = (β.path.map q.state.chart).start := by
    rw [N53_2Fin.start_map_on (hχ.mono hβc), hβ0, hq.chart, hz.tip, hq.past]
  have hηt : ((str d c).segment t').finish = pt ((str d c).η t') := by
    obtain ⟨R, hR', hRu⟩ := hreg.segment_eq t'
    rw [hR', N4_3Rep.finish_ofRaw, hRu 1]; simp
  have hnon : ((str d c).segment t').trace.Nontrivial :=
    ⟨_, mem_segment hreg t' (r := 0) bot_le, _, mem_segment hreg t' (r := t') le_rfl, fun h1 =>
      hcut.pos.ne (hreg.inj (by simp) htl.le (OnePoint.coe_injective h1))⟩
  have hafter : (run d c m b 2).state.past.after q.state.past = β.path.map q.state.chart := by
    rw [hpast]; exact after_join' hjoin (by rw [hq.past]; exact hnon)
  have hhalf : pt ((str d c).η t') ∈ half := ⟨_, hcut.inner, rfl⟩
  obtain ⟨e', g1, g2, g3, g4⟩ := hq.log
  refine ⟨v, (cut_valid hF.valid σ m).1 |> fun h => N47_3Fin.shiftT_valid h _, rfl, ?_, one_lt_two, ⟨?_, e', g1, g2, g3, g4⟩, hq.index, ?_, hq.last,
    hR.runs, hr2, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ex.trans hvx.symm, hv, hmark, hcum.1, hcum.2, p, ⟨hp.1.le, hp.2⟩, l, hl, ?_⟩
  · obtain ⟨-, s', h1, h2⟩ := cut_valid hF.valid σ m
    show (cutT c σ m).atTie = σ
    have h3 : σ.θ = s'.θ := h1
    rw [h2]
    have h4 := Real.pi_pos
    cases hs1 : σ <;> cases hs2 : s' <;> first | rfl | (exfalso; rw [hs1, hs2] at h3; simp only [Side.θ, Side.sign] at h3; linarith)
  · show q.state.past.finish ∈ half
    rw [hq.past, hηt]; exact hhalf
  · show [_, heldT d b][q.index]? = _
    rw [hq.index]; rfl
  · show (q.state.past.map (place d c)).trace.Nontrivial
    rw [hH, img_trace (hPc.mono hsegc)]
    refine ⟨_, mem_image_of_mem _ (mem_segment hreg t' (r := 0) bot_le), _, mem_image_of_mem _ (mem_segment hreg t' (r := t') le_rfl), fun h1 => ?_⟩
    have h2 : (slt d c).state.chart (pt ((str d c).η 0)) = (slt d c).state.chart (pt ((str d c).η t')) := (outward_facts hF).1 h1
    have h3 := (hF.slit.geo.up hhalf).2
    rw [← h2, hreg.gen.1.1] at h3
    exact h3 (hF.slit.geo.tip ▸ N7_3Fin.finish_mem _)
  · show (q.state.past.map (place d c)).Prefix _
    rw [hH]; exact hF.pre t' htl
  · show (q.state.past.map (place d c)).finish ∈ _
    rw [hH, N63_6Fin.finish_mapK (hPc.mono hsegc), hηt]
    have hr : ‖(((ξ - y₀)/ρ₀ : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hC.rho]; exact (div_lt_one hC.rho).2 hξ
    have h1 := hC.chart _ (mem_ball_zero_iff.2 hr) (by simp)
    rw [hzip] at h1
    have h2 : (y₀ : ℂ) + ρ₀ * (((ξ - y₀)/ρ₀ : ℝ) : ℂ) = (ξ : ℝ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hC.rho.ne', ← Complex.ofReal_add, add_sub_cancel]
    rw [h2] at h1
    rw [← h1]; exact lap_hit hG ξ
  · rintro (h1 | h1)
    · have h2 : (c.stem d.K d.w d.g).trace = c.outward '' (slt d c).state.past.trace :=
        img_trace (A := (slt d c).state.past) (outward_cont hF).continuousOn
      rw [h2] at h1
      obtain ⟨r, hr, h3⟩ := h1
      have h4 : c.outward r = c.outward ((slt d c).state.chart (pt ((str d c).η T))) := h3.trans ex
      exact tip_off hF hTl hreal ((outward_facts hF).1 h4 ▸ hr)
    · exact hoff (ex ▸ h1)
  · show q.state.past.Prefix (run d c m b 2).state.past
    rw [hpast]; exact N10_9Fin.prefix_join hjoin
  · intro h1
    have h2 : q.state.chart (realPt v) ∈ q.state.past.trace := by
      rw [show q.state.past = (run d c m b 2).state.past from h1, hpast, N7_3Fin.trace_join hjoin, img_trace (hχ.mono hβc)]
      exact .inr (mem_image_of_mem _ hvβ)
    refine hoff ?_
    rw [img_trace (hPc.mono (by rw [hq.past]; exact hsegc)), ← hvx]
    exact mem_image_of_mem _ h2
  · show Curve.subarc _ (((run d c m b 2).state.past.after q.state.past).map (place d c))
    rw [hafter, img_map (hχ.mono hβc)]
    · exact hsub2
    · refine hPc.mono ?_
      rintro _ ⟨x, hx, rfl⟩; exact hχm (hβc hx)

end IGBlueprint.Lib.N65_1Fin
