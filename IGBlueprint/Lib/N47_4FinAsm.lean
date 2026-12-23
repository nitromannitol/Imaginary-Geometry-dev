import IGBlueprint.Lib.N47_4FinRgb
import IGBlueprint.Lib.N47_3FinLat
import IGBlueprint.Lib.N47_2Fin
import IGBlueprint.Lib.N47_3FinRet

/-!
# Node 47.4: the assembly

`statement_of`: the statement from the steps, 35.3, 42.2 and the corrected 47.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_3Fin (cut_common run_part_one run_part_zero trace_part trace_zero_part image_glue Continues)

local notation "𝕀" => unitInterval

/-- The steps. -/
structure Steps4 : Prop where
  limit : LimitStep
  lift : LiftStep
  chart : ChartStep
  meet : MeetStep
  ins : InStep
  dense : DenseStep
  head : HeadStep
  stop : StopStep
  cont : N47_3Fin.ContStep
  law : LawStep

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {B : Set Candidate} {g : HField}

theorem countable_pool (D : HitBook) : (pool D).Countable := by
  have h1 : {p : HitProgram | p.rational}.Countable := by
    let f : ℚ × HitName → ℝ × HitName := fun q => ((q.1 : ℝ), q.2)
    let F : List (ℚ × HitName) × Option ℚ → HitProgram := fun q => ⟨q.1.map f, q.2.map (Rat.cast : ℚ → ℝ)⟩
    refine (countable_range F).mono fun p hp => ?_
    have h2 : p.tests ∈ range (List.map f) := by
      rw [Set.range_list_map]
      intro x hx
      obtain ⟨q, hq⟩ := (hp.2 x.1 (List.mem_append_left _ (List.mem_map_of_mem hx))).2
      exact ⟨(q, x.2), Prod.ext hq rfl⟩
    obtain ⟨l, hl⟩ := h2
    rcases ho : p.last with _ | x
    · exact ⟨(l, none), by simp only [F, hl, Option.map_none]; rw [← ho]⟩
    · obtain ⟨q, hq⟩ := (hp.2 x (List.mem_append_right _ (by simp [ho]))).2
      exact ⟨(l, some q), by simp only [F, hl, Option.map_some]; rw [show ((q : ℚ) : ℝ) = x from hq, ← ho]⟩
  refine (h1.union (countable_range HitProgram.extreme)).mono fun p hp => ?_
  rcases hp.2 with h | ⟨s, rfl⟩
  exacts [Or.inl h, Or.inr ⟨s, rfl⟩]

/-! ### One field -/

theorem retains_typed {p : HitProgram} {d : Candidate} (_hp : p.last.isSome) (_hu : (cpt (2*u.arg)) ∉ disc)
    (h : N47_3Fin.retains p D K w u g d) (_hs : (p.path D K w u g d).start ∈ disc) : retains p D K w u g d :=
  ⟨h.1, h.2.1, h.2.2⟩

theorem cpt_not_disc (x : ℝ) : cpt x ∉ disc := by
  rintro ⟨z, hz, h⟩
  have h1 := OnePoint.coe_injective h
  have h2 : ‖z‖ < 1 := by simpa [IGBlueprint.D] using hz
  rw [h1, norm_cis] at h2; exact lt_irrefl _ h2

/-- The available late candidates. -/
theorem exists_late {r : Radial} (h : Whole r) (hr : r = radialTarget K w u g) (hf : ∀ t, ¬ r.allFused (w.circular K u) t)
    (hg : ∀ s t, s < t → r.beforeFusion (w.circular K u) t → ∃ v ∈ Ioo s t, ∃ d ∈ B, represents d K w u g v)
    (ht : ∀ d ∈ B, d.available K w g → (cut d K w u g).finish = d.tip K w u g) {V : Set Sph} (hV : V ∈ 𝓝 (pt 0)) (t : ℝ≥0) :
    ∃ v > t, ∃ d ∈ B, represents d K w u g v ∧ d.tip K w u g ∈ V ∧ pt (r.tip v) = d.tip K w u g := by
  have hl : Tendsto (fun t => pt (r.tip t)) atTop (𝓝 (pt 0)) := (OnePoint.continuous_coe.tendsto _).comp h.lim
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually_mem hV)
  obtain ⟨v, hv, d, hd, hrd⟩ := hg (max t T) (max t T + 1) (lt_add_one _) fun s _ => hf s
  have h1 : pt (r.tip v) = d.tip K w u g := by
    rw [← ht d hd hrd.1, ← hrd.2, ← hr, h.arc_finish]
  exact ⟨v, (le_max_left _ _).trans_lt hv.1, d, hd, hrd, h1 ▸ hT v ((le_max_right _ _).trans hv.1.le), h1⟩

/-- **A program starts at the tip.** -/
theorem path_start {p : HitProgram} {d : Candidate} (hc : Case D K w u p) (hd : d.valid K w) : ∀ᵐ g ∂w.field K, d.available K w g →
    (p.path D K w u g d).start = d.tip K w u g ∧ d.tip K w u g ∈ disc := by
  have hK : 4 < K := by linarith [hc.hK]
  obtain ⟨hPc, -, hPb, -⟩ := N47_2Fin.placeStep d u hc.hu hd.1 hd.2.1
  filter_upwards [N47_3Fin.ae_fine hc hd] with g hF ha
  have hF := hF ha
  obtain ⟨n, hn, -⟩ := hF.outcome hK hc hd
  have hT := (hF.path.st n).tame
  have hgeo := hF.geo
  refine ⟨?_, hPb.mapsTo hF.tip⟩
  unfold HitProgram.path
  rw [hn]
  refine (N59_2Fin.map_facts' N47_2Fin.compact_chalf hT.sub (hPc.comp hgeo.cont hgeo.maps)).1.trans ?_
  rw [hT.start]
  show d.place u ((d.slit K w g).state.chart (pt 0)) = _
  rw [hgeo.tip]; rfl

end IGBlueprint.Lib.N47_4Fin
