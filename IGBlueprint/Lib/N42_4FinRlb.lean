import IGBlueprint.Lib.N42_4FinLab
import IGBlueprint.Lib.N42_1Fin
import IGBlueprint.Lib.N47_2FinTipCon

/-!
# Node 42.4: the same run read with the angles lowered by `π`

`lower u` is the plan `u` with every angle lowered by `π`. `Rb c c'`: the state `c'` of the lowered plan in the field `g + π χ` is the
state `c` of the plan `u` in the field `g`; the words differ by a constant in the last two weights. `Rb.flow`: a regular piece keeps
this relation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW Reg ftime flow_fin step_flow Launch cutStage atStage_succ step_walk walk_top wtime wside)

/-! ### Lists -/

theorem measurable_omap {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {f : α → β} (hf : Measurable f) :
    Measurable (Option.map f) := by
  refine measurable_generateFrom ?_
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · refine MeasurableSpace.measurableSet_generateFrom (Or.inl ?_)
    ext o; cases o <;> simp
  · refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨f ⁻¹' A, hf hA, ?_⟩)
    ext o; cases o <;> simp

theorem measurable_lmap {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {f : α → β} (hf : Measurable f) :
    Measurable (List.map f) := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
  have h1 : Measurable fun l : List α => l[i]? := (measurable_pi_apply i).comp (comap_measurable fun l : List α => fun i : ℕ => l[i]?)
  have h2 : ((fun g : ℕ → Option β => g i) ∘ (fun l : List β => fun i : ℕ => l[i]?) ∘ List.map f) = fun l => Option.map f l[i]? :=
    funext fun l => List.getElem?_map
  show Measurable ((fun g : ℕ → Option β => g i) ∘ (fun l : List β => fun i : ℕ => l[i]?) ∘ List.map f)
  rw [h2]
  exact (measurable_omap hf).comp h1

/-! ### The lowered plan -/

/-- The event with another angle. -/
def mv (c : ℝ) (e : WordEvent) : WordEvent := {e with θ := e.θ + c}

theorem measurable_mv (c : ℝ) : Measurable (mv c) := by
  have h : Measurable fun e : WordEvent => (e.θ, e.active, e.direction, e.duration, e.naturalEnd, e.used) := comap_measurable _
  exact measurable_comap_iff.2 (((measurable_fst.comp h).add_const c).prodMk (measurable_snd.comp h))

theorem mv_mv (c : ℝ) (l : WordLog) : (l.map (mv (-c))).map (mv c) = l := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun e _ => ?_).trans (List.map_id l)
  show WordEvent.mk (e.θ + -c + c) e.active e.direction e.duration e.naturalEnd e.used = e
  rw [neg_add_cancel_right]

/-- A turn with the angle lowered by `π`. -/
def lowT (i : BoundaryTurn) : BoundaryTurn :=
  ⟨i.θ - π, i.atTie, fun r a => i.test (r.map (mv π)) a, fun r s => i.walk (r.map (mv π)) s⟩

def lower (u : BoundaryPlan) : BoundaryPlan := u.map lowT

theorem lowT_valid {i : BoundaryTurn} (h : i.valid) : (lowT i).valid :=
  ⟨h.1.comp (((measurable_lmap (measurable_mv π)).comp measurable_fst).prodMk measurable_snd),
    h.2.1.comp (((measurable_lmap (measurable_mv π)).comp measurable_fst).prodMk measurable_snd),
    fun _ a b t hab => h.2.2 _ a b t hab⟩

theorem lower_valid {u : BoundaryPlan} (h : u.valid) : (lower u).valid := by
  refine ⟨fun e => h.1 (List.map_eq_nil_iff.1 e), fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact lowT_valid (h.2.1 j hj)
  · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    show |i'.θ - π - (j'.θ - π)| ≤ π
    rw [sub_sub_sub_cancel_right]
    exact h.2.2 i' hi' j' hj'

/-! ### The relation -/

/-- The difference of the weights. -/
def cw (k : ℝ) : ℝ := π * chi k / lam k

/-- **The state `c'` of the lowered plan is the state `c`.** -/
structure Rb (k : ℝ) (c c' : Outward) : Prop where
  dn : c'.state.done = c.state.done
  ch : c'.state.chart = c.state.chart
  past : c'.state.past = c.state.past
  fld : c.state.done = false → c'.state.h = shift c.state.h (π * chi k)
  tie : ∀ θ, TieW (c.state.turn k θ)
  trn : ∀ θ, c'.state.turn k (θ - π) = Gw (cw k) (c.state.turn k θ)
  log : c'.log = c.log.map (mv (-π))
  idx : c'.index = c.index

variable {k : ℝ} {c c' : Outward} {u : BoundaryPlan} {i : BoundaryTurn}

theorem Rb.src (h : Rb k c c') (hd : c.state.done = false) (θ : ℝ) :
    shift c'.state.h ((θ - π) * chi k) = shift c.state.h (θ * chi k) := by
  rw [h.fld hd, N25_2Pin.shift_shift]
  congr 1; ring

theorem Rb.strand (h : Rb k c c') (hd : c.state.done = false) (θ : ℝ) :
    c'.state.strand k (θ - π) = sampleStage (k, Gw (cw k) (c.state.turn k θ), shift c.state.h (θ * chi k)) := by
  unfold SwitchState.strand
  rw [h.src hd, h.trn]

theorem Rb.runs (h : Rb k c c') (θ : ℝ) : c'.state.runs k (θ - π) ↔ c.state.runs k θ := by
  unfold SwitchState.runs
  rw [h.dn, h.trn, (h.tie θ).ready]

theorem Rb.ended (h : Rb k c c') : c'.ended (lower u) ↔ c.ended u := by
  unfold Outward.ended lower
  rw [h.dn, h.idx, List.length_map]

/-- **A regular piece keeps the relation.** -/
theorem Rb.flow (h : Rb k c c') (hr : Reg (c.state.turn k i.θ) (c.state.strand k i.θ)) (hl : 0 < (c.state.strand k i.θ).life)
    (hd : c.state.done = false) (he : c'.state.strand k (i.θ - π) = c.state.strand k i.θ) (hf : ftime c k i < ⊤) :
    Rb k (c.flow k i) (c'.flow k (lowT i)) := by
  set a := c.state.strand k i.θ with ha
  have ht : (lowT i).test c'.log a = i.test c.log a := by
    show i.test (c'.log.map (mv π)) a = _
    rw [h.log, mv_mv]
  have hs : c'.state.strand k (lowT i).θ = a := he
  have e1 : ftime c' k (lowT i) = ftime c k i := by
    unfold ftime; rw [hs, ht]
  have hle : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ a.life := (ENNReal.coe_toNNReal hf.ne).trans_le (min_le_right _ _)
  have hw : TieW (a.reword (c.state.turn k i.θ) (ftime c k i).toNNReal) ∧
      a.reword (Gw (cw k) (c.state.turn k i.θ)) (ftime c k i).toNNReal = Gw (cw k) (a.reword (c.state.turn k i.θ) (ftime c k i).toNNReal) := by
    rcases eq_or_ne (ftime c k i).toNNReal 0 with h0 | h0
    · rw [h0, N42_1Fin.reword_zero hr hl]
      refine ⟨h.tie _, ?_⟩
      show Word.mk _ _ = _
      have hx : ∀ (j : ℕ) (hj : j < (c.state.turn k i.θ).left.length), a.V .left j 0 - a.W 0 = ((c.state.turn k i.θ).left[j]).1 := fun j hj => by
        have h2 := congrArg (fun w : Word => (w.left[j]?).map Prod.fst) (N42_1Fin.reword_zero hr hl)
        simp only [Stage.reword, List.getElem?_ofFn, hj, dite_true, List.getElem?_eq_getElem hj, Option.map_some,
          Option.some_inj] at h2
        exact h2
      have hy : ∀ (j : ℕ) (hj : j < (c.state.turn k i.θ).right.length), a.V .right j 0 - a.W 0 = ((c.state.turn k i.θ).right[j]).1 := fun j hj => by
        have h2 := congrArg (fun w : Word => (w.right[j]?).map Prod.fst) (N42_1Fin.reword_zero hr hl)
        simp only [Stage.reword, List.getElem?_ofFn, hj, dite_true, List.getElem?_eq_getElem hj, Option.map_some,
          Option.some_inj] at h2
        exact h2
      refine congrArg₂ Word.mk ?_ ?_
      · refine List.ext_getElem List.length_ofFn fun j h3 h4 => ?_
        have h5 : j < (c.state.turn k i.θ).left.length := by rwa [List.length_ofFn, show (Gw (cw k) (c.state.turn k i.θ)).left.length =
          (c.state.turn k i.θ).left.length from gm_len] at h3
        rw [List.getElem_ofFn]
        refine Prod.ext ?_ rfl
        show a.V .left j 0 - a.W 0 = ((Gm (cw k) (c.state.turn k i.θ).left)[j]'_).1
        rw [gm_get h5]; exact hx j h5
      · refine List.ext_getElem List.length_ofFn fun j h3 h4 => ?_
        have h5 : j < (c.state.turn k i.θ).right.length := by rwa [List.length_ofFn, show (Gw (cw k) (c.state.turn k i.θ)).right.length =
          (c.state.turn k i.θ).right.length from gm_len] at h3
        rw [List.getElem_ofFn]
        refine Prod.ext ?_ rfl
        show a.V .right j 0 - a.W 0 = ((Gm (-cw k) (c.state.turn k i.θ).right)[j]'_).1
        rw [gm_get h5]; exact hy j h5
    · exact (h.tie _).reword hr (pos_iff_ne_zero.2 h0) hle
  rw [flow_fin hf, flow_fin (e1 ▸ hf), e1]
  simp only [hs, ht, ← ha]
  refine ⟨rfl, ?_, ?_, fun _ => ?_, fun θ => ?_, fun θ => ?_, ?_, ?_⟩
  · show c'.state.chart ∘ _ = c.state.chart ∘ _
    rw [h.ch]
  · show c'.state.past.join _ = c.state.past.join _
    rw [h.past, h.ch]
  · show a.active k c'.state.h _ = shift (a.active k c.state.h _) _
    rw [h.fld hd]; exact N42_1Fin.active_shift hr hle _ _
  · exact (hw.1.turn (c := cw k) k _).1
  · show turnW k (a.reword (c'.state.turn k (i.θ - π)) _) (θ - π - (i.θ - π)) = Gw (cw k) (turnW k (a.reword _ _) (θ - i.θ))
    rw [h.trn, hw.2, (hw.1.turn k _).2, sub_sub_sub_cancel_right]
  · rw [List.map_append, h.log]
    refine congrArg (c.log.map (mv (-π)) ++ ·) ?_
    show [_] = [_]
    refine congrArg (fun e => [e]) ?_
    show WordEvent.mk (i.θ - π) _ _ _ _ _ = WordEvent.mk (i.θ + -π) _ _ _ _ _
    rw [sub_eq_add_neg]
  · show (if _ then _ else _) = if _ then _ else _
    rw [h.idx]

end IGBlueprint.Lib.N42_4Fin
