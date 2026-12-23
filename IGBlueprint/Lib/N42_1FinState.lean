import IGBlueprint.Lib.N42_1FinStep
import IGBlueprint.S42Continuation

/-!
# Node 42.1: the states of the walk

`St k b u c`: the past of the state `c` is tame, and while the walk is not done its chart, its word and
its last angle satisfy `Fit`; at the end it has reached the pole. `St.step`: this is kept by a step
when the strand of an active step is good.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- The coordinate of a chart of the half-plane is conformal. -/
abbrev Hol (f : SphereMap) : Prop := DifferentiableOn ℂ (localCoord f) IGBlueprint.H

structure St (k : ℝ) (b : Steps) (u : BoundaryPlan) (c : Outward) : Prop where
  tame : Tame c.state.past
  live : c.state.done = false →
    Fit k b u c.state.chart c.state.past c.state.w c.state.last ∧ Hol c.state.chart
  dead : c.state.done = true → c.state.past.finish = pole

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward} {i : BoundaryTurn}

theorem turn_eq (c : SwitchState) (k θ : ℝ) : c.turn k θ = turnW k c.w (θ - c.last) := rfl

/-! ### The explicit steps -/

theorem step_ended (h : c.ended u) : c.step k u = c := by
  unfold Outward.step
  rw [ite_eq_left h]

theorem step_flow (h : ¬ c.ended u) (hi : u[c.index]? = some i) (hr : c.state.runs k i.θ) :
    c.step k u = c.flow k i := by
  unfold Outward.step
  rw [ite_eq_right h, hi]
  exact ite_eq_left hr

theorem step_walk (h : ¬ c.ended u) (hi : u[c.index]? = some i) (hr : ¬ c.state.runs k i.θ) :
    c.step k u = c.goAlong k i := by
  unfold Outward.step
  rw [ite_eq_right h, hi]
  exact ite_eq_right hr

/-- A state that has not ended has a current turn. -/
theorem exists_turn (h : ¬ c.ended u) : c.state.done = false ∧ ∃ i ∈ u, u[c.index]? = some i := by
  unfold Outward.ended at h
  push Not at h
  refine ⟨by simpa using h.1, u[c.index], List.getElem_mem h.2, List.getElem?_eq_getElem h.2⟩

/-- The time of an active step. -/
def ftime (c : Outward) (k : ℝ) (i : BoundaryTurn) : ℝ≥0∞ :=
  min (i.test c.log (c.state.strand k i.θ)) (c.state.strand k i.θ).life

theorem flow_fin (h : ftime c k i < ⊤) : c.flow k i =
    ⟨⟨⟨c.state.chart ∘ (c.state.strand k i.θ).zipChart (ftime c k i).toNNReal,
      (c.state.strand k i.θ).reword (c.state.turn k i.θ) (ftime c k i).toNNReal,
      (c.state.strand k i.θ).active k c.state.h (ftime c k i).toNNReal,
      c.state.past.join (((c.state.strand k i.θ).segment (ftime c k i).toNNReal).map c.state.chart),
      false⟩, i.θ, c.state.record ++
        [(i.θ, RootData.stopped (c.state.strand k i.θ) (ftime c k i).toNNReal)]⟩,
      c.log ++ [⟨i.θ, some (cutStage (c.state.strand k i.θ) (ftime c k i)), none, ftime c k i,
        decide ((c.state.strand k i.θ).life ≤ i.test c.log (c.state.strand k i.θ)),
        decide (i.test c.log (c.state.strand k i.θ) ≤ (c.state.strand k i.θ).life)⟩],
      if i.test c.log (c.state.strand k i.θ) ≤ (c.state.strand k i.θ).life then c.index + 1
        else c.index⟩ := by
  have h' := h.ne
  unfold ftime at h' ⊢
  unfold Outward.flow Outward.push SwitchState.advance cutStage
  simp only [h', ite_false, decide_false]

theorem flow_top (h : ftime c k i = ⊤) : c.flow k i =
    ⟨⟨⟨c.state.chart, c.state.w, c.state.h, c.state.past.join ((c.state.strand k i.θ).path.map c.state.chart),
      true⟩, i.θ, c.state.record ++ [(i.θ, c.state.strand k i.θ)]⟩,
      c.log ++ [⟨i.θ, some (cutStage (c.state.strand k i.θ) (ftime c k i)), none, ftime c k i,
        decide ((c.state.strand k i.θ).life ≤ i.test c.log (c.state.strand k i.θ)),
        decide (i.test c.log (c.state.strand k i.θ) ≤ (c.state.strand k i.θ).life)⟩],
      if i.test c.log (c.state.strand k i.θ) ≤ (c.state.strand k i.θ).life then c.index + 1
        else c.index⟩ := by
  unfold ftime at h ⊢
  unfold Outward.flow Outward.push SwitchState.advance cutStage Cursor.complete
  simp only [h, ite_true, decide_true]

/-- The side, the length and the signed end of a walk step. -/
def wside (c : Outward) (k : ℝ) (i : BoundaryTurn) : Side := Outward.forward (c.state.turn k i.θ) i.atTie

def wtime (c : Outward) (k : ℝ) (i : BoundaryTurn) : ℝ≥0∞ :=
  min (i.walk c.log (wside c k i)) (Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i))

def wend (c : Outward) (k : ℝ) (i : BoundaryTurn) : ℝ := (wside c k i).sign * (wtime c k i).toReal

theorem walk_fin (h : wtime c k i < ⊤) : c.goAlong k i =
    ⟨⟨⟨c.state.chart ∘ translate (wend c k i : ℂ), (c.state.turn k i.θ).atNewRoot k (wend c k i),
      pullAdd hWin (fun z => z + (wend c k i : ℂ)) (fun _ => 0) c.state.h,
      c.state.past.join ((linePiece 0 (wend c k i)).map c.state.chart), false⟩, i.θ, c.state.record⟩,
      c.log ++ [⟨i.θ, none, some (wside c k i), wtime c k i,
        decide (Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) ≤ i.walk c.log (wside c k i)),
        decide (i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i))⟩],
      if i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i)
        then c.index + 1 else c.index⟩ := by
  have h' := h.ne
  unfold wend wtime wside at *
  unfold Outward.goAlong Outward.push
  simp only [h', ite_false, decide_false]

theorem walk_top (h : wtime c k i = ⊤) : c.goAlong k i =
    ⟨⟨⟨c.state.chart, c.state.w, c.state.h, c.state.past.join ((alongRay (wside c k i)).map c.state.chart),
      true⟩, i.θ, c.state.record⟩,
      c.log ++ [⟨i.θ, none, some (wside c k i), wtime c k i,
        decide (Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) ≤ i.walk c.log (wside c k i)),
        decide (i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i))⟩],
      if i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i)
        then c.index + 1 else c.index⟩ := by
  unfold wtime wside at *
  unfold Outward.goAlong Outward.push Cursor.complete
  simp only [h, ite_true, decide_true]

/-! ### The walk on a dead side -/

theorem wside_dead (ho : (c.state.turn k i.θ).ordered) (hn : ¬ (c.state.turn k i.θ).ready) :
    (c.state.turn k i.θ).cum (wside c k i) 0 ≤ -2 := by
  unfold wside Outward.forward
  split_ifs with h
  · exact h
  · by_contra h1
    refine hn (ready_iff.2 ⟨ho, fun s => ?_⟩)
    by_cases hs : s = i.atTie
    · rw [hs]
      exact not_le.1 h
    · have : s = i.atTie.opp := by
        cases s <;> cases h' : i.atTie <;> simp_all [Side.opp]
      rw [this]
      exact not_le.1 h1

theorem wend_nonneg : 0 ≤ (wside c k i).sign * wend c k i := by
  unfold wend
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  exact ENNReal.toReal_nonneg

theorem wtime_le {x : ℝ} (hx : x ∈ (c.state.turn k i.θ).sites (wside c k i)) (hx' : x ∈ (wside c k i).ray) :
    wtime c k i ≤ ENNReal.ofReal |x| :=
  (min_le_right _ _).trans (sInf_le ⟨x, ⟨hx, hx'⟩, rfl⟩)

theorem wend_free {x : ℝ} (hx : x ∈ (c.state.turn k i.θ).sites (wside c k i))
    (hx' : x ∈ (wside c k i).ray) : (wside c k i).sign * wend c k i ≤ (wside c k i).sign * x := by
  unfold wend
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul, ← abs_ray hx']
  exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (wtime_le hx hx')

/-! ### The step -/

theorem localCoord_comp {f ζ : SphereMap} {g : ℂ → ℂ} (hg : ∀ z ∈ IGBlueprint.H, ζ (pt z) = pt (g z)) :
    EqOn (localCoord (f ∘ ζ)) (localCoord f ∘ g) IGBlueprint.H := fun z hz => by
  show value (f (ζ (pt z))) = value (f (pt (g z)))
  rw [hg z hz]

theorem hol_comp {f ζ : SphereMap} {g : ℂ → ℂ} (hf : Hol f)
    (hg : ∀ z ∈ IGBlueprint.H, ζ (pt z) = pt (g z)) (hd : DifferentiableOn ℂ g IGBlueprint.H)
    (hm : MapsTo g IGBlueprint.H IGBlueprint.H) : Hol (f ∘ ζ) :=
  (hf.comp hd hm).congr (localCoord_comp hg)

/-- The inverse Loewner map of a regular stage. -/
theorem Reg.unzip {v : Word} {a : Stage} (h : Reg v a) {t : ℝ≥0} (htl : (t : ℝ≥0∞) ≤ a.life) :
    (∀ z ∈ IGBlueprint.H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
      DifferentiableOn ℂ (a.unzip t) IGBlueprint.H ∧ MapsTo (a.unzip t) IGBlueprint.H IGBlueprint.H ∧
      InjOn (a.unzip t) IGBlueprint.H := by
  have hW : Continuous a.toDrive.realDriver := h.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact h.zero
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  refine ⟨fun z hz => ?_, QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht,
    fun z hz => (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hz).1,
    fun z hz z' hz' he => QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 ht hz hz' he⟩
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
  · obtain rfl : (0 : ℝ≥0) = t := h0
    rw [zipChart_zero h (subset_closure ⟨z, hz, rfl⟩)]
    exact congrArg pt (InteractingSLE.fwdMapInv_zero_time hW hW0 hz).symm
  · obtain ⟨b, hb, hbW, -, hbZ, -⟩ := h.exists_fine h0 htl
    have h1 := (N6_4Fin.cut_of hb.good h0).inv z hz
    rw [hbZ] at h1
    rw [h1]
    unfold Stage.unzip Drive.realDriver
    rw [hbW]

theorem St.step (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (h : St k b u c)
    (hg : ∀ i, u[c.index]? = some i → c.state.runs k i.θ →
      StrandOK k (c.state.turn k i.θ) (c.state.strand k i.θ)) : St k b u (c.step k u) := by
  by_cases he : c.ended u
  · rwa [step_ended he]
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  obtain ⟨hfit, hhol⟩ := h.live hd
  have ho : (c.state.turn k i.θ).ordered := turnW_ordered hfit.ord _
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hidx hr]
    have hs := hg i hidx hr
    have hle : ftime c k i ≤ (c.state.strand k i.θ).life := min_le_right _ _
    rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
        rwa [ENNReal.coe_toNNReal ht.ne]
      have h1 := (flow_fit hk hu hfit hi hs ht').1
      obtain ⟨h2, h3, h4, -⟩ := hs.reg.unzip ht'
      have h5 : Hol (c.state.chart ∘ (c.state.strand k i.θ).zipChart (ftime c k i).toNNReal) :=
        hol_comp hhol h2 h3 h4
      exact ⟨h1.geo.tame, fun _ => ⟨h1, h5⟩, fun h => Bool.noConfusion h⟩
    · rw [flow_top ht]
      have hl : (c.state.strand k i.θ).life = ⊤ := top_le_iff.1 (ht ▸ hle)
      obtain ⟨h1, h2, -⟩ := flow_path hk hfit hi hs hl
      exact ⟨h1, fun h => Bool.noConfusion h, fun _ => h2⟩
  · rw [step_walk he hidx hr]
    have hn : ¬ (c.state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
    have hcum := wside_dead ho hn
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      have h1 := (walk_fit hk hu hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx').1
      have h5 : Hol (c.state.chart ∘ translate (wend c k i : ℂ)) := by
        refine hol_comp hhol (ζ := translate (wend c k i : ℂ)) (g := fun z => z + (wend c k i : ℂ))
          (fun z _ => rfl) (differentiableOn_id.add_const _) fun z hz => ?_
        show 0 < (z + ((wend c k i : ℝ) : ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]
        exact hz
      exact ⟨h1.geo.tame, fun _ => ⟨h1, h5⟩, fun h => Bool.noConfusion h⟩
    · rw [walk_top ht]
      obtain ⟨h1, h2, -⟩ := walk_ray hk hfit hi hcum fun x hx hx' =>
        absurd (ht ▸ wtime_le hx hx') (not_le.2 ENNReal.ofReal_lt_top)
      exact ⟨h1, fun h => Bool.noConfusion h, fun _ => h2⟩

end IGBlueprint.Lib.N42_1Fin
