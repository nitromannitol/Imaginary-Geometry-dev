import IGBlueprint.Lib.N47_3FinPln
import IGBlueprint.Lib.N42_1FinWorks

/-!
# Node 47.3: a program is the run of its plan

`after u l`: the plan `u` which reads the log behind the log `l`. `mv_run`: along a good run the chart of the state is the chart read from the log.
`atStep_eq`: the states of a program at the tip of a slit with log `l` are the states of the plan `after (planOf p D F) l`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N30_2Rec

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {l : WordLog}

/-! ### Reading behind a log -/

/-- The turn which reads the log behind `l`. -/
def shiftT (l : WordLog) (i : BoundaryTurn) : BoundaryTurn :=
  ⟨i.θ, i.atTie, fun r a => i.test (l ++ r) a, fun r s => i.walk (l ++ r) s⟩

def after (u : BoundaryPlan) (l : WordLog) : BoundaryPlan := u.map (shiftT l)

theorem shiftT_valid {i : BoundaryTurn} (hi : i.valid) (l : WordLog) : (shiftT l i).valid := by
  have h1 : ∀ {β : Type} [MeasurableSpace β], Measurable fun p : WordLog × β => (l ++ p.1, p.2) := fun {β} _ =>
    (measurable_append measurable_const measurable_fst).prodMk measurable_snd
  exact ⟨hi.1.comp h1, hi.2.1.comp h1, fun r a b t h => hi.2.2 (l ++ r) a b t h⟩

theorem mem_after {i : BoundaryTurn} (hi : i ∈ after u l) : ∃ j ∈ u, i = shiftT l j := by
  obtain ⟨j, h1, h2⟩ := List.mem_map.1 hi; exact ⟨j, h1, h2.symm⟩

theorem after_valid (hu : u.valid) (l : WordLog) : (after u l).valid := by
  refine ⟨fun h => hu.1 (List.map_eq_nil_iff.1 h), fun i hi => ?_, fun i hi j hj => ?_⟩
  · obtain ⟨j, h1, rfl⟩ := mem_after hi; exact shiftT_valid (hu.2.1 j h1) l
  · obtain ⟨i', h1, rfl⟩ := mem_after hi
    obtain ⟨j', h2, rfl⟩ := mem_after hj
    exact hu.2.2 i' h1 j' h2

theorem after_permits (h : b.permits k u) (l : WordLog) : b.permits k (after u l) := fun i hi => by
  obtain ⟨j, h1, rfl⟩ := mem_after hi; exact h j h1

theorem permits_after (h : b.permits k (after u l)) : b.permits k u := fun i hi => h (shiftT l i) (List.mem_map_of_mem hi)

theorem after_length : (after u l).length = u.length := List.length_map _

theorem after_get (j : ℕ) : (after u l)[j]? = (u[j]?).map (shiftT l) := List.getElem?_map ..

/-- The state with a longer log. -/
def pre (l : WordLog) (x : Outward) : Outward := ⟨x.state, l ++ x.log, x.index⟩

theorem pre_ended {x : Outward} : (pre l x).ended u ↔ x.ended (after u l) := by
  unfold Outward.ended; rw [after_length]; rfl

theorem pre_step (x : Outward) : (pre l x).step k u = pre l (x.step k (after u l)) := by
  unfold Outward.step
  by_cases he : x.ended (after u l)
  · rw [ite_eq_left he, ite_eq_left (pre_ended.2 he)]
  · rw [ite_eq_right he, ite_eq_right (mt pre_ended.1 he), after_get]
    show (match u[x.index]? with | none => _ | some i => _) = _
    cases h1 : u[x.index]? with
    | none => rfl
    | some i =>
      show (if x.state.runs k i.θ then _ else _) = pre l (if x.state.runs k i.θ then _ else _)
      split_ifs
      · unfold Outward.flow Outward.push pre
        simp only [List.append_assoc]
        rfl
      · unfold Outward.goAlong Outward.push pre
        simp only [List.append_assoc]
        rfl

theorem pre_launch {x : Outward} : N42_1Fin.Launch k u (pre l x) ↔ N42_1Fin.Launch k (after u l) x := by
  unfold N42_1Fin.Launch
  constructor
  · intro h i hi hr
    rw [after_get] at hi
    obtain ⟨j, h1, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact h j h1 hr
  · intro h i hi hr
    exact h (shiftT l i) (by rw [after_get, show u[x.index]? = some i from hi]; rfl) hr

/-! ### The chart of a good run -/

theorem Good.cont {v : Word} {a : Stage} (ha : N42_1Fin.Good k v a) : N42_1Fin.Cont a := by
  have h1 := N2_3.good_of_regular (regular_of ha.ok.reg ha.ok.pos)
  exact ⟨h1.1, h1.2.1⟩

/-- The chart of one active event. -/
theorem evMap_flow {v : Word} {a : Stage} (ha : N42_1Fin.Good k v a) {t : ℝ≥0∞} (ht : t < ⊤) (htl : t ≤ a.life) {θ : ℝ} {b₁ b₂ : Bool} (z : HP) :
    pt (evMap ⟨θ, some (cutStage a t), none, t, b₁, b₂⟩ z) = a.zipChart t.toNNReal (pt z) := by
  have hc : N42_1Fin.Cont (cutStage a t) := (Good.cont ha).cutStage t
  have e1 : cutStage a t = RootData.stopped a t.toNNReal := ite_eq_right ht.ne
  have e2 : (normS (cutStage a t)).toDrive = (cutStage a t).toDrive := N2_3.decodeDrive_code hc.1
  have h0 : (normS (cutStage a t)).W 0 = 0 := by
    show (normS (cutStage a t)).toDrive.W 0 = 0
    rw [e2, e1]
    show a.W (min t.toNNReal 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t.toNNReal from bot_le)]; exact ha.ok.reg.zero
  have e3 : (fixS (cutStage a t)).toDrive = (cutStage a t).toDrive := by
    unfold fixS; rw [ite_eq_left h0, e2]
  have e4 : (evMap ⟨θ, some (cutStage a t), none, t, b₁, b₂⟩ z : ℂ) = (fixS (cutStage a t)).unzip t.toNNReal z := rfl
  have e5 : (fixS (cutStage a t)).unzip t.toNNReal z = a.unzip t.toNNReal z := by
    rw [← unzip_stopped ha.ok.reg t.toNNReal z.2, ← e1]
    unfold Stage.unzip; rw [e3]
  rw [e4, e5]
  exact ((ha.ok.reg.unzip (by rwa [ENNReal.coe_toNNReal ht.ne])).1 z z.2).symm

/-- The chart of one walk event. -/
theorem evMap_walk {s : Side} {t : ℝ≥0∞} {θ : ℝ} {b₁ b₂ : Bool} (z : HP) :
    pt (evMap ⟨θ, none, some s, t, b₁, b₂⟩ z) = translate ((s.sign * t.toReal : ℝ) : ℂ) (pt z) := rfl

theorem done_of_top {i : BoundaryTurn} {c : Outward} (h : ftime c k i = ⊤) : (c.flow k i).state.done = true := by rw [flow_top h]

/-- **The chart of the state is the chart of the log.** -/
theorem mv_run (hP : Path k b u h) (n : ℕ) : (Outward.atStage k b u h n).state.done = false →
    ∀ z : HP, pt (mv (Outward.atStage k b u h n).log z) = (Outward.atStage k b u h n).state.chart (pt z) := by
  induction n with
  | zero =>
    intro _ z
    show pt (z : ℂ) = pt (z + ((0 : ℝ) : ℂ))
    rw [Complex.ofReal_zero, add_zero]
  | succ n ih =>
    rw [atStage_succ]
    set c := Outward.atStage k b u h n with hc
    intro hd z
    by_cases he : c.ended u
    · rw [step_ended he] at hd ⊢; exact ih hd z
    obtain ⟨hd', i, hi, hidx⟩ := exists_turn he
    by_cases hr : c.state.runs k i.θ
    · rw [step_flow he hidx hr] at hd ⊢
      have hg := hP.launch n i hidx hr
      rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        show pt (mv (c.log ++ [_]) z) = c.state.chart ((c.state.strand k i.θ).zipChart (ftime c k i).toNNReal (pt z))
        rw [mv_append, ih hd', ← evMap_flow hg ht (min_le_right _ _) z]
        rfl
      · rw [done_of_top ht] at hd; exact absurd hd (by simp)
    · rw [step_walk he hidx hr] at hd ⊢
      rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        show pt (mv (c.log ++ [_]) z) = c.state.chart (translate (wend c k i : ℂ) (pt z))
        rw [mv_append, ih hd']
        rfl
      · rw [walk_top ht] at hd; exact absurd hd (by simp)

/-! ### The program -/

/-- The active step with the time `τ` of the test. -/
def flowT (c : Outward) (k θ : ℝ) (τ : ℝ≥0∞) : Outward :=
  let a := c.state.strand k θ
  let t := min τ a.life
  c.push (c.state.advance k (θ, fun _ _ => τ) a) ⟨θ, .left, fun _ _ => τ, fun _ _ => τ⟩
    (some (if t = ⊤ then a else RootData.stopped a t.toNNReal)) none τ a.life

theorem flow_congr {x : Outward} {i j : BoundaryTurn} (hθ : i.θ = j.θ) (ht : i.test x.log (x.state.strand k i.θ) = j.test x.log (x.state.strand k i.θ)) :
    x.flow k i = x.flow k j := by
  have h1 : ∀ i : BoundaryTurn, x.flow k i = flowT x k i.θ (i.test x.log (x.state.strand k i.θ)) := fun i => rfl
  rw [h1, h1, ← hθ, ht]

theorem goAlong_congr {x : Outward} {i j : BoundaryTurn} (hθ : i.θ = j.θ) (ha : i.atTie = j.atTie) (ht : ∀ s, i.walk x.log s = j.walk x.log s) :
    x.goAlong k i = x.goAlong k j := by
  obtain ⟨θ, s, T, S⟩ := i
  obtain ⟨θ', s', T', S'⟩ := j
  obtain rfl : θ = θ' := hθ
  obtain rfl : s = s' := ha
  unfold Outward.goAlong Outward.push
  simp only at ht ⊢
  simp only [ht]

variable {p : HitProgram} {D : HitBook} {F F₀ f₀ : SphereMap}

/-- The strand stays in the closed half-plane. -/
theorem eta_im {v : Word} {a : Stage} (ha : Reg v a) (t : ℝ≥0) : 0 ≤ (a.η t).im := by
  rcases le_total (t : ℝ≥0∞) a.life with h1 | h1
  · exact ha.gen.2.1 t h1
  · rw [ha.gen.2.2.1 t h1]
    refine ha.gen.2.1 _ ?_
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h1)]

theorem mem_cl {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := N1_1.pt_mem_cl hz

/-- **The states of a program are the states of its plan.** -/
theorem atStep_eq (hA : ∀ j, IsClosed (p.aim D j)) (hF₀ : ContinuousOn F₀ (closure half)) (hf₀ : ContinuousOn f₀ (closure half))
    (hm : MapsTo f₀ (closure half) (closure half)) (hl : ∀ z : HP, pt (mv l z) = f₀ (pt z)) (hF : ∀ q, F q = F₀ (f₀ q))
    (hP : Path k b (after (planOf p D F₀) l) h) (n : ℕ) :
    (p.step D F k)^[n] (Outward.initial k b h) = Outward.atStage k b (after (planOf p D F₀) l) h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, atStage_succ]
    set x := Outward.atStage k b (after (planOf p D F₀) l) h n with hx
    have hlen : (after (planOf p D F₀) l).length = p.letters.length := after_length.trans planOf_length
    unfold HitProgram.step
    by_cases he : x.ended (after (planOf p D F₀) l)
    · have he' : p.ended x := by unfold HitProgram.ended; unfold Outward.ended at he; rwa [hlen] at he
      rw [ite_eq_left he', step_ended he]
    · have he' : ¬ p.ended x := by unfold HitProgram.ended; unfold Outward.ended at he; rwa [hlen] at he
      rw [ite_eq_right he']
      have hd : x.state.done = false := (exists_turn he).1
      have hj : x.index < p.letters.length := hlen ▸ index_lt he
      set i := shiftT l (hitTurn F₀ (p.aim D x.index) (p.letters[x.index]?.getD 0 - π)) with hi
      have hidx : (after (planOf p D F₀) l)[x.index]? = some i := by rw [after_get, planOf_get hj]; rfl
      have hθ : (p.instruction D F x).θ = i.θ := rfl
      have hgeo := ((hP.st n).live hd).1.geo
      have hΓ : ContinuousOn (fun z : ℂ => F (x.state.chart (pt z))) {z | 0 ≤ z.im} := by
        have h1 : ContinuousOn (fun q => F₀ (f₀ q)) (closure half) := hF₀.comp hf₀ hm
        have h2 : ContinuousOn (fun z : ℂ => x.state.chart (pt z)) {z | 0 ≤ z.im} :=
          hgeo.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz
        exact (h1.comp h2 fun z hz => hgeo.maps (mem_cl hz)).congr fun z _ => hF _
      have hG : ∀ z : HP, logG F₀ (l ++ x.log) z = F (x.state.chart (pt z)) := fun z => by
        unfold logG
        rw [mv_append, hl, mv_run hP n hd, hF]
      by_cases hr : x.state.runs k i.θ
      · rw [step_flow he hidx hr]
        have hr' : x.state.runs k (p.instruction D F x).θ := hr
        have hg := hP.launch n i hidx hr
        show (if _ then _ else _) = _
        rw [ite_eq_left hr']
        refine flow_congr hθ ?_
        exact (robT_eq (hA _) hΓ hG (Good.cont hg).2 (eta_im hg.ok.reg)).symm
      · rw [step_walk he hidx hr]
        have hr' : ¬ x.state.runs k (p.instruction D F x).θ := hr
        show (if _ then _ else _) = _
        rw [ite_eq_right hr']
        refine goAlong_congr hθ rfl fun s => ?_
        exact (robT_eq (X := fun t : ℝ≥0 => ((s.sign * t : ℝ) : ℂ)) (hA _) hΓ hG (by fun_prop) fun t => by simp).symm

end IGBlueprint.Lib.N47_3Fin
