import IGBlueprint.Lib.N72_7FinCrtDefs
import IGBlueprint.Lib.N72_5FinRst
import IGBlueprint.Lib.N72_5FinRes
import IGBlueprint.Lib.N72_2FinLegWrd
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N7_4FinAM

/-!
# Node 72.7, `CriticalStep`: the corner moved up the wall

The walk from the corner is the end of a walk which starts on the wall. `edge_walk`: almost surely the program `edgePlan` in the field with the corner at `-1` runs along the wall
to the corner, and goes on as the walk from the corner in the moved field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq)
open InteractingSLE InteractingSLE.Sec7.StripSysField

variable {k h : ℝ} {G : HField}

/-- The first turn goes the length one. -/
def wallTurn : BoundaryTurn := ⟨π / 2, .left, fun _ _ => ⊤, fun _ _ => 1⟩

/-- Along the wall to the corner, then for ever. -/
def edgePlan : BoundaryPlan := [wallTurn, foreverTurn (π / 2) .left]

theorem wallTurn_valid : wallTurn.valid := ⟨measurable_const, measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

theorem foreverTurn_valid (θ : ℝ) (s : Side) : (foreverTurn θ s).valid := ⟨measurable_const, measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

theorem edge_angle : ∀ i ∈ edgePlan, i.θ = π / 2 := by
  intro i hi
  rcases List.mem_cons.1 hi with rfl | hi
  · rfl
  · rw [List.mem_singleton.1 hi]; rfl

theorem edgePlan_valid : edgePlan.valid := by
  refine ⟨by simp [edgePlan], fun i hi => ?_, fun i hi j hj => ?_⟩
  · rcases List.mem_cons.1 hi with rfl | hi
    · exact wallTurn_valid
    · rw [List.mem_singleton.1 hi]; exact foreverTurn_valid _ _
  · rw [edge_angle i hi, edge_angle j hj, sub_self, abs_zero]; exact Real.pi_pos.le

theorem wallPlan_valid : BoundaryPlan.valid [wallTurn] := by
  refine ⟨by simp, fun i hi => ?_, fun i hi j hj => ?_⟩
  · rw [List.mem_singleton.1 hi]; exact wallTurn_valid
  · rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le

theorem corner_valid : (cornerSteps k h).valid := by
  intro y hy
  have h0 : y ≠ 0 := fun e => hy (by rw [e]; exact Finset.mem_singleton_self _)
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · filter_upwards [Iio_mem_nhds h1] with z hz
    have hz : z < 0 := hz
    show (if z < 0 then h else _) = if y < 0 then h else _
    rw [ite_eq_left hz, ite_eq_left h1]
  · filter_upwards [Ioi_mem_nhds h1] with z hz
    show (if z < 0 then h else _) = if y < 0 then h else _
    rw [ite_eq_right (not_lt.2 (le_of_lt hz)), ite_eq_right (not_lt.2 h1.le)]

theorem edge_moved : (edgeSteps k h).moved (-1) = cornerSteps k h := by
  unfold Steps.moved edgeSteps cornerSteps
  congr 1
  · funext t
    have : t + -1 < -1 ↔ t < 0 := by constructor <;> intro h <;> linarith
    simp only [this]
  · simp

theorem corner_moved : (cornerSteps k h).moved 1 = edgeSteps k h := by
  unfold Steps.moved edgeSteps cornerSteps
  congr 1
  · funext t
    have : t + 1 < 0 ↔ t < -1 := by constructor <;> intro h <;> linarith
    simp only [this]
  · simp

theorem edge_valid : (edgeSteps k h).valid := by rw [← corner_moved]; exact N47_2Fin.moved_valid corner_valid 1

/-- The law of the moved field. -/
theorem law_moved {b : Steps} (hb : b.valid) (x : ℝ) : AEMeasurable (fun g => moveField hWin (x : ℂ) 0 g) b.law ∧
    b.law.map (fun g => moveField hWin (x : ℂ) 0 g) = (b.moved x).law := by
  obtain ⟨h1, h2⟩ := N47_2Fin.gff_of_law hb
  have h3 := Supp9.IsGFFWithBoundaryData.recenter hb x h2
  have e : (fun g : HField => moveField hWin (x : ℂ) 0 g) = fun g => Exist.flowField x 0 (id g) := funext fun g => N47_2Fin.moveField_eq _ _
  rw [e]
  exact ⟨h3.1.aemeasurable, N47_2Fin.law_of_gff (N47_2Fin.moved_valid hb x) h3⟩

theorem wall_left (hk : 0 < k) : -1 + Side.left.sign * (wallHeight k + π / 2 * chi k) / lam k = -2 := by
  have := (lam_pos hk).ne'
  unfold wallHeight; simp only [Side.sign]; field_simp; ring

theorem wall_right (hk : 0 < k) : -1 + Side.right.sign * (wallHeight k + π / 2 * chi k) / lam k = 0 := by
  have := (lam_pos hk).ne'
  unfold wallHeight; simp only [Side.sign]; field_simp; ring

theorem avoid_neg (hk : flowing k) : avoid k < 0 := by unfold avoid; linarith [hk.2]

theorem edge_permits (hk : flowing k) (hp : (cornerSteps k h).permits k [foreverTurn (π / 2) .left]) : (edgeSteps k h).permits k edgePlan := by
  intro i hi s x hx hxc
  have ha := avoid_neg hk
  rw [edge_angle i hi]
  have hx1 : x ≠ -1 := fun e => hxc (by rw [e]; exact Finset.mem_singleton_self _)
  have hv : ∀ y : ℝ, ¬ y < -1 → (edgeSteps k h).value y = wallHeight k := fun y hy => ite_eq_right hy
  cases s
  · have hx : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
    by_cases h1 : x < -1
    · have h2 := hp (foreverTurn (π / 2) .left) (List.mem_singleton_self _) .left (x + 1) (by
        show 0 < Side.left.sign * (x + 1); simp only [Side.sign]; linarith) (fun e => by
        have := Finset.mem_singleton.1 e; linarith)
      have h3 : (cornerSteps k h).value (x + 1) = (edgeSteps k h).value x := by
        show (if x + 1 < 0 then h else _) = if x < -1 then h else _
        rw [ite_eq_left (by linarith), ite_eq_left h1]
      unfold Steps.reading at h2 ⊢
      rw [h3] at h2; exact h2
    · unfold Steps.reading
      rw [hv x h1, wall_left hk.1]; linarith
  · have hx : 0 < x := by have : 0 < Side.right.sign * x := hx; simp only [Side.sign] at this; linarith
    unfold Steps.reading
    rw [hv x (by linarith), wall_right hk.1]; linarith

/-! ### The first turn -/

theorem line_start (x y : ℝ) : (linePiece x y).start = realPt x := by
  rw [N63_6Fin.line_raw, N4_3Rep.start_ofRaw]
  show realPt (x + 0 * (y - x)) = _; rw [zero_mul, add_zero]

/-- The first state. -/
abbrev ini (k h : ℝ) (G : HField) : Outward := Outward.initial k (edgeSteps k h) G

theorem ini_turn : (ini k h G).state.turn k (π / 2) = turnW k ((edgeSteps k h).word k 0 0) (π / 2) := by
  show turnW k _ (π / 2 - 0) = _; rw [sub_zero]; rfl

theorem ini_cum (hk : 0 < k) (s : Side) : (turnW k ((edgeSteps k h).word k 0 0) (π / 2)).cum s 0 = if s = .left then -2 else 0 := by
  have ho : (turnW k ((edgeSteps k h).word k 0 0) (π / 2)).ordered := turnW_ordered (N5_2.word_ordered _ _ _ _) _
  obtain ⟨z, h1, h2, h3⟩ := ((N72_5Fin.cum_near hk ho (Aeq.refl _) s le_rfl).and ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))).exists
  have h2 : 0 < z := h2
  have h4 : s.sign * z ≠ 0 := by cases s <;> simp [Side.sign, h2.ne']
  have h5 : ¬ s.sign * z < -1 := by cases s <;> simp only [Side.sign] <;> linarith [h3.1, h3.2]
  have h6 : s.sign * z ≠ -1 := by cases s <;> simp only [Side.sign] <;> intro e <;> linarith [h3.1, h3.2]
  rw [h1, turnW_heights hk _ _ h4, N5_2Fin.heights_value hk edge_valid 0 0 h4 (by rw [add_zero]; exact fun e => h6 (Finset.mem_singleton.1 e)), add_zero,
    show (edgeSteps k h).value (s.sign * z) = wallHeight k from ite_eq_right h5, zero_mul, add_zero]
  cases s
  · exact wall_left hk
  · exact wall_right hk

theorem ini_side (hk : 0 < k) : wside (ini k h G) k wallTurn = .left := by
  unfold wside Outward.forward
  show (if ((ini k h G).state.turn k (π / 2)).cum .left 0 ≤ -2 then Side.left else Side.left.opp) = _
  rw [ini_turn, ini_cum hk, ite_eq_left rfl, ite_eq_left le_rfl]

theorem ini_len : (1 : ℝ≥0∞) ≤ Outward.lengthToVertex ((ini k h G).state.turn k (π / 2)) .left := by
  refine le_sInf ?_
  rintro _ ⟨x, ⟨⟨q, hq⟩, hx⟩, rfl⟩
  have hx0 : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
  have hs : x ∈ ((edgeSteps k h).word k 0 0).sites .left := by
    rcases List.mem_cons.1 (show (x, q) ∈ (0, _) :: ((edgeSteps k h).word k 0 0).left from hq) with e | e
    · exact absurd (Prod.mk.inj e).1 hx0.ne
    · exact ⟨q, e⟩
  rcases N5_2Fin.mem_sites_word.1 hs with e | ⟨-, -, e⟩
  · exact absurd e hx0.ne
  · have e : x = -1 := by have := Finset.mem_singleton.1 e; linarith
    show (1 : ℝ≥0∞) ≤ ENNReal.ofReal |x|
    rw [e]; simp

theorem ini_time (hk : 0 < k) : wtime (ini k h G) k wallTurn = 1 := by
  unfold wtime
  rw [ini_side hk]
  exact min_eq_left ini_len

theorem ini_end (hk : 0 < k) : wend (ini k h G) k wallTurn = -1 := by
  unfold wend
  rw [ini_side hk, ini_time hk]
  simp [Side.sign]

/-- The state at the corner. -/
theorem wall_result (hk : 0 < k) : let C := Outward.result k (edgeSteps k h) [wallTurn] G
    C.state.done = false ∧ C.state.chart = translate ((-1 : ℝ) : ℂ) ∧ C.state.past = linePiece 0 (-1) ∧ C.state.h = moveField hWin ((-1 : ℝ) : ℂ) 0 G ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (C.stepMean k).value y = (cornerSteps k h).value y := by
  have hne : ¬ (ini k h G).ended [wallTurn] := by
    rintro (h3 | h3)
    · exact Bool.noConfusion (show false = true from h3)
    · exact absurd (show 1 ≤ 0 from h3) (by norm_num)
  have hr : ¬ (ini k h G).state.runs k wallTurn.θ := fun h3 => by
    have h4 := (ready_iff.1 h3.2).2 .left
    rw [show wallTurn.θ = π / 2 from rfl, ini_turn, ini_cum hk, ite_eq_left rfl] at h4
    exact lt_irrefl _ h4
  have hone : Outward.atStage k (edgeSteps k h) [wallTurn] G 1 = (ini k h G).goAlong k wallTurn := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, atStage_succ]
    exact step_walk hne rfl hr
  rw [walk_fin (by rw [ini_time hk]; exact ENNReal.one_lt_top)] at hone
  have hend : (Outward.atStage k (edgeSteps k h) [wallTurn] G 1).ended [wallTurn] := .inr (by
    rw [hone]
    show 1 ≤ if _ then 0 + 1 else 0
    rw [ite_eq_left (by rw [ini_side hk]; exact ini_len)])
  have hcount : Outward.count k (edgeSteps k h) [wallTurn] G = 1 := by
    refine le_antisymm (Nat.sInf_le hend) (Nat.one_le_iff_ne_zero.2 fun h3 => ?_)
    have h4 := Nat.sInf_mem (s := {n | (Outward.atStage k (edgeSteps k h) [wallTurn] G n).ended [wallTurn]}) ⟨1, hend⟩
    rw [show sInf {n | (Outward.atStage k (edgeSteps k h) [wallTurn] G n).ended [wallTurn]} = 0 from h3] at h4
    exact hne h4
  have hC : Outward.result k (edgeSteps k h) [wallTurn] G = Outward.atStage k (edgeSteps k h) [wallTurn] G 1 := by unfold Outward.result; rw [hcount]
  have htr : translate ((0:ℝ):ℂ) = id := translate_zero
  intro C
  have hCe : C = _ := hC.trans hone
  rw [ini_end hk] at hCe
  refine ⟨by rw [hCe], ?_, ?_, ?_, ?_⟩
  · rw [hCe]; show translate ((0:ℝ):ℂ) ∘ translate ((-1 : ℝ) : ℂ) = _; rw [htr]; rfl
  · rw [hCe]
    show (Curve.const (realPt 0)).join ((linePiece 0 (-1)).map (translate ((0:ℝ):ℂ))) = _
    rw [htr, N1_1.map_id]
    rw [← line_start 0 (-1)]; exact N7_4Fin.const_join_all _
  · rw [hCe]
    show pullAdd hWin (fun z => z + ((-1 : ℝ) : ℂ)) (fun _ => 0) (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) G) = _
    rw [pullAdd_zero]; rfl
  · obtain ⟨S, hS, h1⟩ := N72_5Fin.root_aeq hk (turnW k ((edgeSteps k h).word k 0 0) (π / 2)) (-1)
    refine ⟨S ∪ {0, 1}, hS.union (by simp), fun y hy => ?_⟩
    rw [mem_union, not_or, mem_insert_iff, mem_singleton_iff, not_or] at hy
    obtain ⟨hyS, hy0, hy1⟩ := hy
    rw [N47_2Fin.stepMean_eq, N47_2Fin.tipSteps_value, hCe]
    show ((((ini k h G).state.turn k (π / 2))).atNewRoot k (-1)).heights k y - π / 2 * chi k = _
    rw [ini_turn, h1 y hyS]
    show (turnW k ((edgeSteps k h).word k 0 0) (π / 2)).heights k (y + -1) - _ = _
    rw [turnW_heights hk _ _ (fun e => hy1 (by linarith)), N5_2Fin.heights_value hk edge_valid 0 0 (fun e => hy1 (by linarith)) (by
      rw [add_zero]; exact fun e => hy0 (by have := Finset.mem_singleton.1 e; linarith)), add_zero, zero_mul, add_zero, add_sub_cancel_right]
    exact congrFun (congrArg Steps.value edge_moved) y

/-- **The walk from the wall.** -/
theorem edge_walk (hk : flowing k) (hp : (cornerSteps k h).permits k [foreverTurn (π / 2) .left]) : ∀ᵐ G ∂(edgeSteps k h).law,
    let R := (Outward.result k (edgeSteps k h) edgePlan G).state.past
    R.Simple ∧ halfChord R ∧ R = (linePiece 0 (-1)).join ((cornerWalk k h (moveField hWin ((-1 : ℝ) : ℂ) 0 G)).map (translate ((-1 : ℝ) : ℂ))) := by
  have hq := edge_permits hk hp
  filter_upwards [ae_path hk edge_valid edgePlan_valid hq, N72_5Fin.restart_ae (u := [wallTurn]) hk edge_valid wallPlan_valid edgePlan_valid hq] with G h1 h2
  have hw := works_of hk edge_valid edgePlan_valid h1
  have hf := hw.2.2.2.2.2.1 ⟨foreverTurn (π / 2) .left, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨c1, c2, c3, c4, S, hS, c5⟩ := wall_result (k := k) (h := h) (G := G) hk.1
  refine ⟨hw.2.2.2.1 ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, hw.2.1⟩, _, ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩, (OnePoint.infty_ne_coe _).symm⟩, ⟨hw.2.1, hf, hw.2.2.1⟩, ?_⟩
  refine (h2 c1).trans ?_
  rw [c2, c3, c4, N72_2Fin.Leg.result_congr (b := (Outward.result k (edgeSteps k h) [wallTurn] G).stepMean k) (N47_2Fin.tipSteps_valid _ _) corner_valid hS c5]
  rfl

/-- **The moved tests.** The field of the walk from the corner, moved up the wall, passes the tests. -/
def MovedTests (S : WalkTests) (k : ℝ) : WalkTests := fun b u => {G | G ∈ S b u ∧ ∀ h, b = cornerSteps k h → u = [foreverTurn (π / 2) .left] →
  (cornerWalk k h G).start = pt 0 ∧ (cornerWalk k h G).trace ⊆ closure half ∧ ∃ G' ∈ S (edgeSteps k h) edgePlan, G' = moveField hWin ((1 : ℝ) : ℂ) 0 G ∧
    let R := (Outward.result k (edgeSteps k h) edgePlan G').state.past
    R.Simple ∧ halfChord R ∧ R = (linePiece 0 (-1)).join ((cornerWalk k h G).map (translate ((-1 : ℝ) : ℂ)))}

theorem back_forth (G : HField) : moveField hWin ((-1 : ℝ) : ℂ) 0 (moveField hWin ((1 : ℝ) : ℂ) 0 G) = G := by
  have h1 := N72_5Fin.move_move 1 (-1) G
  rw [show (1 : ℝ) + -1 = 0 by norm_num, pullAdd_zero] at h1
  exact h1

theorem corner_inj {h h' : ℝ} (e : cornerSteps k h = cornerSteps k h') : h = h' := by
  have := congrFun (congrArg Steps.value e) (-1)
  have e1 : ∀ h : ℝ, (cornerSteps k h).value (-1) = h := fun h => ite_eq_left (by norm_num)
  rwa [e1, e1] at this

theorem movedTests_full {S : WalkTests} (hk : flowing k) (hS : Full k S) : Full k (MovedTests S k) := by
  intro b u hb hu hp
  have h1 := hS b u hb hu hp
  by_cases hc : ∃ h, b = cornerSteps k h ∧ u = [foreverTurn (π / 2) .left]
  · obtain ⟨h, rfl, rfl⟩ := hc
    have hm := law_moved (corner_valid (k := k) (h := h)) 1
    rw [corner_moved] at hm
    have h2 := (hS _ _ (edge_valid (k := k) (h := h)) edgePlan_valid (edge_permits hk hp)).and (edge_walk hk hp)
    rw [← hm.2] at h2
    filter_upwards [h1, ae_of_ae_map hm.1 h2, ae_path hk hb hu hp] with G h3 ⟨h4, h5⟩ h6
    have hw := works_of hk hb hu h6
    refine ⟨h3, fun h' e _ => ?_⟩
    obtain rfl := corner_inj e
    rw [back_forth] at h5
    exact ⟨hw.2.1, hw.2.2.1, _, h4, rfl, h5⟩
  · filter_upwards [h1] with G h3
    exact ⟨h3, fun h e e' => absurd ⟨h, e, e'⟩ hc⟩

end IGBlueprint.Lib.N72_7Fin
