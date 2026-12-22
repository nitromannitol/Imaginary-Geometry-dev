import IGBlueprint.Lib.N30_4FinAsm
import IGBlueprint.Lib.N24_1FinPlane
import IGBlueprint.Lib.PlaneAlignment

/-!
# Node 30.4: the continuation of a ray does not depend on the lift

`StartsTurnR`: the statement `StartsTurn` of `N30_4FinDefs.lean` with the hypothesis that the exterior of the
trace at the time `s` has its map (without it the charts are arbitrary functions). `startsTurnR` proves it.
`outgoing_of_reg`: the clause `outgoing` of 30.4 from the continuation of one ray, for a regular sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N25_1Fin PlaneTurn

/-- **`Starts` does not depend on the lift**, for a ray whose trace at the time `s` has its exterior map. -/
def StartsTurnR (p : Seed) : Prop :=
  p.good → ∀ (U : Window) (z : ℂ) (θ : ℝ) (γ : Ray) (h : Fld U) (s : ℝ) (N : ℤ),
    reciprocalDisk ((Ray.atClock (around U z) γ s).trace s) s ((Ray.atClock (around U z) γ s).inv s) →
    Starts p U z θ γ h s → Starts p U z θ (γ.addIndex N) (shift h (N * p.r)) s

/-! ### The opening at the tip -/

/-- The opening of the turned ray is the turned opening. -/
theorem tipChart_turn (e : PlaneRay) (p : Seed) (s R : ℝ) : ∃ (w v : ℝ) (z : ℂ) (x : ℝ),
    e.tipChart p s R = before w v p.ρ z R x ∧ (e.addIndex 1).tipChart p s R = after w v p.ρ z R x := by
  refine ⟨-e.U s, -e.V s, (e.tipChart p s R).z, (e.tipChart p s R).x, rfl, ?_⟩
  have hU : -(e.addIndex 1).U s = -e.U s - 2 * π := by
    show -(e.U s + ((1 : ℤ) : ℝ) * fullTurn) = _
    unfold fullTurn; push_cast; ring
  have hV : -(e.addIndex 1).V s = -e.V s - 2 * π := by
    show -(e.U s + ((1 : ℤ) : ℝ) * fullTurn + e.X s) = -(e.U s + e.X s) - _
    unfold fullTurn; push_cast; ring
  have ha : (e.addIndex 1).lifted p.ρ s = CircleWord.reciprocal (-e.U s - 2 * π) (-e.V s - 2 * π) p.ρ := by
    unfold PlaneRay.lifted; rw [hU, hV]
  have hw : (CircleWord.reciprocal (-e.U s - 2 * π) (-e.V s - 2 * π) p.ρ).w = -e.U s - 2 * π := rfl
  unfold PlaneRay.tipChart
  simp only [ha, hV, hw, cis_sub_two_pi, pivot_turn]
  rfl

/-- The clauses of `Starts` as a statement about an opening, a chart and a field. -/
def Go (p : Seed) (U : Window) (z : ℂ) (γ : Ray) (s ε R : ℝ) (β : ℝ → Radial) (o : Opening) (F : ℂ → ℂ)
    (a : Fld (hCap (2 * R))) : Prop :=
  o.valid ∧ o.unforced ∧ o.calibration p.q p.b p.C = 0 ∧
    (∀ w ∈ halfDisk (2*R), F w + z ∈ points U ∧ F w ∉ (Ray.atClock (around U z) γ s).trace s ∧
      ‖F w - (Ray.atClock (around U z) γ s).η s‖ < ε) ∧
    ∃ t > s, Ray.live (around U z) γ t ∧
      (∀ v ∈ Icc s t, ‖(Ray.atClock (around U z) γ v).η v - (Ray.atClock (around U z) γ s).η s‖ < ε) ∧
      o.time (β t) = (t-s).toNNReal ∧ o.cut (β t) = capGraph p.q (o.word,R,⟨hCap (2*R),a⟩)

theorem starts_iff {p : Seed} {U : Window} {z : ℂ} {θ : ℝ} {γ : Ray} {h : Fld U} {s : ℝ} :
    Starts p U z θ γ h s ↔ ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
      Go p U z γ s ε ((1/2 : ℝ)^j) (fun t => (Ray.atClock (around U z) γ t).inward s)
        ((Ray.atClock (around U z) γ s).tipChart p s ((1/2 : ℝ)^j))
        ((Ray.atClock (around U z) γ s).capMap p s ((1/2 : ℝ)^j))
        ((Ray.atClock (around U z) γ s).capField p s ((1/2 : ℝ)^j) z θ h) := Iff.rfl

theorem calibration_op {p : Seed} (hp : p.good) {w v : ℝ} {z : ℂ} {R x : ℝ} {o : Opening}
    (ho : o = before w v p.ρ z R x) (hv : o.valid) (hu : o.unforced) : o.calibration p.q p.b p.C = 0 := by
  obtain ⟨U, X, hX, h⟩ := N24_1Fin.reciprocal_form (a := o.a) (by rw [ho]) hv.1.1
  exact N24_1Fin.calibration_zero hp hv hu hX h

/-- The clauses for the turned opening. -/
theorem go_turn {p : Seed} (hp : p.good) {U : Window} {z : ℂ} {γ : Ray} {s ε R : ℝ} {β : ℝ → Radial} {w v : ℝ}
    {z₀ : ℂ} {x : ℝ} {F : ℂ → ℂ} {a a' : Fld (hCap (2 * R))}
    (ha : (before w v p.ρ z₀ R x).valid → (∀ w ∈ halfDisk (2*R), F w + z ∈ points U) → a' = a) :
    Go p U z γ s ε R β (after w v p.ρ z₀ R x) F a' ↔ Go p U z γ s ε R β (before w v p.ρ z₀ R x) F a := by
  have ht : (after w v p.ρ z₀ R x).time = (before w v p.ρ z₀ R x).time := by
    funext r; unfold Opening.time; rw [inv_turn]
  have hc : (after w v p.ρ z₀ R x).cut = (before w v p.ρ z₀ R x).cut := by
    funext r; unfold Opening.cut; rw [inv_turn, ht]
  unfold Go
  rw [valid_turn, unforced_turn, word_turn, ht, hc]
  constructor
  · rintro ⟨h1, h2, -, h4, h5⟩
    rw [ha h1 fun w hw => (h4 w hw).1] at h5
    exact ⟨h1, h2, calibration_op hp rfl h1 h2, h4, h5⟩
  · rintro ⟨h1, h2, -, h4, h5⟩
    rw [← ha h1 fun w hw => (h4 w hw).1] at h5
    exact ⟨h1, h2, calibration_op hp rfl ((valid_turn ..).2 h1) ((unforced_turn ..).2 h2), h4, h5⟩

/-- The field in the cap does not change. -/
theorem capField_turn {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) {U : Window}
    {z : ℂ} (θ : ℝ) (h : Fld U) {w v : ℝ} {z₀ : ℂ} {R x : ℝ} (hv : (before w v p.ρ z₀ R x).valid)
    (hU : ∀ u ∈ halfDisk (2*R), localCoord (e.inv s) ((before w v p.ρ z₀ R x).f u) + z ∈ points U) :
    pullAdd (hCap (2*R)) (fun u => localCoord (e.inv s) ((after w v p.ρ z₀ R x).f u) + z)
      (fun u => θ*p.σ + (after w v p.ρ z₀ R x).correction p.q p.b u -
        e.chartTerm p s (localCoord (e.inv s) ((after w v p.ρ z₀ R x).f u))) (shift h p.r) =
    pullAdd (hCap (2*R)) (fun u => localCoord (e.inv s) ((before w v p.ρ z₀ R x).f u) + z)
      (fun u => θ*p.σ + (before w v p.ρ z₀ R x).correction p.q p.b u -
        e.chartTerm p s (localCoord (e.inv s) ((before w v p.ρ z₀ R x).f u))) h := by
  have hR : 0 < R := hv.2.1
  have hz : 8 * R < z₀.im := hv.2.2.1
  obtain ⟨hd, hi, hm⟩ := opening_chart w v p.ρ z₀ R x hR hz
  rw [points_punctured] at hm
  have hsub : points (hCap (2 * R)) ⊆ Metric.ball (0 : ℂ) (3 * R) := fun u hu => by
    have := (mem_of_points_hCap hu).2
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hF := N21_3.isConformalBijection_chart hf
  have hmaps : MapsTo (localCoord (e.inv s)) (N21_3.puncDisc : Set ℂ) (e.exterior s) := by
    rw [← N21_3.exterior_eq hf]
    exact fun w hw => ⟨w, hw, rfl⟩
  have hg : ContinuousOn (fun u => θ*p.σ + (before w v p.ρ z₀ R x).correction p.q p.b u -
      e.chartTerm p s (localCoord (e.inv s) ((before w v p.ρ z₀ R x).f u))) (points (hCap (2 * R))) :=
    (continuousOn_const.add ((continuousOn_correction w v p.ρ z₀ R x hR hz p.q p.b).mono hsub)).sub
      ((continuousOn_chartTerm hf p).comp (hF.1.continuousOn.comp hd.continuousOn hm) fun u hu => hmaps (hm hu))
  rw [f_turn]
  have h1 := pullAdd_shift (f := fun u => localCoord (e.inv s) ((before w v p.ρ z₀ R x).f u) + z)
    (g' := fun u => θ*p.σ + (after w v p.ρ z₀ R x).correction p.q p.b u -
      e.chartTerm p s (localCoord (e.inv s) ((before w v p.ρ z₀ R x).f u)))
    ((hF.1.comp hd hm).add_const z) (fun u hu u' hu' huu => hi hu hu' (hF.2.injOn (hm hu) (hm hu') (add_right_cancel huu)))
    (fun u hu => hU u (interior_subset hu)) hg p.r p.r (fun u hu => by
      show θ*p.σ + (after w v p.ρ z₀ R x).correction p.q p.b u - _ = _
      rw [correction_turn w v p.ρ z₀ R x p.q p.b hR (logsExist w v p.ρ z₀ R x hR hz) (hsub hu), ← r_eq p]
      ring) h
  rw [h1, sub_self, N25_2Pin.shift_zero]

/-- **One turn.** -/
theorem starts_turn_one {p : Seed} (hp : p.good) {U : Window} {z : ℂ} {θ : ℝ} {γ : Ray} {h : Fld U} {s : ℝ}
    (hf : reciprocalDisk ((Ray.atClock (around U z) γ s).trace s) s ((Ray.atClock (around U z) γ s).inv s)) :
    Starts p U z θ (γ.addIndex 1) (shift h p.r) s ↔ Starts p U z θ γ h s := by
  rw [starts_iff, starts_iff]
  refine forall₂_congr fun ε _ => eventually_congr (Eventually.of_forall fun j => ?_)
  set R : ℝ := (1/2 : ℝ)^j
  set e := Ray.atClock (around U z) γ s with he
  obtain ⟨w, v, z₀, x, h1, h2⟩ := tipChart_turn e p s R
  have hβ : (fun t => (Ray.atClock (around U z) (γ.addIndex 1) t).inward s) =
      fun t => (Ray.atClock (around U z) γ t).inward s := funext fun t =>
    N26_1Fin.inward_addIndex (Ray.atClock (around U z) γ t) 1 s
  have hmap : e.capMap p s R = localCoord (e.inv s) ∘ (before w v p.ρ z₀ R x).f := by
    unfold PlaneRay.capMap; rw [h1]
  have hmap' : (e.addIndex 1).capMap p s R = localCoord (e.inv s) ∘ (before w v p.ρ z₀ R x).f := by
    unfold PlaneRay.capMap; rw [h2, f_turn]; rfl
  show Go p U z γ s ε R (fun t => (Ray.atClock (around U z) (γ.addIndex 1) t).inward s)
      ((e.addIndex 1).tipChart p s R) ((e.addIndex 1).capMap p s R)
      ((e.addIndex 1).capField p s R z θ (shift h p.r)) ↔ _
  rw [hβ, hmap', hmap, h1, h2]
  refine go_turn hp fun hv hU => ?_
  have h3 := capField_turn hf p θ h hv hU
  unfold PlaneRay.capField PlaneRay.capMap
  rw [h1, h2]
  exact h3

theorem addIndex_add (γ : Ray) (i j : ℤ) : (γ.addIndex i).addIndex j = γ.addIndex (i + j) :=
  funext fun n => N25_1Fin.addIndex_addIndex (γ n) i j

/-- **`StartsTurnR`.** -/
theorem starts_turn {p : Seed} (hp : p.good) {U : Window} {z : ℂ} {θ : ℝ} {γ : Ray} {h : Fld U} {s : ℝ}
    (hf : reciprocalDisk ((Ray.atClock (around U z) γ s).trace s) s ((Ray.atClock (around U z) γ s).inv s)) (N : ℤ) :
    Starts p U z θ (γ.addIndex N) (shift h (N * p.r)) s ↔ Starts p U z θ γ h s := by
  have key : ∀ i : ℤ, Starts p U z θ (γ.addIndex (i + 1)) (shift h ((i + 1 : ℤ) * p.r)) s ↔
      Starts p U z θ (γ.addIndex i) (shift h (i * p.r)) s := fun i => by
    have h1 := starts_turn_one (θ := θ) (γ := γ.addIndex i) (h := shift h (i * p.r)) hp hf
    rw [addIndex_add, N25_2Pin.shift_shift] at h1
    rw [← h1]; push_cast; rw [add_mul, one_mul]
  induction N using Int.induction_on with
  | zero =>
    have h0 : γ.addIndex 0 = γ := funext fun n => addIndex_zero' (γ n)
    rw [h0, Int.cast_zero, zero_mul, N25_2Pin.shift_zero]
  | succ i ih => exact (key i).trans ih
  | pred i ih =>
    have h1 := key (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1
    exact h1.symm.trans ih

theorem startsTurnR (p : Seed) : StartsTurnR p := fun hp _ _ _ _ _ _ N hf h => (starts_turn hp hf N).2 h

/-! ### Regular rays -/

/-- The trace of a regular ray at a live time has its exterior map. -/
theorem disk_of_rg {p : Seed} {V : Window} {γ : Ray} (h : Rg p V γ) {s : ℝ} (hs : Ray.live V γ s) :
    reciprocalDisk ((Ray.atClock V γ s).trace s) s ((Ray.atClock V γ s).inv s) := by
  set n := sInf {n | s ≤ Ray.endTime V γ n}
  have hn : s ≤ Ray.endTime V γ n := N30_1SelectedCut.selected_level_live hs
  have h1 := (((h.adm n).2.1.1.2.2.2 s hn).2.1).1
  have h2 := SamePast.absolute (γ n) s
  rw [h2.trace le_rfl, h2.inv le_rfl] at h1
  exact h1

variable {n m : ℕ} {Ω : Type} {d : Survey n} {r : SurveyRun d m Ω} {x : Ω}

/-- **The clause `outgoing` from the continuation of one ray**, for a regular sample. -/
theorem outgoing_of_reg (hp : d.p.good) (H : Reg r x) {i : Fin n} {s : ℝ}
    (hs : r.precontact x i s) (h : Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) s) : r.outgoing x i s := by
  obtain ⟨hl, ha, hpre⟩ := hs
  have h' := (starts_turn hp (disk_of_rg (H.rg i) hl) (-r.origin x)).2 h
  rw [← field_shift] at h'
  set V := around d.b.U (d.z i) with hV
  set e := Ray.atClock V ((r.γ x i).addIndex (-r.origin x)) s with he
  have hout : e.η s + d.z i ∉ r.others x i := hpre s le_rfl ha
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (H.closed_others i).isOpen_compl _ hout
  have hfar : ∀ w, ‖w - e.η s‖ < ε → w + d.z i ∉ r.others x i := fun w hw => by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
    exact hw
  unfold SurveyRun.outgoing
  filter_upwards [h' ε hε] with j hj
  obtain ⟨h1, h2, h3, h4, t, ht, h5, h6, h7⟩ := hj
  refine ⟨h1, h2, h3, fun w hw => ?_, t, ht, ⟨h5, ?_, ?_⟩, h7⟩
  · obtain ⟨h8, h9, h10⟩ := h4 w hw
    rw [H.points_complement]
    refine ⟨h8, fun h11 => ?_⟩
    obtain ⟨u, h11⟩ := mem_iUnion.1 h11
    by_cases hu : (r.s x u).label = i
    · obtain ⟨y, hy, hyw⟩ := own_sub H hl ha hu h11
      exact h9 ((add_right_cancel hyw : y = _) ▸ hy)
    · exact hfar _ h10 (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hu, h11⟩⟩)
  · intro u hu
    exact (ha u hu).imp id fun ⟨t', h8, h9⟩ => ⟨t', h8.trans ht.le, h9⟩
  · intro v hv hav
    rcases le_total v s with h8 | h8
    · exact hpre v h8 hav
    · exact hfar _ (h6 v ⟨h8, hv⟩)

end IGBlueprint.Lib.N30_4Fin
