import IGBlueprint.Lib.N47_2FinWalFix
import IGBlueprint.Lib.N62_6FinQETrc
import IGBlueprint.Lib.N62_6FinQEFrm
import IGBlueprint.Lib.N62_6FinRch
import IGBlueprint.Lib.RepJoint

/-!
# Node 62.6, east: the event of the lines from the genuine points

`EaEvt`: for every rational point `v'` behind the landing point, the line of the sampled field from the place of `v'` stays with the line from the corner after they
have met, and its image runs along the line of the field with constant data from `v'`. It is a Borel event for the pair of the two fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k φ l c₀ θ : ℝ} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Φ : Curve × ℂ → ℂ}

/-- The line from `ξ`, rooted at `0`, in a version which is measurable in `ξ` too. -/
def eaX (k φ l c₀ ξ : ℝ) (g : HField) : Curve := jointGraph ((k, (two l c₀).word k ξ φ), mvf k ξ φ g)

/-- What the event says about one line. -/
structure EaOk (Y X₀ L : Curve) (f : Sph → Sph) (r ξ : ℝ) : Prop where
  good : Good X₀
  off : realPt ξ ∉ Y.trace
  late : Late Y (X₀.map (translate (ξ:ℂ)))
  under : Under f r (X₀.map (translate (ξ:ℂ))) L

/-- The place of the rational point `v'`. -/
def eaXi (p : Side → Rec → ℝ) (t : ℚ → Rec → ℝ) (v' : ℚ) (r : Rec) : ℝ := t v' r - p .right r

/-- A positive number. -/
def eaPos (y : ℝ) : ℝ := if 0 < y then y else 1

theorem eaPos_pos (y : ℝ) : 0 < eaPos y := by unfold eaPos; split_ifs with h <;> [exact h; exact one_pos]
theorem eaPos_eq {y : ℝ} (h : 0 < y) : eaPos y = y := ite_eq_left h
theorem meas_eaPos : Measurable eaPos := Measurable.ite measurableSet_Ioi measurable_id measurable_const

/-- The place in the half-plane of a point near the corner. -/
def eaMap (Φ : Curve × ℂ → ℂ) (p : Side → Rec → ℝ) (r : Rec) : Sph → Sph := fun s => pt (Φ (r.1, value s + (p .right r : ℂ)))

/-- The records whose chart carries the half-disk of radius `R'` into the ball. -/
def eaM (Φ : Curve × ℂ → ℂ) (p : Side → Rec → ℝ) (R' m q : ℝ) : Set Rec :=
  {r | ∀ a b : ℚ, (0:ℝ) < b → ‖(⟨a, b⟩ : ℂ)‖ < R' → Φ (r.1, (⟨a, b⟩ : ℂ) + (p .right r : ℂ)) ∈ closedBall (m:ℂ) q}

/-- **The event.** `T` is the change of the field, `R'` the radius of the frame. -/
def EaEvt (k φ l c₀ R' m q : ℝ) (T : HField) (Φ : Curve × ℂ → ℂ) (ρ : HField → Rec) (p : Side → Rec → ℝ) (x : Rec → ℝ) (t : ℚ → Rec → ℝ) : Set (HField × HField) :=
  {w | ρ w.1 ∈ eaM Φ p R' m q → ∀ v' : ℚ, x (ρ w.1) < v' → 0 < eaXi p t v' (ρ w.1) → eaXi p t v' (ρ w.1) < R' →
    EaOk (chd (two l c₀) k 0 φ w.2) (eaX k φ l c₀ (eaPos (eaXi p t v' (ρ w.1))) w.2) ((two c₀ c₀).line k v' φ (w.1 + T)) (eaMap Φ p (ρ w.1)) (R'/2)
      (eaPos (eaXi p t v' (ρ w.1)))}

theorem meas_eaG (k φ : ℝ) {X : Type} [MeasurableSpace X] {ξ : X → ℝ} (hξ : Measurable ξ) {g : X → HField} (hg : Measurable g) :
    Measurable fun y => mvf k (ξ y) φ (g y) := by
  have h3 : Measurable ((fun q : ℝ × HField => crnF k (-φ) q.1 q.2) ∘ fun y => ((ξ y, g y) : ℝ × HField)) := (meas_crnF k (-φ)).comp (hξ.prodMk hg)
  have e : (fun y => mvf k (ξ y) φ (g y)) = (fun q : ℝ × HField => crnF k (-φ) q.1 q.2) ∘ fun y => ((ξ y, g y) : ℝ × HField) :=
    funext fun y => mvf_crnF k φ (ξ y) (g y)
  rw [e]
  exact h3

theorem meas_eaX (k φ l c₀ : ℝ) {X : Type} [MeasurableSpace X] {ξ : X → ℝ} (hξ : Measurable ξ) (h0 : ∀ y, 0 < ξ y) {g : X → HField} (hg : Measurable g) :
    Measurable fun y => eaX k φ l c₀ (ξ y) (g y) := by
  have h2 : Measurable fun y => (two l c₀).word k (ξ y) φ := meas_word l c₀ hξ h0
  have h3 : Measurable fun y => ((k, (two l c₀).word k (ξ y) φ), mvf k (ξ y) φ (g y)) := (measurable_const.prodMk h2).prodMk (meas_eaG k φ hξ hg)
  exact N47_2Fin.Wal.jointGraph_spec.1.comp h3

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem meas_under (hΦ : Measurable Φ) (r : ℝ) :
    MeasurableSet {z : (Curve × Curve) × (Curve × ℝ) | Under (fun s => pt (Φ (z.2.1, value s + (z.2.2 : ℂ)))) r z.1.1 z.1.2} := by
  have hrun : ∀ q : ℚ, Measurable fun z : (Curve × Curve) × (Curve × ℝ) => z.1.1.run (q:ℝ) := fun q =>
    (N1_1.measurable_run (q:ℝ)).comp (measurable_fst.comp measurable_fst)
  unfold Under
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  have h1 : MeasurableSet {z : (Curve × Curve) × (Curve × ℝ) | ∀ q' : ℚ, (q':ℝ) ∈ Icc (0:ℝ) q → z.1.1.run q' ∈ pt '' hdat 0 r} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun q' => MeasurableSet.iInter fun _ => hrun q' (hdat_compact 0 r).isClosed.measurableSet
  have h2 : Measurable fun z : (Curve × Curve) × (Curve × ℝ) => pt (Φ (z.2.1, value (z.1.1.run (q:ℝ)) + (z.2.2 : ℂ))) := by
    refine OnePoint.continuous_coe.measurable.comp (hΦ.comp ((measurable_fst.comp measurable_snd).prodMk (.add ?_ ?_)))
    · exact N1_1.measurable_value.comp (hrun q)
    · exact Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_snd)
  have h3 : MeasurableSet {z : (Curve × Curve) × (Curve × ℝ) | pt (Φ (z.2.1, value (z.1.1.run (q:ℝ)) + (z.2.2 : ℂ))) ∈ z.1.2.trace} :=
    N27_4Fin.measurableSet_mem_trace.preimage (h2.prodMk (measurable_snd.comp measurable_fst))
  refine (h1.compl.union h3).congr ?_
  ext z; simp only [mem_union, mem_compl_iff, mem_ofPred_eq]; tauto

theorem meas_eaM (hΦ : Measurable Φ) (hp : ∀ s, Measurable (p s)) (R' m q : ℝ) : MeasurableSet (eaM Φ p R' m q) := by
  unfold eaM
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact (hΦ.comp (measurable_fst.prodMk ((Complex.continuous_ofReal.measurable.comp (hp .right)).const_add _))) measurableSet_closedBall

theorem meas_eaOk (hΦ : Measurable Φ) (r : ℝ) {X : Type} [MeasurableSpace X] {Y X₀ L A : X → Curve} {ξ c : X → ℝ} (hY : Measurable Y) (hX : Measurable X₀)
    (hL : Measurable L) (hA : Measurable A) (hξ : Measurable ξ) (hc : Measurable c) :
    MeasurableSet {y | EaOk (Y y) (X₀ y) (L y) (fun s => pt (Φ (A y, value s + (c y : ℂ)))) r (ξ y)} := by
  have h1 : Measurable fun y => (X₀ y).map (translate (ξ y : ℂ)) :=
    N39_2Fin.measurable_map_tr.comp ((Complex.continuous_ofReal.measurable.comp hξ).prodMk hX)
  have h2 : Measurable fun y => realPt (ξ y) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp hξ
  have a1 : MeasurableSet {y | Good (X₀ y)} := hX N5_3Fin.measurableSet_goodCurve
  have a2 : MeasurableSet {y | realPt (ξ y) ∉ (Y y).trace} := (N27_4Fin.measurableSet_mem_trace.preimage (h2.prodMk hY)).compl
  have a3 : MeasurableSet {y | Late (Y y) ((X₀ y).map (translate (ξ y : ℂ)))} := meas_late.preimage (hY.prodMk h1)
  have a4 : MeasurableSet {y | Under (fun s => pt (Φ (A y, value s + (c y : ℂ)))) r ((X₀ y).map (translate (ξ y : ℂ))) (L y)} :=
    (meas_under hΦ r).preimage ((h1.prodMk hL).prodMk (hA.prodMk hc))
  refine (((a1.inter a2).inter a3).inter a4).congr ?_
  ext y; exact ⟨fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩⟩

/-- **The event is Borel.** -/
theorem meas_eaEvt (hk : flowing k) (hΦ : Measurable Φ) (hρ : Measurable ρ) (hp : ∀ s, Measurable (p s)) (hx : Measurable x) (ht : ∀ v, Measurable (t v))
    {T : HField} (hT : Measurable fun h : HField => h + T) (R' m q : ℝ) : MeasurableSet (EaEvt k φ l c₀ R' m q T Φ ρ p x t) := by
  have hr : Measurable fun w : HField × HField => ρ w.1 := hρ.comp measurable_fst
  have hξ : ∀ v', Measurable fun w : HField × HField => eaXi p t v' (ρ w.1) := fun v' => ((ht v').sub (hp .right)).comp hr
  unfold EaEvt
  refine (hr (meas_eaM hΦ hp R' m q)).imp ?_
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun v' => ?_
  have h1 : MeasurableSet {w : HField × HField | x (ρ w.1) < v'} := measurableSet_lt (hx.comp hr) measurable_const
  have h2 : MeasurableSet {w : HField × HField | 0 < eaXi p t v' (ρ w.1)} := measurableSet_lt measurable_const (hξ v')
  have h3 : MeasurableSet {w : HField × HField | eaXi p t v' (ρ w.1) < R'} := measurableSet_lt (hξ v') measurable_const
  have h4 := meas_eaOk hΦ (R'/2) (X := HField × HField) (Y := fun w => chd (two l c₀) k 0 φ w.2) (X₀ := fun w => eaX k φ l c₀ (eaPos (eaXi p t v' (ρ w.1))) w.2)
    (L := fun w => (two c₀ c₀).line k v' φ (w.1 + T)) (A := fun w => (ρ w.1).1) (ξ := fun w => eaPos (eaXi p t v' (ρ w.1))) (c := fun w => p .right (ρ w.1))
    ((meas_chd hk).comp measurable_snd) (meas_eaX k φ l c₀ (meas_eaPos.comp (hξ v')) (fun _ => eaPos_pos _) measurable_snd)
    ((N27_3Fin.measurable_line hk _ _ _).comp (hT.comp measurable_fst)) (measurable_fst.comp hr) (meas_eaPos.comp (hξ v')) ((hp .right).comp hr)
  refine (h1.imp (h2.imp (h3.imp h4))).congr ?_
  ext w; simp only [mem_ofPred_eq]; rfl

end Meas

end IGBlueprint.Lib.N62_6Fin
