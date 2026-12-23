import IGBlueprint.Arrivals
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N22_1FinLift
import IGBlueprint.Lib.N25_1FinSeq

/-!
# Node 27.1, piece Q1: the history at an earlier time is read from the history at a later time

`hist`: the history as a jointly measurable function of the time and the sampled ray (`history_eq`);
`hist_hist`: reading at `t ≤ q` the history at `q` gives the history at `t`, also in the plane, where the
integer removed depends on the time. `recovered_at`: what is recovered from the marked record of a stop `T` is, on
`{T ≤ q}`, recovered from the history at the constant time `q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (Good measurableSet_good measurable_rayU measurable_rayX measurable_rayη
  measurable_planeRay_of good_absolute turn turn_spec turn_eq_iff measurable_turn measurable_addIndexP
  absolute_absolute addIndex_absolute)
open IGBlueprint.Lib.N25_1Fin (Rg)

/-! ### The past at a time which varies -/

/-- Times with a ray with continuous coordinates. -/
def GoodT : Set (ℝ × PlaneRay) := {r | r.2 ∈ Good}

theorem meas_goodT : MeasurableSet GoodT := measurable_snd measurableSet_good

open Classical in
theorem meas_ite {α : Type} [MeasurableSpace α] {f : ℝ × PlaneRay → α} (d : α)
    (h : Measurable fun r : GoodT => f r.1) : Measurable fun r => if r ∈ GoodT then f r else d :=
  Measurable.dite (s := GoodT) (f := fun r : GoodT => f r.1) (g := fun _ => d) h measurable_const meas_goodT

theorem meas_at {β : Type} [TopologicalSpace β] [MeasurableSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {u : PlaneRay → ℝ → β}
    (hc : ∀ e ∈ Good, Continuous (u e)) (hm : ∀ t, Measurable fun e : PlaneRay => u e t)
    {τ : GoodT → ℝ} (hτ : Measurable τ) : Measurable fun r : GoodT => u r.1.2 (τ r) := by
  have hj : Measurable (Function.uncurry fun (t : ℝ) (r : GoodT) => u r.1.2 t) :=
    measurable_uncurry_of_continuous_of_measurable (fun r => hc r.1.2 r.2)
      (fun t => (hm t).comp (measurable_snd.comp measurable_subtype_coe))
  exact hj.comp (hτ.prodMk measurable_id)

open Classical in
/-- The past of a ray up to a time. -/
def absT (r : ℝ × PlaneRay) : PlaneRay := if r ∈ GoodT then r.2.absolute r.1 else default

theorem absT_eq {t : ℝ} {e : PlaneRay} (h : e ∈ Good) : absT (t, e) = e.absolute t := ite_eq_left h

open Classical in
theorem meas_absT : Measurable absT := by
  have hT : ∀ t, Measurable fun r : GoodT => min r.1.1 t := fun t =>
    (measurable_fst.comp measurable_subtype_coe).min measurable_const
  refine meas_ite default (measurable_planeRay_of (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ ?_)
  · exact meas_at (u := fun e => e.U) (fun e he => he.1) measurable_rayU (hT t)
  · exact meas_at (u := fun e => e.X) (fun e he => he.2.2) measurable_rayX (hT t)
  · exact meas_at (u := fun e => e.η) (fun e he => he.2.1) measurable_rayη (hT t)
  · have : (fun r : GoodT => decide (Continuous (r.1.2.absolute r.1.1).U ∧
        Continuous (r.1.2.absolute r.1.1).η)) = fun _ => true :=
      funext fun r => decide_eq_true ⟨(good_absolute r.2 _).1, (good_absolute r.2 _).2.1⟩
    rw [this]; exact measurable_const
  · have : (fun r : GoodT => decide (Continuous (r.1.2.absolute r.1.1).X)) = fun _ => true :=
      funext fun r => decide_eq_true (good_absolute r.2 _).2.2
    rw [this]; exact measurable_const

open Classical in
/-- The angle at a time. -/
def angT (r : ℝ × PlaneRay) : ℝ := if r ∈ GoodT then r.2.U r.1 else 0

theorem angT_eq {t : ℝ} {e : PlaneRay} (h : e ∈ Good) : angT (t, e) = e.U t := ite_eq_left h

theorem meas_angT : Measurable angT :=
  meas_ite 0 (meas_at (u := fun e => e.U) (fun _ he => he.1) measurable_rayU
    (measurable_fst.comp measurable_subtype_coe))

/-! ### The history -/

open Classical in
/-- The integer removed at a time. -/
def nrm (V : Window) (q : ℝ × Ray) : ℤ := if V = ⊤ then turn (angT (q.1, q.2 0)) else 0

/-- The history as a function of the time and the ray. -/
def hist (V : Window) (q : ℝ × Ray) : Ray := fun i => (absT (q.1, q.2 i)).addIndex (-nrm V q)

theorem meas_nrm (V : Window) : Measurable (nrm V) := by
  unfold nrm
  split_ifs
  · exact measurable_turn.comp (meas_angT.comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
  · exact measurable_const

theorem meas_hist (V : Window) : Measurable (hist V) := by
  refine measurable_pi_iff.2 fun i => measurable_addIndexP.comp (Measurable.prodMk ?_ ?_)
  · exact (measurable_of_countable fun n : ℤ => -n).comp (meas_nrm V)
  · exact meas_absT.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- What is used of a sampled ray for its record. -/
structure Frz (V : Window) (g : Ray) : Prop where
  good : ∀ i, g i ∈ Good
  fix : (g 0).absolute (Ray.endTime V g 0) = g 0

theorem history_eq {V : Window} {g : Ray} (h : Frz V g) (t : ℝ) : Ray.history V g t = hist V (t, g) := by
  have e1 : (g 0).U (min t (Ray.endTime V g 0)) = (g 0).U t := by
    have := congrFun (congrArg PlaneRay.U h.fix) t
    rw [min_comm]
    exact this
  funext i
  unfold Ray.history hist nrm
  simp only [absT_eq (h.good i), angT_eq (h.good 0)]
  by_cases hV : V = ⊤
  · simp only [hV, ite_true]
    rw [← hV]
    unfold PlaneRay.index
    rw [e1]
    rfl
  · simp only [hV, ite_false]

theorem good_addIndex {e : PlaneRay} (h : e ∈ Good) (n : ℤ) : e.addIndex n ∈ Good :=
  ⟨h.1.add continuous_const, h.2.1, h.2.2⟩

theorem turn_add (u : ℝ) (n : ℤ) : turn (u + n * fullTurn) = turn u + n := by
  rw [turn_eq_iff]
  have h1 : fracTurn (u + n * fullTurn) = fracTurn u := by
    unfold fracTurn
    congr 1
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by unfold fullTurn; push_cast; ring⟩
  rw [h1]
  have h2 := turn_spec u
  push_cast
  linarith

/-- **An earlier history is read from a later one.** -/
theorem hist_hist {V : Window} {g : Ray} (h : ∀ i, g i ∈ Good) {t q : ℝ} (ht : t ≤ q) :
    hist V (t, hist V (q, g)) = hist V (t, g) := by
  have h1 : ∀ i, hist V (q, g) i = ((g i).absolute q).addIndex (-nrm V (q, g)) := fun i => by
    show (absT (q, g i)).addIndex _ = _
    rw [absT_eq (h i)]
  have h2 : ∀ i, hist V (q, g) i ∈ Good := fun i => by
    rw [h1]; exact good_addIndex (good_absolute (h i) _) _
  have h3 : nrm V (t, hist V (q, g)) = nrm V (t, g) + -nrm V (q, g) := by
    by_cases hV : V = ⊤
    · have e1 : nrm V (t, hist V (q, g)) = turn ((hist V (q, g) 0).U t) := by
        rw [← angT_eq (h2 0)]; exact ite_eq_left hV
      have e2 : nrm V (t, g) = turn ((g 0).U t) := by
        rw [← angT_eq (h 0)]; exact ite_eq_left hV
      rw [e1, e2, h1, ← turn_add]
      congr 1
      show (g 0).U (min q t) + _ = _
      rw [min_eq_right ht]
    · have e : ∀ y, nrm V y = 0 := fun y => ite_eq_right hV
      rw [e, e, e]; rfl
  funext i
  show (absT (t, hist V (q, g) i)).addIndex (-nrm V (t, hist V (q, g))) = (absT (t, g i)).addIndex (-nrm V (t, g))
  rw [absT_eq (h2 i), absT_eq (h i), h1, h3, addIndex_absolute, absolute_absolute _ ht,
    N25_1Fin.addIndex_addIndex]
  congr 1; ring

/-! ### Reading the marked record of a stop at a constant time -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
theorem meas_Iic {m : MeasurableSpace Ω} {f : Ω → ℝ} (h : ∀ t, MeasurableSet[m] (f ⁻¹' Iic t)) :
    Measurable[m] f := measurable_of_Iic h

/-- On `{T ≤ q}` the marked record of a stop is read from the history at `q`. -/
theorem recovered_at {V : Window} {X : Ω → Ray} (hX : AEMeasurable X P) (hF : ∀ᵐ x ∂P, Frz V (X x))
    {T : Ω → ℝ} (hT : RecordStop P (fun x => Ray.history V (X x)) T) {Y : Type} [MeasurableSpace Y]
    {f : ℝ × Ray → Y} (hf : Measurable f) (q : ℝ) (d : Y) :
    ∃ r : Ω → Y, Recovers P (fun x => Ray.history V (X x) q) r ∧
      ∀ᵐ x ∂P, T x ≤ q → r x = f (Ray.markedRecord V X T x) := by
  classical
  set H : Ω → Ray := fun x => Ray.history V (X x) q with hHd
  have hHe : ∀ᵐ x ∂P, H x = hist V (q, X x) := hF.mono fun x hx => history_eq hx q
  have hH : AEMeasurable H P :=
    ((meas_hist V).comp_aemeasurable (aemeasurable_const.prodMk hX)).congr (hHe.mono fun x hx => hx.symm)
  have key : ∀ t ≤ q, ∃ D, MeasurableSet D ∧ ∀ᵐ x ∂P, T x ≤ t ↔ H x ∈ D := fun t ht => by
    obtain ⟨C, hC, h1⟩ := N22_1Fin.known_iff.1 (hT.2 t)
    refine ⟨(fun y => hist V (t, y)) ⁻¹' C, ((meas_hist V).comp measurable_prodMk_left) hC, ?_⟩
    filter_upwards [h1, hHe, hF] with x a b c
    rw [mem_preimage, b, hist_hist c.good ht, ← history_eq c t]
    exact a
  obtain ⟨T', hT', hTe⟩ := hT.1
  have hm : Measurable[readSigma P H] fun x => min (T' x) q := by
    refine meas_Iic fun t => ?_
    by_cases ht : q ≤ t
    · have : (fun x => min (T' x) q) ⁻¹' Iic t = univ :=
        eq_univ_of_forall fun x => (min_le_right _ _).trans ht
      rw [this]; exact @MeasurableSet.univ _ (readSigma P H)
    · obtain ⟨D, hD, h1⟩ := key t (not_le.1 ht).le
      refine N22_1Fin.mem_readSigma.2 ⟨(hT'.min measurable_const) measurableSet_Iic, D, hD, ?_⟩
      filter_upwards [h1, hTe] with x a b
      rw [← a, b]
      show min (T' x) q ≤ t ↔ _
      rw [min_le_iff]
      exact ⟨fun h => h.resolve_right ht, Or.inl⟩
  obtain ⟨τ, hτ, h1⟩ := N22_1Fin.known_factor (P := P) (F := H) (M := fun x => min (T' x) q) fun B hB => by
    obtain ⟨-, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 (hm hB)
    exact ⟨C, hC, h2⟩
  obtain ⟨D, hD, h2⟩ := key q le_rfl
  have hR : Measurable fun y : Ray => if y ∈ D then f (τ y, hist V (τ y, y)) else d :=
    Measurable.ite hD (hf.comp (hτ.prodMk ((meas_hist V).comp (hτ.prodMk measurable_id)))) measurable_const
  refine ⟨fun x => if H x ∈ D then f (τ (H x), hist V (τ (H x), H x)) else d,
    ⟨hH, _, hR, ae_of_all _ fun x => rfl⟩, ?_⟩
  filter_upwards [h1, h2, hTe, hHe, hF] with x a b c e g hx
  have h3 : τ (H x) = T x := by rw [← a, ← c]; exact min_eq_left hx
  show (if H x ∈ D then f (τ (H x), hist V (τ (H x), H x)) else d) = _
  rw [ite_eq_left (b.1 hx), h3, e, hist_hist g.good hx, ← history_eq g]
  rfl

end IGBlueprint.Lib.N27_1Q1
