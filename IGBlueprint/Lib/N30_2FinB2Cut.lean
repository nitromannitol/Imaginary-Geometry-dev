import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N27_1Q1Hist
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N25_1FinReplay
import IGBlueprint.Lib.N26_3FinStop

/-!
# Node 30.2, step B2: one request in the plane is adapted

`report_cut`: in the plane the report of one cut ray is its cut, with the history of the ray there; the
flag is the only trace of the disclosure. `stp_stop`: the time of the request is a stop. `adapted`: the
schedule of the request is adapted.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2FinB2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N27_1Q1 (Frz hist meas_hist history_eq)

variable {n : ℕ} {W : Window} {p : Seed}

theorem stp_le (o : Option ℝ) (W : Window) (e : PlaneRay) : stp o W e ≤ e.exitTime W := by
  cases o with
  | none => exact le_rfl
  | some q => exact min_le_right _ _

/-- **The report of one cut ray in the plane.** -/
theorem report_cut (z : Fin n → ℂ) (g : Fin n → Ray) (i : Fin n) (t : ℝ) (d : Disclosure) :
    Request.report ⊤ z g [⟨i, .cut t, true⟩] d =
      [(i, .cut t, (⟨i, .cut t, true⟩ : Request n).shows d, Ray.history ⊤ (g i) t)] := by
  have h1 : Request.origin ⊤ z g [⟨i, .cut t, true⟩] = (⟨i, .cut t, true⟩ : Request n).index ⊤ z g := by
    unfold Request.origin
    rw [ite_eq_left rfl]
    rfl
  have h2 : (⟨i, .cut t, true⟩ : Request n).index ⊤ z g = (g i 0).index (min t (Ray.endTime ⊤ (g i) 0)) := by
    show (g i 0).index (min t (Ray.endTime (around ⊤ (z i)) (g i) 0)) = _
    rw [N25_1Fin.around_top rfl]
  unfold Request.report
  simp only [h1, h2, ite_self, List.map_cons, List.map_nil]
  refine congrArg (fun v => [(i, RayCut.cut t, _, v)]) ?_
  rw [ite_eq_right (fun h => nomatch h)]
  unfold Ray.history
  simp only [ite_true]
  rfl

theorem frz_of {V : Window} {g : Ray} (h : Rg p V g) : Frz V g := ⟨fun i => (h.adm i).good, (h.adm 0).fixed⟩

/-- The past at `t` is the same for the ray and for its history at `t`. -/
theorem past_history (V : Window) (g : Ray) (t : ℝ) (k : ℕ) : (Ray.history V g t k).past t = (g k).past t := by
  funext s
  unfold Ray.history
  show (cis ((g k).U (min t (min s t)) + ((-_ : ℤ) : ℝ) * fullTurn), (g k).X (min t (min s t)),
    (g k).η (min t (min s t))) = _
  rw [N26_1Fin.cis_add_turns, min_eq_right (min_le_right s t)]
  rfl

/-- **The time of one request is a stop.** -/
theorem stp_stop {Q : Measure PlaneRay} (h0 : (0 : ℂ) ∈ points W) (hQ : ∀ᵐ a ∂Q, a ∈ Starts ∧ Leaves W a)
    (o : Option ℝ) : RecordStop Q PlaneRay.past (stp o W) := by
  have h := N26_3Fin.recordStop_exit h0 hQ
  cases o with
  | none => exact h
  | some q =>
    refine ⟨aemeasurable_const.min h.1, fun t => ?_⟩
    by_cases hq : q ≤ t
    · have e : {e : PlaneRay | stp (some q) W e ≤ t} = univ :=
        eq_univ_of_forall fun e => (min_le_left _ _).trans hq
      rw [e]
      exact known_iff.2 ⟨univ, MeasurableSet.univ, ae_of_all _ fun _ => Iff.rfl⟩
    · have e : {e : PlaneRay | stp (some q) W e ≤ t} = {e | e.exitTime W ≤ t} := by
        ext e
        show min q _ ≤ t ↔ _ ≤ t
        rw [min_le_iff]
        exact or_iff_right hq
      rw [e]
      exact h.2 t

/-- A stage of a sampled ray leaves a smaller window. -/
theorem leaves_level {V : Window} {g : Ray} (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) {k : ℕ}
    (hk : points W ⊆ points (exhauster V k)) : g k ∈ Starts ∧ Leaves W (g k) :=
  ⟨N26_3Fin.starts_of_adm (h.adm k), (h.adm k).leaves_sub h0 hk⟩

theorem stp_live {V : Window} {g : Ray} (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) {k : ℕ}
    (hk : points W ⊆ points (exhauster V k)) (o : Option ℝ) : stp o W (g k) ≤ Ray.endTime V g k := by
  refine (stp_le o W _).trans (exitTime_le h0 (h.adm k).tendsto fun hh => ?_)
  exact (h.adm k).leaves.1 (hk hh)

section Adapted

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Ray} {k : ℕ}

/-- The history at a random time is measurable. -/
theorem aem_history (hX : AEMeasurable X P) (hr : ∀ᵐ x ∂P, Rg p ⊤ (X x)) {T : Ω → ℝ} (hT : AEMeasurable T P) :
    AEMeasurable (fun x => Ray.history ⊤ (X x) (T x)) P := by
  refine ((meas_hist ⊤).comp_aemeasurable (hT.prodMk hX)).congr ?_
  filter_upwards [hr] with x hx
  exact (history_eq (frz_of hx) (T x)).symm

theorem level_stop (hX : AEMeasurable X P) (hr : ∀ᵐ x ∂P, Rg p ⊤ (X x)) (h0 : (0 : ℂ) ∈ points W)
    (hk : points W ⊆ points (exhauster ⊤ k)) (o : Option ℝ) :
    RecordStop (P.map fun x => X x k) PlaneRay.past (stp o W) := by
  have hXk : AEMeasurable (fun x => X x k) P := (measurable_pi_apply k).comp_aemeasurable hX
  refine stp_stop h0 ?_ o
  have h1 : ∀ᵐ x ∂P, X x k ∈ {e | e ∈ Good ∧ (e ∈ Starts ∧ Leaves W e)} :=
    hr.mono fun x hx => ⟨(hx.adm k).good, leaves_level hx h0 hk⟩
  have h2 : MeasurableSet {e : PlaneRay | e ∈ Starts ∧ Leaves W e} := by
    have h3 := N25_1Fin.On.leaves (X := PlaneRay) (D := Starts) measurableSet_starts (R := id)
      (N25_1Fin.On.of measurable_id) (fun e he => he.1) (fun e he => Starts.tendsto he) h0
    exact h3
  exact (ae_map_iff hXk h2).2 (h1.mono fun x hx => hx.2)

theorem aem_stp (hX : AEMeasurable X P) (hr : ∀ᵐ x ∂P, Rg p ⊤ (X x)) (h0 : (0 : ℂ) ∈ points W)
    (hk : points W ⊆ points (exhauster ⊤ k)) (o : Option ℝ) : AEMeasurable (fun x => stp o W (X x k)) P :=
  (level_stop hX hr h0 hk o).1.comp_aemeasurable ((measurable_pi_apply k).comp_aemeasurable hX)

/-- **The schedule of one request is adapted.** -/
theorem adapted {z : Fin n → ℂ} {γ : Ω → Fin n → Ray} (i : Fin n) (hX : AEMeasurable (fun x => γ x i) P)
    (hr : ∀ᵐ x ∂P, Rg p ⊤ (γ x i)) (h0 : (0 : ℂ) ∈ points W) (hk : points W ⊆ points (exhauster ⊤ k))
    (o : Option ℝ) : Schedule.adapted ⊤ z P γ (fun x => oneCut i o W k (γ x)) .all := by
  have hT := aem_stp hX hr h0 hk o
  refine ⟨aemeasurable_pi_iff.2 fun j => ?_, fun j => ?_⟩
  · obtain ⟨t, ht, h1⟩ := hT
    refine ⟨fun x => ⟨i, .cut (t x), true⟩, ?_, h1.mono fun x hx => ?_⟩
    · refine measurable_comap_iff.2 ?_
      exact measurable_const.prodMk ((N25_1Fin.measurable_cutOf.comp ht).prodMk measurable_const)
    · show Request.mk i (.cut (stp o W (γ x i k))) true = Request.mk i (.cut (t x)) true
      rw [show stp o W (γ x i k) = t x from hx]
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hent : ∀ {τ : Ω → ℝ}, AEMeasurable τ P → AEMeasurable (fun x =>
      Request.report ⊤ z (γ x) [⟨i, .cut (τ x), true⟩] .all) P := fun {τ} hτ => by
    have h1 : (fun x => Request.report ⊤ z (γ x) [⟨i, .cut (τ x), true⟩] .all) =
        fun x => [] ++ [((i, .cut (τ x), true, Ray.history ⊤ (γ x i) (τ x)) : N30_2Rec.Entry n)] :=
      funext fun x => report_cut z (γ x) i (τ x) .all
    rw [h1]
    have h2 : Measurable fun q : N30_2Rec.Entry n => ([] : List (N30_2Rec.Entry n)) ++ [q] :=
      N25_1Fin.measurable_append measurable_const measurable_id
    exact h2.comp_aemeasurable (aemeasurable_const.prodMk ((N25_1Fin.measurable_cutOf.comp_aemeasurable hτ).prodMk
      (aemeasurable_const.prodMk (aem_history hX hr hτ))))
  refine ⟨?_, ⟨aemeasurable_const, fun _ => (i, false), measurable_const, ae_of_all _ fun x => ?_⟩,
    ⟨hent hT, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun t => ?_⟩
  · filter_upwards [hr] with x hx
    refine ⟨k, ?_⟩
    rw [N25_1Fin.around_top rfl]
    exact stp_live hx h0 hk o
  · show (i, false) = (i, decide (RayCut.cut _ = RayCut.seed))
    simp
  · have : NeZero n := ⟨i.pos.ne'⟩
    obtain ⟨C, hC, h1⟩ := known_iff.1 ((level_stop hX hr h0 hk o).2 t)
    have h3 : Measurable fun L : Reports n => (N30_2Rec.entry L 0).2.2.2 k := (measurable_pi_apply k).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (N30_2Rec.measurable_entry _))))
    have h4 : Measurable fun a : PlaneRay => a.past t := measurable_pi_iff.2 fun s =>
      (continuous_cis'.measurable.comp (measurable_rayU _)).prodMk ((measurable_rayX _).prodMk (measurable_rayη _))
    refine known_iff.2 ⟨_, h3 (h4 hC), ?_⟩
    filter_upwards [ae_of_ae_map ((measurable_pi_apply k).comp_aemeasurable hX) h1] with x hx
    have h5 : N30_2Rec.entry (Request.report ⊤ z (γ x) [⟨i, .cut t, true⟩] .all) 0 =
        (i, .cut t, true, Ray.history ⊤ (γ x i) t) := by
      rw [report_cut]; rfl
    show stp o W (γ x i k) ≤ t ↔ (N30_2Rec.entry (Request.report ⊤ z (γ x) [⟨i, .cut t, true⟩] .all) 0).2.2.2 k ∈
      (fun a : PlaneRay => a.past t) ⁻¹' C
    rw [h5, mem_preimage, past_history]
    exact hx

end Adapted

end IGBlueprint.Lib.N30_2FinB2
