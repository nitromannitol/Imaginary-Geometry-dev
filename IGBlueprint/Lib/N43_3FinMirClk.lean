import IGBlueprint.Lib.N43_3FinMirMean
import IGBlueprint.Lib.N43_3FinMirFld
import IGBlueprint.Lib.N24_4Prescription
import IGBlueprint.Lib.RMkStop

/-!
# Node 43.3: the mirrored pair and its clocks

`tw`: the mirrored pair of a ray and a field. The record of the mirrored ray is a measurable function of the record of the ray, so
stopping rules and observed events are carried back and forth.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin.Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin

/-! ### Measurability of the reflected ray -/

theorem measurable_arg_cis : Measurable fracTurn := Complex.measurable_arg.comp N21_2.continuous_cis.measurable

theorem measurable_rv : Measurable rv := by
  have hO : Measurable fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    Measurable.of_comap_le le_rfl
  have hU := N20_0.measurable_planeU
  have hX := N20_0.measurable_planeX
  have hη := N20_0.measurable_planeη
  have hF1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hO)))
  have hF2 : Measurable fun a : PlaneRay => decide (Continuous a.X) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hO)))
  refine measurable_comap_iff.2 ?_
  have cU : ∀ a : PlaneRay, Continuous (rv a).U ↔ Continuous a.U := fun a => by
    constructor
    · intro hc
      have e : a.U = fun s => fracTurn (-a.U 0 - π) + a.U 0 - (rv a).U s := by
        funext s; show _ = _ - (_ - a.U s); ring
      rw [e]; exact continuous_const.sub hc
    · exact fun hc => continuous_const.sub hc
  have cX : ∀ a : PlaneRay, Continuous (rv a).X ↔ Continuous a.X := fun a => by
    constructor
    · intro hc
      have e : a.X = fun s => fullTurn - (rv a).X s := by
        funext s; show _ = _ - (_ - a.X s); ring
      rw [e]; exact continuous_const.sub hc
    · exact fun hc => continuous_const.sub hc
  have cη : ∀ a : PlaneRay, Continuous (rv a).η ↔ Continuous a.η := fun a => by
    constructor
    · intro hc
      have e : a.η = fun s => sigma ((rv a).η s) := funext fun s => (sigma_sigma _).symm
      rw [e]; exact sigma.continuous.comp hc
    · exact fun hc => sigma.continuous.comp hc
  have e : (fun a : PlaneRay => ((rv a).U, (rv a).X, (rv a).η, decide (Continuous (rv a).U ∧ Continuous (rv a).η),
      decide (Continuous (rv a).X))) = fun a : PlaneRay =>
      ((rv a).U, (rv a).X, (rv a).η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) := by
    funext a; simp only [cU, cX, cη]
  have key : Measurable fun a : PlaneRay =>
      ((rv a).U, (rv a).X, (rv a).η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ (hF1.prodMk hF2)))
    · refine Measurable.of_eval fun s => ?_
      show Measurable fun a : PlaneRay => fracTurn (-a.U 0 - π) + a.U 0 - a.U s
      have h0 : Measurable fun a : PlaneRay => a.U 0 := (measurable_pi_apply 0).comp hU
      exact ((measurable_arg_cis.comp (h0.neg.sub_const _)).add h0).sub ((measurable_pi_apply s).comp hU)
    · refine Measurable.of_eval fun s => ?_
      exact measurable_const.sub ((measurable_pi_apply s).comp hX)
    · refine Measurable.of_eval fun s => ?_
      exact sigma.continuous.measurable.comp ((measurable_pi_apply s).comp hη)
  rw [← e] at key
  exact key

/-! ### The record -/

def chPast (h : ℝ → ℂ × ℝ × ℂ) (s : ℝ) : ℂ × ℝ × ℂ := (sigma (h s).1, fullTurn - (h s).2.1, sigma (h s).2.2)

theorem measurable_chPast : Measurable chPast := by
  refine Measurable.of_eval fun s => ?_
  have h := measurable_pi_apply (X := fun _ : ℝ => ℂ × ℝ × ℂ) s
  exact (sigma.continuous.measurable.comp h.fst).prodMk
    ((measurable_const.sub h.snd.fst).prodMk (sigma.continuous.measurable.comp h.snd.snd))

theorem past_rv (e : PlaneRay) (s : ℝ) : (rv e).past s = chPast (e.past s) := by
  funext t
  show (cis ((rv e).U (min t s)), _) = _
  rw [rv_cis]; rfl

def vv (a : CircleWord) : ℝ := (a.data[0]?).elim 0 fun x => x.1

theorem measurable_vv : Measurable vv := (RMk.measurable_elim measurable_fst 0).comp (RMk.measurable_getElem 0)

/-- The word of the reflected ray. -/
def chWord (ρ : ℝ) (a : CircleWord) : CircleWord :=
  CircleWord.reciprocal (-fracTurn (a.w - π)) (-fracTurn (a.w - π) - (fullTurn - (a.w - vv a))) ρ

theorem measurable_chWord (ρ : ℝ) : Measurable (chWord ρ) := by
  have h1 : Measurable fun a : CircleWord => -fracTurn (a.w - π) :=
    (measurable_arg_cis.comp (RMk.measurable_cw.sub_const _)).neg
  exact (N21_3.measurable_reciprocal ρ).comp (h1.prodMk (h1.sub (measurable_const.sub (RMk.measurable_cw.sub measurable_vv))))

theorem cis_flip0 (u : ℝ) : cis (-u - π) = sigma (cis u) := by
  have := cis_flip u 0
  rwa [Int.cast_zero, mul_zero, add_zero] at this

theorem initial_rv (e : PlaneRay) (ρ s : ℝ) : (rv e).initial ρ s = chWord ρ (e.initial ρ s) := by
  have h1 : (rv e).w s = -fracTurn (e.w s - π) := by
    show -fracTurn ((rv e).U s) = _
    congr 1
    refine N24_5Scale.fracTurn_congr ?_
    rw [show e.w s - π = -(-e.w s) - π by ring, cis_flip0, rv_cis, show -e.w s = fracTurn (e.U s) from neg_neg _, N24_5Scale.cis_fracTurn]
  have h2 : (rv e).v s = -fracTurn (e.w s - π) - (fullTurn - (e.w s - e.v s)) := by
    show (rv e).w s - (fullTurn - e.X s) = _ - (fullTurn - (e.w s - (e.w s - e.X s)))
    rw [h1, sub_sub_cancel]
  show CircleWord.reciprocal ((rv e).w s) ((rv e).v s) ρ = _
  rw [h1, h2]; rfl

def chRec (ρ : ℝ) (q : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) := (q.1, chPast q.2.1, chWord ρ q.2.2)

theorem measurable_chRec (ρ : ℝ) : Measurable (chRec ρ) :=
  measurable_fst.prodMk ((measurable_chPast.comp measurable_snd.fst).prodMk ((measurable_chWord ρ).comp measurable_snd.snd))

theorem record_rv (e : PlaneRay) (ρ s : ℝ) : (rv e).record ρ s = chRec ρ (e.record ρ s) := by
  unfold PlaneRay.record chRec
  rw [past_rv, initial_rv]

/-! ### The mirrored pair -/

variable {p : Seed}

/-- The mirrored pair. -/
def tw (p : Seed) (x : PlanePair p) : PlanePair p := (rv x.1, flq mw_top p.r x.2)

theorem measurable_tw : Measurable (tw p) :=
  (measurable_rv.comp measurable_fst).prodMk ((measurable_flq _).comp measurable_snd)

theorem tw_tw {x : PlanePair p} (h : x.1.normalized) : tw p (tw p x) = x := Prod.ext (rv_rv h) (flq_flq mw_top x.2)

variable {J : Measure (PlanePair p)}

theorem tw_mp (J : Measure (PlanePair p)) : MeasurePreserving (tw p) J (J.map (tw p)) := ⟨measurable_tw, rfl⟩

theorem tw_back (h : ∀ᵐ x ∂J, x.1.normalized) : MeasurePreserving (tw p) (J.map (tw p)) J := by
  refine ⟨measurable_tw, ?_⟩
  rw [Measure.map_map measurable_tw measurable_tw]
  have hi : tw p ∘ tw p =ᵐ[J] id := h.mono fun x hx => tw_tw hx
  rw [Measure.map_congr hi, Measure.map_id]

theorem tw_undo (J : Measure (PlanePair p)) : ∀ᵐ y ∂J.map (tw p), tw p (tw p y) = y := by
  have hn : ∀ᵐ y ∂J.map (tw p), y.1.normalized :=
    (ae_map_iff measurable_tw.aemeasurable (measurable_fst N24_4.measurableSet_normalized)).2
      (Eventually.of_forall fun x => rv_normalized x.1)
  exact hn.mono fun y hy => tw_tw hy

theorem fst_tw (J : Measure (PlanePair p)) : MeasurePreserving rv (J.map Prod.fst) ((J.map (tw p)).map Prod.fst) := by
  refine ⟨measurable_rv, ?_⟩
  rw [Measure.map_map measurable_rv measurable_fst, Measure.map_map measurable_fst measurable_tw]
  rfl

theorem stop_tw {τ : PlaneRay → ℝ} (hτ : RecordStop ((J.map (tw p)).map Prod.fst) PlaneRay.past τ) :
    RecordStop (J.map Prod.fst) PlaneRay.past fun e => τ (rv e) := by
  refine ⟨hτ.1.comp_quasiMeasurePreserving (fst_tw J).quasiMeasurePreserving, fun t => ?_⟩
  exact N24_4.pull_known (fst_tw J) (fun e => e.past t) (fun e => e.past t) chPast measurable_chPast
    (.of_forall fun e => past_rv e t) (hτ.2 t)

theorem records_tw (hJ : ∀ᵐ x ∂J, x.1.normalized) (τ : PlaneRay → ℝ) :
    let F := fun x : PlanePair p => x.1.record p.ρ (τ (rv x.1))
    let G := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
    let Q := J.map (tw p)
    Measurable[readSigma J F, readSigma Q G] (tw p) ∧ Measurable[readSigma Q G, readSigma J F] (tw p) := by
  intro F G Q
  refine ⟨N24_4.read_change (tw_mp J) F G (chRec p.ρ) (measurable_chRec _) (.of_forall fun x => record_rv x.1 _ _),
    N24_4.read_change (tw_back hJ) G F (chRec p.ρ) (measurable_chRec _) ?_⟩
  filter_upwards [tw_undo J] with y hy
  have he : rv (rv y.1) = y.1 := congrArg Prod.fst hy
  show (rv y.1).record p.ρ (τ (rv (rv y.1))) = chRec p.ρ (y.1.record p.ρ (τ y.1))
  rw [he, record_rv]

end IGBlueprint.Lib.N43_3Fin.Mir
