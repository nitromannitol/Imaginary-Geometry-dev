import IGBlueprint.Lib.N50_2FinYCov
import IGBlueprint.Lib.N24_4Clocks
import IGBlueprint.Lib.N34_5FinAsmG

/-!
# Node 50.2, step `LowStep`: the records of a turned ray

`trn p α`: the ray and the regular field, both turned. `record_rot`: the record of the turned ray is a measurable function of the old one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib N21_3 N24_4 N24_5

variable {p : Seed} (hp : p.good) (α : ℝ)

/-- The ray and the regular field, turned by `α`. -/
def trn (p : Seed) (α : ℝ) (x : PlanePair p) : PlanePair p :=
  (rot α x.1, x.2.inChart ⊤ (fun z => cis (-α) * z) (fun _ => tc p α))

def cPast (α : ℝ) (h : ℝ → ℂ × ℝ × ℂ) (s : ℝ) : ℂ × ℝ × ℂ := (cis α * (h s).1, (h s).2.1, cis α * (h s).2.2)

theorem measurable_cPast (α : ℝ) : Measurable (cPast α) := by
  apply Measurable.of_eval
  intro s
  have h := measurable_pi_apply (X := fun _ : ℝ => ℂ × ℝ × ℂ) s
  exact (measurable_const.mul h.fst).prodMk (h.snd.fst.prodMk (measurable_const.mul h.snd.snd))

theorem past_rot (e : PlaneRay) (s : ℝ) : (rot α e).past s = cPast α (e.past s) := by
  funext t
  show (cis ((rot α e).U (min t s)), e.X (min t s), cis α * e.η (min t s)) = _
  rw [cis_rot]; rfl

/-- The first driver of the turned record. -/
def cW (α w : ℝ) : ℝ := -(cis α * cis (-w)).arg

theorem measurable_cW (α : ℝ) : Measurable (cW α) :=
  (Complex.measurable_arg.comp (measurable_const.mul (N21_2.continuous_cis.measurable.comp measurable_neg))).neg

def cRec (α ρ : ℝ) (q : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord :=
  (q.1, cPast α q.2.1, CircleWord.reciprocal (cW α q.2.2.w) (cW α q.2.2.w - (q.2.2.w - RMk.headV q.2.2)) ρ)

theorem measurable_cRec (α ρ : ℝ) : Measurable (cRec α ρ) := by
  have h1 : Measurable fun q : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => q.2.2 := measurable_snd.snd
  have hw := N34_5Fin.measurable_wordW.comp h1
  have hv := RMk.measurable_headV.comp h1
  have hc := (measurable_cW α).comp hw
  exact measurable_fst.prodMk (((measurable_cPast α).comp measurable_snd.fst).prodMk
    ((N20_0.measurable_reciprocalWord ρ).comp (hc.prodMk (hc.sub (hw.sub hv)))))

theorem record_rot (e : PlaneRay) (ρ s : ℝ) : (rot α e).record ρ s = cRec α ρ (e.record ρ s) := by
  have hw : (rot α e).w s = cW α (e.w s) := by
    show -(cis ((rot α e).U s)).arg = -(cis α * cis (- -(cis (e.U s)).arg)).arg
    rw [cis_rot, neg_neg, show cis (cis (e.U s)).arg = cis (e.U s) from N24_5Scale.cis_fracTurn _]
  have hx : e.w s - e.v s = (rot α e).X s := by show _ - (_ - e.X s) = e.X s; ring
  unfold PlaneRay.record cRec
  rw [past_rot]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show CircleWord.reciprocal ((rot α e).w s) ((rot α e).w s - (rot α e).X s) ρ = CircleWord.reciprocal (cW α (e.w s)) (cW α (e.w s) - (e.w s - e.v s)) ρ
  rw [hw, hx]

include hp

theorem trn_meas : Measurable (trn p α) :=
  ((measurable_rot α).comp measurable_fst).prodMk ((measurable_inChart_scale (N21_2.seed_r_pos hp) (cis_ne (-α)) (tc p α)).comp measurable_snd)

theorem trn_inv (x : PlanePair p) (hx : x.1.normalized) : trn p (-α) (trn p α x) = x := by
  refine Prod.ext (rot_undo hx α) ?_
  have h := inChart_scale_inv (N21_2.seed_r_pos hp) (cis_ne (-α)) (tc p α) x.2
  have e1 : (cis (-α))⁻¹ = cis (- -α) := inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact cis_mul_neg (-α))
  have e2 : tc p (-α) = -tc p α := by unfold tc; ring
  show (x.2.inChart ⊤ (fun z => cis (-α) * z) (fun _ => tc p α)).inChart ⊤ (fun z => cis (- -α) * z) (fun _ => tc p (-α)) = x.2
  rw [← e1, e2]; exact h

theorem trn_pres (J : Measure (PlanePair p)) : MeasurePreserving (trn p α) J (J.map (trn p α)) := ⟨trn_meas hp α, rfl⟩

theorem trn_back {J : Measure (PlanePair p)} (h : ∀ᵐ x ∂J, x.1.normalized) : MeasurePreserving (trn p (-α)) (J.map (trn p α)) J := by
  refine ⟨trn_meas hp _, ?_⟩
  rw [Measure.map_map (trn_meas hp _) (trn_meas hp α)]
  have hi : trn p (-α) ∘ trn p α =ᵐ[J] id := h.mono fun x hx => trn_inv hp α x hx
  rw [Measure.map_congr hi, Measure.map_id]

theorem trn_undo (J : Measure (PlanePair p)) : ∀ᵐ y ∂J.map (trn p α), trn p α (trn p (-α) y) = y := by
  have hn : ∀ᵐ y ∂J.map (trn p α), y.1.normalized :=
    (ae_map_iff (trn_meas hp α).aemeasurable (measurable_fst measurableSet_normalized)).2 (Filter.Eventually.of_forall fun x => rot_normalized _ _)
  filter_upwards [hn] with y hy
  simpa only [neg_neg] using trn_inv hp (-α) y hy

theorem trn_fst (J : Measure (PlanePair p)) : MeasurePreserving (rot α) (J.map Prod.fst) ((J.map (trn p α)).map Prod.fst) := by
  refine ⟨measurable_rot α, ?_⟩
  rw [Measure.map_map (measurable_rot α) measurable_fst, Measure.map_map measurable_fst (trn_meas hp α)]
  rfl

theorem trn_records {J : Measure (PlanePair p)} (hJ : ∀ᵐ x ∂J, x.1.normalized) (τ : PlaneRay → ℝ) :
    let F := fun x : PlanePair p => x.1.record p.ρ (τ (rot α x.1))
    let G := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
    let Q := J.map (trn p α)
    Measurable[readSigma J F, readSigma Q G] (trn p α) ∧ Measurable[readSigma Q G, readSigma J F] (trn p (-α)) := by
  intro F G Q
  constructor
  · exact read_change (trn_pres hp α J) F G (cRec α p.ρ) (measurable_cRec α _) (.of_forall fun x => record_rot α x.1 _ _)
  · refine read_change (trn_back hp α hJ) G F (cRec (-α) p.ρ) (measurable_cRec (-α) _) ?_
    filter_upwards [trn_undo hp α J] with y hy
    have he : rot α (rot (-α) y.1) = y.1 := congrArg Prod.fst hy
    show (rot (-α) y.1).record p.ρ (τ (rot α (rot (-α) y.1))) = _
    rw [he, record_rot]

omit hp in
theorem stop_rot {P Q : Measure PlaneRay} {τ : PlaneRay → ℝ} (hT : MeasurePreserving (rot α) P Q) (hτ : RecordStop Q PlaneRay.past τ) :
    RecordStop P PlaneRay.past (fun e => τ (rot α e)) := by
  refine ⟨hτ.1.comp_quasiMeasurePreserving hT.quasiMeasurePreserving, fun t => ?_⟩
  exact pull_known hT (fun e => e.past t) (fun e => e.past t) (cPast α) (measurable_cPast α) (.of_forall fun e => past_rot α e t) (hτ.2 t)

end IGBlueprint.Lib.N50_2Fin.LowY
