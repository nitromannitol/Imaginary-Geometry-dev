import IGBlueprint.Lib.N72_7FinAcsMea
import MoT.Anc5Def
import MoT.S05M6
import MoT.S03A2MA
import MoT.SrfGroup
import MoT.S03A11A

/-!
# 5.M5, part B: a Borel normal form of one bead, exactly invariant under dilations

`act γ x p`: the bead in the chart `z ↦ e^x z`. `norm γ p`: the bead in the chart in which the gauge of `Anc.Gauged` holds, for all fields for which the radius is unique; a Borel map (`measurable_norm`).
It is averaged over all charts: `nf γ : DBead γ n → Dec` is Borel on the quotient; on the Borel set `Fine γ` of surfaces it is an embedding of the surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M5

variable {γ : ℝ} {n : ℕ}

theorem std_dec : StandardBorelSpace (Dec hWin n) := by
  have := Lib.N56_3Fin.borel_curve
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  infer_instance

/-! ## The dilations -/

/-- The bead in the chart `z ↦ e^x z`. -/
def act (γ : ℝ) (x : ℝ) (p : Dec hWin n) : Dec hWin n := mulDec γ ((Real.exp x : ℝ) : ℂ) p

theorem act_act (x y : ℝ) (p : Dec hWin n) : act γ y (act γ x p) = act γ (x + y) p := by
  unfold act
  rw [mulDec_mul γ (Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne') (Complex.ofReal_ne_zero.2 (Real.exp_pos y).ne')
    (conf_mul_half (Real.exp_pos x)) (conf_mul_half (Real.exp_pos y)), Real.exp_add, Complex.ofReal_mul]

theorem mulDec_eq_act {a : ℝ} (ha : 0 < a) (p : Dec hWin n) : mulDec γ (a : ℂ) p = act γ (Real.log a) p := by
  unfold act; rw [Real.exp_log ha]

theorem mk_act (x : ℝ) (p : Dec hWin n) : DBead.mk γ (act γ x p) = DBead.mk γ p :=
  ((DBead.mk_eq_iff γ _ _).2 ⟨_, Real.exp_pos x, rfl⟩).symm

theorem mk_eq_act {p q : Dec hWin n} (h : DBead.mk γ p = DBead.mk γ q) : ∃ x, q = act γ x p := by
  obtain ⟨a, ha, e⟩ := (DBead.mk_eq_iff γ p q).1 h
  exact ⟨Real.log a, by rw [e, mulDec_eq_act ha]⟩

theorem measurable_mulDec {Ω : Type} [MeasurableSpace Ω] {a : Ω → ℝ} (ha : Measurable a) (hp : ∀ ω, 0 < a ω) {p : Ω → Dec hWin n}
    (hm : Measurable p) : Measurable fun ω => mulDec γ ((a ω : ℝ) : ℂ) (p ω) := by
  refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun i => ?_)
  · have h := S05M6.measurable_chg_family (Ω := Ω) γ (U := hWin) (V := hWin) (F := fun ω => mulChart ((a ω : ℝ) : ℂ))
      (fun ω => conf_mul_half (hp ω)) fun z _ => (Complex.measurable_ofReal.comp ha).mul_const z
    exact h.comp (hm.fst.prodMk measurable_id)
  · have h := Lib.N72_7Fin.Acs.dil_meas ((measurable_pi_apply i).comp hm.snd) ha.inv fun ω => inv_pos.2 (hp ω)
    convert h using 2 with ω
    show ((p ω).2 i).map (atInfinity (mulChart ((a ω : ℝ) : ℂ)⁻¹)) = ((p ω).2 i).map (dilation (a ω)⁻¹)
    congr 1
    unfold dilation mulChart
    rw [Complex.ofReal_inv]

theorem measurable_act {Ω : Type} [MeasurableSpace Ω] {x : Ω → ℝ} (hx : Measurable x) {p : Ω → Dec hWin n} (hm : Measurable p) :
    Measurable fun ω => act γ (x ω) (p ω) := measurable_mulDec (Real.measurable_exp.comp hx) (fun _ => Real.exp_pos _) hm

/-! ## The radius of the gauge -/

theorem measurable_bank (γ : ℝ) (s : Side) : Measurable fun h : HField => bankTotal γ h s := by
  have h1 : Measurable (qLen γ) := by
    have h := (S03A2M.edge_borel γ (U := hWin) (J := {0}ᶜ) ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩).1
    have e : (Anc.edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => Anc.edgeLen_half γ _ h
    rwa [e] at h
  have h2 : (fun h : HField => bankTotal γ h s) = fun h => qLen γ h s.ray := funext fun h => bankTotal_eq γ h s
  have h3 : MeasurableSet s.ray := measurable_const_mul s.sign (measurableSet_Ioi (a := (0 : ℝ)))
  rw [h2]
  exact (Measure.measurable_coe h3).comp h1

/-- The size which the unit half-disk has in the gauge. -/
def goal (γ : ℝ) (h : HField) : ℝ≥0∞ := if qArea γ h univ < ⊤ then qArea γ h univ / 2 else 1

theorem gauged_iff (h : HField) : Anc.Gauged γ h ↔ qArea γ h (Metric.ball 0 1) = goal γ h := by
  unfold Anc.Gauged goal; split_ifs <;> rfl

theorem measurable_area_set {B : Set ℂ} (hB : MeasurableSet B) : Measurable fun h : HField => qArea γ h B :=
  (Measure.measurable_coe hB).comp (S03A2M.area_borel γ hWin).1

theorem measurable_goal : Measurable (goal γ) := by
  have h := measurable_area_set (γ := γ) MeasurableSet.univ
  exact Measurable.ite (measurableSet_lt h measurable_const) (h.div_const 2) measurable_const

theorem measurableSet_gauged : MeasurableSet {h : HField | Anc.Gauged γ h} := by
  simp only [gauged_iff]
  exact measurableSet_eq_fun (measurable_area_set Metric.isOpen_ball.measurableSet) measurable_goal

/-- The infimum of the rational radii with more than the goal. -/
def rad0 (γ : ℝ) (h : HField) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ goal γ h < qArea γ h (Metric.ball 0 (q : ℝ)) then ENNReal.ofReal (q : ℝ) else ⊤

theorem measurable_rad0 : Measurable (rad0 γ) := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_goal (measurable_area_set Metric.isOpen_ball.measurableSet))

/-- The radius of the gauge; `1` if there is none. -/
def rad (γ : ℝ) (h : HField) : ℝ := if 0 < (rad0 γ h).toReal then (rad0 γ h).toReal else 1

theorem rad_pos (h : HField) : 0 < rad γ h := by unfold rad; split_ifs with h; exacts [h, one_pos]

theorem measurable_rad : Measurable (rad γ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_rad0.ennreal_toReal) measurable_rad0.ennreal_toReal measurable_const

theorem rad_eq {h : HField} {a : ℝ} (ha : 0 < a) (h1 : qArea γ h (Metric.ball 0 a) = goal γ h)
    (h2 : ∀ b, 0 < b → qArea γ h (Metric.ball 0 b) = goal γ h → b = a) : rad γ h = a := by
  have e : rad0 γ h = ENNReal.ofReal a := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
      have hab : a < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).1 hb1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hq0 : (0 : ℝ) < q := ha.trans hq1
      have h3 : goal γ h < qArea γ h (Metric.ball 0 (q : ℝ)) := by
        refine lt_of_le_of_ne (h1 ▸ measure_mono (Metric.ball_subset_ball hq1.le)) fun h' => ?_
        exact hq1.ne' (h2 q hq0 h'.symm)
      refine (iInf_le _ q).trans_lt ?_
      rw [ite_eq_left ⟨by exact_mod_cast hq0, h3⟩]
      exact (ENNReal.ofReal_le_ofReal hq2.le).trans_lt hb2
    · split_ifs with hq
      · refine ENNReal.ofReal_le_ofReal (not_lt.1 fun h' => ?_)
        exact absurd (hq.2.trans_le ((measure_mono (Metric.ball_subset_ball h'.le)).trans h1.le)) (lt_irrefl _)
      · exact le_top
  unfold rad
  rw [e, ENNReal.toReal_ofReal ha.le, ite_eq_left ha]

/-! ## The normal form -/

/-- The bead in the chart of the gauge. -/
def norm (γ : ℝ) (p : Dec hWin n) : Dec hWin n := mulDec γ ((rad γ p.1 : ℝ) : ℂ) p

theorem measurable_norm : Measurable (norm γ (n := n)) :=
  measurable_mulDec (measurable_rad.comp measurable_fst) (fun _ => rad_pos _) measurable_id

theorem mk_norm (p : Dec hWin n) : DBead.mk γ (norm γ p) = DBead.mk γ p :=
  ((DBead.mk_eq_iff γ _ _).2 ⟨_, rad_pos _, rfl⟩).symm

/-- A finite measure with the null sets of Lebesgue measure. -/
def nu : Measure ℝ := (volume : Measure ℝ).toFinite

instance : IsProbabilityMeasure nu := by unfold nu; infer_instance

theorem ae_nu {p : ℝ → Prop} : (∀ᵐ x ∂nu, p x) ↔ ∀ᵐ x, p x := by unfold nu; rw [ae_toFinite]

/-- The choice of the point of a point mass. -/
def pick : Measure (Dec hWin n) → Dec hWin n :=
  have := std_dec (n := n)
  (S03A11.exists_pick (Dec hWin n)).choose

theorem measurable_pick : Measurable (pick (n := n)) :=
  have := std_dec (n := n)
  (S03A11.exists_pick (Dec hWin n)).choose_spec.1

theorem pick_eq (ν : Measure (Dec hWin n)) [IsProbabilityMeasure ν] (y : Dec hWin n) (h : ∀ᵐ z ∂ν, z = y) : pick ν = y :=
  have := std_dec (n := n)
  (S03A11.exists_pick (Dec hWin n)).choose_spec.2 ν y h

theorem measurable_normAct : Measurable fun q : Dec hWin n × ℝ => norm γ (act γ q.2 q.1) :=
  measurable_norm.comp (measurable_act measurable_snd measurable_fst)

/-- The normal form which almost all charts give. -/
def avg (γ : ℝ) (p : Dec hWin n) : Dec hWin n := pick (nu.map fun x => norm γ (act γ x p))

theorem measurable_avg : Measurable (avg γ (n := n)) := by
  refine measurable_pick.comp ?_
  have h : (fun p : Dec hWin n => nu.map fun x => norm γ (act γ x p)) =
      fun p => (nu.map (Prod.mk p)).map fun q : Dec hWin n × ℝ => norm γ (act γ q.2 q.1) := by
    funext p; rw [Measure.map_map measurable_normAct measurable_prodMk_left]; rfl
  rw [h]
  have h1 : Measurable fun p : Dec hWin n => nu.map (Prod.mk p) := Measurable.map_prodMk_left
  have h2 : Measurable fun μ : Measure (Dec hWin n × ℝ) => μ.map fun q => norm γ (act γ q.2 q.1) := Measure.measurable_map _ measurable_normAct
  exact h2.comp h1

theorem avg_eq {p y : Dec hWin n} (h : ∀ᵐ x : ℝ, norm γ (act γ x p) = y) : avg γ p = y := by
  have := std_dec (n := n)
  have hm : Measurable fun x : ℝ => norm γ (act γ x p) := measurable_norm.comp (measurable_act measurable_id measurable_const)
  have : IsProbabilityMeasure (nu.map fun x => norm γ (act γ x p)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  refine pick_eq _ _ ((ae_map_iff hm.aemeasurable (measurableSet_singleton y)).2 ?_)
  exact ae_nu.2 h

/-- Almost all charts give the same normal form. -/
def Even (γ : ℝ) (p : Dec hWin n) : Prop := ∀ᵐ x : ℝ, norm γ (act γ x p) = avg γ p

theorem measurableSet_even : MeasurableSet {p : Dec hWin n | Even γ p} := by
  have := std_dec (n := n)
  have hE : MeasurableSet {q : Dec hWin n × ℝ | norm γ (act γ q.2 q.1) = avg γ q.1} :=
    measurableSet_eq_fun measurable_normAct (measurable_avg.comp measurable_fst)
  have h := measurable_measure_prodMk_left (ν := nu) hE.compl
  convert h (measurableSet_singleton 0) using 1
  ext p
  exact (ae_nu (p := fun x => norm γ (act γ x p) = avg γ p)).symm

theorem even_act {p : Dec hWin n} (h : Even γ p) (t : ℝ) : Even γ (act γ t p) ∧ avg γ (act γ t p) = avg γ p := by
  have h1 : ∀ᵐ x : ℝ, norm γ (act γ x (act γ t p)) = avg γ p := by
    have := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae h
    filter_upwards [this] with x hx
    rw [act_act]; exact hx
  have h2 := avg_eq h1
  exact ⟨by unfold Even; rw [h2]; exact h1, h2⟩

theorem even_act_iff (p : Dec hWin n) (t : ℝ) : Even γ (act γ t p) ↔ Even γ p := by
  refine ⟨fun h => ?_, fun h => (even_act h t).1⟩
  have h1 := (even_act h (-t)).1
  rw [act_act, add_neg_cancel] at h1
  have e : act γ 0 p = p := by unfold act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]
  rwa [e] at h1

/-- The normal form with a default value where the charts do not agree: exactly invariant. -/
def nf0 (γ : ℝ) (p : Dec hWin n) : Dec hWin n := if Even γ p then avg γ p else (0, fun _ => default)

theorem nf0_act (p : Dec hWin n) (t : ℝ) : nf0 γ (act γ t p) = nf0 γ p := by
  unfold nf0
  by_cases h : Even γ p
  · rw [ite_eq_left h, ite_eq_left (even_act h t).1, (even_act h t).2]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((even_act_iff p t).1 h')]

theorem sameDisk_act {p q : Dec hWin n} (h : SameDisk γ p q) : ∃ x, q = act γ x p := mk_eq_act (Quot.sound h)

/-- **The normal form of a bead**, a function on surfaces. -/
def nf (γ : ℝ) : DBead γ n → Dec hWin n :=
  Quot.lift (nf0 γ) fun p q h => by obtain ⟨x, rfl⟩ := sameDisk_act h; rw [nf0_act]

theorem measurable_nf : Measurable (nf γ (n := n)) := fun _ hs => (Measurable.ite measurableSet_even measurable_avg measurable_const) hs

/-- The surfaces on which almost all charts agree and the normal form has the gauge. -/
def Fine (γ : ℝ) : Set (DBead γ n) :=
  {b | Quot.lift (Even γ) (fun p q h => by obtain ⟨x, rfl⟩ := sameDisk_act h; exact propext (even_act_iff p x).symm) b ∧ Anc.Gauged γ (nf γ b).1}

theorem measurableSet_fine : MeasurableSet (Fine γ (n := n)) :=
  (show MeasurableSet {b : DBead γ n | Quot.lift (Even γ) _ b} from measurableSet_even).inter
    ((measurable_fst.comp measurable_nf) measurableSet_gauged)

/-- On these surfaces the normal form is an embedding of the surface. -/
theorem mk_nf {b : DBead γ n} (hb : b ∈ Fine γ) : DBead.mk γ (nf γ b) = b := by
  induction b using Quot.ind with
  | mk p =>
    have h1 : Even γ p := hb.1
    obtain ⟨x, hx⟩ := h1.exists
    have h2 : nf γ (Quot.mk _ p) = avg γ p := ite_eq_left h1
    rw [h2, ← hx, mk_norm, mk_act]; rfl

end MoT.S05M5
