import IGBlueprint.Lib.N46_3FinVis
import IGBlueprint.Lib.N46_3FinJnt
import IGBlueprint.Lib.N34_5FinReaL

/-!
# Node 46.3: what is read from the record of a visit

`Env`: the conclusions of the first three steps. `nu i j`: the law on the event that the label `j` is visited before the label `i`.
`Env.read1`, `Env.readF`: what two good fields with the same record have in common is read from the record, for a variable and for a path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N46_2Fin (Sight out outer Rec pinned pinTest pinIx pinInt)
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i j : ℕ}

/-- The conclusions of the first three steps. -/
structure Env (K : ℝ) (p : Seed) (z : ℕ → ℂ) : Prop where
  big : 8 ≤ K
  sector : p.sector K
  geo : ∀ᵐ g ∂wpField p.r, Geo K p z g
  mbl : Mbl K p
  good : (sight K p z).Good

/-- The event that the label `j` is visited before the label `i`. -/
def Er (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i j : ℕ) : Set (WPField p.r) := {g | g ∈ act K p z i ∧ g ∈ act K p z j ∧ tm K p z j g ≤ tm K p z i g}

def nu (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i j : ℕ) : Measure (WPField p.r) := (wpField p.r).restrict (Er K p z i j)

theorem nu_self (i : ℕ) : nu K p z i i = (sight K p z).law i := by
  show (wpField p.r).restrict _ = (wpField p.r).restrict (act K p z i)
  congr 1; ext g; exact ⟨fun h => h.1, fun h => ⟨h, h, le_rfl⟩⟩

theorem nu_le (i j : ℕ) : nu K p z i j ≪ (sight K p z).law i ∧ nu K p z i j ≪ (sight K p z).law j :=
  ⟨(Measure.restrict_mono_set _ fun _ h => h.1).absolutelyContinuous, (Measure.restrict_mono_set _ fun _ h => h.2.1).absolutelyContinuous⟩

/-- The code of a record: the time, the path at rational times, the field outside. -/
def cod (q : Rec) : (ℝ × (ℚ → Sph)) × PCode := ((q.1, fun t : ℚ => q.2.1 t), pcode q.2.2.2)

instance std_sph : StandardBorelSpace Sph := by
  have h2 := CurveBorel.sph_secondCountable
  have h3 : BorelSpace Sph := ⟨rfl⟩
  let m := CurveBorel.sphMetric
  have h4 : PolishSpace Sph := inferInstance
  infer_instance

theorem meas_cod : Measurable cod := by
  have h1 : Measurable fun q : Rec => q.2.1 := measurable_fst.comp measurable_snd
  refine (measurable_fst.prodMk (measurable_pi_iff.2 fun t => (measurable_pi_apply _).comp h1)).prodMk ?_
  exact measurable_pcode.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem cod_eq {q q' : Rec} (h : cod q = cod q') : q.1 = q'.1 ∧ (∀ t : ℚ, q.2.1 t = q'.2.1 t) ∧ q.2.2.2 = q'.2.2.2 := by
  have h1 : pcode q.2.2.2 = pcode q'.2.2.2 := congrArg Prod.snd h
  exact ⟨congrArg (fun x => x.1.1) h, fun t => congrFun (congrArg (fun x => x.1.2) h) t, by rw [← pdec_pcode q.2.2.2, h1, pdec_pcode]⟩

namespace Env

variable (E : Env K p z)
include E

theorem hr : 0 < p.r := r_pos E.sector

theorem prob : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField E.hr).1

theorem fin (i j : ℕ) : IsFiniteMeasure (nu K p z i j) := by
  have := E.prob
  unfold nu; infer_instance

theorem rcd_aem (i : ℕ) : AEMeasurable (rcd K p z i) ((sight K p z).law i) := (E.good.dom i).1

theorem tm_aem (i : ℕ) : AEMeasurable (tm K p z i) ((sight K p z).law i) := measurable_fst.comp_aemeasurable (E.rcd_aem i)

theorem at_ae (i : ℕ) : ∀ᵐ g ∂(sight K p z).law i, At K p z i g := by
  have h1 : ∀ᵐ g ∂(sight K p z).law i, Geo K p z g := ae_restrict_of_ae E.geo
  have h2 : ∀ᵐ g ∂(sight K p z).law i, g ∈ act K p z i := ae_restrict_mem₀ (E.good.event i)
  filter_upwards [h1, h2, E.good.site i] with g a b c using ⟨a, b, c⟩

theorem er_null (i j : ℕ) : NullMeasurableSet (Er K p z i j) (wpField p.r) := by
  have h0 : Measurable fun q : Rec => q.2.2.1 j := (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h1 := (E.rcd_aem i).nullMeasurableSet_preimage (h0 N34_5Fin.meas_none).compl
  have h2 := (nullMeasurableSet_restrict (E.good.event i)).1 h1
  refine h2.congr (ae_of_all _ fun g => propext ?_)
  show (kept K p z i g j ≠ none ∧ g ∈ act K p z i) ↔ _
  unfold kept
  by_cases h : g ∈ act K p z j ∧ tm K p z j g ≤ tm K p z i g
  · rw [ite_eq_left h]; exact ⟨fun h1 => ⟨h1.2, h.1, h.2⟩, fun h1 => ⟨Option.some_ne_none _, h1.1⟩⟩
  · rw [ite_eq_right h]; exact ⟨fun h1 => absurd rfl h1.1, fun h1 => absurd ⟨h1.2.1, h1.2.2⟩ h⟩

theorem at2 (i j : ℕ) : ∀ᵐ g ∂nu K p z i j, At K p z i g ∧ At K p z j g ∧ tm K p z j g ≤ tm K p z i g := by
  have h1 : ∀ᵐ g ∂nu K p z i j, g ∈ Er K p z i j := ae_restrict_mem₀ (E.er_null i j)
  filter_upwards [(nu_le i j).1.ae_le (E.at_ae i), (nu_le i j).2.ae_le (E.at_ae j), h1] with g a b c using ⟨a, b, c.2.2⟩

theorem pin_aem (i : ℕ) : AEMeasurable (pin K p z i) ((sight K p z).law i) := by
  have h0 : Measurable fun q : ℕ × PlaneField => pinInt p.r q.1 q.2 := measurable_from_prod_countable_right fun k =>
    ((LQGMetric.measurable_distOn_apply (pinTest k)).div_const p.r).floor.neg
  have h1 : AEMeasurable (dom K p z i) ((sight K p z).law i) := N34_5Fin.Recovers.meas (E.good.dom i)
  have h2 : AEMeasurable (fun g : WPField p.r => (pinIx (out (dom K p z i g)), g.rep)) ((sight K p z).law i) :=
    ((N46_2Fin.measurable_pinIx.comp N46_2Fin.measurable_out).comp_aemeasurable h1).prodMk (N21_2.measurable_rep E.hr).aemeasurable
  refine (h0.comp_aemeasurable h2).congr ((E.at_ae i).mono fun g h => ?_)
  exact (N46_2Fin.index_eq E.hr h.site g).symm

/-- **Reading a variable.** `S` is the space of the codes. -/
theorem read1 {Y S : Type} [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace S] [StandardBorelSpace S] {a : Y → S} {b : S → Y}
    (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y) {G : WPField p.r → Y} (hG : AEMeasurable G (nu K p z i j))
    (h : ∀ g g', At K p z i g → At K p z i g' → At K p z j g → tm K p z j g ≤ tm K p z i g → Tw K p z i g g' →
      (rcd K p z i g).2.2.2 = (rcd K p z i g').2.2.2 → G g = G g') : Recovers (nu K p z i j) (rcd K p z i) G := by
  have := E.fin i j
  have h0 := (E.rcd_aem i).mono_ac (nu_le i j).1
  refine Recovers.trans (rec_map h0 meas_cod) (N32_3Fin.recovers_inj ha hb hba (std_wp E.hr _) (meas_cod.comp_aemeasurable h0) hG (E.at2 i j) ?_)
  rintro g ⟨a1, a2, a3⟩ g' ⟨b1, -, -⟩ e
  obtain ⟨e1, e2, e3⟩ := cod_eq e
  exact h g g' a1 b1 a2 a3 (tw_of a1.geo b1.geo e1 e2) e3

/-- **Reading a path.** -/
theorem readF {Y S : Type} [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace S] [StandardBorelSpace S] {a : Y → S} {b : S → Y}
    (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y) {G : WPField p.r → ℝ → Y} {G' : WPField p.r × ℝ → Y}
    (hG : Measurable G') (hGe : ∀ᵐ g ∂nu K p z i j, ∀ t, G g t = G' (g, t))
    (h : ∀ g g', At K p z i g → At K p z i g' → At K p z j g → tm K p z j g ≤ tm K p z i g → Tw K p z i g g' →
      (rcd K p z i g).2.2.2 = (rcd K p z i g').2.2.2 → ∀ t, G g t = G g' t) : Recovers (nu K p z i j) (rcd K p z i) G := by
  have := E.fin i j
  have h0 := (E.rcd_aem i).mono_ac (nu_le i j).1
  refine Recovers.trans (rec_map h0 meas_cod) (N34_5Fin.Rea.recovers_fun ha hb hba (std_wp E.hr _) (meas_cod.comp_aemeasurable h0) hG hGe
    (E.at2 i j) ?_)
  rintro g ⟨a1, a2, a3⟩ g' ⟨b1, -, -⟩ e
  obtain ⟨e1, e2, e3⟩ := cod_eq e
  exact h g g' a1 b1 a2 a3 (tw_of a1.geo b1.geo e1 e2) e3

/-! ### The paths of the chain, stopped at a visit -/

/-- The lift and the marks in the section of the visit to `j`. -/
def mk3 (K : ℝ) (p : Seed) (z : ℕ → ℂ) (j : ℕ) (g : WPField p.r) (t : ℝ) : ℂ × ℝ × ℝ :=
  (deck (pin K p z j g) ((strp K p g).liftAt (min t (tm K p z j g))), (chn K p g).w (min (tm K p z j g) t) + pin K p z j g * fullTurn,
    (chn K p g).v (min (tm K p z j g) t) + pin K p z j g * fullTurn)

theorem mk3_joint (j : ℕ) : ∃ G : WPField p.r × ℝ → ℂ × ℝ × ℝ, Measurable G ∧ ∀ᵐ g ∂(sight K p z).law j, ∀ t, mk3 K p z j g t = G (g, t) := by
  obtain ⟨G₁, m1, h1⟩ := joint_cont E.mbl.lift (E.geo.mono fun g h => h.lift_cont)
  obtain ⟨G₂, m2, h2⟩ := joint_cont E.mbl.w (E.geo.mono fun g h => h.w_cont)
  obtain ⟨G₃, m3, h3⟩ := joint_cont E.mbl.v (E.geo.mono fun g h => h.v_cont)
  have ht := E.tm_aem j
  have hn := E.pin_aem j
  have k1 : Measurable fun q : WPField p.r × ℝ => ht.mk _ q.1 := ht.measurable_mk.comp measurable_fst
  have k2 : Measurable fun q : WPField p.r × ℝ => ((hn.mk _ q.1 : ℤ) : ℝ) * fullTurn :=
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (hn.measurable_mk.comp measurable_fst)).mul_const _
  have k3 : Measurable fun q : WPField p.r × ℝ => (q.1, min q.2 (ht.mk _ q.1)) := measurable_fst.prodMk (measurable_snd.min k1)
  have k4 : Measurable fun q : WPField p.r × ℝ => (q.1, min (ht.mk _ q.1) q.2) := measurable_fst.prodMk (k1.min measurable_snd)
  have k5 : Measurable fun q : WPField p.r × ℝ => deck (hn.mk _ q.1) (G₁ (q.1, min q.2 (ht.mk _ q.1))) := by
    unfold deck
    refine (m1.comp k3).add (((measurable_const.mul ?_)).mul_const _)
    exact (measurable_from_top (f := fun n : ℤ => (n : ℂ))).comp (hn.measurable_mk.comp measurable_fst)
  refine ⟨_, k5.prodMk (((m2.comp k4).add k2).prodMk ((m3.comp k4).add k2)), ?_⟩
  have a1 : ∀ᵐ g ∂(sight K p z).law j, _ := ae_restrict_of_ae h1
  have a2 : ∀ᵐ g ∂(sight K p z).law j, _ := ae_restrict_of_ae h2
  have a3 : ∀ᵐ g ∂(sight K p z).law j, _ := ae_restrict_of_ae h3
  filter_upwards [a1, a2, a3, ht.ae_eq_mk, hn.ae_eq_mk] with g b1 b2 b3 b4 b5 t
  unfold mk3
  simp only [b1, b2, b3, b4, b5]
  rfl

theorem U_joint (j : ℕ) : ∃ G : WPField p.r × ℝ → Window, Measurable G ∧
    ∀ᵐ g ∂(sight K p z).law j, ∀ t, (chn K p g).U (min (tm K p z j g) t) = G (g, t) := by
  obtain ⟨G, m, h⟩ := joint_win E.mbl.U (E.geo.mono fun g h => region_right h.valid h.clk)
  have ht := E.tm_aem j
  refine ⟨fun q => G (q.1, min (ht.mk _ q.1) q.2), m.comp (measurable_fst.prodMk ((ht.measurable_mk.comp measurable_fst).min measurable_snd)), ?_⟩
  have a1 : ∀ᵐ g ∂(sight K p z).law j, _ := ae_restrict_of_ae h
  filter_upwards [a1, ht.ae_eq_mk] with g b1 b2 t
  rw [b1, b2]

end Env

end IGBlueprint.Lib.N46_3Fin
