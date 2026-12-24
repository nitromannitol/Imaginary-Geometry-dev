import IGBlueprint.Lib.N46_3FinVal
import IGBlueprint.Lib.N46_2FinTes
import IGBlueprint.Lib.N46_2FinAsm

/-!
# Node 46.3: the survey is valid and passes the projection test
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N46_2Fin (Sight out outer Rec pinned)
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr meas_opt meas_some meas_none)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N34_5Fin.Edg (recovers_code meas_cd cd_inj)

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i j : ℕ}

theorem rep_back {r r' : ℝ} (hr : 0 < r) (h : r' = r) (g : WPField r) : (reduceField r' g.rep).rep = g.rep := by
  subst h; rw [N21_2.reduce_rep hr]

/-- The field of the survey is the pinned section. -/
theorem field_eq (hp : p.sector K) (j : ℕ) (g : WPField p.r) : (srv K p z).field j g = (sight K p z).f j g := by
  show shift (reduceField (p.exteriorSeed K).r g.rep).rep ((pin K p z j g : ℝ) * (p.exteriorSeed K).r) = shift g.rep ((pin K p z j g : ℝ) * p.r)
  rw [rep_back (r_pos hp) (ext_r hp), ext_r hp]

/-- The class of the field in a window. -/
theorem part_eq (hp : p.sector K) (j : ℕ) (g : WPField p.r) (B : Window) :
    (reduceField (p.exteriorSeed K).r g.rep).part B = reduceField (p.exteriorSeed K).r (restrictField B ((sight K p z).f j g)) := by
  show reduceField _ (restrictField B (reduceField (p.exteriorSeed K).r g.rep).rep) =
    reduceField _ (restrictField B (shift g.rep ((pin K p z j g : ℝ) * p.r)))
  rw [rep_back (r_pos hp) (ext_r hp), N29_12Fin.restrict_shift le_top, ext_r hp]
  exact Quot.sound ⟨_, rfl⟩

/-- **The multiple of the period is read outside the domain.** -/
theorem edge_inj {r : ℝ} {U U' V : Window} {T T' : PlaneField} (hU : N46_2Fin.Site U) (hV : closure (points V) ⊆ points U)
    (ho : (⟨out U, restrictField (out U) T⟩ : Patch) = ⟨out U', restrictField (out U') T'⟩)
    (hc : reduceField r (restrictField (win (closure (points V))ᶜ) T) = reduceField r (restrictField (win (closure (points V))ᶜ) T')) :
    restrictField (win (closure (points V))ᶜ) T = restrictField (win (closure (points V))ᶜ) T' := by
  set B : Window := win (closure (points V))ᶜ
  have hBp : points B = (closure (points V))ᶜ := isClosed_closure.isOpen_compl.interior_eq
  obtain ⟨m, hm⟩ := N25_2Pin.reduce_eq_iff.1 hc
  have hN : out U ≤ B := by
    show points (out U) ⊆ points B
    rw [hBp, N46_2Fin.points_out]
    exact compl_subset_compl.2 (hV.trans subset_closure)
  have hU' : out U = out U' := congrArg Patch.dom ho
  have e2 : restrictField (out U) T = restrictField (out U) T' := by
    have h := congrArg (fun P : Patch => restrictField (out U) P.h) ho
    simp only at h
    rwa [N28_2Fin.restrict_restrict le_rfl le_top, N28_2Fin.restrict_restrict hU'.le le_top] at h
  have e3 : restrictField (out U) T' = shift (restrictField (out U) T) (m * r) := by
    rw [← N28_2Fin.restrict_restrict hN le_top, hm, N29_12Fin.restrict_shift hN, N28_2Fin.restrict_restrict hN le_top]
  rw [← e2] at e3
  have e4 := congrArg (fun f : Fld (out U) => f (unitTest (out U))) e3
  simp only [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hU, mul_one] at e4
  have e5 : (m : ℝ) * r = 0 := by linarith
  rw [hm, e5, N25_2Pin.shift_zero]

namespace Env

variable (E : Env K p z)
include E

theorem f_aem (j : ℕ) : AEMeasurable ((sight K p z).f j) ((sight K p z).law j) := (N46_2Fin.testStep p E.sector.2.2.1 _ E.good j).1

/-- **The section outside a compact set of the domain.** -/
theorem exterior (j : ℕ) : (srv K p z).exterior ((sight K p z).law j) j := by
  intro V
  have hr' : 0 < (p.exteriorSeed K).r := by rw [ext_r E.sector]; exact E.hr
  have := E.prob
  set B : Window := win (closure (points V))ᶜ with hB
  set I : Set (WPField p.r) := {g | insideCompactly V (dom K p z j g)} with hI
  set Q := (sight K p z).law j with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold N46_2Fin.Sight.law; infer_instance
  have hac : Q.restrict I ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have hIn : NullMeasurableSet I Q := by
    have hm : AEMeasurable (dom K p z j) Q := N34_5Fin.Recovers.meas (E.good.dom j)
    by_cases hc : IsCompact (closure (points V))
    · have h3 := hm.nullMeasurableSet_preimage (measurableSet_subset_window hc)
      convert h3 using 1
      ext g; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
    · have : I = ∅ := eq_empty_of_forall_notMem fun h h3 => hc h3.1
      rw [this]; exact MeasurableSet.empty.nullMeasurableSet
  have hP : AEMeasurable (fun g : WPField p.r => (reduceField (p.exteriorSeed K).r g.rep).part B) (Q.restrict I) := by
    have h3 : Measurable (fun x : WPField (p.exteriorSeed K).r => reduceField (p.exteriorSeed K).r (restrictField B x.rep)) :=
      (show Measurable (reduceField (U := B) (p.exteriorSeed K).r) from fun _ hs => hs).comp
        ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr'))
    exact (h3.comp ((N21_2.measurable_reduce _).comp (N21_2.measurable_rep E.hr))).aemeasurable
  have hF : AEMeasurable (fun g : WPField p.r => ((rcd K p z j g).2.2.2, (reduceField (p.exteriorSeed K).r g.rep).part B)) (Q.restrict I) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable ((E.rcd_aem j).mono_ac hac)).prodMk hP
  have hG : AEMeasurable (fun g => restrictField B ((sight K p z).f j g)) (Q.restrict I) :=
    (N25_2.measurable_restrictField le_top).comp_aemeasurable ((E.f_aem j).mono_ac hac)
  have hsB := LQGMetric.standardBorelSpace_distOn B
  have key : Recovers (Q.restrict I) (fun g : WPField p.r => ((rcd K p z j g).2.2.2, (reduceField (p.exteriorSeed K).r g.rep).part B))
      (fun g => restrictField B ((sight K p z).f j g)) := by
    have hD : ∀ᵐ g ∂Q.restrict I, g ∈ {g | At K p z j g ∧ g ∈ I} := (Eventually.and (hac.ae_le (E.at_ae j)) (ae_restrict_mem₀ hIn))
    refine recovers_code (S' := Fld B) (a := id) (b := id) measurable_id measurable_id (fun _ => rfl) (meas_cd hr') (cd_inj hr')
      (std_wp E.hr _) hF hG hD ?_
    rintro g ⟨a1, a2⟩ g' - he
    have h2 := congrArg Prod.snd he
    simp only [part_eq (z := z) E.sector j] at h2
    exact edge_inj a1.site a2.2 (congrArg Prod.fst he) h2
  have hZ := (N34_5Fin.Recovers.meas (E.read_Zs j)).mono_ac hac
  have h2 := hZ.prodMk hP
  have hm : Measurable fun y : (ℝ × Option Rec × CircleWord) × ModField B (p.exteriorSeed K).r => ((dat y.1).2.2.2, y.2) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (meas_dat.comp measurable_fst)).prodMk measurable_snd
  refine rec_congr (Recovers.trans (rec_map h2 hm) key) (Eventually.mono (hac.ae_le (E.Z_ae j)) fun g h => ?_) (ae_of_all _ fun g => ?_)
  · exact Prod.ext h.symm rfl
  · show _ = restrictField B ((srv K p z).field j g)
    rw [field_eq E.sector]

/-- **The survey is valid.** -/
theorem valid : (srv K p z).valid (wpField p.r) := by
  refine ⟨N48_4Fin.reduce_law E.hr (ext_r E.sector).symm, ?_, fun j => ⟨E.good.event j, ?_⟩⟩
  · filter_upwards [E.geo] with g h
    obtain ⟨hw, hv⟩ := h.marks
    exact ⟨chain_of h.valid hw hv, fun u _ t _ hut => h.between hut⟩
  have hZs : ∀ᵐ g ∂(sight K p z).law j, Zc K p z j g = (srv K p z).Z j g := (E.Z_ae j).mono fun _ h => h.symm
  have hz := E.read_back j
  have hf : (sight K p z).f j = (srv K p z).field j := funext fun g => (field_eq E.sector j g).symm
  show AEMeasurable ((srv K p z).Z j) ((sight K p z).law j) ∧ AEMeasurable ((srv K p z).field j) ((sight K p z).law j) ∧ _
  refine ⟨(N34_5Fin.Recovers.meas (E.read_Zs j)).congr hZs, hf ▸ E.f_aem j, E.exterior j, ?_, fun i => ?_, fun t => ?_, ae_of_all _ fun g i _ => rfl⟩
  · exact rec_congr (Recovers.trans hz (E.read_record j)) hZs (ae_of_all _ fun _ => rfl)
  · have h1 := E.old j i
    have hG : Measurable fun o : Option ((ℝ × Option Rec × CircleWord) × ℤ) =>
        o.elim (none : Option ((ℝ × Option Rec × CircleWord) × ℤ × ℤ)) fun a => some (a.1, a.2, a.2) :=
      meas_opt (meas_some.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))
    refine rec_congr (Recovers.trans hz (Recovers.trans h1 (rec_map (N34_5Fin.Recovers.meas h1) hG))) hZs ?_
    filter_upwards [E.at_ae j] with g o
    show _ = if g ∈ act K p z i ∧ tm K p z i g ≤ tm K p z j g then
      some ((srv K p z).Z i g, pin K p z i g - pin K p z j g, pin K p z i g - pin K p z j g) else none
    by_cases h5 : g ∈ act K p z i ∧ tm K p z i g ≤ tm K p z j g
    · have h6 : g ∈ Er K p z j i := ⟨o.act, h5⟩
      simp only [ite_eq_left h5, ite_eq_left h6, Option.elim_some]
      rw [Z_eq h5.1]
    · have h6 : g ∉ Er K p z j i := fun h => h5 h.2
      simp only [ite_eq_right h5, ite_eq_right h6, Option.elim_none]
  · obtain ⟨G, hG, hGe⟩ := E.read_hst j t
    have hac : ((sight K p z).law j).restrict {g | t ≤ tm K p z j g} ≪ (sight K p z).law j :=
      Measure.restrict_le_self.absolutelyContinuous
    have hn : NullMeasurableSet {g | t ≤ tm K p z j g} ((sight K p z).law j) := nullMeasurableSet_le aemeasurable_const (E.tm_aem j)
    have h1 := (ae_restrict_iff'₀ hn).2 hGe
    have h2 := rec_ac hz hac
    exact rec_congr (Recovers.trans h2 (rec_map (N34_5Fin.Recovers.meas h2) hG)) (hac.ae_le hZs) h1

/-- **The projection test.** -/
theorem proj (j : ℕ) : ∃ X : WPField p.r → PlaneField, Measurable X ∧ X =ᵐ[(srv K p z).law (wpField p.r) j] (srv K p z).field j ∧
    ProjectionTest ((srv K p z).law (wpField p.r) j) (readSigma ((srv K p z).law (wpField p.r) j) ((srv K p z).Z j)) X 0
      (fun x => ((srv K p z).e x).survivor ((srv K p z).time j x)) := by
  have := E.prob
  have hfQ : IsFiniteMeasure ((sight K p z).law j) := by unfold N46_2Fin.Sight.law; infer_instance
  obtain ⟨h1, h2⟩ := N46_2Fin.testStep p E.sector.2.2.1 _ E.good j
  have hf : (sight K p z).f j = (srv K p z).field j := funext fun g => (field_eq E.sector j g).symm
  have hZs : ∀ᵐ g ∂(sight K p z).law j, Zc K p z j g = (srv K p z).Z j g := (E.Z_ae j).mono fun _ h => h.symm
  have hs : readSigma ((sight K p z).law j) (rcd K p z j) = readSigma ((sight K p z).law j) ((srv K p z).Z j) :=
    (N34_5Fin.sigma_eq (E.read_Zs j) (E.read_back j)).trans (N42_1Fin.readSigma_congr hZs)
  refine ⟨h1.mk _, h1.measurable_mk, by rw [← hf]; exact h1.ae_eq_mk.symm, ?_⟩
  have h3 := N46_2Fin.version_of_test (N42_1Fin.readSigma_le _) h2 h1.measurable_mk h1.ae_eq_mk.symm
  show ProjectionTest ((sight K p z).law j) (readSigma ((sight K p z).law j) ((srv K p z).Z j)) _ 0 ((sight K p z).A j)
  rw [← hs]; exact h3

end Env

end IGBlueprint.Lib.N46_3Fin
