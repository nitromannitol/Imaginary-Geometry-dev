import IGBlueprint.Lib.N64_2FinMsC
import IGBlueprint.Lib.N64_2FinBan
import IGBlueprint.Lib.N64_2FinPst
import IGBlueprint.Lib.N64_3FinMea
import IGBlueprint.Lib.N51_1FinTreMea
import IGBlueprint.Lib.N51_3FinPrg
import IGBlueprint.Lib.N49_4FinBra

/-!
# Node 64.2: **`measStep : MeasStep`**

The path of the inner target is a random path with a random word and a random target (`Rr`): it is regular almost surely, since the regular paths
contain a Borel set of full measure for each word (`runEv_ae`) and `Picks.cond` carries this to the cell. So all curves in the equations are
measurable (`Rr.arc`, `Rr.side`, `Rr.path`), and the chart of the cell acts on them measurably.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {w : Word} {e : Sph} {u q : ℂ} {D₀ : HField → RoundCell}

/-- **Almost every path of a target is in the Borel set.** -/
theorem runEv_ae (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, radialTarget K w q g ∈ RunEv (aN (w.circular K q).data.length) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨hm, hl⟩ := N51_1Fin.Tre.law_rad h35 hK hw hq
  have hleg := (N35_3.circular35 K w hK.1 hw q hq).1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hleg
  have h1 : ∀ᵐ r ∂radial K 0 (w.circular K q), r ∈ RunEv (aN (w.circular K q).data.length) := by
    filter_upwards [N49_3Fin.ae_run hK hw hq, N35_2Fin.ae_good (μ := 0) hK0 hε hcl, N21_1Pair.ae_radialValidityEvent (μ := 0) hK0 hleg.1]
      with r h1 h2 h3
    exact mem_of_run (run_flat (flat_circ w K q) (flat_aN _) (len_aN _).symm h1) ⟨h2.1.contW, h2.1.contV⟩ (by rw [len_aN]; exact h3)
  rw [← hl] at h1
  exact ae_of_ae_map hm h1

/-- The path to a fixed target. -/
theorem rr_out (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    Rr (w.field K) (radialTarget K w u) (fun _ => w.circular K u) (fun _ => u) :=
  ⟨(N51_1Fin.Tre.law_rad h35 hK hw hu).1, aemeasurable_const, aemeasurable_const, ae_of_all _ fun _ => hu, fun _ => flat_circ w K u,
    (N51_1Fin.Tre.start_ae h35 hK hw hu).mono fun _ h => h.1⟩

theorem Rr.restr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → Radial} {A : Ω → CircleWord} {q : Ω → ℂ} (h : Rr P R A q) (S : Set Ω) :
    Rr (P.restrict S) R A q :=
  ⟨h.mR.restrict, h.mA.restrict, h.mq.restrict, ae_restrict_of_ae h.hq, h.flat, ae_restrict_of_ae h.run⟩

section Abs

variable {P Q : Measure HField} {b : HField → Word} {q : HField → ℂ} {f : HField → HField}

/-- The event that the path is in the Borel set. -/
def EvT (K : ℝ) (b : HField → Word) (q : HField → ℂ) (f : HField → HField) : Set HField :=
  {g | radj K ((b g, q g), f g) ∈ RunEv (aN ((b g).circular K (q g)).data.length)}

theorem null_evT (hK : 0 < K) (hb : AEMeasurable b P) (hq : AEMeasurable q P) (hf : AEMeasurable f P) : NullMeasurableSet (EvT K b q f) P := by
  have mR : AEMeasurable (fun g => radj K ((b g, q g), f g)) P := (meas_radj hK).comp_aemeasurable ((hb.prodMk hq).prodMk hf)
  have mA : AEMeasurable (fun g => (b g).circular K (q g)) P := (meas_circ K).comp_aemeasurable (hb.prodMk hq)
  have e1 : EvT K b q f = ⋃ n : ℕ, lenS (fun g => (b g).circular K (q g)) n ∩ {g | radj K ((b g, q g), f g) ∈ RunEv (aN n)} := by
    ext g
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · exact fun h => ⟨_, rfl, h⟩
    · rintro ⟨n, h1, h2⟩
      have h3 : ((b g).circular K (q g)).data.length = n := h1
      show _ ∈ RunEv (aN _)
      rw [h3]; exact h2
  rw [e1]
  exact NullMeasurableSet.iUnion fun n => (null_len mA n).inter (mR.nullMeasurableSet_preimage (meas_RunEv _))

/-- The path of a random word, a random target and a random field. -/
theorem rr_abs (hK : 0 < K) (hb : AEMeasurable b P) (hq : AEMeasurable q P) (hf : AEMeasurable f P) (hqH : ∀ᵐ g ∂P, q g ∈ H)
    (hT : ∀ᵐ g ∂P, g ∈ EvT K b q f) : Rr P (fun g => radialTarget K (b g) (q g) (f g)) (fun g => (b g).circular K (q g)) q := by
  have mR : AEMeasurable (fun g => radj K ((b g, q g), f g)) P := (meas_radj hK).comp_aemeasurable ((hb.prodMk hq).prodMk hf)
  have mA : AEMeasurable (fun g => (b g).circular K (q g)) P := (meas_circ K).comp_aemeasurable (hb.prodMk hq)
  refine ⟨mR.congr (hqH.mono fun g h => radj_eq h _), mA, hq, hqH, fun g => flat_circ _ K _, ?_⟩
  filter_upwards [hqH, hT] with g h1 h2
  have h4 := run_of_mem h2
  rw [radj_eq h1] at h4
  exact run_flat (flat_aN _) (flat_circ _ K _) (len_aN _) h4

/-- What is used of the fusion. -/
structure FuM (P : Measure HField) (d : HField → Fusion) : Prop where
  past : AEMeasurable (fun g => Fusion.past (d g)) P
  side : AEMeasurable (fun g => Fusion.side (d g)) P
  path : AEMeasurable (fun g => interiorTarget (d g).K (d g).w (d g).u (d g).g) P
  sub : ∀ᵐ g ∂P, (Fusion.past (d g)).trace ⊆ closure half
  sub' : ∀ᵐ g ∂P, (interiorTarget (d g).K (d g).w (d g).u (d g).g).trace ⊆ closure half

theorem fuM_of (h : Rr P (fun g => radialTarget K (b g) (q g) (f g)) (fun g => (b g).circular K (q g)) q) :
    FuM P fun g => fusedAt K (b g) (f g) (q g) := by
  refine ⟨h.arc, h.side, h.path, ?_, ?_⟩
  · filter_upwards [h.run, h.hq] with g h1 h2
    exact (N49_3Fin.halfStep (fusedAt K (b g) (f g) (q g)) h2 h1).2.2
  · filter_upwards [h.run, h.hq] with g h1 h2
    exact N51_3Fin.whole_trace h1.whole h2

theorem FuM.restr {d : HField → Fusion} (h : FuM P d) (S : Set HField) : FuM (P.restrict S) d :=
  ⟨h.past.restrict, h.side.restrict, h.path.restrict, ae_restrict_of_ae h.sub, ae_restrict_of_ae h.sub'⟩

theorem meas_sides : MeasurableSet {p : Side × Side | p.1 = p.2} := by
  have h1 : {p : Side × Side | p.1 = p.2} = ({p | p.1 = .left} ∩ {p | p.2 = .left}) ∪ ({p | p.1 = .right} ∩ {p | p.2 = .right}) := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [h1]
  exact ((measurable_fst (show MeasurableSet {Side.left} from trivial)).inter (measurable_snd (show MeasurableSet {Side.left} from trivial))).union
    ((measurable_fst (show MeasurableSet {Side.right} from trivial)).inter (measurable_snd (show MeasurableSet {Side.right} from trivial)))

theorem meas_start0 : MeasurableSet {c : Curve | c.start = pt 0} := by
  have h2 : {c : Curve | c.start = pt 0} = Curve.rep ⁻¹' {p : RawCurve | p 0 = pt 0} := by
    ext c; rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, show c.start = c.rep 0 from N1_2.run_eq_rep c 0]
  rw [h2]
  exact CurveRepMeasurable.measurable_rep (isClosed_eq (continuous_eval_const (0 : unitInterval)) continuous_const).measurableSet

/-- **Equations between measurable curves are null-measurable.** -/
theorem null_eqs {D E : HField → Fusion} (hD : FuM P D) (hE : FuM P E) {L Y : HField → Curve} (hL : AEMeasurable L P) (hY : AEMeasurable Y P)
    {F : HField → SphereMap} (hc : ∀ᵐ g ∂P, ContinuousOn (F g) (closure half)) (hF : ∀ x ∈ closure half, AEMeasurable (fun g => F g x) P) :
    NullMeasurableSet {g | ((Fusion.past (E g)).trace ⊆ closure half ∧ (Fusion.past (E g)).start = pt 0) ∧ Fusion.past (D g) = (L g).join ((Fusion.past (E g)).map (F g)) ∧
      (Fusion.past (D g)).Prefix (Y g) ∧ Fusion.side (D g) = Fusion.side (E g) ∧ interiorTarget (D g).K (D g).w (D g).u (D g).g =
        (L g).join ((interiorTarget (E g).K (E g).w (E g).u (E g).g).map (F g))} P := by
  have mJ := N42_1Fin.aem_join hL (N42_1Fin.aemeasurable_mapCurve hc hF hE.past hE.sub)
  have mJi := N42_1Fin.aem_join hL (N42_1Fin.aemeasurable_mapCurve hc hF hE.path hE.sub')
  exact ((hE.past.nullMeasurableSet_preimage N12_1Fin.measurableSet_sub).inter (hE.past.nullMeasurableSet_preimage meas_start0)).inter
    (((hD.past.prodMk mJ).nullMeasurableSet_preimage (measurableSet_diagonal (α := Curve))).inter
      (((hD.past.prodMk hY).nullMeasurableSet_preimage N64_3Fin.measurableSet_prefix).inter
        (((hD.side.prodMk hE.side).nullMeasurableSet_preimage meas_sides).inter
          ((hD.path.prodMk mJi).nullMeasurableSet_preimage (measurableSet_diagonal (α := Curve))))))

end Abs

/-- The fields with a cell around the target. -/
def Occ (K : ℝ) (w : Word) (e : Sph) (u : ℂ) : Set HField := {g | ∃ C, (TargetFrame.mk K w e g).surrounds C u}

section Inner

variable (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H) (hP : Picks K w e u D₀)
include hK hw he h0 hP

/-- The chart of the cell is continuous. -/
theorem chart_cont : ∀ᵐ g ∂(w.field K).restrict (Occ K w e u), ContinuousOn ((TargetFrame.mk K w e g).toCell (D₀ g)) (closure half) := by
  filter_upwards [ae_restrict_mem₀ hP.occ, ae_restrict_of_ae hP.cell, ae_restrict_of_ae (bandStep K w e hK hw he h0)] with g ⟨C, hC⟩ h1 h2
  exact (frm_of he h0 h2 hC (h1 C hC)).cell_strip.1.1.2

include hu in
theorem rel_mem : ∀ᵐ g ∂(w.field K).restrict (Occ K w e u), (TargetFrame.mk K w e g).relative (D₀ g) u ∈ H := by
  filter_upwards [ae_restrict_mem₀ hP.occ, ae_restrict_of_ae hP.cell, ae_restrict_of_ae (bandStep K w e hK hw he h0)] with g ⟨C, hC⟩ h1 h2
  exact (frameStep _ C (D₀ g) u hK he h0 hu h2 hC (h1 C hC)).2.1

include h35 hu in
/-- **The path of the inner target.** -/
theorem fuM_inn : FuM ((w.field K).restrict (Occ K w e u)) fun g => inner (TargetFrame.mk K w e g) (D₀ g) u := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hT := null_evT hK0 hP.word hP.place hP.fld
  have key := hP.cond (fun b q h => radj K ((b, q), h) ∈ RunEv (aN (b.circular K q).data.length)) _ (fun b q hb hq => by
      filter_upwards [runEv_ae h35 hK (N49_4Fin.filling_branching hK hb) hq] with h h1
      rw [radj_eq hq]; exact h1) hT (ae_of_all _ fun g _ h => h)
  have hin : ∀ᵐ g ∂(w.field K).restrict (Occ K w e u), g ∈ EvT K (fun g => (D₀ g).b.innerWord K)
      (fun g => (TargetFrame.mk K w e g).relative (D₀ g) u) fun g => (TargetFrame.mk K w e g).gapField (D₀ g) := by
    filter_upwards [ae_restrict_mem₀ hP.occ, ae_restrict_of_ae key] with g h1 h2
    exact h2 h1
  exact fuM_of (rr_abs hK0 hP.word.restrict hP.place.restrict hP.fld.restrict (rel_mem hK hw he h0 hu hP) hin)

end Inner

theorem meas_thr : Measurable fun p : Curve × Sph => p.1.through {p.2} :=
  CurveMeas.measurable_part.comp (measurable_fst.prodMk (measurable_const.prodMk N14_1.measurable_firstTime_point))

theorem zero_cl : pt 0 ∈ closure half := by
  have h1 : (0 : ℂ) ∈ closure H := by
    rw [show H = {z : ℂ | (0 : ℝ) < z.im} from rfl, Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp
  exact image_closure_subset_closure_image (OnePoint.continuous_coe (X := ℂ)) (mem_image_of_mem _ h1)

theorem fuM_out (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : FuM (w.field K) fun g => fusedAt K w g u :=
  fuM_of (b := fun _ => w) (f := fun g => g) (q := fun _ => u) (rr_out h35 hK hw hu)

theorem meas_X (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) :
    AEMeasurable (fun g => X (TargetFrame.mk K w e g)) (w.field K) := N51_1Fin.treeMeas h35 K w hK hw e he

theorem meas_lead (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (hP : Picks K w e u D₀) :
    AEMeasurable (fun g => lead (TargetFrame.mk K w e g) (D₀ g)) (w.field K) := by
  have h := meas_thr.comp_aemeasurable ((meas_X h35 hK hw he).prodMk (hP.chart _ zero_cl))
  exact h

theorem null_occ (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H)
    (hP : Picks K w e u D₀) : NullMeasurableSet {g | Eqs (TargetFrame.mk K w e g) (D₀ g) u} ((w.field K).restrict (Occ K w e u)) := by
  have h := null_eqs ((fuM_out h35 hK hw hu).restr (Occ K w e u)) (fuM_inn h35 hK hw he h0 hu hP) (meas_lead h35 hK hw he hP).restrict
    (meas_X h35 hK hw he).restrict (chart_cont hK hw he h0 hP) fun x hx => (hP.chart x hx).restrict
  exact h

/-- **The equations hold on a null-measurable event.** -/
theorem measStep : MeasStep := by
  intro h35 K w e u D₀ hK hw he h0 hu hP
  have hS : NullMeasurableSet (Occ K w e u) (w.field K) := hP.occ
  have h2 := hS.compl.union ((nullMeasurableSet_restrict hS).1 (null_occ h35 hK hw he h0 hu hP))
  refine h2.congr (ae_of_all _ fun g => propext ?_)
  constructor
  · rintro (h | h) hC
    · exact absurd hC h
    · exact h.1
  · intro h
    by_cases hC : g ∈ Occ K w e u
    · exact Or.inr ⟨h hC, hC⟩
    · exact Or.inl hC

end IGBlueprint.Lib.N64_2Fin
