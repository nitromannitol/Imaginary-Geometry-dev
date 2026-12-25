import MoT.S15A6C
import MoT.S13C2J
import MoT.S16C2LB
import MoT.S11TA
import MoT.S11ZGB
import MoT.S15A4B
import MoT.S08IC
import MoT.S08S1D
import MoT.S12GB

/-!
# 15.A62, part F: the records at the contact are random variables

* `aem_arm`: the contact and the reversed arm are, up to a null set of `(s, a)`, Borel functions of the label `s` and the chord `a`. (The first
  half is the proof of `S15A52.aem_XX`, repeated here so that this file does not depend on that one.)
* `chain_borel`: the chain between the arm and the interval is a Borel function of the contact, the arm and the field, on the good arms.
* `aem_tall`: `tall γ ℓ L` is almost everywhere measurable, for heights with Lebesgue measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc MoT.Sk15 MoT.S08A MoT.Anc8

attribute [-instance] IGBlueprint.curveTopology

variable {γ w x : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0}

theorem sq_pos' (hγ : γ ∈ Ioo 0 2) : 0 < γ ^ 2 := by have := hγ.1; positivity

theorem sq_lt (hγ : γ ∈ Ioo 0 2) : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]

theorem fwd_legal (hw : 0 < w) : (Word.one .right 0 (w - 2)).legal :=
  Lib.N23_1.legal_one_of_side (mem_insert _ _) (by linarith)

theorem prob_fwd (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : IsProbabilityMeasure (fwdLaw γ w) :=
  Lib.StageLaw.isProbabilityMeasure_stageLaw (sq_pos' hγ) (fwd_legal hw).1

theorem fwd_chord (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ a ∂fwdLaw γ w, Chord a := ae_chord (sq_pos' hγ) (sq_lt hγ) hw

instance sfinite_leb : SFinite Lev.leb := by unfold Lev.leb; infer_instance

/-- The right inverse of a clock is seen on rational times. -/
theorem invR_rat {g : ℝ≥0 → ℝ≥0} (hm : Monotone g) (ht : Tendsto g atTop atTop) (s : ℝ≥0) :
    ((Lev.invR g s : ℝ≥0) : ℝ≥0∞) = ⨅ q : ℚ, if s < g (Real.toNNReal q) then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤ := by
  refine le_antisymm (le_iInf fun q => ?_) (le_of_forall_gt fun c hc => ?_)
  · split_ifs with h
    · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h)
    · exact le_top
  · obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
    have hne : {t | s < g t}.Nonempty := (ht.eventually_gt_atTop s).exists
    obtain ⟨t, h3, h4⟩ := exists_lt_of_csInf_lt hne (ENNReal.coe_lt_coe.1 h1)
    refine (iInf_le _ q).trans_lt ?_
    rw [ite_eq_left (lt_of_lt_of_le h3 (hm h4.le))]
    exact h2

/-- The path, made continuous. -/
def et (a : Stage) (t : ℝ≥0) : ℂ := if Continuous a.η then a.η t else 0

theorem et_cont (a : Stage) : Continuous (et a) := by
  unfold et; split_ifs with h
  · exact h
  · exact continuous_const

theorem et_meas : Measurable fun p : ℝ≥0 × Stage => et p.2 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (a : Stage) => et a t) et_cont fun t =>
    Measurable.ite S11T.meas_contTrace (S11T.stE t) measurable_const

theorem aem_seg (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) :
    AEMeasurable (fun q : ℝ≥0 × Stage => (cX ℓ q.2 q.1, q.2.segment (cT ℓ q.2 q.1))) (Lev.leb.prod (fwdLaw γ w)) := by
  have := prob_fwd hγ hw
  let g : ℚ → Stage → ℝ≥0 := fun q => (hℓ.meas (Real.toNNReal q)).mk _
  have hg : ∀ q, Measurable (g q) := fun q => (hℓ.meas _).measurable_mk
  let T : ℝ≥0 × Stage → ℝ≥0 := fun p => (⨅ q : ℚ, if p.1 < g q p.2 then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal
  have hT : Measurable T := (Measurable.iInf fun q =>
    Measurable.ite (measurableSet_lt measurable_fst ((hg q).comp measurable_snd)) measurable_const measurable_const).ennreal_toNNReal
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  let F : ℝ≥0 × Stage → ℝ × Curve := fun p => ((et p.2 (T p)).re, Curve.ofFun fun u => pt (et p.2 ((T p : ℝ) * u).toNNReal))
  have hF : Measurable F := by
    refine (Complex.measurable_re.comp (et_meas.comp (hT.prodMk measurable_snd))).prodMk (S16C2L.meas_ofFun (fun p => ?_) fun u _ => ?_)
    · exact (OnePoint.continuous_coe.comp ((et_cont p.2).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
    · exact hpt.comp (et_meas.comp ((((measurable_coe_nnreal_real.comp hT).mul_const u).real_toNNReal).prodMk measurable_snd))
  refine ⟨F, hF, ?_⟩
  have h1 : ∀ᵐ a ∂fwdLaw γ w, ∀ q : ℚ, ℓ a (Real.toNNReal q) = g q a := ae_all_iff.2 fun q => (hℓ.meas _).ae_eq_mk
  have h3 : ∀ᵐ a ∂fwdLaw γ w, ∀ s, (cX ℓ a s, a.segment (cT ℓ a s)) = F (s, a) := by
    filter_upwards [h1, fwd_chord hγ hw, hℓ.clock] with a a1 a2 a3 s
    have e1 : T (s, a) = cT ℓ a s := by
      have h := invR_rat a3.1.mono a3.1.top s
      simp only [a1] at h
      show ENNReal.toNNReal _ = Lev.invR (ℓ a) s
      rw [← h, ENNReal.toNNReal_coe]
    have e2 : et a = a.η := by funext t; simp only [et, ite_eq_left a2.cont]
    show (_, _) = ((et a (T (s, a))).re, Curve.ofFun fun u => pt (et a ((T (s, a) : ℝ) * u).toNNReal))
    rw [e1, e2]; rfl
  exact (Measure.quasiMeasurePreserving_snd.ae h3).mono fun p hp => hp p.1

/-- A positive number. -/
def ps (x : ℝ) : ℝ := if 0 < x then x else 1

theorem ps_pos (x : ℝ) : 0 < ps x := by unfold ps; split_ifs with h; exacts [h, one_pos]
theorem ps_eq (hx : 0 < x) : ps x = x := ite_eq_left hx
theorem ps_meas : Measurable ps := Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem toContact_meas : Measurable fun p : ℝ × Sph => toContact (ps p.1) p.2 := by
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  have hs : MeasurableSet {p : ℝ × Sph | p.2 = pole} := measurable_snd (measurableSet_singleton _)
  have hc : Measurable fun p : ℝ × Sph => value p.2 := Lib.N34_4.OfChordMeas.measurable_value.comp measurable_snd
  have hp : Measurable fun p : ℝ × Sph => ((ps p.1 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (ps_meas.comp measurable_fst)
  have h : Measurable fun p : ℝ × Sph => if p.2 = pole then realPt (-1) else if value p.2 = ((ps p.1 : ℝ) : ℂ) then pole else
      pt (value p.2 / (((ps p.1 : ℝ) : ℂ) - value p.2)) :=
    Measurable.ite hs measurable_const (Measurable.ite (measurableSet_eq_fun hc hp) measurable_const (hpt.comp (hc.div (hp.sub hc))))
  refine (congrArg Measurable (funext ?_)).mpr h
  rintro ⟨x, q⟩
  induction q using OnePoint.rec with
  | infty => exact (ite_eq_left (rfl : (OnePoint.infty : Sph) = pole)).symm
  | coe z => exact (ite_eq_right (OnePoint.coe_ne_infty z : (pt z : Sph) ≠ pole)).symm

/-- The contact and the arm, for every value of the contact. -/
def armPair (p : ℝ × Curve) : ℝ × Curve := (p.1, armOf (ps p.1) p.2)

theorem armPair_meas : Measurable armPair := by
  refine measurable_fst.prodMk (Lib.N16_1Fin.measurable_changeEnds.comp (S16C2L.meas_ofFun (Ω := ℝ × Curve)
    (f := fun p t => toContact (ps p.1) (p.2.run t)) (fun p => ?_) fun t _ => ?_))
  · exact ((continuous_contact (ps_pos p.1)).comp (Lib.N17_2Window.continuous_run p.2)).continuousOn
  · exact toContact_meas.comp (measurable_fst.prodMk ((Lib.N1_1.measurable_run t).comp measurable_snd))

/-- The contact and the arm at the label `s`. -/
def arm (ℓ : Stage → ℝ≥0 → ℝ≥0) (q : ℝ≥0 × Stage) : ℝ × Curve := armPair (cX ℓ q.2 q.1, q.2.segment (cT ℓ q.2 q.1))

theorem aem_arm (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) : AEMeasurable (arm ℓ) (Lev.leb.prod (fwdLaw γ w)) :=
  armPair_meas.comp_aemeasurable (aem_seg hγ hw hℓ)

/-! ### The chain -/

theorem good_iff {c : Curve} : Lib.N4_5I.Good c ↔ Lib.N5_3Fin.Good c :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, Lib.N6_6Rec.rec_of_simple h.1 h.2.1 h.2.2.1 h.2.2.2⟩⟩

/-- The bead with the arm, in the chart `1 - x/z`. -/
def armBead (γ : ℝ) (q : (ℝ × Curve) × HField) : RawChain (Dec hWin 1) :=
  RawChain.single (chg γ hWin (fromContact (ps q.1.1)) q.2, fun _ : Fin 1 => q.1.2)

theorem armBead_meas (γ : ℝ) : Measurable (armBead γ) := by
  have h1 : Measurable fun q : HField × ℝ => chg γ hWin (fromContact (ps q.2)) q.1 :=
    S05M6.measurable_chg_family γ (F := fun x : ℝ => fromContact (ps x)) (fun x => conf_from (ps_pos x)) fun z _ =>
      (Complex.measurable_ofReal.comp ps_meas).div measurable_const
  exact RawChain.measurable_single.comp ((h1.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
    (measurable_pi_iff.2 fun _ => measurable_snd.comp measurable_fst))

/-- **The chain is a Borel function of the contact, the arm and the field**, on the good arms. -/
theorem chain_borel (γ : ℝ) : ∃ K : (ℝ × Curve) × HField → Chain (Bead γ), Measurable K ∧
    ∀ q, Lib.N5_3Fin.Good q.1.2 → K q = sector γ 0 (armBead γ q) := by
  let G : Set (Fin 1 → Curve) := {c | Lib.N4_5I.Good (c 0)}
  have hG : MeasurableSet G := (measurable_pi_apply (0 : Fin 1) : Measurable fun c : Fin 1 → Curve => c 0) Lib.N4_5I.measurableSet_good
  have hm := S13C2.measurable_sector γ hG (fun c hc i => S13C0.goodWalls_chord hc.1
    (fun s => S12G.order_contacts (good_iff.1 hc) s) i) 0
  set S : Set ((ℝ × Curve) × HField) := {q | Lib.N4_5I.Good q.1.2}
  have hS : MeasurableSet S := (measurable_snd.comp measurable_fst) Lib.N4_5I.measurableSet_good
  have h1 : Measurable fun q : S => sector γ 0 (armBead γ q.1) := by
    refine hm.comp (g := fun r : {r : RawChain (Dec hWin 1) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G} => sector γ 0 r.1)
      (f := fun q : S => ⟨armBead γ q.1, S13C0.labelled_single _, fun j l h c e => ?_⟩) ?_
    · obtain ⟨-, e'⟩ := S13C0.single_eq e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e'
      exact q.2
    · exact ((armBead_meas γ).comp measurable_subtype_coe).subtype_mk
  refine ⟨S.piecewise (fun q => sector γ 0 (armBead γ q)) fun _ => default, ?_, fun q hq => ?_⟩
  · refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · rw [domRestrict_piecewise]; exact h1
    · rw [domRestrict_piecewise_compl]; exact measurable_const
  · exact piecewise_eq_of_mem _ _ _ (good_iff.2 hq)

/-- A positive label sits at a positive contact time. -/
theorem label_pos {a : Stage} (hc : Lev.IsClock (contactTimes a) (ℓ a)) {s : ℝ≥0} (hs : 0 < s) : 0 < cT ℓ a s ∧ cT ℓ a s ∈ zeros a := by
  have h1 := S08I.invR_spec hc s
  refine ⟨pos_iff_ne_zero.2 fun e => ?_, h1.2⟩
  have h2 := h1.1
  rw [show Lev.invR (ℓ a) s = 0 from e, hc.zero] at h2
  exact hs.ne h2

/-- **The records at the contact are random variables.** -/
theorem aem_tall (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) (L θ : ℝ) :
    AEMeasurable (tall γ ℓ L) (((Lev.leb.prod (fwdLaw γ w)).prod (modelH θ)).prod volume) := by
  have := prob_fwd hγ hw
  obtain ⟨K, hK, hKe⟩ := chain_borel γ
  have m1 : AEMeasurable (fun q : ((ℝ≥0 × Stage) × HField) × ℝ => arm ℓ q.1.1) (((Lev.leb.prod (fwdLaw γ w)).prod (modelH θ)).prod volume) :=
    ((aem_arm hγ hw hℓ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have m2 : Measurable fun q : ((ℝ≥0 × Stage) × HField) × ℝ => shift q.1.2 q.2 :=
    Lib.N25_2.measurable_shiftMap.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have m3 := ((S15A4.meas_record γ L).comp hK).comp_aemeasurable (m1.prodMk m2.aemeasurable)
  refine m3.congr ?_
  have h1 : ∀ᵐ q ∂Lev.leb.prod (fwdLaw γ w), 0 < q.1 ∧ Chord q.2 ∧ Lev.IsClock (contactTimes q.2) (ℓ q.2) := by
    have h2 : ∀ᵐ s ∂Lev.leb, 0 < s := by
      unfold Lev.leb
      refine (ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi).2 ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs hs'
      exact Real.toNNReal_pos.2 (lt_of_le_of_ne hs' (Ne.symm hs))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2, Measure.quasiMeasurePreserving_snd.ae (fwd_chord hγ hw),
      Measure.quasiMeasurePreserving_snd.ae hℓ.clock] with q q1 q2 q3 using ⟨q1, q2, q3.1⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h1)] with q hq
  obtain ⟨hs, hc, hcl⟩ := hq
  obtain ⟨h2, h3⟩ := label_pos hcl hs
  have hx : 0 < cX ℓ q.1.1.2 q.1.1.1 := tip_pos hc h2 h3
  have hg : Lib.N5_3Fin.Good (arm ℓ q.1.1).2 := by
    show Lib.N5_3Fin.Good (armOf (ps (cX ℓ q.1.1.2 q.1.1.1)) _)
    rw [ps_eq hx]; exact arm_good hc h2 h3
  show record γ L (K (arm ℓ q.1.1, shift q.1.2 q.2)) = _
  rw [hKe _ hg]
  unfold armBead tall contactChain arm armPair
  simp only [ps_eq hx]

end MoT.S15A6
