import IGBlueprint.Lib.N11_4ShgEnv
import IGBlueprint.Lib.N11_4SchEnv
import IGBlueprint.Lib.N7_3FinWallB

/-! # Node 11.4, the rule of a walk: the way along the flank is a Borel function

`exists_go`: a Borel function of what the reference sees and of the point at which the way begins gives the way to the next stop. Its graph is analytic
(`N11_4Rfc.meas_graph`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see meas_see)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N8_1Fin (bk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {y y' : Env} {K : Ref → Curve}

/-- The point of the flank in Borel form. -/
def fpB (Φ : Strand A) (f : View × Sph → Sph) (x : Env × ℝ) : Sph := f (x.1.1, realPt ((sd Φ).sign * x.2))

theorem meas_fpB (mf : Measurable f) : Measurable (fpB Φ f) :=
  mf.comp (measurable_fst.fst.prodMk ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp (measurable_snd.const_mul _)))

theorem fpB_eq (X : Fam Φ n B G w φ f) (hy : y.1 ∈ goodV Φ G) (r : ℝ) : fpB Φ f (y, r) = fp (sd Φ) (φ y.1) r :=
  ((X.bed _ hy).2 (N7_3Fin.realPt_mem _)).symm

theorem line_eq (a b : ℝ) : ∃ R : RawCurve, (∀ s : I, R s = realPt (a + s * (b - a))) ∧ linePiece a b = Curve.ofRaw R := by
  let R : RawCurve := ⟨fun s => realPt (a + s * (b - a)), OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))⟩
  exact ⟨R, fun _ => rfl, N17_2Chart.ofFun_eq fun u => rfl⟩

theorem line_half (a b : ℝ) : (linePiece a b).trace ⊆ closure half := by
  obtain ⟨R, h1, h2⟩ := line_eq a b
  rw [h2, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  rw [h1]; exact N7_3Fin.realPt_mem _

theorem meas_line : Measurable fun x : ℝ × ℝ => linePiece x.1 x.2 := by
  let R : ℝ × ℝ → RawCurve := fun x => ⟨fun s => realPt (x.1 + s * (x.2 - x.1)), OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))⟩
  have e : (fun x : ℝ × ℝ => linePiece x.1 x.2) = fun x => Curve.ofRaw (R x) := funext fun x => N17_2Chart.ofFun_eq fun u => rfl
  rw [e]
  refine CurveBorel.continuous_ofRaw.measurable.comp (Continuous.measurable ?_)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))

/-- The way along the flank in Borel form. -/
def lgB (Φ : Strand A) (f : View × Sph → Sph) (x : Env × (ℝ × ℝ)) : Curve :=
  N8_1Fin.imgB (bk fun p => f (x.1.1, p), linePiece ((sd Φ).sign * x.2.1) ((sd Φ).sign * x.2.2))

theorem meas_lgB (mf : Measurable f) : Measurable (lgB Φ f) := by
  have mfb : Measurable fun y : View => bk fun p => f (y, p) := N11_4Rgd.meas_bk fun p _ => mf.comp (measurable_id.prodMk measurable_const)
  exact N8_1Fin.measurable_imgB.comp ((mfb.comp measurable_fst.fst).prodMk
    (meas_line.comp ((measurable_snd.fst.const_mul _).prodMk (measurable_snd.snd.const_mul _))))

theorem lgB_eq (X : Fam Φ n B G w φ f) (hy : y.1 ∈ goodV Φ G) (a b : ℝ) : lgB Φ f (y, (a, b)) = leg (sd Φ) (φ y.1) a b := by
  have hφ := (lane_of hy.1.1 (X.bed _ hy).1.bed).chart.2
  have h0 := line_half ((sd Φ).sign * a) ((sd Φ).sign * b)
  unfold lgB leg N8_1Fin.imgB
  rw [ite_eq_left h0, ← N8_1Fin.bk_congr (X.bed _ hy).2]
  exact N17_2Chart.map_congr h0 (N8_1Fin.fill_bk hφ)

/-- `Stop` in Borel form. -/
def StopB (Φ : Strand A) (w : View → Wall) (f : View × Sph → Sph) (x : Env × (ℝ × ℝ)) : Prop :=
  (x.2.1 ≤ x.2.2 ∧ (0 < (w x.1.1).val x.2.2 ∨ fpB Φ f (x.1, x.2.2) ∈ Φ.V Φ.b)) ∧
    ((∀ q : ℚ, x.2.1 ≤ q → q < x.2.2 → (w x.1.1).val q ≤ 0) ∧ (lgB Φ f x).trace ∩ Φ.V Φ.b ⊆ {(lgB Φ f x).finish})

theorem meas_stopB (G₀ : Geo Φ) (mw : Measurable w) (mf : Measurable f) : MeasurableSet {x | StopB Φ w f x} := by
  have hV : IsClosed (Φ.V Φ.b) := G₀.V_closed _
  have mr : Measurable fun x : Env × (ℝ × ℝ) => x.2.1 := measurable_snd.fst
  have ms : Measurable fun x : Env × (ℝ × ℝ) => x.2.2 := measurable_snd.snd
  have mv : ∀ {h : Env × (ℝ × ℝ) → ℝ}, Measurable h → Measurable fun x => (w x.1.1).val (h x) := fun hh =>
    N7_3Fin.measurable_val.comp (((mw.comp measurable_fst.fst)).prodMk hh)
  have a1 : MeasurableSet {x : Env × (ℝ × ℝ) | x.2.1 ≤ x.2.2} := measurableSet_le mr ms
  have a2 : MeasurableSet {x : Env × (ℝ × ℝ) | 0 < (w x.1.1).val x.2.2} := measurableSet_lt measurable_const (mv ms)
  have a3 : MeasurableSet {x : Env × (ℝ × ℝ) | fpB Φ f (x.1, x.2.2) ∈ Φ.V Φ.b} := ((meas_fpB mf).comp (measurable_fst.prodMk ms)) hV.measurableSet
  have a4 : MeasurableSet {x : Env × (ℝ × ℝ) | ∀ q : ℚ, x.2.1 ≤ q → q < x.2.2 → (w x.1.1).val q ≤ 0} := by
    have e : {x : Env × (ℝ × ℝ) | ∀ q : ℚ, x.2.1 ≤ q → q < x.2.2 → (w x.1.1).val q ≤ 0} =
        ⋂ q : ℚ, ({x | x.2.1 ≤ (q : ℝ)}ᶜ ∪ ({x | (q : ℝ) < x.2.2}ᶜ ∪ {x | (w x.1.1).val q ≤ 0})) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun q => by tauto
    rw [e]
    exact MeasurableSet.iInter fun q => (measurableSet_le mr measurable_const).compl.union
      ((measurableSet_lt measurable_const ms).compl.union (measurableSet_le (mv measurable_const) measurable_const))
  have a5 : MeasurableSet {x : Env × (ℝ × ℝ) | (lgB Φ f x).trace ∩ Φ.V Φ.b ⊆ {(lgB Φ f x).finish}} := (meas_lgB mf) (N11_4Sgc.meas_only hV)
  exact (a1.inter (a2.union a3)).inter (a4.inter a5)

theorem stop_iff (X : Fam Φ n B G w φ f) (hy : y.1 ∈ goodV Φ G) (a b : ℝ) : Stop Φ (w y.1) (φ y.1) a b ↔ StopB Φ w f (y, (a, b)) := by
  have L := lane_of hy.1.1 (X.bed _ hy).1.bed
  have hφ := L.chart.2
  obtain ⟨-, l2, l3⟩ := leg_facts (sd Φ) hφ a b
  unfold StopB
  rw [lgB_eq X hy, fpB_eq X hy, l2]
  constructor
  · intro h
    refine ⟨⟨h.le, h.mem⟩, fun q h1 h2 => (h.first q h1 h2).1, ?_⟩
    rw [l3 h.le]
    rintro _ ⟨⟨q, hq, rfl⟩, hz⟩
    rcases hq.2.lt_or_eq with h1 | rfl
    · exact absurd hz (h.first q hq.1 h1).2
    · rfl
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h1 : a ≤ b := h1
    rw [l3 h1] at h4
    refine ⟨h1, h2, fun q hq hqb => ⟨not_lt.1 fun h => ?_, fun hz => ?_⟩⟩
    · obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N11_4Sha.right_ev (w y.1) q)
      obtain ⟨z, z1, z2⟩ := exists_rat_btwn (lt_min hqb hu)
      have h5 : (w y.1).val z = (w y.1).val q := hs ⟨z1, z2.trans_le (min_le_right _ _)⟩
      have h6 := h3 z (hq.trans z1.le) (z2.trans_le (min_le_left _ _))
      change (w y.1).val z ≤ 0 at h6
      rw [h5] at h6
      exact absurd h (not_lt.2 h6)
    · have h5 : fp (sd Φ) (φ y.1) q = fp (sd Φ) (φ y.1) b := h4 ⟨⟨q, ⟨hq, hqb.le⟩, rfl⟩, hz⟩
      exact hqb.ne (mul_left_cancel₀ (N7_3Fin.sign_ne (sd Φ)) (N7_3Fin.realPt_inj (L.inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) h5)))

end IGBlueprint.Lib.N11_4Shg
