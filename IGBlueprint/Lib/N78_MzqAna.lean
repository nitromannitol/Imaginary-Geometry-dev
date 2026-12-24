import IGBlueprint.Lib.N78_MzqLft
import IGBlueprint.Lib.N80_5FinJnMkn4

/-!
# Node 78.1, `SeenStep`: the clauses of a lift are projections of Borel relations

For measurable families of cuts, paths and points: `num_ana` (the numbers of the cut), `pt_ana` (the reading of a point of the base), `lft_ana` (`Lft`), `rcv_ana` (an end in a receiver).
Each is stated together with `marked`, by the codes of `N78_CcdFinRd`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Piece (PhiC)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N79_1FedBev (all_le run_meas)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

theorem ana_or {P Q : Ω → Prop} (h : Ana P) (h' : Ana Q) : Ana fun x => P x ∨ Q x := by
  refine (Ana.exc (P := fun n x => if n = 0 then P x else Q x) fun n => ?_).congr fun x => ?_
  · by_cases hn : n = 0
    · simpa only [hn, ite_true] using h
    · simpa only [hn, ite_false] using h'
  · symm
    constructor
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨n, h⟩
      by_cases hn : n = 0
      · exact Or.inl (by simpa only [hn, ite_true] using h)
      · exact Or.inr (by simpa only [hn, ite_false] using h)

/-- A clause which is Borel on the codes. -/
theorem code_ana {I : Ω → AnnularCut} (hI : Measurable I) {P : Ω → Prop} {R : Ω × (Lgp × PhiC) → Prop} (hR : Ana R)
    (h : ∀ ω L ζ, (I ω).marked → Rd (I ω) L → Ze (I ω) ζ → (P ω ↔ R (ω, (L, ζ)))) : Ana fun ω => (I ω).marked ∧ P ω := by
  have := lgp_std
  have : StandardBorelSpace PhiC := inferInstance
  have h1 : Ana fun z : Ω × (Lgp × PhiC) => (I z.1).marked ∧ Rd (I z.1) z.2.1 ∧ Ze (I z.1) z.2.2 :=
    (read_ana (marked_ana Piece.rayAnalytic)).comp (f := fun z : Ω × (Lgp × PhiC) => (I z.1, z.2.1, z.2.2)) ((hI.comp measurable_fst).prodMk measurable_snd)
  refine (Ana.ex (h1.and hR)).congr fun ω => Iff.symm ⟨?_, ?_⟩
  · rintro ⟨hm, hP⟩
    obtain ⟨L, hL⟩ := rd_ex hm
    obtain ⟨ζ, hζ⟩ := ze_ex hm
    exact ⟨(L, ζ), ⟨hm, hL, hζ⟩, (h ω L ζ hm hL hζ).1 hP⟩
  · rintro ⟨⟨L, ζ⟩, ⟨hm, hL, hζ⟩, hP⟩
    exact ⟨hm, (h ω L ζ hm hL hζ).2 hP⟩

/-- The point of the coded map. -/
theorem rd_at {I : AnnularCut} (hm : 0 < I.modulus) {L : Lgp} (hL : Rd I L) {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ I.modulus) :
    I.logPoint z = L (pj (z.re / I.modulus), z.im) := by
  have h2 : z.re / I.modulus ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h0 hm.le, (div_le_one hm).2 h1⟩
  rw [hL, show pj (z.re / I.modulus) = ⟨_, h2⟩ from projIcc_of_mem _ h2]
  congr 1
  show z = ((z.re / I.modulus * I.modulus : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
  rw [div_mul_cancel₀ _ hm.ne', Complex.re_add_im]

theorem code_meas {L : Ω → Lgp} (hL : Measurable L) {m : Ω → ℝ} (hm : Measurable m) {z : Ω → ℂ} (hz : Measurable z) :
    Measurable fun ω => L ω (pj ((z ω).re / m ω), (z ω).im) :=
  lgp_ev hL ((continuous_projIcc.measurable.comp ((Complex.measurable_re.comp hz).div hm)).prodMk (Complex.measurable_im.comp hz))

/-- **The numbers of the cut.** -/
theorem num_ana {I : Ω → AnnularCut} (hI : Measurable I) : Ana fun ω => (I ω).marked ∧ (I ω).separated ∧ (I ω).stubMark := by
  have hs : MeasurableSet {ω | (I ω).separated} := by
    have hd := Piece.measurable_driver.comp hI
    have hf := Piece.measurable_force.comp hI
    exact (measurableSet_lt measurable_const (hf.sub hd)).inter (measurableSet_lt (hf.sub hd) measurable_const)
  have : StandardBorelSpace Clk := inferInstance
  refine code_ana hI (R := fun z => (I z.1).separated ∧ ∃ n : Clk × Clk, Stb (I z.1) z.2.1 n.1 n.2) (.and ?_ (.ex (P := fun z : (Ω × (Lgp × PhiC)) × (Clk × Clk) =>
    Stb (I z.1.1) z.1.2.1 z.2.1 z.2.2) (.of_meas (measurableSet_setOfPred.1 ?_)))) fun ω L ζ hm hL _ => ?_
  · exact .of_meas (measurableSet_setOfPred.1 (measurable_fst hs))
  · exact stb_meas (hI.comp measurable_fst.fst) measurable_fst.snd.fst measurable_snd.fst measurable_snd.snd
  · exact and_congr_right fun h => stb_iff h hL

/-- **The reading of one point.** -/
theorem pt_ana {I : Ω → AnnularCut} (hI : Measurable I) {y : Ω → ℝ} (hy : Measurable y) {q : Ω → Sph} (hq : Measurable q) :
    Ana fun ω => (I ω).marked ∧ (I ω).logPoint ((y ω : ℂ) * Complex.I) = q ω := by
  refine code_ana hI (R := fun z => z.2.1 (0, y z.1) = q z.1) (.of_meas (measurableSet_setOfPred.1 ?_)) fun ω L ζ _ hL _ => ?_
  · exact measurableSet_eq_fun (lgp_ev measurable_snd.fst (measurable_const.prodMk (hy.comp measurable_fst))) (hq.comp measurable_fst)
  · show _ ↔ L (0, y ω) = q ω
    rw [rd_base hL]

/-- **A lift of a path.** -/
theorem lft_ana {I : Ω → AnnularCut} (hI : Measurable I) {f : Ω → ℝ → Sph} (hf : ∀ ω, Continuous (f ω)) (hf' : ∀ t, Measurable fun ω => f ω t) {β : Ω → Pth}
    (hβ : Measurable β) : Ana fun ω => (I ω).marked ∧ Lft (I ω) (f ω) (β ω) := by
  have mm := Piece.measurable_gs.comp hI
  have mre : ∀ t : unitInterval, Measurable fun ω => (β ω t).re := fun t => Complex.measurable_re.comp (N78_CcdFin.ev_meas hβ t)
  have cre : ∀ ω, Continuous fun t => (β ω t).re := fun ω => Complex.continuous_re.comp (β ω).continuous
  have h1 : MeasurableSet {ω | ∀ t : unitInterval, max (-(β ω t).re) ((β ω t).re - (I ω).modulus) ≤ 0} :=
    all_le (fun ω => (cre ω).neg.max ((cre ω).sub continuous_const)) fun t => (mre t).neg.max ((mre t).sub mm)
  have h2 : MeasurableSet {ω | ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ t : ℚ, (a < t ∧ t < b) ∧ 0 < (β ω (pj t)).re ∧ (β ω (pj t)).re < (I ω).modulus} := by
    have e : {ω | ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ t : ℚ, (a < t ∧ t < b) ∧ 0 < (β ω (pj t)).re ∧ (β ω (pj t)).re < (I ω).modulus} =
        ⋂ (a : ℚ) (b : ℚ) (_ : 0 ≤ a) (_ : a < b) (_ : b ≤ 1), ⋃ (t : ℚ) (_ : a < t ∧ t < b), {ω | 0 < (β ω (pj t)).re} ∩ {ω | (β ω (pj t)).re < (I ω).modulus} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, exists_prop]
    rw [e]
    exact .iInter fun a => .iInter fun b => .iInter fun _ => .iInter fun _ => .iInter fun _ => .iUnion fun t => .iUnion fun _ =>
      (measurableSet_lt measurable_const (mre _)).inter (measurableSet_lt (mre _) mm)
  have h3 : MeasurableSet {z : Ω × (Lgp × PhiC) | ∀ t : unitInterval, dist (z.2.1 (pj ((β z.1 t).re / (I z.1).modulus), (β z.1 t).im)) (f z.1 t) ≤ 0} := by
    refine all_le (fun z => ?_) fun t => ?_
    · refine (z.2.1.continuous.comp ((continuous_projIcc.comp ((cre z.1).div_const _)).prodMk (Complex.continuous_im.comp (β z.1).continuous))).dist
        ((hf z.1).comp continuous_subtype_val)
    · exact (code_meas measurable_snd.fst (mm.comp measurable_fst) ((N78_CcdFin.ev_meas hβ t).comp measurable_fst)).dist ((hf' t).comp measurable_fst)
  refine code_ana hI (R := fun z => (z.1 ∈ {ω | ∀ t : unitInterval, max (-(β ω t).re) ((β ω t).re - (I ω).modulus) ≤ 0} ∧
      z.1 ∈ {ω | ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ t : ℚ, (a < t ∧ t < b) ∧ 0 < (β ω (pj t)).re ∧ (β ω (pj t)).re < (I ω).modulus}) ∧
      z ∈ {z : Ω × (Lgp × PhiC) | ∀ t : unitInterval, dist (z.2.1 (pj ((β z.1 t).re / (I z.1).modulus), (β z.1 t).im)) (f z.1 t) ≤ 0})
    (.of_meas (measurableSet_setOfPred.1 (((measurable_fst h1).inter (measurable_fst h2)).inter h3))) fun ω L ζ hm hL _ => ?_
  have hM := hm.2.2.2.1
  have key : (∀ t : unitInterval, max (-(β ω t).re) ((β ω t).re - (I ω).modulus) ≤ 0) → ∀ t : unitInterval,
      (I ω).logPoint (β ω t) = L (pj ((β ω t).re / (I ω).modulus), (β ω t).im) := fun h t => by
    have h4 := max_le_iff.1 (h t)
    exact rd_at hM hL (by linarith [h4.1]) (by linarith [h4.2])
  constructor
  · rintro ⟨a1, a2, a3⟩
    exact ⟨⟨a1, a3⟩, fun t => dist_le_zero.2 ((key a1 t).symm.trans (a2 t))⟩
  · rintro ⟨⟨a1, a3⟩, a2⟩
    exact ⟨a1, fun t => (key a1 t).trans (dist_le_zero.1 (a2 t)), a3⟩

/-- **An end in a receiver.** -/
theorem rcv_ana {I : Ω → AnnularCut} (hI : Measurable I) {y : Ω → ℝ} (hy : Measurable y) (s : Bool) :
    Ana fun ω => (I ω).marked ∧ (I ω).edgeAngle (y ω) - fullTurn * (I ω).outer.offsets s ∈ (I ω).outer.receivers s := by
  let b : ℂ → Pth := fun z => ContinuousMap.const _ z
  have hb : Measurable b := ContinuousMap.measurable_iff_eval.2 fun _ => measurable_id
  have hyc : Measurable fun ω => ((y ω : ℂ) * Complex.I) := (Complex.measurable_ofReal.comp hy).mul_const _
  refine code_ana hI (R := fun z => ∃ c : ℂ, Rcv (I z.1) z.2.2 (b ((y z.1 : ℂ) * Complex.I)) s c) (.ex (P := fun z : (Ω × (Lgp × PhiC)) × ℂ =>
    Rcv (I z.1.1) z.1.2.2 (b ((y z.1.1 : ℂ) * Complex.I)) s z.2) (.of_meas (measurableSet_setOfPred.1 ?_))) fun ω L ζ hm _ hζ => ?_
  · exact rcv_meas (hI.comp measurable_fst.fst) measurable_fst.snd.snd (hb.comp (hyc.comp measurable_fst.fst)) s measurable_snd
  · refine (edge_iff hm hζ (y ω) fun a => a - fullTurn * (I ω).outer.offsets s ∈ (I ω).outer.receivers s).trans ?_
    have e : ((y ω : ℂ) * Complex.I).im = y ω := by simp
    show _ ↔ ∃ c, Piece.Near _ _ (_ + (((y ω : ℂ) * Complex.I).im : ℂ) * Complex.I) _ ∧ _
    rw [e]

/-- The curve of a coded path is a measurable function. -/
theorem crv_meas : Measurable crv := by
  have h : Measurable fun β : Pth => (⟨fun t => pt (β t), Piece.GACross.continuous_pt.comp β.continuous⟩ : RawCurve) :=
    ContinuousMap.measurable_iff_eval.2 fun u => Piece.GACross.continuous_pt.measurable.comp (N78_CcdFin.ev_meas measurable_id u)
  exact CurveBorel.continuous_ofRaw.measurable.comp h

/-- The image of a curve under one continuous map is a measurable function. -/
theorem map_meas {g : Sph → Sph} (hg : Continuous g) : Measurable fun c : Curve => c.map g := by
  have h : Measurable fun c : Curve => (⟨g, hg⟩ : C(Sph, Sph)).comp c.rep :=
    (ContinuousMap.continuous_postcomp _).measurable.comp CurveRepMeasurable.measurable_rep
  have e : (fun c : Curve => c.map g) = fun c => Curve.ofRaw ((⟨g, hg⟩ : C(Sph, Sph)).comp c.rep) :=
    funext fun c => N1_2.ofFun_eq_ofRaw fun u => by
      show g (c.rep u) = g (c.run u)
      unfold Curve.run
      rw [dite_eq_left u.2]
  rw [e]
  exact CurveBorel.continuous_ofRaw.measurable.comp h

end IGBlueprint.Lib.N78_Mzq
end
