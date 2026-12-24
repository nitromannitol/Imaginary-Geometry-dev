import IGBlueprint.Lib.N11_4SdpWal
import IGBlueprint.Lib.N11_4RdrKer

/-!
# Node 11.4, the departure of a walk at an end without a box

The crossing and the part before it are read from what is seen, so both references are Dirac laws and the density is one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Strokes
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y c : Curve}

/-- The heights of the strand over the base height. -/
theorem deep_le (H : Geo Φ) (e : End) : Φ.D ≤ Φ.h e :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) H.pos.le)).trans (le_max_left _ _)

theorem wv_free (hb : ¬Boxed Φ.i Φ.a Φ.u) : wv Φ.i Φ.a Φ.u ≤ 0 := by
  unfold N11_4Sde.Boxed at hb; unfold wv
  split_ifs at hb ⊢
  · exact not_lt.1 hb
  · exact max_le le_rfl (by linarith [not_lt.1 hb])

theorem wall_zero {w : Wall} (hw : w.valid) : w.val 0 = w.bottom := by
  unfold Wall.val
  rw [Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.2 (hw.2 i)), add_zero]

/-- **At an end without a box the walk begins like the wall curve.** -/
theorem walk_path (hL : LineStep) (hk : ordinary Φ.k) (H : Geo Φ) (hcl : Φ.p.clearEnds (Φ.D - 40 * Φ.L)) (hb : ¬Boxed Φ.i Φ.a Φ.u) {n : ℕ} {B : ℝ}
    {μ : Measure Curve} {w : Wall} {φ : SphereMap} {V : Region} (K : Carry Φ n B μ x y w φ V) :
    ∀ᵐ c ∂μ, Φ.path c = Φ.path (wallC Φ y) := by
  have hy : Before Φ y := K.test
  obtain ⟨θ, ω, E, -, -⟩ := wall_front H hb hy x
  have hcl' : Φ.p.clearEnds (Φ.h Φ.a - 40 * Φ.L) := clear_mono hcl (by linarith [deep_le H Φ.a])
  obtain ⟨v1, -⟩ := K.val _ hcl' fun h => absurd h hb
  have h0 := wv_free hb
  obtain ⟨a1, a2⟩ := line_hyp (P := fun r => 0 < w.val r) K.lane.chart.2 K.lane.inj (dir_cont (N11_3Fin.run_cont _)) E
    (K.lane.wall.trans (out_true _ _)) K.lane.goal (by rw [wall_zero K.valid, K.start]; exact not_lt.2 h0)
    fun r hr hz => by rw [v1 r hr hz]; exact not_lt.2 h0
  have h := hL Φ.k hk (chartSide Φ.i Φ.s) w K.valid φ K.lane.chart.2 K.lane.inj (Φ.W Φ.a) (H.W_closed _) a1 a2
  rw [K.law]
  refine (ae_map_iff (p := fun c => Φ.path c = Φ.path (wallC Φ y)) K.aem (measurableSet_eq_fun (meas_path H) measurable_const)).2 ?_
  filter_upwards [h] with c hc
  show (c.map φ).through _ = (wallC Φ y).through _
  rw [hc, K.lane.wall]; rfl

/-! ### The data -/

theorem meas_crossV (H : Geo Φ) : Measurable (crossV Φ) := by
  unfold crossV
  split_ifs
  · exact measurable_const
  · exact (N37_3.measurable_through (H.W_closed _)).comp ((measurable_outward Φ.a).comp measurable_snd)

theorem meas_outV (Φ : Strand A) : Measurable (outV Φ) := by
  unfold outV
  split_ifs
  · exact measurable_const
  · exact measurable_pi_iff.1 (measurable_snd.snd : Measurable fun v : View => v.2.2) Φ.a

/-- The Dirac references. -/
def wallData (Φ : Strand A) (H : Geo Φ) (T : Set View) (mT : MeasurableSet T) : DepData where
  β := Kernel.deterministic (crossV Φ) (meas_crossV H)
  E := Kernel.deterministic (fun z : View × Curve => outV Φ z.1) ((meas_outV Φ).comp measurable_fst)
  g := fun _ => 0
  T := T
  finβ := inferInstance
  finE := inferInstance
  meas := measurable_const
  measT := mT

theorem wall_ref (H : Geo Φ) (T : Set View) (mT : MeasurableSet T) (v : View) :
    weight ((wallData Φ H T mT).ref v) (fun u => Real.exp ((wallData Φ H T mT).g (v, u))) = Measure.dirac (crossV Φ v.1, outV Φ v) := by
  have e1 : (wallData Φ H T mT).E.comap (Prod.mk v) measurable_prodMk_left = Kernel.const _ (Measure.dirac (outV Φ v)) := by
    ext q : 1
    rw [Kernel.comap_apply, Kernel.const_apply]
    exact Kernel.deterministic_apply ((meas_outV Φ).comp measurable_fst) _
  have e2 : (wallData Φ H T mT).β v.1 = Measure.dirac (crossV Φ v.1) := Kernel.deterministic_apply (meas_crossV H) _
  unfold DepData.ref
  rw [e1, e2, Measure.compProd_const, Measure.dirac_prod_dirac]
  show Measure.withDensity _ (fun _ => ENNReal.ofReal (Real.exp 0)) = _
  rw [Real.exp_zero, ENNReal.ofReal_one]
  exact withDensity_one

theorem wall_law (hL : LineStep) (hk : ordinary Φ.k) (H : Geo Φ) (hcl : Φ.p.clearEnds (Φ.D - 40 * Φ.L)) (hb : ¬Boxed Φ.i Φ.a Φ.u) {n : ℕ} {B : ℝ}
    {w : Wall} {φ : SphereMap} {V : Region} (K : Carry Φ n B (Φ.run x y) x y w φ V) (hP : IsProbabilityMeasure (Φ.run x y)) :
    Φ.law₀ x y = Measure.dirac (crossV Φ (Φ.view x y).1, outV Φ (Φ.view x y)) := by
  obtain ⟨-, -, -, h1, h2⟩ := wall_front H hb K.test x
  have h := walk_path hL hk H hcl hb K
  have e1 : (Φ.run x y).restrict {c | Φ.Dep y c} = Φ.run x y :=
    Measure.restrict_eq_self_of_ae_mem (h.mono fun c hc => dep_congr hc h2)
  unfold Strand.law₀
  rw [e1, Measure.map_congr (h.mono fun c hc => (front_congr hc).trans h1), Measure.map_const, measure_univ, one_smul]

/-- The record of the first walk is a simple curve. -/
theorem rec_simple (H : Geo Φ) (hi : Φ.i = false) (hy : Before Φ y) : (Φ.view x y).1.2.Simple := by
  obtain ⟨t, w, T, K, lt⟩ := all_times H.first (Φ := fst₁ Φ) first_before (first_test (hy hi))
  have cr := N11_3Fin.run_cont y
  have sy : y.Simple := (hy hi).1
  have iy : InjOn y.run I := sy
  obtain ⟨r1, -⟩ := read_chord (Φ := fst₁ Φ) (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) (fun e => rfl) H.first sy K
  have s1 : (Φ.view x y).1.2 = seg (dir true .bottom y.run) (t .bottom) (1 - t .top) := by
    show (Φ.seen y).1 = _
    unfold Strand.seen; rw [hi]; exact r1
  rw [s1]
  refine simple_part (dir_inj iy) (dir_cont cr) (K .bottom).memσ (K .bottom).memβ ?_
  have h1 := lt .bottom
  have h2 := (T .bottom).at_.le.2
  have h3 := (T .top).at_.le.2
  change w .bottom < 1 - w .top at h1
  linarith

/-- Records of the first walk which match, near the first end of the second walk. -/
theorem match_first (hi : Φ.i = false) {R : ℝ} {w w' : Curve × Curve} {r r' : Curve} (hm : Φ.Match R w w' r r') :
    OrderedMatch (Φ.a.near (Φ.h Φ.a - R)) w.2 w'.2 := by
  obtain ⟨-, z, t, hz, h⟩ := hm
  rw [hi, ite_eq_right Bool.false_ne_true] at h
  obtain ⟨e1, -, e2, -⟩ := h
  have om := (hz Φ.a).1 Φ.s true
  rw [e1, e2]
  exact om

theorem crossV_false (hi : Φ.i = false) (w : Curve × Curve) : crossV Φ w = (Φ.a.outward w.2).through (Φ.W Φ.a) := by
  unfold crossV; rw [hi, ite_eq_right Bool.false_ne_true]

theorem crossV_true (hi : Φ.i = true) (w : Curve × Curve) : crossV Φ w = Φ.cross (wallC Φ default) := by
  unfold crossV; rw [ite_eq_left hi]

/-- The crossing read from the record of a good first walk. -/
theorem crossV_facts (H : Geo Φ) (hb : ¬Boxed Φ.i Φ.a Φ.u) (hy : Before Φ y) :
    (crossV Φ (Φ.view x y).1).finish ∈ Φ.W Φ.a ∧ (crossV Φ (Φ.view x y).1).trace ⊆ Zn Φ Φ.a := by
  obtain ⟨θ, ω, E, h1, -⟩ := wall_front H hb hy x
  have cF : ContinuousOn (dir true Φ.a (eta Φ.i Φ.s y).run) I := dir_cont (N11_3Fin.run_cont _)
  obtain ⟨-, p2, -⟩ := pieces_at H cF E (out_true _ _)
  have h2 : crossV Φ (Φ.view x y).1 = seg (dir true Φ.a (eta Φ.i Φ.s y).run) θ ω := (congrArg Prod.fst h1).symm.trans p2
  rw [h2]
  refine ⟨by rw [(seg_ends cF E.memθ E.mem).2]; exact E.at_w, fun q hq => ?_⟩
  obtain ⟨u, hu, rfl⟩ := (seg_mem cF E.memθ E.mem E.le.2).1 hq
  exact E.near u ⟨E.le.1.trans hu.1, hu.2⟩

/-- Records of the first walk which match have the same crossing. -/
theorem wall_match (H : Geo Φ) (hb : ¬Boxed Φ.i Φ.a Φ.u) {y y' x' : Curve} (hy : Before Φ y) (hy' : Before Φ y') {R : ℝ} (hR : 40 * Φ.L ≤ R)
    {r r' : Curve} (hm : Φ.Match R (Φ.view x y).1 (Φ.view x' y').1 r r') : crossV Φ (Φ.view x y).1 = crossV Φ (Φ.view x' y').1 := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [crossV_true hi, crossV_true hi]
  have ha : ∀ c : Curve, Φ.a.outward c = c.rev := fun c => by unfold Strand.a; rw [hi]; rfl
  have om := orderedMatch_rev (rec_simple (x := x) H hi hy) (rec_simple (x := x') H hi hy') (match_first hi hm)
  rw [← ha, ← ha] at om
  obtain ⟨a2, a3⟩ := crossV_facts (x := x) H hb hy
  obtain ⟨b2, -⟩ := crossV_facts (x := x') H hb hy'
  rw [crossV_false hi] at a2 a3 b2 ⊢
  rw [crossV_false hi]
  exact split_match (H.W_closed _) a2 b2 (a3.trans (near_mono (by linarith))) om

end IGBlueprint.Lib.N11_4Sdp
