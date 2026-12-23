import IGBlueprint.Lib.N11_4ScaVal
import IGBlueprint.Lib.N11_4ScaKer
import IGBlueprint.Lib.N11_4SgeRoot

/-!
# Node 11.4: `CarryStep`

`carryStep_true`: the first walk is a pass along the wall in the pocket beside the middle. `carryStep_false`: the second walk is a pass along the turned
remaining wall, between the first walk and the middle, read from the top.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sca

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdp
open IGBlueprint.Lib.N11_4Sge (GoodB thr back remF inp middle_free side_eq)
open IGBlueprint.Lib.N11_4Sda (pch Beside)
open IGBlueprint.Lib.N11_4Strokes (upLaw)
open IGBlueprint.Lib.N9_3Fin (Rim)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)
open IGBlueprint.Lib.N10_9Fin (tip)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {A : Scheme} {Φ : Strand A} {x y : Curve}

/-! ### The first walk -/

theorem carry₁ (hk : ordinary Φ.k) (hp : Φ.p.valid) (hi : Φ.i = true) (hx : Middle x) {B : ℝ} (hB : ∀ r, |Φ.u.val r| ≤ B) :
    Carry Φ Φ.u.steps.length B (upK Φ.k hk.1 Φ.s Φ.u (x, y)) x y (Φ.u.inSide (incident x Φ.s.sign)) (pch Φ.s x) (pch Φ.s x '' half) := by
  have fx := middle_free hx Φ.s
  have hu : Φ.u.valid := hp.1 Φ.s
  have ec : chartSide Φ.i Φ.s = Φ.s := by unfold chartSide; rw [hi]; rfl
  have ew : wv Φ.i Φ.a Φ.u = Φ.a.wallValue Φ.u := by unfold wv; rw [ite_eq_left hi]
  have ea : Φ.a = .bottom := by unfold Strand.a; rw [hi]; rfl
  refine ⟨lane₁ hi hx, fun h => Bool.noConfusion (hi.symm.trans h), inSide_valid_of_free hu fx.1 fx.2.1 fx.2.2, ?_, ?_, ⟨(side_len _ _).le, fun r _ => side_bound hu hx _ hB r⟩,
    ?_, fun ρ hd _ => ?_, fun ρ hd r hr hn => ?_⟩
  · rw [ec]; exact up_aem hk hu fx
  · rw [ec]; exact upK_eq hk hu fx
  · rw [ew, ea]; rfl
  · rw [ec, ew]; exact val₁ hp hx hd Φ.a
  · rw [ec] at hn ⊢
    refine ⟨fun _ => by rw [ew]; exact (val₁ hp hx hd Φ.a).1 r hr hn, fun h => (h ?_).elim⟩
    rw [N10_7Fin.closure_ray, ← (N11_4Sdo.pch_rim hx Φ.s).1]
    exact mem_image_of_mem _ (N11_4Sdo.ray_rim (N11_4Sdj.bp_ray hr))

/-- **`CarryStep` for the first walk.** -/
theorem carryStep_true : CarryStep true := by
  intro k hk p hp h1 s
  obtain ⟨B, -, hB⟩ := val_bound (p.wall s)
  refine ⟨(p.wall s).steps.length, B, ⟨upK k hk.1 s (p.wall s), meas_upK hk s _⟩, ⟨prob_upK hk s _⟩, ?_⟩
  intro A L D C J₀ J₁ D₀ D₁ _ _ _ _
  refine ⟨univ, MeasurableSet.univ, fun x hx => Eventually.of_forall fun y => ⟨trivial, ?_⟩, fun q _ hq => ?_⟩
  · refine Eq.trans ?_ (up_law (y := y) hk (hp.1 s) (middle_free hx.1 s))
    unfold Strand.run
    rw [ite_eq_left rfl]
    exact congrArg (Measure.map Prod.fst) (side_eq (Φ := ⟨k, p, L, true, s, C, D, J₀, J₁, D₀, D₁⟩) h1 x)
  · exact ⟨_, _, _, carry₁ (Φ := ⟨k, p, L, true, s, C, D, J₀, J₁, D₀, D₁⟩) (y := q.2) hk hp rfl hq.1 hB⟩

/-! ### The second walk -/

theorem beside_of (hu : Φ.u.valid) (hx : FreeChord Φ.s x) (hG : (x, y) ∈ GoodB Φ.s Φ.u) :
    Beside Φ.s Φ.u x y (back Φ.s (x, y)) (remCode Φ.s (inp Φ.s Φ.u (x, y))) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hG
  have ha : FreeChord Φ.s.opp (back Φ.s (x, y)) := h1
  obtain ⟨-, a1, -, -, -, -, -, a2, -⟩ := incident_side_of_free ha.1 ha.2.1 ha.2.2
  have ei : (inp Φ.s Φ.u (x, y)).1 = Φ.u.inSide (incident x Φ.s.sign) := inSideCode_eq hu hx.1 hx.2.1 hx.2.2
  have h4 := h2.2.2
  rw [ei] at h4
  refine ⟨ha.2.1, ha.1, ?_, a1, a2, (mapCurve_free hx.1 hx.2.1 hx.2.2 ha.2.1.2.2).symm.trans h3, h2.1, h2.2.1, h4⟩
  exact disjoint_left.2 fun p hp ⟨r, hr, e⟩ => disjoint_left.1 ha.2.2 (show realPt r ∈ (back Φ.s (x, y)).trace from e ▸ hp) hr

/-- The value of the wall at its first end, read close to it. -/
theorem bottom_of {φ : SphereMap} {t : Side} {w : Wall} {e : End} {ρ c : ℝ} (hw : w.valid) (hf : ContinuousOn φ (closure half)) (h0 : φ (pt 0) = tip e)
    (h : ∀ r : ℝ, 0 < r → φ (bp t r) ∈ e.near ρ → w.val r = c) : w.bottom = c := by
  have hc : Continuous fun r => φ (bp t r) := hf.comp_continuous (bp_cont _) fun _ => realPt_mem _
  have hz : φ (bp t 0) ∈ e.near ρ := by
    rw [show bp t 0 = pt 0 by unfold bp; rw [mul_zero, realPt_zero], h0]; exact N12_2Fin.tip_near e ρ
  obtain ⟨b, hb, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually ((N10_9Fin.isOpen_near _ _).mem_nhds hz)) :
    {r | φ (bp t r) ∈ e.near ρ} ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨z, hz, -, h2⟩ := val_again w 0 finite_empty hb
  rw [← wall_zero hw, ← h2]
  exact h z hz.1 (h1 hz)

theorem carry₂ (hk : ordinary Φ.k) (hp : Φ.p.valid) (hi : Φ.i = false) (hL : 0 < Φ.L) (hD : Φ.p.clearEnds (Φ.D - 40 * Φ.L)) (hx : Middle x) {B : ℝ}
    (hb : 0 ≤ B) (hB : ∀ r, |Φ.u.val r| ≤ B) {n : ℕ} (hG : (x, y) ∈ GoodN Φ.s Φ.u n) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) :
    Carry Φ n B (beK Φ.k hk.1 Φ.s Φ.u (x, y)) x y (remCode Φ.s (inp Φ.s Φ.u (x, y))).flip (thr Φ.s x (back Φ.s (x, y)))
      (thr Φ.s x (back Φ.s (x, y)) '' half) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  have fx := middle_free hx Φ.s
  have hu : Φ.u.valid := hp.1 Φ.s
  have BB := beside_of hu fx g1
  have ec : chartSide Φ.i Φ.s = Φ.s.opp := by unfold chartSide; rw [hi]; rfl
  have ee : eta Φ.i Φ.s y = y := by unfold eta; rw [hi]; rfl
  have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
  have ew : wv Φ.i Φ.a Φ.u = max 0 (-Φ.a.wallValue Φ.u) := by unfold wv; rw [ite_eq_right hn]
  have eb : N11_4Sde.Boxed Φ.i Φ.a Φ.u ↔ Φ.a.wallValue Φ.u < 0 := by unfold N11_4Sde.Boxed; rw [ite_eq_right hn]
  have er : remF Φ.s (inp Φ.s Φ.u (x, y)) = (remCode Φ.s (inp Φ.s Φ.u (x, y))).flip := flipCode_eq g2
  have La := lane₂ hi hx BB hy.1 hy.2.1
  have hT : thr Φ.s x (back Φ.s (x, y)) '' Rim Φ.s.opp = y.trace := by
    have h1 := La.wall
    rw [ec, ee] at h1
    have h2 := congrArg Curve.trace h1
    rwa [N19_2.trace_map_eq (by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _) La.chart.2, N10_7Fin.rim_trace, N12_2Fin.out_trace] at h2
  have hv : (remCode Φ.s (inp Φ.s Φ.u (x, y))).flip.valid := Wall.valid_flip g2
  refine ⟨La, fun _ => hy, hv, ?_, ?_, bdd₂ hp hx BB hb hB g4, ?_, fun ρ hd h => ?_, fun ρ hd r hr h => ?_⟩
  · rw [ec, ← er]; exact down_ae hk fx g1
  · rw [ec, ← er, beK_eq]; exact N11_4Sge.besK_eq hk fx g1
  · have hh : Φ.D ≤ Φ.C.shieldHeight Φ.L Φ.D Φ.a :=
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)).trans (le_max_left _ _)
    have hd : Φ.p.clearEnds (Φ.C.shieldHeight Φ.L Φ.D Φ.a - 40 * Φ.L) := N11_4Sdj.clear_mono hD (by linarith)
    rw [ew]
    refine bottom_of (t := Φ.s.opp) hv La.chart.2 (La.launch.trans (N11_4Sdj.turn_zero Φ.a))
      (val₂ hp hx BB g5 hd Φ.a (fun h => ?_) hT).1
    have h3 := (hy.2.2.1 Φ.a h.le).1
    rwa [N12_2Fin.out_trace] at h3
  · rw [ec, ew]
    exact val₂ hp hx BB g5 hd Φ.a (fun h1 => by have := h (eb.2 h1); rwa [ee] at this) hT
  · rw [ec] at h ⊢
    rw [ew]
    exact read₂' hp hx BB g5 hd Φ.a hr h

/-- **`CarryStep` for the second walk.** -/
theorem carryStep_false : CarryStep false := by
  intro k hk p hp h1 s
  obtain ⟨B, hb, hB⟩ := val_bound (p.wall s)
  refine ⟨4 * (p.wall s).steps.length + 4, B, ⟨beK k hk.1 s (p.wall s), meas_beK hk s _⟩, ⟨prob_beK hk s _⟩, ?_⟩
  intro A L D C J₀ J₁ D₀ D₁ hL hA _ hD
  have mF : MeasurableSet (FirstTest C p L D s) := measurableSet_firstTest hA C s
  refine ⟨GoodN s (p.wall s) (4 * (p.wall s).steps.length + 4) ∩ Prod.snd ⁻¹' FirstTest C p L D s, (meas_GoodN s _ _).inter (measurable_snd mF),
    fun x hx => ?_, fun q hq hx => ?_⟩
  · have se : p.sideKernel k s x = bufferedWalks k s (p.wall s) x := side_eq (Φ := ⟨k, p, L, false, s, C, D, J₀, J₁, D₀, D₁⟩) h1 x
    have hf := fin_walks hk (hp.1 s) (middle_free hx.1 s)
    unfold Strand.pre firstLaw Strand.run
    rw [ite_eq_right Bool.false_ne_true]
    simp only [se]
    filter_upwards [ae_restrict_of_ae (down_law hk (hp.1 s) (middle_free hx.1 s)), ae_restrict_mem mF] with y h2 h3
    refine ⟨⟨h2.1, h3⟩, ?_⟩
    rw [ite_eq_right Bool.false_ne_true]
    exact h2.2
  · exact ⟨_, _, _, carry₂ (Φ := ⟨k, p, L, false, s, C, D, J₀, J₁, D₀, D₁⟩) (y := q.2) hk hp rfl hL hD hx.1 hb hB hq.1 hq.2⟩

/-- **`CarryStep` for both walks.** -/
theorem carryStep (i : Bool) : CarryStep i := by
  cases i
  exacts [carryStep_false, carryStep_true]

end IGBlueprint.Lib.N11_4Sca
