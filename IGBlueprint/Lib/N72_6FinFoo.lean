import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N72_3FinNulSpl
import IGBlueprint.Lib.N72_5FinNul
import IGBlueprint.Lib.N72_4FinAsm
import IGBlueprint.Lib.N72_6FinText

/-!
# Node 72.6: the foot is an inner point

`rimD`: the turns which the chart at the collision takes to the circle, read from the record; it is measurable and, by 72.5, null. `meetD`: 72.3's `MeetStep` with this
set as a second exceptional set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N35_2Fin (visitStop recordStop_visitStop sib_atCut sib_refl)
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N60_4Fin (turnBy turnBy_pt turnBy_cont)
open _root_.IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N72_3Fin hiding banks shape markedWord markedLaw ConeCollision collisionTime oriented reflected reverseDriver Statement
open InteractingSLE.Sec2.Assembly (enc)

variable {p : ConeProfile} {r : Radial}

/-- The turns which go to the circle. -/
def rimD : Set (Rec × ℝ) := {z | ‖invM (pth z.1) z.1.1 (cis (ang z))‖ = 1}

theorem measurableSet_rimD : MeasurableSet rimD := by
  have hg : Measurable fun z : Rec × ℝ => pth z.1 := measurable_pth.comp measurable_fst
  have ht : Measurable fun z : Rec × ℝ => z.1.1 := measurable_fst.comp measurable_fst
  have hc : Continuous cis := by unfold cis; fun_prop
  have ha : Measurable ang := (measurable_decodeAngle_eval.comp ((OneStrong.measurable_enc.comp hg).prodMk ht)).add (measurable_snd.const_mul _)
  exact measurableSet_eq_fun (measurable_invM hg ht (hc.measurable.comp ha)).norm measurable_const

/-- The set at the record of a path. -/
theorem mem_rimD (hA : AllGen r.W) (a : CircleWord) (t : ℝ≥0) {y : ℝ} : (r.record a t, y) ∈ rimD ↔ ‖bd r t y‖ = 1 := by
  set g : ℝ≥0 → ℝ := fun s => r.W (min t s) with hg
  have hc : Continuous g := hA.cont.comp (continuous_const.min continuous_id)
  have he : ∀ s ≤ t, g s = r.W s := fun s hs => by simp only [hg, min_eq_right hs]
  have hp : pth (r.record a t) = g := rfl
  have hr : radialInv g t = radialInv r.W t := N23_1.radialInv_eq_of_prefix fun s hs => he s hs
  have h1 : ang (r.record a t, y) = r.W t + 2 * π * y := by
    unfold ang
    rw [hp, decodeAngle_enc hc]
    show g t + _ = _
    rw [he t le_rfl]
  have h2 : invM g t (cis (r.W t + 2 * π * y)) = bd r t y := by
    rw [invM_eq hc (by rw [hr]; exact (hA.gen0 t).1), hr]; rfl
  show ‖invM (pth (r.record a t)) t (cis (ang (r.record a t, y)))‖ = 1 ↔ _
  rw [h1, hp, h2]

theorem chart_bd (r : Radial) (t : ℝ≥0) (y : ℝ) : chartAt r t (ConeCollision.raw (realPt y)) = pt (bd r t y) := by
  rw [show realPt y = pt (y : ℂ) from rfl, raw_pt]
  show pt (r.inv t (cis (r.W t) * _)) = pt (radialInv r.W t _)
  congr 2
  show cis (r.W t) * Complex.exp (fullTurn * Complex.I * (y : ℂ)) = _
  unfold cis fullTurn
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- It is null when the circle is harmonic-null. -/
theorem rim_null (hA : AllGen r.W) {a : CircleWord} {t : ℝ≥0} (h : N72_5Fin.harmonicNullIn (chartAt r t) (frontier disc)) :
    volume {y | (r.record a t, y) ∈ rimD} = 0 := by
  refine measure_mono_null (fun y hy => ?_) (N72_4Fin.null_turns (f := chartAt r t) (E := frontier disc) h)
  show chartAt r t (ConeCollision.raw (realPt y)) ∈ frontier disc
  rw [chart_bd, N72_5Fin.frontier_disc_eq]
  exact ⟨_, mem_sphere_zero_iff_norm.2 ((mem_rimD hA a t).1 hy), rfl⟩

/-- A turn which does not go into the disc is in it. -/
theorem rim_mem (hA : AllGen r.W) {a : CircleWord} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R : Curve} (h : Old r t E W X R) {y : ℝ}
    (hy : coneProjection (E (realPt y)) ∉ disc) : (r.record a t, y) ∈ rimD := by
  rw [mem_rimD hA]
  rw [h.cone_lap] at hy
  have h1 : bd r t y ∈ closure D := by
    obtain ⟨a, -, b, -⟩ := hA.gen0 t
    have hs : radialDomain r.W t ⊆ D := by
      rw [(hA.gen0 t).2.2.2.2.2]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    exact closure_mono hs (b.image_eq ▸ a.image_closure (mem_image_of_mem _ (cis_cl _)))
  have h2 : ‖bd r t y‖ ≤ 1 := by
    rw [D, closure_ball _ one_ne_zero] at h1; exact mem_closedBall_zero_iff.1 h1
  exact h2.antisymm (not_lt.1 fun h3 => hy ⟨_, mem_ball_zero_iff.2 h3, rfl⟩)

/-- **The two bands at the collision**; the foot is not a contact of the old band and it is an inner point. (ADAPTED COPY of `N72_3Fin.meetStep`.) -/
theorem meetD (h42 : N72_2Fin.Open42_2L) (sR : RootStep) (sS : SoundStep) (sO : OldStep) : ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
    ∃ E W X R Y Z q V, Old r (T p r) E W X R ∧ Root p.K (p.r = p.a₀) (r.rest (T p r)) Y Z q V ∧ E (realPt q) ∉ (W .left).trace ∧
      coneProjection (E (realPt q)) ∈ disc := by
  intro p hp
  obtain ⟨D₀, hD₀, hO₀⟩ := sO p hp
  obtain ⟨D, hD, hO⟩ : ∃ D : Set (Rec × ℝ), MeasurableSet D ∧ ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
      volume {y | (r.record (markedWord p) (T p r), y) ∈ D} = 0 ∧ ∃ E W X R, Old r (T p r) E W X R ∧
        ∀ y ∈ Icc (-1 : ℝ) 0, E (realPt y) ∈ (W .left).trace ∨ coneProjection (E (realPt y)) ∉ disc → (r.record (markedWord p) (T p r), y) ∈ D := by
    refine ⟨D₀ ∪ rimD, hD₀.union measurableSet_rimD, ?_⟩
    filter_upwards [hO₀, sS p hp, N72_5Fin.nullStep h42 p hp] with r k1 k2 k3 hf
    obtain ⟨k4, E, W, X, R, k5, k6⟩ := k1 hf
    refine ⟨measure_union_null k4 (rim_null k2.gen (k3 hf)), E, W, X, R, k5, fun y hy h => ?_⟩
    rcases h with h | h
    · exact Or.inl (k6 y hy h)
    · exact Or.inr (rim_mem k2.gen k5 h)
  obtain ⟨Q, hQ, hac, hR⟩ := sR p.K p.c (-p.b / √p.K) hp.1.1 (crit_le hp) hp.2.2
  have hP := prob_rad hp
  have ho := marked_ordered hp.1
  have hlife : ∀ᵐ r ∂rad p, r.life = ⊤ := (sS p hp).mono fun r h => h.life
  have hk : ¬ (markedWord p).killed := fun hk => by
    have h1 := ae_radial_valid_all (μ := -p.b / √p.K) (hK0 hp) ho
    obtain ⟨r, h2, h3⟩ := (hlife.and h1).exists
    have := h3.2.2 hk
    rw [h2] at this
    exact ENNReal.top_ne_zero this
  obtain ⟨N₀, hN₁, hN₂, hN₃⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have hS := ae_sol hp hlife
  let R : Set Rec := {z | Fsd p.c z.2.2 ∧ volume {y | (z, y) ∈ D} = 0}
  let N : Set (Rec × Radial) := {x | (x.1, Q (nor p.c x.2)) ∈ D ∨ nor p.c x.2 ∈ N₀}
  have hN : MeasurableSet N :=
    ((measurable_fst.prodMk (hQ.comp ((measurable_nor _).comp measurable_snd))) hD).union (((measurable_nor _).comp measurable_snd) hN₂)
  have h0 : ∀ z ∈ R, ∀ᵐ f ∂radial p.K (-p.b / √p.K) z.2.2, (z, f) ∉ N := by
    rintro z ⟨h1, h2⟩
    have hs : MeasurableSet {f : Radial | (z, Q f) ∉ D ∧ f ∉ N₀} := ((measurable_const.prodMk hQ) hD).compl.inter hN₂.compl
    refine (nor_ae (hK0 hp) (N72_3Fin.low hp) h1 hs ?_).mono fun f hf => not_or.2 hf
    have h3 := hac h2
    replace h3 := (Measure.map_apply hQ (measurable_prodMk_left hD)).symm.trans h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3, measure_eq_zero_iff_ae_notMem.1 hN₃] with f h4 h5 using ⟨h4, h5⟩
  have hM : ∀ᵐ r ∂rad p, ∀ n : ℕ, (visitStop (meets p) 0 0 n r : ℝ≥0∞) < r.life → r.record (markedWord p) (visitStop (meets p) 0 0 n r) ∈ R →
      (r.record (markedWord p) (visitStop (meets p) 0 0 n r), r.rest (visitStop (meets p) 0 0 n r)) ∉ N := by
    rw [ae_all_iff]
    intro n
    have hτ : RecordStop (rad p) Radial.past (visitStop (meets p) 0 0 n) := recordStop_visitStop (obs_meets p) (hS.mono fun r h => h.meets_cont) 0 zero_le
    have h2 := (radialMarkov_all (μ := -p.b / √p.K) (hK0 hp) ho _ hτ).2
    have hP' : IsProbabilityMeasure (radial p.K (-p.b / √p.K) (markedWord p)) := hP
    exact ae_imp_of_ae_restrict (giv_out h2 hN h0)
  filter_upwards [hO, hS, sS p hp, hM, ae_radial_live_cuts (μ := -p.b / √p.K) (hK0 hp) ho hk] with r a1 a2 a3 a4 a5 hf
  obtain ⟨b1, E, W, X, R', b2, b3⟩ := a1 hf
  obtain ⟨n, hn⟩ := exists_nat_ge (T p r)
  have a6 := a4 n (by rw [a3.life]; exact ENNReal.coe_lt_top)
  rw [a2.visit_eq a3.fuse hn] at a6
  have hd : Fsd p.c (r.atCut (markedWord p) (T p r)) := fsd_cut (a5.2.2 _ (by rw [a3.life]; exact le_top)) hf
  obtain ⟨c1, c2⟩ := not_or.1 (a6 ⟨hd, b1⟩)
  have c3 : ∃ Y Z V, Root p.K (p.c = crit p.K) (nor p.c (r.rest (T p r))) Y Z (Q (nor p.c (r.rest (T p r)))) V := by
    by_contra h; exact c2 (hN₁ h)
  obtain ⟨Y, Z, V, c4⟩ := c3
  rw [crit_iff hp] at c4
  have hw : Whole r := ⟨a3.life, a3.valid, a3.zero, a3.cont⟩
  have hA' : AllGen (r.rest (T p r)).W := N28_1Fin.allGen_shift a3.gen _
  have hC : r.rest (T p r) ∈ Cset := ⟨a2.contW.comp (continuous_const.add continuous_id), fun i => (a2.contV i).comp (continuous_const.add continuous_id)⟩
  have c5 := c4.foot
  refine ⟨E, W, X, R', Y, Z, _, V, b2, c4.turn (N61_2Fin.whole_rest hw a3.gen _) hA' hC, fun h => c1 (b3 _ ⟨c5.1.le, c5.2.le⟩ (Or.inl h)), ?_⟩
  by_contra h
  exact c1 (b3 _ ⟨c5.1.le, c5.2.le⟩ (Or.inr h))

end IGBlueprint.Lib.N72_6Fin
