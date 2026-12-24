import IGBlueprint.Lib.N11_4SgeSec
import IGBlueprint.Lib.N11_4ScaCnt

/-!
# Node 11.4, `CarryStep`: the kernels of the two walks

`upK`, `upK_eq`: the law of the first walk beside `x`, Borel in `x`. `beK`, `down_law`: the law of the second walk given `(x, y)`, Borel in the pair;
almost every pair is in the Borel set `GoodN`: the remaining wall has at most `n` marks and is nowhere positive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sca

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N7_4 IGBlueprint.Lib.N11_4Sge
open IGBlueprint.Lib.N7_3Fin (ae_regular' first)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

variable {k : ℝ} {s : Side} {u : Wall} {x y : Curve}

/-- The picture beside `x`, Borel in both curves. -/
theorem meas_pic2 (s : Side) : Measurable fun z : Curve × Curve => pic s z.1 z.2 :=
  measurable_curry_comp (f := N42_1RecordOperations.mapCurve) N42_1RecordOperations.measurable_mapCurve
    ((measurable_wallChart s).comp measurable_fst) measurable_snd

attribute [local irreducible] turnC upC remF pic secK inp

theorem sampler (hk : ordinary k) (s : Side) : Sampler sampleStage :=
  (h73 hk s (Wall.constant 0) ⟨fun i => i.elim0, fun i => i.elim0⟩).1

/-! ### The first walk -/

/-- The law of the first walk beside `q.1`. -/
def upK (k : ℝ) (hk : 0 < k) (s : Side) (u : Wall) (q : Curve × Curve) : Measure Curve := (upC k hk s (inSideCode s (u, q.1))).map (pic s q.1)

theorem meas_upK (hk : ordinary k) (s : Side) (u : Wall) : Measurable (upK k hk.1 s u) := by
  have S := sampler hk s
  have h0 : Measurable fun q : Curve × Curve => inSideCode s (u, q.1) := (measurable_inSideCode s).comp (measurable_const.prodMk measurable_fst)
  have h1 : Measurable fun q : Curve × Curve => upC k hk.1 s (inSideCode s (u, q.1)) := (meas_upC hk.1 s S).comp h0
  have h2 : ∀ q : Curve × Curve, IsProbabilityMeasure (upC k hk.1 s (inSideCode s (u, q.1))) := fun q => prob_upC hk.1 s S _
  have h3 : Measurable fun z : (Curve × Curve) × Curve => (z.1.1, z.2) := measurable_fst.fst.prodMk measurable_snd
  exact meas_map_ker (Ψ := fun z : (Curve × Curve) × Curve => pic s z.1.1 z.2) h1 h2 ((meas_pic2 s).comp h3)

theorem prob_upK (hk : ordinary k) (s : Side) (u : Wall) (q : Curve × Curve) : IsProbabilityMeasure (upK k hk.1 s u q) := by
  have h1 : IsProbabilityMeasure (upC k hk.1 s (inSideCode s (u, q.1))) := prob_upC hk.1 s (sampler hk s) _
  unfold upK
  exact prob_map (meas_pic s q.1)

/-- The picture of one arc beside `x`. -/
theorem up_ae (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) :
    ∀ᵐ c ∂upLaw k s (u.inSide (incident x s.sign)), pic s x c = c.map (incident x s.sign).chart := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  have eu : upLaw k s (u.inSide (incident x s.sign)) = upC k hk.1 s (u.inSide (incident x s.sign)) := (upC_eq hk hv).symm
  rw [eu]; exact (upC_chord hk hv).mono fun c hc => pic_eq hx hc.1.2.2

theorem up_aem (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) :
    AEMeasurable (fun c : Curve => c.map (incident x s.sign).chart) (upLaw k s (u.inSide (incident x s.sign))) :=
  (meas_pic s x).aemeasurable.congr (up_ae hk hu hx)

theorem upK_eq (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) :
    upK k hk.1 s u (x, y) = (upLaw k s (u.inSide (incident x s.sign))).map fun c => c.map (incident x s.sign).chart := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  have eu : upLaw k s (u.inSide (incident x s.sign)) = upC k hk.1 s (u.inSide (incident x s.sign)) := (upC_eq hk hv).symm
  rw [← Measure.map_congr (up_ae hk hu hx), eu]
  unfold upK
  rw [show inSideCode s (u, (x, y).1) = u.inSide (incident x s.sign) from inSideCode_eq hu hx.1 hx.2.1 hx.2.2]

theorem up_law (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) : (bufferedWalks k s u x).map Prod.fst = upK k hk.1 s u (x, y) := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  have mT := transport_aemeasurable hk hv (h73 hk) hx.1 hx.2.1 hx.2.2
  have mc := up_aem hk hu hx
  rw [upK_eq hk hu hx]
  unfold bufferedWalks
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mT]
  unfold N11_4Strokes.upLaw at mc ⊢
  rw [AEMeasurable.map_map_of_aemeasurable mc measurable_fst.aemeasurable]
  rfl

/-! ### The second walk -/

/-- The law of the second walk given the pair `(x, y)`. -/
def beK (k : ℝ) (hk : 0 < k) (s : Side) (u : Wall) (q : Curve × Curve) : Measure Curve := (secK k hk s (inp s u q)).map (pic s q.1)

theorem beK_eq (hk : 0 < k) (s : Side) (u : Wall) (x y : Curve) : beK k hk s u (x, y) = besK k hk s u x y := rfl

theorem meas_beK (hk : ordinary k) (s : Side) (u : Wall) : Measurable (beK k hk.1 s u) := by
  have S := sampler hk s
  have h1 : Measurable fun q : Curve × Curve => secK k hk.1 s (inp s u q) := (meas_secK hk.1 s S).comp (meas_inp s u)
  have h2 : ∀ q : Curve × Curve, IsProbabilityMeasure (secK k hk.1 s (inp s u q)) := fun q => prob_secK hk.1 s S _
  have h3 : Measurable fun z : (Curve × Curve) × Curve => (z.1.1, z.2) := measurable_fst.fst.prodMk measurable_snd
  exact meas_map_ker (Ψ := fun z : (Curve × Curve) × Curve => pic s z.1.1 z.2) h1 h2 ((meas_pic2 s).comp h3)

theorem prob_beK (hk : ordinary k) (s : Side) (u : Wall) (q : Curve × Curve) : IsProbabilityMeasure (beK k hk.1 s u q) := by
  have h1 : IsProbabilityMeasure (secK k hk.1 s (inp s u q)) := prob_secK hk.1 s (sampler hk s) _
  unfold beK
  exact prob_map (meas_pic s q.1)

/-- Walls which are nowhere positive, with at most `n` marks. -/
def LowW (n : ℕ) : Set Wall := {w | w.valid ∧ (∀ i, w.diff i ≠ 0) ∧ w.steps.length ≤ n ∧ ∀ r, 0 ≤ r → w.val r ≤ 0}

theorem meas_lowW (n : ℕ) : MeasurableSet (LowW n) := by
  have h1 : MeasurableSet {w : Wall | w.steps.length ≤ n} := (N42_1ListCode.measurable_length.comp measurable_wall_steps) measurableSet_Iic
  have h2 := measurableSet_remainingOK (Wall.constant (-1))
  have e : LowW n = {w : Wall | w.steps.length ≤ n} ∩ {w : Wall | (w.valid ∧ ∀ i, w.diff i ≠ 0) ∧ RemainingOK (Wall.constant (-1)) w} := by
    have hb : ¬ (Wall.constant (-1)).endsOK := fun h => by have : (0 : ℝ) ≤ -1 := h.1; linarith
    have hc : ¬ ∀ x : ℝ, 0 ≤ x → 0 ≤ (Wall.constant (-1)).val x := fun h => by
      have h3 := h 0 le_rfl
      have h4 : (Wall.constant (-1)).val 0 = -1 := by unfold Wall.val Wall.constant; exact add_zero _
      rw [h4] at h3; linarith
    ext w
    exact ⟨fun h => ⟨h.2.2.1, ⟨h.1, h.2.1⟩, fun h => (hb h).elim, fun h => (hb h).elim, h.2.2.2, fun h => (hc h).elim⟩,
      fun h => ⟨h.2.1.1, h.2.1.2, h.1, h.2.2.2.2.1⟩⟩
  rw [e]; exact h1.inter h2

/-- The good pairs, with a bound on the remaining wall. -/
def GoodN (s : Side) (u : Wall) (n : ℕ) : Set (Curve × Curve) := GoodB s u ∩ (fun q => remCode s (inp s u q)) ⁻¹' LowW n

theorem meas_GoodN (s : Side) (u : Wall) (n : ℕ) : MeasurableSet (GoodN s u n) :=
  (meas_GoodB s u).inter (((measurable_remCode s).comp (meas_inp s u)) (meas_lowW n))

theorem side_len (u : Wall) (p : Pocket) : (u.inSide p).steps.length = u.steps.length := List.length_map _

theorem fin_walks (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) : IsFiniteMeasure (bufferedWalks k s u x) := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  obtain ⟨-, hbuf⟩ := bufferedWalks_eq_map hk hu (h73 hk) hx.1 hx.2.1 hx.2.2
  have := (h73 hk s _ hv).2.1
  rw [hbuf]; infer_instance

/-- **The law of the second walk, with one bound for all remaining walls.** -/
theorem down_law (hk : ordinary k) (hu : u.valid) (hx : FreeChord s x) [IsFiniteMeasure (bufferedWalks k s u x)] :
    ∀ᵐ y ∂(bufferedWalks k s u x).map Prod.fst, (x, y) ∈ GoodN s u (4 * u.steps.length + 4) ∧
      (bufferedWalks k s u x).condKernel y = beK k hk.1 s u (x, y) := by
  have hv := inSide_valid_of_free hu hx.1 hx.2.1 hx.2.2
  obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu (h73 hk) hx.1 hx.2.1 hx.2.2
  obtain ⟨S, hP, hgood, -⟩ := h73 hk s _ hv
  have := hP
  have hp : IsProbabilityMeasure (bufferedWalks k s u x) := by rw [hbuf]; exact (Measure.isProbabilityMeasure_map_iff haem).2 hP
  have mG : MeasurableSet {y : Curve | (x, y) ∈ GoodN s u (4 * u.steps.length + 4)} := measurable_prodMk_left (meas_GoodN s u _)
  have hG : ∀ᵐ y ∂(bufferedWalks k s u x).map Prod.fst, (x, y) ∈ GoodN s u (4 * u.steps.length + 4) := by
    refine (ae_map_iff measurable_fst.aemeasurable mG).2 ?_
    rw [hbuf]
    refine (ae_map_iff haem (measurable_fst mG)).2 ?_
    have hr := ae_regular' hk (Eventually.of_forall fun _ => hv) (first (s := s) hk hv)
    filter_upwards [hgood, hr] with h hg hR
    refine ⟨good_pass hu hx hg.1, ?_⟩
    obtain ⟨g1, -⟩ := good_arc hg.1
    show remCode s (inp s u (x, _)) ∈ LowW _
    rw [inp_eq hu hx g1.2.1 g1.1, rem_of_good hg.1]
    have hd := hg.1.2.2.2.2.2.2.1
    refine ⟨hd.1, hd.2.1, ?_, hg.1.2.2.2.2.2.2.2⟩
    have h1 := rem_len (p := upPass k s (u.inSide (incident x s.sign)) h) hk hv hR
    rwa [show (upPass k s (u.inSide (incident x s.sign)) h).data.steps.length = u.steps.length from side_len _ _] at h1
  filter_upwards [hG, second_law hk hu hx] with y h1 h2
  refine ⟨h1, ?_⟩
  rw [h2.2, beK_eq, besK_eq hk hx h2.1]

/-- At a good pair the law of the second walk is the picture of one pass. -/
theorem down_ae (hk : ordinary k) (hx : FreeChord s x) (hG : (x, y) ∈ GoodB s u) :
    AEMeasurable (fun c : Curve => c.map (thr s x (back s (x, y)))) (upLaw k s.opp (remF s (inp s u (x, y)))) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hG
  have hv : (remF s (inp s u (x, y))).valid := by unfold remF; rw [flipCode_eq h2.1]; exact Wall.valid_flip h2.1
  have e : upLaw k s.opp (remF s (inp s u (x, y))) = upC k hk.1 s.opp (remF s (inp s u (x, y))) := (upC_eq hk hv).symm
  have m := (meas_pic s x).comp (meas_turnC' s (back s (x, y)))
  refine m.aemeasurable.congr ?_
  rw [e]
  exact (upC_chord hk hv).mono fun c hc => pic_turn hx (by unfold inp at h1; exact h1) hc.1.2.2

end IGBlueprint.Lib.N11_4Sca
