import IGBlueprint.Lib.N7_4FinE
import IGBlueprint.Lib.N7_3FinLaws
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N5_3FinField

/-!
# Node 7.4: the second line, seen from the pocket of the first chord

`hh k s` is the height added to the field for the line on the side `s` of a chord. `inner_line`:
almost surely the line of this height launched from a point of the ray `s` in the field is the line
launched from this point in the field of the pocket of the chord, if the chord misses the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Cls Fit affPull aff_law smp Walk)
open IGBlueprint.Lib.N8_1Fin (Reg)
open IGBlueprint.Lib.N17_2Chart (aff)

/-- The height added for the line on the side `s`. -/
def hh (k : ℝ) (s : Side) : ℝ := -(s.sign * (2 * lp k))

/-- Boundary data with an added height. -/
def up (b : Steps) (c : ℝ) : Steps := ⟨fun y => b.value y + c, b.changes⟩

/-- The boundary data of a word. -/
def base (k : ℝ) (w : Word) : Steps := ⟨w.heights k, w.breaks⟩

theorem base_valid (k : ℝ) (w : Word) : (base k w).valid := N7_3Fin.breaks_valid w k

theorem up_valid {b : Steps} (hb : b.valid) (c : ℝ) : (up b c).valid := fun y hy =>
  (hb y hy).mono fun z hz => by
    show b.value z + c = b.value y + c
    rw [hz]

theorem affPull_one (y : ℝ) (h : HField) : affPull 1 y h = shiftField y h := by
  unfold affPull shiftField coordField
  congr 1
  · funext z; push_cast; ring
  · funext z; simp

/-- **The law of the field with an added height, read from a new root.** -/
theorem law_up {k : ℝ} (hk : 0 < k) {μ : Measure HField} [IsProbabilityMeasure μ]
    {X : HField → HField} {b : Steps} (hb : b.valid) {S : Set ℝ} (hS : S.Finite)
    (h : InteractingSLE.IsGFFWithBoundaryData μ X b.value S)
    (hu : ∃ u, InteractingSLE.IsBoundedHarmonicExtension b.value S u) (c y : ℝ) :
    AEMeasurable (fun g => shiftField y (shift (X g) c)) μ ∧
    μ.map (fun g => shiftField y (shift (X g) c)) = ((up b c).word k y 0).field k := by
  have h1 := N14_1.gff_boundary_shift h c
  obtain ⟨u, hu1, ⟨C, hC⟩, hu3⟩ := hu
  have hu' : InteractingSLE.IsBoundedHarmonicExtension (fun x => b.value x + c) S fun z => u z + c :=
    ⟨fun z hz => (hu1 z hz).add (InnerProductSpace.harmonicAt_const _),
      ⟨C + |c|, fun z hz => (abs_add_le _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => (hu3 x hx).add_const c⟩
  refine ⟨((measurable_shiftField y).comp h1.1).aemeasurable, ?_⟩
  have h2 := aff_law (k := k) hS h1 ⟨_, hu'⟩ (a := 1) (b := y) one_pos (v := (up b c).word k y 0)
    ⟨insert 0 ((fun x => x - y) '' (b.changes : Set ℝ)), ((Finset.finite_toSet _).image _).insert 0,
      fun x hx => by
        rw [mem_insert_iff, not_or] at hx
        rw [heights_value (b := up b c) hk (up_valid hb c) y 0 hx.1 fun h => hx.2 ⟨x + y, h, by ring⟩,
          one_mul, zero_mul, add_zero]
        rfl⟩
  rw [← h2]
  congr 1
  funext g
  rw [affPull_one]

/-- The word of the line of the side `s` launched at `e` in the field of `w`. -/
def oword (k : ℝ) (s : Side) (w : Word) (e : ℝ) : Word := (up (base k w) (hh k s)).word k e 0

theorem oword_law {k : ℝ} (hk : 0 < k) (s : Side) (w : Word) (e : ℝ) :
    (w.field k).map (fun h => shiftField e (shift h (hh k s))) = (oword k s w e).field k := by
  have : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  exact (law_up hk (base_valid k w) (N4_5J.marks_fin w) (N7_1F.gff_word k w)
    ⟨_, N7_1F.mean_spec k w⟩ (hh k s) e).2

theorem measurable_up (c y : ℝ) : Measurable fun h : HField => shiftField y (shift h c) :=
  (measurable_shiftField y).comp (N25_2.measurable_add_fld _)

variable {q : Pocket} {c : Curve}

/-- The word of the line of the side `s` launched at `x₀` in the field of the pocket `q`. -/
def iword (hq : q.ofChord c) (k : ℝ) (s : Side) (w : Word) (x₀ : ℝ) : Word :=
  (up (pst hq w k) (hh k s)).word k x₀ 0

/-- **Lines of words met by a pass** are paths of stages that fit. -/
theorem ae_cls {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : w.ready) (hc : Cls k s w) :
    ∀ᵐ h ∂w.field k, ∃ a : Stage, a.path = graphPath k w h ∧ a ∈ Reg ∧ Fit s w a := by
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec hk hw
  have h4 := N7_3Fin.ae_smp_fit hk hw hc
  rw [← h2] at h4
  have h5 : ∀ᵐ c ∂chordal k w, ∃ a : Stage, a.path = c ∧ a ∈ Reg ∧ Fit s w a := by
    filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c h3 h4
    exact ⟨_, h3.1, h4⟩
  rw [← N15_6.paired_fst hk.1 hw.1] at h5
  exact ae_graph hk.1 hw.1 (Q := fun x => ∃ a : Stage, a.path = x.1 ∧ a ∈ Reg ∧ Fit s w a)
    (ae_of_ae_map measurable_fst.aemeasurable h5)

/-- A line from `x₀` that misses the side opposite to `s` stays in the window of the ray `s`. -/
theorem stay_of_off {s : Side} {x₀ : ℝ} (hx : 0 < s.sign * x₀) {A : Curve} (hA : Line A)
    (ho : Disjoint A.trace s.opp.physicalRay) : Stay s x₀ A := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, A.run t ≠ pole →
      ∃ z : ℂ, z + (x₀ : ℂ) ∈ openSide s ∧ A.run t = pt z := by
    intro t ht hp
    rcases N7_3Fin.closed_cases (hA.sub ⟨t, ht, rfl⟩) with ⟨z, hz, h⟩ | h | ⟨y, h⟩
    · exact ⟨z, .inl (by simpa using (show 0 < z.im from hz)), h.symm⟩
    · exact absurd h hp
    · refine ⟨y, .inr ⟨by simp, ?_⟩, h⟩
      have h2 : ¬ s.sign * y < 0 := fun h' =>
        disjoint_left.1 ho ⟨t, ht, rfl⟩ (by rw [h]; exact N7_3Fin.mem_opp.2 h')
      have : 0 < s.sign * y + s.sign * x₀ := by linarith [not_lt.1 h2]
      simpa [mul_add] using this
  refine ⟨fun t ht => h1 t ⟨ht.1, ht.2.le⟩ (hA.alive t ht), ?_⟩
  by_cases hp : A.run 1 = pole
  · exact .inl hp
  · exact .inr (h1 1 ⟨zero_le_one, le_rfl⟩ hp)

/-- **The second line, seen from the pocket.** -/
theorem inner_line {k : ℝ} (hk : ordinary k) (h41 : Local41 k) {w : Word} (hw : w.ready) {s : Side}
    {e : ℝ} (hoR : (oword k s w e).ready) [IsFiniteMeasure (paired k w)] :
    ∀ᵐ c ∂chordal k w, c.finish = pole → ∀ (q : Pocket) (hq : Side1 s.opp c q) (x₀ : ℝ),
      q.chart (realPt x₀) = realPt e → 0 < s.sign * x₀ → (iword hq.chord k s w x₀).ready →
      Cls k s (iword hq.chord k s w x₀) →
      Measurable (fun h => shiftField x₀ (shift (q.inPocket k h) (hh k s))) ∧
      ((paired k w).condKernel c).map (fun h => shiftField x₀ (shift (q.inPocket k h) (hh k s))) =
        (iword hq.chord k s w x₀).field k ∧
      ∀ᵐ h ∂(paired k w).condKernel c,
        graphPath k (oword k s w e) (shiftField e (shift h (hh k s))) =
          (graphPath k (iword hq.chord k s w x₀)
            (shiftField x₀ (shift (q.inPocket k h) (hh k s)))).map (rel q.chart x₀ e) := by
  have hprob : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  obtain ⟨Φ⟩ := nonempty_fam h41 hoR
  have h1 : ∀ᵐ h ∂w.field k, Φ.good (shiftField e (shift h (hh k s))) ∧
      Line (graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))) := by
    have h := (Φ.ae_good hk.1 hoR.1).and (ae_line hk hoR)
    rw [← oword_law hk.1 s w e] at h
    exact ae_of_ae_map (measurable_up _ _).aemeasurable h
  have h2 : ∀ᵐ x ∂paired k w, Φ.good (shiftField e (shift x.2 (hh k s))) ∧
      Line (graphPath k (oword k s w e) (shiftField e (shift x.2 (hh k s)))) := by
    rw [← N4_1.paired_snd' hk.1 hw.1] at h1
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  have h3 := N6_3Fin.ae_condKernel (Q := fun x => Φ.good (shiftField e (shift x.2 (hh k s))) ∧
      Line (graphPath k (oword k s w e) (shiftField e (shift x.2 (hh k s))))) h2
  have h4 := N6_3Fin.completed_pocket hk hw
  rw [N15_6.paired_fst hk.1 hw.1] at h3 h4
  filter_upwards [h3, h4] with c h3 h4 hfin q hq x₀ hx₀ hx hiR hiC
  have h5 := h4 hfin q hq.chord
  have hqs : q.side = s := by rw [hq.side]; cases s <;> rfl
  have hmem : ∀ {y : ℝ}, 0 < s.sign * (y - 0) → y ∈ q.side.ray := fun {y} hy => by
    rw [hqs]
    show 0 < s.sign * y
    simpa using hy
  have hread : ∀ h : HField, readField k (localCoord q.chart) q.arg (shift h (hh k s)) =
      shift (q.inPocket k h) (hh k s) := fun h => N14_1.inPocket_shift hq.chord k _ h
  obtain ⟨-, u, hu, -⟩ := N4_5PointMean.exists_pointMean hq.chord k w
  obtain ⟨hm, hlaw⟩ := law_up hk.1 (b := pst hq.chord w k) (pst_valid hq.chord w k)
    (N5_3Fin.preimage_finite hq.chord w) h5 ⟨u, hu⟩ (hh k s) x₀
  have hmeas : Measurable fun h => shiftField x₀ (shift (q.inPocket k h) (hh k s)) :=
    (measurable_up _ _).comp h5.1
  refine ⟨hmeas, hlaw, ?_⟩
  have hbase : ∀ y : ℝ, 0 < s.sign * (y - 0) → ∃ v, q.chart (realPt y) = realPt v := by
    intro y hy
    have h6 : q.chart (realPt y) ∈ q.base := ⟨_, ⟨y, hmem hy, rfl⟩, rfl⟩
    rw [hq.base] at h6
    obtain ⟨v, -, hv⟩ := h6
    exact ⟨v, hv.symm⟩
  have h7 := line_eq hk h41 (b := up (base k w) (hh k s)) (b' := up (pst hq.chord w k) (hh k s))
    (up_valid (base_valid k w) _) (up_valid (pst_valid hq.chord w k) _) (x₀ := x₀) (y₀ := e) (e := 0)
    hoR hiR hq.emb (s := s) (by simpa using hx) hbase hx₀ finite_empty
    (fun y _ hy v hv => by
      show q.pocketHeights w k y + _ = w.heights k v + _
      unfold Pocket.pocketHeights
      rw [ite_eq_left (hmem hy)]
      unfold Pocket.atReal
      rw [hv]
      rfl)
    (a := q.arg) hq.chord.2.2.2.2.2.2.2.2.2.1
    (hq.chord.2.2.2.2.2.2.2.2.2.2 x₀ (by rw [hqs]; exact hx)) Φ
    (h := fun h => shift h (hh k s)) (μ := (paired k w).condKernel c)
    (by simp only [hread]; exact hm) (by simp only [hread]; exact hlaw) h3
  have h8 := ae_cls hk hiR hiC
  rw [show (iword hq.chord k s w x₀).field k = _ from hlaw.symm] at h8
  filter_upwards [h7, ae_of_ae_map hm h8] with h h7 h8
  obtain ⟨a, ha, -, hf⟩ := h8
  simp only [hread] at h7
  have h9 : Disjoint (graphPath k (iword hq.chord k s w x₀)
      (shiftField x₀ (shift (q.inPocket k h) (hh k s)))).trace s.opp.physicalRay := by
    rw [← ha]; exact hf.off
  refine h7.2.1 (by have h := hf.simple; rw [ha] at h; exact h) ?_
  rw [sub_zero]
  exact stay_of_off hx h7.1 h9

end IGBlueprint.Lib.N7_4Fin
