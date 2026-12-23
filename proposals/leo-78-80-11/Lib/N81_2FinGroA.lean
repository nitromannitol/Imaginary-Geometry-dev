import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1RingVersion
import IGBlueprint.Lib.N79_1PullCode
import IGBlueprint.Lib.N79_1Cover
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N79_1RingMarked
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N79_1GrowthSelect
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1StubPrefix
import IGBlueprint.Lib.N79_1PrefixLine
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N79_1StubAfter
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.N79_1TipTurn
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N80_5FinGrwNul
import IGBlueprint.Lib.N81_2FinIni

/-!
# Node 81.2, `GrowthAlong`: the named parts, growth and initial parts of a line

Taken over from `81.2/GrowthAlong.lean` of the other group (lines 238 to 657), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QMeas
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric

/-- PIECE (node 79.1, `n79_1`): what is used of it, at good cuts. -/
def Node79 (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
    IsFiniteMeasure (I.gaussian p) ∧ I.twoGraphs p (I.experiment p) ∧ 0 < I.successProbability p ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧ ∀ s ∈ Ioo 0 I.modulus, I.growsAlong p s

/-- A set whose preimage is null measurable is null measurable for the image. -/
theorem nm_map {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) {s : Set β} (h : NullMeasurableSet (f ⁻¹' s) μ) :
    NullMeasurableSet s (μ.map f) := by
  let _i := upgradeStandardBorel β
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : NullMeasurableSet (g ⁻¹' s) μ := by
    refine h.congr ?_
    filter_upwards [hf.ae_eq_mk] with x hx
    exact congrArg (fun y => y ∈ s) hx
  obtain ⟨B, hBs, hBm, hB⟩ := h'.exists_measurable_subset_ae_eq
  obtain ⟨B', hBs', hBm', hB'⟩ := h'.compl.exists_measurable_subset_ae_eq
  have hd : Disjoint (g '' B) (g '' B') := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    have h1 : g x ∈ s := hBs hx
    have h2 : g x' ∉ s := hBs' hx'
    rw [e] at h2
    exact h2 h1
  obtain ⟨C, hC1, hC2, hCm⟩ :=
    (hBm.analyticSet_image hgm).measurablySeparable (hBm'.analyticSet_image hgm) hd
  refine hCm.nullMeasurableSet.congr ?_
  have hae : ∀ᵐ x ∂μ, (g x ∈ C) = (g x ∈ s) := by
    filter_upwards [hB.mem_iff, hB'.mem_iff] with x a b
    refine propext ?_
    by_cases hx : g x ∈ s
    · exact iff_of_true (hC1 ⟨x, a.2 hx, rfl⟩) hx
    · exact iff_of_false (fun hC => Set.disjoint_left.1 hC2 ⟨x, b.2 hx, rfl⟩ hC) hx
  have := Lib.N79_1Image.ae_map_of_standard (P := fun y => (y ∈ C) = (y ∈ s))
    hgm.aemeasurable hae
  rw [Measure.map_congr hf.ae_eq_mk]
  exact this

/-- PIECE: a crossing first line has initial parts arbitrarily close to the whole which are lines
before the level. -/
def CrossPrefix (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ᵐ h ∂I.gaussian p,
    I.crossing (I.experiment p h) → ∀ T < (1 : ℝ), ∃ r ∈ Ioo T 1,
      I.lineBefore p h false ((I.experiment p h).1.part 0 r)

/-- `modulus_falls` (s2, tasks/79.1/GrowthEdgeRoot), with `LineData` and `stubAfter` written out. -/
def ModulusFalls : Prop :=
  ∀ (I J J' : AnnularCut) (A : Curve) (T T' : ℝ), I.marked →
    (A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base) →
    Driven I A → 0 < T → T < T' → T' < 1 → J.marked → J'.marked → J.outer = I.outer → J'.outer = I.outer →
    J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) →
    J'.stub = I.stub.join ((A.part 0 T').map (I.logPoint ∘ value)) → J'.modulus < J.modulus

/-- PIECE: the lift of the driver and of the force of the grown cut is fixed by the observation and the paths. -/
def SameLift : Prop :=
  ∀ x x' : OuterTrial, x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
    pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full →
    ∀ (s : ℝ) (J J' : AnnularCut), x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' →
      J.stub = J'.stub → J.modulus = J'.modulus → J.driver = J'.driver ∧ J.force = J'.force

/-- On successful trials the grown cut is determined by the outer observation and the paths. -/
def SameCut : Prop :=
  ∀ (s : ℝ) (x x' : OuterTrial), x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
    pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full → ∀ J J',
    x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' → J = J'

/-- PIECE: the grown cut's stub is the initial part of the first path. -/
theorem trial_standard : StandardBorelSpace OuterTrial := by
  have := outer_standard
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  exact Lib.N79_1Std.standard_of_observed
    (fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

theorem growth_full (I J : AnnularCut) (A : Curve) (s r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : I.growthCut (A.part 0 r) s J) : I.growthCut A s J := by
  obtain ⟨ho, hm, hmod, ht, hp, T, hT, hstub, hg⟩ := h
  have hrI : r ∈ unitInterval := Ioo_subset_Icc_self hr
  have e := Lib.N1_1.part_part A hrI (Ioo_subset_Icc_self hT)
  refine ⟨ho, hm, hmod, ht, hp, r * T, ⟨mul_pos hr.1 hT.1, ?_⟩, ?_, ?_⟩
  · exact lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le hT.2.le) hr.2
  · rw [← e]
    exact hstub
  · rw [← e]
    exact hg

/-- Growth along a line is growth along every initial part which is long enough. -/
theorem growth_part (I J : AnnularCut) (A : Curve) (s : ℝ) (h : I.growthCut A s J) :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo T 1, I.growthCut (A.part 0 r) s J := by
  obtain ⟨ho, hm, hmod, ht, hp, T, hT, hstub, hg⟩ := h
  refine ⟨T, hT, fun r hr => ?_⟩
  have hr0 : 0 < r := hT.1.trans hr.1
  have hq : T / r ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hT.1 hr0, (div_lt_one hr0).2 hr.1⟩
  have e := Lib.N1_1.part_part A (show r ∈ unitInterval from ⟨hr0.le, hr.2.le⟩)
    (Ioo_subset_Icc_self hq)
  rw [mul_div_cancel₀ T hr0.ne'] at e
  refine ⟨ho, hm, hmod, ht, hp, T / r, hq, ?_, ?_⟩
  · rw [e]
    exact hstub
  · rw [e]
    exact hg

theorem prefix_parts (A : Curve) {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (hr' : r' ≤ 1) :
    (A.part 0 r).Prefix (A.part 0 r') := by
  have hr0 : 0 < r' := hr.trans_le h
  have hq : r / r' ∈ unitInterval := ⟨(div_pos hr hr0).le, (div_le_one hr0).2 h⟩
  refine ⟨r / r', hq, ?_⟩
  have e := Lib.N1_1.part_part A (show r' ∈ unitInterval from ⟨hr0.le, hr'⟩) hq
  rwa [mul_div_cancel₀ r hr0.ne'] at e

/-- The line of a marked cut, or its stopped constant, never passes through the point at infinity. -/
theorem pole_notMem_line {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve}
    (hA : I.lineOrConst p h s A) : pole ∉ A.trace := by
  have hpt : ∀ S : Set ℂ, pole ∉ pt '' S := by
    rintro S ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  rcases hA with hg | ⟨rfl, -⟩
  · intro hp
    rcases hg.2.2.2.2.1 hp with (h1 | h1) | h1
    · exact hpt _ h1
    · exact hpt _ h1
    · exact hpt _ h1
  · rintro ⟨t, ht, he⟩
    have h1 : (Curve.const (I.start s)).run t = I.start s :=
      Lib.N5_2Fin.run_const (q := I.start s) (F := fun _ => I.start s) (fun _ => rfl) t ht
    rw [h1] at he
    exact OnePoint.coe_ne_infty _ he

theorem crossPrefix_of (p : PairParameters) (h79 : Node79 p) : CrossPrefix p := by
  intro I hm hs hma
  have h := h79 I hm hs hma
  filter_upwards [h.2.1.2] with f hf hcross T hT
  set A := (I.experiment p f).1 with hAdef
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hfinE : A.finish ∈ I.oneEdge := (hcross.1.1 false).2.2.1
  have hnotbase : ∀ z : ℂ, z.re = I.modulus → (pt z : Sph) ∉ I.base := by
    rintro z hz ⟨w, hw, he⟩
    have : w = z := OnePoint.coe_injective he
    subst this
    have h0 : w.re = 0 := hw
    rw [h0] at hz
    exact hmod.ne hz
  have hg : I.graphAt p f false A := by
    rcases hf.1 with hg | ⟨hc, -⟩
    · exact hg
    exfalso
    have h1 : A.finish = I.start false := by
      rw [hc]
      exact Lib.N5_2Fin.run_const (q := I.start false) (F := fun _ => I.start false) (fun _ => rfl) 1
        (by simp)
    rw [h1] at hfinE
    obtain ⟨z, hz, he⟩ := hfinE
    refine hnotbase z hz ⟨_, ?_, he.symm⟩
    simp [Complex.mul_re]
  obtain ⟨hsimp, hstart, -, hfirst, htr, hfol⟩ := hg
  have hbefore : ∀ u ∈ unitInterval, u < 1 → A.run u ∉ I.oneEdge := by
    intro u hu h1 hmem
    have : A.firstTime I.oneEdge ≤ u := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, hmem⟩)
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    rw [hfirst] at this
    exact h1.not_ge this
  obtain ⟨r, hr, hrb⟩ : ∃ r ∈ Ioo (max T 0) 1, A.run r ∉ I.base := by
    obtain ⟨z, hz, he⟩ := hfinE
    set W : Set Sph := pt '' {w : ℂ | I.modulus / 2 < w.re} with hW
    have hWo : IsOpen W :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
    have h1 : A.run 1 ∈ W := by
      refine ⟨z, ?_, he⟩
      show I.modulus / 2 < z.re
      rw [show z.re = I.modulus from hz]
      linarith
    have h2 : ∀ᶠ u in 𝓝[<] (1 : ℝ), A.run u ∈ W :=
      nhdsWithin_le_nhds (((Lib.N17_2Window.continuous_run A).tendsto 1).eventually_mem (hWo.mem_nhds h1))
    have h3 : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (max T 0) 1 :=
      Ioo_mem_nhdsLT (max_lt hT zero_lt_one)
    obtain ⟨r, hrW, hr⟩ := (h2.and h3).exists
    refine ⟨r, hr, ?_⟩
    obtain ⟨w, hw, hwe⟩ := hrW
    rw [← hwe]
    rintro ⟨v, hv, hve⟩
    have : v = w := OnePoint.coe_injective hve
    subst this
    have h0 : v.re = 0 := hv
    have hw' : I.modulus / 2 < v.re := hw
    linarith
  have hr0 : 0 < r := (le_max_right T 0).trans_lt hr.1
  have hrI : r ∈ unitInterval := ⟨hr0.le, hr.2.le⟩
  have h0I : (0 : ℝ) ∈ unitInterval := by simp
  refine ⟨r, ⟨(le_max_left T 0).trans_lt hr.1, hr.2⟩, ?_⟩
  have hsub : ∀ u ∈ unitInterval, u ≤ r → A.run u ∈ I.strip ∪ I.base := by
    intro u hu hur
    rcases htr ⟨u, hu, rfl⟩ with h1 | h1
    · exact h1
    · exact absurd h1 (hbefore u hu (hur.trans_lt hr.2))
  obtain ⟨φ, hφ0, hφ1, hφm, hφI, hφs, hφr, hφp⟩ := Lib.N79_1PrefixLine.simple_clock hsimp h0I hrI hr0
  simp only [zero_add, sub_zero] at hφr hφp
  set B := A.part 0 r with hB
  have hclock : ∀ (β a : ℝ) (b : ℝ), β ∈ unitInterval → 0 ≤ a → a ≤ r * β → r * β < b → β < 1 →
      b ≤ 1 → ∀ R : Curve, (A.part a b).subarc R →
        ∃ b', r * β < b' ∧ b' ≤ b ∧ b' < r ∧ a / r ∈ unitInterval ∧ b' / r ∈ unitInterval ∧
          φ β < φ (b' / r) ∧ φ (b' / r) < 1 ∧ (B.part (φ (a / r)) (φ (b' / r))).subarc R := by
    intro β a b hβ ha haβ hβb hβ1 hb R hR
    have hrβ : r * β < r := by nlinarith
    set b' := min b ((r * β + r) / 2) with hb'
    have h1 : r * β < b' := lt_min hβb (by linarith)
    have h2 : b' < r := (min_le_right _ _).trans_lt (by linarith)
    have hab' : a < b' := haβ.trans_lt h1
    have hrb0 : 0 ≤ b' := ha.trans hab'.le
    have haI : a / r ∈ unitInterval :=
      ⟨div_nonneg ha hr0.le, (div_le_one hr0).2 (hab'.le.trans h2.le)⟩
    have hbI : b' / r ∈ unitInterval := ⟨div_nonneg hrb0 hr0.le, (div_le_one hr0).2 h2.le⟩
    have hβb' : β < b' / r := (lt_div_iff₀ hr0).2 (by rw [mul_comm]; exact h1)
    have hb'1 : b' / r < 1 := (div_lt_one hr0).2 h2
    refine ⟨b', h1, min_le_left _ _, h2, haI, hbI, hφm hβ hbI hβb', ?_, ?_⟩
    · rw [← hφ1]
      exact hφm hbI (by simp) hb'1
    · rw [hφp _ haI _ hbI (div_le_div_of_nonneg_right hab'.le hr0.le), mul_div_cancel₀ _ hr0.ne',
        mul_div_cancel₀ _ hr0.ne']
      exact Lib.N79_1PrefixLine.subarc_part hsimp ha hb le_rfl hab' (min_le_left _ _) hR
  refine ⟨Lib.N79_1PrefixLine.simple_part hsimp h0I hrI hr0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB, Lib.N1_1J.part_start]
    exact hstart
  · rw [hB, Lib.N1_1J.part_finish]
    rcases hsub r hrI le_rfl with h1 | h1
    · exact h1
    · exact absurd h1 hrb
  · rintro y ⟨t, ht, rfl⟩
    obtain ⟨β, hβ, rfl⟩ := hφs ht
    rw [hφr β hβ]
    exact hsub _ ⟨mul_nonneg hr0.le hβ.1, (mul_le_of_le_one_right hr0.le hβ.2).trans hrI.2⟩
      (mul_le_of_le_one_right hr0.le hβ.2)
  · intro t ht hstrip
    obtain ⟨β, hβ, rfl⟩ := hφs ⟨ht.1.le, ht.2.le⟩
    have hβ0 : β ≠ 0 := fun e => ht.1.ne' (by rw [e, hφ0])
    have hβ1 : β ≠ 1 := fun e => ht.2.ne (by rw [e, hφ1])
    have hβlt : β < 1 := lt_of_le_of_ne hβ.2 hβ1
    have hβpos : 0 < β := lt_of_le_of_ne hβ.1 hβ0.symm
    rw [hφr β hβ] at hstrip
    obtain ⟨c, z, δ, η, ε, a, b, hc, hz, hδ, hη, hε, hzV, hU, ha, hat, htb, hb, hR⟩ :=
      hfol.1 (r * β) ⟨mul_pos hr0 hβpos, (mul_le_of_le_one_right hr0.le hβ.2).trans_lt hr.2⟩ hstrip
    obtain ⟨b', h1, -, h2, haI, hbI, h3, h4, h5⟩ := hclock β a b hβ ha.le hat.le htb hβlt hb.le _ hR
    have hlt : a / r < β := (div_lt_iff₀ hr0).2 (by rw [mul_comm]; exact hat)
    refine ⟨c, z, δ, η, ε, φ (a / r), φ (b' / r), hc, hz, hδ, hη, hε, hzV, hU, ?_,
      hφm haI hβ hlt, h3, h4, h5⟩
    rw [← hφ0]
    exact hφm h0I haI (div_pos ha hr0)
  · intro t ht hbase
    obtain ⟨β, hβ, rfl⟩ := hφs ⟨ht.1, ht.2.le⟩
    have hβ1 : β ≠ 1 := fun e => ht.2.ne (by rw [e, hφ1])
    have hβlt : β < 1 := lt_of_le_of_ne hβ.2 hβ1
    rw [hφr β hβ] at hbase
    obtain ⟨c, ε, y, a, b, hε, hεm, hy, hcase, hready, htb, hb, hR⟩ :=
      hfol.2 (r * β) ⟨mul_nonneg hr0.le hβ.1, (mul_le_of_le_one_right hr0.le hβ.2).trans_lt hr.2⟩ hbase
    have ha : 0 ≤ a ∧ a ≤ r * β := by
      rcases hcase with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
      · rw [h0, h1]
        exact ⟨le_rfl, le_rfl⟩
      · exact ⟨h0.le, h1.le⟩
    obtain ⟨b', h1, -, h2, haI, hbI, h3, h4, h5⟩ := hclock β a b hβ ha.1 ha.2 htb hβlt hb.le _ hR
    refine ⟨c, ε, y, φ (a / r), φ (b' / r), hε, hεm, hy, ?_, hready, h3, h4, h5⟩
    rcases hcase with ⟨h0, h01, hy0⟩ | ⟨h0, h01, x, hx⟩
    · have hβ0 : β = 0 := (mul_eq_zero.1 h0).resolve_left hr0.ne'
      refine Or.inl ⟨by rw [hβ0, hφ0], by rw [h01, zero_div, hφ0], hy0⟩
    · have hlt : a / r < β := (div_lt_iff₀ hr0).2 (by rw [mul_comm]; exact h01)
      refine Or.inr ⟨?_, hφm haI hβ hlt, x, hx⟩
      rw [← hφ0]
      exact hφm h0I haI (div_pos h0 hr0)

/-- The map of the line into the region is continuous on a line that avoids the pole. -/
theorem line_cont {x : OuterTrial} (hx : x.success) (hpole : pole ∉ x.crossing.1.trace) :
    ContinuousOn (x.data.logPoint ∘ value) x.crossing.1.trace := by
  obtain ⟨-, hm, -, -, -, -, hcr, -, -⟩ := hx
  set I := x.data with hI
  set A := x.crossing.1 with hA
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hext := hm.2.2.2.2.1
  intro y hy
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : y = pole => hpole (h ▸ hy))
  have hmapsto : ∀ z : ℂ, (pt z : Sph) ∈ A.trace →
      pt (Complex.exp (z - (I.modulus : ℂ))) ∈ closure (pt '' AnnularCut.ring I.modulus) := by
    intro z hz
    have h1 : (pt z : Sph) ∈ closure I.strip := (hcr.1.1 false).2.2.2.1 hz
    have h2 : z ∈ closure {v : ℂ | v.re ∈ Ioo 0 I.modulus} := by
      have := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
        (s := I.strip) h1
      rwa [show ((↑) : ℂ → Sph) ⁻¹' I.strip = {v : ℂ | v.re ∈ Ioo 0 I.modulus} from
        preimage_image_eq _ OnePoint.coe_injective] at this
    have h3 : MapsTo (fun v : ℂ => Complex.exp (v - (I.modulus : ℂ)))
        {v : ℂ | v.re ∈ Ioo 0 I.modulus} (AnnularCut.ring I.modulus) := by
      intro v hv
      have hv' : 0 < v.re ∧ v.re < I.modulus := hv
      constructor
      · rw [Complex.norm_exp]
        refine Real.exp_lt_exp.2 ?_
        simp only [Complex.sub_re, Complex.ofReal_re]
        linarith [hv'.1]
      · rw [Complex.norm_exp, Real.exp_lt_one_iff]
        simp only [Complex.sub_re, Complex.ofReal_re]
        linarith [hv'.2]
    have h4 := h3.closure (by fun_prop) h2
    exact map_mem_closure OnePoint.continuous_coe h4 (mapsTo_image _ _)
  have hv : ContinuousAt value (pt w) := by
    show ContinuousAt value ((w : OnePoint ℂ))
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  have hE : ContinuousWithinAt (fun y => pt (Complex.exp (value y - (I.modulus : ℂ)))) A.trace (pt w) :=
    (OnePoint.continuous_coe.continuousAt.comp
      (Complex.continuous_exp.continuousAt.comp (hv.sub continuousAt_const))).continuousWithinAt
  have hmt : MapsTo (fun y => pt (Complex.exp (value y - (I.modulus : ℂ)))) A.trace
      (closure (pt '' AnnularCut.ring I.modulus)) := by
    intro y' hy'
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : y' = pole => hpole (h ▸ hy'))
    exact hmapsto z hy'
  have hc2 : ContinuousWithinAt I.map (closure (pt '' AnnularCut.ring I.modulus))
      (pt (Complex.exp (w - (I.modulus : ℂ)))) := hext.2 _ (hmt hy)
  exact ContinuousWithinAt.comp (g := I.map)
    (f := fun y => pt (Complex.exp (value y - (I.modulus : ℂ)))) hc2 hE hmt

/-- The stub of the grown cut is the initial part of the ray of the full path. -/
theorem stubPrefix_of {x : OuterTrial} {s : ℝ} {J : AnnularCut} (hx : x.success)
    (hpole : pole ∉ x.crossing.1.trace) (hsg : stubGeometry x.full.1)
    (hg : x.data.growthCut x.crossing.1 s J) : J.stub = orderedPrefix x.full.1 J.time := by
  have hgc0 := line_cont hx hpole
  obtain ⟨-, hm, -, -, hmp, -, hcr, hlog, -⟩ := hx
  set I := x.data with hI
  set F := x.full.1 with hF
  set A := x.crossing.1 with hA
  obtain ⟨-, hJm, -, htime, -, T, hT, hjoin, -⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, ⟨e', he'g, he', -⟩, -⟩ := hJm
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hext := hm.2.2.2.2.1
  obtain ⟨hpath, hgen, -, hmono, -, -, htop, -⟩ := hsg
  have hgc : ContinuousOn (I.logPoint ∘ value) A.trace := hgc0
  have h0 : I.stub = (coordinateRay F).prefixTo I.time := hmp.1
  have hlog1 : A.map (I.logPoint ∘ value) =
      F.part (F.firstTime {((coordinateRay F).prefixTo I.time).finish})
        (F.firstTime (frontier I.outer.region)) := by
    rw [← h0]
    exact hlog.1
  have hd : F.firstTime (frontier I.outer.region) ∈ Icc (0 : ℝ) 1 := by
    have hbdd : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ F.run t ∈ frontier I.outer.region}) := by
      refine ⟨0, ?_⟩
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le hbdd (mem_insert _ _)⟩
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1
  have heq : ((coordinateRay F).prefixTo I.time).join ((A.part 0 T).map (I.logPoint ∘ value)) =
      e'.prefixTo J.time := by
    rw [← h0, ← hjoin]
    exact he'
  have := Lib.N79_1StubPrefix.stub_prefix hpath hgen hmono htop hmp.2 he'g hgc hlog1 hd
    ⟨hT.1.le, hT.2.le⟩ htime heq
  rw [he', this]
  rfl

/-- The stub of a marked cut lies in the outer region. -/
theorem stub_in_region {I : AnnularCut} (hm : I.marked) : I.stub.trace ⊆ I.outer.region :=
  fun _ hy => hm.2.1 fun h => (connectedComponentIn_subset _ _ h) hy

/-- An initial part of the path that stays in the outer region ends before the path leaves it. -/
theorem ray_in {I : AnnularCut} (hm : I.marked) {F : Curve} {e : PlaneRay} {κ : ℝ → ℝ}
    (h : Lib.N77_2Fin.Kap e κ) (hpath : e.path = F) {t : ℝ} (hin : (e.prefixTo t).trace ⊆ I.outer.region) :
    κ t < F.firstTime (frontier I.outer.region) ∧ F.run (κ t) ≠ F.run (F.firstTime (frontier I.outer.region)) := by
  have hk := h.mem t
  have hrun : ∀ u ∈ Icc 0 (κ t), F.run u ∈ I.outer.region := by
    intro u hu
    refine hin ?_
    rw [← h.part_eq t, hpath, Lib.N79_1StubPrefix.trace_part_image]
    refine ⟨u / κ t, ⟨div_nonneg hu.1 hk.1.le, (div_le_one hk.1).2 hu.2⟩, ?_⟩
    show F.run (0 + (κ t - 0) * (u / κ t)) = F.run u
    rw [zero_add, sub_zero, mul_div_cancel₀ _ hk.1.ne']
  have hopen : IsOpen I.outer.region :=
    IsOpen.connectedComponentIn
      ((Lib.N5_4.isCompact_trace _).isClosed.union (Lib.N5_4.isCompact_trace _).isClosed).isOpen_compl
  have hpole : F.run 1 ∉ I.outer.region := by
    intro h1
    rw [← hpath, h.run1] at h1
    refine (connectedComponentIn_subset _ _ h1) (Or.inl ?_)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hm.1.1⟩
  set d := F.firstTime (frontier I.outer.region) with hd
  have hmem : d ∈ insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region} := by
    refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) ⟨0, ?_⟩
    · rw [insert_eq]
      exact isClosed_singleton.union
        (isClosed_Icc.inter (isClosed_frontier.preimage (Lib.N17_2Window.continuous_run F)))
    · rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
  have hout : F.run d ∉ I.outer.region := by
    rcases hmem with h1 | h1
    · rw [h1]; exact hpole
    · have := h1.2
      rw [hopen.frontier_eq] at this
      exact this.2
  refine ⟨?_, fun heq => hout (heq ▸ hrun _ ⟨hk.1.le, le_rfl⟩)⟩
  by_contra hcon
  push Not at hcon
  rcases hmem with h1 | h1
  · rw [h1] at hcon
    exact (not_le.2 hk.2) hcon
  · exact hout (hrun _ ⟨h1.1.1, hcon⟩)

end IGBlueprint.QMeas
