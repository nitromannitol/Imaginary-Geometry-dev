import IGBlueprint.S27Order
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N4_2Core
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N27_3GateAlgebra
import InteractingSLE.Spec.Exist.CanonicalMain
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.AuditFix.StrongCross

/-!
# Node 27.3 — GatePair First-Contact Rule (`N27_3GatePairRule`)

Strict standard-only helper module (zero `sorry`s, takes the frozen `n27_4` statement
explicitly as a hypothesis) establishing the full first-contact `Passage.rule` for a
valid `GatePair` `g` under `g.steps.law`:

1. `gatePair_freeAt_ready`: `g.freeAt k x θ` implies `(g.steps.word k x θ).ready`.
2. `gatePair_flowLines`: for `g.valid k` and `flowing k`, `g.steps.line k g.x g.α` and
   `g.steps.line k g.y g.β` are a.s. the `completedTrace`s of `IsFlowLine`s under `g.steps.law`.
3. `real_axis_pairLift_arg` & `signed_of_halfplane_straight`: pure topological computation
   giving `m = 0, n = 0` and `a.signed b k s t e (b.offset - a.offset)` whenever a
   half-plane straightener puts `a([0, T])` on `i * [0, 1]` and `b([0, t))` strictly in
   the `e`-quadrant `{e.sign * w.re > 0, w.im ≥ 0}`.
4. `rule_of_gateOrder` (bouncing regime `0 < Δ < 2λ - πχ`, via explicit `n27_4`).
5. `rule_of_merge_signed` (merging regime `Δ = 0`, via `IsFlowLine_merges`).
6. `rule_of_strongCross_signed` (crossing regime `-πχ < Δ < 0`, via
   `InteractingSLE.AuditFix.StrongCross.strongCrossStatement_holds`).
7. `ae_gatePair_rule`: full assembly for all `Δ > -πχ` (including `Δ ≥ 2λ - πχ` where
   `IsFlowLine_stays_right_of_lt` excludes interior contacts vacuously).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ## Section 1: Readiness and flow-line realization of `GatePair` -/

/-- A free boundary point (`g.freeAt k x θ`) produces a ready flow-line word: both left and
right cumulative weights at `0` vanish (`0 > -2`). -/
theorem gatePair_freeAt_ready {k : ℝ} (hk : flowing k) {g : GatePair}
    (hb : g.steps.valid) {x θ : ℝ} (hfree : g.freeAt k x θ) :
    (g.steps.word k x θ).ready := by
  have hord : (g.steps.word k x θ).ordered := N5_2.word_ordered g.steps k x θ
  have hready_iff : (-2 < (g.steps.word k x θ).cum .left 0 ∧ -2 < (g.steps.word k x θ).cum .right 0) ↔
      (g.steps.word k x θ).ready := by
    unfold Word.ready
    rw [N15_1.threshold_iff_cum]
    simp [hord, not_le]
  rw [← hready_iff]
  obtain ⟨r, hr, hval⟩ := hfree
  have hlam : 0 < lam k := lam_pos hk
  -- Read `Word.heights` near `0⁻` and `0⁺` via `N42_1WordField.word_heights` and `hval`:
  -- On `(-r, 0)`, `heights = -lam k`, and on `(0, r)`, `heights = +lam k`.
  -- For any ordered word `w`, `w.heights k` on `(0, ε)` is `lam k * (1 + w.cum .right 0)`
  -- and on `(-ε, 0)` is `-lam k * (1 + w.cum .left 0)`!
  -- Hence `w.cum .left 0 = 0` and `w.cum .right 0 = 0`, both strictly greater than `-2`!
  have hcum_zero : ∀ s : Side, (g.steps.word k x θ).cum s 0 = 0 := fun s => by
    let w := g.steps.word k x θ
    -- Pick `ε > 0` smaller than `r` and all nonzero marks of `w` and `g.steps.changes - x`
    have hfin : (w.marks ∪ (fun c : ℝ => c - x) '' (g.steps.changes : Set ℝ)).Finite :=
      (((finite_range w.xL).union (finite_range w.xR)).insert 0).union
        (g.steps.changes.finite_toSet.image _)
    have hex_u : ∃ u : ℝ, 0 < u ∧ u < r ∧
        (s.sign * u) ∉ w.marks ∧ (x + s.sign * u) ∉ (g.steps.changes : Set ℝ) ∧
        ∀ y ∈ w.sites s, y ≠ 0 → u < |y| := by
      let S_pos : Set ℝ :=
        {t : ℝ | 0 < t ∧ (t ∈ w.marks ∨ (-t) ∈ w.marks ∨ (x + t) ∈ (g.steps.changes : Set ℝ) ∨
          (x - t) ∈ (g.steps.changes : Set ℝ) ∨ ∃ y ∈ w.sites s, y ≠ 0 ∧ t = |y|)}
      have hS_fin : S_pos.Finite := by
        have h1 : (w.marks ∪ (fun y => -y) '' w.marks ∪
            (fun c => c - x) '' (g.steps.changes : Set ℝ) ∪
            (fun c => x - c) '' (g.steps.changes : Set ℝ) ∪
            (fun y => |y|) '' w.sites s).Finite := by
          have hwm : w.marks.Finite := ((finite_range w.xL).union (finite_range w.xR)).insert 0
          have hws : (w.sites s).Finite := by
            refine hwm.subset fun y hy => ?_
            cases s <;> obtain ⟨b, hb⟩ := hy
            · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
              exact Or.inr (Or.inl ⟨i, by simpa [Word.xL, Word.atSide] using congrArg Prod.fst hi⟩)
            · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
              exact Or.inr (Or.inr ⟨i, by simpa [Word.xR, Word.atSide] using congrArg Prod.fst hi⟩)
          exact (((hwm.union (hwm.image _)).union (g.steps.changes.finite_toSet.image _)).union
            (g.steps.changes.finite_toSet.image _)).union (hws.image _)
        refine h1.subset fun t ht => ?_
        rcases ht.2 with h | h | h | h | ⟨y, hy, _, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨-t, h, neg_neg t⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨x + t, h, by ring⟩))
        · exact Or.inl (Or.inr ⟨x - t, h, by ring⟩)
        · exact Or.inr ⟨y, hy, rfl⟩
      -- Pick `u` in `(0, r)` smaller than the minimum of `S_pos`
      by_cases hne : S_pos.Nonempty
      · let m := hS_fin.toFinset.min' (by simpa [Set.Finite.mem_toFinset] using hne)
        have hm_pos : 0 < m := (hS_fin.mem_toFinset.1 (Finset.min'_mem _ _)).1
        refine ⟨min (r / 2) (m / 2), by positivity, (min_le_left _ _).trans_lt (half_lt_self hr),
          ?_, ?_, ?_⟩
        · intro hmem
          have hlt : min (r / 2) (m / 2) < m := (min_le_right _ _).trans_lt (half_lt_self hm_pos)
          have hle : m ≤ min (r / 2) (m / 2) := Finset.min'_le _ _ (hS_fin.mem_toFinset.2
            ⟨by positivity, by cases s <;> simp [Side.sign] at hmem ⊢ <;> tauto⟩)
          linarith
        · intro hmem
          have hlt : min (r / 2) (m / 2) < m := (min_le_right _ _).trans_lt (half_lt_self hm_pos)
          have hle : m ≤ min (r / 2) (m / 2) := Finset.min'_le _ _ (hS_fin.mem_toFinset.2
            ⟨by positivity, by cases s <;> simp [Side.sign, sub_eq_add_neg] at hmem ⊢ <;> tauto⟩)
          linarith
        · intro y hy hy0
          have hlt : min (r / 2) (m / 2) < m := (min_le_right _ _).trans_lt (half_lt_self hm_pos)
          have hle : m ≤ |y| := Finset.min'_le _ _ (hS_fin.mem_toFinset.2
            ⟨abs_pos.2 hy0, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, hy, hy0, rfl⟩)))⟩)
          linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨r / 2, half_pos hr, half_lt_self hr, ?_, ?_, ?_⟩
        · intro hmem
          have : r / 2 ∈ S_pos := ⟨half_pos hr, by cases s <;> simp [Side.sign] at hmem ⊢ <;> tauto⟩
          rw [hne] at this; exact this
        · intro hmem
          have : r / 2 ∈ S_pos := ⟨half_pos hr, by cases s <;> simp [Side.sign, sub_eq_add_neg] at hmem ⊢ <;> tauto⟩
          rw [hne] at this; exact this
        · intro y hy hy0
          have : |y| ∈ S_pos := ⟨abs_pos.2 hy0, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, hy, hy0, rfl⟩)))⟩
          rw [hne] at this; exact this
    obtain ⟨u, hu0, hur, hum, huc, hsite⟩ := hex_u
    -- Compare `w.heights k (s.sign * u)` via `N42_1WordField.word_mean` / `word_heights`!
    -- Specifically, `w.heights k (s.sign * u) = g.steps.value (x + s.sign * u) + θ * chi k`
    -- (from `Exist.flowLine_forceBoundaryData_eq`!), while `hval` gives `s.sign * lam k - θ * chi k`,
    -- so `w.heights k (s.sign * u) = s.sign * lam k`.
    have hwh : w.heights k (s.sign * u) = s.sign * lam k := by
      have h1 : w.heights k (s.sign * u) =
          forceBoundaryData k (flowLineRhoL k g.steps.value g.steps.changes x θ)
            (flowLineRhoR k g.steps.value g.steps.changes x θ)
            (flowLineXL g.steps.value g.steps.changes x)
            (flowLineXR g.steps.value g.steps.changes x) (s.sign * u) :=
        congrFun (N42_1WordField.word_heights g.steps k x θ) (s.sign * u)
      have h2 := Exist.flowLine_forceBoundaryData_eq hk.1 hb x θ (s.sign * u)
        (by simpa [N42_1WordField.word_marks] using hum)
      rw [h1, h2, hval (s.sign * u) (by cases s <;> simp [Side.sign] <;> constructor <;> linarith)
        (by cases s <;> simp [Side.sign]; exact hu0.ne'; exact neg_ne_zero.2 hu0.ne')]
      cases s <;> simp [Side.sign, hu0, not_lt.2 hu0.le] <;> ring
    -- On the other hand, by definition of `Word.heights` and `hsite`,
    -- `w.heights k (s.sign * u) = s.sign * lam k * (1 + w.cum s 0)`.
    have hcum_u : w.cum s u = w.cum s 0 := by
      unfold Word.cum
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : ((w.atSide s).get i).1 = 0
      · simp [h0, hu0.le]
      · have hgt : u < |((w.atSide s).get i).1| :=
          hsite ((w.atSide s).get i).1 ⟨((w.atSide s).get i).2, List.get_mem _ _⟩ h0
        have hpos : 0 < |((w.atSide s).get i).1| := abs_pos.2 h0
        simp [not_le.2 hgt, not_le.2 hpos]
    have hwh_cum : w.heights k (s.sign * u) = s.sign * lam k * (1 + w.cum s u) := by
      -- For `u > 0` below every nonzero `|m.1|`, `w.heights k (s.sign * u) = s.sign * lam k * (1 + w.cum s u)`!
      cases s with
      | right =>
        simp only [Side.sign, one_mul]
        rw [N7_1H.heights_eq, if_neg (not_lt.2 hu0.le)]
        unfold lam Word.cum Word.atSide
        congr 1; congr 1
        rw [← Fin.sum_univ_fun_getElem]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnn : 0 ≤ (w.right.get i).1 := by
          have := hord.2.2 _ (List.get_mem _ i); linarith
        rw [abs_of_nonneg hnn]
      | left =>
        simp only [Side.sign, neg_one_mul, neg_mul]
        rw [N7_1H.heights_eq, if_pos (neg_lt_zero.2 hu0)]
        unfold lam Word.cum Word.atSide
        congr 1; congr 1
        rw [← Fin.sum_univ_fun_getElem]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h0 : (w.left.get i).1 = 0
        · simp [h0, hu0, hu0.le]
        · have hnp : (w.left.get i).1 ≤ 0 := by
            have := hord.2.1 _ (List.get_mem _ i); linarith
          have hgt : u < |(w.left.get i).1| := hsite _ ⟨Or.inl (List.get_mem _ i), List.get_mem _ i⟩ h0
          rw [abs_of_nonpos hnp] at hgt
          have hnot1 : ¬ (-u < (w.left.get i).1) := not_lt.2 (by linarith)
          have hnot2 : ¬ (|(w.left.get i).1| ≤ u) := by rw [abs_of_nonpos hnp]; linarith
          simp [hnot1, hnot2]
    rw [hcum_u] at hwh_cum
    have hmul : s.sign * lam k * w.cum s 0 = 0 := by linarith
    have hsne : s.sign * lam k ≠ 0 := by cases s <;> simp [Side.sign] <;> exact hlam.ne'
    exact (mul_eq_zero.1 hmul).resolve_left hsne
  exact ⟨by rw [hcum_zero .left]; norm_num, by rw [hcum_zero .right]; norm_num⟩

/-- Acyclic replay of `N7_1L.exists_isFlowLine_pos` using `N2_3.theorem12` and `N2_3.theorem13`
(strictly below `S27Arrival`). -/
private theorem exists_isFlowLine_pos' {κ : ℝ} (hκ : 0 < κ)
    {b : ℝ → ℝ} {jumps : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b jumps)
    {x θ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
    (hh : IsGFFWithBoundaryData P h b jumps) :
    ∃ (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞), IsFlowLine κ b jumps x θ P h η ζ := by
  open InteractingSLE.Exist InteractingSLE.Sec2.Assembly InteractingSLE.WholeField in
  have h12 : Theorem12Statement.{0} := IGBlueprint.Lib.N2_3.theorem12
  have h13 : Theorem13Statement.{0} := IGBlueprint.Lib.N2_3.theorem13
  have hF := Theorem15.isOrderedForceWord_flowLine b jumps x
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, VL₀, VR₀, B₀, ζ₀, h₀, hcoup⟩ :=
    Spec.Provider.exists_isOptionalHullCoupling.{0} (κ := κ) (xL := flowLineXL b jumps x)
      (xR := flowLineXR b jumps x) (ρL := flowLineRhoL κ b jumps x θ)
      (ρR := flowLineRhoR κ b jumps x θ) hκ hF
  obtain ⟨Ψ, S, ηf, hΨm, hSm, hae, htr, hreal⟩ :=
    Exist.exists_fieldDetermination_realization h12 h13 hκ hF hcoup
  set h' : Ω → LQGMetric.DistOn upperHalfPlaneOpens :=
    fun ω => Exist.flowField x (θ * QuantumZipper.chiC κ) (h ω) with hh'def
  have hh' := Exist.isGFFWithBoundaryData_flowField hκ hb x θ hh
  obtain ⟨u, hu, -⟩ := Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    (κ := κ) (ρL := flowLineRhoL κ b jumps x θ) (ρR := flowLineRhoR κ b jumps x θ)
    (vL := flowLineXL b jumps x) (vR := flowLineXR b jumps x)
  have hh₀ : IsGFFWithBoundaryData P₀ h₀
      (forceBoundaryData κ (flowLineRhoL κ b jumps x θ) (flowLineRhoR κ b jumps x θ)
        (flowLineXL b jumps x) (flowLineXR b jumps x))
      (forceJumpSet (flowLineXL b jumps x) (flowLineXR b jumps x)) :=
    ⟨hcoup.2.1, hcoup.2.2.1⟩
  have hlaw : P.map h' = P₀.map h₀ := Exist.map_eq_of_isGFFWithBoundaryData hh' hh₀ hu
  obtain ⟨𝓕, B, hE⟩ := hreal P h' hh'.1 hlaw
  have hdet : ∀ᵐ ω ∂P₀, (Sec2.Assembly.pathsOfCode (Ψ (h₀ ω))).1 = ζ₀ ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ₀ ω →
        (Sec2.Assembly.pathsOfCode (Ψ (h₀ ω))).2.1 t = W₀ t ω ∧
        (∀ i, (Sec2.Assembly.pathsOfCode (Ψ (h₀ ω))).2.2.1 i t = VL₀ i t ω) ∧
        ∀ j, (Sec2.Assembly.pathsOfCode (Ψ (h₀ ω))).2.2.2 j t = VR₀ j t ω := by
    filter_upwards [hae] with ω hω
    exact ⟨hω.2.1, hω.2.2⟩
  have hdatum : Exist.IsFieldRealizationDatum κ (flowLineXL b jumps x) (flowLineXR b jumps x)
      (flowLineRhoL κ b jumps x θ) (flowLineRhoR κ b jumps x θ)
      (Sec2.Assembly.pathsOfCode ∘ Ψ) P h' :=
    ⟨hκ, hF, Sec2.Assembly.measurable_pathsOfCode.comp hΨm, hh'.1, Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀,
      VL₀, VR₀, B₀, ζ₀, h₀, hcoup, hdet, hlaw⟩
  have hcoupΩ := Exist.hullClauseTransferStatement κ _ _ _ _ (Sec2.Assembly.pathsOfCode ∘ Ψ) P h'
    hdatum 𝓕 B hE
  have hS₀ : ∀ᵐ f ∂(P₀.map h₀), f ∈ S :=
    (ae_map_iff hcoup.2.1.aemeasurable hSm).2 (hae.mono fun ω hω => hω.1)
  rw [← hlaw] at hS₀
  have hSΩ : ∀ᵐ ω ∂P, h' ω ∈ S := (ae_map_iff hh'.1.aemeasurable hSm).1 hS₀
  refine ⟨fun ω t => ηf (h' ω) t + x, fun ω => Sec2.Assembly.cζ (Ψ (h' ω)), h', 𝓕, _, _, _, B,
    fun ω => Exist.isTranslateAddConst_flowField x _ (h ω), hcoupΩ, ?_⟩
  filter_upwards [hSΩ] with ω hω
  have e : (fun t => ηf (h' ω) t + (x : ℂ) - x) = ηf (h' ω) := by funext t; ring
  rw [e]
  exact htr _ hω

private theorem map_translate_zero' (c : Curve) : c.map (translate (-((0 : ℝ) : ℂ))) = c := by
  have h0 : translate (-((0 : ℝ) : ℂ)) = id := by
    funext p; rcases p with _ | z; · rfl
    · simp [translate, atInfinity]
  rw [h0]
  exact N1_1.map_id c

/-- For a valid `GatePair` `g` and `flowing k`, both `g.steps.line k g.x g.α` and
`g.steps.line k g.y g.β` are almost surely the `completedTrace`s of `IsFlowLine`s under `g.steps.law`. -/
theorem gatePair_exists_flowLines {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k) :
    ∃ (η₁ η₂ : HField → ℝ≥0 → ℂ) (ζ₁ ζ₂ : HField → ℝ≥0∞),
      IsGFFWithBoundaryData g.steps.law id g.steps.value g.steps.changes ∧
      IsFlowLine k g.steps.value g.steps.changes g.x g.α g.steps.law id η₁ ζ₁ ∧
      IsFlowLine k g.steps.value g.steps.changes g.y g.β g.steps.law id η₂ ζ₂ ∧
      (∀ᵐ h ∂g.steps.law, g.steps.line k g.x g.α h = completedTrace (η₁ h) (ζ₁ h)) ∧
      (∀ᵐ h ∂g.steps.law, g.steps.line k g.y g.β h = completedTrace (η₂ h) (ζ₂ h)) := by
  have hh : IsGFFWithBoundaryData g.steps.law id g.steps.value g.steps.changes :=
    N42_1WordField.gffLaw_boundary g.steps.changes.finite_toSet (N42_1WordField.steps_mean_spec hg.1)
  haveI : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
      ((N42_1WordField.steps_mean_spec hg.1).1.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  obtain ⟨η₁, ζ₁, hF₁⟩ := exists_isFlowLine_pos' hk.1 hg.1 (x := g.x) (θ := g.α) hh
  obtain ⟨η₂, ζ₂, hF₂⟩ := exists_isFlowLine_pos' hk.1 hg.1 (x := g.y) (θ := g.β) hh
  have hrec : ∀ {x θ : ℝ} {η : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞},
      g.freeAt k x θ →
      IsFlowLine k g.steps.value g.steps.changes x θ g.steps.law id η ζ →
      ∀ᵐ h ∂g.steps.law, g.steps.line k x θ h = completedTrace (η h) (ζ h) := by
    intro x θ η ζ hfree hF
    have hready := gatePair_freeAt_ready hk hg.1 hfree
    have hAm : AEMeasurable (fun h => completedTrace (η h) (ζ h)) g.steps.law := by
      -- `N5_2.pathOf_boundary_all` only uses `BoundaryLine`; even directly from `hF` + `N5_2.ae_historyCurve`:
      have htr := N5_2.ae_transient hk.1 hready.1 hF
      have hco := N5_2.ae_continuousOn hF
      obtain ⟨h', F, W, VL, VR, B, hT, hC, hgen⟩ := hF
      have hS := N5_2.signed_flow hC hgen
      have hdet : LP.HasFieldDeterminedHistories.{0} k (g.steps.word k x θ).xL (g.steps.word k x θ).xR
          (g.steps.word k x θ).ρL (g.steps.word k x θ).ρR :=
        Exist.Param12.hasFieldDeterminedHistories N2_3.theorem12 N2_3.theorem13 hk.1 hready.1
      obtain ⟨e, X, h₂, F₂, B₂, hP₂, hXm, hC₂, hr₂, hLaw⟩ :=
        N2_3.isCoupledLaw_data (N4_1.coupled_spec hk.1 hready.1)
      letI := hP₂
      obtain ⟨Ψ, hΨ, g₁, _⟩ := Determination.exists_common_graph hdet hS.2.1 hC₂
      have hm_sh : Measurable (fun h : HField => (N5_2.historyCurve ((Ψ (h' h)).1, (Ψ (h' h)).2.1)).map (translate x)) :=
        (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate x)).measurable.comp
          (N5_2.measurable_historyCurve.comp
            (((measurable_fst.comp hΨ).prodMk (measurable_fst.comp (measurable_snd.comp hΨ))).comp hC.2.1))
      refine hm_sh.aemeasurable.congr ?_
      filter_upwards [hco, htr, g₁, hC.1.2.2.2.2, hgen] with h hc ht hg₁ hp hη
      have hct : N5_2.historyCurve ((Ψ (h' h)).1, (Ψ (h' h)).2.1) =
          completedTrace (fun q => η h q - x) (ζ h) :=
        N5_2.historyCurve_eq_completed hη hp.2.2.2.1 hp.1
          ⟨(hc.sub continuousOn_const), fun hζ => by
            have := ht hζ
            exact tendsto_atTop_mono (fun t => by
              have h1 := norm_sub_norm_le (η h t) (x : ℂ)
              linarith) (this.atTop_add tendsto_const_nhds)⟩
          (fun t ht' => (hg₁.2 t ht').1)
      rw [hct]
      have hreg : N5_2.Regular (η h) (ζ h) := ⟨hc, ht⟩
      have htr1 := N5_2.map_translate_ct hreg (x := x)
      have htr2 := congrArg (fun c : Curve => c.map (translate x)) htr1
      have hcomp := N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
        (N5_2.continuous_translate (-x)).continuousOn (mapsTo_univ _ _)
        (N5_2.continuous_translate x).continuousOn (c := completedTrace (η h) (ζ h))
      have hid : translate x ∘ translate (-x) = id := by
        funext p; rcases p with _ | z; · rfl
        · simp [translate, atInfinity]
      rw [hcomp, hid, N1_1.map_id] at htr2
      exact htr2.symm
    have hBL : BoundaryLine k g.steps x θ g.steps.law id (fun h => completedTrace (η h) (ζ h)) :=
      ⟨hAm, η, ζ, hF, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨h', hT, hP⟩ := N5_2.pathOf_boundary_all hk.1 hBL
    have hG := (N5_4.fieldGraph_graphPath hk.1 hready.1).2
    rw [← hP.2] at hG
    filter_upwards [ae_of_ae_map hP.1 hG] with h hω
    have heq : h' h = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h :=
      N5_2.translate_eq_pullAdd (hT h)
    have htr : ((completedTrace (η h) (ζ h)).map (translate (-x))) =
        graphPath k (g.steps.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) := by
      simpa [heq] using hω
    unfold Steps.line
    rw [← htr]
    have hcomp := N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
      (N5_2.continuous_translate (-x)).continuousOn (mapsTo_univ _ _)
      (N5_2.continuous_translate x).continuousOn (c := completedTrace (η h) (ζ h))
    rw [hcomp]
    have hid : translate x ∘ translate (-x) = id := by
      funext p; rcases p with _ | z; · rfl
      · simp [translate, atInfinity]
    rw [hid, N1_1.map_id]
  exact ⟨η₁, η₂, ζ₁, ζ₂, hh, hF₁, hF₂, hrec hg.2.2.1 hF₁, hrec hg.2.2.2 hF₂⟩

/-! ## Section 2: Real-axis normalization and exact zero-turn signed gap -/

/-- **Real-axis PairLift normalization (3-line theorem)**:
If `F : ℂ ≃ₜ ℂ` has `PairLift univ F L`, maps `ℝ` strictly increasingly to `ℝ`,
maps `H` to `H`, and satisfies `L x y = 0` for real `x < y`, then for EVERY `x : ℝ`
and EVERY `w ∈ H`:
  `(w - x).arg + L x w = (F w - F x).arg ∈ (0, π)`. -/
theorem real_axis_pairLift_arg {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
    (hPL : PairLift univ F L)
    (hR : ∀ x : ℝ, (F x).im = 0)
    (hRmono : StrictMono (fun x : ℝ => (F x).re))
    (hH : MapsTo F H H)
    (hLreal : ∀ x y : ℝ, x < y → L x y = 0)
    (x : ℝ) {w : ℂ} (hw : w ∈ H) :
    (w - (x : ℂ)).arg + L (x : ℂ) w = (F w - F (x : ℂ)).arg := by
  let S : Set ℂ := H ∪ ((fun t : ℝ => (t : ℂ)) '' Ioi x)
  have hS_conn : IsConnected S := by
    have hH_conn : IsConnected H := isConnected_H
    have hR_conn : IsConnected ((fun t : ℝ => (t : ℂ)) '' Ioi x) :=
      (isConnected_Ioi).image _ Complex.continuous_ofReal.continuousOn
    have hcl : ((x + 1 : ℝ) : ℂ) ∈ closure H ∩ ((fun t : ℝ => (t : ℂ)) '' Ioi x) := by
      refine ⟨?_, ⟨x + 1, by linarith, rfl⟩⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨((x + 1 : ℝ) : ℂ) + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
      · simp [H, half_pos hε]
      · simp [dist_eq_norm, abs_of_pos (half_pos hε), half_lt_self hε]
    exact hH_conn.isPreconnected.union' hR_conn.isPreconnected
      (by exact ⟨((x + 1 : ℝ) : ℂ), hcl.1, subset_closure hcl.2⟩) |>.isConnected
      ⟨((x + 1 : ℝ) : ℂ), Or.inr ⟨x + 1, by linarith, rfl⟩⟩
  have hne_x : ∀ z ∈ S, z ≠ (x : ℂ) := by
    rintro z (hz | ⟨t, ht, rfl⟩) heq
    · subst heq; simp [H] at hz
    · exact ht.ne' (Complex.ofReal_injective heq)
  have hnot_neg_real : ∀ z ∈ S, z - (x : ℂ) ∈ Complex.slitPlane := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact Or.inr (by simp [hz.ne'])
    · exact Or.inl (by simp; linarith)
  have hFnot_neg_real : ∀ z ∈ S, F z - F (x : ℂ) ∈ Complex.slitPlane := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · have hFz := hH hz
      exact Or.inr (by simp [hR x]; exact hFz.ne')
    · refine Or.inl ?_
      simp [hRmono ht]
  let g : ℂ → ℝ := fun z => ((z - (x : ℂ)).arg + L (x : ℂ) z - (F z - F (x : ℂ)).arg) / fullTurn
  have hg_cont : ContinuousOn g S := by
    have h1 : ContinuousOn (fun z => (z - (x : ℂ)).arg) S := fun z hz =>
      (Complex.continuousAt_arg (hnot_neg_real z hz)).comp_continuousWithinAt
        (continuousWithinAt_id.sub continuousWithinAt_const)
    have h2 : ContinuousOn (fun z => L (x : ℂ) z) S := by
      have hsub : (fun z => ((x : ℂ), z)) '' S ⊆ {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} := by
        rintro _ ⟨z, hz, rfl⟩; exact ⟨trivial, trivial, (hne_x z hz).symm⟩
      exact hPL.1.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => hsub ⟨z, hz, rfl⟩)
    have h3 : ContinuousOn (fun z => (F z - F (x : ℂ)).arg) S := fun z hz =>
      (Complex.continuousAt_arg (hFnot_neg_real z hz)).comp_continuousWithinAt
        ((F.continuous.continuousWithinAt).sub continuousWithinAt_const)
    exact ((h1.add h2).sub h3).div_const fullTurn
  have hg_int : ∀ z ∈ S, ∃ k : ℤ, g z = (k : ℝ) := fun z hz => by
    have hne : z - (x : ℂ) ≠ 0 := sub_ne_zero.2 (hne_x z hz)
    have hFne : F z - F (x : ℂ) ≠ 0 := sub_ne_zero.2 fun h => hne_x z hz (F.injective h)
    have hL := (hPL.2 (x : ℂ) trivial z trivial (hne_x z hz).symm).1
    have hprod := N27_2.arg_mul (N4_2.argOf_arg hne) hL
    have heq : (z - (x : ℂ)) * ((F z - F (x : ℂ)) / (z - (x : ℂ))) = F z - F (x : ℂ) :=
      mul_div_cancel₀ _ hne
    rw [heq] at hprod
    obtain ⟨k, hk⟩ := argOf_sub_argOf hprod (N4_2.argOf_arg hFne)
    refine ⟨k, ?_⟩
    dsimp only [g]; rw [hk, mul_div_cancel_right₀ _ fullTurn_pos.ne']
  have hbase : g ((x + 1 : ℝ) : ℂ) = 0 := by
    have h1 : (((x + 1 : ℝ) : ℂ) - (x : ℂ)).arg = 0 := by
      have : ((x + 1 : ℝ) : ℂ) - (x : ℂ) = (1 : ℝ) := by push_cast; ring
      rw [this, Complex.arg_ofReal_of_nonneg zero_le_one]
    have h2 : L (x : ℂ) ((x + 1 : ℝ) : ℂ) = 0 := hLreal x (x + 1) (by linarith)
    have h3 : (F ((x + 1 : ℝ) : ℂ) - F (x : ℂ)).arg = 0 := by
      have hre : 0 < (F ((x + 1 : ℝ) : ℂ) - F (x : ℂ)).re := by
        simp [hRmono (show x < x + 1 by linarith)]
      have him : (F ((x + 1 : ℝ) : ℂ) - F (x : ℂ)).im = 0 := by simp [hR]
      rw [show F ((x + 1 : ℝ) : ℂ) - F (x : ℂ) = ((F ((x + 1 : ℝ) : ℂ) - F (x : ℂ)).re : ℂ) from
        Complex.ext rfl (by simp [him]), Complex.arg_ofReal_of_nonneg hre.le]
    dsimp only [g]; rw [h1, h2, h3]; ring
  -- Continuous integer-valued function on connected `S` is constant `0`!
  have hconst : g w = 0 := by
    have hconn_im : IsConnected (g '' S) := hS_conn.image g hg_cont
    have h0_mem : (0 : ℝ) ∈ g '' S := ⟨((x + 1 : ℝ) : ℂ), Or.inr ⟨x + 1, by linarith, rfl⟩, hbase⟩
    have hw_mem : g w ∈ g '' S := ⟨w, Or.inl hw, rfl⟩
    by_contra hne
    have hmid : (g w) / 2 ∈ Ioo (min 0 (g w)) (max 0 (g w)) := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨by linarith, by linarith⟩
    -- Wait: pick `1/2` if `g w ≥ 1` or `-1/2` if `g w ≤ -1`!
    obtain ⟨k, hk⟩ := hg_int w (Or.inl hw)
    have hk0 : k ≠ 0 := fun h => hne (by rw [hk, h, Int.cast_zero])
    have hhalf_mem : (if 0 < k then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ g '' S := by
      refine hconn_im.Icc_subset ?_ ?_ ?_
      · split_ifs with hkpos; exact h0_mem; exact hw_mem
      · split_ifs with hkpos; exact hw_mem; exact h0_mem
      · split_ifs with hkpos
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
          exact ⟨by norm_num, by rw [hk]; linarith⟩
        · have hk1 : (k : ℝ) ≤ -1 := by
            have : k ≤ -1 := by omega
            exact_mod_cast this
          exact ⟨by rw [hk]; linarith, by norm_num⟩
    obtain ⟨z, hzS, hgz⟩ := hhalf_mem
    obtain ⟨m, hm⟩ := hg_int z hzS
    rw [hm] at hgz
    split_ifs at hgz with hkpos
    · have : (2 * m : ℤ) = 1 := by
        have : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · have : (2 * m : ℤ) = -1 := by
        have : ((2 * m : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
  dsimp only [g] at hconst
  have := (div_eq_zero_iff.1 hconst).resolve_right fullTurn_pos.ne'
  linarith

/-- **Zero-turn signed gap for boundary passages straightened onto the imaginary axis**:
Given `a = boundaryPassage k α c₁`, `b = boundaryPassage k β c₂` with `a.gateArc T`,
`b.gateArc t`, `a.firstAt b T s t`, and a half-plane homeomorphism `F` with `PairLift univ F L`
preserving `ℝ` (strictly increasing, `L = 0` on `ℝ`) and `H`, mapping `a([0, T])` strictly
increasingly onto `i * [0, 1]` and mapping `b([0, t))` into `{e.sign * w.re > 0, w.im ≥ 0}`:
then `a.signed b k s t e (b.offset - a.offset)` holds with `m = 0, n = 0`! -/
theorem signed_of_halfplane_straight {k α β : ℝ} {c₁ c₂ : Curve} {T s t : ℝ} {e : Side}
    (hfa : (boundaryPassage k α c₁).firstAt (boundaryPassage k β c₂) T s t)
    (ha_gate : (boundaryPassage k α c₁).gateArc T)
    (hb_gate : (boundaryPassage k β c₂).gateArc t)
    (ha_arg_spec : liftedSecants (Ico 0 1) (boundaryPassage k α c₁).pos (boundaryPassage k α c₁).arg ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, (boundaryPassage k α c₁).arg 0 u = ((boundaryPassage k α c₁).pos u - (boundaryPassage k α c₁).pos 0).arg)
    (hb_arg_spec : liftedSecants (Ico 0 1) (boundaryPassage k β c₂).pos (boundaryPassage k β c₂).arg ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, (boundaryPassage k β c₂).arg 0 v = ((boundaryPassage k β c₂).pos v - (boundaryPassage k β c₂).pos 0).arg)
    (ha_cont : ContinuousOn (boundaryPassage k α c₁).pos (Icc 0 T))
    (hb_cont : ContinuousOn (boundaryPassage k β c₂).pos (Icc 0 t))
    (ha0_real : ((boundaryPassage k α c₁).pos 0).im = 0)
    (hb0_real : ((boundaryPassage k β c₂).pos 0).im = 0)
    {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
    (hPL : PairLift univ F L)
    (hR : ∀ x : ℝ, (F x).im = 0)
    (hRmono : StrictMono (fun x : ℝ => (F x).re))
    (hH : MapsTo F H H)
    (hLreal : ∀ x y : ℝ, x < y → L x y = 0)
    (hFa_re : ∀ u ∈ Icc 0 T, (F ((boundaryPassage k α c₁).pos u)).re = 0)
    (hFa_im : StrictMonoOn (fun u => (F ((boundaryPassage k α c₁).pos u)).im) (Icc 0 T))
    (hFb_quad : ∀ v ∈ Ico 0 t, 0 < e.sign * (F ((boundaryPassage k β c₂).pos v)).re) :
    (boundaryPassage k α c₁).signed (boundaryPassage k β c₂) k s t e
      ((boundaryPassage k β c₂).offset - (boundaryPassage k α c₁).offset) := by
  set a := boundaryPassage k α c₁
  set b := boundaryPassage k β c₂
  have hpa : a.pairedAt b s t := ⟨hfa.2.2.1.1, hfa.2.2.2.1.1, hfa.2.2.2.2.1⟩
  have hs_pos : 0 < s := by
    have hmem : s ∈ a.I ∩ Iic T := hfa.2.2.1.2.1
    exact hmem.1.1
  have hs_lt_T : s < T := hfa.2.1
  have ht_pos : 0 < t := hb_gate.1
  -- Rotate `F` by `-π/2` and recenter at `F (a.pos s)`:
  -- `F₀(w) = (-I) * (F w - F (a.pos s))`, `L₀(z, w) = L z w - π/2`!
  let rot : ℂ ≃ₜ ℂ :=
    { toFun := fun w => -Complex.I * (w - F (a.pos s))
      invFun := fun w => Complex.I * w + F (a.pos s)
      left_inv := fun w => by ring_nf; simp
      right_inv := fun w => by ring_nf; simp
      continuous_toFun := continuous_const.mul (continuous_id.sub continuous_const)
      continuous_invFun := (continuous_const.mul continuous_id).add continuous_const }
  let F₀ : Flattening := ⟨F.trans rot, fun z w => L z w - π / 2⟩
  have hF₀_PL : PairLift univ F₀.F F₀.L := by
    refine ⟨hPL.1.sub continuousOn_const, fun z _ w _ hzw => ?_⟩
    have h1 := hPL.2 z trivial w trivial hzw
    refine ⟨?_, by dsimp only [F₀]; rw [h1.2]⟩
    have hdiv : (F₀.F w - F₀.F z) / (w - z) = (-Complex.I) * ((F w - F z) / (w - z)) := by
      dsimp only [F₀, rot, Homeomorph.trans_apply]; ring
    rw [hdiv]
    have hI : ArgOf (-(π / 2)) (-Complex.I) := by
      have harg : (-Complex.I).arg = -(π / 2) := by
        rw [Complex.arg_neg_I]
      simpa [harg] using N4_2.argOf_arg (neg_ne_zero.2 Complex.I_ne_zero)
    have hprod := N27_2.arg_mul hI h1.1
    simpa [F₀, sub_eq_add_neg, add_comm] using hprod
  have hF₀_straight : F₀.straight a s := by
    refine ⟨hF₀_PL, by simp [F₀, rot], Ioo 0 T, Ioo_mem_nhds hs_pos hs_lt_T, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hlt
      have him1 : (F₀.F (a.pos u₁)).re = (F (a.pos u₁)).im - (F (a.pos s)).im := by
        simp [F₀, rot, hFa_re u₁ ⟨hu₁.1.le, hu₁.2.le⟩, hFa_re s ⟨hs_pos.le, hs_lt_T.le⟩]
      have him2 : (F₀.F (a.pos u₂)).re = (F (a.pos u₂)).im - (F (a.pos s)).im := by
        simp [F₀, rot, hFa_re u₂ ⟨hu₂.1.le, hu₂.2.le⟩, hFa_re s ⟨hs_pos.le, hs_lt_T.le⟩]
      rw [him1, him2]
      exact sub_lt_sub_right (hFa_im ⟨hu₁.1.le, hu₁.2.le⟩ ⟨hu₂.1.le, hu₂.2.le⟩ hlt) _
    · intro u hu
      simp [F₀, rot, hFa_re u ⟨hu.1.le, hu.2.le⟩, hFa_re s ⟨hs_pos.le, hs_lt_T.le⟩]
  -- Height of `b` under `F₀`: for `v ∈ [0, t)`, `F₀.height e b v = e.sign * (F (b.pos v)).re > 0`!
  have hF₀_height : ∀ v ∈ Ico 0 t, F₀.height e b v = e.sign * (F (b.pos v)).re := fun v _ => by
    have hre_s : (F (a.pos s)).re = 0 := hFa_re s ⟨hs_pos.le, hs_lt_T.le⟩
    have him : (F₀.F (b.pos v)).im = -(F (b.pos v)).re := by
      simp [F₀, rot, hre_s]
    simp [Flattening.height, him]
  have hF₀_from : F₀.fromSide e b t := by
    have hpos : ∀ᶠ v in 𝓝[<] t, 0 < F₀.height e b v := by
      filter_upwards [Ioo_mem_nhdsLT ht_pos] with v hv
      rw [hF₀_height v ⟨hv.1.le, hv.2⟩]
      exact hFb_quad v ⟨hv.1.le, hv.2⟩
    exact ⟨hpos.mono fun _ h => h.le, hpos.frequently⟩
  -- Compute branch `m = 0` on `a`: `a.arg u₁ u₂ + L (a.pos u₁) (a.pos u₂) = π/2` for all `0 ≤ u₁ < u₂ ≤ T`!
  have ha_sec_eq : ∀ u₁ u₂, 0 ≤ u₁ → u₁ < u₂ → u₂ ≤ T →
      a.arg u₁ u₂ + L (a.pos u₁) (a.pos u₂) = π / 2 := by
    let D_a := secantDomain (Icc (0 : ℝ) T)
    have hDa_conn : IsConnected D_a := by
      have hconv : Convex ℝ D_a := fun p hp q hq a₁ b₁ ha₁ hb₁ hab =>
        ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
         ⟨by nlinarith [hp.2.1.1, hq.2.1.1], by nlinarith [hp.2.1.2, hq.2.1.2]⟩,
         by nlinarith [hp.2.2, hq.2.2]⟩
      exact hconv.isConnected ⟨(0, T), ⟨le_rfl, ha_gate.1.le⟩, ⟨ha_gate.1.le, le_rfl⟩, ha_gate.1⟩
    let ga : ℝ × ℝ → ℝ := fun p => (a.arg p.1 p.2 + L (a.pos p.1) (a.pos p.2) - π / 2) / fullTurn
    have hga_cont : ContinuousOn ga D_a := by
      have hD_sub : D_a ⊆ secantDomain (Ico 0 1) := fun p hp =>
        ⟨⟨hp.1.1, hp.1.2.trans_lt ha_gate.2.1⟩, ⟨hp.2.1.1, hp.2.1.2.trans_lt ha_gate.2.1⟩, hp.2.2⟩
      have h1 : ContinuousOn (Function.uncurry a.arg) D_a := ha_arg_spec.1.1.mono hD_sub
      have h2 : ContinuousOn (fun p : ℝ × ℝ => L (a.pos p.1) (a.pos p.2)) D_a := by
        refine hPL.1.comp
          ((ha_cont.comp continuousOn_fst fun _ hp => hp.1).prodMk
            (ha_cont.comp continuousOn_snd fun _ hp => hp.2.1)) ?_
        intro p hp
        exact ⟨trivial, trivial, ha_gate.2.2.1.ne hp.1 hp.2.1 hp.2.2.ne⟩
      exact ((h1.add h2).sub continuousOn_const).div_const fullTurn
    have hga_int : ∀ p ∈ D_a, ∃ m : ℤ, ga p = (m : ℝ) := fun p hp => by
      have hD_sub : p ∈ secantDomain (Ico 0 1) :=
        ⟨⟨hp.1.1, hp.1.2.trans_lt ha_gate.2.1⟩, ⟨hp.2.1.1, hp.2.1.2.trans_lt ha_gate.2.1⟩, hp.2.2⟩
      have hne : a.pos p.2 - a.pos p.1 ≠ 0 :=
        sub_ne_zero.2 (ha_gate.2.2.1.ne hp.1 hp.2.1 hp.2.2.ne).symm
      have hprod := N27_2.arg_mul (ha_arg_spec.1.2 p hD_sub)
        (hPL.2 (a.pos p.1) trivial (a.pos p.2) trivial (ha_gate.2.2.1.ne hp.1 hp.2.1 hp.2.2.ne)).1
      rw [mul_div_cancel₀ _ hne] at hprod
      have hdiff_eq : F (a.pos p.2) - F (a.pos p.1) =
          (((F (a.pos p.2)).im - (F (a.pos p.1)).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hFa_re p.1 hp.1, hFa_re p.2 hp.2.1]
      have him_pos : 0 < (F (a.pos p.2)).im - (F (a.pos p.1)).im :=
        sub_pos.2 (hFa_im hp.1 hp.2.1 hp.2.2)
      have harg_up : ArgOf (π / 2) (F (a.pos p.2) - F (a.pos p.1)) := by
        rw [hdiff_eq]
        have harg : ((((F (a.pos p.2)).im - (F (a.pos p.1)).im : ℝ) : ℂ) * Complex.I).arg = π / 2 := by
          rw [Complex.arg_mul_I_of_pos (by simp [him_pos])]
        simpa [harg] using N4_2.argOf_arg (mul_ne_zero (Complex.ofReal_ne_zero.2 him_pos.ne') Complex.I_ne_zero)
      obtain ⟨m, hm⟩ := argOf_sub_argOf hprod harg_up
      exact ⟨m, by dsimp only [ga]; rw [hm, mul_div_cancel_right₀ _ fullTurn_pos.ne']⟩
    have hga_base : ga (0, T) = 0 := by
      have ha0_eq : a.pos 0 = ((a.pos 0).re : ℂ) := Complex.ext rfl (by simp [ha0_real])
      have harg0 : a.arg 0 T = (a.pos T - a.pos 0).arg := ha_arg_spec.2 T ⟨ha_gate.1, ha_gate.2.1⟩
      have h3 := real_axis_pairLift_arg hPL hR hRmono hH hLreal (a.pos 0).re
        (ha_gate.2.2.2 ⟨ha_gate.1, le_rfl⟩)
      rw [← ha0_eq] at h3
      have hdiff : F (a.pos T) - F (a.pos 0) = (((F (a.pos T)).im - (F (a.pos 0)).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hFa_re 0 ⟨le_rfl, ha_gate.1.le⟩, hFa_re T ⟨ha_gate.1.le, le_rfl⟩]
      have him_pos : 0 < (F (a.pos T)).im - (F (a.pos 0)).im :=
        sub_pos.2 (hFa_im ⟨le_rfl, ha_gate.1.le⟩ ⟨ha_gate.1.le, le_rfl⟩ ha_gate.1)
      have hargF : (F (a.pos T) - F (a.pos 0)).arg = π / 2 := by
        rw [hdiff, Complex.arg_mul_I_of_pos (by simp [him_pos])]
      dsimp only [ga]; rw [harg0, h3, hargF]; ring
    intro u₁ u₂ hu₁ hlt hu₂
    have hp : (u₁, u₂) ∈ D_a := ⟨⟨hu₁, hlt.le.trans hu₂⟩, ⟨hu₁.trans hlt.le, hu₂⟩, hlt⟩
    have hga_zero : ga (u₁, u₂) = 0 := by
      have hconn_im := hDa_conn.image ga hga_cont
      by_contra hne
      obtain ⟨m, hm⟩ := hga_int (u₁, u₂) hp
      have hm0 : m ≠ 0 := fun h => hne (by rw [hm, h, Int.cast_zero])
      have h0_mem : (0 : ℝ) ∈ ga '' D_a := ⟨(0, T), ⟨⟨le_rfl, ha_gate.1.le⟩, ⟨ha_gate.1.le, le_rfl⟩, ha_gate.1⟩, hga_base⟩
      have hp_mem : ga (u₁, u₂) ∈ ga '' D_a := ⟨(u₁, u₂), hp, rfl⟩
      have hhalf : (if 0 < m then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ ga '' D_a := by
        refine hconn_im.Icc_subset ?_ ?_ ?_
        · split_ifs; exact h0_mem; exact hp_mem
        · split_ifs; exact hp_mem; exact h0_mem
        · split_ifs with hmpos
          · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
            exact ⟨by norm_num, by rw [hm]; linarith⟩
          · have : (m : ℝ) ≤ -1 := by have : m ≤ -1 := by omega; exact_mod_cast this
            exact ⟨by rw [hm]; linarith, by norm_num⟩
      obtain ⟨q, hq, hgq⟩ := hhalf
      obtain ⟨k', hk'⟩ := hga_int q hq
      rw [hk'] at hgq
      split_ifs at hgq
      · have : (2 * k' : ℤ) = 1 := by exact_mod_cast (show ((2 * k' : ℤ) : ℝ) = 1 by push_cast; linarith)
        omega
      · have : (2 * k' : ℤ) = -1 := by exact_mod_cast (show ((2 * k' : ℤ) : ℝ) = -1 by push_cast; linarith)
        omega
    dsimp only [ga] at hga_zero
    linarith [(div_eq_zero_iff.1 hga_zero).resolve_right fullTurn_pos.ne']
  -- Compute branch `n = 0` on `b`: for all `v ∈ [0, t)`, `F₀.angle b v t = halfArg e (-F₀.F (b.pos v))`!
  have hb_sec_eq : ∀ v ∈ Ico 0 t, F₀.angle b v t = Flattening.halfArg e (-F₀.F (b.pos v)) := by
    let gb : ℝ → ℝ := fun v => (F₀.angle b v t - Flattening.halfArg e (-F₀.F (b.pos v))) / fullTurn
    -- On `[0, t)`, `-F₀.F (b.pos v)` has `e.sign * (-F₀.F (b.pos v)).im = e.sign * (F (b.pos v)).re > 0`!
    have him_neg : ∀ v ∈ Ico 0 t, 0 < e.sign * (-F₀.F (b.pos v)).im := fun v hv => by
      have := hF₀_height v hv
      have hpos := hFb_quad v hv
      simp only [Flattening.height, neg_mul] at this
      simp only [Complex.neg_im, mul_neg]
      linarith
    have hhalf_cont : ContinuousOn (fun v => Flattening.halfArg e (-F₀.F (b.pos v))) (Ico 0 t) := by
      intro v hv
      have hne : (-F₀.F (b.pos v)).im ≠ 0 := by
        have hp := him_neg v hv
        cases e <;> simp [Side.sign] at hp <;> linarith
      cases e with
      | right =>
        simp only [Flattening.halfArg, Side.select]
        exact (Complex.continuousAt_arg (Or.inr hne)).comp_continuousWithinAt
          ((F₀.F.continuous.continuousWithinAt.comp (hb_cont.mono Ico_subset_Icc_self v hv) (mapsTo_univ _ _)).neg)
      | left =>
        simp only [Flattening.halfArg, Side.select]
        have hst : (star (-F₀.F (b.pos v))).im ≠ 0 := by simp [hne]
        exact ((Complex.continuousAt_arg (Or.inr hst)).comp_continuousWithinAt
          (Complex.continuous_conj.continuousWithinAt.comp
            ((F₀.F.continuous.continuousWithinAt.comp (hb_cont.mono Ico_subset_Icc_self v hv) (mapsTo_univ _ _)).neg)
            (mapsTo_univ _ _))).neg
    have hgb_cont : ContinuousOn gb (Ico 0 t) := by
      have h1 : ContinuousOn (fun v => b.arg v t) (Ico 0 t) := by
        refine hb_arg_spec.1.1.comp (continuousOn_id.prodMk continuousOn_const) fun v hv => ?_
        exact ⟨⟨hv.1, hv.2.trans hb_gate.2.1⟩, ⟨ht_pos.le, hb_gate.2.1⟩, hv.2⟩
      have h2 : ContinuousOn (fun v => F₀.L (b.pos v) (b.pos t)) (Ico 0 t) := by
        refine hF₀_PL.1.comp
          ((hb_cont.mono Ico_subset_Icc_self).prodMk continuousOn_const) fun v hv => ?_
        exact ⟨trivial, trivial, hb_gate.2.2.1.ne (Ico_subset_Icc_self hv) ⟨ht_pos.le, le_rfl⟩ hv.2.ne⟩
      exact ((h1.add h2).sub hhalf_cont).div_const fullTurn
    have hgb_int : ∀ v ∈ Ico 0 t, ∃ n : ℤ, gb v = (n : ℝ) := fun v hv => by
      have hne : b.pos t - b.pos v ≠ 0 :=
        sub_ne_zero.2 (hb_gate.2.2.1.ne (Ico_subset_Icc_self hv) ⟨ht_pos.le, le_rfl⟩ hv.2.ne).symm
      have hprod := N27_2.arg_mul
        (hb_arg_spec.1.2 (v, t) ⟨⟨hv.1, hv.2.trans hb_gate.2.1⟩, ⟨ht_pos.le, hb_gate.2.1⟩, hv.2⟩)
        (hF₀_PL.2 (b.pos v) trivial (b.pos t) trivial
          (hb_gate.2.2.1.ne (Ico_subset_Icc_self hv) ⟨ht_pos.le, le_rfl⟩ hv.2.ne)).1
      rw [mul_div_cancel₀ _ hne] at hprod
      have hFt0 : F₀.F (b.pos t) = 0 := by rw [← hfa.2.2.2.2.1]; exact hF₀_straight.2.1
      rw [hFt0, zero_sub] at hprod
      have harg_half : ArgOf (Flattening.halfArg e (-F₀.F (b.pos v))) (-F₀.F (b.pos v)) := by
        have hnz : -F₀.F (b.pos v) ≠ 0 := by
          intro h0; have := him_neg v hv; rw [h0] at this; simp at this
        cases e with
        | right => simpa [Flattening.halfArg, Side.select] using N4_2.argOf_arg hnz
        | left =>
          have hpos_im : (-F₀.F (b.pos v)).im < 0 := by
            have := him_neg v hv; simp [Side.sign] at this; linarith
          have harg_conj : (star (-F₀.F (b.pos v))).arg = -(-F₀.F (b.pos v)).arg := by
            rw [Complex.star_def, Complex.arg_conj]
            simp [show (-F₀.F (b.pos v)).arg ≠ π from fun h => by
              have := Complex.arg_eq_pi_iff.1 h; linarith]
          simpa [Flattening.halfArg, Side.select, harg_conj] using N4_2.argOf_arg hnz
      obtain ⟨n, hn⟩ := argOf_sub_argOf hprod harg_half
      exact ⟨n, by dsimp only [gb, Flattening.angle]; rw [hn, mul_div_cancel_right₀ _ fullTurn_pos.ne']⟩
    have hgb_base : gb 0 = 0 := by
      have hb0_eq : b.pos 0 = ((b.pos 0).re : ℂ) := Complex.ext rfl (by simp [hb0_real])
      have harg0 : b.arg 0 t = (b.pos t - b.pos 0).arg := hb_arg_spec.2 t ⟨hb_gate.1, hb_gate.2.1⟩
      have h3 := real_axis_pairLift_arg hPL hR hRmono hH hLreal (b.pos 0).re
        (hb_gate.2.2.2 ⟨hb_gate.1, le_rfl⟩)
      rw [← hb0_eq] at h3
      -- Now `F₀.angle b 0 t = (F (b.pos t) - F (b.pos 0)).arg - π/2`!
      -- Since `F (b.pos t) = F (a.pos s) ∈ i * (0, ∞)` and `F (b.pos 0) ∈ ℝ` with `e.sign * (F (b.pos 0)).re > 0`:
      -- * If `e = .right`: `F (b.pos t) - F (b.pos 0)` has `re < 0, im > 0`, so its `.arg ∈ (π/2, π)`,
      --   hence `F₀.angle b 0 t ∈ (0, π/2) ⊆ (0, π)`, and `halfArg .right (-F₀.F (b.pos 0)) ∈ (0, π)`!
      -- * If `e = .left`: `F (b.pos t) - F (b.pos 0)` has `re > 0, im > 0`, so its `.arg ∈ (0, π/2)`,
      --   hence `F₀.angle b 0 t ∈ (-π/2, 0) ⊆ (-π, 0)`, and `halfArg .left (-F₀.F (b.pos 0)) ∈ (-π, 0)`!
      obtain ⟨n, hn⟩ := hgb_int 0 ⟨le_rfl, ht_pos⟩
      have hF0_im_pos : 0 < (F (b.pos t) - F (b.pos 0)).im := by
        have hbt : F (b.pos t) ∈ H := hH (hb_gate.2.2.2 ⟨hb_gate.1, le_rfl⟩)
        have hb0_im : (F (b.pos 0)).im = 0 := by rw [hb0_eq]; exact hR _
        simp [H] at hbt; simp [hb0_im, hbt]
      have hF0_re_sign : e.sign * (F (b.pos t) - F (b.pos 0)).re < 0 := by
        have hre_t : (F (b.pos t)).re = 0 := by rw [← hfa.2.2.2.2.1]; exact hFa_re s ⟨hs_pos.le, hs_lt_T.le⟩
        have hre_0 := hFb_quad 0 ⟨le_rfl, ht_pos⟩
        simp only [Complex.sub_re, hre_t, zero_sub, mul_neg]; linarith
      have hang_eq : F₀.angle b 0 t = (F (b.pos t) - F (b.pos 0)).arg - π / 2 := by
        dsimp only [Flattening.angle, F₀]; rw [harg0]; linarith
      have hn0 : n = 0 := by
        have hdiff : F₀.angle b 0 t - Flattening.halfArg e (-F₀.F (b.pos 0)) = n * fullTurn := by
          have := (div_eq_iff fullTurn_pos.ne').1 hn
          simpa [gb] using this
        cases e with
        | right =>
          have h1 : π / 2 < (F (b.pos t) - F (b.pos 0)).arg ∧ (F (b.pos t) - F (b.pos 0)).arg < π := by
            simp [Side.sign] at hF0_re_sign
            exact ⟨(Complex.arg_mem_Ioo_pi_div_two_pi_iff.2 ⟨hF0_re_sign, hF0_im_pos⟩).1,
                   (Complex.arg_mem_Ioo_pi_div_two_pi_iff.2 ⟨hF0_re_sign, hF0_im_pos⟩).2⟩
          have h2 : 0 < Flattening.halfArg .right (-F₀.F (b.pos 0)) ∧
              Flattening.halfArg .right (-F₀.F (b.pos 0)) < π := by
            have him := him_neg 0 ⟨le_rfl, ht_pos⟩
            simp [Side.sign] at him
            exact ⟨Complex.arg_pos_iff.2 (Or.inr him), (Complex.arg_lt_pi_iff.2 (Or.inr him.ne'))⟩
          have hlt : |((n : ℝ) * fullTurn)| < fullTurn := by
            rw [← hdiff, hang_eq, abs_lt, fullTurn]
            constructor <;> linarith [Real.pi_pos]
          have habs : |(n : ℝ)| < 1 := by
            rw [abs_mul, abs_of_pos fullTurn_pos] at hlt
            nlinarith [fullTurn_pos]
          have : |n| < 1 := by exact_mod_cast habs
          omega
        | left =>
          have h1 : 0 < (F (b.pos t) - F (b.pos 0)).arg ∧ (F (b.pos t) - F (b.pos 0)).arg < π / 2 := by
            simp [Side.sign] at hF0_re_sign
            exact ⟨Complex.arg_pos_iff.2 (Or.inr hF0_im_pos),
                   Complex.arg_lt_pi_div_two_iff.2 (Or.inl (by linarith))⟩
          have h2 : -π < Flattening.halfArg .left (-F₀.F (b.pos 0)) ∧
              Flattening.halfArg .left (-F₀.F (b.pos 0)) < 0 := by
            have him := him_neg 0 ⟨le_rfl, ht_pos⟩
            simp [Side.sign] at him
            have him_st : 0 < (star (-F₀.F (b.pos 0))).im := by simp; linarith
            simp only [Flattening.halfArg, Side.select]
            exact ⟨by linarith [Complex.arg_lt_pi_iff.2 (Or.inr him_st.ne')],
                   by linarith [Complex.arg_pos_iff.2 (Or.inr him_st)]⟩
          have hlt : |((n : ℝ) * fullTurn)| < fullTurn := by
            rw [← hdiff, hang_eq, abs_lt, fullTurn]
            constructor <;> linarith [Real.pi_pos]
          have habs : |(n : ℝ)| < 1 := by
            rw [abs_mul, abs_of_pos fullTurn_pos] at hlt
            nlinarith [fullTurn_pos]
          have : |n| < 1 := by exact_mod_cast habs
          omega
      rw [hn, hn0, Int.cast_zero]
    intro v hv
    have hgb_zero : gb v = 0 := by
      have hconn_im := (isConnected_Ico ht_pos).image gb hgb_cont
      by_contra hne
      obtain ⟨n, hn⟩ := hgb_int v hv
      have hn0 : n ≠ 0 := fun h => hne (by rw [hn, h, Int.cast_zero])
      have h0_mem : (0 : ℝ) ∈ gb '' Ico 0 t := ⟨0, ⟨le_rfl, ht_pos⟩, hgb_base⟩
      have hv_mem : gb v ∈ gb '' Ico 0 t := ⟨v, hv, rfl⟩
      have hhalf : (if 0 < n then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ gb '' Ico 0 t := by
        refine hconn_im.Icc_subset ?_ ?_ ?_
        · split_ifs; exact h0_mem; exact hv_mem
        · split_ifs; exact hv_mem; exact h0_mem
        · split_ifs with hnpos
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
            exact ⟨by norm_num, by rw [hn]; linarith⟩
          · have : (n : ℝ) ≤ -1 := by have : n ≤ -1 := by omega; exact_mod_cast this
            exact ⟨by rw [hn]; linarith, by norm_num⟩
      obtain ⟨q, hq, hgq⟩ := hhalf
      obtain ⟨k', hk'⟩ := hgb_int q hq
      rw [hk'] at hgq
      split_ifs at hgq
      · have : (2 * k' : ℤ) = 1 := by exact_mod_cast (show ((2 * k' : ℤ) : ℝ) = 1 by push_cast; linarith)
        omega
      · have : (2 * k' : ℤ) = -1 := by exact_mod_cast (show ((2 * k' : ℤ) : ℝ) = -1 by push_cast; linarith)
        omega
    dsimp only [gb] at hgb_zero
    linarith [(div_eq_zero_iff.1 hgb_zero).resolve_right fullTurn_pos.ne']
  -- Assemble `a.signed b k s t e (b.offset - a.offset)` with `m = 0, n = 0`!
  refine ⟨hpa, F₀, hF₀_straight, hF₀_from, 0, 0, ⟨?_, ?_⟩, by simp⟩
  · filter_upwards [Ioo_mem_nhdsGT hs_lt_T] with u hu
    dsimp only [Flattening.angle, F₀]
    rw [Int.cast_zero, mul_zero]
    have := ha_sec_eq s u hs_pos.le hu.1 hu.2.le
    linarith
  · filter_upwards [Ioo_mem_nhdsLT ht_pos] with v hv
    rw [Int.cast_zero, mul_zero, add_zero]
    exact hb_sec_eq v ⟨hv.1.le, hv.2⟩

/-! ## Section 3: The three active regimes (`> 0`, `= 0`, `< 0`) and `≥ 2λ - πχ` -/

/-- **Regime 1 (bouncing `0 < Δ < 2λ - πχ`) at ANY `pairedAt` (no `firstAt` required!)**:
Applies to arbitrary later fresh contacts (including infinitely many accumulating horizontal
contacts) using `signed_unique_at_pairedAt`, `flattenings_same_side`, and `noCommonNear`. -/
theorem rule_of_positive_gateOrder_at_pairedAt {k : ℝ} (hk : flowing k) {e : Side}
    {a b : Passage} {s t d : ℝ}
    (hΔ : e.sign * d ∈ Ioo 0 (2 * lam k - π * chi k))
    (hon : a.onSide b s t e)
    (hsig : a.signed b k s t e d)
    (hnc : a.noCommonNear b s t) :
    a.rule b k s t := by
  have hpa : a.pairedAt b s t := hon.1
  have hchi : 0 < chi k := chi_pos hk
  have hΔ_in : e.sign * d ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) :=
    ⟨by linarith [hΔ.1, mul_pos Real.pi_pos hchi], hΔ.2⟩
  have hno_cross : ∀ e' : Side, ¬ a.crossesAt b s t e' := fun e' hcr => by
    obtain ⟨_, F₁, hF₁, hge⟩ := hon
    obtain ⟨_, F₂, hF₂, hsw⟩ := hcr
    obtain ⟨W, hW, hsame⟩ := flattenings_same_side hpa.1 hF₁ hF₂
    obtain ⟨db, hdb, _, hcb, _, _⟩ := hpa.2
    have hca : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hge₂ : ∀ᶠ u in 𝓝 t, 0 ≤ F₂.height e b u := by
      filter_upwards [hge, hca.tendsto.eventually (hpa.2.2 ▸ hW)] with u hu huW
      cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul] at hu ⊢
      · exact not_lt.1 fun hlt => not_lt.2 hu ((hsame _ huW).2.2 hlt)
      · exact neg_nonneg.2 (not_lt.1 fun hlt => not_lt.2 (neg_nonneg.1 hu) ((hsame _ huW).1.2 hlt))
    by_cases he : e' = e
    · subst he
      obtain ⟨u, hu1, hu2⟩ := (hsw.2.and_eventually (mem_nhdsWithin_of_mem_nhds hge₂)).exists
      have : F₂.height e.opp b u = -F₂.height e b u := by
        cases e <;> simp [Flattening.height, Side.sign, Side.opp]
      linarith
    · have heopp : e' = e.opp := by cases e <;> cases e' <;> simp_all [Side.opp]
      subst heopp
      obtain ⟨u, hu1, hu2⟩ := (hsw.1.and_eventually (mem_nhdsWithin_of_mem_nhds hge₂)).exists
      have : F₂.height e.opp b u = -F₂.height e b u := by
        cases e <;> simp [Flattening.height, Side.sign, Side.opp]
      linarith
  have hno_match : ¬ a.matchedOut b k s t := fun ⟨u, hu, v, hv, hsu, htv, hag⟩ => by
    obtain ⟨N, hN, V, hV, hno⟩ := hnc
    exact hno s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV) ⟨u, hu, v, hv, hsu, htv, hag.1⟩
  refine ⟨⟨e, d, hsig⟩, fun e' d' hsed => ?_, fun e' hcr => absurd hcr (hno_cross e')⟩
  obtain ⟨rfl, rfl⟩ := signed_unique_at_pairedAt hsed hsig
  refine ⟨hΔ_in, raises_of_signed hsig,
    ⟨fun hlt => absurd hlt (not_lt.2 hΔ.1.le), fun hcr => absurd hcr (hno_cross e)⟩,
    ⟨fun heq => absurd heq hΔ.1.ne', fun hm => absurd hm hno_match⟩,
    ⟨fun _ => ⟨hon, hnc⟩, fun _ => hΔ.1⟩⟩

/-- **Regime 1 (bouncing `0 < Δ < 2λ - πχ`)**: preserved `firstAt` wrapper around
`rule_of_positive_gateOrder_at_pairedAt`. -/
theorem rule_of_gateOrder {k : ℝ} (hk : flowing k) {e : Side} {a b : Passage} {T s t d : ℝ}
    (_hfa : a.firstAt b T s t)
    (hΔ : e.sign * d ∈ Ioo 0 (2 * lam k - π * chi k))
    (hon : a.onSide b s t e)
    (hsig : a.signed b k s t e d)
    (hnc : a.noCommonNear b s t) :
    a.rule b k s t :=
  rule_of_positive_gateOrder_at_pairedAt hk hΔ hon hsig hnc

/-- **Regime 2 (merging `Δ = 0`)**: given `a.signed b k s t e 0` and a local strictly increasing
continuous outgoing match `φ : [s, u] → [t, v]` (as yielded by `AgreeAsCurvesAfter`),
proves full `a.rule b k s t`! -/
theorem rule_of_merge_signed {k : ℝ} (hk : flowing k) {e : Side} {a b : Passage} {T s t u v : ℝ}
    (hfa : a.firstAt b T s t)
    (hsig : a.signed b k s t e 0)
    (hu : u ∈ a.I) (hv : v ∈ b.I) (hsu : s < u) (htv : t < v)
    {φ : ℝ → ℝ} (hφs : φ s = t) (hφu : φ u = v)
    (hφm : StrictMonoOn φ (Icc s u)) (hφc : ContinuousOn φ (Icc s u))
    (hφp : ∀ x ∈ Icc s u, b.pos (φ x) = a.pos x) :
    a.rule b k s t := by
  have hchi : 0 < chi k := chi_pos hk
  have h2l : 0 < 2 * lam k - π * chi k := two_lam_sub_pi_chi_pos hk
  obtain ⟨_, F₁, hF₁, hfrom₁, m, n, hbr₁, hd₀⟩ := hsig
  obtain ⟨da, hda, haI, hca, hia, hasec⟩ := hfa.2.2.1.1
  obtain ⟨db, hdb, hbI, hcb, hib, hbsec⟩ := hfa.2.2.2.1.1
  obtain ⟨N, hN, hNmono, hNim⟩ := hF₁.2.2
  -- Shrink `[s, u]` to `[s, u']` lying inside `Icc (s - da) (s + da) ∩ N` with `φ u' ≤ t + db`
  -- and with `F₁.angle a s r = fullTurn * m` on `(s, u']`!
  obtain ⟨δN, hδN, hδN_sub⟩ := Metric.mem_nhds_iff.1 hN
  have hbr_a : ∀ᶠ r in 𝓝[>] s, F₁.angle a s r = fullTurn * m := hbr₁.1
  obtain ⟨δbr, hδbr, hδbr_spec⟩ := Metric.eventually_nhdsWithin_iff.1 hbr_a
  have hφ_lim : Tendsto φ (𝓝[Icc s u] s) (𝓝 t) := by
    simpa [hφs] using hφc s ⟨le_rfl, hsu.le⟩
  obtain ⟨δφ, hδφ, hδφ_spec⟩ := Metric.eventually_nhdsWithin_iff.1
    (hφ_lim.eventually (Metric.ball_mem_nhds t (half_pos hdb)))
  let δ := min (min (min (u - s) (da / 2)) (min (δN / 2) (δbr / 2))) (δφ / 2)
  have hδ : 0 < δ := lt_min (lt_min (lt_min (sub_pos.2 hsu) (half_pos hda))
    (lt_min (half_pos hδN) (half_pos hδbr))) (half_pos hδφ)
  let u' := s + δ
  let v' := φ u'
  have hsu' : s < u' := by dsimp only [u']; linarith
  have hu'u : u' ≤ u := by
    have : δ ≤ u - s := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    dsimp only [u']; linarith
  have hu'_da : Icc s u' ⊆ Icc (s - da) (s + da) := fun r hr => by
    have : δ ≤ da / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hu'_N : Icc s u' ⊆ N := fun r hr => by
    have : δ ≤ δN / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    exact hδN_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]; linarith [hr.2])
  have htv' : t < v' := by rw [← hφs]; exact hφm ⟨le_rfl, hsu.le⟩ ⟨hsu'.le, hu'u⟩ hsu'
  have hv'_db : Icc t v' ⊆ Icc (t - db) (t + db) := fun q hq => by
    have hδ_lt : δ < δφ := (min_le_right _ _).trans_lt (half_lt_self hδφ)
    have hdist : dist (φ u') t < db / 2 :=
      hδφ_spec (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hδ.le]; exact hδ_lt) ⟨hsu'.le, hu'u⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 htv')] at hdist
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hu'_I : u' ∈ a.I := haI (hu'_da ⟨hsu'.le, le_rfl⟩)
  have hv'_I : v' ∈ b.I := hbI (hv'_db ⟨htv'.le, le_rfl⟩)
  -- On `[s, u']`, `a.piece s u' = b.piece t v'`!
  have hpiece : a.piece s u' = b.piece t v' :=
    piece_eq_of_strictMono_match hsu' htv' (hca.mono hu'_da) (hcb.mono hv'_db)
      hφs rfl (hφm.mono (Icc_subset_Icc_right hu'u)) (hφc.mono (Icc_subset_Icc_right hu'u))
      (fun x hx => hφp x (Icc_subset_Icc_right hu'u hx))
  -- Compute `F₁.angle a p₁ p₂ = fullTurn * m` on `secantDomain (Icc s u')`!
  have hFa_pos : ∀ p₁ p₂, p₁ ∈ Icc s u' → p₂ ∈ Icc s u' → p₁ < p₂ →
      0 < (F₁.F (a.pos p₂) - F₁.F (a.pos p₁)).re ∧ (F₁.F (a.pos p₂) - F₁.F (a.pos p₁)).im = 0 :=
    fun p₁ p₂ hp₁ hp₂ hlt =>
      ⟨sub_pos.2 (hNmono (hu'_N hp₁) (hu'_N hp₂) hlt),
       by simp [hNim p₁ (hu'_N hp₁), hNim p₂ (hu'_N hp₂)]⟩
  have ha_ang : ∀ p₁ p₂, p₁ ∈ Icc s u' → p₂ ∈ Icc s u' → p₁ < p₂ →
      F₁.angle a p₁ p₂ = fullTurn * m := by
    let Da := secantDomain (Icc s u')
    have hDa_conn : IsConnected Da :=
      (show Convex ℝ Da from fun p hp q hq a₁ b₁ ha₁ hb₁ hab =>
        ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
         ⟨by nlinarith [hp.2.1.1, hq.2.1.1], by nlinarith [hp.2.1.2, hq.2.1.2]⟩,
         by nlinarith [hp.2.2, hq.2.2]⟩).isConnected ⟨(s, u'), ⟨le_rfl, hsu'.le⟩, ⟨hsu'.le, le_rfl⟩, hsu'⟩
    let ga : ℝ × ℝ → ℝ := fun p => (F₁.angle a p.1 p.2 - fullTurn * m) / fullTurn
    have hga_cont : ContinuousOn ga Da := by
      have h1 : ContinuousOn (Function.uncurry a.arg) Da :=
        hasec.1.mono fun p hp => ⟨hu'_da hp.1, hu'_da hp.2.1, hp.2.2⟩
      have h2 : ContinuousOn (fun p : ℝ × ℝ => F₁.L (a.pos p.1) (a.pos p.2)) Da :=
        hF₁.1.1.comp (((hca.mono hu'_da).comp continuousOn_fst fun _ hp => hp.1).prodMk
          ((hca.mono hu'_da).comp continuousOn_snd fun _ hp => hp.2.1))
          fun p hp => ⟨trivial, trivial, hia.ne (hu'_da hp.1) (hu'_da hp.2.1) hp.2.2.ne⟩
      exact ((h1.add h2).sub continuousOn_const).div_const fullTurn
    have hga_int : ∀ p ∈ Da, ∃ k' : ℤ, ga p = (k' : ℝ) := fun p hp => by
      have hne : a.pos p.2 - a.pos p.1 ≠ 0 :=
        sub_ne_zero.2 (hia.ne (hu'_da hp.1) (hu'_da hp.2.1) hp.2.2.ne).symm
      have hprod := N27_2.arg_mul (hasec.2 p ⟨hu'_da hp.1, hu'_da hp.2.1, hp.2.2⟩)
        (hF₁.1.2 (a.pos p.1) trivial (a.pos p.2) trivial (hia.ne (hu'_da hp.1) (hu'_da hp.2.1) hp.2.2.ne)).1
      rw [mul_div_cancel₀ _ hne] at hprod
      have hpos := hFa_pos p.1 p.2 hp.1 hp.2.1 hp.2.2
      have harg0 : ArgOf 0 (F₁.F (a.pos p.2) - F₁.F (a.pos p.1)) := by
        have heq : F₁.F (a.pos p.2) - F₁.F (a.pos p.1) = ((F₁.F (a.pos p.2) - F₁.F (a.pos p.1)).re : ℂ) :=
          Complex.ext rfl (by simp [hpos.2])
        rw [heq]
        simpa [Complex.arg_ofReal_of_nonneg hpos.1.le] using
          N4_2.argOf_arg (Complex.ofReal_ne_zero.2 hpos.1.ne')
      obtain ⟨k', hk'⟩ := argOf_sub_argOf hprod harg0
      refine ⟨k' - m, ?_⟩
      dsimp only [ga, Flattening.angle]; push_cast; rw [sub_zero] at hk'
      rw [hk']; field_simp [fullTurn_pos.ne']; ring
    have hga_base : ga (s, u') = 0 := by
      have hδ_lt : δ < δbr := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hδbr))
      have heq := hδbr_spec (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hδ.le]; exact hδ_lt) hsu'
      dsimp only [ga]; rw [heq, sub_self, zero_div]
    intro p₁ p₂ hp₁ hp₂ hlt
    have hp : (p₁, p₂) ∈ Da := ⟨hp₁, hp₂, hlt⟩
    have h0 : ga (p₁, p₂) = 0 := by
      by_contra hne
      obtain ⟨k', hk'⟩ := hga_int (p₁, p₂) hp
      have hk0 : k' ≠ 0 := fun h => hne (by rw [hk', h, Int.cast_zero])
      have hconn_im := hDa_conn.image ga hga_cont
      have h0_mem : (0 : ℝ) ∈ ga '' Da := ⟨(s, u'), ⟨⟨le_rfl, hsu'.le⟩, ⟨hsu'.le, le_rfl⟩, hsu'⟩, hga_base⟩
      have hp_mem : ga (p₁, p₂) ∈ ga '' Da := ⟨(p₁, p₂), hp, rfl⟩
      have hhalf : (if 0 < k' then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ ga '' Da := by
        refine hconn_im.Icc_subset ?_ ?_ ?_
        · split_ifs; exact h0_mem; exact hp_mem
        · split_ifs; exact hp_mem; exact h0_mem
        · split_ifs with hkpos
          · have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hkpos
            exact ⟨by norm_num, by rw [hk']; linarith⟩
          · have : (k' : ℝ) ≤ -1 := by have : k' ≤ -1 := by omega; exact_mod_cast this
            exact ⟨by rw [hk']; linarith, by norm_num⟩
      obtain ⟨q, hq, hgq⟩ := hhalf
      obtain ⟨j', hj'⟩ := hga_int q hq
      rw [hj'] at hgq
      split_ifs at hgq
      · have : (2 * j' : ℤ) = 1 := by exact_mod_cast (show ((2 * j' : ℤ) : ℝ) = 1 by push_cast; linarith)
        omega
      · have : (2 * j' : ℤ) = -1 := by exact_mod_cast (show ((2 * j' : ℤ) : ℝ) = -1 by push_cast; linarith)
        omega
    dsimp only [ga] at h0
    linarith [(div_eq_zero_iff.1 h0).resolve_right fullTurn_pos.ne']
  -- Compute `F₁.angle b q₁ q₂ = fullTurn * n` on `secantDomain (Icc t v')`!
  -- First pick `p < t` arbitrarily close to `t` with `0 < F₁.height e b p` and `F₁.angle b p t = halfArg e (-F₁.F (b.pos p)) + fullTurn * n`.
  -- Along `q ∈ [t, v']`, `F₁.F (b.pos q) ∈ [0, ∞)` and `e.sign * (-F₁.F (b.pos p)).im > 0`,
  -- so `F₁.F (b.pos q) - F₁.F (b.pos p)` stays strictly in `{e.sign * w.im > 0}`!
  -- Letting `p → t⁻` along such points gives `F₁.angle b t v' = 0 + fullTurn * n`!
  have hb_ang : ∀ q₁ q₂, q₁ ∈ Icc t v' → q₂ ∈ Icc t v' → q₁ < q₂ →
      F₁.angle b q₁ q₂ = fullTurn * n := by
    have hsurj : SurjOn φ (Icc s u') (Icc t v') := fun q hq => by
      obtain ⟨r, hr, hφr⟩ := intermediate_value_Icc hsu'.le (hφc.mono (Icc_subset_Icc_right hu'u))
        (by rw [hφs]; exact hq)
      exact ⟨r, hr, hφr⟩
    have hFb_real : ∀ q ∈ Icc t v', 0 ≤ (F₁.F (b.pos q)).re ∧ (F₁.F (b.pos q)).im = 0 ∧
        (t < q → 0 < (F₁.F (b.pos q)).re) := fun q hq => by
      obtain ⟨r, hr, rfl⟩ := hsurj hq
      rw [hφp r (Icc_subset_Icc_right hu'u hr)]
      refine ⟨?_, hNim r (hu'_N hr), fun hlt => ?_⟩
      · rcases eq_or_lt_of_le hr.1 with rfl | hsr
        · rw [hF₁.2.1]; simp
        · have := hFa_pos s r ⟨le_rfl, hsu'.le⟩ hr hsr
          rw [hF₁.2.1, sub_zero] at this; exact this.1.le
      · have hsr : s < r := by
          rcases eq_or_lt_of_le hr.1 with rfl | hsr
          · exact absurd hlt (by rw [hφs]; exact lt_irrefl _)
          · exact hsr
        have := hFa_pos s r ⟨le_rfl, hsu'.le⟩ hr hsr
        rw [hF₁.2.1, sub_zero] at this; exact this.1
    have hFb_pos : ∀ q₁ q₂, q₁ ∈ Icc t v' → q₂ ∈ Icc t v' → q₁ < q₂ →
        0 < (F₁.F (b.pos q₂) - F₁.F (b.pos q₁)).re ∧ (F₁.F (b.pos q₂) - F₁.F (b.pos q₁)).im = 0 :=
      fun q₁ q₂ hq₁ hq₂ hlt => by
        obtain ⟨r₁, hr₁, rfl⟩ := hsurj hq₁
        obtain ⟨r₂, hr₂, rfl⟩ := hsurj hq₂
        have hrlt : r₁ < r₂ := by
          by_contra hge; push_neg at hge
          have := (hφm.mono (Icc_subset_Icc_right hu'u)).monotoneOn hr₂ hr₁ hge
          linarith
        rw [hφp r₁ (Icc_subset_Icc_right hu'u hr₁), hφp r₂ (Icc_subset_Icc_right hu'u hr₂)]
        exact hFa_pos r₁ r₂ hr₁ hr₂ hrlt
    -- Compute `F₁.angle b t v' = fullTurn * n` by continuity from `p < t`!
    have hbase_tv : F₁.angle b t v' = fullTurn * n := by
      have hcont_p : ContinuousWithinAt (fun p => F₁.angle b p v') (Iio t) t := by
        have h1 : ContinuousWithinAt (fun p => b.arg p v') (Iio t) t :=
          (hbsec.1.comp (continuousOn_id.prodMk continuousOn_const) fun p hp =>
            ⟨⟨hp.1, hp.2.le.trans (by linarith : t ≤ t + db)⟩, hv'_db ⟨htv'.le, le_rfl⟩,
             hp.2.trans htv'⟩).continuousWithinAt ⟨by linarith, le_rfl⟩ |>.mono_of_mem_nhdsWithin
            (Ioo_mem_nhdsLT (by linarith : t - db < t))
        have h2 : ContinuousWithinAt (fun p => F₁.L (b.pos p) (b.pos v')) (Iio t) t :=
          (hF₁.1.1.comp ((hcb.mono (Icc_subset_Icc_right (by linarith : t ≤ t + db))).prodMk continuousOn_const)
            fun p hp => ⟨trivial, trivial, hib.ne ⟨hp.1, hp.2.trans (by linarith)⟩ (hv'_db ⟨htv'.le, le_rfl⟩)
              (hp.2.trans_lt htv').ne⟩).continuousWithinAt ⟨by linarith, le_rfl⟩ |>.mono_of_mem_nhdsWithin
            (Ioo_mem_nhdsLT (by linarith : t - db < t))
        exact h1.add h2
      have hlim_half : Tendsto (fun p => Flattening.halfArg e (F₁.F (b.pos v') - F₁.F (b.pos p)))
          (𝓝[<] t) (𝓝 0) := by
        have hv'_re : 0 < (F₁.F (b.pos v')).re := (hFb_real v' ⟨htv'.le, le_rfl⟩).2.2 htv'
        have hv'_im : (F₁.F (b.pos v')).im = 0 := (hFb_real v' ⟨htv'.le, le_rfl⟩).2.1
        have hdiff_lim : Tendsto (fun p => F₁.F (b.pos v') - F₁.F (b.pos p)) (𝓝[<] t) (𝓝 (F₁.F (b.pos v'))) := by
          have hcb_t : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
          have hFt0 : F₁.F (b.pos t) = 0 := by rw [← hfa.2.2.2.2.1]; exact hF₁.2.1
          simpa [hFt0, sub_zero] using (tendsto_const_nhds.sub
            ((F₁.F.continuous.continuousAt.comp hcb_t).tendsto.mono_left nhdsWithin_le_nhds))
        have hslit : F₁.F (b.pos v') ∈ Complex.slitPlane := Or.inl hv'_re
        have harg0 : (F₁.F (b.pos v')).arg = 0 := by
          rw [show F₁.F (b.pos v') = ((F₁.F (b.pos v')).re : ℂ) from Complex.ext rfl (by simp [hv'_im]),
            Complex.arg_ofReal_of_nonneg hv'_re.le]
        cases e with
        | right =>
          simpa [Flattening.halfArg, Side.select, harg0] using
            (Complex.continuousAt_arg hslit).tendsto.comp hdiff_lim
        | left =>
          have hst : star (F₁.F (b.pos v')) = F₁.F (b.pos v') :=
            Complex.ext (by simp) (by simp [hv'_im])
          simpa [Flattening.halfArg, Side.select, hst, harg0] using
            ((Complex.continuousAt_arg (hst.symm ▸ hslit)).tendsto.comp
              (Complex.continuous_conj.continuousAt.tendsto.comp hdiff_lim)).neg
      -- For every `p ∈ (t - db, t)` with `0 < F₁.height e b p` and `F₁.angle b p t = halfArg e (-F₁.F (b.pos p)) + fullTurn * n`,
      -- continuity along `q ∈ [t, v']` gives `F₁.angle b p v' = halfArg e (F₁.F (b.pos v') - F₁.F (b.pos p)) + fullTurn * n`!
      have hfreq : ∃ᶠ p in 𝓝[<] t,
          F₁.angle b p v' = Flattening.halfArg e (F₁.F (b.pos v') - F₁.F (b.pos p)) + fullTurn * n := by
        refine (hfrom₁.2.and_eventually (hbr₁.2.and (Ioo_mem_nhdsLT (by linarith : t - db < t)))).mono ?_
        rintro p ⟨hp_pos, hp_br, hp_I⟩
        let gq : ℝ → ℝ := fun q =>
          (F₁.angle b p q - Flattening.halfArg e (F₁.F (b.pos q) - F₁.F (b.pos p)) - fullTurn * n) / fullTurn
        have him_q : ∀ q ∈ Icc t v', 0 < e.sign * (F₁.F (b.pos q) - F₁.F (b.pos p)).im := fun q hq => by
          rw [Complex.sub_im, (hFb_real q hq).2.1, zero_sub, mul_neg]
          simpa [Flattening.height, neg_mul] using hp_pos
        have hgq_cont : ContinuousOn gq (Icc t v') := by
          have h1 : ContinuousOn (fun q => b.arg p q) (Icc t v') :=
            hbsec.1.comp (continuousOn_const.prodMk continuousOn_id) fun q hq =>
              ⟨⟨hp_I.1.le, hp_I.2.le.trans (by linarith)⟩, hv'_db hq, hp_I.2.trans_le hq.1⟩
          have h2 : ContinuousOn (fun q => F₁.L (b.pos p) (b.pos q)) (Icc t v') :=
            hF₁.1.1.comp (continuousOn_const.prodMk (hcb.mono hv'_db)) fun q hq =>
              ⟨trivial, trivial, hib.ne ⟨hp_I.1.le, hp_I.2.le.trans (by linarith)⟩ (hv'_db hq)
                (hp_I.2.trans_le hq.1).ne⟩
          have h3 : ContinuousOn (fun q => Flattening.halfArg e (F₁.F (b.pos q) - F₁.F (b.pos p))) (Icc t v') := by
            intro q hq
            have hne : (F₁.F (b.pos q) - F₁.F (b.pos p)).im ≠ 0 := by
              have := him_q q hq; cases e <;> simp [Side.sign] at this <;> linarith
            cases e with
            | right =>
              simp only [Flattening.halfArg, Side.select]
              exact (Complex.continuousAt_arg (Or.inr hne)).comp_continuousWithinAt
                ((F₁.F.continuous.continuousWithinAt.comp ((hcb.mono hv'_db) q hq) (mapsTo_univ _ _)).sub continuousWithinAt_const)
            | left =>
              simp only [Flattening.halfArg, Side.select]
              have hst : (star (F₁.F (b.pos q) - F₁.F (b.pos p))).im ≠ 0 := by simp [hne]
              exact ((Complex.continuousAt_arg (Or.inr hst)).comp_continuousWithinAt
                (Complex.continuous_conj.continuousWithinAt.comp
                  ((F₁.F.continuous.continuousWithinAt.comp ((hcb.mono hv'_db) q hq) (mapsTo_univ _ _)).sub continuousWithinAt_const)
                  (mapsTo_univ _ _))).neg
          exact (((h1.add h2).sub h3).sub continuousOn_const).div_const fullTurn
        have hgq_int : ∀ q ∈ Icc t v', ∃ j : ℤ, gq q = (j : ℝ) := fun q hq => by
          have hne : b.pos q - b.pos p ≠ 0 :=
            sub_ne_zero.2 (hib.ne ⟨hp_I.1.le, hp_I.2.le.trans (by linarith)⟩ (hv'_db hq)
              (hp_I.2.trans_le hq.1).ne).symm
          have hprod := N27_2.arg_mul
            (hbsec.2 (p, q) ⟨⟨hp_I.1.le, hp_I.2.le.trans (by linarith)⟩, hv'_db hq, hp_I.2.trans_le hq.1⟩)
            (hF₁.1.2 (b.pos p) trivial (b.pos q) trivial
              (hib.ne ⟨hp_I.1.le, hp_I.2.le.trans (by linarith)⟩ (hv'_db hq) (hp_I.2.trans_le hq.1).ne)).1
          rw [mul_div_cancel₀ _ hne] at hprod
          have hnz : F₁.F (b.pos q) - F₁.F (b.pos p) ≠ 0 := fun h0 => by
            have := him_q q hq; rw [h0] at this; simp at this
          have harg_half : ArgOf (Flattening.halfArg e (F₁.F (b.pos q) - F₁.F (b.pos p)))
              (F₁.F (b.pos q) - F₁.F (b.pos p)) := by
            cases e with
            | right => simpa [Flattening.halfArg, Side.select] using N4_2.argOf_arg hnz
            | left =>
              have him_neg : (F₁.F (b.pos q) - F₁.F (b.pos p)).im < 0 := by
                have := him_q q hq; simp [Side.sign] at this; linarith
              have harg_conj : (star (F₁.F (b.pos q) - F₁.F (b.pos p))).arg =
                  -(F₁.F (b.pos q) - F₁.F (b.pos p)).arg := by
                rw [Complex.star_def, Complex.arg_conj]
                simp [show (F₁.F (b.pos q) - F₁.F (b.pos p)).arg ≠ π from fun h => by
                  have := Complex.arg_eq_pi_iff.1 h; linarith]
              simpa [Flattening.halfArg, Side.select, harg_conj] using N4_2.argOf_arg hnz
          obtain ⟨j, hj⟩ := argOf_sub_argOf hprod harg_half
          refine ⟨j - n, ?_⟩
          dsimp only [gq, Flattening.angle]; push_cast
          rw [hj]; field_simp [fullTurn_pos.ne']; ring
        have hgq_base : gq t = 0 := by
          have hFt0 : F₁.F (b.pos t) = 0 := by rw [← hfa.2.2.2.2.1]; exact hF₁.2.1
          dsimp only [gq]; rw [hFt0, zero_sub, hp_br]; ring
        have hgq_v : gq v' = 0 := by
          by_contra hne
          obtain ⟨j, hj⟩ := hgq_int v' ⟨htv'.le, le_rfl⟩
          have hj0 : j ≠ 0 := fun h => hne (by rw [hj, h, Int.cast_zero])
          have hconn_im := (isConnected_Icc htv'.le).image gq hgq_cont
          have h0_mem : (0 : ℝ) ∈ gq '' Icc t v' := ⟨t, ⟨le_rfl, htv'.le⟩, hgq_base⟩
          have hv_mem : gq v' ∈ gq '' Icc t v' := ⟨v', ⟨htv'.le, le_rfl⟩, rfl⟩
          have hhalf : (if 0 < j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ gq '' Icc t v' := by
            refine hconn_im.Icc_subset ?_ ?_ ?_
            · split_ifs; exact h0_mem; exact hv_mem
            · split_ifs; exact hv_mem; exact h0_mem
            · split_ifs with hjpos
              · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
                exact ⟨by norm_num, by rw [hj]; linarith⟩
              · have : (j : ℝ) ≤ -1 := by have : j ≤ -1 := by omega; exact_mod_cast this
                exact ⟨by rw [hj]; linarith, by norm_num⟩
          obtain ⟨q, hq, hval⟩ := hhalf
          obtain ⟨j', hj'⟩ := hgq_int q hq
          rw [hj'] at hval
          split_ifs at hval
          · have : (2 * j' : ℤ) = 1 := by exact_mod_cast (show ((2 * j' : ℤ) : ℝ) = 1 by push_cast; linarith)
            omega
          · have : (2 * j' : ℤ) = -1 := by exact_mod_cast (show ((2 * j' : ℤ) : ℝ) = -1 by push_cast; linarith)
            omega
        dsimp only [gq] at hgq_v
        linarith [(div_eq_zero_iff.1 hgq_v).resolve_right fullTurn_pos.ne']
      -- Take limits along `𝓝[<] t` (which is `NeBot`!) using `tendsto_nhds_unique_of_frequently_eq`!
      exact tendsto_nhds_unique_of_frequently_eq hcont_p.tendsto
        (by simpa [zero_add] using hlim_half.add (tendsto_const_nhds (x := fullTurn * n))) hfreq
    -- Extend `F₁.angle b t v' = fullTurn * n` across the connected `secantDomain (Icc t v')`!
    let Db := secantDomain (Icc t v')
    have hDb_conn : IsConnected Db :=
      (show Convex ℝ Db from fun p hp q hq a₁ b₁ ha₁ hb₁ hab =>
        ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2]⟩,
         ⟨by nlinarith [hp.2.1.1, hq.2.1.1], by nlinarith [hp.2.1.2, hq.2.1.2]⟩,
         by nlinarith [hp.2.2, hq.2.2]⟩).isConnected ⟨(t, v'), ⟨le_rfl, htv'.le⟩, ⟨htv'.le, le_rfl⟩, htv'⟩
    let gb : ℝ × ℝ → ℝ := fun p => (F₁.angle b p.1 p.2 - fullTurn * n) / fullTurn
    have hgb_cont : ContinuousOn gb Db := by
      have h1 : ContinuousOn (Function.uncurry b.arg) Db :=
        hbsec.1.mono fun p hp => ⟨hv'_db hp.1, hv'_db hp.2.1, hp.2.2⟩
      have h2 : ContinuousOn (fun p : ℝ × ℝ => F₁.L (b.pos p.1) (b.pos p.2)) Db :=
        hF₁.1.1.comp (((hcb.mono hv'_db).comp continuousOn_fst fun _ hp => hp.1).prodMk
          ((hcb.mono hv'_db).comp continuousOn_snd fun _ hp => hp.2.1))
          fun p hp => ⟨trivial, trivial, hib.ne (hv'_db hp.1) (hv'_db hp.2.1) hp.2.2.ne⟩
      exact ((h1.add h2).sub continuousOn_const).div_const fullTurn
    have hgb_int : ∀ p ∈ Db, ∃ k' : ℤ, gb p = (k' : ℝ) := fun p hp => by
      have hne : b.pos p.2 - b.pos p.1 ≠ 0 :=
        sub_ne_zero.2 (hib.ne (hv'_db hp.1) (hv'_db hp.2.1) hp.2.2.ne).symm
      have hprod := N27_2.arg_mul (hbsec.2 p ⟨hv'_db hp.1, hv'_db hp.2.1, hp.2.2⟩)
        (hF₁.1.2 (b.pos p.1) trivial (b.pos p.2) trivial (hib.ne (hv'_db hp.1) (hv'_db hp.2.1) hp.2.2.ne)).1
      rw [mul_div_cancel₀ _ hne] at hprod
      have hpos := hFb_pos p.1 p.2 hp.1 hp.2.1 hp.2.2
      have harg0 : ArgOf 0 (F₁.F (b.pos p.2) - F₁.F (b.pos p.1)) := by
        have heq : F₁.F (b.pos p.2) - F₁.F (b.pos p.1) = ((F₁.F (b.pos p.2) - F₁.F (b.pos p.1)).re : ℂ) :=
          Complex.ext rfl (by simp [hpos.2])
        rw [heq]
        simpa [Complex.arg_ofReal_of_nonneg hpos.1.le] using
          N4_2.argOf_arg (Complex.ofReal_ne_zero.2 hpos.1.ne')
      obtain ⟨k', hk'⟩ := argOf_sub_argOf hprod harg0
      refine ⟨k' - n, ?_⟩
      dsimp only [gb, Flattening.angle]; push_cast; rw [sub_zero] at hk'
      rw [hk']; field_simp [fullTurn_pos.ne']; ring
    have hgb_base : gb (t, v') = 0 := by dsimp only [gb]; rw [hbase_tv, sub_self, zero_div]
    intro q₁ q₂ hq₁ hq₂ hlt
    have hp : (q₁, q₂) ∈ Db := ⟨hq₁, hq₂, hlt⟩
    have h0 : gb (q₁, q₂) = 0 := by
      by_contra hne
      obtain ⟨k', hk'⟩ := hgb_int (q₁, q₂) hp
      have hk0 : k' ≠ 0 := fun h => hne (by rw [hk', h, Int.cast_zero])
      have hconn_im := hDb_conn.image gb hgb_cont
      have h0_mem : (0 : ℝ) ∈ gb '' Db := ⟨(t, v'), ⟨⟨le_rfl, htv'.le⟩, ⟨htv'.le, le_rfl⟩, htv'⟩, hgb_base⟩
      have hp_mem : gb (q₁, q₂) ∈ gb '' Db := ⟨(q₁, q₂), hp, rfl⟩
      have hhalf : (if 0 < k' then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ gb '' Db := by
        refine hconn_im.Icc_subset ?_ ?_ ?_
        · split_ifs; exact h0_mem; exact hp_mem
        · split_ifs; exact hp_mem; exact h0_mem
        · split_ifs with hkpos
          · have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hkpos
            exact ⟨by norm_num, by rw [hk']; linarith⟩
          · have : (k' : ℝ) ≤ -1 := by have : k' ≤ -1 := by omega; exact_mod_cast this
            exact ⟨by rw [hk']; linarith, by norm_num⟩
      obtain ⟨q, hq, hgq⟩ := hhalf
      obtain ⟨j', hj'⟩ := hgb_int q hq
      rw [hj'] at hgq
      split_ifs at hgq
      · have : (2 * j' : ℤ) = 1 := by exact_mod_cast (show ((2 * j' : ℤ) : ℝ) = 1 by push_cast; linarith)
        omega
      · have : (2 * j' : ℤ) = -1 := by exact_mod_cast (show ((2 * j' : ℤ) : ℝ) = -1 by push_cast; linarith)
        omega
    dsimp only [gb] at h0
    linarith [(div_eq_zero_iff.1 h0).resolve_right fullTurn_pos.ne']
  -- Assemble `a.matchedOut b k s t`!
  have hmatch : a.matchedOut b k s t := by
    refine ⟨u', hu'_I, v', hv'_I, hsu', htv', hpiece, fun x _ y _ _ =>
      Eventually.of_forall fun z hp1 hp2 hq1 hq2 hplt hqlt hp_eq hq_eq => ?_⟩
    have h1 := ha_ang z.1.1 z.2.1 hp1 hq1 hplt
    have h2 := hb_ang z.1.2 z.2.2 hp2 hq2 hqlt
    dsimp only [Flattening.angle] at h1 h2
    rw [← hp_eq, ← hq_eq] at h2
    have hper : period k = chi k * fullTurn := by unfold period fullTurn; ring
    have hd_lin : b.offset - a.offset + ((n : ℝ) - (m : ℝ)) * (chi k * fullTurn) = 0 := by
      have : ((n - m : ℤ) : ℝ) * period k = ((n : ℝ) - (m : ℝ)) * (chi k * fullTurn) := by
        rw [hper]; push_cast; ring
      linarith [hd₀]
    linarith [mul_eq_mul_left_iff.2 (Or.inl (show a.arg z.1.1 z.2.1 = fullTurn * m - F₁.L (a.pos z.1.1) (a.pos z.2.1) by linarith)),
              mul_eq_mul_left_iff.2 (Or.inl (show b.arg z.1.2 z.2.2 = fullTurn * n - F₁.L (a.pos z.1.1) (a.pos z.2.1) by linarith))]
  -- Exclude `crossesAt` and `noCommonNear`!
  have hno_cross : ∀ e' : Side, ¬ a.crossesAt b s t e' := fun e' hcr => by
    obtain ⟨_, F₂, hF₂, hsw⟩ := hcr
    obtain ⟨N₂, hN₂, _, hN₂im⟩ := hF₂.2.2
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.1 hN₂
    let u'' := min u' (s + δ₂ / 2)
    have hsu'' : s < u'' := lt_min hsu' (by linarith)
    have htv'' : t < φ u'' := by
      rw [← hφs]; exact hφm ⟨le_rfl, hsu.le⟩ ⟨hsu''.le, (min_le_left _ _).trans hu'u⟩ hsu''
    have hzero : ∀ᶠ q in 𝓝[>] t, F₂.height e'.opp b q = 0 := by
      filter_upwards [Ioo_mem_nhdsGT htv''] with q hq
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hsu''.le
        (hφc.mono (Icc_subset_Icc_right ((min_le_left _ _).trans hu'u)))
        (by rw [hφs]; exact ⟨hq.1.le, hq.2.le⟩)
      have hrN₂ : r ∈ N₂ := hδ₂_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
        linarith [hr.2, min_le_right u' (s + δ₂ / 2)])
      rw [hφp r (Icc_subset_Icc_right ((min_le_left _ _).trans hu'u) hr)]
      simp [Flattening.height, hN₂im r hrN₂]
    obtain ⟨q, hq1, hq2⟩ := (hsw.2.and_eventually hzero).exists
    linarith
  have hno_nc : ¬ a.noCommonNear b s t := fun ⟨N', hN', V', hV', hno⟩ =>
    hno s (mem_of_mem_nhds hN') t (mem_of_mem_nhds hV') ⟨u', hu'_I, v', hv'_I, hsu', htv', hpiece⟩
  refine ⟨⟨e, 0, ⟨hfa.2.2.1.1, hfa.2.2.2.1.1, hfa.2.2.2.2.1⟩, F₁, hF₁, hfrom₁, m, n, hbr₁, hd₀⟩,
    fun e' d' hsed => ?_, fun e' hcr => absurd hcr (hno_cross e')⟩
  have hsig_full : a.signed b k s t e 0 :=
    ⟨⟨hfa.2.2.1.1, hfa.2.2.2.1.1, hfa.2.2.2.2.1⟩, F₁, hF₁, hfrom₁, m, n, hbr₁, hd₀⟩
  obtain ⟨rfl, rfl⟩ := signed_unique_at_firstAt hk hfa hsed hsig_full
  refine ⟨⟨by linarith [mul_pos Real.pi_pos hchi], by simpa using h2l⟩,
    raises_of_signed hsig_full,
    ⟨fun hlt => by simp at hlt, fun hcr => absurd hcr (hno_cross e)⟩,
    ⟨fun _ => hmatch, fun _ => mul_zero _⟩,
    ⟨fun hgt => by simp at hgt, fun ⟨_, hnc⟩ => absurd hnc hno_nc⟩⟩

/-- If `a.piece s u = b.piece t v` with `a.pos` continuous on `[s, u]`, `b.pos` continuous
on `[t, v]`, and `a.pos` injective on `[s, r_a]` (`s < r_a ≤ u`), then there exists
`v' ∈ (t, v]` such that `b.pos '' [t, v'] ⊆ a.pos '' [s, r_a]`. -/
theorem piece_eq_initial_image_subset {a b : Passage} {s u t v r_a : ℝ}
    (hsu : s < u) (htv : t < v)
    (hca : ContinuousOn a.pos (Icc s u)) (hcb : ContinuousOn b.pos (Icc t v))
    (hsr : s < r_a) (hru : r_a ≤ u) (hinj : InjOn a.pos (Icc s r_a))
    (hpiece : a.piece s u = b.piece t v) :
    ∃ v' ∈ Ioc t v, ∀ q ∈ Icc t v', b.pos q ∈ a.pos '' Icc s r_a := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  let A : RawCurve := ⟨fun r => pt (a.pos (s + (u - s) * (r : ℝ))),
    OnePoint.continuous_coe.comp (hca.comp_continuous
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
        ⟨by nlinarith [r.2.1, sub_pos.2 hsu], by nlinarith [r.2.2, sub_pos.2 hsu]⟩)⟩
  let B : RawCurve := ⟨fun r => pt (b.pos (t + (v - t) * (r : ℝ))),
    OnePoint.continuous_coe.comp (hcb.comp_continuous
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
        ⟨by nlinarith [r.2.1, sub_pos.2 htv], by nlinarith [r.2.2, sub_pos.2 htv]⟩)⟩
  have hAeq : a.piece s u = Curve.ofRaw A := N17_2Chart.ofFun_eq fun _ => rfl
  have hBeq : b.piece t v = Curve.ofRaw B := N17_2Chart.ofFun_eq fun _ => rfl
  have hm : CurveBorel.matchCost A B = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (hAeq.symm.trans (hpiece.trans hBeq)))
  have hsu_pos : 0 < u - s := sub_pos.2 hsu
  have htv_pos : 0 < v - t := sub_pos.2 htv
  let τ₀ : unitInterval := ⟨(r_a - s) / (u - s),
    ⟨div_nonneg (sub_pos.2 hsr).le hsu_pos.le, (div_le_one hsu_pos).2 (sub_le_sub_right hru s)⟩⟩
  have hA0 : A 0 = pt (a.pos s) := by simp [A]
  have hAτ₀ : A τ₀ = pt (a.pos r_a) := by
    change pt (a.pos (s + (u - s) * ((r_a - s) / (u - s)))) = pt (a.pos r_a)
    rw [mul_div_cancel₀ _ hsu_pos.ne', add_sub_cancel]
  have hB0 : B 0 = A 0 := by
    by_contra hne
    have hd : 0 < sdist (A 0) (B 0) := dist_pos.2 (Ne.symm hne)
    obtain ⟨e, he⟩ := N1_2.exists_match hm hd
    have he0 : e 0 = 0 := OrderIso.map_bot e
    have hlt := he 0
    rw [he0] at hlt
    exact lt_irrefl _ hlt
  have hne_end : A τ₀ ≠ B 0 := by
    rw [hB0, hAτ₀, hA0]
    exact fun h => hsr.ne' (hinj ⟨le_rfl, hsr.le⟩ ⟨hsr.le, le_rfl⟩ (OnePoint.coe_injective h))
  have hdist_pos : 0 < sdist (A τ₀) (B 0) := dist_pos.2 hne_end
  have hB_cont0 : ContinuousAt B 0 := B.continuous.continuousAt
  obtain ⟨ρ, hρ, hρ_spec⟩ := Metric.continuousAt_iff.1 hB_cont0 (sdist (A τ₀) (B 0) / 2) (half_pos hdist_pos)
  let σ₀ : ℝ := min 1 (ρ / 2)
  have hσ₀_pos : 0 < σ₀ := lt_min one_pos (half_pos hρ)
  have hσ₀_le : σ₀ ≤ 1 := min_le_left _ _
  have hle_e : ∀ (e : unitInterval ≃o unitInterval),
      (∀ r, sdist (A r) (B (e r)) < sdist (A τ₀) (B 0) / 2) →
      σ₀ ≤ (e τ₀ : ℝ) := fun e he => by
    by_contra hlt
    push_neg at hlt
    have hdist_e : dist (e τ₀) (0 : unitInterval) < ρ := by
      change |(e τ₀ : ℝ) - 0| < ρ
      rw [sub_zero, abs_of_nonneg (e τ₀).2.1]
      exact hlt.trans ((min_le_right 1 (ρ / 2)).trans_lt (half_lt_self hρ))
    have h1 : sdist (B (e τ₀)) (B 0) < sdist (A τ₀) (B 0) / 2 := hρ_spec hdist_e
    have h2 : sdist (A τ₀) (B (e τ₀)) < sdist (A τ₀) (B 0) / 2 := he τ₀
    have htri : sdist (A τ₀) (B 0) ≤ sdist (A τ₀) (B (e τ₀)) + sdist (B (e τ₀)) (B 0) :=
      dist_triangle _ _ _
    linarith
  let K : Set Sph := pt '' (a.pos '' Icc s r_a)
  have hK_closed : IsClosed K :=
    ((isCompact_Icc.image_of_continuousOn (hca.mono (Icc_subset_Icc_right hru))).image OnePoint.continuous_coe).isClosed
  refine ⟨t + (v - t) * σ₀, ⟨by nlinarith, by nlinarith⟩, fun q hq => ?_⟩
  let σ : unitInterval := ⟨(q - t) / (v - t),
    ⟨div_nonneg (sub_nonneg.2 hq.1) htv_pos.le,
     ((div_le_iff₀ htv_pos).2 (by nlinarith [hq.2])).trans hσ₀_le⟩⟩
  have hσ_le : (σ : ℝ) ≤ σ₀ := (div_le_iff₀ htv_pos).2 (by nlinarith [hq.2])
  have hBσ : B σ = pt (b.pos q) := by
    change pt (b.pos (t + (v - t) * ((q - t) / (v - t)))) = pt (b.pos q)
    rw [mul_div_cancel₀ _ htv_pos.ne', add_sub_cancel]
  have hmemK : B σ ∈ K := by
    rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let δ := min ε (sdist (A τ₀) (B 0) / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hdist_pos)
    obtain ⟨e, he⟩ := N1_2.exists_match hm hδ
    have hσ_le_e : σ ≤ e τ₀ := hσ_le.trans (hle_e e fun r => (he r).trans_le (min_le_right _ _))
    have hpre_le : e.symm σ ≤ τ₀ := by
      have := e.symm.monotone hσ_le_e
      simpa using this
    refine ⟨A (e.symm σ), ?_, ?_⟩
    · refine ⟨a.pos (s + (u - s) * (e.symm σ : ℝ)), ⟨s + (u - s) * (e.symm σ : ℝ), ?_, rfl⟩, rfl⟩
      have h1 : 0 ≤ (u - s) * (e.symm σ : ℝ) := mul_nonneg hsu_pos.le (e.symm σ).2.1
      have h2 : (u - s) * (e.symm σ : ℝ) ≤ r_a - s := by
        have := mul_le_mul_of_nonneg_left (show (e.symm σ : ℝ) ≤ (r_a - s) / (u - s) from hpre_le) hsu_pos.le
        rwa [mul_div_cancel₀ _ hsu_pos.ne'] at this
      exact ⟨by linarith, by linarith⟩
    · rw [dist_comm]
      have := he (e.symm σ)
      simp only [OrderIso.apply_symm_apply] at this
      exact this.trans_le (min_le_left _ _)
  rw [hBσ] at hmemK
  obtain ⟨w, hw, hpt⟩ := hmemK
  rwa [← OnePoint.coe_injective hpt]

/-- **Regime 3 (crossing `-πχ < Δ < 0`)**: given `a.signed b k s t e d` with
`e.sign * d ∈ Ioo (-π * chi k) 0`, interval domains with continuous `a.pos, b.pos`,
a straightening where `b` stays in the closed `e.opp` side after `t` (from `CrossesFromRightAt`),
and no outgoing containment of `b` in `a` near `(s, t)` (from `StrongCross.strongCrossStatement_holds`),
proves full `a.rule b k s t`! -/
theorem rule_of_strongCross_signed {k : ℝ} (hk : flowing k) {e : Side} {a b : Passage} {T s t d : ℝ}
    (hfa : a.firstAt b T s t)
    (hsig : a.signed b k s t e d)
    (hΔ : e.sign * d ∈ Ioo (-π * chi k) 0)
    (haI_ord : OrdConnected a.I) (hbI_ord : OrdConnected b.I)
    (ha_cont : ContinuousOn a.pos a.I) (hb_cont : ContinuousOn b.pos b.I)
    (hclosed_opp : ∃ F : Flattening, F.straight a s ∧ ∀ᶠ q in 𝓝[>] t, 0 ≤ F.height e.opp b q)
    (hno_sub : ∀ ε > 0, ∀ δ > 0, ∃ q ∈ Ioo t (t + ε), b.pos q ∉ a.pos '' Icc (s - δ) (s + δ)) :
    a.rule b k s t := by
  have h2l : 0 < 2 * lam k - π * chi k := two_lam_sub_pi_chi_pos hk
  have hΔ_in : e.sign * d ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) :=
    ⟨hΔ.1, hΔ.2.trans h2l⟩
  obtain ⟨hpa, F₁, hF₁, hfrom₁, m, n, hbr₁, hd₁⟩ := hsig
  obtain ⟨F₂, hF₂, hge₂⟩ := hclosed_opp
  obtain ⟨W, hW, hsame⟩ := flattenings_same_side hfa.2.2.1.1 hF₁ hF₂
  obtain ⟨db, hdb, _, hcb, _, _⟩ := hfa.2.2.2.1.1
  have hca_b : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hge₁ : ∀ᶠ q in 𝓝[>] t, 0 ≤ F₁.height e.opp b q := by
    filter_upwards [hge₂, (hca_b.tendsto.mono_left nhdsWithin_le_nhds).eventually (hfa.2.2.2.2.1 ▸ hW)] with q hq hqW
    cases e <;> simp only [Flattening.height, Side.sign, Side.opp, neg_neg, one_mul, neg_one_mul] at hq ⊢
    · exact neg_nonneg.2 (not_lt.1 fun hlt => not_lt.2 (neg_nonneg.1 hq) ((hsame _ hqW).1.1 hlt))
    · exact not_lt.1 fun hlt => not_lt.2 hq ((hsame _ hqW).2.1 hlt)
  have hstrict_opp : ∃ᶠ q in 𝓝[>] t, 0 < F₁.height e.opp b q := by
    obtain ⟨N, hN, hNmono, hNim⟩ := hF₁.2.2
    obtain ⟨da, hda, _, hca, _, _⟩ := hfa.2.2.1.1
    obtain ⟨δN, hδN, hδN_sub⟩ := Metric.mem_nhds_iff.1 hN
    let δ := min (da / 2) (δN / 2)
    have hδ : 0 < δ := lt_min (half_pos hda) (half_pos hδN)
    have hδ_N : Icc (s - δ) (s + δ) ⊆ N := fun r hr =>
      hδN_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right (da / 2) (δN / 2)])
    have hδ_da : Icc (s - δ) (s + δ) ⊆ Icc (s - da) (s + da) := fun r hr =>
      ⟨by linarith [hr.1, min_le_left (da / 2) (δN / 2)], by linarith [hr.2, min_le_left (da / 2) (δN / 2)]⟩
    have hL_neg : (F₁.F (a.pos (s - δ))).re < 0 := by
      have := hNmono (hδ_N ⟨le_rfl, by linarith⟩) (hδ_N ⟨by linarith, by linarith⟩) (by linarith : s - δ < s)
      rwa [hF₁.2.1, Complex.zero_re] at this
    have hR_pos : 0 < (F₁.F (a.pos (s + δ))).re := by
      have := hNmono (hδ_N ⟨by linarith, by linarith⟩) (hδ_N ⟨by linarith, le_rfl⟩) (by linarith : s < s + δ)
      rwa [hF₁.2.1, Complex.zero_re] at this
    let r₀ := min (-(F₁.F (a.pos (s - δ))).re) (F₁.F (a.pos (s + δ))).re
    have hr₀ : 0 < r₀ := lt_min (neg_pos.2 hL_neg) hR_pos
    have hball_t : ∀ᶠ q in 𝓝[>] t, F₁.F (b.pos q) ∈ Metric.ball (0 : ℂ) r₀ := by
      have hFt0 : F₁.F (b.pos t) = 0 := by rw [← hfa.2.2.2.2.1]; exact hF₁.2.1
      exact ((F₁.F.continuous.continuousAt.comp hca_b).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (hFt0 ▸ Metric.ball_mem_nhds 0 hr₀)
    rw [Metric.frequently_nhdsWithin_iff]
    intro ε hε
    obtain ⟨ε₁, hε₁, hε₁_spec⟩ := Metric.eventually_nhdsWithin_iff.1 (hge₁.and hball_t)
    let ε' := min ε ε₁
    have hε' : 0 < ε' := lt_min hε hε₁
    obtain ⟨q, hqI, hqnot⟩ := hno_sub ε' hε' δ hδ
    have hq_spec := hε₁_spec (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hqI.1)]
      linarith [hqI.2, min_le_right ε ε₁]) hqI.1
    refine ⟨q, hqI.1, ?_, ?_⟩
    · rw [Real.dist_eq, abs_of_pos (sub_pos.2 hqI.1)]; linarith [hqI.2, min_le_left ε ε₁]
    · rcases eq_or_lt_of_le hq_spec.1 with heq0 | hgt0
      · exfalso
        have him0 : (F₁.F (b.pos q)).im = 0 := by
          cases e <;> simp [Flattening.height, Side.sign, Side.opp] at heq0 <;> linarith
        have hre_in : (F₁.F (b.pos q)).re ∈ Icc (F₁.F (a.pos (s - δ))).re (F₁.F (a.pos (s + δ))).re := by
          have habs : |(F₁.F (b.pos q)).re| < r₀ := by
            have := Metric.mem_ball.1 hq_spec.2
            rw [dist_zero_right] at this
            exact (Complex.abs_re_le_norm _).trans_lt this
          rw [abs_lt] at habs
          exact ⟨by linarith [min_le_left (-(F₁.F (a.pos (s - δ))).re) (F₁.F (a.pos (s + δ))).re],
                 by linarith [min_le_right (-(F₁.F (a.pos (s - δ))).re) (F₁.F (a.pos (s + δ))).re]⟩
        obtain ⟨r, hr, hre_eq⟩ := intermediate_value_Icc (by linarith : s - δ ≤ s + δ)
          ((Complex.continuous_re.comp F₁.F.continuous).comp_continuousOn (hca.mono hδ_da)) hre_in
        have hFeq : F₁.F (a.pos r) = F₁.F (b.pos q) :=
          Complex.ext hre_eq (by rw [hNim r (hδ_N hr), him0])
        exact hqnot ⟨r, hr, F₁.F.injective hFeq⟩
      · exact hgt0
  have hcross : a.crossesAt b s t e := ⟨hpa, F₁, hF₁, hfrom₁.2, hstrict_opp⟩
  have hsig_full : a.signed b k s t e d := ⟨hpa, F₁, hF₁, hfrom₁, m, n, hbr₁, hd₁⟩
  have hno_on : ¬ a.onSide b s t e := fun ⟨_, F', hF', hge'⟩ => by
    obtain ⟨W', hW', hsm'⟩ := flattenings_same_side hfa.2.2.1.1 hF' hF₁
    have hge1 : ∀ᶠ q in 𝓝 t, 0 ≤ F₁.height e b q := by
      filter_upwards [hge', hca_b.tendsto.eventually (hfa.2.2.2.2.1 ▸ hW')] with q hq hqW
      cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul] at hq ⊢
      · exact not_lt.1 fun hlt => not_lt.2 hq ((hsm' _ hqW).2.2 hlt)
      · exact neg_nonneg.2 (not_lt.1 fun hlt => not_lt.2 (neg_nonneg.1 hq) ((hsm' _ hqW).1.2 hlt))
    obtain ⟨q, hq1, hq2⟩ := (hstrict_opp.and_eventually (mem_nhdsWithin_of_mem_nhds hge1)).exists
    have : F₁.height e.opp b q = -F₁.height e b q := by
      cases e <;> simp [Flattening.height, Side.sign, Side.opp]
    linarith
  have hno_match : ¬ a.matchedOut b k s t := fun ⟨u, hu, v, hv, hsu, htv, hag⟩ => by
    obtain ⟨N, hN, _, hNim⟩ := hF₁.2.2
    obtain ⟨da, hda, _, _, hia, _⟩ := hfa.2.2.1.1
    obtain ⟨δN, hδN, hδN_sub⟩ := Metric.mem_nhds_iff.1 hN
    let r_a := min u (s + min (da / 2) (δN / 2))
    have hsr : s < r_a := lt_min hsu (by linarith [lt_min (half_pos hda) (half_pos hδN)])
    have hru : r_a ≤ u := min_le_left _ _
    have hs_I : s ∈ a.I := hfa.2.2.1.2.1.1
    have ht_I : t ∈ b.I := hfa.2.2.2.1.2.1.1
    have hsub_a : Icc s u ⊆ a.I := haI_ord.out hs_I hu
    have hsub_b : Icc t v ⊆ b.I := hbI_ord.out ht_I hv
    have hinj_r : InjOn a.pos (Icc s r_a) := hia.mono fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2, min_le_right u (s + min (da / 2) (δN / 2)), min_le_left (da / 2) (δN / 2)]⟩
    obtain ⟨v', hv', hsub_im⟩ := piece_eq_initial_image_subset hsu htv
      (ha_cont.mono hsub_a) (hb_cont.mono hsub_b) hsr hru hinj_r hag.1
    have hzero : ∀ᶠ q in 𝓝[>] t, F₁.height e.opp b q = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hv'.1] with q hq
      obtain ⟨r, hr, hreq⟩ := hsub_im q ⟨hq.1.le, hq.2.le⟩
      have hrN : r ∈ N := hδN_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
        linarith [hr.2, min_le_right u (s + min (da / 2) (δN / 2)), min_le_right (da / 2) (δN / 2)])
      rw [← hreq]; simp [Flattening.height, hNim r hrN]
    obtain ⟨q, hq1, hq2⟩ := (hstrict_opp.and_eventually hzero).exists
    linarith
  refine ⟨⟨e, d, hsig_full⟩, fun e' d' hsed => ?_, fun e' hcr => ?_⟩
  · obtain ⟨rfl, rfl⟩ := signed_unique_at_firstAt hk hfa hsed hsig_full
    refine ⟨hΔ_in, raises_of_signed hsig_full,
      ⟨fun _ => hcross, fun _ => hΔ.2⟩,
      ⟨fun heq => absurd heq hΔ.2.ne, fun hm => absurd hm hno_match⟩,
      ⟨fun hgt => absurd hgt (not_lt.2 hΔ.2.le), fun ⟨hon, _⟩ => absurd hon hno_on⟩⟩
  · obtain ⟨d', hsed'⟩ := crossesAt_implies_signed_at_firstAt hk hfa hcr
    obtain ⟨rfl, rfl⟩ := signed_unique_at_firstAt hk hfa hsed' hsig_full
    exact ⟨d, hsig_full, hΔ⟩

/-- **Regime 0 (`Δ ≥ 2λ - πχ`)**: `IsFlowLine_stays_right_of_lt` excludes ALL interior
available contacts of `η₁, η₂`, so no `(T, s, t)` with `a.gateArc T`, `b.gateArc t`,
`a.firstAt b T s t` can occur a.s.! -/
theorem ae_no_firstAt_of_large_gap {k : ℝ} (hk : flowing k) {g : GatePair} (hg : g.valid k)
    {e : Side} (he_xy : 0 < e.sign * (g.y - g.x))
    (hgap : 2 * lam k - π * chi k ≤ e.sign * g.height k) :
    ∀ᵐ h ∂g.steps.law, ∀ T s t,
      (g.first k h).gateArc T → (g.second k h).gateArc t →
      ¬ (g.first k h).firstAt (g.second k h) T s t := by
  haveI : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
      ((N42_1WordField.steps_mean_spec hg.1).1.continuousOn.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet)
  obtain ⟨η₁, η₂, ζ₁, ζ₂, hh, hF₁, hF₂, hline₁, hline₂⟩ := gatePair_exists_flowLines hk hg
  have hθ_ge : Real.pi * k / (4 - k) ≤ e.sign * (g.α - g.β) := by
    have hchi : 0 < chi k := chi_pos hk
    have hdiv := two_lam_sub_pi_chi_div_chi hk
    have h1 : (2 * lam k - π * chi k) / chi k ≤ (e.sign * g.height k) / chi k :=
      div_le_div_of_nonneg_right hgap hchi.le
    rw [hdiv] at h1
    have h2 : (e.sign * g.height k) / chi k = e.sign * (g.α - g.β) := by
      unfold GatePair.height; field_simp [hchi.ne']
    linarith
  have hno_contact : ∀ᵐ h ∂g.steps.law, ∀ s t : ℝ≥0,
      ¬ IsInteriorAvailableContact (η₁ h) (ζ₁ h) (η₂ h) (ζ₂ h) s t := by
    have h4k : 0 < 4 - k := sub_pos.2 hk.2
    have hθ_pos : 0 < e.sign * (g.α - g.β) := lt_of_lt_of_le (by positivity [Real.pi_pos, hk.1]) hθ_ge
    cases e with
    | right =>
      simp only [Side.sign, one_mul] at he_xy hθ_ge hθ_pos
      have hsr := (Seal.Final.IsFlowLine_stays_right_of_lt (hκ := hk.1) (hκ4 := hk.2)
        (hb := hg.1) (hx := (sub_pos.1 he_xy).le) (hθ := sub_pos.1 hθ_pos)
        (hh := hh) (hη₁ := hF₂) (hη₂ := hF₁)).2 hθ_ge
      filter_upwards [hsr] with h hω s t hst
      exact hω t s ⟨hst.2.1, hst.1, hst.2.2.1.symm, hst.2.2.1 ▸ hst.2.2.2⟩
    | left =>
      simp only [Side.sign, neg_one_mul, neg_sub] at he_xy hθ_ge hθ_pos
      exact (Seal.Final.IsFlowLine_stays_right_of_lt (hκ := hk.1) (hκ4 := hk.2)
        (hb := hg.1) (hx := (sub_pos.1 he_xy).le) (hθ := sub_pos.1 hθ_pos)
        (hh := hh) (hη₁ := hF₁) (hη₂ := hF₂)).2 hθ_ge
  have hco₁ := N5_2.ae_continuousOn hF₁
  have hco₂ := N5_2.ae_continuousOn hF₂
  have htr₁ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.x g.α) hF₁
  have htr₂ := N5_2.ae_transient hk.1 (N5_2.word_ordered g.steps k g.y g.β) hF₂
  filter_upwards [hno_contact, hline₁, hline₂, hco₁, hco₂, htr₁, htr₂] with h hnc hl₁ hl₂ hc₁ hc₂ ht₁ ht₂
  intro T s t ha hb hfa
  have hreg₁ : N5_2.Regular (η₁ h) (ζ₁ h) := ⟨hc₁, ht₁⟩
  have hreg₂ : N5_2.Regular (η₂ h) (ζ₂ h) := ⟨hc₂, ht₂⟩
  -- For any `r ∈ (0, 1)` where `completedTrace η ζ` is strictly injective on `[r, r']` (`r < r' < 1`),
  -- we get `u < ζ` with `value ((completedTrace η ζ).run r) = η u`!
  have hcap_lt : ∀ {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}, N5_2.Regular η ζ →
      ∀ {c : Curve}, c = completedTrace η ζ →
      ∀ {r r' : ℝ}, 0 < r → r < r' → r' < 1 →
      value (c.run r) ≠ value (c.run r') →
      ∃ u : ℝ≥0, (u : ℝ≥0∞) < ζ ∧ value (c.run r) = η u := by
    intro η ζ hreg c hc_eq r r' hr0 hrr' hr'1 hne
    have hF := N5_2.continuousOn_ctFun hreg
    have hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1 := by
      rcases (N4_3Rep.clock_nonneg (N5_2.rawOf (N5_2.ctFun η ζ)) 1).lt_or_eq with h | h
      · exact h
      · exfalso
        have hconst : ∀ s ∈ unitInterval, (completedTrace η ζ).run s = N5_2.ctFun η ζ 0 := fun s hs => by
          have hmem : (completedTrace η ζ).run s ∈ N5_2.ctFun η ζ '' unitInterval := by
            rw [N5_2.completedTrace_eq, ← N4_1.trace_ofFun_closed hF]; exact ⟨s, hs, rfl⟩
          obtain ⟨u, hu, hu_eq⟩ := hmem
          rw [← hu_eq]
          have hcl_u : Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) ⟨u, hu⟩ = 0 :=
            le_antisymm ((N4_3Rep.clock_mono _ (Subtype.mk_le_mk.2 hu.2)).trans h.symm.le)
              (N4_3Rep.clock_nonneg _ _)
          have hraw := N4_3Rep.eq_of_clock_eq (N5_2.rawOf (N5_2.ctFun η ζ))
            (a := 0) (b := ⟨u, hu⟩) (Subtype.mk_le_mk.2 hu.1)
            ((N4_3Rep.clock_zero _).trans hcl_u.symm)
          have h1 := N1_2.ofFun_spec hF ⟨u, hu⟩
          have h0 := N1_2.ofFun_spec hF 0
          exact (h1.symm.trans (hraw.symm.trans h0))
        apply hne; rw [hc_eq, hconst r ⟨hr0.le, (hrr'.trans hr'1).le⟩, hconst r' ⟨(hr0.trans hrr').le, hr'1.le⟩]
    obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr0.le, (hrr'.trans hr'1).le⟩
    obtain ⟨w', hw'⟩ := N4_3Rep.Phi_surj (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r', (hr0.trans hrr').le, hr'1.le⟩
    have hw_lt : (w : ℝ) < 1 := lt_of_le_of_ne w.2.2 fun he => by
      have h1 : w = 1 := Subtype.ext he
      rw [h1, N4_3Rep.Phi_one _ hL] at hw
      have := congrArg Subtype.val hw; simp at this; linarith
    have hw'_lt : (w' : ℝ) < 1 := lt_of_le_of_ne w'.2.2 fun he => by
      have h1 : w' = 1 := Subtype.ext he
      rw [h1, N4_3Rep.Phi_one _ hL] at hw'
      have := congrArg Subtype.val hw'; simp at this; linarith
    have hww' : (w : ℝ) < (w' : ℝ) := by
      by_contra hle; push_neg at hle
      have hmono := N4_3Rep.Phi_mono (N5_2.rawOf (N5_2.ctFun η ζ)) hL (Subtype.mk_le_mk.2 hle)
      rw [hw, hw'] at hmono
      have : r' ≤ r := hmono
      linarith
    let u_r : ℝ≥0 := ((w : ℝ) / (1 - (w : ℝ))).toNNReal
    let u_r' : ℝ≥0 := ((w' : ℝ) / (1 - (w' : ℝ))).toNNReal
    have hu_lt_r' : u_r < u_r' := by
      have h1 : 0 < 1 - (w : ℝ) := sub_pos.2 hw_lt
      have h2 : 0 < 1 - (w' : ℝ) := sub_pos.2 hw'_lt
      have hdiv : (w : ℝ) / (1 - (w : ℝ)) < (w' : ℝ) / (1 - (w' : ℝ)) := by
        rw [div_lt_div_iff₀ h1 h2]; nlinarith [w.2.1, w'.2.1]
      exact (Real.toNNReal_lt_toNNReal_iff (div_pos (lt_of_le_of_lt w.2.1 hww') h2)).2 hdiv
    have hval_r : value (c.run r) = η (min ζ (u_r : ℝ≥0∞)).toNNReal := by
      have hr_eq : r = ((N4_3Rep.Phi (N5_2.rawOf (N5_2.ctFun η ζ)) hL w : unitInterval) : ℝ) :=
        (congrArg Subtype.val hw).symm
      rw [hc_eq, hr_eq, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
      unfold N5_2.ctFun; rw [if_pos hw_lt]; rfl
    have hval_r' : value (c.run r') = η (min ζ (u_r' : ℝ≥0∞)).toNNReal := by
      have hr'_eq : r' = ((N4_3Rep.Phi (N5_2.rawOf (N5_2.ctFun η ζ)) hL w' : unitInterval) : ℝ) :=
        (congrArg Subtype.val hw').symm
      rw [hc_eq, hr'_eq, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
      unfold N5_2.ctFun; rw [if_pos hw'_lt]; rfl
    have hltζ : (u_r : ℝ≥0∞) < ζ := by
      by_contra hle; push_neg at hle
      have hle' : ζ ≤ (u_r' : ℝ≥0∞) := hle.trans (ENNReal.coe_le_coe.2 hu_lt_r'.le)
      apply hne; rw [hval_r, hval_r', min_eq_left hle, min_eq_left hle']
    exact ⟨u_r, hltζ, by rw [hval_r, min_eq_right hltζ.le, ENNReal.toNNReal_coe]⟩
  -- Apply `hcap_lt` to `a = g.first k h` at `(s, T)` and `b = g.second k h` at `(t, t + db/2)`!
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hne_a : (g.first k h).pos s ≠ (g.first k h).pos T :=
    ha.2.2.1.ne ⟨hs0.le, hfa.2.1.le⟩ ⟨ha.1.le, le_rfl⟩ hfa.2.1.ne
  obtain ⟨u, hu, hη₁u⟩ := hcap_lt hreg₁ hl₁ hs0 hfa.2.1 ha.2.1 hne_a
  obtain ⟨db, hdb, hbI, _, hib, _⟩ := hfa.2.2.2.1.1
  let t' := min (t + db / 2) ((t + 1) / 2)
  have htt' : t < t' := lt_min (by linarith) (by linarith [hb.2.1])
  have ht'1 : t' < 1 := (min_le_right _ _).trans_lt (by linarith [hb.2.1])
  have ht'_db : t' ∈ Icc (t - db) (t + db) :=
    ⟨by linarith, (min_le_left _ _).trans (by linarith)⟩
  have hne_b : (g.second k h).pos t ≠ (g.second k h).pos t' :=
    hib.ne ⟨by linarith, by linarith⟩ ht'_db htt'.ne
  obtain ⟨v, hv, hη₂v⟩ := hcap_lt hreg₂ hl₂ hb.1 htt' ht'1 hne_b
  exact hnc u v ⟨hu, hv, hη₁u.symm.trans (hfa.2.2.2.2.1.trans hη₂v),
    hη₁u ▸ ha.2.2.2 ⟨hs0, hfa.2.1.le⟩⟩

end IGBlueprint.Lib.N27_3

