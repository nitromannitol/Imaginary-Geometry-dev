import IGBlueprint.Lib.N5_2FinG
import IGBlueprint.Lib.N5_2FinH
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_5ZF
import IGBlueprint.Lib.N15_6S

/-!
# Node 5.2, final assembly, part M: the path of a stage in its own clock

* `Tame c`: the curve starts at the origin, stays in the closed half plane, does not visit the pole
  or come back to the origin before its end, and its real points move outward on each side;
  `path_tame`: true for the path of a simple stage with positive lifetime;
* `path_esc`: a stage which lands beyond the flank has an `Esc` path;
  `ae_esc`: almost every chordal path of a flank word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

open scoped unitInterval

/-- The path-level facts on the first curve. -/
def Tame (c : Curve) : Prop :=
  c.run 0 = pt 0 ∧ c.trace ⊆ closure half ∧ (∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, c.run t ≠ pt 0) ∧ N4_5D.Rec c

/-- **The clock of the path of a stage with positive lifetime.** -/
theorem path_clock {a : Stage} (hg : a.generated) (hs : SimpleStage a) (hl : 0 < a.life) :
    ∃ φ : I → I, Monotone φ ∧ Function.Surjective φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ u : I, a.path.run (φ u) = a.fromTime u) ∧
      ∀ u : I, (φ u : ℝ) < 1 → (u : ℝ) < 1 ∧ (((u : ℝ) / (1 - u)).toNNReal : ℝ≥0∞) < a.life := by
  have hF := N4_3Start.fromTime_continuousOn hg
  have hspec : ∀ u : I, N5_2.rawOf a.fromTime u = a.fromTime u := N1_2.ofFun_spec hF
  have h0 : a.fromTime 0 = pt (a.η 0) := by simp [Stage.fromTime]
  have hL : 0 < Curve.clock (N5_2.rawOf a.fromTime) 1 := by
    refine lt_of_le_of_ne (N4_3Rep.clock_nonneg _ _) fun hz => ?_
    have hc : ∀ u : I, a.fromTime u = a.fromTime 0 := by
      intro u
      have h1 : N5_2.rawOf a.fromTime 0 = N5_2.rawOf a.fromTime u := by
        refine N4_3Rep.eq_of_clock_eq _ u.2.1 ?_
        rw [N4_3Rep.clock_zero]
        refine le_antisymm (N4_3Rep.clock_nonneg _ _) ?_
        rw [hz]
        exact N4_3Rep.clock_mono _ u.2.2
      rw [← hspec u, ← h1, hspec 0]
      rfl
    obtain ⟨t, ht0, htl⟩ : ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < a.life := by
      obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
      exact ⟨t, ENNReal.coe_pos.1 h1, h2⟩
    have ht0' : (0 : ℝ) < t := ht0
    have hu1 : (t : ℝ) / (1 + t) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hu : (t : ℝ) / (1 + t) ∈ I := ⟨by positivity, hu1.le⟩
    have h2 := hc ⟨_, hu⟩
    have e : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by field_simp; ring
    have h3 : a.fromTime ((t : ℝ) / (1 + t)) = pt (a.η t) := by
      rw [Stage.fromTime, ite_eq_left hu1, e, Real.toNNReal_coe]
    have h4 : pt (a.η t) = pt (a.η 0) := h3.symm.trans (h2.trans h0)
    exact ht0.ne' (hs.1 htl (show ((0 : ℝ≥0) : ℝ≥0∞) < a.life by simpa using hl)
      (OnePoint.coe_injective h4))
  refine ⟨N4_3Rep.Phi (N5_2.rawOf a.fromTime), fun _ _ h => N4_3Rep.Phi_mono _ h,
    N4_3Rep.Phi_surj _ hL, N4_3Rep.Phi_zero _ hL, N4_3Rep.Phi_one _ hL,
    fun u => N5_2.run_Phi hF hL u, fun u hu => ?_⟩
  have hu1 : (u : ℝ) < 1 := by
    refine lt_of_le_of_ne u.2.2 fun h => ?_
    have : u = 1 := Subtype.ext h
    rw [this, N4_3Rep.Phi_one _ hL] at hu
    exact lt_irrefl _ hu
  refine ⟨hu1, ?_⟩
  by_contra hle
  push Not at hle
  have htop : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  -- from `u` on, the path is constant
  have hconst : ∀ y : I, u ≤ y → a.fromTime y = pt (a.η a.life.toNNReal) := by
    intro y huy
    by_cases hy : (y : ℝ) < 1
    · rw [Stage.fromTime, ite_eq_left hy, hg.2.2.1]
      refine hle.trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ?_))
      have h1 : (u : ℝ) ≤ y := huy
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [Stage.fromTime, ite_eq_right hy, Stage.endPoint, ite_eq_right htop]
  have hcl := N4_5ZF.clock_eq_of_const (f := N5_2.rawOf a.fromTime) (t' := (1 : I)) (show (u : ℝ) ≤ 1 from u.2.2)
    fun y hy _ => by rw [hspec, hspec, hconst y hy, hconst u le_rfl]
  rw [N4_3Rep.Phi_coe _ hL, hcl, div_self hL.ne'] at hu
  exact lt_irrefl _ hu

/-- **The path of a simple stage with positive lifetime is tame.** -/
theorem path_tame {a : Stage} (hg : a.generated) (hs : SimpleStage a) (hl : 0 < a.life) :
    Tame a.path := by
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hrun, hlife⟩ := path_clock hg hs hl
  have hη0 : a.η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := hg
    simpa using h0
  -- a time before the end
  have key : ∀ t ∈ Ico (0 : ℝ) 1, ∃ u : I, (φ u : ℝ) = t ∧ (u : ℝ) < 1 ∧
      (((u : ℝ) / (1 - u)).toNNReal : ℝ≥0∞) < a.life ∧
      a.path.run t = pt (a.η ((u : ℝ) / (1 - u)).toNNReal) := by
    intro t ht
    obtain ⟨u, hu⟩ := hsurj ⟨t, ht.1, ht.2.le⟩
    have hu' : (φ u : ℝ) = t := congrArg Subtype.val hu
    obtain ⟨h1, h2⟩ := hlife u (by rw [hu']; exact ht.2)
    refine ⟨u, hu', h1, h2, ?_⟩
    rw [← hu', hrun, Stage.fromTime, ite_eq_left h1]
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have := N4_3Start.path_start hg
    simpa [Curve.start, realPt] using this
  · have := N3_2.trace_raw hg
    rwa [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)] at this
  · obtain ⟨u, -, -, -, h⟩ := key t ht
    rw [h]
    exact OnePoint.coe_ne_infty _
  · obtain ⟨u, hu, h1, h2, h⟩ := key t ⟨ht.1.le, ht.2⟩
    rw [h, ← hη0]
    intro he
    have h3 := hs.1 h2 (show ((0 : ℝ≥0) : ℝ≥0∞) < a.life by simpa using hl)
      (OnePoint.coe_injective he)
    have h4 : (u : ℝ) / (1 - u) ≤ 0 := Real.toNNReal_eq_zero.1 h3
    have h5 : (u : ℝ) = 0 := by
      by_contra hne
      have : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hne)
      exact absurd h4 (not_le.2 (div_pos this (by linarith)))
    have h6 : u = 0 := Subtype.ext h5
    rw [h6, hφ0] at hu
    exact ht.1.ne hu
  · intro u v x y hu huv hv hru hrv hxy
    obtain ⟨tu, eu, hu1, hul, hu2⟩ := key u ⟨hu.le, huv.trans hv⟩
    obtain ⟨tv, ev, hv1, hvl, hv2⟩ := key v ⟨(hu.trans huv).le, hv⟩
    rw [hu2] at hru
    rw [hv2] at hrv
    have htuv : (tu : ℝ) < tv := by
      by_contra hle
      push Not at hle
      have h1 : φ tv ≤ φ tu := hm hle
      have : v ≤ u := by rw [← eu, ← ev]; exact h1
      linarith
    set τu := ((tu : ℝ) / (1 - tu)).toNNReal
    set τv := ((tv : ℝ) / (1 - tv)).toNNReal
    have hx : a.η τu = x := OnePoint.coe_injective hru
    have hy : a.η τv = y := OnePoint.coe_injective hrv
    have hτ : τu < τv := N4_5I.tau_lt tu.2.1 htuv hv1
    obtain ⟨s', hrec⟩ := hs.2.1 τv (lt_of_le_of_lt bot_le hτ) hvl (by rw [hy]; simp)
    have h1 := hrec.2.1
    have h2 := hrec.2.2 τu hτ (by rw [hx]; simp)
    rw [hy] at h1 h2
    rw [hx] at h2
    simp only [Complex.ofReal_re, Side.ray, mem_ofPred_eq] at h1 h2
    cases s' with
    | left =>
      simp only [Side.sign] at h1 h2
      have hy0 : y < 0 := by linarith
      have hx0 : x < 0 := by nlinarith
      rw [abs_of_neg hx0, abs_of_neg hy0]; linarith
    | right =>
      simp only [Side.sign] at h1 h2
      have hy0 : 0 < y := by linarith
      have hx0 : 0 < x := by nlinarith
      rw [abs_of_pos hx0, abs_of_pos hy0]; linarith

/-- **A stage landing beyond the flank has an escaping path.** -/
theorem path_esc {s : Side} {ρ : ℝ} {a : Stage} (hg : a.generated) (h : Land s ρ a) :
    Esc s ρ a.path := by
  obtain ⟨hfin, hpos, ⟨x, hx, hxl⟩, hbef⟩ := h
  have hF := N4_3Start.fromTime_continuousOn hg
  obtain ⟨φ, hm, hsurj, hrun⟩ := exists_clock hF
  set L : ℝ := (a.life.toNNReal : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  have hU1 : L / (1 + L) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hU : L / (1 + L) ∈ I := ⟨by positivity, hU1.le⟩
  have hrep : ∀ u : I, a.path.rep (φ u) = a.fromTime u := fun u => by
    rw [← hrun u]
    exact (N17_2Chart.run_coe _ _).symm
  refine ⟨φ ⟨_, hU⟩, ⟨x, hx, ?_⟩, fun r hr => ?_⟩
  · rw [hrep]
    have e : L / (1 + L) / (1 - L / (1 + L)) = L := by field_simp; ring
    show a.fromTime (L / (1 + L)) = realPt x
    rw [Stage.fromTime, ite_eq_left hU1, e, hL, Real.toNNReal_coe, hxl]
    rfl
  · obtain ⟨u, rfl⟩ := hsurj r
    have hu : (u : ℝ) < L / (1 + L) := by
      by_contra hle
      push Not at hle
      exact absurd (hm (show (⟨_, hU⟩ : I) ≤ u from hle)) (not_le.2 hr)
    rw [hrep, Stage.fromTime, ite_eq_left (hu.trans hU1)]
    have hlt : (((u : ℝ) / (1 - u)).toNNReal : ℝ≥0∞) < a.life := by
      rw [← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_lt_coe]
      rw [Real.toNNReal_lt_iff_lt_coe (div_nonneg u.2.1 (by linarith [u.2.2]))]
      show (u : ℝ) / (1 - u) < L
      have h1 : 0 < 1 - (u : ℝ) := by linarith
      rw [div_lt_iff₀ h1]
      rw [lt_div_iff₀ (by positivity)] at hu
      linarith
    rintro (h | ⟨y, hy, he⟩)
    · exact OnePoint.coe_ne_infty _ h
    · exact hbef _ hlt y hy (OnePoint.coe_injective he).symm

/-! ### Almost every path -/

/-- **Almost every chordal path of a flank word escapes beyond the flank.** -/
theorem ae_esc {k ρ : ℝ} (hk : flowing k) {s : Side} {w : Word} (hF : FlankWord s ρ w) :
    ∀ᵐ c ∂chordal k w, Esc s ρ c := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hF.ready.1)
  obtain ⟨e, X, hR, hXa, hlaw⟩ := hS
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hk.1 hF.ready.1
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]
  rw [hch, ae_map_iff (hp.comp_aemeasurable hXa) (measurableSet_esc s ρ)]
  filter_upwards [ae_land hk hF hR hlaw, hR.2.2] with ω h1 h2
  exact path_esc h2.2 h1

end IGBlueprint.Lib.N5_2Fin
