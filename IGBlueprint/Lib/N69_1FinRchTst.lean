import IGBlueprint.Lib.N69_4FinUseRfn
import IGBlueprint.Lib.N69_1FinRea
import IGBlueprint.Lib.N64_4FinFot
import IGBlueprint.Lib.N51_3FinMec

/-!
# Node 69.1: tests which are reached, along a function and as an event

`rch_arc`: the tests of a curve given by a function are reached iff the function meets them at increasing times (`RchF` of `N69_4FinUseRfn`; one direction is
`reached_arc`). `meas_reached`: the curves which reach a given list form a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N69_1Fin (hitsF arcF arcF_cont arcF_part least)
open IGBlueprint.HitBook (reached)
open IGBlueprint.Lib.N69_4Use (RchF reached_arc)

local notation "I" => unitInterval

theorem meas_reached (D : HitBook) (l : List (ℝ × HitName)) : MeasurableSet {X : Curve | reached D X l} := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons i l ih =>
    have hc := N47_4Fin.isClosed_test D i.2
    have m1 : Measurable fun X : Curve => X.firstTime (pt '' D.tests i.2) := N2_9.measurable_firstTime hc
    have m2 : Measurable fun X : Curve => X.part (X.firstTime (pt '' D.tests i.2)) 1 :=
      CurveMeas.measurable_part.comp (measurable_id.prodMk (m1.prodMk measurable_const))
    exact (measurableSet_lt measurable_const m1).inter ((hc.measurableSet.preimage (N64_4Fin.meas_first hc)).inter (ih.preimage m2))

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {D : HitBook} {G : ℝ → Sph} {a c : ℝ}

theorem rch_of_reached (l : List (ℝ × HitName)) : ∀ {a : ℝ}, a ≤ c → ContinuousOn G (Icc a c) → reached D (arcF G a c) l → RchF D G c a l := by
  induction l with
  | nil => intro a _ _ _; trivial
  | cons i l ih =>
    intro a hac hG hre
    obtain ⟨θ, i⟩ := i
    obtain ⟨h0, h1, h2⟩ : 0 < (arcF G a c).firstTime (pt '' D.tests i) ∧ (arcF G a c).run ((arcF G a c).firstTime (pt '' D.tests i)) ∈ pt '' D.tests i ∧
      reached D ((arcF G a c).part ((arcF G a c).firstTime (pt '' D.tests i)) 1) l := hre
    obtain ⟨κ, hκ⟩ := exists_clocked (arcF_cont hac hG)
    have hr : ∀ u ∈ I, (arcF G a c).run (κ u) = G (a + (c - a) * u) := hκ.run
    set E := pt '' D.tests i with eE
    set t := (arcF G a c).firstTime E with ht
    have htI : t ∈ I := N4_1.firstTime_mem _ _
    obtain ⟨u, hu, e⟩ := hκ.surj htI
    rw [← e] at h1
    have hd : 0 < c - a := by
      refine (sub_nonneg.2 hac).lt_of_ne fun h => ?_
      have h3 : (arcF G a c).run (κ 0) ∈ E := by
        rw [hr 0 ⟨le_rfl, zero_le_one⟩]; rw [hr u hu, ← h, zero_mul] at h1; rwa [← h, zero_mul]
      have h4 := (N47_4Fin.run_firstTime_mem (N47_4Fin.isClosed_test D i) (hκ.maps ⟨le_rfl, zero_le_one⟩) h3).2.2.1
      rw [hκ.zero] at h4
      exact absurd h0 (not_lt.2 h4)
    rw [hr u hu] at h1
    have hleast : IsLeast (hitsF D G a c i) (sInf (hitsF D G a c i)) := least hG ⟨_, N47_2Fin.aff_mem hac hu, h1⟩
    set τ := sInf (hitsF D G a c i)
    -- the least hit is at the first time
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ I, a + (c - a) * v = τ := ⟨(τ - a) / (c - a),
      ⟨div_nonneg (by linarith [hleast.1.1.1]) hd.le, (div_le_one hd).2 (by linarith [hleast.1.1.2])⟩, by field_simp; ring⟩
    have h5 : (arcF G a c).run (κ v) ∈ E := by rw [hr v hv, hv']; exact hleast.1.2
    have h6 : t ≤ κ v := (N47_4Fin.run_firstTime_mem (N47_4Fin.isClosed_test D i) (hκ.maps hv) h5).2.2.1
    have h7 : κ v ≤ t := by
      rw [← e]
      refine hκ.mono hv hu ?_
      have := hleast.2 ⟨N47_2Fin.aff_mem hac hu, h1⟩
      rw [← hv'] at this
      nlinarith
    have h8 : t = κ v := le_antisymm h6 h7
    have hv0 : 0 < v := hv.1.lt_of_ne fun h => by rw [h8, ← h, hκ.zero] at h0; exact lt_irrefl _ h0
    refine ⟨τ, by rw [← hv']; nlinarith, hleast, ih hleast.1.1.2 (hG.mono (Icc_subset_Icc_left hleast.1.1.1)) ?_⟩
    have h9 := arcF_part hκ hv.1 hv.2 le_rfl
    rw [hκ.one, hv', mul_one, add_sub_cancel] at h9
    rwa [h8, h9] at h2

/-- **Reached tests, along a function.** -/
theorem rch_arc (hac : a ≤ c) (hG : ContinuousOn G (Icc a c)) (l : List (ℝ × HitName)) : reached D (arcF G a c) l ↔ RchF D G c a l :=
  ⟨rch_of_reached l hac hG, reached_arc l hac hG⟩

end IGBlueprint.Lib.N69_1Rch
