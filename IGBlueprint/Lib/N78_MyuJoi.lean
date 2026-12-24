import IGBlueprint.Lib.N78_MyuCrv
import IGBlueprint.Lib.N78_MwkTxt
import IGBlueprint.Lib.N29_5FinCurve
import IGBlueprint.Lib.N38_1FinDn
import IGBlueprint.Lib.N78_MwdTal

/-!
# Node 78.1, `ObsStepJ`: what `Joined` gives

`joined_time`: the first point of `L` on `X` is before the end of `L`. `Joined.merged`: `Joined` gives `Merged`. `joined_rest`: a continuation which agrees with the rest of `X` up to a contact
with `L` is the rest of `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

variable {X L C : Curve} {t t' : ℝ}

theorem first_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ I := N15_3G1Cut.firstTime_mem _ _

theorem ends_joined (h : L.part (L.firstTime X.trace) 1 = X.part t t') : L.run (L.firstTime X.trace) = X.run t ∧ L.run 1 = X.run t' := by
  have h1 := congrArg Curve.start h
  have h2 := congrArg Curve.finish h
  rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at h1
  rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h2
  exact ⟨h1, h2⟩

theorem joined_time (hX : X.Simple) (h0 : 0 < t) (h1 : t < t') (h2 : t' ≤ 1) (h : L.part (L.firstTime X.trace) 1 = X.part t t') : L.firstTime X.trace < 1 := by
  refine lt_of_le_of_ne (first_mem _ _).2 fun e => ?_
  obtain ⟨a1, a2⟩ := ends_joined h
  rw [e, a2] at a1
  exact h1.ne' (hX ⟨(h0.trans h1).le, h2⟩ ⟨h0.le, h1.le.trans h2⟩ a1)

/-- Before the first time on `X` the line is off `X`. -/
theorem before_off {v : ℝ} (hv : 0 ≤ v) (h : v < L.firstTime X.trace) : L.run v ∉ X.trace := fun hc => by
  have h1 : v ∈ insert (1:ℝ) {t ∈ I | L.run t ∈ X.trace} := Or.inr ⟨⟨hv, h.le.trans (first_mem _ _).2⟩, hc⟩
  have h2 : BddBelow (insert (1:ℝ) {t ∈ I | L.run t ∈ X.trace}) := ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩
  exact absurd (csInf_le h2 h1) (not_le.2 h)

theorem after_on (h0 : 0 < t) (h1 : t < t') (h2 : t' ≤ 1) (h : L.part (L.firstTime X.trace) 1 = X.part t t') :
    L.run '' Icc (L.firstTime X.trace) 1 = X.run '' Icc t t' := by
  rw [← N47_3Fin.trace_part L (first_mem _ _).1 (first_mem _ _).2 le_rfl, h, N47_3Fin.trace_part X h0.le h1.le h2]

theorem joined_merged (hX : X.Simple) (h0 : 0 < t) (h1 : t < t') (h2 : t' ≤ 1) (h : L.part (L.firstTime X.trace) 1 = X.part t t') : Merged X L := by
  obtain ⟨a1, a2⟩ := ends_joined h
  refine ⟨L.firstTime X.trace, ⟨(first_mem _ _).1, joined_time hX h0 h1 h2 h⟩, fun e => ?_, ?_⟩
  · have e : L.run (L.firstTime X.trace) = L.run 1 := e
    rw [a1, a2] at e
    exact h1.ne (hX ⟨h0.le, h1.le.trans h2⟩ ⟨(h0.trans h1).le, h2⟩ e)
  · rw [after_on h0 h1 h2 h]
    exact image_mono (Icc_subset_Icc h0.le h2)

theorem Joined.merged (hX : X.Simple) (h : Joined X L) : Merged X L := by
  obtain ⟨t, t', h0, h1, h2, h3⟩ := h
  exact joined_merged hX h0 h1 h2 h3

/-- **The continuation is the rest of `X`.** -/
theorem joined_rest (hX : X.Simple) (hX1 : X.run 1 = pole) (h0 : 0 < t) (h1 : t < t') (h2 : t' ≤ 1) (h : L.part (L.firstTime X.trace) 1 = X.part t t')
    (hC : AgreeToBank (afterEnd X L) C L) : C = X.part t' 1 := by
  obtain ⟨-, a2⟩ := ends_joined h
  have m' : t' ∈ I := ⟨(h0.trans h1).le, h2⟩
  have e : afterEnd X L = X.part t' 1 := by
    unfold afterEnd Curve.finish
    rw [a2, N29_5Fin.firstTime_run hX m']
  rw [e] at hC
  refine hC.eq_of_free fun s hs hh hL => ?_
  rcases h2.eq_or_lt with h3 | h3
  · have h4 : (X.part t' 1).run s ∈ (X.part t' 1).trace := ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
    rw [N47_3Fin.trace_part X m'.1 h2 le_rfl, h3, Icc_self, image_singleton, mem_singleton_iff, hX1] at h4
    rw [h3, h4] at hh
    obtain ⟨z, -, hz⟩ := hh
    exact OnePoint.coe_ne_infty z hz
  have hs' : s ∈ I := ⟨hs.1.le, hs.2⟩
  have h4 : (X.part t' 1).run s ∈ (X.part t' 1).trace := ⟨s, hs', rfl⟩
  rw [N47_3Fin.trace_part X m'.1 h2 le_rfl] at h4
  obtain ⟨u, hu, eu⟩ := h4
  have huI : u ∈ I := ⟨m'.1.trans hu.1, hu.2⟩
  have hut : t' < u := lt_of_le_of_ne hu.1 fun h5 => by
    have h6 : (X.part t' 1).run s = (X.part t' 1).run 0 := by
      rw [← eu, ← h5]; exact (N47_3Fin.run_part_zero X t' 1).symm
    exact hs.1.ne' (N4_5B.simple_part hX m'.1 h3 le_rfl hs' ⟨le_rfl, zero_le_one⟩ h6)
  obtain ⟨v, hv, ev⟩ := hL
  rw [← eu] at ev
  rcases lt_or_ge v (L.firstTime X.trace) with h5 | h5
  · exact before_off hv.1 h5 (by rw [ev]; exact ⟨u, huI, rfl⟩)
  · have h6 : L.run v ∈ X.run '' Icc t t' := by
      rw [← after_on h0 h1 h2 h]; exact ⟨v, ⟨h5, hv.2⟩, rfl⟩
    rw [ev] at h6
    obtain ⟨w, hw, ew⟩ := h6
    have := hX ⟨h0.le.trans hw.1, hw.2.trans h2⟩ huI ew
    linarith [hw.2]

end IGBlueprint.Lib.N78_Myu
