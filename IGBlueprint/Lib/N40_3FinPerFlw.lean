import IGBlueprint.Lib.N27_5Hlp
import IGBlueprint.Lib.N28_4FinIso

/-!
# Node 40.3: a represented arc is followed up to its end

`fol_of_repO`: if a simple arc of a path `α` is represented in `O` by the curve of a path `β`, then `β` follows `α` from a time
at which `α` is still in `O` up to the end of the arc.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- A path with local arcs is not constant on an interval. -/
theorem not_const {β : ℝ → ℂ} {a b : ℝ} (hab : a < b) (h : LocArc β a) : ∃ y ∈ Ioo a b, β y ≠ β a := by
  obtain ⟨d, hd, -, hi⟩ := h
  refine ⟨a + min (d / 2) ((b - a) / 2), ⟨?_, ?_⟩, fun he => ?_⟩
  · have : 0 < min (d / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
    linarith
  · linarith [min_le_right (d / 2) ((b - a) / 2)]
  · have h0 : 0 < min (d / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
    have := hi ⟨by linarith, by linarith [min_le_left (d / 2) ((b - a) / 2)]⟩ ⟨by linarith, by linarith⟩ he
    linarith

/-- **A represented arc is followed up to its end.** -/
theorem fol_of_repO {α β : ℝ → ℂ} {z : ℂ} {T r v : ℝ} {O : Set ℂ} (h : Trk β z T) (hrv : r < v)
    (hα : ContinuousOn α (Icc r v)) (hi : InjOn α (Icc r v)) (hβ : ∀ t < T, LocArc β t)
    (hr : RepF (pt '' O) (arc α r v) h.crv) :
    ∃ r₁ ∈ Ioo r v, α r₁ ∈ O ∧ ∃ a w, a < w ∧ w ≤ T ∧ N27_3Fin.Follow α β r₁ v a w := by
  obtain ⟨r₁, hr₁, hO, t, t', ht0, htt, ht1, hN, hp⟩ := N27_5Fin.rep_arc hrv hα hr
  have hL : 0 < Curve.clock h.raw 1 := clock_pos_of_rep (x := t) (y := t') fun he =>
    htt.ne (hN.1 ⟨le_rfl, htt.le⟩ ⟨htt.le, le_rfl⟩ he)
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hrg : Icc (phr h.raw 0) (phr h.raw 1) = Icc 0 1 := by rw [phr_zero hL, phr_one hL]
  obtain ⟨x₁, hx₁, e₁⟩ := exists_phr hL zero_le_one (show t ∈ Icc _ _ by rw [hrg]; exact ⟨ht0.le, htt.le.trans ht1⟩)
  obtain ⟨x₂, hx₂, e₂⟩ := exists_phr hL zero_le_one (show t' ∈ Icc _ _ by rw [hrg]; exact ⟨(ht0.trans htt).le, ht1⟩)
  have h01 : 0 < x₁ := lt_of_le_of_ne hx₁.1 fun h2 => ht0.ne (by rw [← e₁, ← h2, phr_zero hL])
  have h12 : x₁ < x₂ := by
    by_contra! hle
    have := monotone_phr h.raw hle
    rw [e₁, e₂] at this; linarith
  obtain ⟨a, ha, rfl⟩ := Trk.exists_ti (T := T) hx₁ h01
  obtain ⟨w, hw, rfl⟩ := Trk.exists_ti (T := T) hx₂ (h01.trans h12)
  have haw : a < w := Trk.ti_lt_iff.1 h12
  have harc : arc α r₁ v = arc β a w := by
    rw [← hp, part_eq_partOf, ← Trk.ofRaw_arc h haw hw, ← ofRaw_part hL hx₁ hx₂ h12.le, e₁, e₂]; rfl
  have hs : ∀ y ∈ Icc a w, phr h.raw (Trk.ti T y) ∈ Icc t t' ∧ ex h.crv.rep (phr h.raw (Trk.ti T y)) = pt (β y) := fun y hy => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← e₁]; exact monotone_phr _ (Trk.ti_le hy.1)
    · rw [← e₂]; exact monotone_phr _ (Trk.ti_le hy.2)
    · have h3 := ex_rep hL (Trk.ti T y)
      rw [h.at_ti (hy.2.trans hw)] at h3; exact h3
  have key : ∀ y ∈ Icc a w, ∀ y' ∈ Icc a w, y < y' → β y ≠ β y' := fun y hy y' hy' hlt he => by
    have h3 := hN.1 (hs y hy).1 (hs y' hy').1 (by rw [(hs y hy).2, (hs y' hy').2, he])
    obtain ⟨x, hx, hne⟩ := not_const hlt (hβ y (hlt.trans_le (hy'.2.trans hw)))
    have hxI : x ∈ Icc a w := ⟨hy.1.trans hx.1.le, hx.2.le.trans hy'.2⟩
    have h4 : phr h.raw (Trk.ti T x) = phr h.raw (Trk.ti T y) :=
      le_antisymm (by rw [h3]; exact monotone_phr _ (Trk.ti_le hx.2.le)) (monotone_phr _ (Trk.ti_le hx.1.le))
    have h5 := (hs x hxI).2
    rw [h4, (hs y hy).2] at h5
    exact hne (OnePoint.coe_injective h5).symm
  have ib : InjOn β (Icc a w) := fun y hy y' hy' he => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact key y hy y' hy' h3 he
    · exact key y' hy' y hy h3 he.symm
  exact ⟨r₁, hr₁, hO, a, w, haw, hw, N27_5Fin.follow_of_arc hr₁.2 haw (hα.mono (Icc_subset_Icc hr₁.1.le le_rfl))
    (h.cont.mono fun y hy => hy.2.trans hw) (hi.mono (Icc_subset_Icc hr₁.1.le le_rfl)) ib harc⟩

end IGBlueprint.Lib.N40_3Fin
