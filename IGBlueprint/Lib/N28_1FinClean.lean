import IGBlueprint.Lib.N28_1FinStop

/-! A loop which closes before a collision has a clean closing time, and the
first such time after a deterministic one is attained. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib

variable {a : PlaneRay}

/-- A repeat at `t` before which the separator has been interior since `u`. -/
def Succ (a : PlaneRay) (u t : ℝ) : Prop :=
  u < t ∧ (∃ v ∈ Ico u t, a.η v = a.η t) ∧ ∀ v ∈ Ico u t, ¬ (a.X v = 0 ∨ a.X v = 2*π)

theorem suc_iff {u t : ℝ} : Suc a.η a.X u t ↔ ∃ T ≤ t, Succ a u T :=
  ⟨fun ⟨T,hT,h1,h2⟩ => ⟨T,hT.2,hT.1,h1,h2⟩,fun ⟨T,hT,h0,h1,h2⟩ => ⟨T,⟨h0,hT⟩,h1,h2⟩⟩

/-- **Clean closing.** -/
theorem clean_of (h : GoodPlane a) {u t : ℝ} (hs : Succ a u t) : a.clean t := by
  obtain ⟨hut,⟨v,hv,hvt⟩,hno⟩ := hs
  have hO : IsOpen {x | ¬ (a.X x = 0 ∨ a.X x = 2*π)} := ((isClosed_eq (continuous_X h) continuous_const).union
    (isClosed_eq (continuous_X h) continuous_const)).isOpen_compl
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.1 hO u (hno u ⟨le_rfl,hut⟩)
  let s := u-ε/2
  have hsu : s < u := by simp only [s]; linarith
  have hno' : ∀ x ∈ Ico s t, ¬ (a.X x = 0 ∨ a.X x = 2*π) := by
    intro x hx
    rcases lt_or_ge x u with h1 | h1
    · refine hb ?_
      have h2 := hx.1
      simp only [s] at h2
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    · exact hno x ⟨h1,hx.2⟩
  have fresh {x y : ℝ} (hxy : x < y) (hy : y ∈ Ico s t) : a.η y ∉ a.trace x := fun hm =>
    hno' y hy (collision_of_trace h hxy hm)
  have hinj {b c : ℝ} (hb : s ≤ b) (hc : c < t) : InjOn a.η (Icc b c) := by
    by_contra hn
    obtain ⟨x,y,h1,h2,h3,h4⟩ := not_injOn_iff.1 hn
    exact hno' y ⟨hb.trans (h1.trans h2.le),h3.trans_lt hc⟩ (collision_of_repeat h h2 h4)
  have hsv : s < v := hsu.trans_le hv.1
  refine ⟨s,v,hsv,closes_of_repeat h hv.2 hvt ?_,?_,hinj le_rfl hv.2,?_⟩
  · intro x hx y hy hxy
    exact hinj (b := s) (c := max x y) le_rfl (max_lt hx.2 hy.2) ⟨hsv.le.trans hx.1,le_max_left _ _⟩
      ⟨hsv.le.trans hy.1,le_max_right _ _⟩ hxy
  · rw [Set.disjoint_left]
    rintro _ ⟨y,hy,rfl⟩ hm
    rcases hy.2.lt_or_eq with h1 | h1
    · exact fresh (hsv.trans_le hy.1) ⟨hsv.le.trans hy.1,h1⟩ hm
    · rw [h1,←hvt] at hm
      exact fresh hsv ⟨hsv.le,hv.2⟩ hm
  · rw [Set.disjoint_left]
    rintro _ ⟨y,hy,rfl⟩ hm
    exact fresh hy.1 ⟨hsv.le.trans hy.1.le,hy.2⟩ hm

/-- Times by which a loop has closed cleanly, seen from after `m`. -/
def cleanBy (m : ℝ) (a : PlaneRay) : Set ℝ := {t | ∃ u : ℚ, m ≤ u ∧ Suc a.η a.X u t}

theorem bddBelow_cleanBy (m : ℝ) (a : PlaneRay) : BddBelow (cleanBy m a) := by
  refine ⟨m,?_⟩
  rintro t ⟨u,hu,T,hT,-⟩
  exact hu.trans (hT.1.le.trans hT.2)

theorem exists_least (h : GoodPlane a) {m : ℝ} (hne : (cleanBy m a).Nonempty) :
    ∃ T, IsLeast (cleanBy m a) T ∧ ∃ u : ℚ, m ≤ u ∧ Succ a u T := by
  let S : Set ℝ := {T | ∃ u : ℚ, m ≤ u ∧ Succ a u T}
  have hSm : ∀ T ∈ S, m < T := fun T ⟨u,hu,hT⟩ => hu.trans_lt hT.1
  obtain ⟨t₁,u₁,hu₁,hs₁⟩ := hne
  obtain ⟨T₁,hT₁,h₁⟩ := suc_iff.1 hs₁
  have hT₁S : T₁ ∈ S := ⟨u₁,hu₁,h₁⟩
  have hbdd : BddBelow S := ⟨m,fun T hT => (hSm T hT).le⟩
  obtain ⟨l,hl,hi,hle⟩ := h.lift
  obtain ⟨δ,hδ,hsep⟩ := repeat_sep (m := m) (t := T₁) hl.continuousOn hi.injOn fun s _ => hle s
  obtain ⟨T,hTS,hTI,hTT₁⟩ : ∃ T ∈ S, T < sInf S+δ ∧ T ≤ T₁ := by
    rcases (csInf_le hbdd hT₁S).lt_or_eq with h1 | h1
    · obtain ⟨T,hT,h2⟩ := exists_lt_of_csInf_lt ⟨T₁,hT₁S⟩ (lt_min h1 (show sInf S < sInf S+δ by linarith))
      exact ⟨T,hT,h2.trans_le (min_le_right _ _),(h2.trans_le (min_le_left _ _)).le⟩
    · exact ⟨T₁,hT₁S,by linarith,le_rfl⟩
  have hleast : ∀ T' ∈ S, T ≤ T' := by
    intro T' hT'
    by_contra! hlt
    have hinf := csInf_le hbdd hT'
    obtain ⟨u',hu',h',⟨v',hv',hve'⟩,-⟩ := hT'
    obtain ⟨u,hu,hut,⟨v,hv,hve⟩,hno⟩ := hTS
    have hcol := collision_of_repeat h hv'.2 hve'
    have huT' : T' < u := by
      by_contra! h1
      exact hno T' ⟨h1,hlt⟩ hcol
    have h2 := hsep v T (hu.trans hv.1) hv.2 hTT₁ hve
    linarith [hv.1]
  obtain ⟨u,hu,hsu⟩ := hTS
  refine ⟨T,⟨⟨u,hu,suc_iff.2 ⟨T,le_rfl,hsu⟩⟩,?_⟩,u,hu,hsu⟩
  rintro t ⟨u',hu',hs'⟩
  obtain ⟨T',hT',h'⟩ := suc_iff.1 hs'
  exact (hleast T' ⟨u',hu',h'⟩).trans hT'

/-- The first clean closing seen from after `m`. -/
def firstClean (m : ℝ) (a : PlaneRay) : ℝ := sInf (cleanBy m a)

theorem firstClean_clean (h : GoodPlane a) {m : ℝ} (hne : (cleanBy m a).Nonempty) : a.clean (firstClean m a) := by
  obtain ⟨T,hT,u,-,hs⟩ := exists_least h hne
  unfold firstClean
  rw [hT.csInf_eq]
  exact clean_of h hs

theorem firstClean_le_iff (h : GoodPlane a) {m : ℝ} (hne : (cleanBy m a).Nonempty) {t : ℝ} :
    firstClean m a ≤ t ↔ ∃ u : ℚ, m ≤ u ∧ Suc a.η a.X u t := by
  constructor
  · intro ht
    obtain ⟨T,hT,u,hu,hs⟩ := exists_least h hne
    unfold firstClean at ht
    rw [hT.csInf_eq] at ht
    exact ⟨u,hu,suc_iff.2 ⟨T,ht,hs⟩⟩
  · exact fun ht => csInf_le (bddBelow_cleanBy m a) ht

end IGBlueprint.Lib.N28_1Fin
