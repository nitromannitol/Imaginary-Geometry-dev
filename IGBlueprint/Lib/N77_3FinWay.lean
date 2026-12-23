import IGBlueprint.Lib.N77_3FinSel

/-!
# Node 77.3: the pieces of one path between two stops

`pieces`: a simple path which passes both stops is cut at two clock times; the retained paths, the rest and the middle path
are its parts. `midM`: a measurable version of the middle path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N1_1 (Lc)
open IGBlueprint.Lib.N11_1FinFin (clock_exists)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => Icc (0 : ℝ) 1

/-- The middle path, read by the clock. -/
def midM (T : PrefixStop) (t : Curve) : Curve := (t.rev.part (Lc (T.cut t.rev) / Lc t.rev) 1).rev

namespace Sup

variable {S T : PrefixStop} {X t : Curve}

theorem simple_len (h : X.Simple) : 0 < Lc X :=
  N1_1.Lc_pos_of_ne fun e => zero_ne_one (h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e)

theorem midM_eq (hT : T.Valid) (h : t.Simple) (hh : t.rev ∈ T.hits) : midM T t = mid T t := by
  have hr := N14_1.simple_rev h
  obtain ⟨s, hs, e⟩ := (hT.2.2 _ hh).1
  have hL := simple_len hr
  unfold midM mid
  show _ = (t.rev.after (T.cut t.rev)).rev
  rw [← e, N10_7Fin.after_part hr hs, N1_1.Lc_part _ hs, mul_div_cancel_right₀ _ hL.ne']

theorem midM_meas (hT : T.Valid) : Measurable (midM T) := by
  have h1 : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have h2 : Measurable fun t : Curve => Lc (T.cut t.rev) / Lc t.rev :=
    (N1_1.measurable_Lc.comp (hT.2.1.comp h1)).div (N1_1.measurable_Lc.comp h1)
  have h3 : Measurable fun t : Curve => (t.rev, Lc (T.cut t.rev) / Lc t.rev, (1 : ℝ)) :=
    h1.prodMk (h2.prodMk measurable_const)
  exact h1.comp (CurveMeas.measurable_part.comp h3)

/-- The parts of a path in another clock. -/
theorem sub_part {f : ℝ → Sph} (hf : ContinuousOn f 𝕀) : ∃ φ : ℝ → ℝ, ContinuousOn φ 𝕀 ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    ∀ a ∈ 𝕀, ∀ b ∈ 𝕀, a ≤ b → (Curve.ofFun f).part (φ a) (φ b) = Curve.ofFun fun s => f (a + (b - a) * s) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, -, h6⟩ := clock_exists hf
  have hC := N1_2.continuousOn_run (Curve.ofFun f)
  refine ⟨φ, h2, h4, h5, fun a ha b hb hab => ?_⟩
  have m1 : MapsTo (fun s : ℝ => a + (b - a) * s) 𝕀 𝕀 := fun s hs => by
    constructor <;> simp only <;> nlinarith [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  have hφ : φ a ≤ φ b := h1 ha hb hab
  have m2 : MapsTo (fun s : ℝ => φ a + (φ b - φ a) * s) 𝕀 𝕀 := fun s hs => by
    have := h3 ha; have := h3 hb
    constructor <;> simp only <;> nlinarith [hs.1, hs.2, (h3 ha).1, (h3 ha).2, (h3 hb).1, (h3 hb).2]
  symm
  rcases hφ.eq_or_lt with he | hlt
  · refine N5_2.ofFun_congr fun s hs => ?_
    have h7 := h6 _ (m1 hs)
    have h8 : φ (a + (b - a) * s) = φ a := le_antisymm
      ((h1 (m1 hs) hb (by nlinarith [hs.1, hs.2])).trans he.ge) (h1 ha (m1 hs) (by nlinarith [hs.1, hs.2]))
    rw [h8] at h7
    rw [← he, sub_self, zero_mul, add_zero, h7]
  · have hd : 0 < φ b - φ a := sub_pos.2 hlt
    have e2 := repar (G := fun s => (Curve.ofFun f).run (φ a + (φ b - φ a) * s))
      (θ := fun s => (φ (a + (b - a) * s) - φ a) / (φ b - φ a)) (hC.comp (by fun_prop) m2)
      (by simp) (by
        simp only [mul_one, add_sub_cancel]
        exact div_self hd.ne') (fun s hs t ht hst => by
        have := h1 (m1 hs) (m1 ht) (by nlinarith)
        simp only
        gcongr) (((h2.comp (by fun_prop) m1).sub continuousOn_const).div_const _)
    refine Eq.trans (N5_2.ofFun_congr fun s hs => ?_) e2
    have h7 := h6 _ (m1 hs)
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, h7]

/-- A part of a reversed part. -/
theorem part_back (c : Curve) {a s : ℝ} (ha : a ∈ 𝕀) (hs : s ∈ 𝕀) :
    ∃ b ∈ Icc a 1, (c.part a 1).rev.part 0 s = (c.part b 1).rev ∧ (c.part a 1).rev.part s 1 = (c.part a b).rev := by
  have hf : ContinuousOn (fun u : ℝ => c.run (1 + (a - 1) * u)) 𝕀 :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, h1, h2, h3, h4⟩ := sub_part hf
  obtain ⟨u, hu, rfl⟩ : s ∈ φ '' 𝕀 := intermediate_value_Icc zero_le_one h1 (by rw [h2, h3]; exact hs)
  have h0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have e : (c.part a 1).rev = Curve.ofFun fun u : ℝ => c.run (1 + (a - 1) * u) := N13_1Fin.part_flip c a 1
  have p1 := h4 0 h0 u hu hu.1
  have p2 := h4 u hu 1 h1' hu.2
  rw [h2] at p1
  rw [h3] at p2
  refine ⟨1 + (a - 1) * u, ?_, ?_, ?_⟩
  · constructor <;> nlinarith [hu.1, hu.2, ha.1, ha.2, mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hu.2),
      mul_nonneg (sub_nonneg.2 ha.2) hu.1]
  · rw [e, p1, N13_1Fin.part_flip]
    refine N5_2.ofFun_congr fun x _ => ?_
    congr 1; ring
  · rw [e, p2, N13_1Fin.part_flip]
    refine N5_2.ofFun_congr fun x _ => ?_
    congr 1; ring

/-- **The pieces of the path.** -/
theorem pieces (hS : S.Valid) (hT : T.Valid) (h0 : c0 ∉ S.hits) (hX : N5_3Fin.Good X) (hl : X ∈ S.live)
    (hh : (S.tail X).rev ∈ T.hits) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Icc a 1, S.cut X = X.part 0 a ∧ S.tail X = X.part a 1 ∧
      T.cut (S.tail X).rev = (X.part b 1).rev ∧ mid T (S.tail X) = X.part a b ∧ middleChord X S T = X.part a b := by
  obtain ⟨a, ha, e1, e2⟩ := live_cut hS h0 hX hl
  have ha' : a ∈ unitInterval := ⟨ha.1.le, ha.2.le⟩
  obtain ⟨s, hs, e3⟩ := (hT.2.2 _ hh).1
  have ht : (S.tail X).Simple := by rw [e2]; exact N4_5B.simple_part hX.1 ha.1.le ha.2 le_rfl
  obtain ⟨b, hb, p1, p2⟩ := part_back X ha' hs
  have hbI : b ∈ unitInterval := ⟨ha.1.le.trans hb.1, hb.2⟩
  have e4 : T.cut (S.tail X).rev = (X.part b 1).rev := by rw [← e3, e2, p1]
  have hm : mid T (S.tail X) = X.part a b := by
    show ((S.tail X).rev.after (T.cut (S.tail X).rev)).rev = _
    rw [← e3, N10_7Fin.after_part (N14_1.simple_rev ht) hs, e2, p2, N14_1.rev_rev_curve]
  refine ⟨a, ha, _, hb, e1, e2, e4, hm, ?_⟩
  show X.part (X.firstTime {(S.cut X).finish}) (X.firstTime {(T.cut (S.tail X).rev).finish}) = _
  rw [e4, e1, N1_1J.part_finish, N13_1Fin.part_flip, N1_1J.part_finish, N15_1.firstTime_run hX.1 ha',
    N15_1.firstTime_run hX.1 hbI]

end Sup

end IGBlueprint.Lib.N77_3Fin
