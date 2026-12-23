import IGBlueprint.Lib.N77_5FinPrdSlwCov
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N10_6Antichain

/-!
# 77.5, `SecondLaw`: the null events of the pieces of one chord between two tips which are known only on an event

`stops`: a chord with two boundary weights is cut on the event `E` at two tips. The head `φ X` is known from every longer head, the
(reversed) tail `ψ X` from every longer tail, and `E` itself is known from the head and the tail. Then the middle piece, on the event that it stays
in the open half-plane, has the null events of the chord without weights in the domain of the head and the tail, also jointly with
data which are known from the head and the tail. This is `tie` of 77.3 for countably many rules `antichainStop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin IGBlueprint.Lib.N77_3Fin.Sup
open IGBlueprint.Lib.N10_6 (antichainStop chainCut_eq reach Antichain)
open IGBlueprint.Lib.StrongMarkov (c0)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- `sub_part` of 77.3 with the range of the new clock. -/
theorem sub_part' {f : ℝ → Sph} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : ∃ φ : ℝ → ℝ, MapsTo φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    ∀ a ∈ (Icc (0 : ℝ) 1), ∀ b ∈ (Icc (0 : ℝ) 1), a ≤ b → (Curve.ofFun f).part (φ a) (φ b) = Curve.ofFun fun s => f (a + (b - a) * s) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, -, h6⟩ := N11_1FinFin.clock_exists hf
  have hC := N1_2.continuousOn_run (Curve.ofFun f)
  refine ⟨φ, h3, h4, h5, fun a ha b hb hab => ?_⟩
  have m1 : MapsTo (fun s : ℝ => a + (b - a) * s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun s hs => by
    constructor <;> simp only <;> nlinarith [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  have hφ : φ a ≤ φ b := h1 ha hb hab
  have m2 : MapsTo (fun s : ℝ => φ a + (φ b - φ a) * s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun s hs => by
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

/-- The reversed tail of a later cut is a prefix of the reversed tail of an earlier one. -/
theorem tail_prefix (X : Curve) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) (ha1 : a < 1) :
    ((X.part b 1).rev).Prefix (X.part a 1).rev := by
  have hf : ContinuousOn (fun u : ℝ => X.run (1 + (a - 1) * u)) (Icc 0 1) :=
    ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  obtain ⟨θ, h1, h2, h3, h4⟩ := sub_part' hf
  have h0 : (0 : ℝ) < 1 - a := by linarith
  have hu : (1 - b) / (1 - a) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩
  have e : (X.part a 1).rev = Curve.ofFun fun u : ℝ => X.run (1 + (a - 1) * u) := N13_1Fin.part_flip X a 1
  have h5 := h4 0 ⟨le_rfl, zero_le_one⟩ _ hu hu.1
  rw [h2] at h5
  refine ⟨θ ((1 - b) / (1 - a)), ?_, ?_⟩
  · exact h1 hu
  · rw [e, h5, N13_1Fin.part_flip]
    refine N5_2.ofFun_congr fun x _ => ?_
    congr 1
    field_simp
    ring

/-- The path between the ends of the two pieces. -/
def md (φ ψ : Curve → Curve) (X : Curve) : Curve := X.between (φ X).finish (ψ X).finish

/-- `X` is cut at two interior tips. -/
def Pcs (φ ψ : Curve → Curve) (X : Curve) : Prop :=
  N5_3Fin.Good X ∧ ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ φ X = X.part 0 a ∧ ψ X = (X.part b 1).rev ∧ X.run a ∈ half ∧ X.run b ∈ half

variable {φ ψ : Curve → Curve} {X : Curve} {K L : Set Curve}

theorem Pcs.tips (h : Pcs φ ψ X) : Tips (φ X, ψ X) := by
  obtain ⟨hX, a, b, ha, hab, hb, e1, e2, h1, h2⟩ := h
  have hp : X.run 1 = pole := hX.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (φ X).Simple
    rw [e1]; exact N4_5B.simple_part hX.1 le_rfl ha (hab.trans hb).le
  · show (φ X).finish ∈ half
    rw [e1, N1_1J.part_finish]; exact h1
  · show pole ∉ (φ X).trace
    rw [e1, N15_1.trace_part X le_rfl ha.le (hab.trans hb).le]
    rintro ⟨s, hs, e⟩
    have := hX.1 ⟨hs.1, hs.2.trans (hab.trans hb).le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hp.symm)
    linarith [hs.2]
  · show (φ X).finish ∉ (ψ X).trace
    rw [e1, e2, N1_1J.part_finish, N14_1.trace_rev_eq, N15_1.trace_part X (ha.trans hab).le hb.le le_rfl]
    rintro ⟨s, hs, e⟩
    have := hX.1 ⟨(ha.trans hab).le.trans hs.1, hs.2⟩ ⟨ha.le, (hab.trans hb).le⟩ e
    linarith [hs.1]

theorem zero_off (hK : ∀ c ∈ K, c.finish ∈ half) : c0 ∉ (antichainStop K).hits := by
  rintro ⟨c, h1, h2⟩
  have h3 : c.finish ∈ c0.trace := N11_1Rep.prefix_sub h2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [StrongMarkov.trace_c0] at h3
  have h4 := hK c h1
  rw [h3] at h4
  exact absurd (N17_2Chart.mem_half.1 h4) (by simp)

/-- On the event the two rules cut at the two tips. -/
theorem read (hK : IsClosed K) (hL : IsClosed L) (aK : Antichain K) (aL : Antichain L) (hK' : ∀ c ∈ K, c.finish ∈ half)
    (h : Pcs φ ψ X) (h1 : φ X ∈ K) (h2 : ψ X ∈ L) :
    let S := antichainStop K
    let T := antichainStop L
    X ∈ S.live ∧ S.cut X = φ X ∧ T.cut (S.tail X).rev = ψ X ∧ (S.cut X).finish ∈ half ∧ Ev T (S.cut X) (S.tail X) ∧
      mid T (S.tail X) = md φ ψ X := by
  intro S T
  have vS := N10_6.antichainStop_valid hK aK
  have vT := N10_6.antichainStop_valid hL aL
  have ho := zero_off hK'
  obtain ⟨hX, a, b, ha, hab, hb, e1, e2, h3, h4⟩ := h
  have ha1 := hab.trans hb
  have hp : X.run 1 = pole := hX.2.2.1
  have p1 : (φ X).Prefix X := ⟨a, ⟨ha.le, ha1.le⟩, e1.symm⟩
  have c1 : S.cut X = φ X := chainCut_eq aK h1 p1
  have t1 : S.tail X = X.part a 1 := by
    show X.after (S.cut X) = _
    rw [c1, e1, N10_7Fin.after_part hX.1 ⟨ha.le, ha1.le⟩]
  have f1 : (φ X).finish = X.run a := by rw [e1, N1_1J.part_finish]
  have f2 : (ψ X).finish = X.run b := by rw [e2, N13_1Fin.part_flip, N1_1J.part_finish]
  have hl : X ∈ S.live := by
    refine ⟨⟨_, h1, p1⟩, fun e => ?_⟩
    have h5 : X.run a = X.run 1 := by rw [← f1, ← c1, e]; rfl
    have := hX.1 ⟨ha.le, ha1.le⟩ ⟨zero_le_one, le_rfl⟩ h5
    linarith
  have p2 : (ψ X).Prefix (S.tail X).rev := by
    rw [t1, e2]; exact tail_prefix X hab.le hb.le ha1
  have c2 : T.cut (S.tail X).rev = ψ X := chainCut_eq aL h2 p2
  have hh : (S.tail X).rev ∈ T.hits := ⟨_, h2, p2⟩
  refine ⟨hl, c1, c2, ?_, ⟨hh, ?_, ?_⟩, ?_⟩
  · rw [c1, f1]; exact h3
  · rw [c2, f2]; exact h4
  · rw [c1, c2, f1, f2]
    intro e
    have := hX.1 ⟨(ha.trans hab).le, hb.le⟩ ⟨ha.le, ha1.le⟩ e
    linarith
  · obtain ⟨a', -, b', -, -, -, -, h6, h7⟩ := pieces vS vT ho hX hl hh
    rw [h6, ← h7]
    show X.between (S.cut X).finish (T.cut (S.tail X).rev).finish = _
    rw [c1, c2]; rfl

/-- A path which is cut by the two rules is in the event. -/
theorem back {E : Set Curve} (hK : IsClosed K) (hL : IsClosed L) (aK : Antichain K) (aL : Antichain L) (hK' : ∀ c ∈ K, c.finish ∈ half)
    (sK : K ⊆ φ '' E) (sL : L ⊆ ψ '' E) (h2 : ∀ X ∈ E, ∀ X' ∈ E, (φ X).Prefix X' → φ X' = φ X)
    (h3 : ∀ X ∈ E, ∀ X' ∈ E, (ψ X).Prefix X'.rev → ψ X' = ψ X) (hX : N5_3Fin.Good X)
    (h4 : ∀ X₀ ∈ E, ∀ X₁ ∈ E, ∀ a b, 0 < a → a < b → b < 1 → φ X₀ = X.part 0 a → ψ X₁ = (X.part b 1).rev → X ∈ E) :
    let S := antichainStop K
    let T := antichainStop L
    X ∈ S.live → (S.cut X).finish ∈ half → Ev T (S.cut X) (S.tail X) → X ∈ E ∧ φ X ∈ K ∧ ψ X ∈ L := by
  intro S T hl hf hE
  have vS := N10_6.antichainStop_valid hK aK
  have vT := N10_6.antichainStop_valid hL aL
  obtain ⟨a, ha, b, hb, e1, e2, e3, -, -⟩ := pieces vS vT (zero_off hK') hX hl hE.1
  obtain ⟨c, c1, c2, c3, -⟩ := N10_6.antichainStop_live aK hl
  obtain ⟨d, d1, d2⟩ := hE.1
  have d3 : T.cut (S.tail X).rev = d := chainCut_eq aL d1 d2
  have c3' : S.cut X = c := c3
  obtain ⟨X₀, m0, r0⟩ := sK c1
  obtain ⟨X₁, m1, r1⟩ := sL d1
  have f2 : (T.cut (S.tail X).rev).finish = X.run b := by rw [e3, N13_1Fin.part_flip, N1_1J.part_finish]
  have hab : a < b := lt_of_le_of_ne hb.1 fun e => hE.2.2 (by rw [f2, e1, N1_1J.part_finish, e])
  have hb1 : b < 1 := lt_of_le_of_ne hb.2 fun e => by
    have h5 := hE.2.1
    rw [f2, e, show X.run 1 = pole from hX.2.2.1] at h5
    exact N17_2Comp.pole_not_mem_half h5
  have hXE : X ∈ E := h4 X₀ m0 X₁ m1 a b ha.1 hab hb1 (by rw [r0, ← c3', e1]) (by rw [r1, ← d3, e3])
  have g1 := h2 X₀ m0 X hXE (by rw [r0]; exact c2)
  have g2 := h3 X₁ m1 X hXE (by
    rw [r1, ← d3, e3]
    have := tail_prefix X (a := 0) (ha.1.le.trans hb.1) hb.2 zero_lt_one
    rwa [N1_1.part_zero_one] at this)
  exact ⟨hXE, by rw [g1, r0]; exact c1, by rw [g2, r1]; exact d1⟩

end IGBlueprint.Lib.N77_5FinPrd
