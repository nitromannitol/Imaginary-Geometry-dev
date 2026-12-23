import IGBlueprint.Lib.N38_1FinVis
import IGBlueprint.Lib.N10_3FinK
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N19_1CorFacts
import IGBlueprint.Lib.N7_3FinPiece

/-!
# Node 38.1: the double points are dense on both shores

`no_pause`: a path with distinct ends is constant on no interval of its clock. `many_two`: two times of visit give
`Many c 2 z`. `dense_of`: a path that covers a boundary segment without double points runs through it in one time
interval, so a piece of it lies on the simple curve `alongRay s`, against `NoSimplePiece` (15.1). `denseStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (alongRay_simple alongRay_trace)

attribute [-instance] curveTopology

variable {c : Curve} {z : Sph} {k : ℕ}

/-- A path with distinct ends is constant on no interval. -/
theorem no_pause (h0 : c.start ≠ c.finish) {s t : unitInterval} (hst : s < t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ c.rep u ≠ c.rep s := by
  by_contra! hc
  have hspec : ∀ t : unitInterval, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have hL : Curve.clock c.rep 1 ≠ 0 := fun h => h0 (by
    have h5 := N4_3Rep.eq_of_clock_eq c.rep (a := 0) (b := 1) zero_le_one (by rw [N4_3Rep.clock_zero]; exact h.symm)
    have e0 : c.start = c.rep 0 := N17_2Chart.run_coe c 0
    have e1 : c.finish = c.rep 1 := N17_2Chart.run_coe c 1
    rw [e0, e1, h5])
  have h2 := N10_3Fin.clock_const c.rep hst.le hc
  rw [hspec t, hspec s] at h2
  exact hst.ne (Subtype.ext (mul_right_cancel₀ hL h2).symm)

/-- Ordered visits with other points in between. -/
theorem many_of_seq {t : ℕ → unitInterval} (h1 : Monotone t) (h2 : ∀ i, i < k → c.rep (t (2 * i)) = z)
    (h3 : ∀ i, i + 1 < k → c.rep (t (2 * i + 1)) ≠ z) : Many c k z := by
  have key : ∀ m : ℕ, ∃ δ > 0, ∀ i < m, i + 1 < k → δ ≤ sdist z (c.rep (t (2 * i + 1))) := fun m => by
    induction m with
    | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      obtain ⟨δ, d1, d2⟩ := ih
      by_cases hm : m + 1 < k
      · refine ⟨min δ (sdist z (c.rep (t (2 * m + 1)))), lt_min d1 (sdist_pos (h3 m hm).symm), fun i hi hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact (min_le_left _ _).trans (d2 i h hk)
        · exact min_le_right _ _
      · refine ⟨δ, d1, fun i hi hk => d2 i ?_ hk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h
        · exact absurd hk hm
  obtain ⟨δ, d1, d2⟩ := key k
  exact ⟨δ, d1, t, h1, h2, fun i hi => d2 i (by omega) hi⟩

/-- Ordered distinct times of visit. -/
theorem many_of_times (h0 : c.start ≠ c.finish) {s : ℕ → unitInterval} (hs : Monotone s)
    (h1 : ∀ i, i + 1 < k → s i < s (i + 1)) (h2 : ∀ i, i < k → c.rep (s i) = z) : Many c k z := by
  have hex : ∀ i, ∃ u, s i ≤ u ∧ u ≤ s (i + 1) ∧ (i + 1 < k → c.rep u ≠ z) := fun i => by
    by_cases hi : i + 1 < k
    · obtain ⟨u, u1, u2, u3⟩ := no_pause h0 (h1 i hi)
      exact ⟨u, u1, u2, fun _ => by rwa [h2 i (by omega)] at u3⟩
    · exact ⟨s i, le_rfl, hs i.le_succ, fun h => absurd h hi⟩
  choose m m1 m2 m3 using hex
  let t : ℕ → unitInterval := fun n => if n % 2 = 0 then s (n / 2) else m (n / 2)
  have e0 : ∀ i, t (2 * i) = s i := fun i => by
    show (if 2 * i % 2 = 0 then s (2 * i / 2) else m (2 * i / 2)) = s i
    rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]
  have e1 : ∀ i, t (2 * i + 1) = m i := fun i => by
    show (if (2 * i + 1) % 2 = 0 then s ((2 * i + 1) / 2) else m ((2 * i + 1) / 2)) = m i
    rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
  refine many_of_seq (t := t) (monotone_nat_of_le_succ fun n => ?_) (fun i hi => by rw [e0]; exact h2 i hi)
    fun i hi => by rw [e1]; exact m3 i hi
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
  · rw [e0, e1]; exact m1 i
  · rw [e1, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, e0]; exact m2 i

/-- Two times of visit. -/
theorem many_two (h0 : c.start ≠ c.finish) {s t : unitInterval} (hst : s < t) (hs : c.rep s = z) (ht : c.rep t = z) :
    Many c 2 z := by
  refine many_of_times h0 (s := fun n => if n = 0 then s else t) (monotone_nat_of_le_succ fun n => ?_)
    (fun i hi => ?_) fun i hi => ?_
  · rcases n with _ | n
    · simpa using hst.le
    · simp
  · obtain rfl : i = 0 := by omega
    simpa using hst
  · rcases i with _ | i
    · simpa using hs
    · simpa using ht

/-- **A covered segment without double points is run through in one time interval.** -/
theorem interval_of_single (h0 : c.start ≠ c.finish) {J : Set Sph} (hJ : IsClosed J) (hc : IsPreconnected J)
    (hsub : J ⊆ c.trace) (h1 : ∀ z ∈ J, ¬ Many c 2 z) {a b s : unitInterval} (ha : c.rep a ∈ J) (hb : c.rep b ∈ J)
    (has : a ≤ s) (hsb : s ≤ b) : c.rep s ∈ J := by
  have hT : IsClosed (c.rep ⁻¹' J) := hJ.preimage c.rep.continuous
  have hA : IsClosed (c.rep '' (c.rep ⁻¹' J ∩ Iic s)) :=
    ((hT.inter isClosed_Iic).isCompact.image c.rep.continuous).isClosed
  have hB : IsClosed (c.rep '' (c.rep ⁻¹' J ∩ Ici s)) :=
    ((hT.inter isClosed_Ici).isCompact.image c.rep.continuous).isClosed
  obtain ⟨z, hz, ⟨t, ⟨-, ht⟩, e⟩, ⟨t', ⟨-, ht'⟩, e'⟩⟩ := isPreconnected_closed_iff.1 hc _ _ hA hB (fun z hz => by
    obtain ⟨t, ht, e⟩ := hsub hz
    have e2 : c.rep ⟨t, ht⟩ = z := (N17_2Chart.run_coe c ⟨t, ht⟩).symm.trans e
    rcases le_total (⟨t, ht⟩ : unitInterval) s with h | h
    · exact Or.inl ⟨_, ⟨by rw [mem_preimage, e2]; exact hz, h⟩, e2⟩
    · exact Or.inr ⟨_, ⟨by rw [mem_preimage, e2]; exact hz, h⟩, e2⟩)
    ⟨_, ha, a, ⟨ha, has⟩, rfl⟩ ⟨_, hb, b, ⟨hb, hsb⟩, rfl⟩
  have h2 : t = t' := by
    by_contra hne
    exact h1 z hz (many_two h0 (lt_of_le_of_ne (le_trans ht ht') hne) e e')
  have h3 : s = t := le_antisymm (h2 ▸ ht') ht
  rw [h3, e]
  exact hz

/-- **Double points near every boundary point.** -/
theorem dense_of (h0 : c.start ≠ c.finish) (hN : NoSimplePiece c) (hr : ∀ x, realPt x ∈ c.trace) (s : Side) :
    s.physicalRay ⊆ closure ({z | Many c 2 z} ∩ s.physicalRay) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closure_iff]
  intro O hO hxO
  by_contra hne
  have hcont : Continuous realPt := N15_1.continuous_realPt
  have hopen : IsOpen (realPt ⁻¹' O ∩ s.ray) :=
    (hO.preimage hcont).inter (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x ⟨hxO, hx⟩
  have hin : ∀ y ∈ Icc x (x + ε / 2), realPt y ∈ O ∧ y ∈ s.ray := fun y hy => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hinj : Function.Injective realPt := fun a b h => Complex.ofReal_injective (OnePoint.coe_injective h)
  set J : Set Sph := realPt '' Icc x (x + ε / 2) with hJ
  have hJc : IsClosed J := (isCompact_Icc.image hcont).isClosed
  have hJp : IsPreconnected J := isPreconnected_Icc.image _ hcont.continuousOn
  have hJ1 : ∀ z ∈ J, ¬ Many c 2 z := by
    rintro _ ⟨y, hy, rfl⟩ hm
    exact hne ⟨_, (hin y hy).1, hm, y, (hin y hy).2, rfl⟩
  have hJs : J ⊆ c.trace := by rintro _ ⟨y, -, rfl⟩; exact hr y
  have hJd : J ⊆ (alongRay s).trace := by
    rw [alongRay_trace]
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inr ⟨y, (show 0 < s.sign * y from (hin y hy).2).le, rfl⟩
  -- two times in the segment
  have hpt : ∀ y ∈ Icc x (x + ε / 2), ∃ t : unitInterval, c.rep t = realPt y := fun y _ => by
    obtain ⟨t, ht, e⟩ := hr y
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm.trans e⟩
  have m0 : x ∈ Icc x (x + ε / 2) := ⟨le_rfl, by linarith⟩
  have m1 : x + ε / 2 ∈ Icc x (x + ε / 2) := ⟨by linarith, le_rfl⟩
  have main : ∀ a b : unitInterval, a < b → c.rep a ∈ J → c.rep b ∈ J → False := fun a b hab ha hb => by
    have hab' : (a : ℝ) < b := hab
    refine hN a ((a + b) / 2) a.2.1 (by linarith) (by linarith [b.2.2]) (alongRay s) (alongRay_simple s) ?_
    rw [N15_1.trace_part c a.2.1 (by linarith) (by linarith [b.2.2])]
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : u ∈ unitInterval := ⟨a.2.1.trans hu.1, by linarith [hu.2, b.2.2]⟩
    rw [show c.run u = c.rep ⟨u, hu1⟩ from N17_2Chart.run_coe c ⟨u, hu1⟩]
    exact hJd (interval_of_single h0 hJc hJp hJs hJ1 ha hb (show (a : ℝ) ≤ u from hu.1)
      (show u ≤ (b : ℝ) by linarith [hu.2]))
  obtain ⟨a, ha⟩ := hpt _ m0
  obtain ⟨b, hb⟩ := hpt _ m1
  have hA : c.rep a ∈ J := ha ▸ mem_image_of_mem _ m0
  have hB : c.rep b ∈ J := hb ▸ mem_image_of_mem _ m1
  rcases lt_trichotomy a b with h | h | h
  · exact main a b h hA hB
  · rw [h, hb] at ha
    have := hinj ha
    linarith
  · exact main b a h hB hA

/-- **The double points are dense on both shores.** -/
theorem denseStep : DenseStep := by
  intro K hK w hw
  have hK4 : 4 < K := by linarith
  have hr : w.ready := N5_2Fin.ready_of_cum hw.1.1 fun s => hw.1.2 s 0 le_rfl
  filter_upwards [N19_1Cor.fill_facts hK4 hw, N15_1.chord_clauses_gt4 K hK4 w hr] with c h1 h2
  exact dense_of (by rw [h1.half.1, h1.half.2.1]; exact OnePoint.coe_ne_infty _) h2.1 h1.real

end IGBlueprint.Lib.N38_1Fin
