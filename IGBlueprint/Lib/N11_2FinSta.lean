import IGBlueprint.Lib.N11_2FinStaSwap
import IGBlueprint.Lib.N19_4Add
import IGBlueprint.Lib.N10_6FinTv
import IGBlueprint.Lib.N1_3M3

/-!
# Node 11.2, the step `Start`

`zero_near`: the chord without force stays close to a given stub up to its first point on a circle, with positive
probability (support of the chord, `N13_2Fin.follow_all`). `start`: two marks of weight zero are added far away and
their weights are changed (`through_reweight`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_2FinSta

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_2FinDefs IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
  IGBlueprint.Lib.N13_2Fin
open IGBlueprint.Lib.N7_3Fin (finish_mem)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Words with one mark on each side -/

variable {k t : ℝ}

theorem two_sumL {r : Side → ℝ} (hr : ∀ s, -2 < r s) : -2 < ∑ i, min ((two r t).ρL i) 0 := by
  have : ∑ i, min ((two r t).ρL i) 0 = min (r .left) 0 :=
    Fin.sum_univ_one (fun i : Fin 1 => _)
  rw [this]; exact lt_min (hr _) (by norm_num)

theorem two_sumR {r : Side → ℝ} (hr : ∀ s, -2 < r s) : -2 < ∑ i, min ((two r t).ρR i) 0 := by
  have : ∑ i, min ((two r t).ρR i) 0 = min (r .right) 0 :=
    Fin.sum_univ_one (fun i : Fin 1 => _)
  rw [this]; exact lt_min (hr _) (by norm_num)

/-- The empty shape. -/
def nil : Shp := ⟨fun _ => 0, fun _ i => i.elim0, fun _ i => i.elim0, fun _ i => i.elim0⟩

theorem nil_law (hk : 0 < k) : chordal k (nil.word fun _ _ => 0) = chordal k .bare := by
  refine N19_4Add.chordal_eq_of_zero hk (nil.ordered _) N1_3.ordered_bare
    (Fin.castLEOrderEmb (Nat.zero_le _)) (Fin.castLEOrderEmb (Nat.zero_le _)) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun i _ => ?_) (fun i _ => ?_)
  · match i with
    | ⟨0, _⟩ => rfl
  · match i with
    | ⟨0, _⟩ => rfl

theorem two_law (hk : 0 < k) (ht : 0 < t) : chordal k (two (fun _ => 0) t) = chordal k .bare := by
  refine N19_4Add.chordal_eq_of_zero hk (N10_6Fin.two_ordered ht ht) N1_3.ordered_bare
    (Fin.castLEOrderEmb (Nat.zero_le _)) (Fin.castLEOrderEmb (Nat.zero_le _)) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) (fun i _ => ?_) (fun i _ => ?_)
  · match i with
    | ⟨0, _⟩ => rfl
  · match i with
    | ⟨0, _⟩ => rfl

/-! ### The support of the chord up to a circle -/

/-- **The chord without force follows a stub up to a circle.** -/
theorem zero_near (hk : ordinary k) {L : ℝ} (hL : 0 < L) {a : Curve} (ha : Stub a) (hfin : a.finish ∈ circ L)
    (hin : ∀ u ∈ Ico (0 : ℝ) 1, low (Real.log L) (a.run u)) {ε : ℝ} (hε : 0 < ε) :
    chordal k (nil.word fun _ _ => 0) {X | X.through (circ L) ∈ {c | a.fd c < ε}} ≠ 0 := by
  have hσ : ∀ (s : Side) (j : Fin (nil.n s + 1)), avoid k ≤ (fun _ _ => 0 : Vals nil) s j := fun s j => by
    show k / 2 - 2 ≤ 0
    linarith [hk.2]
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, V, q, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := (lv_low (Real.log L)).exists_list ha.simple hin
    (fun V hV hfV => by
      obtain ⟨q, q0, q1, q2, q3, q4⟩ := across (s := 1) one_ne_zero (h := Real.log L)
        (by rw [circ_level hL]; exact hfin) ha.finish_mem hV hfV
      have q5 : ∀ p ∈ q.trace, p ≠ q.start → high (Real.log L) p := fun p hp hne => by
        obtain ⟨x1, -, x3⟩ := q4 p hp hne
        exact .inr ⟨x1, by linarith⟩
      exact ⟨q, q0, q5 _ (finish_mem q) (by rw [q0]; exact q1), q2, q3, q5⟩)
    ((N1_1.isOpen_half).union (lv_low (Real.log L)).oL)
    (by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]; exact Or.inr (Or.inl ha.start)
      · exact Or.inl (ha.sub ⟨u, ⟨h, hu.2⟩, rfl⟩)) hε2
  have qH : q.trace ⊆ half := fun p hp => by
    by_cases h : p = q.start
    · rw [h, ← u4]; exact ha.finish_mem
    · exact (u6 hp).resolve_right fun h' => low_high h' (u9 p hp h)
  have sd : Stub (a.join q) := ⟨u7, by rw [start_join u4, ha.start], ext_sub u4 u7 ha.sub qH⟩
  have hN : IsOpen ({p | high (Real.log L) p} ∩ {pole}ᶜ) := (lv_low _).oH.inter isOpen_compl_singleton
  refine fun hnull => follow_all hk hσ (fun V hV => (u1 V hV).1) sd u8 hN
    ⟨by rw [finish_join u4]; exact u5, fun h => pole_half (h ▸ sd.finish_mem)⟩
    (measure_mono_null (fun X hX => ?_) (measure_union_null hnull (ae_iff.1 (ae_mid hk hσ))))
  by_cases hm : Middle X
  swap; · exact Or.inr hm
  refine Or.inl ?_
  show a.fd (X.through (circ L)) < ε
  have h1 : Trk (l ++ [V]) (X.through (circ L)) := by
    rw [← circ_level hL]
    exact (lv_low _).cross (N := {p | high (Real.log L) p} ∩ {pole}ᶜ) u2 inter_subset_left hm.2.1
      (by rw [hm.1.1]; exact .inl rfl) (by rw [hm.1.2.1]; exact fun h => h.1 (.inl rfl))
      (by rw [hm.1.2.1]; exact fun h => h.2 rfl) hX
  exact (Trk.close hε2.le (fun U hU => (u1 U hU).2.2) u3 h1).trans_lt (by linarith)

/-- **The step `Start`.** The chord of two far marks follows a tube up to a large circle, with positive probability. -/
theorem start : Start := by
  intro k L t r T a hk hr hL ht hT hp ha hTa hfa
  have ht0 : 0 < t := by linarith
  have hfH := ha.finish_mem
  obtain ⟨τ, hτ, hτL, hlow⟩ := (lv_low (Real.log L)).first (c := a) (by rw [ha.start]; exact .inl rfl)
    (.inr ⟨fun e => Stub.zero_nmem (e ▸ hfH), Real.log_lt_log hL hfa⟩)
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  rw [circ_level hL] at hτL
  have hmul : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → τ * u ≤ τ := fun hu => mul_le_of_le_one_right hτI.1 hu.2
  have hstub : Stub (a.part 0 τ) := by
    refine ⟨N4_5B.simple_part ha.simple le_rfl hτ.1 hτ.2.le, by rw [N31_6.start_part]; exact ha.start, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [run_part hτI hu']
    exact ha.sub ⟨τ * u, ⟨mul_pos hτ.1 hu.1, (hmul hu').trans hτ.2.le⟩, rfl⟩
  have hfoll := follows_through hT hp hTa ⟨hτ.1, hτ.2.le⟩ hτL
  obtain ⟨ε, hε, hnear⟩ := follows_open hT hfoll
  have hz := zero_near hk hL hstub (by rw [N31_6.finish_part]; exact hτL) (fun u hu => by
    rw [run_part hτI ⟨hu.1, hu.2.le⟩]
    exact hlow _ ⟨mul_nonneg hτI.1 hu.1, mul_lt_of_lt_one_right hτ.1 hu.2⟩) hε
  have hmid : ∀ᵐ c ∂chordal k (nil.word fun _ _ => 0), Middle c := ae_mid hk fun s j => by
    show k / 2 - 2 ≤ 0
    linarith [hk.2]
  rw [nil_law hk.1, ← two_law hk.1 ht0] at hz hmid
  have key := through_reweight hk (w := two (fun _ => 0) t) (N10_6Fin.two_ready ht0 ht0) (v := two r t) (N10_6Fin.two_ready ht0 ht0) rfl rfl
    (fun i => match i with | ⟨0, _⟩ => rfl) (fun i => match i with | ⟨0, _⟩ => rfl) hL
    (fun i _ => match i with | ⟨0, _⟩ => neg_le_neg ht) (fun i _ => match i with | ⟨0, _⟩ => ht)
    (two_sumL fun _ => by norm_num) (two_sumR fun _ => by norm_num) (two_sumL hr) (two_sumR hr) hmid
    (MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩) hz
  exact pos_iff_ne_zero.2 fun h0 => key (measure_mono_null (fun X hX => hnear _ hX) h0)

end IGBlueprint.Lib.N11_2FinSta

