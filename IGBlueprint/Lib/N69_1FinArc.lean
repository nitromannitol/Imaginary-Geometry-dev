import IGBlueprint.Lib.N69_1FinPen
import IGBlueprint.Lib.N59_1FinArc
import IGBlueprint.Lib.N7_3FinTrav
import IGBlueprint.Lib.N11_3FinStp

/-!
# Node 69.1: initial parts and pieces of a path given by a function

For `G` continuous on `[0,1]` and points which `G` visits for the first time at `p` and `q`: `(ofFun G).through {G p} = arcF G 0 p`, and the piece between them
is `arcF G p q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {G : ℝ → Sph} {a b c p q T : ℝ} {Φ : SphereMap}

theorem arcF_trace (hac : a ≤ c) (hG : ContinuousOn G (Icc a c)) : (arcF G a c).trace = G '' Icc a c := by
  show (Curve.ofFun _).trace = _
  rw [N5_2.trace_ofFun (arcF_cont hac hG)]
  ext y; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨_, N47_2Fin.aff_mem hac hs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rcases hac.eq_or_lt with h | h
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      show G (a + (c - a) * 0) = G t
      rw [mul_zero, add_zero, le_antisymm ht.1 (ht.2.trans h.ge)]
    · have hd : 0 < c - a := by linarith
      refine ⟨(t - a) / (c - a), ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
      show G (a + (c - a) * ((t - a) / (c - a))) = G t
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

theorem arcF_ends (hac : a ≤ c) (hG : ContinuousOn G (Icc a c)) : (arcF G a c).start = G a ∧ (arcF G a c).finish = G c := by
  have h := N11_3Fin.ends_ofFun (arcF_cont hac hG)
  simpa [arcF] using h

theorem arcF_simple (hac : a < c) (hG : ContinuousOn G (Icc a c)) (hi : InjOn G (Icc a c)) : (arcF G a c).Simple := by
  refine N11_3Fin.simple_ofFun (arcF_cont hac.le hG) fun s hs t ht e => ?_
  have h := hi (N47_2Fin.aff_mem hac.le hs) (N47_2Fin.aff_mem hac.le ht) e
  have hd : 0 < c - a := by linarith
  exact mul_left_cancel₀ hd.ne' (add_left_cancel h)

theorem arcF_map (hac : a ≤ c) (hG : ContinuousOn G (Icc a c)) (hΦ : ContinuousOn (Φ ∘ G) (Icc a c)) : (arcF G a c).map Φ = arcF (Φ ∘ G) a c :=
  N62_7Fin.map_ofFun (P := Φ) (arcF_cont hac hG) (arcF_cont hac hΦ)

theorem arcF_congr {G' : ℝ → Sph} (hac : a ≤ c) (h : EqOn G G' (Icc a c)) : arcF G a c = arcF G' a c :=
  N5_2.ofFun_congr fun _ hs => h (N47_2Fin.aff_mem hac hs)

theorem run_arcF (c : Curve) (a b : ℝ) : c.part a b = arcF c.run a b := rfl

/-- **The clock of an arc.** -/
theorem arc_clock (hac : a < c) (hG : ContinuousOn G (Icc a c)) : ∃ κ : ℝ → ℝ, κ a = 0 ∧ κ c = 1 ∧
    (∀ p q, a ≤ p → p ≤ q → q ≤ c → κ p ≤ κ q ∧ (arcF G a c).part (κ p) (κ q) = arcF G p q) ∧
    ∀ p ∈ Icc a c, (∀ t ∈ Ico a p, G t ≠ G p) → (arcF G a c).firstTime {G p} = κ p := by
  obtain ⟨κ, hκ⟩ := exists_clocked (arcF_cont hac.le hG)
  have hd : 0 < c - a := by linarith
  have hu : ∀ p ∈ Icc a c, (p - a) / (c - a) ∈ I := fun p hp =>
    ⟨div_nonneg (by linarith [hp.1]) hd.le, (div_le_one hd).2 (by linarith [hp.2])⟩
  have he : ∀ p, a + (c - a) * ((p - a) / (c - a)) = p := fun p => by rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  refine ⟨fun p => κ ((p - a) / (c - a)), by simp [hκ.zero], by show κ ((c - a) / (c - a)) = 1; rw [div_self hd.ne', hκ.one], fun p q h1 h2 h3 => ?_,
    fun p hp h => ?_⟩
  · have hle : (p - a) / (c - a) ≤ (q - a) / (c - a) := div_le_div_of_nonneg_right (by linarith) hd.le
    have m1 := hu p ⟨h1, h2.trans h3⟩
    have m2 := hu q ⟨h1.trans h2, h3⟩
    refine ⟨hκ.mono m1 m2 hle, ?_⟩
    have := arcF_part hκ m1.1 hle m2.2
    rwa [he, he] at this
  · have m := hu p hp
    have hr : (arcF G a c).run (κ ((p - a) / (c - a))) = G p := by
      have h1 : (arcF G a c).run (κ ((p - a) / (c - a))) = G (a + (c - a) * ((p - a) / (c - a))) := hκ.run _ m
      rw [h1, he]
    refine N47_4Fin.firstTime_eq (hκ.maps m) hr fun s hs h1 => ?_
    obtain ⟨w, hw, rfl⟩ := hκ.surj ⟨hs.1, hs.2.le.trans (hκ.maps m).2⟩
    have h2 : w < (p - a) / (c - a) := by by_contra h2; exact absurd hs.2 (not_lt.2 (hκ.mono m hw (not_lt.1 h2)))
    have h3 : (arcF G a c).run (κ w) = G (a + (c - a) * w) := hκ.run w hw
    rw [mem_singleton_iff, h3] at h1
    rw [lt_div_iff₀ hd] at h2
    exact h _ ⟨by nlinarith [hw.1], by linarith⟩ h1

theorem arc_through (hac : a < c) (hG : ContinuousOn G (Icc a c)) (hp : p ∈ Icc a c) (h : ∀ t ∈ Ico a p, G t ≠ G p) :
    (arcF G a c).through {G p} = arcF G a p := by
  obtain ⟨κ, h0, -, h2, h3⟩ := arc_clock hac hG
  unfold Curve.through
  rw [h3 p hp h, ← h0]
  exact (h2 a p le_rfl hp.1 hp.2).2

theorem arc_between (hac : a < c) (hG : ContinuousOn G (Icc a c)) (hi : InjOn G (Icc a c)) (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ c) :
    (arcF G a c).precedes (G p) (G q) ∧ (arcF G a c).between (G p) (G q) = arcF G p q := by
  obtain ⟨κ, h0, -, h2, h3⟩ := arc_clock hac hG
  have m1 : p ∈ Icc a c := ⟨hp, hpq.trans hq⟩
  have m2 : q ∈ Icc a c := ⟨hp.trans hpq, hq⟩
  have f : ∀ p ∈ Icc a c, ∀ t ∈ Ico a p, G t ≠ G p := fun p hp t ht e => ht.2.ne (hi ⟨ht.1, ht.2.le.trans hp.2⟩ hp e)
  unfold Curve.precedes Curve.between
  rw [h3 p m1 (f p m1), h3 q m2 (f q m2), arcF_trace hac.le hG]
  exact ⟨⟨⟨p, m1, rfl⟩, ⟨q, m2, rfl⟩, (h2 p q hp hpq hq).1⟩, (h2 p q hp hpq hq).2⟩

end IGBlueprint.Lib.N69_1Fin
