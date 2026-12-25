import MoT.AncItemsDef
import MoT.S16C7

/-!
# Join of Section 16: the clock, the sample as a realization, and uniqueness (third clause of Theorem 16.2).

Deterministic: one sample with `SlitGeometry`, `SlitLengths` and equal shores.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

/-- The common clock: length on the left shore up to the time `u`, and `∞` at the end. -/
def clockOf (γ : ℝ) (d : CutData) (u : ℝ) : ℝ≥0∞ := if 1 ≤ u then ⊤ else shoreLen γ d .left (Iic u)

section

variable {μ : Measure ℝ} (h : LengthClock μ)
include h

theorem clock_zero : μ (Iic 0) = 0 :=
  measure_mono_null (fun t (ht : t ≤ 0) => fun h' : t ∈ Ioo (0 : ℝ) 1 => absurd h'.1 (not_lt.2 ht)) h.carried

theorem clock_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < μ (Iic u) := by
  have h1 : (μ (Iic u)).toReal ∈ Ioi (0 : ℝ) := h.onto ▸ mem_image_of_mem _ hu
  exact (ENNReal.toReal_pos_iff.1 h1).1

theorem clock_lt {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (huv : u < v) : μ (Iic u) < μ (Iic v) :=
  (ENNReal.toReal_lt_toReal (h.finite u hu).ne (h.finite v hv).ne).1 (h.mono hu hv huv)

end

variable {γ : ℝ} {q : Dec ⊤ 1} {d : CutData}

theorem clockOf_zero (h : LengthClock (shoreLen γ d .left)) : clockOf γ d 0 = 0 := by
  simp only [clockOf, not_le.2 one_pos, ite_false]; exact clock_zero h

theorem clockOf_one : clockOf γ d 1 = ⊤ := by simp [clockOf]

theorem clockOf_of_lt {u : ℝ} (hu : u < 1) : clockOf γ d u = shoreLen γ d .left (Iic u) := by simp [clockOf, not_le.2 hu]

theorem clockOf_mono (h : LengthClock (shoreLen γ d .left)) : StrictMonoOn (clockOf γ d) unitInterval := by
  intro u hu v hv huv
  have hu1 : u < 1 := huv.trans_le hv.2
  have hv0 : 0 < v := hu.1.trans_lt huv
  rw [clockOf_of_lt hu1]
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [clock_zero h]
    rcases hv.2.eq_or_lt with rfl | hv1
    · rw [clockOf_one]; exact ENNReal.zero_lt_top
    · rw [clockOf_of_lt hv1]; exact clock_pos h ⟨hv0, hv1⟩
  · rcases hv.2.eq_or_lt with rfl | hv1
    · rw [clockOf_one]; exact h.finite u ⟨hu0, hu1⟩
    · rw [clockOf_of_lt hv1]; exact clock_lt h ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ huv

theorem clockOf_surj (h : LengthClock (shoreLen γ d .left)) (y : ℝ≥0∞) : ∃ u ∈ unitInterval, clockOf γ d u = y := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · exact ⟨1, unitInterval.one_mem, clockOf_one⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, unitInterval.zero_mem, clockOf_zero h⟩
  have h1 : y.toReal ∈ Ioi (0 : ℝ) := ENNReal.toReal_pos hy0 hy
  rw [← h.onto] at h1
  obtain ⟨u, hu, h2⟩ := h1
  refine ⟨u, ⟨hu.1.le, hu.2.le⟩, ?_⟩
  rw [clockOf_of_lt hu.2]
  exact (ENNReal.toReal_eq_toReal_iff' (h.finite u hu).ne hy).1 h2

theorem clockOf_cont (h : LengthClock (shoreLen γ d .left)) : ContinuousOn (clockOf γ d) unitInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Monotone.continuous_of_surjective (fun u v huv => (clockOf_mono h).monotoneOn u.2 v.2 huv) fun y => ?_
  obtain ⟨u, hu, e⟩ := clockOf_surj h y
  exact ⟨⟨u, hu⟩, e⟩

theorem clockOf_read (hd : IsSlitCut γ q d) (hs : shoreLen γ d .left = shoreLen γ d .right) (hl : SlitLengths γ d) (s : Side) (m : ℕ)
    (x : ℝ) (hm : (d.out m).isSome) (hx : 0 < x) : clockOf γ d ((d.piece m).u s x) = bankPos γ d.out s m x := by
  rw [clockOf_of_lt (piece_time hd hm s hx).2, ← hl.read s m x hm hx]
  cases s
  · rfl
  · rw [hs]

/-- **The third clause of Theorem 16.2, for one sample.** -/
theorem realization (hd : IsSlitCut γ q d) (hg : SlitGeometry (q.2 0) d) (hs : shoreLen γ d .left = shoreLen γ d .right)
    (hl : SlitLengths γ d) (hr : LocRem {0}ᶜ (q.2 0).finiteTrace) :
    ∃ (ℓ : ℝ → ℝ≥0∞) (p₀ : ℝ≥0∞ → Sph),
        StrictMonoOn ℓ unitInterval ∧ ContinuousOn ℓ unitInterval ∧ ℓ 0 = 0 ∧ ℓ 1 = ⊤ ∧
        (∀ s m x, (d.out m).isSome → 0 < x → ℓ ((d.piece m).u s x) = bankPos γ d.out s m x) ∧
        (∀ u ∈ unitInterval, p₀ (ℓ u) = (q.2 0).run u) ∧
        ConeRealization γ d.out p₀ (fun m => (d.piece m).F) ∧
        ∀ p G, ConeRealization γ d.out p G →
          ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p (ℓ u) = atInfinity (mulChart a) ((q.2 0).run u)) ∧
            ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half := by
  have hc := hl.clock .left
  have hm := clockOf_mono hc
  have hct := clockOf_cont hc
  have h0 := clockOf_zero hc
  have h1 : clockOf γ d 1 = ⊤ := clockOf_one
  have hread := clockOf_read hd hs hl
  obtain ⟨g, g1, g2, g3, g4⟩ := clock_inv hm hct
  have huniv : Icc (clockOf γ d 0) (clockOf γ d 1) = univ := by rw [h0, h1]; ext y; simp
  rw [huniv] at g1 g2 g4
  have hgc : Continuous g := continuousOn_univ.1 g1
  have him : range g = unitInterval := by
    refine Subset.antisymm (range_subset_iff.2 fun y => g2 (mem_univ y)) fun u hu => ⟨clockOf γ d u, g3 u hu⟩
  have hrun := Lib.N1_2.continuousOn_run (q.2 0)
  refine ⟨clockOf γ d, (q.2 0).run ∘ g, hm, hct, h0, h1, hread, fun u hu => congrArg _ (g3 u hu), ?_, fun p G hp => ?_⟩
  · refine ⟨hrun.comp_continuous hgc fun y => g2 (mem_univ y), ?_, ?_, fun m hm => ⟨(d.piece m).U, ?_, (piece_ext hd hm).1⟩,
      fun m m' hm hm' h => piece_inj hd hm hm' h, univ, dense_univ, fun s m x hm hx _ => ?_⟩
    · rw [← h0, Function.comp_apply, g3 0 unitInterval.zero_mem]
      exact ((hg.ends 0 unitInterval.zero_mem).1).2 rfl
    · rw [← h1, Function.comp_apply, g3 1 unitInterval.one_mem]
      exact ((hg.ends 1 unitInterval.one_mem).2).2 rfl
    · rw [range_comp, him]; exact piece_comp hd hg hm
    · have h2 := (piece_run hd hm s hx).1
      have ht := piece_time hd hm s hx
      have h3 : ((q.2 0).run ∘ g) (bankPos γ d.out s m x) = (d.piece m).F (realPt (s.sign * x)) := by
        rw [← hread s m x hm hx, Function.comp_apply, g3 _ ⟨ht.1.le, ht.2.le⟩, h2]
      rw [h3]
      exact ((piece_ext hd hm).2 _ (Lib.N4_5B.realPt_mem_frontier _).1).mono_left
        (nhdsWithin_mono _ subset_closure)
  · have hC : ConeCompetitor d (p ∘ clockOf γ d) G := by
      have hr' : (p ∘ clockOf γ d) '' unitInterval = range p := by
        refine Subset.antisymm (by rintro _ ⟨u, -, rfl⟩; exact ⟨_, rfl⟩) ?_
        rintro _ ⟨y, rfl⟩
        obtain ⟨u, hu, e⟩ := clockOf_surj hc y
        exact ⟨u, hu, congrArg p e⟩
      obtain ⟨T, hT, hland⟩ := hp.land
      refine ⟨hp.cont.comp_continuousOn hct, by rw [Function.comp_apply, h0]; exact hp.start,
        by rw [Function.comp_apply, h1]; exact hp.finish, by rw [hr']; exact hp.conf, hp.distinct,
        {u | u ∈ Ioo (0 : ℝ) 1 ∧ clockOf γ d u ∈ T}, fun u hu => hu.1, fun u hu => ?_, fun s m x hs hx ht => ?_⟩
      · have hu' : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
        have h2 : clockOf γ d u ∈ Ioo (0 : ℝ≥0∞) ⊤ :=
          ⟨h0 ▸ hm unitInterval.zero_mem hu' hu.1, h1 ▸ hm hu' unitInterval.one_mem hu.2⟩
        have h3 := hT.open_subset_closure_inter isOpen_Ioo h2
        have h4 := mem_closure_image hgc.continuousAt h3
        rw [g3 u hu'] at h4
        refine closure_mono ?_ h4
        rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
        have h5 := g4 y (mem_univ y)
        have h6 := g2 (mem_univ y)
        refine ⟨⟨h6.1.lt_of_ne fun h => ?_, h6.2.lt_of_ne fun h => ?_⟩, by show clockOf γ d (g y) ∈ T; rwa [h5]⟩
        · rw [← h, h0] at h5; exact hy.1.ne h5
        · rw [h, h1] at h5; exact hy.2.ne h5.symm
      · have h2 := hread s m x hs hx
        have h3 := hland s m x hs hx (h2 ▸ ht.2)
        rw [← h2] at h3
        exact h3
    exact MoT.S16C7.uniqueness hd hg hr hC

end MoT.Sk16
