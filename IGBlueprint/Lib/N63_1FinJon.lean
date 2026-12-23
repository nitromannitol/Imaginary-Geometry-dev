import IGBlueprint.Lib.N63_1FinDat
import IGBlueprint.Lib.N15_8FinArc
import IGBlueprint.Lib.N42_1FinStep
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N6_5FinMatch

/-!
# Node 63.1: a simple path as the join of two of its arcs; the old and the fresh shore of a side

`arc_cut`: two simple arcs of a simple path `L`, from its start to a point and from this point to its end, join to `L`.
`old_facts`, `fr_eq`: the old shore of a side with a switch is the interval from `0` to the switch, the fresh shore the ray beyond it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **A simple path is the join of two of its arcs.** -/
theorem arc_cut {L A T : Curve} (hL : L.Simple) (hA : A.Simple) (hT : T.Simple) (h1 : A.start = L.start) (h2 : A.finish = T.start)
    (h3 : T.finish = L.finish) (sA : A.trace ⊆ L.trace) (sT : T.trace ⊆ L.trace) : A.join T = L := by
  have z0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨m, hm, hme⟩ : T.start ∈ L.trace := sT (N15_8Fin.start_mem T)
  have kA : ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, A.run u = L.run v → v ≤ m := by
    intro u hu v hv e
    by_contra hn
    push Not at hn
    have h4 := N6_4Fin.arc_sub hL (N15_8Fin.conn_part A le_rfl hu.2) (Subset.trans (by
      rintro _ ⟨r, hr, rfl⟩; exact ⟨r, ⟨hr.1, hr.2.trans hu.2⟩, rfl⟩) sA) z0 hv ⟨0, ⟨le_rfl, hu.1⟩, h1⟩ ⟨u, ⟨hu.1, le_rfl⟩, e⟩
    obtain ⟨r, hr, hre⟩ := h4 ⟨m, ⟨hm.1, hn.le⟩, rfl⟩
    have h5 : r = 1 := hA ⟨hr.1, hr.2.trans hu.2⟩ z1 (hre.trans (hme.trans h2.symm))
    have h6 : u = 1 := le_antisymm hu.2 (h5 ▸ hr.2)
    have h7 : v = m := hL hv hm (by rw [← e, h6, hme]; exact h2)
    exact hn.ne' h7
  have kT : ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, T.run u = L.run v → m ≤ v := by
    intro u hu v hv e
    by_contra hn
    push Not at hn
    have h4 := N6_4Fin.arc_sub hL (N15_8Fin.conn_part T hu.1 le_rfl) (Subset.trans (by
      rintro _ ⟨r, hr, rfl⟩; exact ⟨r, ⟨hu.1.trans hr.1, hr.2⟩, rfl⟩) sT) hv z1 ⟨u, ⟨le_rfl, hu.2⟩, e⟩ ⟨1, ⟨hu.2, le_rfl⟩, h3⟩
    obtain ⟨r, hr, hre⟩ := h4 ⟨m, ⟨hn.le, hm.2⟩, rfl⟩
    have h5 : r = 0 := hT ⟨hu.1.trans hr.1, hr.2⟩ z0 (hre.trans hme)
    have h6 : u = 0 := le_antisymm (h5 ▸ hr.1) hu.1
    have h7 : v = m := hL hv hm (by rw [← e, h6, hme]; rfl)
    exact hn.ne h7
  have cap : ∀ p ∈ A.trace, p ∈ T.trace → p = T.start := by
    rintro p ⟨u, hu, rfl⟩ ⟨w, hw, hwe⟩
    obtain ⟨v, hv, hve⟩ := sA ⟨u, hu, rfl⟩
    have h4 := kA u hu v hv hve.symm
    have h5 := kT w hw v hv (hwe.trans hve.symm)
    rw [← hve, le_antisymm h4 h5, hme]
  have hj := N7_3Fin.simple_join h2 hA hT cap
  refine N15_8Fin.ext_trace hj hL ((N42_1Fin.start_join h2).trans h1) ?_
  refine Subset.antisymm (by rw [N7_3Fin.trace_join h2]; exact union_subset sA sT) ?_
  have h4 := N6_4Fin.arc_sub hL (N15_8Fin.conn_part (A.join T) le_rfl le_rfl)
    (show (A.join T).trace ⊆ L.trace by rw [N7_3Fin.trace_join h2]; exact union_subset sA sT) z0 z1
    ⟨0, z0, (N42_1Fin.start_join h2).trans h1⟩ ⟨1, z1, (N42_1Fin.finish_join h2).trans h3⟩
  exact h4

variable {s : Side}

theorem ray_le {u v a b : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) (huv : u ≤ v) (h1 : (alongRay s).run u = realPt a)
    (h2 : (alongRay s).run v = realPt b) : s.sign * a ≤ s.sign * b := by
  have hS := N7_3Fin.alongRay_simple s
  have hm : ∀ w ∈ unitInterval, ∀ c : ℝ, (alongRay s).run w = realPt c → 0 ≤ s.sign * c := fun w hw c hc => by
    have h3 : realPt c ∈ (alongRay s).trace := ⟨w, hw, hc⟩
    rw [N7_3Fin.alongRay_trace] at h3
    rcases h3 with h3 | ⟨x, hx, h3⟩
    · exact absurd h3 (N42_1Fin.realPt_ne_pole c)
    · rwa [← N7_3Fin.realPt_inj h3]
  rcases (hm u hu a h1).eq_or_lt with h3 | h3
  · rw [← h3]; exact hm v hv b h2
  rcases (hm v hv b h2).eq_or_lt with h4 | h4
  · exfalso
    have hb : b = 0 := (mul_eq_zero.1 h4.symm).resolve_left (N7_3Fin.sign_ne s)
    have h5 : v = 0 := hS hv ⟨le_rfl, zero_le_one⟩ (by
      rw [h2, hb, N7_3Fin.realPt_zero]; exact (N14_1.alongRay_start s).symm)
    have h6 : u = 0 := le_antisymm (huv.trans h5.le) hu.1
    have h7 : realPt a = realPt b := by rw [← h1, ← h2, h6, h5]
    rw [N7_3Fin.realPt_inj h7, ← h4] at h3
    exact lt_irrefl _ h3
  · have h5 := N42_1Fin.inc_ray s s u hu v hv huv a h3 b h4 h1 h2
    cases s
    · have a1 : 0 < (-1 : ℝ) * a := h3
      have a2 : 0 < (-1 : ℝ) * b := h4
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h5
      show (-1 : ℝ) * a ≤ (-1 : ℝ) * b; linarith
    · have a1 : 0 < (1 : ℝ) * a := h3
      have a2 : 0 < (1 : ℝ) * b := h4
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h5
      show (1 : ℝ) * a ≤ (1 : ℝ) * b; linarith

theorem ray_lt {u v a b : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) (h1 : (alongRay s).run u = realPt a)
    (h2 : (alongRay s).run v = realPt b) : u < v ↔ s.sign * a < s.sign * b := by
  constructor
  · intro h
    refine lt_of_le_of_ne (ray_le hu hv h.le h1 h2) fun h3 => h.ne (N7_3Fin.alongRay_simple s hu hv ?_)
    rw [h1, h2, mul_left_cancel₀ (N7_3Fin.sign_ne s) h3]
  · intro h
    by_contra hn
    push Not at hn
    exact absurd h (not_lt.2 (ray_le hv hu hn h2 h1))

/-- The time of a point of the ray, and the two parts of the ray. -/
theorem ray_cut {x : ℝ} (hx : 0 < s.sign * x) : ∃ t ∈ Ioo (0 : ℝ) 1, (alongRay s).run t = realPt x ∧
    (alongRay s).through {realPt x} = (alongRay s).part 0 t ∧
      (alongRay s).after ((alongRay s).through {realPt x}) = (alongRay s).part t 1 := by
  have hS := N7_3Fin.alongRay_simple s
  have h0 : realPt x ∈ (alongRay s).trace := by
    rw [N7_3Fin.alongRay_trace]; exact Or.inr ⟨x, hx.le, rfl⟩
  obtain ⟨t, ht, e⟩ := h0
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
    · rw [← h] at e
      have h1 : realPt x = realPt 0 := by rw [← e, N7_3Fin.realPt_zero]; exact N14_1.alongRay_start s
      rw [N7_3Fin.realPt_inj h1, mul_zero] at hx
      exact lt_irrefl _ hx
    · rw [h] at e
      exact N42_1Fin.realPt_ne_pole x (e.symm.trans (N14_1.alongRay_finish s))
  have h1 : (alongRay s).firstTime {realPt x} = t := by rw [← e]; exact N6_5Fin.first_run hS ht
  exact ⟨t, ht', e, by rw [Curve.through, h1], by rw [N14_1.after_through_simple hS, h1]⟩

theorem old_facts {x : ℝ} (hx : 0 < s.sign * x) : ((alongRay s).through {realPt x}).Simple ∧
    ((alongRay s).through {realPt x}).start = pt 0 ∧ ((alongRay s).through {realPt x}).finish = realPt x ∧
      ((alongRay s).through {realPt x}).trace = realPt '' {z | 0 ≤ s.sign * z ∧ s.sign * z ≤ s.sign * x} := by
  obtain ⟨t, ht, e, e1, -⟩ := ray_cut hx
  have hS := N7_3Fin.alongRay_simple s
  have ht1 : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  rw [e1]
  refine ⟨N4_5B.simple_part hS le_rfl ht.1 ht.2.le, (N31_6.start_part _ _ _).trans (N14_1.alongRay_start s), (N31_6.finish_part _ _ _).trans e, ?_⟩
  rw [N15_1.trace_part _ le_rfl ht.1.le ht.2.le]
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr1 : r ∈ unitInterval := ⟨hr.1, hr.2.trans ht.2.le⟩
    have h1 : (alongRay s).run r ∈ (alongRay s).trace := ⟨r, hr1, rfl⟩
    rw [N7_3Fin.alongRay_trace] at h1
    rcases h1 with h1 | ⟨z, hz, h1⟩
    · have : r = 1 := hS hr1 ⟨zero_le_one, le_rfl⟩ (h1.trans (N14_1.alongRay_finish s).symm)
      linarith [hr.2, ht.2]
    · exact ⟨z, ⟨hz, ray_le hr1 ht1 hr.2 h1.symm e⟩, h1⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    have h3 : realPt z ∈ (alongRay s).trace := by rw [N7_3Fin.alongRay_trace]; exact Or.inr ⟨z, h1, rfl⟩
    obtain ⟨r, hr, h4⟩ := h3
    refine ⟨r, ⟨hr.1, ?_⟩, h4⟩
    by_contra hn
    push Not at hn
    exact absurd ((ray_lt ht1 hr e h4).1 hn) (not_lt.2 h2)

theorem new_facts {x : ℝ} (hx : 0 < s.sign * x) :
    ((alongRay s).after ((alongRay s).through {realPt x})).openTrace = realPt '' {z | s.sign * x < s.sign * z} := by
  obtain ⟨t, ht, e, -, e1⟩ := ray_cut hx
  have hS := N7_3Fin.alongRay_simple s
  have ht1 : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  rw [e1, N15_1.openTrace_part' hS ht.1.le ht.2 le_rfl]
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr1 : r ∈ unitInterval := ⟨ht.1.le.trans hr.1.le, hr.2.le⟩
    have h1 : (alongRay s).run r ∈ (alongRay s).trace := ⟨r, hr1, rfl⟩
    rw [N7_3Fin.alongRay_trace] at h1
    rcases h1 with h1 | ⟨z, hz, h1⟩
    · have : r = 1 := hS hr1 ⟨zero_le_one, le_rfl⟩ (h1.trans (N14_1.alongRay_finish s).symm)
      linarith [hr.2]
    · exact ⟨z, (ray_lt ht1 hr1 e h1.symm).1 hr.1, h1⟩
  · rintro ⟨z, h2, rfl⟩
    have h2' : s.sign * x < s.sign * z := h2
    have h3 : realPt z ∈ (alongRay s).trace := by rw [N7_3Fin.alongRay_trace]; exact Or.inr ⟨z, hx.le.trans h2'.le, rfl⟩
    obtain ⟨r, hr, h4⟩ := h3
    refine ⟨r, ⟨(ray_lt ht1 hr e h4).2 h2, lt_of_le_of_ne hr.2 fun h => ?_⟩, h4⟩
    rw [h] at h4
    exact N42_1Fin.realPt_ne_pole z (h4.symm.trans (N14_1.alongRay_finish s))

end IGBlueprint.Lib.N63_1Fin
