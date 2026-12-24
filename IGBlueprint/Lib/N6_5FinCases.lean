import IGBlueprint.Lib.N6_5FinFirst
import IGBlueprint.Boundary
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N5_3Complete
import IGBlueprint.Lib.N5_2Complete
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual

/-!
# Node 6.5: the comparison step applied, and the four cases

* `no_ray`: no contacts with a side whose cumulatives are at least `avoid k`;
* `rev_of_case`: reversal for one word if the germs of the auxiliary curve have contacts at both
  ends, or if there are no contacts at all;
* `rev_all`: all words with at most one separated mark on each side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

variable {k : ℝ} {w : Word} {σ : Side}

theorem total_site {a : ℝ} (h : ∀ m ∈ w.atSide σ, m.1 = 0 ∨ m.1 = a) :
    w.total σ = low (w.atSide σ) + high (w.atSide σ) := by
  rw [N7_1H.total_eq]
  unfold low high
  generalize w.atSide σ = l at h
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
    split_ifs <;> ring

/-- One point off the origin which carries every separated mark. -/
theorem exists_site (hw : w.ordered) (hone : (w.sites σ \ {0}).Subsingleton) :
    ∃ a ∈ σ.ray, ∀ m ∈ w.atSide σ, m.1 = 0 ∨ m.1 = a := by
  by_cases hno : ∀ m ∈ w.atSide σ, m.1 = 0
  · exact ⟨σ.sign, sign_mem σ, fun m hm => Or.inl (hno m hm)⟩
  · push Not at hno
    obtain ⟨m, hm, h0⟩ := hno
    refine ⟨m.1, site_ray hw hm h0, fun n hn => ?_⟩
    by_cases h : n.1 = 0
    · exact Or.inl h
    · exact Or.inr (hone ⟨⟨n.2, hn⟩, h⟩ ⟨⟨m.2, hm⟩, h0⟩)

theorem no_ray (hk : ordinary k) (hw : w.legal) (hone : (w.sites σ \ {0}).Subsingleton)
    (h0 : avoid k ≤ w.cum σ 0) (h1 : avoid k ≤ w.total σ) :
    ∀ᵐ c ∂chordal k w, ∀ x ∈ σ.ray, realPt x ∉ c.trace := by
  obtain ⟨a, ha, hs⟩ := exists_site hw.1 hone
  obtain ⟨ha1, ha2⟩ := ray_eq σ ha
  have ha0 : a ≠ 0 := abs_pos.1 ha2
  have hr := N5_2.ready_of_legal hw
  have e0 : w.cum σ 0 = low (w.atSide σ) := by
    rw [cum_site ha0 hs le_rfl, ite_eq_right (not_le.2 ha2), add_zero]
  have hcont : Continuous fun t : ℝ => σ.sign * t := continuous_const.mul continuous_id
  have hinv : ∀ t : ℝ, σ.sign * (σ.sign * t) = t := fun t => by
    rw [← mul_assoc, N6_6.sign_mul_self, one_mul]
  have himg : ∀ S : Set ℝ, (fun t : ℝ => σ.sign * t) '' S = (fun t : ℝ => σ.sign * t) ⁻¹' S := by
    intro S; ext x
    exact ⟨fun ⟨t, ht, e⟩ => by show σ.sign * x ∈ S; rw [← e]; show σ.sign * (σ.sign * t) ∈ S; rwa [hinv],
      fun hx => ⟨σ.sign * x, hx, hinv x⟩⟩
  have hopen : ∀ S : Set ℝ, IsOpen S → IsOpen ((fun t : ℝ => σ.sign * t) '' S) := fun S hS => by
    rw [himg]; exact hS.preimage hcont
  have habs : ∀ t : ℝ, 0 < t → |σ.sign * t| = t := fun t ht => by
    rw [abs_mul, abs_sign, one_mul, abs_of_pos ht]
  have r1 : OpenReading w σ ((fun t : ℝ => σ.sign * t) '' Ioo 0 |a|) (w.cum σ 0) := by
    refine ⟨hopen _ isOpen_Ioo, (isConnected_Ioo ha2).image _ hcont.continuousOn, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩; exact sign_ray σ ht.1
    · rintro _ ⟨t, ht, rfl⟩
      show w.cum σ |σ.sign * t| = _
      rw [habs t ht.1, cum_site ha0 hs ht.1.le, ite_eq_right (not_le.2 ht.2), add_zero, e0]
  have r2 : OpenReading w σ ((fun t : ℝ => σ.sign * t) '' Ioi |a|) (w.total σ) := by
    refine ⟨hopen _ isOpen_Ioi, isConnected_Ioi.image _ hcont.continuousOn, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩; exact sign_ray σ (ha2.trans ht)
    · rintro _ ⟨t, ht, rfl⟩
      show w.cum σ |σ.sign * t| = _
      rw [habs t (ha2.trans ht), cum_site ha0 hs (ha2.trans ht).le,
        ite_eq_left (show |a| ≤ t from le_of_lt ht), total_site hs]
  filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k w σ _ _ hk hr r1 h0, IGBlueprint.Lib.N5_1Full.n5_1_full k w σ _ _ hk hr r2 h1,
    N14_2.ordinary_polar hk hw ha0] with c h2 h3 h4 x hx hc
  obtain ⟨hx1, hx2⟩ := ray_eq σ hx
  rcases lt_trichotomy |x| |a| with h | h | h
  · exact disjoint_left.1 h2 hc ⟨|x|, ⟨hx2, h⟩, hx1.symm⟩
  · rw [h, ← ha1] at hx1
    exact h4 (hx1 ▸ hc)
  · exact disjoint_left.1 h3 hc ⟨|x|, h, hx1.symm⟩

/-- No contact with the open ray means no contact with the closed shore between the ends. -/
theorem no_shore {c : Curve} (hc : Good c) (h : ∀ x ∈ σ.ray, realPt x ∉ c.trace) :
    ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ∉ shore σ := by
  intro t ht hs
  have hI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  rcases shore_cases hs with e | ⟨x, hx, e⟩
  · exact ht.2.ne (hc.1 hI unitInterval.one_mem (e.trans hc.2.2.1.symm))
  · rcases hx.lt_or_eq with h1 | h1
    · exact h x h1 (e ▸ N9_8.run_mem_trace c t)
    · have h0 : x = 0 := by
        rcases mul_eq_zero.1 h1.symm with h2 | h2
        · cases σ <;> simp [Side.sign] at h2
        · exact h2
      have e' : c.run t = c.run 0 := by
        rw [e, h0, show realPt 0 = pt 0 by simp [realPt]]; exact hc.2.1.symm
      exact ht.1.ne' (hc.1 hI unitInterval.zero_mem e')

theorem no_ray_changeEnds {c : Curve} (h : ∀ x ∈ σ.opp.ray, realPt x ∉ c.trace) :
    ∀ x ∈ σ.ray, realPt x ∉ (changeEnds c).trace := by
  intro x hx hm
  have h0 : x ≠ 0 := abs_pos.1 (ray_eq σ hx).2
  refine h (-x⁻¹) ?_ ((mem_changeEnds h0).1 hm)
  show 0 < σ.opp.sign * _
  rw [N6_6.opp_sign]
  exact sym_exchange.sign x h0 _ hx

end IGBlueprint.Lib.N6_5Fin
