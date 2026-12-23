import IGBlueprint.Lib.N79_1RulOrdDck
import IGBlueprint.Lib.N29_1Deck

/-!
# Step 1b of 79.1, `OrderStep`: the line through a graph curve

`Graph M A W`: what `graphAt` says about the places of a curve. `Graph.line`: its lifts are lines with a horizontal tail.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1Cross (ext Good value_pt pt_ne pt_value)

structure Graph (M : ℝ) (A : Curve) (W : ℂ) : Prop where
  good : Good M A
  inf : (OnePoint.infty : Sph) ∉ A.trace
  start : value A.start = W
  last : ∀ t ∈ Icc (0:ℝ) 1, (value (A.run t)).re = M → t = 1

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve} {M : ℝ} {W : ℂ}

theorem graph_trace (hI : 0 < I.modulus) (g : I.graphAt p h s A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ z : ℂ, A.run t = pt z ∧ z.re ∈ Icc 0 I.modulus := by
  have h1 := g.2.2.2.2.1 ⟨t, ht, rfl⟩
  rcases h1 with (⟨z, hz, e⟩ | ⟨z, hz, e⟩) | ⟨z, hz, e⟩
  · exact ⟨z, e.symm, (show z.re ∈ Ioo 0 I.modulus from hz).1.le, (show z.re ∈ Ioo 0 I.modulus from hz).2.le⟩
  · have hz : z.re = 0 := hz
    exact ⟨z, e.symm, by rw [hz], by rw [hz]; exact hI.le⟩
  · have hz : z.re = I.modulus := hz
    exact ⟨z, e.symm, by rw [hz]; exact hI.le, by rw [hz]⟩

theorem start_value (I : AnnularCut) (s : Bool) : value (I.start s) = (if s then I.force else I.driver) * Complex.I := rfl

theorem graph_of (hI : 0 < I.modulus) (g : I.graphAt p h s A) : Graph I.modulus A (value (I.start s)) := by
  obtain ⟨z, hz, hzr⟩ := graph_trace hI g (t := 1) ⟨zero_le_one, le_rfl⟩
  have hfin : ∃ w : ℂ, A.finish = pt w ∧ w.re = I.modulus := by
    obtain ⟨w, hw, e⟩ := g.2.2.1; exact ⟨w, e.symm, hw⟩
  obtain ⟨w, hw, hwr⟩ := hfin
  refine ⟨⟨g.1, by rw [g.2.1]; exact pt_ne _, by rw [hw]; exact pt_ne _, by rw [g.2.1, start_value]; simp, by rw [hw, value_pt, hwr], hI.le,
    fun t ht _ => ?_⟩, ?_, by rw [g.2.1], fun t ht e => ?_⟩
  · obtain ⟨z, e, hz⟩ := graph_trace hI g ht
    rw [e]; exact hz
  · rintro ⟨t, ht, e⟩
    obtain ⟨z, e', -⟩ := graph_trace hI g ht
    exact pt_ne z (e'.symm.trans e)
  · obtain ⟨z, e', -⟩ := graph_trace hI g ht
    refine (N79_1Cross.firstTime_eq_one A _).1 g.2.2.2.1 t ht ?_
    rw [e'] at e ⊢
    exact ⟨z, e, rfl⟩

namespace Graph

theorem ext_neg (t : ℝ) (ht : t < 0) : ext A t = value A.start + t := by unfold N79_1Cross.ext; rw [ite_eq_left ht]

theorem ext_mid {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ext A t = value (A.run t) := by
  unfold N79_1Cross.ext; rw [ite_eq_right (not_lt.2 ht.1), ite_eq_left ht.2]

theorem ext_ge {t : ℝ} (ht : 1 ≤ t) : ext A t = value A.finish + ((t - 1 : ℝ) : ℂ) := by
  rcases ht.eq_or_lt with rfl | h1
  · rw [ext_mid ⟨zero_le_one, le_rfl⟩, sub_self, Complex.ofReal_zero, add_zero]; rfl
  · unfold N79_1Cross.ext; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

variable (g : Graph M A W)
include g

theorem run_ne {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : A.run t ≠ OnePoint.infty := fun e => g.inf ⟨t, ht, e⟩

theorem pt_ext {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : pt (ext A t) = A.run t := by rw [ext_mid ht, pt_value (g.run_ne ht)]

theorem re_mid {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : (ext A t).re ∈ Ico 0 M := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have h1 := g.good.re_mem t ht' (g.run_ne ht')
  rw [ext_mid ht']
  exact ⟨h1.1, lt_of_le_of_ne h1.2 fun e => ht.2.ne (g.last t ht' e)⟩

theorem re_neg {t : ℝ} (ht : t < 0) : (ext A t).re = t := by
  rw [ext_neg t ht, Complex.add_re, g.good.start_re, Complex.ofReal_re, zero_add]

theorem re_ge {t : ℝ} (ht : 1 ≤ t) : (ext A t).re = M + (t - 1) := by
  rw [ext_ge ht, Complex.add_re, g.good.finish_re, Complex.ofReal_re]

theorem re_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (ext A t).re := by
  rcases lt_or_ge t 1 with h1 | h1
  · exact (g.re_mid ⟨ht, h1⟩).1
  · rw [g.re_ge h1]; linarith [g.good.width]

theorem time_of {t : ℝ} (h0 : 0 ≤ (ext A t).re) (h1 : (ext A t).re < M) : t ∈ Ico (0:ℝ) 1 := by
  constructor
  · by_contra h; rw [g.re_neg (not_le.1 h)] at h0; exact h h0
  · by_contra h; rw [g.re_ge (not_lt.1 h)] at h1; linarith [not_lt.1 h]

theorem ext_zero : ext A 0 = W := by rw [ext_mid ⟨le_rfl, zero_le_one⟩, ← g.start]; rfl

theorem proper : ProperLine (ext A) := N79_1PosLan.ext_proper g.good g.inf

/-- **A lift of the curve is a line with a horizontal tail.** -/
theorem line (s : Bool) (j : ℤ) : Line (full p s j A) (deck j W) := by
  have hre : ∀ z, (deck j z).re = z.re := fun z => by rw [deck_eq]; simp
  refine ⟨rfl, N79_1PosLan.translate_proper (a := ⟨univ, N79_1Cross.ext A, 0, 0⟩) g.proper j, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · show logSecants univ (ext A) = logSecants univ (deck j ∘ ext A)
    rw [N29_1.logSecants_deck]
  · rw [hre, ← g.start, g.good.start_re]
  · show deck j (ext A t) = _
    rw [ext_neg t ht, g.start, deck_eq, deck_eq]; ring
  · show 0 ≤ (deck j (ext A t)).re
    rw [hre]; exact g.re_nonneg ht

end Graph

end IGBlueprint.Lib.N79_1RulOrd
