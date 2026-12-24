import IGBlueprint.Lib.P6cLines
import IGBlueprint.Lib.P6bCircle

/-!
# A label whose line does not escape carries the same integer in both samples

A line which tends to infinity stays in one compact part of the inverted domain. So a line which does
not escape has divergent capacity, and then its integer is one function of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.P6c

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV IGBlueprint.Lib.P6b
  IGBlueprint.Lib.N39_4Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- A line which tends to infinity stays in one compact part of the inverted domain. -/
theorem compact_of_goes {U : Window} {a z : ℂ} {θ : ℝ} {γ : Ray} {h : Fld U} (H : Tr θ U z γ h)
    (hz : z ∈ points U) (ha : a ∉ points U) (hgo : goesToInfinity U z γ) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ dt U a ∧
      ∀ n, ∀ v ∈ (Ray.geometry U z γ n).finiteTrace, v ≠ a ∧ push a v ∈ K := by
  set S : Set ℂ := ⋃ n, (Ray.geometry U z γ n).finiteTrace with hS
  have hfr : ∀ n, (Ray.geometry U z γ n).finiteTrace =
      fr U z γ (Ray.endTime (around U z) γ n) := fun n => by
    rw [N30_5FinMov.geo_eq H.rg]; rfl
  have hA : ∀ n, Ray.endTime (around U z) γ n ∈ Alive (around U z) γ := fun n => ⟨n, le_rfl⟩
  have hSU : S ⊆ points U := iUnion_subset fun n => (hfr n) ▸ H.sub hz (hA n)
  -- the part of the line in a disk lies in one prefix
  have hdisk : ∀ R : ℝ, ∃ i, ∀ v ∈ S, ‖v‖ ≤ R →
      v ∈ fr U z γ (Ray.endTime (around U z) γ i) := by
    intro R
    obtain ⟨i, hi⟩ := hgo R
    refine ⟨i, fun v hv hvR => ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hv
    rw [hfr n, H.fr_eq (hA n)] at hn
    rcases hn with rfl | ⟨s, hs, rfl⟩
    · exact H.mem (hA i)
    · rw [H.fr_eq (hA i)]
      refine mem_insert_of_mem _ ⟨s, mem_Iic.2 (not_lt.1 fun hlt => ?_), rfl⟩
      exact (hi s ⟨n, hs⟩ hlt).not_ge hvR
  have hne : ∀ v ∈ S, v ≠ a := fun v hv e => ha (e ▸ hSU hv)
  -- the inverted line is bounded
  have hbdd : Bornology.IsBounded (push a '' S) := by
    obtain ⟨i, hi⟩ := hdisk (‖a‖ + 1)
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1
      (H.cpt (Ray.endTime (around U z) γ i)).1.isClosed.isOpen_compl a
      (fun h => ha (H.sub hz (hA i) h))
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := max 1 δ⁻¹)).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff, push, norm_inv]
    have hmin : min 1 δ ≤ ‖v - a‖ := by
      by_cases h1 : ‖v - a‖ < 1
      · refine (min_le_right _ _).trans (not_lt.1 fun h2 => ?_)
        have h3 : ‖v‖ ≤ ‖a‖ + 1 := by
          have := norm_le_insert' v a
          linarith
        exact hδU (by rwa [mem_ball, dist_eq_norm]) (hi v hv h3)
      · exact (min_le_left _ _).trans (not_lt.1 h1)
    refine (inv_anti₀ (lt_min one_pos hδ) hmin).trans ?_
    rcases le_total 1 δ with h1 | h1
    · rw [min_eq_left h1, inv_one]; exact le_max_left _ _
    · rw [min_eq_right h1]; exact le_max_right _ _
  refine ⟨closure (push a '' S), hbdd.isCompact_closure, fun y hy => ?_, fun n v hv => ?_⟩
  · by_cases h0 : y = 0
    · exact Or.inl h0
    refine Or.inr ?_
    obtain ⟨i, hi⟩ := hdisk (‖P6b.back a y‖ + 1)
    have hc : ContinuousAt (P6b.back a) y := continuousAt_const.add (continuousAt_inv₀ h0)
    have h1 : P6b.back a y ∈ closure (fr U z γ (Ray.endTime (around U z) γ i)) := by
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      have h2 : N ∩ ball (P6b.back a y) 1 ∈ 𝓝 (P6b.back a y) := inter_mem hN (ball_mem_nhds _ one_pos)
      obtain ⟨_, h3, v, hv, rfl⟩ := mem_closure_iff_nhds.1 hy _ (hc h2)
      have e : P6b.back a (P6b.push a v) = v := by
        rw [P6b.back, P6b.push, inv_inv]; ring
      rw [mem_preimage, e] at h3
      refine ⟨v, h3.1, hi v hv ?_⟩
      have h4 := h3.2
      rw [mem_ball, dist_eq_norm] at h4
      have := norm_le_insert' v (P6b.back a y)
      linarith
    rw [(H.cpt _).1.isClosed.closure_eq] at h1
    exact H.sub hz (hA i) h1
  · have hvS : v ∈ S := mem_iUnion.2 ⟨n, hv⟩
    exact ⟨hne v hvS, subset_closure (mem_image_of_mem _ hvS)⟩

/-- **The marks of a line which does not escape agree in the two samples.** -/
theorem nonEscaping {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ}
    {P : Measure Ω} {z w : ℕ → ℂ} {A B : TreeSample U Ω} (d : P6cPair a P m θ z w A B)
    (hM : boundedAtPunctures U m) :
    ∀ᵐ x ∂P, ∀ i, ¬Esc U a (A.additional w x) i →
      (A.bankIndex w x - B.bankIndex w x) i = 0 := by
  have hsA := d.l.2.2.2
  have hsB := d.r.2.2.2
  have hu : U ≠ ⊤ := d.dom.mean.2.1
  have hl : HasLawOn P A.field (gffLaw U m) := by
    have := hsA.2.2.2.1
    rwa [show (Background.proper U m).law = gffLaw U m from ite_eq_right hu] at this
  have hi : ∀ i, ∀ᵐ x ∂P, A.additional w x = B.additional w x →
      ¬Esc U a (A.additional w x) i → (A.bankIndex w x - B.bankIndex w x) i = 0 := by
    intro i
    obtain ⟨g, hgA, hgB⟩ := N35_1.reader351 hsA.1 hsA.2.1 hu (hsA.2.2.2.2 i) (hsB.2.2.2.2 i)
    have hs : ordinarySample P (.proper U m) 2 (w i) θ A.field (fun x => A.extra x i) :=
      ⟨hsA.2.1, hsA.2.2.2.1, hsA.2.2.2.2 i⟩
    filter_upwards [hgA, hgB, ae_tr d.dom.mean hl (hsA.2.2.2.2 i),
      lines P U m θ A.field d.dom.mean hM (w i) _ hs] with x hA hB H hline heq hout
    have heqi : Ray.geometry U (w i) (A.extra x i) = Ray.geometry U (w i) (B.extra x i) :=
      congrFun heq i
    have hdiv : divergent U (Ray.geometry U (w i) (A.extra x i)) := by
      refine hline.resolve_right fun hgo => hout ?_
      exact compact_of_goes H (hsA.2.2.2.2 i).1 d.dom.centre hgo.1
    have h1 := congrFun (hA hdiv) 0
    have h2 := congrFun (hB (heqi ▸ hdiv)) 0
    have h3 : g (Ray.geometry U (w i) (A.extra x i)) 0 =
        g (Ray.geometry U (w i) (B.extra x i)) 0 := by rw [heqi]
    rw [Pi.sub_apply, sub_eq_zero]
    exact h1.trans (h3.trans h2.symm)
  filter_upwards [ae_all_iff.2 hi, d.extra] with x hx heq i using hx i heq

end IGBlueprint.Lib.P6c
