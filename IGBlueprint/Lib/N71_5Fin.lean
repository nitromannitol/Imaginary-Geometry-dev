import IGBlueprint.Lib.N71_5FinDefs
import IGBlueprint.Lib.N44_3FinAsm
import IGBlueprint.Lib.N44_3FinJor
import IGBlueprint.Lib.N44_3FinBnd
import IGBlueprint.Lib.N43_4Fin
import IGBlueprint.Lib.N27_6Fin
import IGBlueprint.Lib.N36_2FinWid

/-!
# Node 71.5: unweighted order and disjoint stops at eight

The ends of the arms of one colour from a dense list are dense in their shore (`Legs.feet`). Arms which meet have the same end. So the
arms cannot meet pairwise. `n71_5_of`: the statement in the wording of the shared main, from the repaired 25.6 alone (through 43.3 and
43.4). `n71_5_of_inputs`: the same with 43.3 and 43.4 as hypotheses. Neither 71.1 nor 44.3 (with its input 44.2) is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N71_5Fin

open IGBlueprint
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N43_3Fin (flip)

/-- A point of the shore `s` is neither in the half-plane nor on the other shore. -/
theorem shore_not {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : p ∉ half ∪ s.opp.physicalRay := by
  obtain ⟨x, hx, rfl⟩ := h
  have hx' : 0 < s.sign * x := hx
  rintro (⟨v, hv, e⟩ | ⟨y, hy, e⟩)
  · have h1 : v = (x : ℂ) := OnePoint.coe_injective e
    have h2 : 0 < v.im := hv
    rw [h1, Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  · have h1 : (y : ℂ) = (x : ℂ) := OnePoint.coe_injective e
    have h2 : y = x := by exact_mod_cast h1
    have h3 : 0 < s.opp.sign * y := hy
    rw [h2] at h3
    cases s <;> simp only [Side.sign, Side.opp] at hx' h3 <;> linarith

theorem meetStep : MeetStep := by
  intro z a L s i j h
  obtain ⟨p, ⟨t, ht, e⟩, ⟨u, hu, e'⟩⟩ := not_disjoint_iff.1 h
  have hr : (a s i).run t = (a s j).run u := e.trans e'.symm
  have T := L.tree s i j t ht u hu hr
  -- a point of an arm is in the half-plane, on the other shore, or the end
  have cases_pt : ∀ (k : ℕ) (r : ℝ), r ∈ unitInterval → (a s k).run r ∈ half ∪ s.opp.physicalRay ∨ r = 1 := by
    intro k r hr
    rcases hr.1.eq_or_lt with h0 | h0
    · left; left
      rw [← h0, show (a s k).run 0 = pt (z k) from L.start s k]
      exact ⟨z k, L.seeds.1.1 ⟨k, rfl⟩, rfl⟩
    · rcases hr.2.eq_or_lt with h1 | h1
      · exact .inr h1
      · exact .inl (L.inside s k ⟨r, ⟨h0, h1⟩, rfl⟩)
  rcases cases_pt i t ht with (h1 | h1) | h1
  · have h2 := congrArg Curve.finish (T.1 h1)
    rwa [N1_1J.part_finish, N1_1J.part_finish] at h2
  · obtain ⟨r, -, v, -, -, h2⟩ := T.2 h1
    have h3 := congrArg Curve.finish h2
    rwa [N1_1J.part_finish, N1_1J.part_finish] at h3
  · rcases cases_pt j u hu with h2 | h2
    · rw [← hr, h1] at h2
      exact absurd h2 (shore_not (L.finish s i))
    · rw [h1, h2] at hr; exact hr

theorem apartStep : ApartStep := by
  intro z a L s
  by_contra hno
  push Not at hno
  have h1 : ∀ i, (a s i).finish = (a s 0).finish := fun i => by
    by_cases h : i = 0
    · rw [h]
    · exact meetStep z a L s i 0 (hno i 0 h)
  have h2 : s.physicalRay ⊆ {(a s 0).finish} := (L.feet s).trans
    (closure_minimal (by rintro _ ⟨i, rfl⟩; exact h1 i) isClosed_singleton)
  have h3 : ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∈ s.physicalRay := fun x hx =>
    ⟨s.sign * x, by show 0 < s.sign * (s.sign * x); cases s <;> simp only [Side.sign] <;> linarith, rfl⟩
  have h4 : realPt (s.sign * 1) = realPt (s.sign * 2) := (h2 (h3 1 one_pos)).trans (h2 (h3 2 two_pos)).symm
  have h5 : ((s.sign * 1 : ℝ) : ℂ) = ((s.sign * 2 : ℝ) : ℂ) := OnePoint.coe_injective h4
  have h6 : s.sign * 1 = s.sign * 2 := by exact_mod_cast h5
  cases s <;> simp only [Side.sign] at h6 <;> linarith

theorem bare_filling : Word.bare.filling 8 :=
  ⟨⟨N1_3.ordered_bare, fun s r _ => by rw [N36_2Fin.bare_cum']; norm_num⟩, fun s r _ => by
    rw [N36_2Fin.bare_cum']; norm_num [crit]⟩

theorem armStep : ArmStep := fun h43 h44 _ hu =>
  N44_3Fin.between ⟨N44_3Fin.bandStep, N44_3Fin.crossStep, N44_3Fin.diskStep⟩ h43 h44 le_rfl bare_filling
    (fun s r _ => (N36_2Fin.bare_cum' s r).ge) hu

theorem shapeStep : ShapeStep := fun h43 h44 z hz => by
  filter_upwards [(N44_1Fin.highFill_spec N44_1Fin.steps h43 h44 le_rfl (N44_3Fin.filling_two bare_filling)).2 z hz] with g h
  exact h.1

theorem countStep : @CountStep := by
  intro Ω _ P _ E h
  by_contra hno
  push Not at hno
  have h1 : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x ∉ E i j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (hno i j hij))] with x hx _ using hx
  have h2 : ∀ᵐ _ ∂P, False := by
    filter_upwards [h, h1] with x ⟨i, j, hij, hx⟩ h'
    exact h' i j hij hx
  exact h2.exists.choose_spec

theorem steps : All := ⟨meetStep, apartStep, armStep, shapeStep, countStep⟩

theorem n71_5_of_inputs (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) : Statement := of_steps steps h43 h44

/-- **Node 71.5** in the wording of the shared main, from the repaired 25.6. -/
theorem n71_5_of (h25 : R25.Repaired25_6) : Statement :=
  n71_5_of_inputs (N43_3Fin.n43_3_of h25 N27_6Fin.n27_6) N43_4Fin.n43_4

end IGBlueprint.Lib.N71_5Fin
