import IGBlueprint.Lib.N78_MuaMob
import IGBlueprint.Lib.N27_4FinExists

/-!
# Node 78.1, `terminal_limit`: the limit of a mean at a removable break

`rem_lim`: a bounded harmonic function has the limit `c` at a real point beside which its boundary values are `c`, whatever is prescribed at the point.
`pull_ext`: the mean of a word after a Moebius map of the half plane, with twice the turn of the map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mxm

open IGBlueprint IGBlueprint.Lib.N78_Mua
open InteractingSLE (IsBoundedHarmonicExtension IsPiecewiseConstantBoundaryData)

/-- **The limit at a removable break.** -/
theorem rem_lim {h : ℝ → ℝ} {S : Finset ℝ} {u : ℂ → ℝ} (hu : IsBoundedHarmonicExtension h (S : Set ℝ) u) (hs : ∀ t ∉ S, ∀ᶠ z in 𝓝 t, h z = h t)
    {x c : ℝ} (hx : ∀ᶠ t in 𝓝[≠] x, h t = c) : Tendsto u (𝓝[H] (x : ℂ)) (𝓝 c) := by
  classical
  set h' : ℝ → ℝ := fun t => if t = x then c else h t with hh'
  have e : ∀ t, t ≠ x → h' t = h t := fun t ht => ite_eq_right ht
  have ex : h' x = c := ite_eq_left rfl
  have hp : IsPiecewiseConstantBoundaryData h' (S.erase x) := by
    intro t ht
    by_cases htx : t = x
    · subst htx
      rw [ex]
      filter_upwards [eventually_nhdsWithin_iff.1 hx] with z hz
      by_cases h1 : z = t
      · rw [h1, ex]
      · rw [e z h1, hz h1]
    · have h1 : t ∉ S := fun h1 => ht (by exact_mod_cast Finset.mem_erase.2 ⟨htx, h1⟩)
      rw [e t htx]
      filter_upwards [hs t h1, isOpen_ne.mem_nhds htx] with z h2 h3
      rw [e z h3, h2]
  obtain ⟨u', hu', -⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hp
  have hT : ((insert x S : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
  have a1 : IsBoundedHarmonicExtension h' ((insert x S : Finset ℝ) : Set ℝ) u := ⟨hu.1, hu.2.1, fun t ht => by
    simp only [Finset.coe_insert, mem_insert_iff, not_or] at ht
    rw [e t ht.1]; exact hu.2.2 t ht.2⟩
  have a2 : IsBoundedHarmonicExtension h' ((insert x S : Finset ℝ) : Set ℝ) u' := ⟨hu'.1, hu'.2.1, fun t ht => by
    simp only [Finset.coe_insert, mem_insert_iff, not_or] at ht
    exact hu'.2.2 t fun h1 => ht.2 (Finset.mem_of_mem_erase (by exact_mod_cast h1))⟩
  have h3 := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hT a1 a2
  have h4 := hu'.2.2 x (by simp)
  rw [ex] at h4
  exact h4.congr' (eventually_nhdsWithin_of_forall fun z hz => h3 hz)

/-- The boundary values after the Moebius map. -/
def pullH (k : ℝ) (w : Word) (β t : ℝ) : ℝ := w.heights k (1 * t / (β * t + 1)) + chi k * (QAbs.τ (1 * t / (β * t + 1)) - QAbs.τ t)

theorem tau_near {y : ℝ} (hy : y ≠ 0) : ∀ᶠ u in 𝓝 y, QAbs.τ u = QAbs.τ y := by
  rcases lt_or_gt_of_ne hy with h | h
  · filter_upwards [Iio_mem_nhds h] with u hu
    unfold QAbs.τ; rw [ite_eq_right (not_lt.2 (le_of_lt hu)), ite_eq_right (not_lt.2 h.le)]
  · filter_upwards [Ioi_mem_nhds h] with u hu
    unfold QAbs.τ; rw [ite_eq_left (show 0 < u from hu), ite_eq_left h]

/-- **The mean after a Moebius map.** -/
theorem pull_ext (k : ℝ) (w : Word) (β : ℝ) : ∃ S : Finset ℝ,
    IsBoundedHarmonicExtension (pullH k w β) (S : Set ℝ) (fun z => w.mean k (mob 1 β z) + 2 * chi k * dag β z) ∧
      ∀ t ∉ S, ∀ᶠ z in 𝓝 t, pullH k w β z = pullH k w β t := by
  set S : Set ℝ := {0} ∪ {x | β * x + 1 = 0} ∪ {x | β * x + 1 ≠ 0 ∧ 1 * x / (β * x + 1) ∈ w.marks} with hS
  have fin1 : {x : ℝ | β * x + 1 = 0}.Finite := Set.Subsingleton.finite fun a ha b hb => by
    have ha : β * a + 1 = 0 := ha
    have hb : β * b + 1 = 0 := hb
    have hβ : β ≠ 0 := by rintro rfl; simp at ha
    exact mul_left_cancel₀ hβ (by linarith)
  have fin2 : {x : ℝ | β * x + 1 ≠ 0 ∧ 1 * x / (β * x + 1) ∈ w.marks}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x => 1 * x / (β * x + 1)) ((N7_1H.finite_marks w).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro a ha b hb hab
      have h1 := (div_eq_div_iff ha.1 hb.1).1 hab
      linear_combination h1
  have hSf : S.Finite := ((finite_singleton _).union fin1).union fin2
  have off : ∀ x ∉ S, β * x + 1 ≠ 0 ∧ x ≠ 0 ∧ 1 * x / (β * x + 1) ∉ w.marks ∧ 1 * x / (β * x + 1) ≠ 0 := fun x hx => by
    simp only [hS, mem_union, mem_singleton_iff, mem_ofPred_eq, not_or, not_and] at hx
    obtain ⟨⟨h0, h1⟩, h3⟩ := hx
    exact ⟨h1, h0, h3 h1, div_ne_zero (mul_ne_zero one_ne_zero h0) h1⟩
  refine ⟨hSf.toFinset, ?_, fun t ht => ?_⟩
  · rw [hSf.coe_toFinset]
    obtain ⟨hh, ⟨C, hC⟩, hl⟩ := N37_3.mean_spec k w
    refine ⟨fun z hz => ?_, ⟨C + |2 * chi k| * π, fun z hz => ?_⟩, fun x hx => ?_⟩
    · have a1 : Harmonic H (w.mean k ∘ mob 1 β) :=
        N43_5Fin.harmonic_comp hh QuantumZipper.isOpen_H (fun z hz => (mob_diff (den_ne hz)).differentiableAt.differentiableWithinAt)
          fun z hz => mob_mem one_pos hz
      exact (a1 z hz).add ((dag_harm z hz).const_smul (c := 2 * chi k))
    · refine (abs_add_le _ _).trans (add_le_add (hC _ (mob_mem one_pos hz)) ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (dag_bound z) (abs_nonneg _)
    · obtain ⟨b1, b0, b2, -⟩ := off x hx
      have c1 := (hl _ b2).comp (mob_tendsto one_pos b1)
      have c2 := (dag_lim one_pos b0 b1).const_mul (2 * chi k)
      refine (c1.add c2).trans_eq ?_
      unfold pullH
      congr 1; ring
  · obtain ⟨b1, b0, b2, b3⟩ := off t fun h => ht (hSf.mem_toFinset.2 h)
    have hc : ContinuousAt (fun x : ℝ => 1 * x / (β * x + 1)) t := ContinuousAt.div (by fun_prop) (by fun_prop) b1
    filter_upwards [hc.eventually (N42_1Fin.heights_near k w b2), tau_near b0, hc.eventually (tau_near b3)] with z h1 h2 h3
    unfold pullH
    rw [h1, h2, h3]

end IGBlueprint.Lib.N78_Mxm
