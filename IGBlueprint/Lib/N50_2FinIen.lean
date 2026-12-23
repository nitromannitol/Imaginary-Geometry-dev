import IGBlueprint.Lib.N50_2FinIlw
import IGBlueprint.Lib.N50_2FinLkd

/-!
# Node 50.2, `InnStep`: the rays at the two labels

`ien_env`: a list of marks with the two labels and the dyadic points, and measurable rays which are at the two labels the given rays. The mark `i` is the
second label `u`, the mark `m` the first label `z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw swp law_swp measurable_swp)
open IGBlueprint.Lib.N48_1Fin (geo4 dual_wide)
open IGBlueprint.Lib.N48_2Fin (Env)

/-- The dyadic points and two more points in one list. -/
theorem ien_list (u z : ℂ) : ∃ (q : ℕ → ℂ) (i m : ℕ), Sites q z ∧ q i = u ∧ q m = z ∧ Mxd q i m := by
  set S : Set ℂ := insert u (insert z (dyadicSeeds ⊤)) with hS
  have hd : dyadicSeeds ⊤ ⊆ S := fun x hx => Or.inr (Or.inr hx)
  have hc : S.Countable := (N31_2Fin.dy_countable.insert z).insert u
  have hi : S.Infinite := by
    obtain ⟨q₀, hq₀, hr₀⟩ := N31_7Fin.exists_enum_inj
    refine Set.Infinite.mono hd ?_
    show (N31_2Fin.dy).Infinite
    rw [← hr₀]; exact infinite_range_of_injective hq₀
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
  have hr : range (fun n => (e n : ℂ)) = S := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  have hmem : ∀ x ∈ S, ∃ m, (e m : ℂ) = x := fun x hx => by rw [← hr] at hx; exact hx
  obtain ⟨i, hi⟩ := hmem u (Or.inl rfl)
  obtain ⟨m, hm⟩ := hmem z (Or.inr (Or.inl rfl))
  refine ⟨fun n => e n, i, m, ⟨⟨?_, Subtype.val_injective.comp e.injective⟩, by rw [hr]; exact hd, ⟨m, hm⟩⟩, hi, hm, fun a => ?_⟩
  · show Dense (range fun n => (e n : ℂ))
    rw [hr]; exact N32_1Fin.dense_dy.mono hd
  · show (e a : ℂ) ∈ _ ∨ (e a : ℂ) = e i ∨ (e a : ℂ) = e m
    rw [hi, hm]
    rcases (e a).2 with h | h | h
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]

/-- A sample of a ray, changed on a null set. -/
theorem ien_smp {k : ℝ} {z : ℂ} {θ : ℝ} {L L' : PlaneField → Ray} (h : Smp k z θ L) (e : L =ᵐ[plaw (sd k)] L') : Smp k z θ L' := by
  obtain ⟨h1, h2, hz, h3, h4⟩ := h
  obtain ⟨E, a1, a2⟩ := (ite_eq_left rfl ▸ h4 : ∃ E : PlaneField → PlaneRay, _)
  refine ⟨h1, h2, hz, h3.congr e, ?_⟩
  refine (ite_eq_left (show (Background.plane (period k)).U = ⊤ from rfl)).symm ▸ (⟨E, a1, ?_⟩ : ∃ E : PlaneField → PlaneRay, _)
  filter_upwards [a2, e] with x ⟨i, b1, b2⟩ b3
  exact ⟨i, b1, b3 ▸ b2⟩

/-- Measurable rays. -/
theorem ien_two {k : ℝ} {z : ℂ} {L R : PlaneField → Ray} (T : Two k z L R) :
    ∃ L' R', Measurable L' ∧ Measurable R' ∧ L =ᵐ[plaw (sd k)] L' ∧ R =ᵐ[plaw (sd k)] R' ∧ Two k z L' R' := by
  have h1 : AEMeasurable L (plaw (sd k)) := T.1.2.2.2.1
  have h2 : AEMeasurable R (plaw (sd k)) := T.2.2.2.2.1
  exact ⟨_, _, h1.measurable_mk, h2.measurable_mk, h1.ae_eq_mk, h2.ae_eq_mk, ien_smp T.1 h1.ae_eq_mk, ien_smp T.2 h2.ae_eq_mk⟩

variable {K : ℝ}

/-- The rays from a list with their properties. -/
theorem ien_base (I : Inp) (hK : narrow K) {q : ℕ → ℂ} {z : ℂ} (hq : Sites q z) {L R : ℕ → PlaneField → Ray} (hL : ∀ i, Measurable (L i))
    (hR : ∀ i, Measurable (R i)) (T : ∀ i, Two (dual K) (q i) (L i) (R i)) : ∃ F, Env K (plainFill K) F q L R := by
  have hk := flw hK.1
  have h2 := dual_wide hK
  have hP := isProb_plaw (good hk)
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  have r3 := fun i => N32_3Fin.n32_3 (dual K) (plaw (sd (dual K))) (q i) id (L i) (R i) hk hP (T i).1 (T i).2
  have r5 := fun i => I.h344 (dual K) (plaw (sd (dual K))) (q i) id (L i) (R i) h2 hk.2 hP (T i).1 (T i).2
  refine ⟨F, hK, N48_3Fin.fill_dev hK.1 I.h362, hF, I.h344, fun b => ⟨hk, ⟨hq.dense, hq.dy, mem_range_self b⟩, fun i => ⟨hL i, (T i).1⟩, fun i => ⟨hR i, (T i).2⟩, ?_,
    fun i => (r5 i).2, fun i => (r3 i).1, fun i => (r3 i).2.1, fun i => (r3 i).2.2.2.2⟩⟩
  exact geo4 I.h344 hk h2 (u := q b) ⟨hq.dense, hq.dy, mem_range_self b⟩ T

/-- **The list and the rays.** -/
theorem ien_env (I : Inp) (hK : narrow K) {z u : ℂ} (hzu : z ≠ u) {L R L₁ R₁ : PlaneField → Ray} (T : Two (dual K) z L R) (T₁ : Two (dual K) u L₁ R₁) :
    ∃ (F : WPField (sd (dual K)).r → PlaneRay) (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (i m : ℕ), Env K (plainFill K) F q L' R' ∧ Mxd q i m ∧
      q i = u ∧ q m = z ∧ L =ᵐ[plaw (sd (dual K))] L' m ∧ R =ᵐ[plaw (sd (dual K))] R' m ∧ L₁ =ᵐ[plaw (sd (dual K))] L' i ∧
      R₁ =ᵐ[plaw (sd (dual K))] R' i := by
  have hk := flw hK.1
  obtain ⟨q, i, m, hq, hi, hm, hM⟩ := ien_list u z
  have him : m ≠ i := fun e => hzu (by rw [← hi, ← hm, e])
  obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := ien_two T
  obtain ⟨A₁, B₁, b1, b2, b3, b4, b5⟩ := ien_two T₁
  choose A₀ B₀ h₀ using fun j => N36_2Fin.exists_two hk (q j)
  choose A' B' c1 c2 _ _ c5 using fun j => ien_two (h₀ j)
  let L' : ℕ → PlaneField → Ray := fun j => if j = m then A else if j = i then A₁ else A' j
  let R' : ℕ → PlaneField → Ray := fun j => if j = m then B else if j = i then B₁ else B' j
  have hT : ∀ j, Measurable (L' j) ∧ Measurable (R' j) ∧ Two (dual K) (q j) (L' j) (R' j) := fun j => by
    by_cases h1 : j = m
    · subst h1; simp only [L', R', ite_true, hm]; exact ⟨a1, a2, a5⟩
    · by_cases h2 : j = i
      · subst h2; simp only [L', R', h1, ite_false, ite_true, hi]; exact ⟨b1, b2, b5⟩
      · simp only [L', R', h1, h2, ite_false]; exact ⟨c1 j, c2 j, c5 j⟩
  obtain ⟨F, E⟩ := ien_base I hK hq (fun j => (hT j).1) (fun j => (hT j).2.1) fun j => (hT j).2.2
  refine ⟨F, q, L', R', i, m, E, hM, hi, hm, ?_, ?_, ?_, ?_⟩
  · simpa only [L', ite_true] using a3
  · simpa only [R', ite_true] using a4
  · simpa only [L', him.symm, ite_false, ite_true] using b3
  · simpa only [R', him.symm, ite_false, ite_true] using b4

end IGBlueprint.Lib.N50_2Fin
