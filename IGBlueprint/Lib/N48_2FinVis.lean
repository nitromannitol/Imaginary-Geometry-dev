import IGBlueprint.Lib.N48_2FinMks

/-!
# Node 48.2: the visits of the reversed curve and the list of labels

`pair_dense`: the reversed curve has dense visits of each injective dense list. `exists_labels`: the labels of the marks in the disk are such a list.
`Env.exists_mark`: one mark is visited before one target with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N43_1Fin (Conf Enum exists_enum_dense)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ Fill pair_run to_pair)

local notation "I" => unitInterval

variable {K : ℝ} {G : HGraph}

/-- An enumeration without repetition of a dense countable subset of the half-plane. -/
theorem enum_inj {A : Set ℂ} (h1 : A ⊆ H) (h2 : H ⊆ closure A) (hc : A.Countable) : ∃ z : SeedList, inHalf z ∧ range z = A := by
  have hi : A.Infinite := fun hf => by
    rw [hf.isClosed.closure_eq] at h2
    refine (infinite_range_of_injective (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) fun a b h => ?_) (hf.subset ?_)
    · simpa using h
    · rintro _ ⟨n, rfl⟩
      refine h2 ?_
      show 0 < (((n : ℂ) + 1) * Complex.I).im
      simp; positivity
  have := hc.to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
  have hr : range (fun n => (e n : ℂ)) = A := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  exact ⟨fun n => e n, ⟨⟨by rw [hr]; exact h1, by rw [hr]; exact h2⟩, Subtype.val_injective.comp e.injective⟩, hr⟩

/-- The list of the inverted points. -/
theorem inHalf_inv {z : SeedList} (hz : inHalf z) : inHalf fun i => -(z i)⁻¹ := by
  refine ⟨⟨?_, fun w hw => mem_closure_iff.2 fun O hO hwO => ?_⟩, fun a b h => hz.2 (inv_injective (neg_injective h))⟩
  · rintro _ ⟨i, rfl⟩; exact inv_H (hz.1.1 (mem_range_self i))
  · have hw' : w ∈ H := hw
    have h1 : -w⁻¹ ∈ H := inv_H hw'
    have h2 : ContinuousAt (fun u : ℂ => -u⁻¹) (-w⁻¹) := (continuousAt_inv₀ (N43_5Fin.ne_zero_of_H h1)).neg
    have h3 : (fun u : ℂ => -u⁻¹) (-w⁻¹) = w := by simp only [inv_neg, inv_inv, neg_neg]
    have h4 : O ∈ 𝓝 ((fun u : ℂ => -u⁻¹) (-w⁻¹)) := by rw [h3]; exact hO.mem_nhds hwO
    obtain ⟨U, hU, hUo, hUw⟩ := mem_nhds_iff.1 (h2 h4)
    obtain ⟨_, h5, ⟨i, rfl⟩⟩ := mem_closure_iff.1 (hz.1.2 h1) U hUo hUw
    exact ⟨_, hU h5, ⟨i, rfl⟩⟩

/-- **The visits of the reversed curve.** -/
theorem rev_visits {g : HField} (hs : N36_2Fin.Shape (G (reverseSigned K g))) {z : SeedList} (hz : inHalf z)
    (hd : (G (reverseSigned K g)).denseVisits fun i => -(z i)⁻¹) : (pairG K G g).denseVisits z := by
  obtain ⟨e, he⟩ := pair_run hs
  set A := G (reverseSigned K g)
  set c := pairG K G g
  set y : ℕ → ℂ := fun i => -(z i)⁻¹ with hy
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have hx : ∀ i, exchange (pt (z i)) = pt (y i) := fun i => exch_pt (N43_5Fin.ne_zero_of_H (hzH i))
  let s : ℕ → I := fun i => ⟨A.firstTime {pt (y i)}, N44_1Fin.Cod.visit_mem A _⟩
  let t : ℕ → I := fun i => e (unitInterval.symm (s i))
  have h1 : ∀ i, c.run (t i) = pt (z i) := fun i => by
    have h2 : (1 : ℝ) - ((unitInterval.symm (s i) : I) : ℝ) = A.firstTime {pt (y i)} := sub_sub_cancel _ _
    rw [he, h2, N44_1Fin.Cod.visit_run hd i, ← hx, exch_exch]
  have h2 : ∀ i (u : I), c.run u = pt (z i) → u = t i := fun i u hu => by
    have h3 := he (e.symm u)
    rw [e.apply_symm_apply, hu] at h3
    have h4 : A.run (1 - (e.symm u : I)) = pt (y i) := by rw [← hx, h3, exch_exch]
    have h5 := N44_1Fin.Cod.visit_only hd (unitInterval.symm (e.symm u)).2 h4
    have h6 : unitInterval.symm (e.symm u) = s i := Subtype.ext h5
    show u = e (unitInterval.symm (s i))
    rw [← h6, unitInterval.symm_symm, e.apply_symm_apply]
  have h3 : ∀ i, c.firstTime {pt (z i)} = t i := fun i => by
    obtain ⟨u, hu, hu2⟩ := N2_9.exists_first (isClosed_singleton (x := pt (z i))) c ⟨t i, by rw [← N17_2Chart.run_coe]; exact h1 i⟩
    rw [← hu, h2 i u (by rw [N17_2Chart.run_coe]; exact hu2)]
  refine ⟨fun i => ⟨t i, ⟨(t i).2, h1 i⟩, fun u hu => congrArg Subtype.val (h2 i ⟨u, hu.1⟩ hu.2)⟩, ?_⟩
  have d1 : DenseRange s := by
    refine Subtype.dense_iff.2 ?_
    rw [← range_comp]; exact hd.2
  have d2 : DenseRange t := (e.surjective.comp unitInterval.symm_involutive.surjective).denseRange.comp d1 (e.continuous.comp unitInterval.continuous_symm)
  have d3 := Subtype.dense_iff.1 d2
  rw [← range_comp] at d3
  rw [show (fun i => c.firstTime {pt (z i)}) = Subtype.val ∘ t from funext h3]
  exact d3

/-- **The reversed curve has dense visits.** -/
theorem pair_dense (hK : narrow K) (hG : Fill K G) {z : SeedList} (hz : inHalf z) : ∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z := by
  filter_upwards [to_pair hK hG.shape, to_pair hK (hG.dense _ (inHalf_inv hz))] with g h1 h2 using rev_visits h1 hz h2

/-- **The labels of the marks in the disk.** -/
theorem exists_labels {l : Lens} (hv : l.valid) (hi : InjOn l.project H) {c : ℂ} (hx : Extended (l.chartAt c) half (N36_2Fin.vis l c)) {q : ℕ → ℂ}
    (hq : DenseRange q) (hdy : dy ⊆ range q) : ∃ zs, inHalf zs ∧ Labs l c zs ∧ ∀ j, ∃ m, q m ∈ points (l.window c) ∧ zs j = lb l c (q m) := by
  obtain ⟨V, eV, C⟩ := iv_conf hv hi c
  set J := invFunOn (Iv l c) (points hWin) with hJ
  have hq' : denseList ⊤ q := ⟨subset_univ _, fun x _ => hq x⟩
  have hI : Complex.I ∈ points hWin := by show 0 < Complex.I.im; simp
  obtain ⟨e, he⟩ := exists_enum_dense hq' (le_top : V ≤ ⊤) ⟨_, C.bij.mapsTo hI⟩
  have h1 := C.pull_dense hq' le_top he
  obtain ⟨zs, hz, hr⟩ := enum_inj h1.1 h1.2 (countable_range _)
  refine ⟨zs, hz, fun u hu huw => ?_, fun j => ?_⟩
  · obtain ⟨a, rfl⟩ := hdy hu
    rw [← eV] at huw
    obtain ⟨n, rfl⟩ := he.surj a huw
    have h2 : J (q (e n)) ∈ range zs := by rw [hr]; exact ⟨n, rfl⟩
    obtain ⟨j, hj⟩ := h2
    exact ⟨j, hz.1.1 (mem_range_self j), by rw [hj]; exact C.inv.2 huw⟩
  · have h2 : zs j ∈ range zs := mem_range_self j
    rw [hr] at h2
    obtain ⟨n, hn⟩ := h2
    have h3 : q (e n) ∈ points (l.window c) := by rw [← eV]; exact he.mem n
    obtain ⟨h4, h5⟩ := lb_spec hx h3
    rw [iv_at hv c h4] at h5
    refine ⟨e n, h3, hn.symm.trans ?_⟩
    exact (congrArg J (OnePoint.coe_injective h5)).symm.trans (C.inv.1 h4)

variable {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

namespace Env
variable (E : Env K G F q L R)
include E

/-- The target is in the disk of the mark. -/
theorem tgt_ae (b i : ℕ) : ∀ᵐ h ∂plaw (sd (dual K)), h ∈ act (dual K) (q b) q i → h ∈ EE K b q L R i b := by
  filter_upwards [(E.base b).geo] with h h1 h2
  exact ⟨h2, (N34_5Fin.mark_lens (E.base b).sites h1 h2).2⟩

/-- **One mark is visited before one target with positive probability.** -/
theorem exists_mark (hdy : dy ⊆ range q) : ∃ b i, ¬ ∀ᵐ h ∂plaw (sd (dual K)), h ∉ act (dual K) (q b) q i := by
  have d0 : (0 : ℂ) ∈ dyadicSeeds ⊤ := N32_2Fin.zero_mem_dy
  have d1 : (1 : ℂ) ∈ dyadicSeeds ⊤ := ⟨trivial, 0, 1, 0, by simp⟩
  have := E.prob
  obtain ⟨i₀, hi₀⟩ := hdy d0
  obtain ⟨i₁, hi₁⟩ := hdy d1
  by_contra hc
  push Not at hc
  obtain ⟨h, h5, h6, -, h7⟩ := ((hc i₁ i₀).and ((hc i₀ i₁).and (N32_3Fin.good_ctr E.flow E.ver 0))).exists
  have h8 : (ctr (dual K) h).through 0 = (ctr (dual K) h).through 1 := by
    unfold act tm at h5 h6
    rw [hi₀, hi₁] at h5 h6
    exact le_antisymm (not_lt.1 h6) (not_lt.1 h5)
  have h9 := h7.thru.val 0 (mem_insert _ _)
  rw [h8, h7.thru.val 1 (Or.inr d1)] at h9
  exact one_ne_zero h9

end Env
end IGBlueprint.Lib.N48_2Fin
