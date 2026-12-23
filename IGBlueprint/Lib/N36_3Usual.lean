import IGBlueprint.S36CLEData
import IGBlueprint.Lib.N36_3CutRoot
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N7_4PassChart
import IGBlueprint.Lib.N36_3CutDefs
import IGBlueprint.Lib.N36_3Early

/-!
# Node 36.3: the usual tree (force at the opening) from the tree with distinct accesses

The assembly at the stopping times `cutTime n` of the branch of probe 0, from `cut_transport`
(read with the SAME fixed probes, so only the marginal law of the transported field is used),
`early_small` and `late_eventually`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

variable (K : ℝ) (z : SeedList)

/-- A continuous map of the closed half plane changes diameters in the disk uniformly. -/
theorem diam_transport (φ : Sph → Sph) (hφ : ContinuousOn φ (closure half))
    (hm : MapsTo φ (closure half) (closure half)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ A : Set Sph, A ⊆ closure half → δ ≤ Metric.diam (toDisk '' (φ '' A)) →
      η ≤ Metric.diam (toDisk '' A) := by
  have hcm : MapsTo N7_4.cayley (Metric.closedBall (0 : ℂ) 1) (closure half) :=
    fun _ hw => N7_4.cayley_mapsTo_closure hw
  have hg : ContinuousOn (fun w => toDisk (φ (N7_4.cayley w))) (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_toDisk.comp (hφ.comp N7_4.continuousOn_cayley hcm) (hm.comp hcm)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hg) (δ/2) (half_pos hδ)
  refine ⟨η, hη, fun A hA hlarge => ?_⟩
  by_contra hsmall
  push Not at hsmall
  have hle : Metric.diam (toDisk '' (φ '' A)) ≤ δ/2 := by
    refine Metric.diam_le_of_forall_dist_le (half_pos hδ).le ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hball : toDisk '' A ⊆ Metric.closedBall (0 : ℂ) 1 :=
      image_subset_iff.2 fun _ hx => toDisk_mem (hA hx)
    have h1 := hu (toDisk p) (toDisk_mem (hA hp)) (toDisk q) (toDisk_mem (hA hq))
      ((Metric.dist_le_diam_of_mem (isBounded_toDisk hA) (mem_image_of_mem _ hp)
        (mem_image_of_mem _ hq)).trans_lt hsmall)
    rw [cayley_toDisk (hA hp), cayley_toDisk (hA hq)] at h1
    exact h1.le
  linarith

/-- The bare branches are generated (as `branches_good` of the root, on the exchanged chart). -/
theorem bare_branches (h35 : type_of% @IGBlueprint.n35_3) (hK : 4 < K) (hz : inHalf z) :
    ∀ᵐ h ∂Word.bare.field K, ∀ q, (radialTarget K .bare (z q) h).life = ⊤ ∧
      (radialTarget K .bare (z q) h).valid := by
  have h1 := h35 K .bare hK (bare_branching K hK) _ _ _ _ N7_4.stripChart_exchange
  refine ae_all_iff.2 fun q => ?_
  have hq : z q ∈ H := hz.1.1 (mem_range_self q)
  have h2 := (h1.2.1 (z q) hq).1.2.2.2.2.2
  filter_upwards [h2] with h h3
  exact ⟨h3.1, h3.2.1⟩

/-- The usual tree is complete and small when the bare tree is, given agreement of probes. -/
theorem usual_of_bare_of_pairs (h35 : type_of% @IGBlueprint.n35_3) (hK : narrow K)
    (hpair : ∀ z : SeedList, inHalf z → ∀ᵐ h ∂(cleWord K).field K, ∀ p q, z p ≠ z q →
      IGBlueprint.Lib.N36_3.PairAgree K (cleWord K) 2 h (z p) (z q))
    (hbare : ∀ z : SeedList, inHalf z → ∀ᵐ h ∂Word.bare.field K,
      Completed K .bare 1 z h ∧ Small K .bare 1 z h)
    (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K, Completed K (cleWord K) 2 z h ∧ Small K (cleWord K) 2 z h := by
  choose T hTm hTlaw hT using fun n => cut_transport K z h35 hK hz n
  have hb : ∀ᵐ h ∂(cleWord K).field K, ∀ n, Completed K .bare 1 z (T n h) ∧
      Small K .bare 1 z (T n h) ∧ ∀ q, (radialTarget K .bare (z q) (T n h)).life = ⊤ ∧
        (radialTarget K .bare (z q) (T n h)).valid := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := (hbare z hz).and (bare_branches K z h35 hK.1 hz)
    rw [← hTlaw n] at h1
    filter_upwards [ae_of_ae_map (hTm n) h1] with h h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩
  have hE : ∀ᵐ h ∂(cleWord K).field K, ∀ m : ℕ, ∃ n,
      {l ∈ loopsAt K (cleWord K) 2 z h | 1/(m+1) ≤ Metric.diam (toDisk '' l.trace) ∧
        ∀ a, occursAt K (cleWord K) 2 z h a → completesAt K (cleWord K) 2 z h a l →
          ¬Late K z h n a}.Finite :=
    ae_all_iff.2 fun m => early_small h35 K z hK hz (hpair z hz) _ (by positivity)
  filter_upwards [hb, hE, ae_all_iff.2 hT, late_eventually h35 K z hK hz] with h hb hE hT hL
  refine ⟨fun a ha => ?_, fun δ hδ => ?_⟩
  · obtain ⟨n, hn⟩ := hL a ha
    obtain ⟨φ, -, -, h1⟩ := hT n
    obtain ⟨b, hbo, h2⟩ := h1 a ha hn
    obtain ⟨l, hl⟩ := (hb n).1 b hbo
    exact ⟨_, h2 l hl⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    obtain ⟨n, hfin⟩ := hE m
    obtain ⟨φ, hφ, hmap, h1⟩ := hT n
    obtain ⟨η, hη, hd⟩ := diam_transport φ hφ hmap (1/(m+1)) (by positivity)
    refine (hfin.union (((hb n).2.1 η hη).image fun l : Curve => l.map φ)).subset ?_
    rintro l ⟨hl, hlarge⟩
    have hlarge' := hm.le.trans hlarge
    by_cases hlate : ∃ a, occursAt K (cleWord K) 2 z h a ∧
        completesAt K (cleWord K) 2 z h a l ∧ Late K z h n a
    · obtain ⟨a, ha, hc, hn⟩ := hlate
      obtain ⟨b, hbo, h2⟩ := h1 a ha hn
      obtain ⟨l', hl'⟩ := (hb n).1 b hbo
      have e : l = l'.map φ := completion_unique K (cleWord K) 2 z h a _ _ hc (h2 l' hl')
      have hl'm : l' ∈ loopsAt K .bare 1 z (T n h) := ⟨b, hbo, hl'⟩
      have htr : l'.trace ⊆ closure half :=
        loop_in_half K .bare 1 z (T n h) hz (hb n).2.2 l' hl'm
      have hrun : MapsTo l'.run unitInterval (closure half) := fun t ht => htr ⟨t, ht, rfl⟩
      have himg : (l'.map φ).trace = φ '' l'.trace := by
        show (Curve.ofFun (φ ∘ l'.run)).trace = _
        rw [N5_2.trace_ofFun (hφ.comp (N1_2.continuousOn_run l') hrun), image_comp]
        rfl
      rw [e, himg] at hlarge'
      exact Or.inr ⟨l', ⟨hl'm, hd _ htr hlarge'⟩, e.symm⟩
    · exact Or.inl ⟨hl, hlarge', fun a ha hc hn => hlate ⟨a, ha, hc, hn⟩⟩

end IGBlueprint.Lib.N36_3
