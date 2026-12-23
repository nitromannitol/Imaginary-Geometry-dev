import IGBlueprint.Lib.Stm56_8
import IGBlueprint.Lib.N56_8FinDefs
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.ExtMillerWuGr

/-!
# Node 56.8: the assembly

`dim_local`: when the local dimension at every common point of two curves in the half-plane is `d`, the set of these points has dimension
`d`. `assembly`: the five steps give the statement of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

/-- The path of a curve in the plane. -/
def pth (A : Curve) (r : ℝ) : ℂ := value (A.run r)

theorem run_in (A : Curve) (r : ℝ) : A.run r ∈ A.trace := by
  rw [N17_2Window.run_eq]; exact N17_2Chart.rep_mem_trace _ _

theorem pt_val {p : Sph} (h : p ∈ half) : pt (value p) = p := by
  obtain ⟨z, -, rfl⟩ := h; rfl

theorem time_of {A : Curve} {z : ℂ} (hz : z ∈ H) (h : z ∈ A.finiteTrace) : ∃ t ∈ Icc (0 : ℝ) 1, A.run t ∈ half ∧ pth A t = z := by
  obtain ⟨t, ht, e⟩ := (show pt z ∈ A.trace from h)
  exact ⟨t, ht, e ▸ ⟨z, hz, rfl⟩, by unfold pth; rw [e]; rfl⟩

theorem near_half {A : Curve} {t : ℝ} (h : A.run t ∈ half) : {r | A.run r ∈ half} ∈ 𝓝 t :=
  (N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds h)

theorem pth_mem {A : Curve} {r : ℝ} (h : A.run r ∈ half) : pth A r ∈ H ∧ pth A r ∈ A.finiteTrace := by
  constructor
  · obtain ⟨z, hz, e⟩ := h
    show value (A.run r) ∈ H
    rw [← e]; exact hz
  · show pt (value (A.run r)) ∈ A.trace
    rw [pt_val h]; exact run_in A r

/-- **The dimension of the common points**, from the local statement. -/
theorem dim_local {A B : Curve} {d : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, A.run t ∈ half → B.run s ∈ half →
    pth A t = pth B s → Loc d (pth A) (pth B) t s) (hne : (H ∩ A.finiteTrace ∩ B.finiteTrace).Nonempty) :
    dimH (H ∩ A.finiteTrace ∩ B.finiteTrace) = ENNReal.ofReal d := by
  refine le_antisymm ?_ ?_
  · set K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ A.run p.1 ∈ half ∧ B.run p.2 ∈ half ∧ pth A p.1 = pth B p.2}
    have h1 : ∀ p : ℝ × ℝ, ∃ U : Set (ℝ × ℝ), p ∈ K → U ∈ 𝓝 p ∧ ∃ I J : Set ℝ, U = I ×ˢ J ∧
        dimH (pth A '' I ∩ pth B '' J) ≤ ENNReal.ofReal d := fun p => by
      by_cases hp : p ∈ K
      · obtain ⟨I, hI, J, hJ, h2⟩ := (h _ hp.1 _ hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2).1
        exact ⟨I ×ˢ J, fun _ => ⟨prod_mem_nhds hI hJ, I, J, rfl, h2⟩⟩
      · exact ⟨univ, fun h => absurd h hp⟩
    choose U hU using h1
    obtain ⟨C, hCK, hC, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := K) (f := U)
      fun p hp => mem_nhdsWithin_of_mem_nhds (hU p hp).1
    have hsub : H ∩ A.finiteTrace ∩ B.finiteTrace ⊆ ⋃ p ∈ C, (fun q : ℝ × ℝ => pth A q.1) '' (U p ∩ {q | pth A q.1 = pth B q.2}) := by
      rintro z ⟨⟨hz, hzA⟩, hzB⟩
      obtain ⟨t, ht, e1, e2⟩ := time_of hz hzA
      obtain ⟨s, hs, e3, e4⟩ := time_of hz hzB
      have hK : (t, s) ∈ K := ⟨ht, hs, e1, e3, e2.trans e4.symm⟩
      obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (hcov hK)
      exact mem_iUnion₂.2 ⟨p, hp, (t, s), ⟨hq, e2.trans e4.symm⟩, e2⟩
    refine (dimH_mono hsub).trans ?_
    rw [dimH_bUnion hC]
    refine iSup₂_le fun p hp => ?_
    obtain ⟨-, I, J, e, h2⟩ := hU p (hCK hp)
    refine (dimH_mono ?_).trans h2
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    rw [e] at hq
    exact ⟨⟨_, hq.1, rfl⟩, _, hq.2, (show pth A q.1 = pth B q.2 from hq').symm⟩
  · obtain ⟨z, ⟨hz, hzA⟩, hzB⟩ := hne
    obtain ⟨t, ht, e1, e2⟩ := time_of hz hzA
    obtain ⟨s, hs, e3, e4⟩ := time_of hz hzB
    refine ((h t ht s hs e1 e3 (e2.trans e4.symm)).2 _ (near_half e1) _ (near_half e3)).trans (dimH_mono ?_)
    rintro _ ⟨⟨r, hr, rfl⟩, r', hr', e⟩
    exact ⟨⟨(pth_mem hr).1, (pth_mem hr).2⟩, e ▸ (pth_mem hr').2⟩

/-- The last clause for two legal lines. -/
theorem both_ready (hH : HalfStep) (hR : RideStep) (hL : LineStep) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (x y θ φ : ℝ) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (A B : Ω → Curve) (hA : BoundaryLine 2 b x θ P h A)
    (hB : BoundaryLine 2 b y φ P h B) (h1 : (b.word 2 x θ).ready) (h2 : (b.word 2 y φ).ready) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (A ω).run t ∈ half → (B ω).run s ∈ half →
      pth (A ω) t = pth (B ω) s → Ans (θ - φ) (pth (A ω)) (pth (B ω)) t s := by
  have hk := flowing_two
  have hlaw : P.map h = b.law := ExtMillerWu.map_field hk hb hh
  have hm : AEMeasurable h P := hh.1.aemeasurable
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have key : ∀ᵐ g ∂b.law, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (b.line 2 x θ g).run t ∈ half → (b.line 2 y φ g).run s ∈ half →
      pth (b.line 2 x θ g) t = pth (b.line 2 y φ g) s → Ans (θ - φ) (pth (b.line 2 x θ g)) (pth (b.line 2 y φ g)) t s := by
    filter_upwards [hR b x θ d hb hd h1, hR b y φ d hb hd h2,
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => hH b θ φ (d i) (d j) hb (hdH i) (hdH j)] with g g1 g2 g3 t ht s hs e1 e2 e
    obtain ⟨i, τ, hτ, G1⟩ := g1 t ht e1
    obtain ⟨j, σ, hσ, G2⟩ := g2 s hs e2
    exact (g3 i j τ hτ σ hσ (by rw [G1.pos, G2.pos]; exact e)).germ G1 G2
  rw [← hlaw] at key
  filter_upwards [ae_of_ae_map hm key, hL P hP x θ b hb h hh A hA h1, hL P hP y φ b hb h hh B hB h2] with ω g1 g2 g3
  rw [g2, g3]; exact g1

/-- **The assembly.** -/
theorem assembly (hH : HalfStep) (hR : RideStep) (hL : LineStep) (hD : DeadStep) : IGBlueprint.Lib.Stm.n56_8 := by
  intro Ω _ P hP x y θ φ b hb h hh A B hA hB
  refine ⟨period_two, twoDistance_mem _, ?_⟩
  by_cases h1 : (b.word 2 x θ).ready
  · by_cases h2 : (b.word 2 y φ).ready
    · filter_upwards [both_ready hH hR hL P hP x y θ φ b hb h hh A B hA hB h1 h2] with ω g
      have key : (H ∩ (A ω).finiteTrace ∩ (B ω).finiteTrace).Nonempty → twoDistance (θ - φ) < lam 2 := by
        rintro ⟨z, ⟨hz, hzA⟩, hzB⟩
        obtain ⟨t, ht, e1, e2⟩ := time_of hz hzA
        obtain ⟨s, hs, e3, e4⟩ := time_of hz hzB
        exact (g t ht s hs e1 e3 (e2.trans e4.symm)).1
      refine ⟨fun h3 => not_nonempty_iff_eq_empty.1 fun h4 => (key h4).ne h3, fun h4 => ?_⟩
      have e : twoAngle (θ - φ) = contactDimension 2 (twoDistance (θ - φ)) := by
        unfold twoAngle; exact ite_eq_left (key h4)
      rw [e]
      exact dim_local (fun t ht s hs e1 e2 e3 => (g t ht s hs e1 e2 e3).2) h4
    · filter_upwards [hD P hP y φ b hb h hh B hB h2] with ω g
      have e : H ∩ (A ω).finiteTrace ∩ (B ω).finiteTrace = ∅ := subset_empty_iff.1 fun z hz => g ▸ ⟨hz.1.1, hz.2⟩
      exact ⟨fun _ => e, fun h4 => absurd h4 (not_nonempty_iff_eq_empty.2 e)⟩
  · filter_upwards [hD P hP x θ b hb h hh A hA h1] with ω g
    have e : H ∩ (A ω).finiteTrace ∩ (B ω).finiteTrace = ∅ := subset_empty_iff.1 fun z hz => g ▸ hz.1
    exact ⟨fun _ => e, fun h4 => absurd h4 (not_nonempty_iff_eq_empty.2 e)⟩

end IGBlueprint.Lib.N56_8Fin
