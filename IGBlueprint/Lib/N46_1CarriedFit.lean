import IGBlueprint.Lib.N46_1CarriedDefs
import IGBlueprint.Lib.N29_8Lens
import IGBlueprint.Lib.N24_3FinTopo
import IGBlueprint.Lib.N43_2FinCopy

/-!
# 46.1, the countable families of windows

The plane windows are the rational ones. A chart window over each plane window is one of the level windows of the
half plane, since the plane image of the chart is the image of an injective conformal map of the half plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open IGBlueprint.Lib.N43_1Fin (Pair Basis RatIx ratW)

/-- The strip of a sector of the right shape: a valid lens over the interior of the sector, between its walls. -/
theorem strip_spec (K : ℝ) (p : Seed) (hK : 8 ≤ K) (d : Walls) (hs : sectorShape K p d) :
    (occupiedStrip p d).valid ∧
      (occupiedStrip p d).walls (wallLines p d).1.packedLine (wallLines p d).2.packedLine ∧
      points (occupiedStrip p d).dom = sectorInterior p d := by
  obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
  have hconn := (h8 hK).2
  have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
  have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
    obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
    exact ⟨l, h1, h2⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled := Classical.epsilon_spec hex
  refine ⟨hsp.1.1.1, hsp.1.1.2.2, ?_⟩
  obtain ⟨a, ha, he⟩ : IsComp (sectorInterior p d) (points (occupiedStrip p d).dom) := hsp.1.1.2.1
  rw [he]
  exact hconn.isPreconnected.connectedComponentIn ha

/-- **A compact set of the plane image lies in the image of a level window.** -/
theorem lev_fit (l : Lens) (hv : l.valid) (hexp : InjOn Complex.exp (points l.dom)) {z : ℂ} (hz : z ∈ H)
    {C : Set ℂ} (hC : IsCompact C) (hCl : C ⊆ l.project '' H) :
    ∃ n, C ⊆ (lensMap l ∘ affH z) '' points (N43_2Fin.lev n) := by
  have ha : 0 < z.im := hz
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ l.liftMap H := fun v hvH =>
    (hv.1.2.2.2.2 v ⟨v, hvH, rfl⟩ (OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hmaps : MapsTo l.liftMap H (points l.dom) := fun v hvH =>
    (N29_8Lens.dom_image hv).subset (mem_image_of_mem _ hvH)
  have hinjL : InjOn l.liftMap H := fun v hvH w hw h => by
    have := hv.1.2.2.1.injOn ⟨v, hvH, rfl⟩ ⟨w, hw, rfl⟩ (congrArg pt h)
    exact OnePoint.coe_injective this
  -- the two maps of the half plane
  have maff : MapsTo (affH z) H H := fun v hvH => by
    show 0 < (affH z v).im
    have hvi : 0 < v.im := hvH
    simpa [affH] using mul_pos ha hvi
  have minv : MapsTo (fun v : ℂ => -v⁻¹) H H := fun v hvH => by
    show 0 < (-v⁻¹).im
    have hvi : 0 < v.im := hvH
    have hne : v ≠ 0 := fun h => by simp [h] at hvi
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hvi (Complex.normSq_pos.2 hne)
  have m1 : MapsTo ((fun v : ℂ => -v⁻¹) ∘ affH z) H H := minv.comp maff
  have m2 : MapsTo (l.liftMap ∘ (fun v : ℂ => -v⁻¹) ∘ affH z) H (points l.dom) := hmaps.comp m1
  set G : ℂ → ℂ := lensMap l ∘ affH z with hGdef
  have hG : G = Complex.exp ∘ (l.liftMap ∘ (fun v : ℂ => -v⁻¹) ∘ affH z) := rfl
  have daff : Differentiable ℂ (affH z) := (differentiable_id.const_mul _).add_const _
  have dinv : DifferentiableOn ℂ (fun v : ℂ => -v⁻¹) H := fun v hvH => by
    have hne : v ≠ 0 := fun h => by
      have hvi : 0 < v.im := hvH
      simp [h] at hvi
    exact ((differentiableAt_inv hne).neg).differentiableWithinAt
  have dG : DifferentiableOn ℂ G H := by
    rw [hG]
    exact Complex.differentiable_exp.comp_differentiableOn
      (hd.comp (dinv.comp daff.differentiableOn maff) m1)
  have iaff : Function.Injective (affH z) := fun v w h => by
    have hne : (z.im : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    exact mul_left_cancel₀ hne (add_right_cancel h)
  have iG : InjOn G H := fun v hvH w hw h => by
    have h1 := hexp (m2 hvH) (m2 hw) h
    have h2 := hinjL (m1 hvH) (m1 hw) h1
    exact iaff (inv_injective (neg_injective h2))
  -- the image of the half plane under `G` is the plane image of the lens
  have himg : l.project '' H ⊆ G '' H := by
    rintro _ ⟨v, hvH, rfl⟩
    have hvi : 0 < v.im := hvH
    have hne : v ≠ 0 := fun h => by simp [h] at hvi
    have h1 : -v⁻¹ ∈ H := minv hvH
    refine ⟨((z.im⁻¹ : ℝ) : ℂ) * (-v⁻¹ - (z.re : ℂ)), ?_, ?_⟩
    · show 0 < (((z.im⁻¹ : ℝ) : ℂ) * (-v⁻¹ - (z.re : ℂ))).im
      have h2 : 0 < (-v⁻¹).im := h1
      rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact mul_pos (inv_pos.2 ha) h2
    · have e : affH z (((z.im⁻¹ : ℝ) : ℂ) * (-v⁻¹ - (z.re : ℂ))) = -v⁻¹ := by
        have hne' : (z.im : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        unfold affH
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ hne', one_mul, sub_add_cancel]
      show l.project (-(affH z (((z.im⁻¹ : ℝ) : ℂ) * (-v⁻¹ - (z.re : ℂ))))⁻¹) = l.project v
      rw [e, inv_neg, inv_inv, neg_neg]
  have hO : ∀ n : ℕ, IsOpen (G '' points (N43_2Fin.lev n)) := fun n => by
    have hsub : points (N43_2Fin.lev n) ⊆ H := subset_closure.trans
      ((N43_2Fin.lev_in n).2 |>.trans subset_rfl)
    exact N24_3Fin.isOpen_image (N43_2Fin.lev n).isOpen (dG.mono hsub) (iG.mono hsub)
  have hcov : C ⊆ ⋃ n : ℕ, G '' points (N43_2Fin.lev n) := fun y hy => by
    obtain ⟨v, hvH, rfl⟩ := himg (hCl hy)
    obtain ⟨n, hn⟩ := N43_2Fin.exists_lev isCompact_singleton (singleton_subset_iff.2 hvH)
    exact mem_iUnion.2 ⟨n, mem_image_of_mem _ (hn rfl)⟩
  have hmono : Monotone fun n : ℕ => G '' points (N43_2Fin.lev n) := fun m n hmn =>
    image_mono (N43_2Fin.lev_mono hmn)
  exact hC.elim_directed_cover _ hO hcov hmono.directed_le

/-- The countable families of windows, and a chart window over each plane window. -/
theorem families (K : ℝ) (p : Seed) (hK : 8 ≤ K) (u : ℂ)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep)) :
    ∃ W U : ℕ → Window × Window, Basis univ W ∧ (∀ j, Pair H (U j) ∧ Complex.I ∈ points (U j).1) ∧
      ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → ∀ m,
        let l := stripLens p x.rep
        let z := chartPoint l u
        Pair (l.project '' H) (W m) → Complex.exp u ∈ points (W m).1 →
          ∃ j, closure (points (W m).2) ⊆ (lensMap l ∘ affH z) '' points (U j).1 := by
  have hr := N43_1Fin.ratW_basis (univ : Set ℂ)
  have : Nonempty (RatIx (univ : Set ℂ)) := by
    obtain ⟨i, -⟩ := hr.ex {0} univ isCompact_singleton isConnected_singleton isOpen_univ (subset_univ _)
      Subset.rfl
    exact ⟨i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (RatIx (univ : Set ℂ))
  refine ⟨fun m => ratW univ (e m), fun j => (N43_2Fin.lev j, N43_2Fin.lev (j + 1)), ⟨fun m => hr.pair _, ?_⟩,
    fun j => ⟨⟨N43_2Fin.lev_conn j, N43_2Fin.lev_conn (j + 1), N43_2Fin.lev_step j, N43_2Fin.lev_compact (j + 1),
      (N43_2Fin.lev_in (j + 1)).2⟩, ?_⟩, ?_⟩
  · intro C D hC hc hD hCD hDN
    obtain ⟨i, h1, h2⟩ := hr.ex C D hC hc hD hCD hDN
    obtain ⟨m, rfl⟩ := he i
    exact ⟨m, h1, h2⟩
  · refine N43_2Fin.mem_lev.2 ⟨?_, ?_⟩
    · rw [Complex.I_im, div_lt_one (by positivity)]
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith
    · rw [Complex.norm_I]
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith
  filter_upwards [hshape] with x hs hin m l z hw hu
  obtain ⟨hv, -, hdom⟩ := strip_spec K p hK _ hs
  have hexp : InjOn Complex.exp (points l.dom) := by
    have h1 : InjOn Complex.exp (sectorInterior p (sectorWalls p x.rep)) := hs.2.2.2.1
    rwa [← hdom] at h1
  have h12 : closure (points (ratW univ (e m)).1) ⊆ points (ratW univ (e m)).2 := hw.ins.2
  have hzH : z ∈ H := by
    have h2 : Complex.exp u ∈ l.project '' H := hw.sub (subset_closure (h12 (subset_closure hu)))
    obtain ⟨v, hvH, hve⟩ := h2
    have hvi : 0 < v.im := hvH
    have hne : v ≠ 0 := fun h => by simp [h] at hvi
    have h3 : ∃ a ∈ H, lensMap l a = Complex.exp u := by
      refine ⟨-v⁻¹, ?_, ?_⟩
      · show 0 < (-v⁻¹).im
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos hvi (Complex.normSq_pos.2 hne)
      · show l.project (-(-v⁻¹)⁻¹) = Complex.exp u
        rw [inv_neg, inv_inv, neg_neg]; exact hve
    exact Function.invFunOn_mem h3
  obtain ⟨n, hn⟩ := lev_fit l hv hexp hzH hw.cpt hw.sub
  exact ⟨n, hn⟩

end IGBlueprint.Lib.N46_1
