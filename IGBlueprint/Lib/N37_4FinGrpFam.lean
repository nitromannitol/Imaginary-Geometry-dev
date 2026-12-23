import IGBlueprint.Lib.N37_4FinGrpCam
import IGBlueprint.Lib.N4_1DiffPiece
import IGBlueprint.Lib.N28_4FinWin

/-!
# Node 37.4, `LocalStep`: a countable group of smooth functions

`fam j` is a countable family of smooth functions, each with support in a rational disc `disc j.1`; `sm c` is the combination with the integer
coefficients `c`. `apx_all`: every smooth function with compact support in an open set `O` is approximated in the Dirichlet norm by functions `ψ`
such that all `ψ / (n + 1)` are combinations of members whose discs are in `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N28_4Fin (dcenter drad)
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)

/-- The Dirichlet norm. -/
theorem lin_sq (W : Opens ℂ) (f : zsSub (W : Set ℂ)) : ‖gradLin W f‖ ^ 2 = gradEnergy f.1 := by
  rw [gradEnergy_eq_dirichletEnergyOn W f.2]
  exact norm_gradFeat_sq ((isDNSpace_zeroSpace _).smooth f f.2) ((isDNSpace_zeroSpace _).energy f f.2)

theorem lin_eq {W W' : Opens ℂ} {f : zsSub (W : Set ℂ)} {g : zsSub (W' : Set ℂ)} (h : f.1 = g.1) : ‖gradLin W f‖ = ‖gradLin W' g‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [lin_sq, lin_sq, h])

theorem exists_dense (W : Opens ℂ) : ∃ u : ℕ → zsSub (W : Set ℂ), ∀ θ : zsSub (W : Set ℂ), ∀ ε > 0, ∃ k, ‖gradLin W (θ - u k)‖ < ε := by
  have : SecondCountableTopology (gradClosure (W : Set ℂ) (zeroSpace (W : Set ℂ))) := UniformSpace.secondCountable_of_separable _
  have : Nonempty (range (gradLin W)) := ⟨⟨_, 0, rfl⟩⟩
  choose u hu using fun k => (denseSeq (range (gradLin W)) k).2
  refine ⟨u, fun θ ε hε => ?_⟩
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (range (gradLin W))).exists_dist_lt ⟨gradLin W θ, θ, rfl⟩ hε
  refine ⟨k, ?_⟩
  rw [map_sub, hu, ← dist_eq_norm]
  exact hk

/-- The rational discs. -/
def disc (i : ℕ × ℕ) : Opens ℂ := ⟨Metric.ball (dcenter i) (drad i), Metric.isOpen_ball⟩

/-- The same function on the plane. -/
def up {W : Opens ℂ} (f : zsSub (W : Set ℂ)) : zsSub ((⊤ : Opens ℂ) : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, fun _ _ => trivial⟩

abbrev Ix : Type := (ℕ × ℕ) × ℕ × ℕ

/-- **The family.** -/
def fam (j : Ix) : zsSub ((⊤ : Opens ℂ) : Set ℂ) := (1 / ((j.2.2 : ℝ) + 1)) • up ((exists_dense (disc j.1)).choose j.2.1)

/-- **The combinations with integer coefficients.** -/
def sm : (Ix →₀ ℤ) →+ zsSub ((⊤ : Opens ℂ) : Set ℂ) := Finsupp.liftAddHom fun j => zmultiplesHom _ (fam j)

theorem sm_single (j : Ix) : sm (Finsupp.single j 1) = fam j := by
  unfold sm
  rw [Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

theorem supp_fam (j : Ix) : tsupport (fam j).1 ⊆ disc j.1 := by
  refine (closure_mono fun z hz => ?_).trans ((exists_dense (disc j.1)).choose j.2.1).2.2.2
  intro h0
  apply hz
  show (1 / ((j.2.2 : ℝ) + 1)) * ((exists_dense (disc j.1)).choose j.2.1).1 z = 0
  rw [h0, mul_zero]

/-- The support of a combination. -/
theorem supp_sm (c : Ix →₀ ℤ) : tsupport (sm c).1 ⊆ ⋃ j ∈ c.support, tsupport (fam j).1 := by
  have hcl : IsClosed (⋃ j ∈ c.support, tsupport (fam j).1) := c.support.finite_toSet.isClosed_biUnion fun j _ => isClosed_tsupport _
  refine closure_minimal (fun z hz => ?_) hcl
  by_contra hn
  apply hz
  have h1 : sm c = ∑ j ∈ c.support, c j • fam j := by
    unfold sm; rw [Finsupp.liftAddHom_apply]; rfl
  have h2 : (sm c).1 = ∑ j ∈ c.support, (c j • fam j).1 := by
    rw [h1]; exact map_sum (Submodule.subtype _) _ _
  rw [h2, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h3 : (fam j).1 z = 0 := image_eq_zero_of_notMem_tsupport fun h => hn (mem_iUnion₂.2 ⟨j, hj, h⟩)
  show ((c j • fam j : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : ℂ → ℝ) z = 0
  rw [← Int.cast_smul_eq_zsmul ℝ]
  show ((c j : ℤ) : ℝ) * (fam j).1 z = 0
  rw [h3, mul_zero]

/-- Approximation by functions all whose fractions are combinations of members in `O`. -/
def Apx (O : Set ℂ) (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : Prop := ∀ ε > 0, ∃ (ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (c : ℕ → Ix →₀ ℤ),
  ‖gradLin ⊤ (θ - ψ)‖ < ε ∧ ∀ n, sm (c n) = (1 / ((n : ℝ) + 1)) • ψ ∧ ∀ j ∈ (c n).support, (disc j.1 : Set ℂ) ⊆ O

variable {O : Set ℂ} {θ θ' : zsSub ((⊤ : Opens ℂ) : Set ℂ)}

theorem Apx.zero : Apx O 0 := fun ε hε => ⟨0, fun _ => 0, by rw [sub_zero, map_zero, norm_zero]; exact hε, fun n =>
  ⟨by rw [map_zero, smul_zero], fun j hj => absurd hj (by simp)⟩⟩

theorem Apx.add (h : Apx O θ) (h' : Apx O θ') : Apx O (θ + θ') := by
  classical
  intro ε hε
  obtain ⟨ψ, c, h1, h2⟩ := h _ (half_pos hε)
  obtain ⟨ψ', c', h1', h2'⟩ := h' _ (half_pos hε)
  refine ⟨ψ + ψ', fun n => c n + c' n, ?_, fun n => ⟨?_, fun j hj => ?_⟩⟩
  · rw [add_sub_add_comm, map_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [map_add, (h2 n).1, (h2' n).1, smul_add]
  · rcases Finset.mem_union.1 (Finsupp.support_add hj) with h3 | h3
    · exact (h2 n).2 j h3
    · exact (h2' n).2 j h3

theorem Apx.of_disc {i : ℕ × ℕ} (h : tsupport θ.1 ⊆ disc i) (hO : (disc i : Set ℂ) ⊆ O) : Apx O θ := by
  intro ε hε
  let θ₀ : zsSub (disc i : Set ℂ) := ⟨θ.1, θ.2.1, θ.2.2.1, h⟩
  obtain ⟨k, hk⟩ := (exists_dense (disc i)).choose_spec θ₀ ε hε
  refine ⟨up ((exists_dense (disc i)).choose k), fun n => Finsupp.single (i, k, n) 1, ?_, fun n => ⟨sm_single _, fun j hj => ?_⟩⟩
  · exact (lin_eq (f := θ - up ((exists_dense (disc i)).choose k)) (g := θ₀ - (exists_dense (disc i)).choose k) rfl).trans_lt hk
  · have h1 := Finset.mem_singleton.1 (Finsupp.support_single_subset hj)
    rw [h1]; exact hO

/-- **All functions are approximated.** -/
theorem apx_all (hO : IsOpen O) (h : tsupport θ.1 ⊆ O) : Apx O θ := by
  classical
  obtain ⟨δ, hδ, hd⟩ := θ.2.2.1.isCompact.exists_thickening_subset_open hO h
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  let χ : Test ⊤ := ⟨θ.1, θ.2.1, θ.2.2.1, fun _ _ => trivial⟩
  obtain ⟨ι, hι, χ', h1, -, h2⟩ := N4_1Diff.exists_pieces χ (half_pos hm0)
  let θ₁ : ι → zsSub ((⊤ : Opens ℂ) : Set ℂ) := fun i => ⟨χ' i, (χ' i).contDiff, (χ' i).hasCompactSupport, fun _ _ => trivial⟩
  have h3 : θ = ∑ i, θ₁ i := by
    apply Subtype.ext
    have e : (∑ i, θ₁ i).1 = ∑ i, (θ₁ i).1 := map_sum (Submodule.subtype _) _ _
    rw [e]
    funext z
    rw [Finset.sum_apply]
    exact (h1 z).symm
  rw [h3]
  refine Finset.sum_induction _ (Apx O) (fun _ _ => Apx.add) Apx.zero fun i _ => ?_
  rcases (tsupport (χ' i)).eq_empty_or_nonempty with h4 | ⟨y, hy⟩
  · have h5 : θ₁ i = 0 := Subtype.ext (funext fun z => image_eq_zero_of_notMem_tsupport (by
      show z ∉ tsupport (χ' i); rw [h4]; exact notMem_empty _))
    rw [h5]; exact Apx.zero
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℂ).exists_dist_lt y (half_pos hm0)
  have hc : dcenter (k, m) = denseSeq ℂ k := rfl
  have hr : drad (k, m) = 1 / ((m : ℝ) + 1) := rfl
  refine Apx.of_disc (i := (k, m)) (fun z hz => ?_) fun z hz => hd (Metric.mem_thickening_iff.2 ⟨y, (h2 i).1 hy, ?_⟩)
  · show z ∈ Metric.ball _ _
    rw [Metric.mem_ball, hc, hr]
    have h5 := (h2 i).2 z hz y hy
    linarith [dist_triangle z y (denseSeq ℂ k)]
  · have h5 : dist z (denseSeq ℂ k) < 1 / ((m : ℝ) + 1) := by
      have : z ∈ Metric.ball (dcenter (k, m)) (drad (k, m)) := hz
      rwa [Metric.mem_ball, hc, hr] at this
    rw [dist_comm] at hk
    linarith [dist_triangle z (denseSeq ℂ k) y]

/-! ### The shifts -/

theorem dir_add {V : Window} (θ θ' : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (s : ℝ) : dirFld V (θ + θ') s = dirFld V θ s + dirFld V θ' s := by
  refine N25_2.fld_ext fun φ => ?_
  show _ = dirFld V θ s φ + dirFld V θ' s φ
  rw [dirFld_apply, dirFld_apply, dirFld_apply, ← mul_add, ← integral_add]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show φ z * (θ.1 z + θ'.1 z) = _
    ring
  · exact (φ.continuous.mul θ.2.1.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  · exact (φ.continuous.mul θ'.2.1.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

theorem dir_smul {V : Window} (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (s : ℝ) : dirFld V (s • θ) 1 = dirFld V θ s := by
  refine N25_2.fld_ext fun φ => ?_
  rw [dirFld_apply, dirFld_apply, one_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show φ z * (s * θ.1 z) = _
  ring

end IGBlueprint.Lib.N37_4Fin
