import IGBlueprint.Capacity
import IGBlueprint.Lib.N39_1
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N22_1Nested
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N5_2P
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Separation.Regular

/-!
# Node 26.3, Stage 1: Simply Connected Domains, Thick Boundary, and Capacity Divergence

Proves the entire second conjunct of `IGBlueprint.n26_3` (`b.U ≠ ⊤ → (scDomain b.U → thickBoundary b.U) ∧ (thickBoundary b.U → large)`):
* `scDomain_imp_thickBoundary` (strict, zero open premises):
  if `b.U ≠ ⊤` and `scDomain b.U`, then `(onSphere b.U)ᶜ` is connected (by the holomorphic open
  mapping theorem + compact normal separation in `Sph = OnePoint ℂ` + connectedness of the
  punctured disk annulus `D \ closedBall 0 r`) and nontrivial (`pole ≠ pt w₀`), hence `thickBoundary b.U`.
* `capacity_ge_of_double_crossing` (strict, zero open premises):
  if every circle `sphere y₀ ρ` for `ρ ∈ Ioo ε s₀` meets both `K` and `(points U)ᶜ`, then
  `(4 * π ^ 2)⁻¹ * Real.log (s₀ / ε) ≤ capacity U K` (via `N39_1.polar_annulus` +
  `N39_1.sq_lintegral_le` + FTC).
* `divergent_of_thickBoundary_ray` & `thickBoundary_imp_large`:
  under `ProperExitPremise` (solely from `n22_1`, zero `n26_1` premise), if `b.U ≠ ⊤` and
  `thickBoundary b.U`, then `∀ᵐ x ∂P, ∀ i, divergent b.U (Z x i)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology MeasureTheory Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_3

open IGBlueprint IGBlueprint.Lib N22_1 N26_1

/-! ### Explicit missing upstream premises (acyclic w.r.t. `S22` and `S26Inverse`) -/

/-- The upstream `n22_1` premise on proper windows `(V, m')`. -/
def ProperExitPremise (p : Seed) (V : Window) (m' : ℂ → ℝ) : Prop :=
  (∃ W, Exhausts V W) ∧
  (∀ W, Exhausts V W → ∃! J, Maximal p V m' W J) ∧
  ExitUniquePremise p V m'

theorem exhauster_spec_of_premise {p : Seed} {V : Window} {m' : ℂ → ℝ}
    (h : ProperExitPremise p V m') : Exhausts V (exhauster V) :=
  Classical.epsilon_spec h.1

theorem maximal_spec_of_premise {p : Seed} {V : Window} {m' : ℂ → ℝ}
    (h : ProperExitPremise p V m') : Maximal p V m' (exhauster V) (maximal p V m') :=
  Classical.epsilon_spec (h.2.1 (exhauster V) (exhauster_spec_of_premise h)).exists

/-! ### Part 1: `b.U ≠ ⊤ → scDomain b.U → thickBoundary b.U` (strict, zero open premises) -/

/-- The annulus `D \ closedBall 0 r` (`0 ≤ r < 1`) is preconnected in `ℂ`. -/
theorem isPreconnected_disk_annulus {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsPreconnected (D \ closedBall (0 : ℂ) r) := by
  let g : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hg : Continuous g := by fun_prop
  have hS : IsPreconnected (Ioo r 1 ×ˢ (univ : Set ℝ)) :=
    isPreconnected_Ioo.prod isPreconnected_univ
  have himg : g '' (Ioo r 1 ×ˢ (univ : Set ℝ)) = D \ closedBall (0 : ℂ) r := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, _⟩, rfl⟩
      have hρ0 : 0 < ρ := lt_of_le_of_lt hr0 hρ.1
      have hn : ‖g (ρ, θ)‖ = ρ := by
        simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_⟩
      · show g (ρ, θ) ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball, dist_zero_right, hn]; exact hρ.2
      · rw [mem_closedBall, dist_zero_right, hn]; exact not_le_of_gt hρ.1
    · rintro ⟨hzD, hzR⟩
      have h1 : ‖z‖ < 1 := by simpa [D, mem_ball, dist_zero_right] using hzD
      have h2 : r < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hzR
      refine ⟨(‖z‖, Complex.arg z), ⟨⟨h2, h1⟩, mem_univ _⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I z
  rw [← himg]
  exact hS.image g hg.continuousOn

/-- Any simply connected proper window (`U ≠ ⊤`, `∃ f, IsUniformization f disc (onSphere U)`)
has connected, nontrivial spherical complement, hence `thickBoundary U`. -/
theorem scDomain_imp_thickBoundary {U : Window} (hU : U ≠ ⊤)
    (hsc : ∃ f, IsUniformization f disc (onSphere U)) :
    thickBoundary U := by
  obtain ⟨f, hRegD, hRegU, hBij, hCont, hDiff⟩ := hsc
  -- Step 1: `g := localCoord f` is an injective holomorphic map `D → points U`, hence maps open
  -- subsets of `D` to open subsets of `ℂ` (open mapping theorem).
  let g : ℂ → ℂ := localCoord f
  have hfg : ∀ z ∈ D, f (pt z) = pt (g z) := fun z hz => by
    obtain ⟨w, hwU, hw⟩ := hBij.mapsTo (mem_image_of_mem pt hz)
    have hval : g z = w := by dsimp [g, localCoord]; rw [← hw]; rfl
    rw [hval, hw]
  have hDiffOn : DifferentiableOn ℂ g D := fun z hz => by
    have hne : f (pt z) ≠ pole := by rw [hfg z hz]; exact OnePoint.coe_ne_infty _
    exact (hDiff z (mem_image_of_mem pt hz) hne).differentiableWithinAt
  have hAnalytic : AnalyticOnNhd ℂ g D := hDiffOn.analyticOnNhd isOpen_ball
  have hg_inj : InjOn g D := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 : f (pt z₁) = f (pt z₂) := by rw [hfg z₁ hz₁, hfg z₂ hz₂, heq]
    exact OnePoint.coe_injective (hBij.injOn (mem_image_of_mem pt hz₁) (mem_image_of_mem pt hz₂) h1)
  have hD_preconn : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
  have hg_open : ∀ s ⊆ D, IsOpen s → IsOpen (g '' s) := by
    rcases hAnalytic.is_constant_or_isOpen hD_preconn with ⟨w, hw⟩ | hopen
    · exfalso
      have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
      have h2 : (1 / 2 : ℂ) ∈ D := by
        show (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1; rw [mem_ball, dist_zero_right]; norm_num
      have heq : (0 : ℂ) = 1 / 2 := hg_inj h0 h2 ((hw 0 h0).trans (hw (1 / 2) h2).symm)
      norm_num at heq
    · exact hopen
  -- Consequently `f` maps open subsets of `disc` to open subsets of `Sph`!
  have hf_open : ∀ V ⊆ disc, IsOpen V → IsOpen (f '' V) := by
    intro V hVD hVopen
    let s : Set ℂ := pt ⁻¹' V
    have hsD : s ⊆ D := fun z hz => OnePoint.coe_injective.mem_set_image.1 (hVD hz)
    have hsOpen : IsOpen s := hVopen.preimage OnePoint.continuous_coe
    have himg : f '' V = pt '' (g '' s) := by
      ext p; constructor
      · rintro ⟨q, hqV, rfl⟩
        obtain ⟨z, hzD, rfl⟩ := hVD hqV
        exact ⟨g z, ⟨z, hqV, rfl⟩, (hfg z hzD).symm⟩
      · rintro ⟨_, ⟨z, hzV, rfl⟩, rfl⟩
        exact ⟨pt z, hzV, hfg z (hsD hzV)⟩
    rw [himg]
    exact OnePoint.isOpenMap_coe _ (hg_open s hsD hsOpen)
  -- Step 2: Prove `(onSphere U)ᶜ` is connected in `Sph`.
  have hU_open : IsOpen (onSphere U) := OnePoint.isOpenMap_coe _ U.isOpen
  have hCompl_closed : IsClosed (onSphere U)ᶜ := hU_open.isClosed_compl
  have hCompl_ne : (onSphere U)ᶜ.Nonempty := ⟨pole, fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h⟩
  have hCompl_conn : IsConnected (onSphere U)ᶜ := by
    refine ⟨hCompl_ne, ?_⟩
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed]
    intro K₁ K₂ hK₁ hK₂ hsub hdisj
    -- If both `(onSphere U)ᶜ ∩ K₁` and `(onSphere U)ᶜ ∩ K₂` were nonempty, separate them in compact Hausdorff `Sph`.
    by_contra hboth
    push_neg at hboth
    obtain ⟨hnot1, hnot2⟩ := hboth
    let F₁ : Set Sph := (onSphere U)ᶜ ∩ K₁
    let F₂ : Set Sph := (onSphere U)ᶜ ∩ K₂
    have hF₁_cl : IsClosed F₁ := hCompl_closed.inter hK₁
    have hF₂_cl : IsClosed F₂ := hCompl_closed.inter hK₂
    have hF₁_ne : F₁.Nonempty := by
      obtain ⟨x, hxC, hxnot⟩ := Set.not_subset.1 hnot2
      exact ⟨x, hxC, (hsub hxC).resolve_right hxnot⟩
    have hF₂_ne : F₂.Nonempty := by
      obtain ⟨x, hxC, hxnot⟩ := Set.not_subset.1 hnot1
      exact ⟨x, hxC, (hsub hxC).resolve_left hxnot⟩
    have hF_disj : Disjoint F₁ F₂ := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.subset_empty_iff.1 hdisj ▸ (show x ∈ (onSphere U)ᶜ ∩ (K₁ ∩ K₂) from ⟨hx1.1, hx1.2, hx2.2⟩)
    obtain ⟨W₁, W₂, hW₁, hW₂, hF₁W₁, hF₂W₂, hWdisj⟩ := normal_separation hF₁_cl hF₂_cl hF_disj
    -- The complement `L := (W₁ ∪ W₂)ᶜ` is a compact subset of `onSphere U`.
    let L : Set Sph := (W₁ ∪ W₂)ᶜ
    have hL_comp : IsCompact L := (hW₁.union hW₂).isClosed_compl.isCompact
    have hL_sub : L ⊆ onSphere U := by
      intro x hxL
      by_contra hxC
      rcases hsub hxC with hx1 | hx2
      · exact hxL (Or.inl (hF₁W₁ ⟨hxC, hx1⟩))
      · exact hxL (Or.inr (hF₂W₂ ⟨hxC, hx2⟩))
    -- Cover `L` by open images `f '' (pt '' ball 0 (1 - 1/(n+2)))`, extract a finite radius `r < 1`.
    have hcov : L ⊆ ⋃ n : ℕ, f '' (pt '' ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))) := by
      intro p hpL
      obtain ⟨q, hqD, rfl⟩ := hBij.surjOn (hL_sub hpL)
      obtain ⟨z, hzD, rfl⟩ := hqD
      have hz1 : ‖z‖ < 1 := by simpa [D, mem_ball, dist_zero_right] using hzD
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz1)
      refine mem_iUnion.2 ⟨n, pt z, mem_image_of_mem pt ?_, rfl⟩
      rw [mem_ball, dist_zero_right]
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hopen_n : ∀ n : ℕ, IsOpen (f '' (pt '' ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)))) := fun n => by
      refine hf_open _ ?_ (OnePoint.isOpenMap_coe _ isOpen_ball)
      refine image_mono (ball_subset_ball ?_)
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    obtain ⟨t, ht⟩ := hL_comp.elim_finite_subcover _ hopen_n hcov
    let N : ℕ := t.sup id
    let r : ℝ := 1 - 1 / ((N : ℝ) + 2)
    have hr0 : 0 ≤ r := by
      dsimp [r]
      have : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
    have hL_in_ball : L ⊆ f '' (pt '' closedBall (0 : ℂ) r) := by
      intro p hpL
      obtain ⟨n, hn, hpn⟩ := mem_iUnion₂.1 (ht hpL)
      obtain ⟨q, ⟨z, hz, rfl⟩, rfl⟩ := hpn
      refine ⟨pt z, mem_image_of_mem pt ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      rw [mem_ball, dist_zero_right] at hz
      have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hn
      have hdiv : 1 / ((N : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp [r]; linarith
    -- The image of the connected annulus `A := pt '' (D \ closedBall 0 r)` misses `L`,
    -- hence lies wholly in `W₁` or wholly in `W₂`.
    let A : Set Sph := pt '' (D \ closedBall (0 : ℂ) r)
    have hA_sub_D : A ⊆ disc := image_mono diff_subset
    have hA_preconn : IsPreconnected (f '' A) :=
      ((isPreconnected_disk_annulus hr0 hr1).image pt OnePoint.continuous_coe.continuousOn).image f
        (hCont.mono hA_sub_D)
    have hA_in_W : f '' A ⊆ W₁ ∪ W₂ := by
      rintro _ ⟨q, hqA, rfl⟩
      by_contra hnot
      obtain ⟨q', hq', heq⟩ := hL_in_ball hnot
      have hq'D : q' ∈ disc := by
        obtain ⟨z', hz', rfl⟩ := hq'
        exact mem_image_of_mem pt (closedBall_subset_ball hr1 hz')
      have hqq : q = q' := hBij.injOn (hA_sub_D hqA) hq'D heq
      subst hqq
      obtain ⟨z, ⟨_, hznot⟩, hz1⟩ := hqA
      obtain ⟨z', hz'in, hz2⟩ := hq'
      have hzz : z = z' := OnePoint.coe_injective (hz1.trans hz2.symm)
      exact hznot (hzz ▸ hz'in)
    have hA_split : f '' A ⊆ W₁ ∨ f '' A ⊆ W₂ := by
      have h := isPreconnected_iff_subset_of_disjoint_open.1 hA_preconn W₁ W₂ hW₁ hW₂ hA_in_W
        (by
          rw [Set.subset_empty_iff]
          ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
          rintro ⟨_, h1, h2⟩
          exact Set.disjoint_left.1 hWdisj h1 h2)
      exact h
    -- Compact core `C_core := f '' (pt '' closedBall 0 r) ⊆ onSphere U` is closed in `Sph`.
    let C_core : Set Sph := f '' (pt '' closedBall (0 : ℂ) r)
    have hC_sub_U : C_core ⊆ onSphere U := by
      rintro _ ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      exact hBij.mapsTo (mem_image_of_mem pt (closedBall_subset_ball hr1 hz))
    have hC_closed : IsClosed C_core := by
      have hcomp : IsCompact (pt '' closedBall (0 : ℂ) r) :=
        (isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe
      have hsubD : pt '' closedBall (0 : ℂ) r ⊆ disc :=
        image_mono (closedBall_subset_ball hr1)
      exact (hcomp.image_of_continuousOn (hCont.mono hsubD)).isClosed
    have hU_eq : onSphere U = C_core ∪ f '' A := by
      ext p; constructor
      · intro hpU
        obtain ⟨q, ⟨z, hzD, rfl⟩, rfl⟩ := hBij.surjOn hpU
        by_cases hzr : z ∈ closedBall (0 : ℂ) r
        · exact Or.inl ⟨pt z, mem_image_of_mem pt hzr, rfl⟩
        · exact Or.inr ⟨pt z, mem_image_of_mem pt ⟨hzD, hzr⟩, rfl⟩
      · rintro (hp | ⟨q, hqA, rfl⟩)
        · exact hC_sub_U hp
        · exact hBij.mapsTo (hA_sub_D hqA)
    -- Whichever of `W₁, W₂` does NOT contain `f '' A` yields a nonempty proper clopen set in connected `Sph`!
    have hclopen_contra : ∀ (F W : Set Sph), IsClosed F → F.Nonempty → F ⊆ (onSphere U)ᶜ →
        IsOpen W → F ⊆ W → Disjoint W (f '' A) → Disjoint W ((onSphere U)ᶜ \ F) → False := by
      intro F W hFcl hFne hFsub hWopen hFW hWA hWother
      have hF_open : IsOpen F := by
        have hFeq : F = W ∩ C_coreᶜ := by
          ext x; constructor
          · intro hxF
            exact ⟨hFW hxF, fun hxC => (hFsub hxF) (hC_sub_U hxC)⟩
          · rintro ⟨hxW, hxnotC⟩
            by_contra hxnotF
            by_cases hxU : x ∈ onSphere U
            · rw [hU_eq] at hxU
              exact hxU.elim hxnotC fun hxA => Set.disjoint_left.1 hWA hxW hxA
            · exact Set.disjoint_left.1 hWother hxW ⟨hxU, hxnotF⟩
        rw [hFeq]
        exact hWopen.inter hC_closed.isOpen_compl
      have hF_clopen : IsClopen F := ⟨hFcl, hF_open⟩
      have hF_univ : F = univ := (isClopen_iff.1 hF_clopen).resolve_left (Set.nonempty_iff_ne_empty.1 hFne)
      obtain ⟨p₀, hp₀⟩ := hRegU.2.nonempty
      have : p₀ ∈ F := hF_univ.symm ▸ mem_univ p₀
      exact hFsub this hp₀
    rcases hA_split with hAW₁ | hAW₂
    · exact hclopen_contra F₂ W₂ hF₂_cl hF₂_ne inter_subset_left hW₂ hF₂W₂
        (hWdisj.symm.mono_right hAW₁)
        (hWdisj.symm.mono_right fun x ⟨hxC, hxnot2⟩ => hF₁W₁ ⟨hxC, (hsub hxC).resolve_right fun h2 => hxnot2 ⟨hxC, h2⟩⟩)
    · exact hclopen_contra F₁ W₁ hF₁_cl hF₁_ne inter_subset_left hW₁ hF₁W₁
        (hWdisj.mono_right hAW₂)
        (hWdisj.mono_right fun x ⟨hxC, hxnot1⟩ => hF₂W₂ ⟨hxC, (hsub hxC).resolve_left fun h1 => hxnot1 ⟨hxC, h1⟩⟩)
  -- Step 3: Since `U ≠ ⊤`, `(onSphere U)ᶜ` contains both `pole` and some `pt w₀`, hence is `Nontrivial`.
  have hCompl_nontriv : (onSphere U)ᶜ.Nontrivial := by
    have hnot_univ : points U ≠ univ := fun heq => hU (TopologicalSpace.Opens.ext heq)
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, w₀ ∉ points U := by
      by_contra h
      push_neg at h
      exact hnot_univ (eq_univ_of_forall h)
    refine ⟨pole, fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h,
      pt w₀, fun ⟨w, hwU, hw⟩ => hw₀ (OnePoint.coe_injective hw ▸ hwU),
      (OnePoint.coe_ne_infty w₀).symm⟩
  -- Every connected component of connected `(onSphere U)ᶜ` equals `(onSphere U)ᶜ` itself.
  rintro A ⟨z, hz, rfl⟩
  have hcc : connectedComponentIn (onSphere U)ᶜ z = (onSphere U)ᶜ :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hCompl_conn.isPreconnected.subset_connectedComponentIn hz subset_rfl)
  rwa [hcc]

/-! ### Part 2: Deterministic double-crossing capacity lower bound (strict, zero open premises) -/

/-- **Double-crossing annulus capacity lower bound (IG.tex `prop:reconstruction`).**
If every circle `sphere y₀ ρ` (`ρ ∈ Ioo ε s₀`) meets both `K` and `(points U)ᶜ`, and `K` admits
a plateau in `U`, then `(4 * π ^ 2)⁻¹ * Real.log (s₀ / ε) ≤ capacity U K`. -/
theorem capacity_ge_of_double_crossing {U : Window} {K : Set ℂ} (y₀ : ℂ) {ε s₀ : ℝ}
    (hε : 0 < ε) (hεs : ε < s₀)
    (hK_cross : ∀ ρ ∈ Ioo ε s₀, ∃ z ∈ K, ‖z - y₀‖ = ρ)
    (hU_cross : ∀ ρ ∈ Ioo ε s₀, ∃ z ∉ points U, ‖z - y₀‖ = ρ)
    (hnonempty : ∃ g, plateau K U g 1) :
    (4 * π ^ 2)⁻¹ * Real.log (s₀ / ε) ≤ capacity U K := by
  refine le_csInf (by obtain ⟨g, hg⟩ := hnonempty; exact ⟨energy (points U) g, g, hg, rfl⟩) ?_
  rintro c ⟨g, hg, rfl⟩
  obtain ⟨hgs, hgc, hgU, V₀, _, hKV₀, hone⟩ := hg
  have hDc : Continuous (fderiv ℝ g) := hgs.continuous_fderiv (by simp)
  -- Step 1: On each circle `ρ ∈ Ioo ε s₀`, `∫_{-π}^π ρ * ‖fderiv g‖² ≥ (2π * ρ)⁻¹`.
  have hcircle : ∀ ρ ∈ Ioo ε s₀,
      ENNReal.ofReal ((2 * π * ρ)⁻¹) ≤
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ *
          ENNReal.ofReal (‖fderiv ℝ g (y₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hε.trans hρ.1
    obtain ⟨z₁, hz₁K, hz₁ρ⟩ := hK_cross ρ hρ
    obtain ⟨z₂, hz₂U, hz₂ρ⟩ := hU_cross ρ hρ
    let γ : ℝ → ℂ := fun θ => y₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let f : ℝ → ℝ := fun θ => g (γ θ)
    let df : ℝ → ℝ := fun θ =>
      fderiv ℝ g (γ θ) ((ρ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))
    have hγd : ∀ θ : ℝ, HasDerivAt γ ((ρ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := fun θ => by
      have h := ((hasDerivAt_id' (θ : ℂ)).mul_const Complex.I).cexp
      simpa only [one_mul] using (h.comp_ofReal.const_mul (ρ : ℂ)).const_add y₀
    have hfd : ∀ θ : ℝ, HasDerivAt f (df θ) θ := fun θ =>
      (hgs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (hγd θ)
    have hdf_cont : Continuous df := by
      have hγc : Continuous γ := by fun_prop
      exact (hDc.comp hγc).clm_apply (by fun_prop)
    have hdf_sq : ∀ θ : ℝ, df θ ^ 2 ≤ ρ ^ 2 * ‖fderiv ℝ g (γ θ)‖ ^ 2 := fun θ => by
      have h := (fderiv ℝ g (γ θ)).le_opNorm ((ρ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρ0, mul_one] at h
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow] at h2; linarith
    let θ₁ : ℝ := Complex.arg (z₁ - y₀)
    let θ₂ : ℝ := Complex.arg (z₂ - y₀)
    have hθ₁ : θ₁ ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hθ₂ : θ₂ ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hf₁ : f θ₁ = 1 := by
      have hγ1 : γ θ₁ = z₁ := by
        dsimp [γ, θ₁]; rw [← hz₁ρ, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
      dsimp [f]; rw [hγ1]; exact hone (hKV₀ hz₁K)
    have hf₂ : f θ₂ = 0 := by
      have hγ2 : γ θ₂ = z₂ := by
        dsimp [γ, θ₂]; rw [← hz₂ρ, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
      dsimp [f]; rw [hγ2]
      exact image_eq_zero_of_notMem_tsupport fun h => hz₂U (hgU h)
    have hFTC : (1 : ℝ) ≤ ∫ θ in Icc (-π) π, |df θ| := by
      have h1 : f θ₁ - f θ₂ = ∫ θ in θ₂..θ₁, df θ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hfd s)
          (hdf_cont.intervalIntegrable _ _)).symm
      rw [hf₁, hf₂, sub_zero] at h1
      calc (1 : ℝ) = ‖∫ θ in θ₂..θ₁, df θ‖ := by rw [← h1, Real.norm_of_nonneg zero_le_one]
        _ ≤ ∫ θ in uIoc θ₂ θ₁, ‖df θ‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ θ in Icc (-π) π, |df θ| := by
            simp only [Real.norm_eq_abs]
            exact setIntegral_mono_set hdf_cont.abs.integrableOn_Icc
              (Eventually.of_forall fun _ => abs_nonneg _)
              (uIoc_subset_uIcc.trans (uIcc_subset_Icc hθ₂ hθ₁)).eventuallyLE
    have hvol : volume (Icc (-π) π) = ENNReal.ofReal (2 * π) := by
      rw [Real.volume_Icc]; congr 1; ring
    have hCS : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * π) *
        ∫⁻ θ in Icc (-π) π, ENNReal.ofReal (df θ ^ 2) := by
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∫ θ in Icc (-π) π, |df θ|) ^ 2 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_pow (integral_nonneg fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      rw [ofReal_integral_eq_lintegral_ofReal hdf_cont.abs.integrableOn_Icc
        (Eventually.of_forall fun _ => abs_nonneg _)] at h1
      have hsq := N39_1.sq_lintegral_le (μ := volume.restrict (Icc (-π) π))
        (f := fun θ => ENNReal.ofReal |df θ|) hdf_cont.abs.measurable.ennreal_ofReal.aemeasurable
      rw [Measure.restrict_apply_univ, hvol] at hsq
      refine h1.trans (hsq.trans (le_of_eq ?_))
      rw [mul_comm]
      congr 1; refine lintegral_congr fun θ => ?_
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hIoo_eq : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (df θ ^ 2) =
        ∫⁻ θ in Icc (-π) π, ENNReal.ofReal (df θ ^ 2) := setLIntegral_congr Ioo_ae_eq_Icc
    have hstep : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * π * ρ) *
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * ENNReal.ofReal (‖fderiv ℝ g (γ θ)‖ ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        show 2 * π * ρ * ρ = 2 * π * ρ ^ 2 by ring,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π), mul_assoc,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine hCS.trans (mul_le_mul_left' ?_ _)
      rw [← hIoo_eq]
      refine setLIntegral_mono' measurableSet_Ioo fun θ _ => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg ρ)]
      exact ENNReal.ofReal_le_ofReal (hdf_sq θ)
    have h2piρ_pos : 0 < 2 * π * ρ := by positivity
    have hinv : ENNReal.ofReal ((2 * π * ρ)⁻¹) * ENNReal.ofReal (2 * π * ρ) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 h2piρ_pos.le), inv_mul_cancel₀ h2piρ_pos.ne',
        ENNReal.ofReal_one]
    calc ENNReal.ofReal ((2 * π * ρ)⁻¹)
        = ENNReal.ofReal ((2 * π * ρ)⁻¹) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal ((2 * π * ρ)⁻¹) * (ENNReal.ofReal (2 * π * ρ) *
          ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * ENNReal.ofReal (‖fderiv ℝ g (γ θ)‖ ^ 2)) :=
          mul_le_mul_left' hstep _
      _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * ENNReal.ofReal (‖fderiv ℝ g (γ θ)‖ ^ 2) := by
          rw [← mul_assoc, hinv, one_mul]
  -- Step 2: Integrate over `ρ ∈ Ioo ε s₀` via `N39_1.polar_annulus` and compare with `energy (points U) g`.
  have hlog_eq : ∫⁻ ρ in Ioo ε s₀, ENNReal.ofReal ((2 * π * ρ)⁻¹) =
      ENNReal.ofReal ((2 * π)⁻¹ * Real.log (s₀ / ε)) := by
    have hint_inv : IntegrableOn (fun ρ : ℝ => (2 * π * ρ)⁻¹) (Ioo ε s₀) := by
      have hcont : ContinuousOn (fun ρ : ℝ => (2 * π * ρ)⁻¹) (Icc ε s₀) :=
        continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun ρ hρ =>
          mul_ne_zero (by positivity) (lt_of_lt_of_le hε hρ.1).ne'
      exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ => inv_nonneg.2 (by positivity [hε.trans hρ.1]))]
    congr 1
    rw [integral_Ioo_eq_integral_Ioc, ← intervalIntegral.integral_of_le hεs.le]
    have hfun : (fun ρ : ℝ => (2 * π * ρ)⁻¹) = fun ρ => (2 * π)⁻¹ * ρ⁻¹ := by
      funext ρ; rw [mul_inv]
    rw [hfun, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hε (hε.trans hεs)]
  have hpolar := N39_1.polar_annulus y₀ hε.le (fun z => ENNReal.ofReal (‖fderiv ℝ g z‖ ^ 2))
    (ENNReal.measurable_ofReal.comp (hDc.norm.pow 2).measurable)
  have hAnn_le : ENNReal.ofReal ((2 * π)⁻¹ * Real.log (s₀ / ε)) ≤
      ∫⁻ z in {z : ℂ | ‖z - y₀‖ ∈ Ioo ε s₀}, ENNReal.ofReal (‖fderiv ℝ g z‖ ^ 2) := by
    rw [← hlog_eq, hpolar]
    exact setLIntegral_mono' measurableSet_Ioo hcircle
  have hAll_int : Integrable (fun z => ‖fderiv ℝ g z‖ ^ 2) := by
    have hcomp : HasCompactSupport (fun z => ‖fderiv ℝ g z‖ ^ 2) := by
      simpa only [sq] using (hgc.fderiv ℝ).norm.mul (hgc.fderiv ℝ).norm
    exact (hDc.norm.pow 2).integrable_of_hasCompactSupport hcomp
  have hEnergy_eq : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ g z‖ ^ 2) =
      ENNReal.ofReal (2 * π * energy (points U) g) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAll_int (ae_of_all _ fun _ => sq_nonneg _),
      N26_1.energy_eq_of_tsupport_subset hgU, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul]
  have hle_enn : ENNReal.ofReal ((2 * π)⁻¹ * Real.log (s₀ / ε)) ≤
      ENNReal.ofReal (2 * π * energy (points U) g) := by
    rw [← hEnergy_eq]
    exact hAnn_le.trans (setLIntegral_le_lintegral _ _)
  have hle_real : (2 * π)⁻¹ * Real.log (s₀ / ε) ≤ 2 * π * energy (points U) g :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (N39_1.energy_nonneg _ _))).1 hle_enn
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hdiv : (4 * π ^ 2)⁻¹ * Real.log (s₀ / ε) = ((2 * π)⁻¹ * Real.log (s₀ / ε)) / (2 * π) := by
    field_simp; ring
  rw [hdiv]
  exact (div_le_iff₀ h2pi).2 (by linarith)

/-! ### Part 3: Thick boundary implies `divergent` for every ray -/

/-- A connected set `A ⊆ Sph` meeting `pt '' ball y₀ r` and `(pt '' closedBall y₀ r)ᶜ`
must meet `pt '' sphere y₀ r`. -/
theorem exists_sphere_mem_of_sph_connected {A : Set Sph} (hA : IsConnected A) (y₀ : ℂ) {r : ℝ}
    (hr : 0 < r) (hin : ∃ p ∈ A, ∃ z ∈ ball y₀ r, p = pt z)
    (hout : ∃ p ∈ A, p ∉ pt '' closedBall y₀ r) :
    ∃ z ∈ sphere y₀ r, pt z ∈ A := by
  by_contra hno
  push_neg at hno
  let W₁ : Set Sph := pt '' ball y₀ r
  let W₂ : Set Sph := (pt '' closedBall y₀ r)ᶜ
  have hW₁ : IsOpen W₁ := OnePoint.isOpenMap_coe _ isOpen_ball
  have hW₂ : IsOpen W₂ := ((isCompact_closedBall y₀ r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hsub : A ⊆ W₁ ∪ W₂ := by
    intro p hpA
    by_cases hcl : p ∈ pt '' closedBall y₀ r
    · obtain ⟨z, hzcl, rfl⟩ := hcl
      rcases (mem_closedBall.1 hzcl).lt_or_eq with hlt | heq
      · exact Or.inl ⟨z, mem_ball.2 hlt, rfl⟩
      · exact absurd hpA (hno z (mem_sphere.2 heq))
    · exact Or.inr hcl
  have hdisj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hnot
    exact hnot ⟨z, ball_subset_closedBall hz, rfl⟩
  have hsplit := isPreconnected_iff_subset_of_disjoint_open.1 hA.isPreconnected W₁ W₂ hW₁ hW₂ hsub
    (by
      rw [Set.subset_empty_iff]
      ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, h2⟩; exact Set.disjoint_left.1 hdisj h1 h2)
  rcases hsplit with h1 | h2
  · obtain ⟨p, hpA, hpout⟩ := hout
    obtain ⟨z, hz, rfl⟩ := h1 hpA
    exact hpout ⟨z, ball_subset_closedBall hz, rfl⟩
  · obtain ⟨p, hpA, z, hz, rfl⟩ := hin
    exact h2 hpA ⟨z, ball_subset_closedBall hz, rfl⟩

/-- Deterministic divergence: if `U` has `thickBoundary U`, and `K : ℕ → Set ℂ` is a monotone
sequence of compact connected subsets of `points U` containing `z₀ ∈ points U` whose exit points
`w n ∈ K n` escape every compact subset of `points U`, then `capacity U (K n) → ∞`. -/
theorem tendsto_capacity_of_thickBoundary {U : Window} (hT : thickBoundary U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ points U) {K : ℕ → Set ℂ}
    (hmono : Monotone K)
    (hcomp : ∀ n, IsCompact (K n))
    (hconn : ∀ n, IsPreconnected (K n))
    (hsub : ∀ n, K n ⊆ points U)
    (hstart : ∀ n, z₀ ∈ K n)
    (w : ℕ → ℂ) (hwK : ∀ n, w n ∈ K n)
    (hesc : ∀ L ⊆ points U, IsCompact L → ∀ᶠ n in atTop, w n ∉ L) :
    Tendsto (fun n => capacity U (K n)) atTop atTop := by
  -- Every `K n` admits a plateau in `U` (via `N22_1.exists_seam_plateau`), so `capacity U (K n)` is monotone!
  have hplat : ∀ n, ∃ g, plateau (K n) U g 1 := fun n => by
    obtain ⟨δ, hδ, hδU⟩ := (hcomp n).exists_cthickening_subset_open U.isOpen (hsub n)
    obtain ⟨g, hg, _, _⟩ := exists_seam_plateau (hcomp n) subset_rfl (half_pos hδ)
      (by linarith : δ / 2 < δ) ((thickening_subset_cthickening δ _).trans hδU)
    exact ⟨g, hg⟩
  have hcap_mono : Monotone (fun n => capacity U (K n)) := fun m n hmn =>
    N26_1.capacity_mono (hmono hmn) (hplat n)
  -- Pass to a subsequential spherical limit `y ∈ (onSphere U)ᶜ` of `pt (w n)` in compact `Sph`.
  obtain ⟨y, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun n => pt (w n))
    (fun _ => mem_univ _)
  have hy_compl : y ∈ (onSphere U)ᶜ := by
    rintro ⟨u, huU, rfl⟩
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 U.isOpen u huU
    have hball_U : closedBall u (δ / 2) ⊆ points U :=
      (closedBall_subset_ball (by linarith)).trans hδU
    have hev1 : ∀ᶠ k in atTop, w (φ k) ∉ closedBall u (δ / 2) :=
      (hesc _ hball_U (isCompact_closedBall u (δ / 2))).comp_tendsto hφ.tendsto_atTop
    have hev2 : ∀ᶠ k in atTop, pt (w (φ k)) ∈ pt '' ball u (δ / 2) :=
      hlim.eventually ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds
        (mem_image_of_mem pt (mem_ball_self (half_pos hδ))))
    obtain ⟨k, h1, h2⟩ := (hev1.and hev2).exists
    obtain ⟨v, hv, heq⟩ := h2
    have hwv : w (φ k) = v := OnePoint.coe_injective heq.symm
    exact h1 (hwv ▸ ball_subset_closedBall hv)
  -- Let `A := connectedComponentIn (onSphere U)ᶜ y`; by `thickBoundary U`, `A` is nontrivial!
  let A : Set Sph := connectedComponentIn (onSphere U)ᶜ y
  have hA_conn : IsConnected A := ⟨⟨y, mem_connectedComponentIn hy_compl⟩, isPreconnected_connectedComponentIn⟩
  have hA_sub : A ⊆ (onSphere U)ᶜ := connectedComponentIn_subset _ _
  have hA_nt : A.Nontrivial := hT A ⟨y, hy_compl, rfl⟩
  -- Suffices to show the subsequence `k ↦ capacity U (K (φ k))` tends to `∞` (by monotonicity!).
  suffices hsub_top : Tendsto (fun k => capacity U (K (φ k))) atTop atTop by
    rw [tendsto_atTop] at hsub_top ⊢
    intro M
    obtain ⟨k, hk⟩ := hsub_top M
    exact ⟨φ k, fun n hn => (hk k le_rfl).trans (hcap_mono hn)⟩
  -- Case split on whether `y = pt y₀` (finite boundary point) or `y = pole` (`∞`).
  rcases y with _ | y₀
  · -- Case 1: `y = pole`. Pick a finite point `pt a₀ ∈ A` (`a₀ ∈ ℂ`, `a₀ ∉ points U`).
    obtain ⟨p₁, hp₁A, hp₁ne⟩ := hA_nt.exists_ne pole
    rcases p₁ with _ | a₀
    · exact absurd rfl hp₁ne
    let R₀ : ℝ := max (max ‖a₀‖ ‖z₀‖) 1 + 1
    have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
    have ha₀_in : a₀ ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball, dist_zero_right]; dsimp [R₀]; linarith [le_max_left ‖a₀‖ ‖z₀‖, le_max_left (max ‖a₀‖ ‖z₀‖) 1]
    have hz₀_in : z₀ ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball, dist_zero_right]; dsimp [R₀]; linarith [le_max_right ‖a₀‖ ‖z₀‖, le_max_left (max ‖a₀‖ ‖z₀‖) 1]
    have hnorm_top : Tendsto (fun k => ‖w (φ k)‖) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      have hopen : IsOpen (pt '' closedBall (0 : ℂ) (max M 1))ᶜ :=
        ((isCompact_closedBall (0 : ℂ) (max M 1)).image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hmem : pole ∈ (pt '' closedBall (0 : ℂ) (max M 1))ᶜ :=
        fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (hopen.mem_nhds hmem))
      refine ⟨N, fun k hk => ?_⟩
      by_contra! hlt
      exact hN k hk ⟨w (φ k), by rw [mem_closedBall, dist_zero_right]; exact hlt.le.trans (le_max_left _ _), rfl⟩
    rw [tendsto_atTop]
    intro M
    let R_tar : ℝ := max (R₀ + 1) (R₀ * Real.exp (4 * π ^ 2 * max M 0))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hnorm_top.eventually_gt_atTop R_tar)
    refine ⟨N, fun k hk => ?_⟩
    have hRk : R_tar < ‖w (φ k)‖ := hN k hk
    have hR0_lt : R₀ < ‖w (φ k)‖ := (lt_of_lt_of_le (by linarith : R₀ < R₀ + 1) (le_max_left _ _)).trans hRk
    have hK_cross : ∀ ρ ∈ Ioo R₀ ‖w (φ k)‖, ∃ z ∈ K (φ k), ‖z - 0‖ = ρ := by
      intro ρ hρ
      have himg := ((hconn (φ k)).image (fun z : ℂ => ‖z‖) continuous_norm.continuousOn).ordConnected
      have hm1 : ‖z₀‖ ∈ (fun z : ℂ => ‖z‖) '' K (φ k) := ⟨z₀, hstart (φ k), rfl⟩
      have hm2 : ‖w (φ k)‖ ∈ (fun z : ℂ => ‖z‖) '' K (φ k) := ⟨w (φ k), hwK (φ k), rfl⟩
      have hz0_lt : ‖z₀‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hz₀_in
      obtain ⟨z, hzK, hzρ⟩ := himg.out hm1 hm2 ⟨hz0_lt.le.trans hρ.1.le, hρ.2.le⟩
      exact ⟨z, hzK, by simpa using hzρ⟩
    have hU_cross : ∀ ρ ∈ Ioo R₀ ‖w (φ k)‖, ∃ z ∉ points U, ‖z - 0‖ = ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hR₀.trans hρ.1
      have ha0_lt : ‖a₀‖ < ρ := (by simpa [mem_ball, dist_zero_right] using ha₀_in : ‖a₀‖ < R₀).trans hρ.1
      obtain ⟨z, hzS, hzA⟩ := exists_sphere_mem_of_sph_connected hA_conn 0 hρ0
        ⟨pt a₀, hp₁A, a₀, by simpa [mem_ball, dist_zero_right] using ha0_lt, rfl⟩
        ⟨pole, mem_connectedComponentIn hy_compl, fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h⟩
      refine ⟨z, fun hzU => hA_sub hzA ⟨z, hzU, rfl⟩, by simpa [mem_sphere, dist_eq_norm] using hzS⟩
    have hcap := capacity_ge_of_double_crossing 0 hR₀ hR0_lt hK_cross hU_cross (hplat (φ k))
    have hlog : 4 * π ^ 2 * max M 0 ≤ Real.log (‖w (φ k)‖ / R₀) := by
      rw [Real.le_log_iff_exp_le (div_pos (hR₀.trans hR0_lt) hR₀), le_div_iff₀ hR₀, mul_comm]
      exact (le_max_right _ _).trans hRk.le
    have h4pi : (0 : ℝ) < 4 * π ^ 2 := by positivity
    calc M ≤ max M 0 := le_max_left _ _
      _ = (4 * π ^ 2)⁻¹ * (4 * π ^ 2 * max M 0) := by field_simp [h4pi.ne']
      _ ≤ (4 * π ^ 2)⁻¹ * Real.log (‖w (φ k)‖ / R₀) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 h4pi.le)
      _ ≤ capacity U (K (φ k)) := hcap
  · -- Case 2: `y = pt y₀` (finite boundary point `y₀ ∉ points U`).
    have hy₀_notU : y₀ ∉ points U := fun h => hy_compl ⟨y₀, h, rfl⟩
    have hz₀_ne : z₀ ≠ y₀ := fun h => hy₀_notU (h ▸ hz₀)
    obtain ⟨p₁, hp₁A, hp₁ne⟩ := hA_nt.exists_ne (pt y₀)
    -- Pick `s₀ > 0` strictly smaller than `‖z₀ - y₀‖` and such that `p₁ ∉ pt '' closedBall y₀ s₀`.
    have hs₀_ex : ∃ s₀ > 0, s₀ < ‖z₀ - y₀‖ ∧ p₁ ∉ pt '' closedBall y₀ s₀ := by
      rcases p₁ with _ | a₁
      · refine ⟨‖z₀ - y₀‖ / 2, half_pos (norm_sub_pos_iff.2 hz₀_ne), half_lt_self (norm_sub_pos_iff.2 hz₀_ne),
          fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h⟩
      · have ha1_ne : a₁ ≠ y₀ := fun h => hp₁ne (by rw [h])
        let s₀ : ℝ := min (‖z₀ - y₀‖ / 2) (‖a₁ - y₀‖ / 2)
        refine ⟨s₀, lt_min (half_pos (norm_sub_pos_iff.2 hz₀_ne)) (half_pos (norm_sub_pos_iff.2 ha1_ne)),
          (min_le_left _ _).trans_lt (half_lt_self (norm_sub_pos_iff.2 hz₀_ne)), ?_⟩
        rintro ⟨w', hw', heq⟩
        have hwa : w' = a₁ := OnePoint.coe_injective heq
        subst hwa
        have hle : ‖a₁ - y₀‖ ≤ s₀ := by simpa [mem_closedBall, dist_eq_norm] using hw'
        have hlt : s₀ < ‖a₁ - y₀‖ := (min_le_right _ _).trans_lt (half_lt_self (norm_sub_pos_iff.2 ha1_ne))
        linarith
    obtain ⟨s₀, hs₀, hs₀_z, hp₁_out⟩ := hs₀_ex
    have hw_tend : Tendsto (fun k => ‖w (φ k) - y₀‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => w (φ k)) atTop (𝓝 y₀) :=
        OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.1 hlim
      simpa using (h1.sub tendsto_const_nhds).norm
    rw [tendsto_atTop]
    intro M
    let ε_tar : ℝ := min (s₀ / 2) (s₀ * Real.exp (-(4 * π ^ 2 * max M 0)))
    have hε_tar : 0 < ε_tar := lt_min (half_pos hs₀) (mul_pos hs₀ (Real.exp_pos _))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw_tend.eventually (Iio_mem_nhds hε_tar))
    refine ⟨N, fun k hk => ?_⟩
    have hw_ne : w (φ k) ≠ y₀ := fun h => hy₀_notU (h ▸ hsub (φ k) (hwK (φ k)))
    set εk : ℝ := ‖w (φ k) - y₀‖
    have hεk_pos : 0 < εk := norm_sub_pos_iff.2 hw_ne
    have hεk_lt_tar : εk < ε_tar := hN k hk
    have hεk_lt_s0 : εk < s₀ := hεk_lt_tar.trans_le ((min_le_left _ _).trans (half_lt_self hs₀).le)
    have hK_cross : ∀ ρ ∈ Ioo εk s₀, ∃ z ∈ K (φ k), ‖z - y₀‖ = ρ := by
      intro ρ hρ
      have himg := ((hconn (φ k)).image (fun z : ℂ => ‖z - y₀‖)
        (continuous_id.sub continuous_const).norm.continuousOn).ordConnected
      have hm1 : εk ∈ (fun z : ℂ => ‖z - y₀‖) '' K (φ k) := ⟨w (φ k), hwK (φ k), rfl⟩
      have hm2 : ‖z₀ - y₀‖ ∈ (fun z : ℂ => ‖z - y₀‖) '' K (φ k) := ⟨z₀, hstart (φ k), rfl⟩
      exact himg.out hm1 hm2 ⟨hρ.1.le, hρ.2.le.trans hs₀_z.le⟩
    have hU_cross : ∀ ρ ∈ Ioo εk s₀, ∃ z ∉ points U, ‖z - y₀‖ = ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hεk_pos.trans hρ.1
      have hp1_out_ρ : p₁ ∉ pt '' closedBall y₀ ρ := fun ⟨w', hw', heq⟩ =>
        hp₁_out ⟨w', closedBall_subset_closedBall hρ.2.le hw', heq⟩
      obtain ⟨z, hzS, hzA⟩ := exists_sphere_mem_of_sph_connected hA_conn y₀ hρ0
        ⟨pt y₀, mem_connectedComponentIn hy_compl, y₀, mem_ball_self hρ0, rfl⟩
        ⟨p₁, hp₁A, hp1_out_ρ⟩
      refine ⟨z, fun hzU => hA_sub hzA ⟨z, hzU, rfl⟩, by simpa [mem_sphere, dist_eq_norm] using hzS⟩
    have hcap := capacity_ge_of_double_crossing y₀ hεk_pos hεk_lt_s0 hK_cross hU_cross (hplat (φ k))
    have hlog : 4 * π ^ 2 * max M 0 ≤ Real.log (s₀ / εk) := by
      rw [Real.le_log_iff_exp_le (div_pos hs₀ hεk_pos), le_div_iff₀ hεk_pos]
      have h1 : εk ≤ s₀ * Real.exp (-(4 * π ^ 2 * max M 0)) := hεk_lt_tar.le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (4 * π ^ 2 * max M 0)).le
      rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    have h4pi : (0 : ℝ) < 4 * π ^ 2 := by positivity
    calc M ≤ max M 0 := le_max_left _ _
      _ = (4 * π ^ 2)⁻¹ * (4 * π ^ 2 * max M 0) := by field_simp [h4pi.ne']
      _ ≤ (4 * π ^ 2)⁻¹ * Real.log (s₀ / εk) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 h4pi.le)
      _ ≤ capacity U (K (φ k)) := hcap

/-- Under `ProperExitPremise`, `b.U ≠ ⊤` and `thickBoundary b.U` imply `large`
(`∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i)`). -/
theorem thickBoundary_imp_large {Ω : Type} [MeasurableSpace Ω] {b : Background} {k : ℝ}
    {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hs : SameField b k P z (fun _ => θ) h γ)
    (hU : b.U ≠ ⊤) (hT : thickBoundary b.U)
    (hPrem : ∀ i, ProperExitPremise (Seed.flow k 0 0) (around b.U (z i))
      (fun w => b.m (w + z i) + θ * (Seed.flow k 0 0).σ)) :
    ∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i) := by
  let p := Seed.flow k 0 0
  haveI := hs.2.2.1
  rw [ae_all_iff]
  intro i
  have hsam := hs.2.2.2.2 i
  have hzU : z i ∈ points b.U := hsam.1
  set V : Window := around b.U (z i)
  set m_i : ℂ → ℝ := fun w => b.m (w + z i) + θ * p.σ
  have hEx : Exhausts V (exhauster V) := exhauster_spec_of_premise (hPrem i)
  have hMax : Maximal p V m_i (exhauster V) (maximal p V m_i) :=
    maximal_spec_of_premise (hPrem i)
  have hLaw : HasLawOn P (fun x => (γ x i, moveField V (z i) (θ * p.σ) (h x))) (maximal p V m_i) := by
    have hraw := hsam.2.2
    simp only [hU, ↓reduceIte] at hraw
    exact hraw
  have hV_pts : points V = (· + z i) ⁻¹' points b.U := by
    have ho : IsOpen ((· + z i) ⁻¹' points b.U) := b.U.isOpen.preimage (continuous_id.add continuous_const)
    simp only [V, around, hU, ↓reduceIte, points, win]
    exact ho.interior_eq
  -- Transfer `Ray.consistent`, `stoppedAt`, `admissibleTo`, `planeCont` from `maximal p V m_i` to `P`!
  have hRay_good : ∀ᵐ y ∂maximal p V m_i, Ray.consistent (exhauster V) y.1 ∧
      ∀ n, (y.1 n) ∈ planeCont ∧ (y.1 n).stoppedAt (exhauster V n) ∧
        (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster V n)) := by
    have hper : ∀ n, ∀ᵐ y ∂maximal p V m_i,
        (y.1 n) ∈ planeCont ∧ (y.1 n).stoppedAt (exhauster V n) ∧
          (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster V n)) := by
      intro n
      have hspec := N26_1.exitJoint_spec_of_premise (hPrem i).2.2 (hEx.1 n).1
      have hpair : ∀ᵐ q ∂exitJoint p m_i (exhauster V n) V,
          q.1 ∈ planeCont ∧ q.1.stoppedAt (exhauster V n) ∧
            q.1.admissibleTo (q.1.exitTime (exhauster V n)) := by
        filter_upwards [exit_continuous hspec, hspec.2.1] with q hcq hgq
        exact ⟨hcq, hgq.1, hgq.2.1⟩
      exact ae_of_ae_map (hMax.2.2 n).1 ((hMax.2.2 n).2.symm ▸ hpair)
    exact hMax.2.1.and (ae_all_iff.2 hper)
  have hRay_P : ∀ᵐ x ∂P, Ray.consistent (exhauster V) (γ x i) ∧
      ∀ n, (γ x i n) ∈ planeCont ∧ (γ x i n).stoppedAt (exhauster V n) ∧
        (γ x i n).admissibleTo ((γ x i n).exitTime (exhauster V n)) :=
    ae_of_ae_map hLaw.1 (hLaw.2.symm ▸ hRay_good)
  filter_upwards [hRay_P] with x ⟨hCons, hN⟩
  have hmono_Ex : Monotone (fun n => points (exhauster V n)) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hEx.1 n).2.2
  have hNested : ∀ m n, m ≤ n → (γ x i n).exitRay (exhauster V m) = γ x i m := by
    intro m n hmn
    induction n with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hmn; exact (hCons 0).1.2.2
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact (hCons (n + 1)).1.2.2
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hh := N22_1.exitRay_nested (e := γ x i (n + 1)) (V := exhauster V m)
          (O := exhauster V n) (W := exhauster V (n + 1))
          (hEx.1 m).1.1 (hEx.1 n).1.1 (hmono_Ex hmn') (hmono_Ex (Nat.le_succ n))
          (hCons (n + 1)).1 (hN (n + 1)).1.1.2 (hN (n + 1)).2.2.1.1
        rw [(hCons n).2] at hh
        exact hh.symm.trans (ih hmn')
  -- Identify `(geometries b.U z (γ x) i n).finiteTrace = (· + z i) '' ((γ x i n).trace (exitTime (exhauster V n)))`.
  let e_tr (n : ℕ) : Set ℂ := (γ x i n).trace ((γ x i n).exitTime (exhauster V n))
  have hFin_eq : ∀ n, (geometries b.U z (γ x) i n).finiteTrace = (· + z i) '' e_tr n := by
    intro n
    have hgeo := (hN n).2.2.1
    have hcode : Ray.code V (γ x i) n = (γ x i n).exitPath (exhauster V n) := rfl
    have hraw := N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo
    have htr_map : ((Ray.code V (γ x i) n).map (translate (z i))).trace =
        translate (z i) '' (Ray.code V (γ x i) n).trace := by
      have hcont_t : Continuous (translate (z i)) := N5_2.continuous_translate (z i)
      -- Direct trace formula via `ofRaw`!
      rw [hcode, PlaneRay.exitPath, hraw]
      unfold Curve.map
      rw [N15_3G1Cut.trace_ofRaw]
      -- `Curve.ofFun (translate (z i) ∘ ...)` has trace `range (translate (z i) ∘ ...) = translate (z i) '' range ...`
      have hof : (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).trace =
          range (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1) :=
        N15_3G1Cut.trace_ofRaw _
      rw [hof, ← Set.range_comp]
      have hrep_eq : ((Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).rep : unitInterval → Sph) =
          (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).rep := rfl
      have htr_rep : (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).trace =
          range (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).rep := by
        rw [← N17_2Chart.ofRaw_rep, N15_3G1Cut.trace_ofRaw]
      have htr_map' : (Curve.ofFun (translate (z i) ∘
          (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).rep)).trace =
          range (translate (z i) ∘
            (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).rep) := by
        have hcr : Continuous (translate (z i) ∘
            (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).rep) :=
          hcont_t.comp (Curve.rep _).continuous
        have hof2 := N17_2Chart.ofFun_eq (f := translate (z i) ∘
            (Curve.ofRaw (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1)).rep)
            (g := ⟨_, hcr⟩) (fun _ => rfl)
        rw [hof2, N15_3G1Cut.trace_ofRaw]; rfl
      rw [htr_map', Set.range_comp, ← htr_rep, hof, ← Set.range_comp]
    ext q
    change pt q ∈ ((Ray.code V (γ x i) n).map (translate (z i))).trace ↔ q ∈ (· + z i) '' e_tr n
    rw [htr_map, hcode, PlaneRay.exitPath, hraw, N15_3G1Cut.trace_ofRaw, range_prefixRaw]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hq⟩
      exact ⟨u, hu, OnePoint.coe_injective hq⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨pt u, mem_image_of_mem pt hu, rfl⟩
  -- Apply `tendsto_capacity_of_thickBoundary` to `K n := (geometries b.U z (γ x) i n).finiteTrace`!
  unfold divergent
  refine tendsto_capacity_of_thickBoundary hT hzU ?_ ?_ ?_ ?_ ?_
    (fun n => (γ x i n).η ((γ x i n).exitTime (exhauster V n)) + z i) ?_ ?_
  · -- Monotone
    intro m n hmn
    rw [hFin_eq m, hFin_eq n]
    refine image_mono ?_
    obtain ⟨hti_le, hti_eq, _⟩ := N22_1.stoppedAt_restrict (hEx.1 m).1.1 (hmono_Ex hmn)
      (hN n).2.1 (hN n).1.1.2 (hN n).2.2.1.1
    have hnest := hNested m n hmn
    dsimp only [e_tr]
    rw [← hnest, hti_eq]
    have htr_eq : ((γ x i n).exitRay (exhauster V m)).trace ((γ x i n).exitTime (exhauster V m)) =
        (γ x i n).trace ((γ x i n).exitTime (exhauster V m)) := by
      unfold PlaneRay.exitRay; rw [trace_absolute, min_self]
    rw [htr_eq]
    exact trace_mono _ hti_le
  · -- Compact
    intro n
    rw [hFin_eq n]
    have hgeo := (hN n).2.2.1
    have hsubV : e_tr n ⊆ closure (points (exhauster V n)) := by
      rintro q (rfl | ⟨u, hu, rfl⟩)
      · exact subset_closure (hEx.1 n).1.1
      · rcases hu.lt_or_eq with hlt | rfl
        · exact subset_closure ((hN n).2.1.2.1 u hlt)
        · have hlim := (hgeo.2.2.1 _ le_rfl).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
          exact mem_closure_of_tendsto hlim
            (eventually_nhdsWithin_of_forall fun u hu => (hN n).2.1.2.1 u hu)
    have hcomp_tr : IsCompact (e_tr n) :=
      (hEx.1 n).1.2.2.1.of_isClosed_subset (isClosed_trace _ _ hgeo.1 hgeo.2.2.1) hsubV
    exact hcomp_tr.image (continuous_id.add continuous_const)
  · -- Preconnected
    intro n
    rw [hFin_eq n]
    have hgeo := (hN n).2.2.1
    have hraw_img : pt '' e_tr n = range (prefixRaw (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n)) hgeo.2.2.1 hgeo.1) :=
      (range_prefixRaw _ _ _ _ _).symm
    have hpc_tr : IsPreconnected (e_tr n) := by
      have hpc_I : IsPreconnected (univ : Set unitInterval) := isPreconnected_univ
      have himg : (prefixParam (γ x i n).η 0 ((γ x i n).exitTime (exhauster V n))) '' univ = e_tr n := by
        rw [image_univ]
        ext q
        have := congrArg (fun S : Set Sph => pt q ∈ S) hraw_img
        simpa [OnePoint.coe_injective.mem_set_image, prefixRaw] using this.symm
      rw [← himg]
      exact hpc_I.image _ ((N30_1PrefixParts.continuousOn_prefixParam hgeo.2.2.1 hgeo.1).comp_continuous
        continuous_subtype_val (fun u => u.2)).continuousOn
    exact hpc_tr.image (· + z i) (continuous_id.add continuous_const).continuousOn
  · -- Subset of `points b.U`
    intro n
    rw [hFin_eq n]
    rintro _ ⟨q, hq, rfl⟩
    have hgeo := (hN n).2.2.1
    have hsubV : e_tr n ⊆ closure (points (exhauster V n)) := by
      rintro q' (rfl | ⟨u, hu, rfl⟩)
      · exact subset_closure (hEx.1 n).1.1
      · rcases hu.lt_or_eq with hlt | rfl
        · exact subset_closure ((hN n).2.1.2.1 u hlt)
        · have hlim := (hgeo.2.2.1 _ le_rfl).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
          exact mem_closure_of_tendsto hlim
            (eventually_nhdsWithin_of_forall fun u hu => (hN n).2.1.2.1 u hu)
    have hqV : q ∈ points V := (hEx.1 n).1.2.2.2 (hsubV hq)
    rwa [hV_pts] at hqV
  · -- Contains `z i`
    intro n
    rw [hFin_eq n]
    exact ⟨0, Or.inl rfl, by simp⟩
  · -- Exit point lies in `K n`
    intro n
    rw [hFin_eq n]
    exact ⟨(γ x i n).η ((γ x i n).exitTime (exhauster V n)),
      Or.inr ⟨(γ x i n).exitTime (exhauster V n), le_rfl, rfl⟩, rfl⟩
  · -- Exit point escapes every compact `L ⊆ points b.U`
    intro L hLU hLcomp
    let L' : Set ℂ := (· + z i) ⁻¹' L
    have hL'_comp : IsCompact L' := (Homeomorph.addRight (z i)).isCompact_preimage.2 hLcomp
    have hL'_sub : L' ⊆ ⋃ n, points (exhauster V n) := by
      rw [hEx.2, hV_pts]
      exact fun q hq => hLU hq
    obtain ⟨t, ht⟩ := hL'_comp.elim_finite_subcover (fun n => points (exhauster V n))
      (fun n => (exhauster V n).isOpen) hL'_sub
    let N : ℕ := t.sup id
    refine eventually_atTop.2 ⟨N, fun n hn hmem => ?_⟩
    obtain ⟨m, hm, hqm⟩ := mem_iUnion₂.1 (ht hmem)
    have hmn : m ≤ n := (Finset.le_sup (f := id) hm).trans hn
    have hqin : (γ x i n).η ((γ x i n).exitTime (exhauster V n)) ∈ points (exhauster V n) :=
      hmono_Ex hmn hqm
    exact (hN n).2.1.1 hqin

end IGBlueprint.Lib.N26_3
