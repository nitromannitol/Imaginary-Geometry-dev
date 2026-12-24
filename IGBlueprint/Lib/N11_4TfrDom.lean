import QuantumZipper.Proofs.Complex.TopoEilenberg
import InteractingSLE.WangWu.ChamberJordan

/-! # Node 11.4, the middle comparison: injective continuous maps of plane regions are open

Invariance of domain in the plane, from the Jordan curve theorem and the criterion of Eilenberg: the image of a closed disc does not separate the plane,
because every function without zeros on it has a logarithm; so the image of the open disc is the inside of the image of the circle. -/

set_option autoImplicit false
open Set Filter Topology Metric Bornology
open QuantumZipper.CA.Topo InteractingSLE.WangWu LQGMetric.JordanMap

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfr

variable {U : Set ℂ} {Q : ℂ → ℂ} {a : ℂ} {r : ℝ}

/-- An injective continuous map of a compact set has a continuous inverse. -/
theorem inv_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X] {f : X → Y} {T : Set X}
    (hT : IsCompact T) (hf : ContinuousOn f T) (hi : InjOn f T) : ContinuousOn (Function.invFunOn f T) (f '' T) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (T ∩ C), ((hT.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem h2, h1⟩, Function.invFunOn_eq h2⟩, h2⟩
  · rintro ⟨⟨u, ⟨h1, h2⟩, rfl⟩, h3⟩
    refine ⟨?_, h3⟩
    show Function.invFunOn f T (f u) ∈ C
    rwa [hi.leftInvOn_invFunOn h1]

/-- A continuous function without zeros on a convex open set has a logarithm. -/
theorem convex_log {V : Set ℂ} (hV : Convex ℝ V) (hn : V.Nonempty) (hO : IsOpen V) {g : ℂ → ℂ} (hg : ContinuousOn g V) (h0 : ∀ z ∈ V, g z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L V ∧ ∀ z ∈ V, Complex.exp (L z) = g z := by
  have : ContractibleSpace V := hV.contractibleSpace hn
  have hs : IsSimplyConnected V := inferInstanceAs (SimplyConnectedSpace V)
  obtain ⟨L, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hO hg (fun ⟨z, hz, e⟩ => h0 z hz e)
  exact ⟨L, h1, h2⟩

/-- The image of a closed disc does not separate the plane. -/
theorem disc_compl (hU : IsOpen U) (hQ : ContinuousOn Q U) (hi : InjOn Q U) (hr : 0 ≤ r) (hB : closedBall a r ⊆ U) :
    IsPreconnected (Q '' closedBall a r)ᶜ := by
  have hc : IsCompact (Q '' closedBall a r) := (isCompact_closedBall a r).image_of_continuousOn (hQ.mono hB)
  rcases eq_empty_or_nonempty (Q '' closedBall a r)ᶜ with h | ⟨p, hp⟩
  · rw [h]; exact isPreconnected_empty
  have key : (Q '' closedBall a r)ᶜ ⊆ connectedComponentIn (Q '' closedBall a r)ᶜ p := by
    intro q hq
    refine not_separates_of_hasLogOn hc hp hq ?_
    have hW : IsOpen (U ∩ Q ⁻¹' ({p, q} : Set ℂ)ᶜ) :=
      hQ.isOpen_inter_preimage hU (Set.toFinite {p, q}).isClosed.isOpen_compl
    have hs : closedBall a r ⊆ U ∩ Q ⁻¹' ({p, q} : Set ℂ)ᶜ := fun z hz => ⟨hB hz, by
      rintro (h | h)
      · exact hp ⟨z, hz, h⟩
      · exact hq ⟨z, hz, h⟩⟩
    obtain ⟨δ, δ0, hδ⟩ := (isCompact_closedBall a r).exists_thickening_subset_open hW hs
    have hV := ((convex_closedBall a r).thickening δ)
    have hsub : closedBall a r ⊆ thickening δ (closedBall a r) := self_subset_thickening δ0 _
    obtain ⟨L, h1, h2⟩ := convex_log (g := fun z => (Q z - p) / (Q z - q)) hV ⟨a, hsub (mem_closedBall_self hr)⟩ isOpen_thickening
      (((hQ.mono fun z hz => (hδ hz).1).sub continuousOn_const).div ((hQ.mono fun z hz => (hδ hz).1).sub continuousOn_const)
        fun z hz e => (hδ hz).2 (Or.inr (sub_eq_zero.1 e)))
      (fun z hz => div_ne_zero (fun e => (hδ hz).2 (Or.inl (sub_eq_zero.1 e))) (fun e => (hδ hz).2 (Or.inr (sub_eq_zero.1 e))))
    -- the inverse of the map on the closed disc
    have hinv : ContinuousOn (Function.invFunOn Q (closedBall a r)) (Q '' closedBall a r) := by
      exact inv_cont (isCompact_closedBall a r) (hQ.mono hB) (hi.mono hB)
    refine ⟨fun z => L (Function.invFunOn Q (closedBall a r) z), h1.comp hinv ?_, ?_⟩
    · intro z hz
      exact hsub (Function.invFunOn_mem hz)
    · intro z hz
      have := h2 _ (hsub (Function.invFunOn_mem hz))
      rw [this, Function.invFunOn_eq hz]
  have h := isPreconnected_connectedComponentIn (F := (Q '' closedBall a r)ᶜ) (x := p)
  rwa [(connectedComponentIn_subset _ _).antisymm key] at h

/-- The image of an open disc is the inside of the image of the circle. -/
theorem disc_image (hU : IsOpen U) (hQ : ContinuousOn Q U) (hi : InjOn Q U) (hr : 0 < r) (hB : closedBall a r ⊆ U) :
    IsJordanCurve (Q '' sphere a r) ∧ Q '' ball a r = jordanIn (Q '' sphere a r) := by
  have hSU : sphere a r ⊆ U := sphere_subset_closedBall.trans hB
  have hJ : IsJordanCurve (Q '' sphere a r) := by
    have hm : ∀ z ∈ sphere (0 : ℂ) 1, a + r * z ∈ sphere a r := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨fun z => Q (a + r * z), (hQ.mono hSU).comp (by fun_prop) hm, fun x hx y hy e => ?_, ?_⟩
    · have := hi (hSU (hm x hx)) (hSU (hm y hy)) e
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel this)
    · ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, hm z hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        refine ⟨(z - a) / r, ?_, ?_⟩
        · rw [mem_sphere_iff_norm] at hz
          rw [mem_sphere_zero_iff_norm, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
        · show Q (a + r * ((z - a) / r)) = Q z
          rw [mul_div_cancel₀ _ h0, add_sub_cancel]
  refine ⟨hJ, ?_⟩
  have hs := JordanSides hJ
  have hin : jordanIn (Q '' sphere a r) ⊆ Q '' ball a r := by
    intro p hp
    by_contra h
    have hp' : p ∈ (Q '' closedBall a r)ᶜ := by
      rintro ⟨z, hz, e⟩
      rcases (mem_closedBall.1 hz).lt_or_eq with h1 | h1
      · exact h ⟨z, h1, e⟩
      · exact hp.1 ⟨z, h1, e⟩
    have hc : IsCompact (Q '' closedBall a r) := (isCompact_closedBall a r).image_of_continuousOn (hQ.mono hB)
    have hb : ¬ IsBounded (Q '' closedBall a r)ᶜ := fun k => by
      have := hc.isBounded.union k
      rw [union_compl_self] at this
      exact NoncompactSpace.noncompact_univ (isCompact_of_isClosed_isBounded isClosed_univ this)
    exact (subset_jordanOut_of_isPreconnected (disc_compl hU hQ hi hr.le hB) hb
      (disjoint_compl_left.mono_right (image_mono sphere_subset_closedBall)) hp').2 hp.2
  refine Subset.antisymm ?_ hin
  have hd : Disjoint (Q '' ball a r) (Q '' sphere a r) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have := hi (hSU hw) (hB (ball_subset_closedBall hz)) e
    rw [this] at hw
    exact (mem_ball.1 hz).ne hw
  obtain ⟨p, hp⟩ := hs.2.2.2.1
  exact IsPreconnected.subset_jordanIn hJ
    ((convex_ball a r).isPreconnected.image _ (hQ.mono (ball_subset_closedBall.trans hB))) hd ⟨p, hin hp, hp⟩

/-- **Invariance of domain in the plane.** -/
theorem isOpen_image (hU : IsOpen U) (hQ : ContinuousOn Q U) (hi : InjOn Q U) : IsOpen (Q '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  obtain ⟨hJ, e⟩ := disc_image hU hQ hi hr hB
  have := (isOpen_jordanIn hJ).mem_nhds (e ▸ mem_image_of_mem Q (mem_ball_self hr))
  exact mem_of_superset this (e ▸ image_mono (ball_subset_closedBall.trans hB))

end IGBlueprint.Lib.N11_4Tfr
