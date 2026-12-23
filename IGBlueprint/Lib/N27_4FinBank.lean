import IGBlueprint.Lib.N5_3FinDisk
import IGBlueprint.Lib.N3_2ChartUnique
import IGBlueprint.Lib.N30_1DiskFiber
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N1_1Access

/-!
# Node 27.4: a conformal map onto a side of a proper simple line

Let `σ` be a proper simple line in the plane and let `W` be continuous on the closed half-plane,
conformal on the half-plane, with image off `σ`, and proper, with real values on `σ`. Then `W` is
injective on the closed half-plane (`bank_inj`), and on the real line it is a monotone change of
parameter of `σ` (`bank_param`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open QuantumZipper (Hbar)
open QuantumZipper.CA (cayley cayleyInv)

/-- The hypotheses on the map and the line. -/
structure Banked (W : ℂ → ℂ) (σ : ℝ → ℂ) : Prop where
  cont : ContinuousOn W Hbar
  hol : DifferentiableOn ℂ W QuantumZipper.H
  inj : InjOn W QuantumZipper.H
  far : Tendsto (fun z => ‖W z‖) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop
  line : Continuous σ
  simple : Function.Injective σ
  proper : Tendsto (fun t => ‖σ t‖) (cocompact ℝ) atTop
  off : ∀ z ∈ QuantumZipper.H, W z ∉ range σ
  bd : ∀ x : ℝ, W x ∈ range σ

variable {W : ℂ → ℂ} {σ : ℝ → ℂ}

/-- The map of the sphere. -/
def ballMap (W : ℂ → ℂ) (x : Sph) : Sph := x.elim pole fun z => pt (W z)

theorem ballMap_pt (z : ℂ) : ballMap W (pt z) = pt (W z) := rfl

theorem ballMap_cont (h : Banked W σ) : ContinuousOn (ballMap W) (closure half) := by
  intro x hx
  rcases N1_1.mem_cl_cases hx with rfl | ⟨z, hz, rfl⟩
  · show Tendsto (ballMap W) (𝓝[closure half] pole) (𝓝 pole)
    have h1 : Tendsto (fun z => pt (W z)) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (𝓝 pole) :=
      N1_1.tendsto_pole_of_norm h.far
    have h2 : 𝓝[closure half] pole ≤
        (Bornology.cobounded ℂ ⊓ 𝓟 Hbar).map pt ⊔ pure pole := by
      intro S hS
      rw [mem_sup, mem_map, mem_pure] at hS
      obtain ⟨hS1, hS2⟩ := hS
      rw [mem_inf_principal, Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at hS1
      have h3 : insert pole (pt '' {z | z ∈ Hbar → z ∈ pt ⁻¹' S}) ∈ 𝓝 pole := by
        show _ ∈ 𝓝 (OnePoint.infty : OnePoint ℂ)
        rw [OnePoint.nhds_infty_eq, mem_sup, mem_map, mem_pure]
        exact ⟨mem_of_superset hS1 fun z hz => Or.inr ⟨z, hz, rfl⟩, mem_insert _ _⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with y hy hy2
      rcases hy with rfl | ⟨z, hz, rfl⟩
      · exact hS2
      · exact hz (N1_1.mem_closure_half hy2)
    refine Tendsto.mono_left ?_ h2
    refine tendsto_sup.2 ⟨tendsto_map'_iff.2 h1, ?_⟩
    exact tendsto_pure_nhds (ballMap W) pole
  · have h1 : ContinuousWithinAt (fun z => pt (W z)) Hbar z :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (h.cont z hz)
    show Tendsto (ballMap W) (𝓝[closure half] (pt z)) (𝓝 (pt (W z)))
    have h2 : 𝓝[closure half] (pt z) ≤ (𝓝[Hbar] z).map pt := by
      intro S hS
      rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hS
      obtain ⟨U, hU, hUS⟩ := hS
      have h3 : pt '' U ∈ 𝓝 (pt z) := OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with y hy hy2
      obtain ⟨w, hw, rfl⟩ := hy
      exact hUS ⟨hw, N1_1.mem_closure_half hy2⟩
    have h4 : Tendsto (ballMap W) ((𝓝[Hbar] z).map pt) (𝓝 (pt (W z))) := by
      rw [tendsto_map'_iff]; exact h1
    exact h4.mono_left h2

/-- The closed line with its point at infinity. -/
def closedLine (σ : ℝ → ℂ) : Set Sph := insert pole (pt '' range σ)

theorem pole_mem_ray {S : Set ℝ} {l : Filter ℝ} [NeBot l] (hl : S ∈ l) (h : l ≤ cocompact ℝ)
    (hσ : Tendsto (fun t => ‖σ t‖) (cocompact ℝ) atTop) :
    pole ∈ closure ((fun t => pt (σ t)) '' S) :=
  mem_closure_of_tendsto (N1_1.tendsto_pole_of_norm (hσ.mono_left h))
    (mem_of_superset hl fun t ht => ⟨t, ht, rfl⟩)

theorem preconnected_ray (hc : Continuous σ) {S : Set ℝ} (hS : IsPreconnected S)
    {l : Filter ℝ} [NeBot l] (hl : S ∈ l) (h : l ≤ cocompact ℝ)
    (hσ : Tendsto (fun t => ‖σ t‖) (cocompact ℝ) atTop) :
    IsPreconnected (insert pole ((fun t => pt (σ t)) '' S)) :=
  (hS.image _ (OnePoint.continuous_coe.comp hc).continuousOn).subset_closure (subset_insert _ _)
    (insert_subset (pole_mem_ray hl h hσ) subset_closure)

theorem closedLine_diff (h : Banked W σ) {q : Sph} (hq : q ∈ closedLine σ) :
    IsConnected (closedLine σ \ {q}) := by
  have hcp : Continuous fun t => pt (σ t) := OnePoint.continuous_coe.comp h.line
  rcases hq with rfl | ⟨_, ⟨t, rfl⟩, rfl⟩
  · have e : closedLine σ \ {pole} = range fun t => pt (σ t) := by
      ext y
      constructor
      · rintro ⟨rfl | ⟨_, ⟨t, rfl⟩, rfl⟩, h2⟩
        · exact absurd rfl h2
        · exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨Or.inr ⟨_, ⟨t, rfl⟩, rfl⟩, OnePoint.coe_ne_infty _⟩
    rw [e]
    exact isConnected_range hcp
  · have hi : Function.Injective fun t => pt (σ t) := OnePoint.coe_injective.comp h.simple
    have e : closedLine σ \ {pt (σ t)} =
        insert pole ((fun t => pt (σ t)) '' Iio t) ∪ insert pole ((fun t => pt (σ t)) '' Ioi t) := by
      ext y
      constructor
      · rintro ⟨rfl | ⟨_, ⟨s, rfl⟩, rfl⟩, h2⟩
        · exact Or.inl (mem_insert _ _)
        · rcases lt_trichotomy s t with h3 | h3 | h3
          · exact Or.inl (Or.inr ⟨s, h3, rfl⟩)
          · exact absurd (congrArg (fun t => pt (σ t)) h3) h2
          · exact Or.inr (Or.inr ⟨s, h3, rfl⟩)
      · have aux : ∀ s ≠ t, pt (σ s) ∈ closedLine σ \ {pt (σ t)} := fun s hs =>
          ⟨Or.inr ⟨_, ⟨s, rfl⟩, rfl⟩, fun h4 => hs (hi h4)⟩
        have aux2 : pole ∈ closedLine σ \ {pt (σ t)} :=
          ⟨mem_insert _ _, fun h4 => OnePoint.coe_ne_infty _ (Eq.symm h4)⟩
        rintro ((rfl | ⟨s, hs, rfl⟩) | (rfl | ⟨s, hs, rfl⟩))
        · exact aux2
        · exact aux s (ne_of_lt hs)
        · exact aux2
        · exact aux s (ne_of_gt hs)
    rw [e]
    refine ⟨⟨pole, Or.inl (mem_insert _ _)⟩, IsPreconnected.union pole (mem_insert _ _)
      (mem_insert _ _) ?_ ?_⟩
    · exact preconnected_ray h.line isPreconnected_Iio (Iio_mem_atBot t) atBot_le_cocompact h.proper
    · exact preconnected_ray h.line isPreconnected_Ioi (Ioi_mem_atTop t) atTop_le_cocompact h.proper

theorem closedLine_closed (h : Banked W σ) : IsClosed (closedLine σ) := by
  have h1 : Tendsto σ (coclosedCompact ℝ) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact tendsto_norm_atTop_iff_cobounded.1 h.proper
  have h2 : Continuous (OnePoint.map σ) := OnePoint.continuous_map h.line h1
  have e : closedLine σ = range (OnePoint.map σ) := by
    ext y
    constructor
    · rintro (rfl | ⟨_, ⟨t, rfl⟩, rfl⟩)
      · exact ⟨OnePoint.infty, rfl⟩
      · exact ⟨OnePoint.some t, rfl⟩
    · rintro ⟨x, rfl⟩
      induction x using OnePoint.rec with
      | infty => exact mem_insert _ _
      | coe t => exact Or.inr ⟨_, ⟨t, rfl⟩, rfl⟩
  rw [e]
  exact (isCompact_range h2).isClosed

/-- **The map is injective up to the boundary.** -/
theorem bank_inj (h : Banked W σ) : InjOn W Hbar := by
  have hfc := ballMap_cont h
  set f := ballMap W with hf
  set F := closedLine σ with hF
  have hUo : IsOpen (pt '' (W '' QuantumZipper.H)) :=
    OnePoint.isOpenMap_coe _ (N3_2.open_upper_image h.hol h.inj)
  have hUe : f '' half = pt '' (W '' QuantumZipper.H) := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hhalf : IsConnected half := by
    have : IsConnected QuantumZipper.H :=
      ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
    exact this.image _ OnePoint.continuous_coe.continuousOn
  have hU : IsRegion (f '' half) := ⟨hUe ▸ hUo, hhalf.image _ (hfc.mono subset_closure)⟩
  have hoff : ∀ x ∈ half, f x ∉ F := by
    rintro _ ⟨z, hz, rfl⟩ (h1 | ⟨w, hw, h1⟩)
    · exact OnePoint.coe_ne_infty _ h1
    · exact h.off z hz (OnePoint.coe_injective h1 ▸ hw)
  have hbd : ∀ x ∈ closure half, x ∉ half → f x ∈ F := by
    intro x hx hn
    rcases N1_1.mem_cl_cases hx with rfl | ⟨z, hz, rfl⟩
    · exact mem_insert _ _
    · have hz0 : z.im = 0 := by
        rcases hz.lt_or_eq with h1 | h1
        · exact absurd ⟨z, h1, rfl⟩ hn
        · exact h1.symm
      have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz0])
      rw [this]
      exact Or.inr ⟨_, h.bd z.re, rfl⟩
  have hfr : frontier (f '' half) ⊆ F := by
    intro y hy
    have h1 : y ∈ f '' closure half := by
      have hcl : IsClosed (f '' closure half) :=
        (isClosed_closure.isCompact.image_of_continuousOn hfc).isClosed
      exact closure_minimal (image_mono subset_closure) hcl hy.1
    obtain ⟨x, hx, rfl⟩ := h1
    refine hbd x hx fun hxh => hy.2 ?_
    rw [hU.1.interior_eq]
    exact ⟨x, hxh, rfl⟩
  have hcomp : IsComp Fᶜ (f '' half) :=
    N30_1DiskFiber.isComp_compl_of_frontier_subset hU
      (disjoint_left.2 (by rintro _ ⟨x, hx, rfl⟩; exact hoff x hx)) hfr
  set g : SphereMap := fun x => f (ofRound (value x)) with hg
  have hgpt : ∀ z, g (pt z) = f (ofRound z) := fun z => rfl
  have hgc : ContinuousOn g (closure disc) := by
    rw [N76.closure_disc]
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousOn (f ∘ ofRound) (closedBall (0 : ℂ) 1) :=
      hfc.comp continuousOn_ofRound fun z hz => ofRound_mem (mem_closedBall_zero_iff.1 hz)
    have h2 : Tendsto value (𝓝[pt '' closedBall (0 : ℂ) 1] (pt z)) (𝓝[closedBall (0 : ℂ) 1] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(N74_1Full.continuousAt_value' z).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact hw
    exact (h1 z hz).tendsto.comp h2
  have hext : Extended g disc (f '' half) := by
    refine ⟨⟨SphereRiemann.isRegion_disc, hU, ⟨?_, ?_, ?_⟩, hgc.mono subset_closure, ?_⟩, hgc⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ofRound_mem_half hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      obtain ⟨z', hz', e1⟩ := ofRound_mem_half hz
      obtain ⟨w', hw', e2⟩ := ofRound_mem_half hw
      rw [hgpt, hgpt, ← e1, ← e2] at he
      have h3 := h.inj hz' hw' (OnePoint.coe_injective he)
      rw [h3, e2] at e1
      rw [← toRound_ofRound z, ← toRound_ofRound w, e1]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨pt (toRound x), ⟨_, toRound_mem_ball hx, rfl⟩, ?_⟩
      rw [hgpt, ofRound_toRound (subset_closure hx)]
    · rintro z hz -
      have hz' : z ∈ ball (0 : ℂ) 1 := by
        obtain ⟨w, hw, he⟩ := hz; rwa [← OnePoint.coe_injective he]
      have hne : z ≠ 1 := by rintro rfl; simp at hz'
      have h1 : DifferentiableAt ℂ (W ∘ cayleyInv) z :=
        ((h.hol _ (QuantumZipper.CA.cayleyInv_mem_H hz')).differentiableAt
          (QuantumZipper.isOpen_H.mem_nhds (QuantumZipper.CA.cayleyInv_mem_H hz'))).comp z
          (QuantumZipper.CA.differentiableAt_cayleyInv hne)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz'] with w hw
      show value (f (ofRound w)) = W (cayleyInv w)
      rw [ofRound_ball hw]
      rfl
  -- injectivity on the circle
  have hcirc : ∀ x ∈ closure half, x ∉ half → ‖toRound x‖ = 1 := by
    intro x hx hn
    rcases N1_1.mem_cl_cases hx with rfl | ⟨z, hz, rfl⟩
    · rw [toRound_pole, norm_one]
    · have hz0 : z.im = 0 := by
        rcases hz.lt_or_eq with h1 | h1
        · exact absurd ⟨z, h1, rfl⟩ hn
        · exact h1.symm
      have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz0])
      rw [this]
      exact norm_real_round z.re
  have hone : ∀ x ∈ closure half, x ∉ half → ∀ y ∈ closure half, y ∉ half → f x = f y → x = y := by
    intro x hx hxn y hy hyn he
    have hq : f x ∈ F := hbd x hx hxn
    have hs : componentsOf (F \ {f x}) = {F \ {f x}} :=
      N20_2.componentsOf_eq_singleton (closedLine_diff h hq)
    have hle := SectorSeparation.accesses_le (closedLine_closed h) hcomp hext (f x)
      (by rw [hs]; exact finite_singleton _)
    rw [hs, encard_singleton] at hle
    have m1 : pt (toRound x) ∈ accesses g (f x) :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 (hcirc x hx hxn), rfl⟩, by rw [hgpt, ofRound_toRound hx]⟩
    have m2 : pt (toRound y) ∈ accesses g (f x) :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 (hcirc y hy hyn), rfl⟩, by rw [hgpt, ofRound_toRound hy, he]⟩
    have h3 := encard_le_one_iff.1 hle _ _ m1 m2
    exact injOn_toRound hx hy (OnePoint.coe_injective h3)
  intro z hz w hw he
  have he' : f (pt z) = f (pt w) := congrArg pt he
  have hz' := N6_1.pt_mem_closure_half' hz
  have hw' := N6_1.pt_mem_closure_half' hw
  by_cases h1 : pt z ∈ half <;> by_cases h2 : pt w ∈ half
  · obtain ⟨z', a1, b1⟩ := h1
    obtain ⟨w', a2, b2⟩ := h2
    rw [← OnePoint.coe_injective b1, ← OnePoint.coe_injective b2] at he ⊢
    exact h.inj a1 a2 he
  · exact absurd (he' ▸ hbd _ hw' h2) (hoff _ h1)
  · exact absurd (he' ▸ hbd _ hz' h1) (hoff _ h2)
  · exact OnePoint.coe_injective (hone _ hz' h1 _ hw' h2 he')

/-- **The boundary values are a monotone change of parameter of the line.** -/
theorem bank_param (h : Banked W σ) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (StrictMono u ∨ StrictAnti u) ∧ ∀ x : ℝ, W x = σ (u x) := by
  have hemb : Topology.IsClosedEmbedding σ := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap h.line h.simple ?_
    refine (isProperMap_iff_tendsto_cocompact.2 ⟨h.line, ?_⟩).isClosedMap
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact tendsto_norm_atTop_iff_cobounded.1 h.proper
  choose u hu using h.bd
  have hWc : Continuous fun x : ℝ => W x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ContinuousOn (fun x : ℝ => W x) univ :=
      h.cont.comp Complex.continuous_ofReal.continuousOn fun x _ => by
        show (0 : ℝ) ≤ ((x : ℂ)).im; simp
    exact h1.continuousAt univ_mem
  have huc : Continuous u := by
    refine hemb.isInducing.continuous_iff.2 ?_
    exact hWc.congr fun x => (hu x).symm
  have hui : Function.Injective u := by
    intro x y hxy
    have h1 : W x = W y := by rw [← hu x, ← hu y, hxy]
    have h2 := bank_inj h (show (0 : ℝ) ≤ ((x : ℂ)).im by simp) (show (0 : ℝ) ≤ ((y : ℂ)).im by simp) h1
    exact_mod_cast h2
  exact ⟨u, huc, huc.strictMono_of_inj hui, fun x => (hu x).symm⟩

end IGBlueprint.Lib.N27_4Fin
