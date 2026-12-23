import IGBlueprint.Lib.N64_5FinWek
import IGBlueprint.Lib.N57_2FinOcc
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 64.7: a half ball at the boundary of a Jordan domain (deterministic)

`cover_side`: a map of a half ball into a Jordan domain `U` which is holomorphic and injective, continuous up to the diameter, and sends the diameter into the
boundary of `U`, covers all of `U` near the image of the centre (Schwarz reflection in the chart of `U`, and the open mapping theorem).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib

/-- **The inverse of an injective map of a compact set is continuous.** -/
theorem inv_cont {α β : Type} [TopologicalSpace α] [Nonempty α] [TopologicalSpace β] [T2Space β] {f : α → β} {K : Set α} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) : ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, k, hk, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hk] at h1
    exact ⟨⟨k, ⟨hk, h1⟩, rfl⟩, k, hk, rfl⟩
  · rintro ⟨⟨k, ⟨hk, h1⟩, rfl⟩, h2⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hk]; exact h1, h2⟩

theorem cont_value {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  rw [← N59_2Fin.pt_value hx]; exact N59_2Fin.continuousAt_value

variable {f : SphereMap} {U : Region} {x y : Sph} {Φ : ℂ → Sph} {y₀ δ τ₀ : ℝ}

/-- **A half ball at the boundary covers the domain near the image of its centre.** -/
theorem cover_side (hf : StripChart f U x y) (hU : pole ∉ U) (hδ : 0 < δ) (hc : ContinuousOn Φ (QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ))
    (hd : ∀ z ∈ QuantumZipper.H ∩ ball (y₀ : ℂ) δ, Φ z ∈ U ∧ DifferentiableAt ℂ (fun w => value (Φ w)) z)
    (hi : InjOn Φ (QuantumZipper.H ∩ ball (y₀ : ℂ) δ)) (hr : ∀ z ∈ ball (y₀ : ℂ) δ, z.im = 0 → Φ z ∈ frontier U)
    (hp : ∀ z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ, Φ z ≠ y) (h0 : Φ y₀ = f (realPt τ₀)) :
    ∃ O, IsOpen O ∧ Φ y₀ ∈ O ∧ O ∩ U ⊆ Φ '' (QuantumZipper.H ∩ ball (y₀ : ℂ) δ) := by
  obtain ⟨e1, e2, e3⟩ := N38_1Fin.frontier_strip hf
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hfi : InjOn f (closure half) := hf.2
  set m := Function.invFunOn f (closure half) with hm
  have hmc : ContinuousOn m (closure U) := e2 ▸ inv_cont hK hfc hfi
  have hml : ∀ k ∈ closure half, m (f k) = k := fun k hk => hfi.leftInvOn_invFunOn hk
  have hmr : ∀ p ∈ closure U, m p ∈ closure half ∧ f (m p) = p := fun p hp' => by
    rw [e2] at hp'; obtain ⟨k, hk, rfl⟩ := hp'
    rw [hml k hk]; exact ⟨hk, rfl⟩
  have hB : ∀ z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ, 0 < z.im ∨ z.im = 0 := fun z hz => (lt_or_eq_of_le hz.1).imp id Eq.symm
  have hcl : ∀ z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ, Φ z ∈ closure U := fun z hz => (hB z hz).elim
    (fun h => subset_closure (hd z ⟨h, hz.2⟩).1) fun h => frontier_subset_closure (hr z hz.2 h)
  have hmp : ∀ z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ, m (Φ z) ≠ pole := fun z hz h => hp z hz (by
    rw [← (hmr _ (hcl z hz)).2, h]; exact hf.1.2.2)
  set g : ℂ → ℂ := fun z => value (m (Φ z)) with hg
  have hgp : ∀ z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ, pt (g z) = m (Φ z) := fun z hz => N59_2Fin.pt_value (hmp z hz)
  have hgc : ContinuousOn g (QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := value) (f := m ∘ Φ) (cont_value (hmp z hz)) ((hmc _ (hcl z hz)).comp (hc z hz) hcl)
  have hgH : ∀ z ∈ QuantumZipper.H ∩ ball (y₀ : ℂ) δ, 0 < (g z).im := fun z hz => by
    have hz' : z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ := ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
    obtain ⟨k, hk, hk'⟩ := e3 ▸ (hd z hz).1
    have h1 : m (Φ z) = k := by rw [← hk']; exact hml k (subset_closure hk)
    refine N57_2Fin.pt_half.1 ?_
    rw [hgp z hz', h1]; exact hk
  have hgr : ∀ z ∈ ball (y₀ : ℂ) δ, z.im = 0 → (g z).im = 0 := fun z hz h => by
    have hz' : z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ := ⟨show (0:ℝ) ≤ z.im from h.ge, hz⟩
    obtain ⟨k, hk, hk'⟩ := e1 ▸ hr z hz h
    have h1 : m (Φ z) = k := by rw [← hk']; exact hml k (frontier_subset_closure hk)
    rcases N17_2Far.frontier_half_cases hk with h2 | ⟨r, h2⟩
    · exact absurd (h1.trans h2) (hmp z hz')
    · have h3 : g z = (r : ℂ) := by show value (m (Φ z)) = _; rw [h1, h2]; rfl
      rw [h3]; simp
  -- the chart in the plane
  set F := localCoord f with hF
  have hFp : ∀ w ∈ QuantumZipper.H, pt (F w) = f (pt w) := fun w hw => N59_2Fin.pt_value fun h => hU (by
    rw [← h]; exact hf.1.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)
  have hFd : DifferentiableOn ℂ F QuantumZipper.H := fun w hw => (hf.1.1.1.2.2.2.2 w ⟨w, hw, rfl⟩ fun h => hU (by
    rw [← h]; exact hf.1.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)).differentiableWithinAt
  have hFi : InjOn F QuantumZipper.H := fun a ha b hb hab => by
    have h1 : f (pt a) = f (pt b) := by rw [← hFp a ha, ← hFp b hb, hab]
    exact OnePoint.coe_injective (hfi (subset_closure ⟨a, ha, rfl⟩) (subset_closure ⟨b, hb, rfl⟩) h1)
  have hHo : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hgd : DifferentiableOn ℂ g (QuantumZipper.H ∩ ball (y₀ : ℂ) δ) := fun z hz => by
    have hz' : z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ := ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩
    have hU' : ∀ w ∈ QuantumZipper.H ∩ ball (y₀ : ℂ) δ, value (Φ w) = F (g w) := fun w hw => by
      have hw' : w ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ := ⟨le_of_lt (show 0 < w.im from hw.1), hw.2⟩
      show _ = value (f (pt (g w)))
      rw [hgp w hw', (hmr _ (hcl w hw')).2]
    have h5 := (QuantumZipper.CA.differentiableOn_univalentOPH_symm hHo hFd hFi)
    have h6 : value (Φ z) ∈ F '' QuantumZipper.H := ⟨g z, hgH z hz, (hU' z hz).symm⟩
    have h7 : IsOpen (F '' QuantumZipper.H) := (QuantumZipper.CA.univalentOPH hHo hFd hFi).open_target
    have h8 := ((h5 _ h6).differentiableAt (h7.mem_nhds h6)).comp z (hd z hz).2
    refine (h8.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(hHo.inter isOpen_ball).mem_nhds hz] with w hw
    show g w = (QuantumZipper.CA.univalentOPH hHo hFd hFi).symm (value (Φ w))
    rw [hU' w hw]
    exact (QuantumZipper.CA.univalentOPH_symm_apply_apply hHo hFd hFi (hgH w hw)).symm
  obtain ⟨G, hGd, hGe, hGc⟩ := QuantumZipper.CA.exists_reflection_extension hgd hgc hgr
  have hm0 : (y₀ : ℂ) ∈ ball (y₀ : ℂ) δ := mem_ball_self hδ
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ QuantumZipper.Hbar := fun t => by show (0:ℝ) ≤ ((t : ℝ) : ℂ).im; simp
  have hGa : AnalyticAt ℂ G y₀ := hGd.analyticAt (isOpen_ball.mem_nhds hm0)
  have e0 : m (Φ y₀) = realPt τ₀ := by
    rw [h0]; exact hml _ (frontier_subset_closure (N47_2Fin.realPt_front τ₀))
  have hG0 : G y₀ = (τ₀ : ℂ) := by
    rw [hGe ⟨hreal _, hm0⟩]; show value (m (Φ y₀)) = _; rw [e0]; rfl
  have hinjg : InjOn g (QuantumZipper.H ∩ ball (y₀ : ℂ) δ) := fun a ha b hb hab => by
    have ha' : a ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ := ⟨le_of_lt (show 0 < a.im from ha.1), ha.2⟩
    have hb' : b ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ := ⟨le_of_lt (show 0 < b.im from hb.1), hb.2⟩
    refine hi ha hb ?_
    rw [← (hmr _ (hcl a ha')).2, ← (hmr _ (hcl b hb')).2, ← hgp a ha', ← hgp b hb', hab]
  have hopen : 𝓝 (G y₀) ≤ map G (𝓝 (y₀ : ℂ)) := by
    refine hGa.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hcst => ?_
    obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff_ball.1 (hcst.and (isOpen_ball.mem_nhds hm0))
    have pick : ∀ c : ℝ, 0 < c → c < ε → ((y₀ : ℂ) + c * Complex.I) ∈ QuantumZipper.H ∩ ball (y₀ : ℂ) δ ∧ G ((y₀ : ℂ) + c * Complex.I) = G y₀ :=
      fun c hc0 hcε => by
        have h1 : ((y₀ : ℂ) + c * Complex.I) ∈ ball (y₀ : ℂ) ε := by
          rw [mem_ball, dist_eq_norm]; simpa [abs_of_pos hc0] using hcε
        exact ⟨⟨by show (0:ℝ) < _; simpa using hc0, (hs _ h1).2⟩, (hs _ h1).1⟩
    obtain ⟨a1, a2⟩ := pick (ε / 2) (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := pick (ε / 3) (by linarith) (by linarith)
    have h1 := hinjg a1 b1 (by
      rw [← hGe ⟨le_of_lt (show 0 < Complex.im _ from a1.1), a1.2⟩, ← hGe ⟨le_of_lt (show 0 < Complex.im _ from b1.1), b1.2⟩, a2, b2])
    have h2 := congrArg Complex.im h1
    simp at h2; linarith
  have h1 : G '' ball (y₀ : ℂ) δ ∈ 𝓝 ((τ₀ : ℝ) : ℂ) := hG0 ▸ hopen (image_mem_map (isOpen_ball.mem_nhds hm0))
  -- the neighbourhood in the closure of the domain
  have h2 : pt '' (G '' ball (y₀ : ℂ) δ) ∈ 𝓝 (m (Φ y₀)) := by
    rw [e0]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds h1
  have h3 := (hmc _ (hcl _ ⟨hreal _, hm0⟩)) h2
  obtain ⟨O, hO, hO1, hO2⟩ := mem_nhdsWithin.1 (mem_map.1 h3)
  refine ⟨O, hO, hO1, ?_⟩
  rintro v ⟨hv, hvU⟩
  obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := hO2 ⟨hv, subset_closure hvU⟩
  have hvh : 0 < (G z).im := by
    obtain ⟨k, hk, rfl⟩ := e3 ▸ hvU
    refine N57_2Fin.pt_half.1 ?_
    rw [show pt (G z) = m (f k) from hw, hml k (subset_closure hk)]; exact hk
  have hzp : 0 < z.im := by
    by_contra hn
    push Not at hn
    have h4 : Complex.im (starRingEnd ℂ z) = -z.im := Complex.conj_im z
    have h5 : starRingEnd ℂ z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ :=
      ⟨show (0:ℝ) ≤ Complex.im (starRingEnd ℂ z) by rw [h4]; linarith, QuantumZipper.CA.conj_mem_ball_ofReal hz⟩
    have h6 : 0 ≤ (G (starRingEnd ℂ z)).im := by
      rw [hGe h5]
      rcases hB _ h5 with h | h
      · exact (hgH _ ⟨h, h5.2⟩).le
      · exact (hgr _ h5.2 h).ge
    rw [hGc z hz, Complex.conj_im] at h6
    linarith
  have hz' : z ∈ QuantumZipper.Hbar ∩ ball (y₀ : ℂ) δ := ⟨hzp.le, hz⟩
  refine ⟨z, ⟨hzp, hz⟩, ?_⟩
  rw [← (hmr _ (hcl z hz')).2, ← hgp z hz', ← hGe hz', show pt (G z) = m v from hw, (hmr _ (subset_closure hvU)).2]

end IGBlueprint.Lib.N64_7Fin
