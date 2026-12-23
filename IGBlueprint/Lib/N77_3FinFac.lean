import IGBlueprint.Lib.N77_3FinLight
import IGBlueprint.Lib.N77_3FinWide

/-!
# Node 77.3: the chart of a subdomain factors through the chart of the domain

`factor`: if the region `W` of the chart `χ` is contained in the region `G` of the chart `ψ`, both on the sphere, then
`χ = ψ ∘ φ` on the closed half-plane, for a chart `φ` of a subdomain of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine)
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_inj)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ ψ χ g : SphereMap} {G W : Region}

theorem ext_front (hψ : Extended ψ half G) {z : Sph} (hz : z ∈ closure half) (h : z ∉ half) : ψ z ∈ frontier G := by
  rcases closed_cases hz with h1 | h1 | ⟨x, h1⟩
  · exact absurd h1 h
  · have h2 := N77_3Fin.real_front hψ
    have h3 : Tendsto (fun r : ℝ => ψ (realPt (Side.right.sign * r))) atTop (𝓝 (ψ pole)) :=
      (hψ.2 pole pole_mem).tendsto.comp (N77_3Fin.real_far .right)
    rw [h1]
    exact isClosed_frontier.mem_of_tendsto h3 (.of_forall fun r => h2 _)
  · rw [h1]; exact N77_3Fin.real_front hψ x

theorem ext_out (hψ : Extended ψ half G) {z : Sph} (hz : z ∈ closure half) (h : z ∉ half) : ψ z ∉ G := fun h1 => by
  have := ext_front hψ hz h
  rw [hψ.1.2.1.1.frontier_eq] at this
  exact this.2 h1

theorem ext_const (hψ : Extended ψ half G) {a b : ℝ} (hab : a < b) (p : Sph) : ¬ ∀ t ∈ Ioo a b, ψ (realPt t) = p := by
  intro h
  have hm : ∀ {x y : ℝ}, x < y ↔ N60_1Fin.ang x < N60_1Fin.ang y := fun {x y} => by
    unfold N60_1Fin.ang
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ two_pos, Real.arctan_lt_arctan_iff]
  refine ArcNonconstancy.not_const_on_arc (N60_1Fin.ext_symm hψ) (hm.1 hab) p fun θ hθ => ?_
  have h5 : N60_1Fin.ang (Real.tan ((θ - π) / 2)) = θ := by
    have h1 := (N60_1Fin.ang_mem a).1.trans hθ.1
    have h2 := hθ.2.trans (N60_1Fin.ang_mem b).2
    unfold fullTurn at h2
    unfold N60_1Fin.ang
    rw [Real.arctan_tan (by linarith) (by linarith)]; ring
  have h6 : HydroBdry.T.symm (cpt θ) = realPt (Real.tan ((θ - π) / 2)) := by
    rw [← h5, ← N60_1Fin.T_real, HydroBdry.T.symm_apply_apply, h5]
  show ψ (HydroBdry.T.symm (cpt θ)) = p
  rw [h6]
  exact h _ ⟨hm.2 (by rw [h5]; exact hθ.1), hm.2 (by rw [h5]; exact hθ.2)⟩

/-- **A connected set on which a chart is constant has one point.** -/
theorem light' (hψ : Extended ψ half G) {p : Sph} {C : Set Sph} (hC : IsPreconnected C)
    (h : ∀ y ∈ C, y ∈ closure half ∧ ψ y = p) : C.Subsingleton := by
  by_cases hin : ∃ c ∈ C, c ∈ half
  · obtain ⟨c, hc, hc'⟩ := hin
    have key : ∀ y ∈ C, y = c := fun y hy => by
      have hy' : y ∈ half := by
        by_contra hn
        exact ext_out hψ (h y hy).1 hn (by rw [(h y hy).2, ← (h c hc).2]; exact hψ.1.2.2.1.mapsTo hc')
      exact hψ.1.2.2.1.injOn hy' hc' (by rw [(h y hy).2, (h c hc).2])
    exact fun a ha b hb => (key a ha).trans (key b hb).symm
  push Not at hin
  have hbd : ∀ y ∈ C, y = pole ∨ ∃ x, y = realPt x := fun y hy => by
    rcases closed_cases (h y hy).1 with h1 | h1 | h1
    · exact absurd h1 (hin y hy)
    · exact .inl h1
    · exact .inr h1
  -- a real point of the set is its only point
  have key : ∀ a : ℝ, realPt a ∈ C → ∀ y ∈ C, y = realPt a := by
    intro a ha y hy
    by_contra hne
    obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, ∀ t ∈ Icc (a - δ) (a + δ), y ≠ realPt t := by
      rcases hbd y hy with h1 | ⟨b, h1⟩
      · exact ⟨1, one_pos, fun t _ e => OnePoint.coe_ne_infty _ (e.symm.trans h1)⟩
      · have hab : a ≠ b := fun e => hne (by rw [h1, e])
        refine ⟨|b - a| / 2, by have := abs_pos.2 (sub_ne_zero.2 hab.symm); linarith, fun t ht e => ?_⟩
        rw [h1] at e
        rw [← realPt_inj e] at ht
        have h2 : |b - a| ≤ |b - a| / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have := abs_pos.2 (sub_ne_zero.2 hab.symm)
        linarith
    have hex : ∀ {l r : ℝ}, l < r → ∃ t ∈ Ioo l r, realPt t ∉ C := fun {l r} hlr => by
      by_contra hn
      push Not at hn
      exact ext_const hψ hlr p fun t ht => (h _ (hn t ht)).2
    obtain ⟨t₁, h1, h1'⟩ := hex (show a - δ < a by linarith)
    obtain ⟨t₂, h2, h2'⟩ := hex (show a < a + δ by linarith)
    set O₁ : Set Sph := pt '' {z : ℂ | t₁ < z.re ∧ z.re < t₂} with hO₁
    set O₂ : Set Sph := (realPt '' Icc t₁ t₂)ᶜ with hO₂
    have o1 : IsOpen O₁ := OnePoint.isOpenMap_coe _
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
    have o2 : IsOpen O₂ :=
      (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.isOpen_compl
    have hcov : C ⊆ O₁ ∪ O₂ := fun z hz => by
      by_cases hz' : z ∈ O₂
      · exact .inr hz'
      · obtain ⟨t, ht, rfl⟩ := not_not.1 hz'
        exact .inl ⟨(t : ℂ), ⟨lt_of_le_of_ne ht.1 fun e => h1' (e ▸ hz), lt_of_le_of_ne ht.2 fun e => h2' (e ▸ hz)⟩, rfl⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hC O₁ O₂ o1 o2 hcov ⟨_, ha, (a : ℂ), ⟨h1.2, h2.1⟩, rfl⟩ ⟨y, hy, by
      rintro ⟨t, ht, e⟩
      exact hδy t ⟨by linarith [ht.1, h1.1], by linarith [ht.2, h2.2]⟩ e.symm⟩
    obtain ⟨w, hw, rfl⟩ := hz1
    rcases hbd _ hz with h3 | ⟨t, h3⟩
    · exact OnePoint.coe_ne_infty _ h3
    · rw [h3] at hz2
      have h4 : w = (t : ℂ) := OnePoint.coe_injective h3
      rw [h4] at hw
      exact hz2 ⟨t, ⟨le_of_lt hw.1, le_of_lt hw.2⟩, rfl⟩
  intro y hy z hz
  rcases hbd y hy with h1 | ⟨a, h1⟩
  · rcases hbd z hz with h2 | ⟨b, h2⟩
    · rw [h1, h2]
    · rw [h2] at hz ⊢; exact key b hz y hy
  · rw [h1] at hy ⊢; exact (key a hy z hz).symm

/-- **The limits at the boundary.** -/
theorem exists_lim' (hψ : Extended ψ half G) (hχ : ContinuousOn χ (closure half))
    (hg : ContinuousOn g half) (hgm : MapsTo g half half) (e : ∀ z ∈ half, ψ (g z) = χ z) {x : Sph}
    (hx : x ∈ closure half) : ∃ y, Tendsto g (𝓝[half] x) (𝓝 y) := by
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := exists_nested hx
  set K : ℕ → Set Sph := fun n => closure (g '' S n) with hK
  have hKh : ∀ n, K n ⊆ closure half := fun n => closure_mono ((image_mono (s3 n)).trans hgm.image_subset)
  have hKa : Antitone K := fun m n hmn => closure_mono (image_mono (s1 hmn))
  have hconn : IsConnected (⋂ n, K n) := N4_1BVCluster.connected_nested_inter (fun n => isClosed_closure) hKa
    fun n => ((s2 n).image g (hg.mono (s3 n))).closure
  have hval : ∀ y ∈ ⋂ n, K n, y ∈ closure half ∧ ψ y = χ x := by
    intro y hy
    have hyh : y ∈ closure half := hKh 0 (mem_iInter.1 hy 0)
    refine ⟨hyh, ?_⟩
    by_contra hne
    obtain ⟨O₁, O₂, o1, o2, h1, h2, h3⟩ := t2_separation hne
    have h4 : χ ⁻¹' O₂ ∈ 𝓝[half] x := (hχ x hx).mono_left (nhdsWithin_mono x subset_closure) (o2.mem_nhds h2)
    obtain ⟨n, hn⟩ := s5 _ h4
    obtain ⟨O, hO, hyO, hO'⟩ := mem_nhdsWithin.1 (hψ.2 y hyh (o1.mem_nhds h1))
    obtain ⟨_, h5, ⟨z, hz, rfl⟩⟩ := mem_closure_iff.1 (mem_iInter.1 hy n) O hO hyO
    have h6 : ψ (g z) ∈ O₁ := hO' ⟨h5, subset_closure (hgm (s3 n hz))⟩
    rw [e z (s3 n hz)] at h6
    exact disjoint_left.1 h3 h6 (hn hz)
  have hsub := light' hψ hconn.2 hval
  obtain ⟨y, hy⟩ := hconn.1
  refine ⟨y, fun O hO => ?_⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := K) (hKa.directed_ge) (fun n => isClosed_closure.isCompact)
    (fun n => isClosed_closure) (U := O) (mem_nhdsSet_iff_forall.2 fun z hz => by rw [hsub hz hy]; exact hO)
  exact Filter.mem_map.2 <| Filter.mem_of_superset (s4 n) fun z hz => hn (subset_closure (mem_image_of_mem g hz))

/-- **A factor of a chart is a chart.** -/
theorem factor_plane (hψ : Extended ψ half G) (hχ : Extended χ half W) (hs : W ⊆ G) (hU : pole ∉ G) :
    ∃ φ, Sem φ ∧ ∀ z ∈ closure half, ψ (φ z) = χ z := by
  have hU' : pole ∉ W := fun h => hU (hs h)
  have hc := N13_1Fin.cc_conformal (x := ψ (pt 0)) (y := ψ pole) hU ⟨hψ, rfl, rfl⟩
  have hc' := N13_1Fin.cc_conformal (x := χ (pt 0)) (y := χ pole) hU' ⟨hχ, rfl, rfl⟩
  have pψ : ∀ z ∈ H, ψ (pt z) = pt (localCoord ψ z) := fun z hz => (N17_2Chart.pt_value fun e =>
    hU (e ▸ hψ.1.2.2.1.mapsTo (mem_half.2 hz))).symm
  have pχ : ∀ z ∈ H, χ (pt z) = pt (localCoord χ z) := fun z hz => (N17_2Chart.pt_value fun e =>
    hU' (e ▸ hχ.1.2.2.1.mapsTo (mem_half.2 hz))).symm
  have hi := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hc
  set Γ : ℂ → ℂ := fun z => Function.invFunOn (localCoord ψ) H (localCoord χ z) with hG
  have hm : ∀ z ∈ H, localCoord χ z ∈ {w : ℂ | pt w ∈ G} := fun z hz => by
    show pt (localCoord χ z) ∈ G
    rw [← pχ z hz]; exact hs (hχ.1.2.2.1.mapsTo (mem_half.2 hz))
  have hGd : DifferentiableOn ℂ Γ H := hi.1.comp hc'.1 hm
  have hGm : ∀ z ∈ H, Γ z ∈ H ∧ localCoord ψ (Γ z) = localCoord χ z := fun z hz => by
    have h1 : localCoord χ z ∈ localCoord ψ '' H := hc.2.surjOn (hm z hz)
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  set g : SphereMap := fun p => pt (Γ (value p)) with hg
  have gm : MapsTo g half half := by
    rintro _ ⟨z, hz, rfl⟩; exact mem_half.2 (hGm z hz).1
  have ge : ∀ z ∈ half, ψ (g z) = χ z := by
    rintro _ ⟨z, hz, rfl⟩
    show ψ (pt (Γ z)) = _
    rw [pψ _ (hGm z hz).1, (hGm z hz).2, ← pχ z hz]
  have gc : ContinuousOn g half := by
    refine OnePoint.continuous_coe.comp_continuousOn (hGd.continuousOn.comp ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt
    · rintro _ ⟨z, hz, rfl⟩; exact hz
  have hlim : ∀ x ∈ closure half, ∃ y, Tendsto g (𝓝[half] x) (𝓝 y) := fun x hx => exists_lim' hψ hχ.2 gc gm ge hx
  set φ : SphereMap := extendFrom half g with hφ
  have fc : ContinuousOn φ (closure half) := continuousOn_extendFrom subset_rfl hlim
  have fe : EqOn φ g half := fun z hz => extendFrom_eq (subset_closure hz) (gc z hz)
  have fval : ∀ z ∈ closure half, ψ (φ z) = χ z := by
    intro z hz
    have : (𝓝[half] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hφz : φ z ∈ closure half := by
      have h1 : MapsTo φ half half := fun z hz => by rw [fe hz]; exact gm hz
      exact closure_mono h1.image_subset (fc.image_closure ⟨z, hz, rfl⟩)
    have h1 : Tendsto (fun x => ψ (φ x)) (𝓝[half] z) (𝓝 (ψ (φ z))) := by
      refine (hψ.2 _ hφz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(fc z hz).mono_left (nhdsWithin_mono z subset_closure), ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [fe hx]; exact subset_closure (gm hx)
    have h2 : Tendsto (fun x => ψ (φ x)) (𝓝[half] z) (𝓝 (χ z)) := by
      refine ((hχ.2 z hz).mono_left (nhdsWithin_mono z subset_closure)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [fe hx, ge x hx]
    exact tendsto_nhds_unique h1 h2
  refine ⟨φ, ⟨fc, fun x hx y hy h1 => hχ.1.2.2.1.injOn hx hy ?_, fun z hz => by rw [fe hz]; exact gm hz, ?_⟩, fval⟩
  · rw [← fval x (subset_closure hx), ← fval y (subset_closure hy), h1]
  · refine hGd.congr fun z hz => ?_
    show value (φ (pt z)) = _
    rw [fe (mem_half.2 hz)]; rfl

/-- A chart followed by a homeomorphism of the sphere which is holomorphic at its finite values. -/
theorem ext_post (hψ : Extended ψ half G) (Φ : Sph ≃ₜ Sph) (hΦ : ∀ w : ℂ, Φ (pt w) ≠ pole → SphereRiemann.HoloAt Φ w) :
    Extended (Φ ∘ ψ) half (Φ '' G) := by
  obtain ⟨⟨hD, hU, hbij, hcont, hhol⟩, hcl⟩ := hψ
  have hO : IsOpen half := hD.1
  have base : ∀ z, pt z ∈ half → Φ (ψ (pt z)) ≠ pole → ψ (pt z) ≠ pole →
      DifferentiableAt ℂ (localCoord (Φ ∘ ψ)) z := fun z hz h1 h2 => by
    refine SphereRiemann.HoloAt.comp (u := value (ψ (pt z))) (hhol z hz h2) (hcont.continuousAt (hO.mem_nhds hz))
      (N17_2Chart.pt_value h2).symm (hΦ _ ?_)
    rw [N17_2Chart.pt_value h2]; exact h1
  refine ⟨⟨hD, ⟨Φ.isOpenMap _ hU.1, hU.2.image _ Φ.continuous.continuousOn⟩,
    (Φ.injective.injOn.bijOn_image).comp hbij, Φ.continuous.comp_continuousOn hcont,
    fun z hz hp => ?_⟩, Φ.continuous.comp_continuousOn hcl⟩
  by_cases h2 : ψ (pt z) = pole
  swap
  · exact base z hz hp h2
  have hc : ContinuousAt (Φ ∘ ψ ∘ pt) z := Φ.continuous.continuousAt.comp
    ((hcont.continuousAt (hO.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt)
  have h3 : ∀ᶠ z' in 𝓝 z, pt z' ∈ half ∧ Φ (ψ (pt z')) ≠ pole :=
    (OnePoint.continuous_coe.continuousAt.eventually (hO.mem_nhds hz)).and
      (hc.eventually (isOpen_ne.mem_nhds hp))
  have h4 : {z' : ℂ | pt z' ∈ half ∧ Φ (ψ (pt z')) ≠ pole} ∈ 𝓝 z := h3
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff h4).1 ⟨fun z' hz' => ?_, ?_⟩).differentiableAt h4
  · refine (base z' hz'.1.1 hz'.1.2 fun h5 => hz'.2 ?_).differentiableWithinAt
    exact OnePoint.coe_injective (hbij.injOn hz'.1.1 hz (h5.trans h2.symm))
  · show ContinuousAt (value ∘ (Φ ∘ ψ ∘ pt)) z
    refine ContinuousAt.comp ?_ hc
    show ContinuousAt value (Φ (ψ (pt z)))
    exact N4_5.continuousAt_value hp

theorem holo_toPole (p w : ℂ) (h : SphereTopology.toPole p (pt w) ≠ pole) : SphereRiemann.HoloAt (SphereTopology.toPole p) w := by
  have h1 : w - p ≠ 0 := fun e => h (by rw [sub_eq_zero.1 e]; exact SphereTopology.toPole_self p)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (z - p)⁻¹) w := (differentiableAt_id.sub_const p).inv h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage (continuous_id.sub continuous_const)).mem_nhds h1] with z hz
  show value (SphereTopology.toPole p (pt z)) = _
  rw [SphereTopology.toPole_apply_pt, SphereTopology.invert_pt_of_ne (show z - p ≠ 0 from hz)]; rfl

/-- **The chart of a subdomain factors through the chart of the domain.** -/
theorem factor (hψ : Extended ψ half G) (hχ : Extended χ half W) (hs : W ⊆ G) :
    ∃ φ, Sem φ ∧ ∀ z ∈ closure half, ψ (φ z) = χ z := by
  have h0 : ψ (pt 0) ∉ G := ext_out hψ pt_zero_mem (by
    have := realPt_not_half 0
    rwa [show realPt 0 = pt 0 by simp [realPt]] at this)
  by_cases h1 : ψ (pt 0) = pole
  · exact factor_plane hψ hχ hs (h1 ▸ h0)
  · set p := value (ψ (pt 0)) with hp
    have h2 : ψ (pt 0) = pt p := (N17_2Chart.pt_value h1).symm
    set Φ := SphereTopology.toPole p with hΦ
    obtain ⟨φ, h3, h4⟩ := factor_plane (ext_post hψ Φ (holo_toPole p)) (ext_post hχ Φ (holo_toPole p)) (image_mono hs) (by
      rintro ⟨y, hy, e⟩
      refine h0 ?_
      rw [h2, ← Φ.injective (e.trans (SphereTopology.toPole_self p).symm)]; exact hy)
    exact ⟨φ, h3, fun z hz => Φ.injective (h4 z hz)⟩

end IGBlueprint.Lib.N77_3Fin.Sup
