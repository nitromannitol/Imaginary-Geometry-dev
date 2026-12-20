import IGBlueprint.Lib.N59_2DeckSphere
import IGBlueprint.Lib.N1_1DilStage
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N7_1Curve
import QuantumZipper.Proofs.Complex.BasicsCayley
import QuantumZipper.Proofs.Complex.BasicsAutomorphisms
import IGBlueprint.Lib.Hydro

set_option autoImplicit false
noncomputable section
open Set Function Topology Complex
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2

/-- The sphere extension of the ordinary real fractional-linear map. -/
def mobiusSphere (a b c d : ℝ) : SphereMap :=
  if c=0 then translate ((b/d:ℝ):ℂ) ∘ dilation (a/d)
  else translate ((a/c:ℝ):ℂ) ∘ dilation ((a*d-b*c)/c^2) ∘ exchange ∘ translate ((d/c:ℝ):ℂ)

theorem mobiusSphere_continuous {a b c d : ℝ} (hdet : 0<a*d-b*c) :
    Continuous (mobiusSphere a b c d) := by
  unfold mobiusSphere
  split
  · rename_i hc
    have hd : d≠0 := by intro h; simp [hc,h] at hdet
    have ha : a≠0 := by intro h; simp [hc,h] at hdet
    exact (N30_2Trace.continuous_translate _).comp (N1_1.continuous_dilation' (div_ne_zero ha hd))
  · rename_i hc
    have hq : (a*d-b*c)/c^2≠0 := div_ne_zero hdet.ne' (pow_ne_zero _ hc)
    exact (N30_2Trace.continuous_translate _).comp
      ((N1_1.continuous_dilation' hq).comp (N17_2Rev.continuous_exchange.comp (N30_2Trace.continuous_translate _)))

theorem mobiusSphere_injective {a b c d : ℝ} (hdet : 0<a*d-b*c) :
    Injective (mobiusSphere a b c d) := by
  have hDil {k : ℝ} (hk : k≠0) : Injective (dilation k) := by
    show Injective (Option.map fun z : ℂ => (k:ℂ)*z)
    exact Option.map_injective (mul_right_injective₀ (Complex.ofReal_ne_zero.2 hk))
  unfold mobiusSphere
  split
  · rename_i hc
    have hd : d≠0 := by intro h; simp [hc,h] at hdet
    have ha : a≠0 := by intro h; simp [hc,h] at hdet
    exact (N5_2L.translate_injective _).comp (hDil (div_ne_zero ha hd))
  · rename_i hc
    have hq : (a*d-b*c)/c^2≠0 := div_ne_zero hdet.ne' (pow_ne_zero _ hc)
    exact (N5_2L.translate_injective _).comp ((hDil hq).comp
      (N7_1C.exchange_injective.comp (N5_2L.translate_injective _)))

theorem mobiusSphere_pt {a b c d : ℝ} (hdet : 0<a*d-b*c) {z : ℂ}
    (hz : (c:ℂ)*z+d≠0) :
    mobiusSphere a b c d (pt z)=pt (realMobius a b c d z) := by
  unfold mobiusSphere
  split
  · rename_i hc
    have hd : d≠0 := by intro h; simp [hc,h] at hdet
    have hD : (d:ℂ)≠0 := by exact_mod_cast hd
    change pt (((a/d:ℝ):ℂ)*z+(b/d:ℝ))=pt (realMobius a b c d z)
    congr 1
    unfold realMobius
    push_cast
    rw [hc]
    simp
    field_simp [hD] <;> ring
  · rename_i hc
    have hC : (c:ℂ)≠0 := by exact_mod_cast hc
    have hden : z+(d/c:ℝ)≠0 := by
      intro he
      apply hz
      push_cast at he
      have := congrArg (fun w : ℂ => (c:ℂ)*w) he
      field_simp [hC] at this
      simpa [mul_add,mul_comm,mul_assoc] using this
    change (translate ((a/c:ℝ):ℂ) ∘ dilation ((a*d-b*c)/c^2) ∘ exchange) (pt (z+(d/c:ℝ)))=_
    rw [Function.comp_apply,Function.comp_apply,N6_3.exchange_pt hden]
    change pt (((((a*d-b*c)/c^2:ℝ):ℂ))*(-(z+(d/c:ℝ))⁻¹)+(a/c:ℝ))=_
    congr 1
    unfold realMobius
    push_cast at *
    field_simp [hC,hz,hden] <;> ring

theorem mobiusSphere_mapsTo_half {a b c d : ℝ} (hdet : 0<a*d-b*c) :
    BijOn (mobiusSphere a b c d) half half := by
  refine ⟨?_,(mobiusSphere_injective hdet).injOn,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [mobiusSphere_pt hdet (realMobius_denom_ne_zero hdet hz)]
    exact ⟨_,realMobius_mem_H hdet hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he⟩ := (bijOn_realMobius_H hdet).surjOn hz
    exact ⟨pt w,⟨w,hw,rfl⟩,by rw [mobiusSphere_pt hdet (realMobius_denom_ne_zero hdet hw),he]⟩

theorem mobiusSphere_bijOn_closure {a b c d : ℝ} (hdet : 0<a*d-b*c) :
    BijOn (mobiusSphere a b c d) (closure half) (closure half) := by
  have h := mobiusSphere_mapsTo_half hdet
  have hc := mobiusSphere_continuous hdet
  have hi := mobiusSphere_injective hdet
  have hs : half⊆mobiusSphere a b c d '' closure half := fun y hy => by
    obtain ⟨x,hx,rfl⟩ := h.surjOn hy
    exact mem_image_of_mem _ (subset_closure hx)
  have hClosed : IsClosed (mobiusSphere a b c d '' closure half) := (isClosed_closure.isCompact.image hc).isClosed
  exact ⟨h.mapsTo.closure hc,hi.injOn,closure_minimal hs hClosed⟩

/-- Equality of two extended chart maps on the interior determines their
values at all the real accesses. -/
theorem extended_comp_agree {f f' : SphereMap} {U V : Region} (hf : Extended f half U)
    (hf' : Extended f' half V) {T : SphereMap} (hT : Continuous T)
    {a b c d : ℝ} (hdet : 0<a*d-b*c)
    (he : EqOn (f' ∘ mobiusSphere a b c d) (T ∘ f) half) :
    EqOn (f' ∘ mobiusSphere a b c d) (T ∘ f) (closure half) := by
  exact he.of_subset_closure (hf'.2.comp (mobiusSphere_continuous hdet).continuousOn
    (mobiusSphere_bijOn_closure hdet).mapsTo) (hT.comp_continuousOn hf.2) subset_closure subset_rfl

/-- The transition between two extended hydro charts is a real Möbius
map whenever the physical exterior map is a conformal bijection. -/
theorem hydro_transition_mobius {E E' : Set ℂ} {cap cap' : NNReal}
    {f f' T : SphereMap} (hf : Hydro.IsHydro E cap f)
    (hf' : Hydro.IsHydro E' cap' f') (hT : Continuous T)
    {g' : ℂ→ℂ} (hg' : DifferentiableOn ℂ g' E')
    (hgb : BijOn g' E' H)
    (hinv : ∀ z∈E',localCoord f' (g' z)=z)
    (hTf : DifferentiableOn ℂ (localCoord T) E)
    (hTb : BijOn (localCoord T) E E')
    (hfinite : ∀ z∈E,T (pt z)≠pole) :
    ∃ a b c d : ℝ, 0<a*d-b*c ∧
      EqOn (f' ∘ mobiusSphere a b c d) (T ∘ f) (closure half) := by
  have hfb := Hydro.isConformalBijection_localCoord hf.1.1
  have hfb' := Hydro.isConformalBijection_localCoord hf'.1.1
  let M := g' ∘ localCoord T ∘ localCoord f
  have hMd : DifferentiableOn ℂ M H :=
    hg'.comp (hTf.comp hfb.1 hfb.2.mapsTo) (hTb.mapsTo.comp hfb.2.mapsTo)
  have hMb : BijOn M H H := hgb.comp (hTb.comp hfb.2)
  obtain ⟨a,b,c,d,hdet,he⟩ := exists_realMobius_of_bijOn_H hMd hMb
  refine ⟨a,b,c,d,hdet,extended_comp_agree hf.1 hf'.1 hT hdet ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [Function.comp_apply,mobiusSphere_pt hdet (realMobius_denom_ne_zero hdet hz),←he hz]
  have hF : f (pt z)=pt (localCoord f z) := by
    obtain ⟨w,hw,heq⟩ := hf.1.1.2.2.1.mapsTo (show pt z∈half from ⟨z,hz,rfl⟩)
    rw [Hydro.localCoord_pt heq.symm]
    exact heq.symm
  have hM : f' (pt (M z))=pt (localCoord f' (M z)) := by
    obtain ⟨w,hw,heq⟩ := hf'.1.1.2.2.1.mapsTo (show pt (M z)∈half from ⟨_,hMb.mapsTo hz,rfl⟩)
    rw [Hydro.localCoord_pt heq.symm]
    exact heq.symm
  rw [hM,Function.comp_apply,hF]
  change pt (localCoord f' (g' (localCoord T (localCoord f z))))=T (pt (localCoord f z))
  rw [hinv _ (hTb.mapsTo (hfb.2.mapsTo hz))]
  exact N4_5.pt_value' (hfinite _ (hfb.2.mapsTo hz))

end IGBlueprint.Lib.N59_2
