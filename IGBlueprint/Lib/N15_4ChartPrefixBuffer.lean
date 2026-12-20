import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N15_4SelectBuffer

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 N4_1
open QuantumZipper (H Hbar)
open QuantumZipper.CA (schwarzReflect)

/-- The countable physical family contains a suitable buffer for every
finite compact local prefix with real contacts in the untouched chart base. -/
theorem chart_prefix_buffer {Fset : Set {N : Nest // N.valid}}
    (hFset : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {F : SphereMap} (hF : ContinuousOn F (closure half)) {g₀ : ℂ→ℂ}
    (hFe : ∀ z∈Hbar,F (pt z)=pt (g₀ z)) (hgd : DifferentiableOn ℂ g₀ H)
    (hgc : ContinuousOn g₀ Hbar) (hgi : InjOn g₀ H) (hgH : MapsTo g₀ H H)
    (hg0 : g₀ 0=0) {l r : ℝ} (hl : l<0) (hr : 0<r)
    (hreal : ∀ x∈Ioo l r,(g₀ x).im=0)
    {V : Set (closure half)} (hV : IsOpen V)
    (hSafe : ∀ z : ℂ,0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r) →
      ∀ hz : pt (g₀ z)∈closure half,(⟨pt (g₀ z),hz⟩ : closure half)∈V)
    {C : Set Sph} (hC : IsCompact C) (hCH : C⊆closure half) (hfin : pole∉C)
    (hbase : ∀ z : ℂ,pt z∈C → z.im=0 → z.re∈Ioo l r) :
    ∃ N∈Fset,F '' C⊆closure (onSphere N.val.inner.inside)\N.val.inner.edge.trace ∧ outerRelative N.val⊆V := by
  let g := schwarzReflect g₀
  obtain ⟨U,hU,hgd',hDom,hgi',hmono,hder,he⟩ := chart_reflection hgd hgc hgi hgH hreal
  change EqOn g g₀ Hbar at he
  have hzero : g 0=0 := (he (show (0:ℂ)∈Hbar by simp [Hbar])).trans hg0
  have hH : MapsTo g H H := fun z hz=>by rw [he (show z∈Hbar from (show 0<z.im from hz).le)]; exact hgH hz
  have hReal (x : ℝ) (hx : x∈Ioo l r) : (g x).im=0 := by rw [he (show (x:ℂ)∈Hbar by simp [Hbar])]; exact hreal x hx
  let K := value '' C
  have hVc : ContinuousOn value C := fun z hz=>(N4_5.continuousAt_value (fun h=>hfin (h▸hz))).continuousWithinAt
  have hK : IsCompact K := hC.image_of_continuousOn hVc
  have hKH : K⊆Hbar := by
    rintro _ ⟨z,hz,rfl⟩
    have h := hCH hz
    have hp : pt (value z)=z := N4_5.pt_value' (fun he=>hfin (he▸hz))
    have hcl : value z∈closure H := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      change pt (value z)∈closure half
      rwa [hp]
    change value z∈closure QuantumZipper.H at hcl
    rw [InteractingSLE.closure_H] at hcl
    exact hcl
  have hKb (z : ℂ) (hz : z∈K) (him : z.im=0) : z.re∈Ioo l r := by
    obtain ⟨w,hw,rfl⟩ := hz
    have hw' := N4_5.pt_value' (show w≠pole from fun h=>hfin (h▸hw))
    exact hbase _ (hw'.symm ▸ hw) him
  obtain ⟨D,hD,hKD,hDV⟩ := physical_buffer hU hgd' hH hzero hl hr hDom hgi' hReal hmono hder hK hKH hKb
  let L := F '' C
  have hL : IsCompact L := hC.image_of_continuousOn (hF.mono hCH)
  have hLD : L⊆closure (onSphere D.inner.inside)\D.inner.edge.trace := by
    rintro _ ⟨z,hz,rfl⟩
    have hzK : value z∈K := ⟨z,hz,rfl⟩
    have hzH := hKH hzK
    have hpt : pt (value z)=z := N4_5.pt_value' (fun h=>hfin (h▸hz))
    have h := hKD (mem_image_of_mem (pt ∘ g) hzK)
    change pt (g (value z))∈_ at h
    rw [he hzH,←hFe _ hzH,hpt] at h
    exact h
  have hDsafe : outerRelative D⊆V := by
    intro z hz
    obtain ⟨a,ha,hea⟩ := hDV hz
    have haH : a∈Hbar := ha.elim le_of_lt (fun h=>h.1.ge)
    have he' : pt (g₀ a)=z.val := by
      change pt (g a)=z.val at hea
      rwa [he haH] at hea
    have hz' : pt (g₀ a)∈closure half := he'.symm ▸ z.property
    have h := hSafe a ha hz'
    have he'' : (⟨pt (g₀ a),hz'⟩ : closure half)=z := Subtype.ext he'
    exact he'' ▸ h
  exact select_physical_buffer hFset hL hV hD hLD hDsafe

end IGBlueprint.Lib.N15_4
