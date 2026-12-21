import IGBlueprint.Lib.N3_2IntermediateTerminalContact
import InteractingSLE.Spec.Dimension.TraceBridge
import QuantumZipper.Proofs.RS.GenerationBasic

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open QuantumZipper QuantumZipper.RS InteractingSLE

/-- Actual target-normalized inverse chart for a frozen simple
chordal prefix based at p. Its limit at physical infinity is precisely
the original frozen tip, by the native generating-trace tip limit. -/
theorem actual_target_inverse {w : ℝ≥0→ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0→ℂ}
    (hη : IsGeneratingTrace w ζ η) (hw : Continuous w) (hw0 : w 0=0)
    {y : ℝ≥0} (hy : (y:ℝ≥0∞)<ζ) {p α β : ℝ} (hα : 0<α) :
    let W := fun r : ℝ=>w r.toNNReal
    let D := (fun z : ℂ=>z+(p:ℂ)) '' (H\fwdHull W y)
    let φ z := fwdMap W y (z-p)+(w y+p:ℝ)
    let M z := (β:ℂ)+(α:ℂ)/((w y+p:ℝ)-z)
    let ψi z := fwdMapInv W y (-(α:ℂ)/(z-β))+(p:ℂ)
    ContinuousOn ψi H ∧ MapsTo ψi H D ∧
      (∀ z∈D,ψi (M (φ z))=z) ∧
      Tendsto ψi (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝 (η y+(p:ℂ))) := by
  intro W D φ M ψi
  have hWc : Continuous W := hw.comp Real.continuous_toNNReal
  have hW0 : W 0=0 := by simp [W,hw0]
  let f z := -(α:ℂ)/(z-β)
  have hn (z : ℂ) (hz : z∈H) : z-(β:ℂ)≠0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    exact (show 0<z.im from hz).ne' hi
  have hfH : MapsTo f H H := by
    intro z hz
    have hzi : 0<z.im := hz
    have hnorm := Complex.normSq_pos.2 (hn z hz)
    show 0<(-(α:ℂ)/(z-β)).im
    simp only [div_im,neg_im,ofReal_im,neg_zero,neg_re,ofReal_re,sub_im,sub_zero]
    have he : 0*(z-(β:ℂ)).re/Complex.normSq (z-β)-(-α)*z.im/Complex.normSq (z-β)=
      α*z.im/Complex.normSq (z-β) := by ring
    rw [he]
    positivity
  have hfc : ContinuousOn f H := continuousOn_const.div (continuousOn_id.sub continuousOn_const) hn
  have hψc : ContinuousOn ψi H :=
    ((fun z hz=>(continuousAt_fwdMapInv hWc hW0 y.coe_nonneg hz).continuousWithinAt :
      ContinuousOn (fwdMapInv W y) H).comp hfc hfH).add continuousOn_const
  have hψD : MapsTo ψi H D := fun z hz=>
    ⟨fwdMapInv W y (f z),fwdMapInv_mem_compl_fwdHull hWc hW0 y.coe_nonneg (hfH hz),rfl⟩
  have hLeft (z : ℂ) (hz : z∈D) : ψi (M (φ z))=z := by
    obtain ⟨u,hu,rfl⟩ := hz
    have hFu := FwdHolo.mapsTo_fwdMap hWc y.coe_nonneg hu
    have hFu0 : fwdMap W y u≠0 := fun he=>by rw [he] at hFu;simp [H] at hFu
    have he : f (M (φ (u+p)))=fwdMap W y u := by
      dsimp [f,M,φ]
      rw [show u+(p:ℂ)-(p:ℂ)=u by ring]
      push_cast
      rw [show (w y:ℂ)+p-(fwdMap W y u+((w y:ℂ)+p))= -fwdMap W y u by ring]
      simp only [add_sub_cancel_left]
      field_simp [hFu0,show (α:ℂ)≠0 by exact_mod_cast hα.ne']
      ring
    change fwdMapInv W y (f (M (φ (u+p))))+(p:ℂ)=u+p
    rw [he,fwdMapInv_fwdMap hWc hW0 y.coe_nonneg hu]
  have hfar : Tendsto f (Bornology.cobounded ℂ) (𝓝 0) := by
    have hd : Tendsto (fun z : ℂ=>z-(β:ℂ)) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      simpa [sub_eq_add_neg,add_comm] using tendsto_const_add_cobounded (-(β:ℂ))
    have hi := tendsto_inv₀_cobounded.comp hd
    simpa [f,div_eq_mul_inv] using tendsto_const_nhds.mul hi (c:=-(α:ℂ))
  have hfarH : Tendsto f (Bornology.cobounded ℂ ⊓ 𝓟 H) (𝓝[H] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hfar.mono_left inf_le_left,?_⟩
    exact (show ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 H,z∈H from
      (Filter.mem_principal_self H).filter_mono inf_le_right).mono hfH
  refine ⟨hψc,hψD,hLeft,?_⟩
  exact ((hη.tendsto_fwdMapInv_tip hw.continuousOn hw0 hy).comp hfarH).add_const _

end IGBlueprint.Lib.N3_2
