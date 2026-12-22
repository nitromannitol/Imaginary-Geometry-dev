import IGBlueprint.Lib.N25_6SlitRealBanks
import IGBlueprint.Lib.N6_3Inv

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE

/-- The closed-half-plane slit inverse extends continuously through
the pole by its actual uniform displacement bound. -/
theorem slit_sphere_inverse {G : ℂ→ℂ} (hGc : ContinuousOn G Hbar)
    {M : ℝ} (hM : ∀ w∈Hbar,‖G w-w‖≤M) {c : ℝ}
    (hGbar : MapsTo G Hbar Hbar) :
    ∃ L : SphereMap,Continuous L∧L pole=pole∧MapsTo L (closure half) (closure half)∧
      ∀ w∈Hbar,L (pt w)=pt (G (w+(c:ℂ))) := by
  let f (w:ℂ):=G (N6_3Inv.foldI w+(c:ℂ))
  have hbar (w:ℂ) : N6_3Inv.foldI w+(c:ℂ)∈Hbar:=by
    change 0≤(N6_3Inv.foldI w+(c:ℂ)).im
    simpa [Hbar,Complex.add_im] using N6_3Inv.foldI_mem w
  have hf : Continuous f := hGc.comp_continuous (N6_3Inv.continuous_foldI.add continuous_const) hbar
  have hproper : Tendsto f (coclosedCompact ℂ) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact,←Metric.cobounded_eq_cocompact,←comap_norm_atTop]
    refine tendsto_comap_iff.2 ?_
    have hlow : Tendsto (fun w:ℂ=>‖w‖-(M+|c|)) (comap norm atTop) atTop :=
      tendsto_atTop_add_const_right _ (-(M+|c|)) tendsto_comap
    refine tendsto_atTop_mono (fun w=>?_) hlow
    have h₁:=norm_sub_norm_le (N6_3Inv.foldI w) (N6_3Inv.foldI w+(c:ℂ))
    have h₂:=norm_sub_norm_le (N6_3Inv.foldI w+(c:ℂ)) (f w)
    dsimp [f] at h₂
    rw [show N6_3Inv.foldI w-(N6_3Inv.foldI w+(c:ℂ))=-(c:ℂ) by ring,
      norm_neg,norm_real,Real.norm_eq_abs,N6_3Inv.norm_foldI] at h₁
    rw [norm_sub_rev] at h₂
    have h₃:=hM _ (hbar w)
    change ‖w‖-(M+|c|)≤‖G (N6_3Inv.foldI w+(c:ℂ))‖
    linarith
  let L:=OnePoint.map f
  have hL : Continuous L := OnePoint.continuous_map hf hproper
  have hLp : L pole=pole:=rfl
  have hLe (w:ℂ) (hw:w∈Hbar) : L (pt w)=pt (G (w+(c:ℂ))) := by
    change pt (G (N6_3Inv.foldI w+(c:ℂ)))=_
    have he : N6_3Inv.foldI w=w:=Complex.ext rfl (abs_of_nonneg hw)
    rw [he]
  refine ⟨L,hL,hLp,?_,hLe⟩
  intro q hq
  induction q using OnePoint.rec with
  | infty => exact N4_5.pole_mem_closure_half
  | coe w =>
    have hw:=N1_1.mem_closure_half hq
    change L (pt w)∈closure half
    rw [hLe w hw]
    exact N4_5.pt_mem_closure_half (hGbar (by simpa [Hbar,Complex.add_im] using hw))

end IGBlueprint.Lib.N25_6
