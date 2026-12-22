import IGBlueprint.Lib.N25_6SurvivingAnchor
import IGBlueprint.Lib.N25_6BankReflectionFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Choose a genuine non-tip anchor in the interior of the old right
bank, leaving positive clearance on both sides of the anchor. -/
theorem aimed_anchor_choice {F : SphereMap} {z : ℂ} {K : Set ℂ} {p : ℂ}
    (hFc : ContinuousOn F (closure half))
    (hFin : ∀ w∈H,F (pt w)≠pole)
    (hFd : DifferentiableOn ℂ (localCoord F) H)
    (hFi : InjOn (localCoord F) H)
    (hBank : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' K)) :
    ∃ l R r : ℝ,l<0∧0<R∧R<r∧
      (∀ u∈Icc l r,F (realPt u)∈translate z '' (pt '' K))∧
      ∃ y∈K,F (realPt R)=pt (y+z)∧y≠p∧
        Tendsto (fun w=>pt (localCoord F w-z)) (𝓝[H] (R:ℂ)) (𝓝 (pt y)) := by
  obtain ⟨d,hd,hD⟩:=Metric.eventually_nhds_iff.1 hBank
  have hBank' (u:ℝ) (hu:u∈Icc (-(d/2)) (d/2)) :
      F (realPt u)∈translate z '' (pt '' K) := by
    apply hD
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hu.1,hu.2]
  have hC : ContinuousOn (localCoord F) (Hbar∩ball 0 (d/2)) := by
    have hF (w:ℂ) (hw:w∈Hbar∩ball 0 (d/2)) : F (pt w)≠pole := by
      rcases (show 0≤w.im from hw.1).eq_or_lt with h|h
      · have he : w=(w.re:ℂ):=Complex.ext rfl (by simpa using h.symm)
        have hR : w.re∈Icc (-(d/2)) (d/2) := by
          have hh:=hw.2
          rw [he,mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt] at hh
          exact ⟨hh.1.le,hh.2.le⟩
        obtain ⟨q,⟨y,hy,rfl⟩,hQ⟩:=hBank' _ hR
        rw [he]
        change F (realPt w.re)≠pole
        rw [←hQ]
        exact OnePoint.coe_ne_infty (y+z)
      · exact hFin w h
    intro w hw
    have hMap : MapsTo pt (Hbar∩ball 0 (d/2)) (closure half) :=
      fun w hw=>N1_1.pt_mem_cl hw.1
    have h := (hFc.comp OnePoint.continuous_coe.continuousOn hMap) w hw
    exact (N4_5.continuousAt_value (hF w hw)).tendsto.comp h
  obtain ⟨R,hR,hRP⟩:=exists_non_tip_right_anchor (half_pos hd) hFd hFi hC (p:=p+z)
  obtain ⟨q,⟨y,hy,rfl⟩,hY⟩:=hBank' R ⟨by linarith [hR.1],hR.2.le⟩
  have hyP : y≠p := by
    intro h
    apply hRP
    change value (F (realPt R))=p+z
    rw [←hY,h]
    rfl
  exact ⟨-(d/2),R,d/2,by linarith,hR.1,hR.2,hBank',y,hy,hY.symm,hyP,
    physical_bank_limit hFc hFin hY.symm⟩

end IGBlueprint.Lib.N25_6
