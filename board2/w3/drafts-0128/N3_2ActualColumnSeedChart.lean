import IGBlueprint.Lib.N3_2ActualColumnHull
import InteractingSLE.Spec.ZhanGT4.A1G3L2Zero
import InteractingSLE.Spec.ZhanGT4.A2Part3PCFinGeom

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- Both the initial seed and the moving target are read in the
actual frozen-column chart. The target has a positive clearance from
the entire image hull, and the original protected seed has a genuine
continuous extension of the mapping-out map. -/
theorem actual_column_seed_chart {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    {y : ℝ} (hy : y∈Ioc 0 T) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let φ := frzChart W₂ y
    let A t := frzA W₁ U a φ 0 t
    let O t := frzImg U a (W₂ y) t
    ContinuousAt φ 0 ∧ φ 0=(A 0:ℂ) ∧ O 0=W₂ y ∧
      ∃ ε>0,Disjoint (ball (O 0:ℂ) ε) (closure (fwdHull U (a S))) := by
  intro U a φ A O
  obtain ⟨hs,u,hu⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  have hp := h.pp.prot_pos.trans h.pp.prot_lt
  have h0H := disjoint_ball_of_enclosure_source h.pp.sep_pos
    (fun a ha z hz=>by rw [norm_sub_rev];exact h.pp.sep z hz a ha) h0
  obtain ⟨u₂,hu₂⟩ := exists_isForwardSol_of_disjoint_ball_gen h.cont₂
    (by rw [h.zero₂];exact hp.ne) h.pos₂.le h.pp.sep_pos (h0H.mono_right h.K₂)
  obtain ⟨r,hr,hlow,hmem⟩ := exists_aliveDisc_self hu₂ h.pos₂.le
  have hc : ContinuousOn φ (ball (0:ℂ) (aliveRad T r)) := by
    have hcc := continuousOn_fwdMap_aliveDisc h.cont₂ hu₂ hr hlow
    have hmap : MapsTo (fun z : ℂ=>(y,z)) (ball (0:ℂ) (aliveRad T r))
        (Icc 0 T ×ˢ ball (0:ℂ) (aliveRad T r)) := fun _ hz=>⟨Ioc_subset_Icc_self hy,hz⟩
    exact (hcc.comp (continuous_const.prodMk continuous_id).continuousOn hmap).add continuousOn_const
  have hφc := hc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (aliveRad_pos hr)))
  have h0A : (0:ℂ)∉closure (fwdHull W₂ y) := by
    have hd := (h0H.mono_right ((fwdHull_mono).1 hy.2 |>.trans h.K₂)).closure_right isOpen_ball
    exact fun hn=>Set.disjoint_left.1 hd (mem_ball_self h.pp.sep_pos) hn
  have hΦ := A1G3L2.ownExt_zero_eq hs (v:=0) h0A hφc
  have hφU : φ 0=(U 0:ℂ) := by
    have he := hs.ownExt_driver (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,h.pos₁.le⟩)
    rw [h.zero₁,hs.a0,hΦ] at he
    exact he
  have hA0 : A 0=U 0 := by
    unfold A
    rw [hs.frzA_zero ⟨le_rfl,h.pos₁.le⟩,hs.a0]
  have haS := (hs.mapsTo_clock ⟨h.pos₁.le,le_rfl⟩).1
  have hO0 : O 0=W₂ y := by
    unfold O frzImg
    rw [hs.a0,fwdMap_eq_of_isForwardSol hu ⟨le_rfl,haS⟩]
    have he := (hu.2 0 ⟨le_rfl,haS⟩).2
    simp at he
    rw [he]
    simp
  obtain ⟨ε,hε,hεd⟩ := InteractingSLE.ZhanGT4.A2X.P3.exists_ball_disjoint_closure_fwdHull_of_isForwardSol
    hs.contW' haS hu
  refine ⟨hφc,by rw [hA0];exact hφU,hO0,ε,hε,?_⟩
  rw [hO0]
  simpa only [Real.coe_toNNReal _ haS] using hεd (a S).toNNReal (by rw [Real.coe_toNNReal _ haS])

end IGBlueprint.Lib.N3_2
