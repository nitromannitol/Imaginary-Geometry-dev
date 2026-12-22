import IGBlueprint.Lib.N24_3ActualPrescriptionTransport
import IGBlueprint.Lib.N24_3PairReduction
import IGBlueprint.Lib.N24_3ExitPathClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 N22_1

/-- The actual compact-exit raw covariance produces the exact
directed exit-path identity and the marked two-way recovered law. -/
theorem actual_pair_of_unique {c : InteriorChart} (hc : c.good)
    {k : ℝ} (hk : flowing k) {m : ℂ→ℝ} (hm : properData c.U m)
    {B : Window} (hB : exitWindow B c.U)
    (hU : ∃! J : Measure (ExitPair c.U),ExitPrescription (Seed.flow k 0 0) m B J)
    (hV : ∃! J : Measure (ExitPair c.V),
      ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B) J) :
    c.pair k m B := by
  let p := Seed.flow k 0 0
  let J := exitJoint p m B c.U
  have hJ : ExitPrescription p m B J := Classical.epsilon_spec (ExistsUnique.exists hU)
  obtain ⟨W,R,S,hR,hS,hQ,hPath,hInv,hWF⟩ := actual_map_proper_exit_prescription hc hk hm hB hU hJ
  let I (x : ExitPair c.U) := (R x.1,c.write k x.2)
  have hI : Measurable I := (hR.comp measurable_fst).prodMk ((measurable_chart_write hc k).comp measurable_snd)
  have hQ' : ExitPrescription p (c.imageMean k m) (c.image B) (J.map I) := hQ
  have hyRegular : ∀ᵐ x∂J,R x.1∈PrefixRegular := by
    apply ae_of_ae_map (p:=fun y : PlaneRay×Fld c.V=>y.1∈PrefixRegular) hI.aemeasurable
    filter_upwards [exit_continuous hQ',hQ'.2.1] with x hx hxg
    exact prefixRegular_of_cont hx hxg.2.1.1.1
  have hPath' : ∀ᵐ x∂J,(R x.1).exitPath (c.image B)=(x.1.exitPath B).map (atInfinity c.f) := by
    filter_upwards [exit_continuous hJ,hJ.2.1,hPath,hyRegular] with x hx hxg hPathx hyR
    let e := x.1
    let y := R e
    let s := e.exitTime B
    let t := y.exitTime (c.image B)
    obtain ⟨σ,hσ,hη⟩ := hPathx
    let K := pt '' closure (points B)
    have hK : IsCompact K := hB.2.2.1.image OnePoint.continuous_coe
    have hcont : ContinuousOn (atInfinity c.f) K := by
      apply (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
      change ContinuousOn (pt∘c.f) (closure (points B))
      exact OnePoint.continuous_coe.comp_continuousOn
        ((chart_bijections hc).1.1.continuousOn.mono hB.2.2.2)
    have hTrace := stopped_trace_subset_closure hB.1 hxg.1 hxg.2.1 (show s≤ s from le_rfl)
    have hFK : MapsTo (prefixFun e s) unitInterval K := by
      intro u hu
      by_cases h : u≤0
      · simp only [prefixFun,if_pos h]
        exact mem_image_of_mem pt (subset_closure hB.1)
      · simp only [prefixFun,if_neg h]
        refine mem_image_of_mem pt (hTrace (mem_insert_of_mem _ ?_))
        exact ⟨s+Real.log u,by
          change s+Real.log u ≤ s
          linarith [Real.log_nonpos (le_of_not_ge h) hu.2],rfl⟩
    have hη' (v : ℝ) (hv : v≤ t) : pt (y.η v)=atInfinity c.f (pt (e.η (σ.symm v))) := by
      have hu : σ.symm v≤ s := by rw [←σ.symm_apply_apply s,←hσ];exact σ.symm.monotone hv
      have hw : e.η (σ.symm v)∈closure (points B) :=
        hTrace (mem_insert_of_mem _ ⟨_,hu,rfl⟩)
      rw [hη,min_eq_right hu,hWF hw]
      rfl
    exact prefix_chart_of_order_clock (prefixRegular_of_cont hx hxg.2.1.1.1) hyR
      (atInfinity c.f) hK hcont hFK (by change pt (c.f 0)=pt 0;rw [hc.2.2.1]) σ.symm
      (by rw [hσ,σ.symm_apply_apply]) hη'
  exact pair_of_transport hc hB hJ hV hR hS hPath' hInv hQ

/-- The full node 24.3 conclusion from the exact original 22.1
compact-exit uniqueness, with no new predecessor premise. -/
theorem actual_24_3_of_unique {c : InteriorChart} (hc : c.good) {k : ℝ}
    (hk : flowing k) {m : ℂ→ℝ} (hm : properData c.U m)
    (h22 : ∀ (U : Window) (n : ℂ→ℝ),properData U n→∀ V,exitWindow V U→
      ∃! J : Measure (ExitPair U),ExitPrescription (Seed.flow k 0 0) n V J) :
    ∀ B,exitWindow B c.U→ c.pair k m B ∧
      ∀ O,exitWindow O c.U→ insideCompactly B O→ c.localKernel k m B O := by
  intro B hB
  have hU := h22 c.U m hm B hB
  have hV := h22 c.V (c.imageMean k m) (image_properData hc hm k) (c.image B) (image_exitWindow hc hB)
  have hp := actual_pair_of_unique hc hk hm hB hU hV
  have hJ : ExitPrescription (Seed.flow k 0 0) m B (exitJoint (Seed.flow k 0 0) m B c.U) :=
    Classical.epsilon_spec (ExistsUnique.exists hU)
  have hL : ExitPrescription (Seed.flow k 0 0) (c.imageMean k m) (c.image B)
      (exitJoint (Seed.flow k 0 0) (c.imageMean k m) (c.image B) c.V) :=
    Classical.epsilon_spec (ExistsUnique.exists hV)
  have hPeriod : 0< period k := by
    have hs : 0<Real.sqrt k := Real.sqrt_pos.2 hk.1
    have hsq := Real.sq_sqrt hk.1.le
    have hc' : 0< chi k := by
      change 0<2/Real.sqrt k-Real.sqrt k/2
      apply sub_pos.2
      apply (lt_div_iff₀ hs).2
      nlinarith [hk.2]
    exact mul_pos (by positivity : 0<2*Real.pi) hc'
  exact ⟨hp,fun O hO _=>localKernel_of_pair hc hPeriod hB hO hJ hL hp⟩

end IGBlueprint.Lib.N24_3
