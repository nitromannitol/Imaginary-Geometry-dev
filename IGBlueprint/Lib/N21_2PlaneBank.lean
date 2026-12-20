import IGBlueprint.Lib.N21_2MeanTransport
import IGBlueprint.Lib.N21_3Fixed

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3
open InteractingSLE.GFF (bumpTest bumpFun bumpMass bumpMass_pos coe_bumpTest integral_mul_bumpFun_of_harmonic tsupport_bumpFun_subset)

theorem radial_harmonic_rep_agrees {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life=⊤)
    (a : CircleWord) (q b C : ℝ) {M : ℝ≥0→DiskField} (hM : r.sealedMeans a q b C M)
    (T : ℝ≥0) {g : ℂ→ℝ} (hg : Harmonic (r.residual T) g) (hRep : Represents (M T) (r.residual T) g)
    {z : ℂ} (hz : z∈r.dom T) : g z=r.survivorMean a q b C T z := by
  have hLive : (T:ℝ≥0∞)<r.life := by rw [hl];exact ENNReal.coe_lt_top
  have hO := (radial_residual_open hv hLive).1
  have hD := RadGen.isOpen_radialDomain (RadSew.contW hc T)
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.1 hD z hz
  let δ := ε/2
  have hδ : 0<δ := half_pos hε
  let B := closedBall z δ
  have hB : B⊆r.dom T := (closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hsub : r.dom T⊆r.residual T := by
    rw [show r.dom T=connectedComponentIn (r.residual T) 0 from (hv.2 T hLive).2.2.2.2.2]
    exact connectedComponentIn_subset _ _
  have hBD : B⊆(dWin:Set ℂ) := by
    intro y hy
    change y∈points dWin
    rw [points_diskWin]
    exact (hsub (hB hy)).1
  let φ : DiskTest := bumpTest z hδ hBD
  have hS : tsupport φ⊆B := by rw [coe_bumpTest];exact tsupport_bumpFun_subset hδ
  have hBm : 0<δ^2*bumpMass := by have := bumpMass_pos;positivity
  have h1 : M T φ=g z*(δ^2*bumpMass) := by
    rw [hRep φ (hS.trans (hB.trans hsub)),coe_bumpTest]
    exact integral_mul_bumpFun_of_harmonic hO hg hδ (hB.trans hsub)
  have h2 : M T φ=r.survivorMean a q b C T z*(δ^2*bumpMass) := by
    rw [(hM T hLive).1 φ (hS.trans hB),← against]
    exact radial_survivorMean_bump r hc a q b C T hδ hBD hB
  exact mul_right_cancel₀ hBm.ne' (h1.symm.trans h2)

/-- The same fixed radial sealed representative gives the continuous
lift of the physical pointwise mean on a locally surviving exterior. -/
theorem plane_bank_local_turn (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (T : ℝ≥0) {M : ℝ≥0→DiskField}
    (hv : (e.inward s).valid)
    (hM : (e.inward s).sealedMeans (e.initial p.ρ s) p.q p.b p.C M)
    (hW : ∀ φ : DiskTest,Continuous (fun t=>M t φ))
    {g : ℂ→ℝ} (hg : Harmonic ((e.inward s).residual T) g)
    (hRep : Represents (M T) ((e.inward s).residual T) g) :
    ∃ k : ℤ,e.U s-fracTurn (e.U s)=2*π*(k:ℝ) ∧ ∀ {z : ℂ},z∈e.exterior (s+1) → z∈e.outside (s+T) →
      e.mean p (s+T) z=g (e.jCoord s z)+e.chartTerm p s z+(k:ℝ)*p.r ∧
      (z∉e.exterior (s+T)→Tendsto (fun t=>e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 (e.mean p (s+T) z))) := by
  obtain ⟨k,hturn,hk⟩ := plane_survivor_mean_transport_turn p hp he s
  refine ⟨k,hturn,?_⟩
  intro z hz hOutside
  let r := e.inward s
  let a := e.initial p.ρ s
  have hl : r.life=⊤ := rfl
  have hc := inward_continuous_W he s
  have hzs : z∈e.exterior s := plane_exterior_antitone e (by linarith) hz
  have hres := (exterior_outside_iff_residual he s T hzs).1 hOutside
  by_cases hz' : z∈e.exterior (s+T)
  · have hdom := (exterior_iff_inward_dom he s T hzs).1 hz'
    have hEq := radial_harmonic_rep_agrees hc hv hl a p.q p.b p.C hM T hg hRep hdom
    refine ⟨?_,fun h=>False.elim (h hz')⟩
    rw [PlaneRay.mean,if_pos hz',hk T hz',hEq]
  · let A := {t : ℝ | z∈e.exterior t}
    have hA : A.Nonempty := ⟨s+1,hz⟩
    have hAb : BddAbove A := ⟨s+T,fun t ht=>by by_contra! h; exact hz' (plane_exterior_antitone e h.le ht)⟩
    let l := e.loss z
    have hls : s+1 ≤ l := le_csSup hAb hz
    have hlT : l ≤ s+T := csSup_le hA fun t ht=>by by_contra! h; exact hz' (plane_exterior_antitone e h.le ht)
    have hsl : s<l := by linarith
    have hBefore (t : ℝ) (ht : t<l) : z∈e.exterior t := by
      obtain ⟨u,hu,htu⟩ := exists_lt_of_lt_csSup hA ht
      exact plane_exterior_antitone e htu.le hu
    have hAfter (t : ℝ) (ht : l<t) : z∉e.exterior t := fun h=>not_lt_of_ge (le_csSup hAb h) ht
    let ℓ := (l-s).toNNReal
    have hℓ : (ℓ:ℝ)=l-s := Real.coe_toNNReal _ (sub_nonneg.2 hsl.le)
    have hℓT : ℓ ≤ T := by exact_mod_cast (show (ℓ:ℝ) ≤ (T:ℝ) by rw [hℓ]; exact (sub_le_iff_le_add').2 hlT)
    have hpre : ∀ t<ℓ,e.jCoord s z∈r.dom t := by
      intro t ht
      apply (exterior_iff_inward_dom he s t hzs).1
      apply hBefore
      have h := NNReal.coe_lt_coe.2 ht
      rw [hℓ] at h
      linarith
    have hpost : ∀ t,ℓ<t → e.jCoord s z∉r.dom t := by
      intro t ht hdom
      apply hAfter (s+t) _ ((exterior_iff_inward_dom he s t hzs).2 hdom)
      have h := NNReal.coe_lt_coe.2 ht
      rw [hℓ] at h
      linarith
    have hLim := radial_bank_limit hc hv hl a p.q p.b p.C hM hW hℓT hres hpre hpost hg hRep
    have htime : Tendsto (fun t : ℝ=>(t-s).toNNReal) (𝓝[<] l) (𝓝[<] ℓ) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨(continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).continuousAt.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsl)] with t ht hts
      change (t-s).toNNReal<ℓ
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (sub_nonneg.2 hts.le),hℓ]
      exact sub_lt_sub_right ht s
    have hLim' : Tendsto (fun t : ℝ=>e.extMean p t z) (𝓝[<] l)
        (𝓝 (g (e.jCoord s z)+e.chartTerm p s z+(k:ℝ)*p.r)) := by
      have h := ((hLim.comp htime).add_const (e.chartTerm p s z)).add_const ((k:ℝ)*p.r)
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsl)] with t ht hts
      have heq : s+((t-s).toNNReal:ℝ)=t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hts.le)];ring
      have hh := hk (t-s).toNNReal (show z∈e.exterior (s+((t-s).toNNReal:ℝ)) from heq.symm ▸ hBefore t ht)
      rw [heq] at hh
      exact hh.symm
    have hMean : e.mean p (s+T) z=g (e.jCoord s z)+e.chartTerm p s z+(k:ℝ)*p.r := by
      rw [PlaneRay.mean,if_neg hz']
      exact hLim'.limUnder_eq
    exact ⟨hMean,fun _=>hMean.symm ▸ hLim'⟩

theorem plane_bank_local (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (T : ℝ≥0) {M : ℝ≥0→DiskField}
    (hv : (e.inward s).valid)
    (hM : (e.inward s).sealedMeans (e.initial p.ρ s) p.q p.b p.C M)
    (hW : ∀ φ : DiskTest,Continuous (fun t=>M t φ))
    {g : ℂ→ℝ} (hg : Harmonic ((e.inward s).residual T) g)
    (hRep : Represents (M T) ((e.inward s).residual T) g) :
    ∃ k : ℤ,∀ {z : ℂ},z∈e.exterior (s+1) → z∈e.outside (s+T) →
      e.mean p (s+T) z=g (e.jCoord s z)+e.chartTerm p s z+(k:ℝ)*p.r ∧
      (z∉e.exterior (s+T)→Tendsto (fun t=>e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 (e.mean p (s+T) z))) := by
  obtain ⟨k,_,hk⟩ := plane_bank_local_turn p hp he s T hv hM hW hg hRep
  exact ⟨k,hk⟩

end IGBlueprint.Lib.N21_2
