import IGBlueprint.Lib.N51_2FinGen
import IGBlueprint.Lib.N10_1Transfer

/-!
# Node 51.2: the observable along a run

The path part of node 10.1 for the observable `wPhi`: the marked images of a run with right marks at
`0`, `x`, `2x` and a left mark at `0`, the exact density on the kept interval, and the bound on the
stopped observable. There is no early phase here: the generator is nonpositive from the start.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N51_2Fin

open ProbabilityTheory InteractingSLE.Zhan IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N10_1
open scoped Classical

variable {nL nR : ℕ} (K : CapObs nL nR) {Ω : Type*} (S : Proc Ω nL nR)

/-- The hypotheses on the marked word and on the constants of the observable. -/
structure NarData (x : ℝ) : Prop where
  hx : 0 < x
  q_eq : K.q = S.q
  l_eq : K.ρL = S.ρL
  r_eq : K.ρR = S.ρR
  ord : InteractingSLE.IsOrderedForceWord S.xL S.xR
  hR : S.xR K.iR = 0
  hL : S.xL K.jL = 0
  h1 : S.xR K.i1 = x
  h2 : S.xR K.i2 = 2 * x
  hq : 4 ≤ K.q
  ha : 0 < K.a
  hα : 0 < K.α
  hα1 : K.α ≤ 1
  hB : 0 ≤ K.B
  hb : K.b = K.B / 2
  hac : K.a * (5 / 4 + K.B / 2) ≤ K.α * (2 - (1 + K.α) * (K.q / 4))
  hleft : ∀ z, 0 ≤ z → ∑ j ∈ Finset.univ.filter (fun j => -S.xL j ≤ z), S.ρL j ≤ K.B
  hright : ∀ z, 0 ≤ z → 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => S.xR i ≤ z), S.ρR i

variable {K S} {G : Set Ω} {T : ℕ → Ω → ℝ≥0} {M : ℝ} {n : ℕ} {x : ℝ} {ω : Ω} {t : ℝ≥0}

namespace NarData
variable (D : NarData K S x)
include D

theorem hb0 : 0 ≤ K.b := by rw [D.hb]; linarith [D.hB]

theorem sq_pos : 0 < S.q := by
  have h := D.hq
  rw [D.q_eq] at h
  linarith

theorem start : startPt S ∈ liveRegion K ∧ cH K (startPt S) = x := by
  have h : cH K (startPt S) = x := by simp [cH,c1,cR,startPt,D.h1,D.hR]
  refine ⟨⟨(by rw [h]; exact D.hx),?_,?_⟩,h⟩
  · simpa [c1,cW,startPt,D.h1] using D.hx
  · simp only [c2,c1,startPt,D.h2,D.h1]
    linarith [D.hx]

theorem anti (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω) :
    AntitoneOn (runWidth K S · ω) (Icc 0 t) := by
  intro u _ v hv huv
  exact H_anti hp D.ord.2.2.1 (show S.xR K.iR ≤ S.xR K.i1 by rw [D.hR,D.h1]; exact D.hx.le) huv
    ((ENNReal.coe_le_coe.mpr hv.2).trans_lt ht)

theorem stage_bounds (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω) :
    S.W t ω ≤ S.VR K.iR t ω ∧ x ≤ S.VR K.i1 t ω - S.VL K.jL t ω ∧
      2 * runWidth K S t ω ≤ S.VR K.i2 t ω - S.VR K.iR t ω := by
  have h := PL_ge hp K.i1 K.jL ht
  rw [D.h1,D.hL,sub_zero] at h
  exact ⟨(id hp).2.2.2.2.2.2.2.2.1 t ht K.iR,h,
    N_two hp D.ord.2.2.1 D.hx.le D.hR D.h1 D.h2 ht⟩

theorem live_of_width (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω)
    (hH : 0 < runWidth K S t ω) (l : ℝ) :
    ((S.cof t ω,l),S.B t ω) ∈ liveRegion K := by
  obtain ⟨hw,-,h2⟩ := D.stage_bounds hp ht
  refine ⟨hH,?_,?_⟩
  · simp only [c1,cW,Proc.cof,D.q_eq,sub_add_cancel]
    exact hH.trans_le (sub_le_sub_left hw _)
  · change 0 < S.VR K.i2 t ω - S.VR K.i1 t ω
    unfold runWidth at h2 hH
    linarith

theorem drift (hp : S.Path ω) (ht : (t : ℝ≥0∞) < S.ζ ω)
    (hr : S.W t ω < S.VR K.iR t ω) (hl : S.VL K.jL t ω < S.W t ω)
    (l : ℝ) (hz : ((S.cof t ω,l),S.B t ω) ∈ liveRegion K) :
    let z := ((S.cof t ω,l),S.B t ω)
    InteractingSLE.Ito.itoGen (wPhi K x) z (lamX K z) ≤ 0 := by
  intro z
  have he : cW K z = S.W t ω := by simp [z,cW,Proc.cof,D.q_eq]
  obtain ⟨-,hPL,-⟩ := D.stage_bounds hp ht
  refine itoGen_wPhi_le D.hx ⟨?_,hz.1,?_,hz.2.2⟩ hPL D.hα D.hα1 D.ha.le D.hq D.hB D.hb ?_ ?_ D.hac
  · change 0 < cR K z - cW K z
    rw [he]
    exact sub_pos.2 hr
  · change 0 < cW K z - cL K z
    rw [he]
    exact sub_pos.2 hl
  · change cp K z ≤ _
    rw [cp_eq,he,D.l_eq]
    exact p_bound_path hp D.ord.1 D.ord.2.1 ht D.hL hl D.hleft
  · change _ ≤ cq K z
    rw [cq_eq,he,D.r_eq]
    have h := q_bound_path (r := 0) (m := 0) hp D.ord.2.2.1 D.ord.2.2.2 ht D.hR D.h2
      (by linarith [D.hx]) hr (fun z hz _ => D.hright z hz)
      (fun z hz => D.hright z (by linarith [D.hx]))
    rw [sub_self,max_self,zero_mul,sub_zero] at h
    exact h

theorem kept_density (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n)
    (hω : ω ∈ G) {u : ℝ} (hu : u.toNNReal ≤ capExit K S G T M n ω) :
    packRate K S G T M n u ω = lamX K (packedX K S G T M n u.toNNReal ω) := by
  have hfloor := (floorAt_spec K M n).2.2 _ (packedX_mem D.sq_pos hG hinit hu)
  have ht := hu.trans (capExit_le ω).1
  rw [packedX_eq hω ht] at hfloor ⊢
  simp only [packRate,Proc.lamG,ite_eq_left hω,logRate,Proc.Lam_of_le (S := S) hω ht,Proc.Bg,
    lamX,SL,SR,cW,c1,Proc.lamc,Proc.cof,D.l_eq,D.r_eq,D.q_eq,
    sub_add_cancel] at hfloor ⊢
  rw [max_eq_left hfloor]

theorem ae_kept_drift (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n) (ω : Ω) :
    ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) (capExit K S G T M n ω))),
      InteractingSLE.Ito.itoGen (wPhi K x) (packedX K S G T M n u.toNNReal ω)
        (packRate K S G T M n u ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · rw [capExit_off hω,NNReal.coe_zero]
    simp
  obtain ⟨hp,-,hT⟩ := hG ω hω
  obtain ⟨-, -, -, -, -, -, -, hL, hR, -, -, -, -, -, -, hcL,hcR,-⟩ := id hp
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hcL K.jL)),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (hcR K.iR))] with u hu hnL hnR
  have h0 := hu.1
  have hu' : u.toNNReal ≤ capExit K S G T M n ω := Real.toNNReal_le_iff_le_coe.mpr hu.2
  have ht := hu'.trans (capExit_le ω).1
  have hl := (ENNReal.coe_le_coe.mpr ht).trans_lt (hT n)
  have hr : S.W u.toNNReal ω < S.VR K.iR u.toNNReal ω :=
    (hR _ hl _).lt_of_ne fun h => hnR ⟨h0,hl,h⟩
  have hleft : S.VL K.jL u.toNNReal ω < S.W u.toNNReal ω :=
    (hL _ hl _).lt_of_ne fun h => hnL ⟨h0,hl,h.symm⟩
  have hreg := keepSet_subset (packedX_mem D.sq_pos hG hinit hu')
  rw [D.kept_density hG hinit hω hu',packedX_eq hω ht]
  rw [packedX_eq hω ht] at hreg
  exact D.drift hp hl hr hleft _ hreg

theorem terminal_live (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) :
    terminalPoint K S G T M n ω ∈ liveRegion K := by
  unfold terminalPoint
  split_ifs with h
  · exact D.start.1
  · exact keepSet_subset (packedX_mem D.sq_pos hG h (ω := ω) le_rfl)

theorem start_value : wPhi K x (startPt S) = x ^ (-K.a) * (5 / 4 + K.B / 2) := by
  have hH := D.start.2
  have hW : c1 K (startPt S) - cW K (startPt S) = x := by simp [c1,cW,startPt,D.h1]
  have hL : c1 K (startPt S) - cL K (startPt S) = x := by simp [c1,cL,startPt,D.h1,D.hL]
  have hE : cE K (startPt S) = x ^ (-K.a) := by
    unfold cE
    rw [hH, Real.rpow_def_of_pos D.hx]
    congr 1
    simp only [startPt]
    ring
  unfold wPhi
  rw [hE, hL, psi_eq D.hx (by linarith [D.hx])]
  unfold cY
  rw [hH, hW, div_self D.hx.ne', Real.one_rpow, D.hb]
  ring

theorem moment {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : ∀ ω ∈ G, S.Good T ω)
    (hm : ∀ t, Measurable[𝓖 t] (pack K S G T M n t))
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hGm : MeasurableSet[𝓖 0] G)
    (hT : IsStoppingTime 𝓖 fun ω => (T n ω : WithTop ℝ≥0)) :
    Integrable (fun ω => wPhi K x (terminalPoint K S G T M n ω)) P ∧
    (∫ ω, wPhi K x (terminalPoint K S G T M n ω) ∂P) ≤ x ^ (-K.a) * (5 / 4 + K.B / 2) := by
  unfold terminalPoint
  by_cases hinit : startPt S ∈ exitSet (liveRegion K) (ratioQ K) M n
  · simp only [ite_eq_left hinit]
    exact ⟨integrable_const _,by simpa using D.start_value.le⟩
  simp only [ite_eq_right hinit]
  have hσ := capExit_stopping hB hG hGm hm hT
  let σ := capExit K S G T M n
  have hN (ω : Ω) : σ ω ≤ n := (capExit_le ω).2
  have hΛc := continuous_pack (K := K) (M := M) (n := n) hG
  have hB' := Proc.continuous_Bg hG
  have hΦ := contDiffOn_wPhi (K := K) D.hx
  have hKc := isCompact_keepSet (L := M) (n := n) (continuousOn_ratioQ K)
  have hi (ω : Ω) := (pack_eq_integral D.sq_pos hG ω (σ ω) (le_refl (σ ω))).1
  have he (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) :=
    (pack_eq_integral D.sq_pos hG ω t ht).2
  have hv := pack_variation D.sq_pos hG hinit
  have hk (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) :=
    packedX_mem D.sq_pos hG hinit ht
  have h0 (ω : Ω) : (pack K S G T M n 0 ω,S.Bg G 0 ω) = startPt S :=
    Prod.ext (pack_zero D.sq_pos hG ω) (Proc.Bg_zero D.sq_pos hG ω)
  have hmf : Measurable fun ω => wPhi K x (packedX K S G T M n (σ ω) ω) := by
    have hX : Measurable fun ω => packedX K S G T M n (σ ω) ω := by
      have h := stopped_meas (Y := packedX K S G T M n)
        (fun t => (hm t).prodMk (hB.2.1 t)) (continuous_packedX hG) hσ n
      have he : (fun ω => packedX K S G T M n (min (n : ℝ≥0) (capExit K S G T M n ω)) ω) =
          fun ω => packedX K S G T M n (σ ω) ω :=
        funext fun ω => by rw [min_eq_right (hN ω)]
      rw [← he]
      exact h.mono (𝓖.le n) le_rfl
    exact (continuousOn_iff_continuous_domRestrict.mp hΦ.continuousOn).measurable.comp
      (hX.subtype_mk (p := liveRegion K) (h := fun ω => keepSet_subset (hk ω _ le_rfl)))
  obtain ⟨h1, -, h3⟩ := stopped_identity (Λ := pack K S G T M n) (lam := packRate K S G T M n)
    hB hB' (isOpen_liveRegion K) hΦ hKc keepSet_subset hσ hN (stopped_meas hm hΛc hσ)
    hi he hv hk h0 hmf
  refine ⟨h1, ?_⟩
  have h4 : ∫ ω, (∫ s in (0 : ℝ)..((σ ω : ℝ≥0) : ℝ),
      InteractingSLE.Ito.itoGen (wPhi K x) (pack K S G T M n s.toNNReal ω, S.Bg G s.toNNReal ω)
        (packRate K S G T M n s ω)) ∂P ≤ 0 := by
    refine integral_nonpos fun ω => ?_
    have h := intervalIntegral.integral_nonneg_of_ae_restrict (σ ω).coe_nonneg
      (f := fun s => -InteractingSLE.Ito.itoGen (wPhi K x)
        (pack K S G T M n s.toNNReal ω, S.Bg G s.toNNReal ω) (packRate K S G T M n s ω))
      (μ := volume) (by
        filter_upwards [D.ae_kept_drift hG hinit ω] with s hs
        exact neg_nonneg.2 hs)
    rw [intervalIntegral.integral_neg] at h
    exact neg_nonneg.1 h
  rw [D.start_value] at h3
  change ∫ ω, wPhi K x (pack K S G T M n (σ ω) ω, S.Bg G (σ ω) ω) ∂P ≤ _
  linarith

end NarData
end IGBlueprint.Lib.N51_2Fin
