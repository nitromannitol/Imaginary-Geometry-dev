import IGBlueprint.Lib.N29_4ShiftSample
import IGBlueprint.Lib.N29_4GapPrimitives

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.MartChar InteractingSLE.Sec7.PocketTraversal
open InteractingSLE.Sec7.PocketMartLife InteractingSLE.Sec7.Aux117

/-- No sampled positive-capacity launch with a nonzero permitted shift
can remain in the small support-end window. -/
theorem shifted_window_impossible {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Filtration ℝ≥0 mΩ} {q : ℝ} (hq : 0 < q)
    {w : Word} (hw : w.legal) {p : ℝ} (hp : 0 < p) (hsmall : ∀ s, 2+w.cum s 0 ∈ Ioc 0 (p/2))
    {n : ℤ} (hn : n ≠ 0) {δ R A : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hsite : ∀ s i, augX w s i ≠ 0 → 2*δ ≤ |augX w s i|) (hsmallW : 6*R ≤ δ)
    (hA : (∑ i, |augRho w .left ((n:ℝ)*p) i|)+(∑ j, |augRho w .right ((n:ℝ)*p) j|) ≤ A)
    (hA0 : 0 ≤ A) (hsmallD : A/δ*(12*R) ≤ p)
    {W : ℝ≥0 → Ω → ℝ} {C : Ω → ℝ≥0}
    (hWc : ∀ x, Continuous (W · x)) (hW0 : ∀ x, W 0 x = 0) (hWa : StronglyAdapted G W)
    (hC : IsStoppingTime G (fun x => (C x : WithTop ℝ≥0)))
    (hC0 : ∀ᵐ x ∂P, 0 < C x)
    (hM : IsLocalMartingaleBefore G P (fun x => (C x : WithTop ℝ≥0))
      (martProc (jointρ (augRho w .left ((n:ℝ)*p)) (augRho w .right ((n:ℝ)*p))) W
        (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right)))))
    (hM2 : IsLocalMartingaleBefore G P (fun x => (C x : WithTop ℝ≥0)) (fun t x =>
      martProc (jointρ (augRho w .left ((n:ℝ)*p)) (augRho w .right ((n:ℝ)*p))) W
        (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))) t x^2-q*t))
    (hMs : Martingale (stoppedProcess (martProc (jointρ (augRho w .left ((n:ℝ)*p)) (augRho w .right ((n:ℝ)*p))) W
        (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))))
        (fun x => (C x : WithTop ℝ≥0))) G P)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ x ∂P, ∀ u ≤ C x, |W u x| ≤ 6*R ∧
      |geomLW W (fun _ => augX w .left) 0 u x| ≤ 6*R ∧ |geomRW W (fun _ => augX w .right) 0 u x| ≤ 6*R ∧
      |martProc (jointρ (augRho w .left ((n:ℝ)*p)) (augRho w .right ((n:ℝ)*p))) W
        (jointV (geomLW W (fun _ => augX w .left)) (geomRW W (fun _ => augX w .right))) u x| ≤ K) : False := by
  let ρL := augRho w .left ((n:ℝ)*p)
  let ρR := augRho w .right ((n:ℝ)*p)
  let VL := geomLW W (fun _ => augX w .left)
  let VR := geomRW W (fun _ => augX w .right)
  let C' := fun x => (C x : WithTop ℝ≥0)
  let M := stoppedProcess (martProc (jointρ ρL ρR) W (jointV VL VR)) C'
  let VLs := fun i t x => VL i (min t (C x)) x
  let VRs := fun j t x => VR j (min t (C x)) x
  let L := fun t x => VLs 0 t x
  let R' := fun t x => VRs 0 t x
  let D := fun t x => R' t x-L t x
  let N := fun t x => W (min t (C x)) x-L t x
  let H := fun t x => -(1/2:ℝ)*((∑ i, ρL i*(VLs i t x-augX w .left i))+
    ∑ j, ρR j*(VRs j t x-augX w .right j))-L t x
  let gL := fun i r x => (Ioc (0:ℝ) (C x:ℝ)).indicator (fun r => 2/(VL i r.toNNReal x-W r.toNNReal x)) r
  let gR := fun j r x => (Ioc (0:ℝ) (C x:ℝ)).indicator (fun r => 2/(VR j r.toNNReal x-W r.toNNReal x)) r
  let d := fun r x => gR 0 r x-gL 0 r x
  let h := fun r x => -(1/2:ℝ)*((∑ i, ρL i*gL i r x)+∑ j, ρR j*gR j r x)-gL 0 r x
  have hcoll : ∀ᵐ x ∂P, x ∈ (univ : Set Ω) → ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) < C' x →
      ColliderNe ρL (W · x) (fun i t => VL i t x) t ∧ ColliderNe ρR (W · x) (fun j t => VR j t x) t := by
    filter_upwards [hb] with x hx _ t ht htc
    exact small_driver_colliderNe hWc hW0 hw hp hsmall hn (fun s i hi => (by linarith [hsite s i hi] : δ < |augX w s i|))
      (((hx t (WithTop.coe_lt_coe.1 htc).le).1).trans hsmallW)
  obtain ⟨P₀,hP₀,𝓦,B,hB,hBc,hE⟩ := entrance_of_martProc_of_colliderNe hq (𝒢 := G 0) (le_refl _) (F := univ)
    MeasurableSet.univ (xL := fun _ => augX w .left) (xR := fun _ => augX w .right)
    measurable_const measurable_const (fun _ => (augX_ordered hw).2.1) (fun _ => (augX_ordered hw).2.2.2)
    (fun _ => (augX_ordered hw).1) (fun _ => (augX_ordered hw).2.2.1) hW0 hWc hWa hC hM hM2 hcoll
  letI : IsProbabilityMeasure P₀ := hP₀
  have hL0 (i : Fin (w.left.length+1)) (x : Ω) : VL i 0 x = augX w .left i :=
    geomLW_zero hWc hW0 (by simpa [Side.sign] using augX_side hw .left i)
  have hR0 (j : Fin (w.right.length+1)) (x : Ω) : VR j 0 x = augX w .right j :=
    geomRW_zero hWc hW0 (by simpa [Side.sign] using augX_side hw .right j)
  have hLp (i : Fin (w.left.length+1)) (x : Ω) : IsForcePath (W · x) (VL i · x) := isForcePath_geomLW hWc _ x i
  have hRp (j : Fin (w.right.length+1)) (x : Ω) : IsForcePath (W · x) (VR j · x) := isForcePath_geomRW hWc _ x j
  have hpr : ∀ᵐ x ∂P, (∀ i, Integrable (gL i · x) ∧ ∀ t, VLs i t x = augX w .left i+∫ r in (0:ℝ)..(t:ℝ), gL i r x) ∧
      (∀ j, Integrable (gR j · x) ∧ ∀ t, VRs j t x = augX w .right j+∫ r in (0:ℝ)..(t:ℝ), gR j r x) := by
    apply ae_of_ae_prod_fst (P₀ := P₀)
    filter_upwards [hE] with z hz
    have he := hz (mem_univ _)
    constructor
    · intro i
      have hbefore (t : ℝ≥0) (ht : t < C z.1) : VL i t z.1 = VL i 0 z.1+∫ r in (0:ℝ)..(t:ℝ), 2/(VL i r.toNNReal z.1-W r.toNNReal z.1) := by
        exact (he.vL_eq t (ENNReal.coe_lt_coe.2 ht) i).trans (congrArg (fun a : ℝ => a + _) (hL0 i z.1).symm)
      have hh := stopped_force_primitive (W := (W · z.1)) (V := (VL i · z.1)) (hLp i z.1) (C z.1) hbefore
      exact ⟨hh.1,fun t => (hh.2 t).trans (congrArg (fun a : ℝ => a + _) (hL0 i z.1))⟩
    · intro j
      have hbefore (t : ℝ≥0) (ht : t < C z.1) : VR j t z.1 = VR j 0 z.1+∫ r in (0:ℝ)..(t:ℝ), 2/(VR j r.toNNReal z.1-W r.toNNReal z.1) := by
        exact (he.vR_eq t (ENNReal.coe_lt_coe.2 ht) j).trans (congrArg (fun a : ℝ => a + _) (hR0 j z.1).symm)
      have hh := stopped_force_primitive (W := (W · z.1)) (V := (VR j · z.1)) (hRp j z.1) (C z.1) hbefore
      exact ⟨hh.1,fun t => (hh.2 t).trans (congrArg (fun a : ℝ => a + _) (hR0 j z.1))⟩
  have hMb : ∀ᵐ x ∂P, ∀ t, |M t x| ≤ K := by
    filter_upwards [hb] with x hx t
    change |martProc (jointρ ρL ρR) W (jointV VL VR) (min t (C x)) x| ≤ K
    exact (hx (min t (C x)) (min_le_right _ _)).2.2.2
  have hLc (x : Ω) : Continuous (L · x) := (hLp 0 x).1.comp (continuous_id.min continuous_const)
  have hRc (x : Ω) : Continuous (R' · x) := (hRp 0 x).1.comp (continuous_id.min continuous_const)
  have hDc (x : Ω) : Continuous (D · x) := (hRc x).sub (hLc x)
  have hNc (x : Ω) : Continuous (N · x) := ((hWc x).comp (continuous_id.min continuous_const)).sub (hLc x)
  have hDmono (x : Ω) : Monotone (D · x) := fun s t hst => sub_le_sub
    (monotone_geomRW hWc (fun _ => augX w .right) x 0 (min_le_min_right _ hst))
    (antitone_geomLW hWc (fun _ => augX w .left) x 0 (min_le_min_right _ hst))
  have hD0 (x : Ω) : D 0 x = 0 := by
    change VR 0 (min 0 (C x)) x-VL 0 (min 0 (C x)) x = 0
    rw [zero_min]
    exact sub_eq_zero.mpr ((hR0 0 x).trans (hL0 0 x).symm)
  have hLa : StronglyAdapted G L := by
    change StronglyAdapted G (stoppedProcess (VL 0) C')
    exact stronglyAdapted_stoppedProcess_of_continuous
      (stronglyAdapted_geomLW hWa hWc (xL := fun _ => augX w .left) measurable_const 0) (fun x => (hLp 0 x).1) hC
  have hRa : StronglyAdapted G R' := by
    change StronglyAdapted G (stoppedProcess (VR 0) C')
    exact stronglyAdapted_stoppedProcess_of_continuous
      (stronglyAdapted_geomRW hWa hWc (xR := fun _ => augX w .right) measurable_const 0) (fun x => (hRp 0 x).1) hC
  have hDa : StronglyAdapted G D := fun t => (hRa t).sub (hLa t)
  have hpos : ∀ᵐ x ∂P, ∀ t : ℝ≥0, 0 < t → 0 < D t x := by
    filter_upwards [hC0] with x hx t ht
    have hL := geomLW_le hWc (fun _ => augX w .left) x (min t (C x)) 0
    have hR := le_geomRW hWc (fun _ => augX w .right) x (min t (C x)) 0
    change 0 < VR 0 (min t (C x)) x - VL 0 (min t (C x)) x
    apply sub_pos.2
    rcases hL.lt_or_eq with hh|hh
    · exact hh.trans_le hR
    · exact hh.trans_lt (lt_of_le_of_ne hR (Ne.symm (geom_sep hWc (fun _ => augX w .left) (fun _ => augX w .right) x _ (lt_min ht hx) 0 0 hh)))
  have hN : ∀ᵐ x ∂P, ∀ t, 0 ≤ N t x ∧ N t x ≤ D t x ∧ N t x = M t x+H t x := ae_of_all _ fun x t => by
    have hL := geomLW_le hWc (fun _ => augX w .left) x (min t (C x)) 0
    have hR := le_geomRW hWc (fun _ => augX w .right) x (min t (C x)) 0
    refine ⟨sub_nonneg.2 hL,sub_le_sub_right hR _,?_⟩
    change W (min t (C x)) x-VLs 0 t x =
      martValue (jointρ ρL ρR) (W 0 x) (fun i => jointV VL VR i 0 x)
        (W (min t (C x)) x) (fun i => jointV VL VR i (min t (C x)) x) + H t x
    unfold martValue H
    rw [Fintype.sum_sum_type,hW0]
    have hLsum : (∑ i, ρL i*(VL i (min t (C x)) x-VL i 0 x)) =
        ∑ i, ρL i*(VL i (min t (C x)) x-augX w .left i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun y : ℝ => ρL i*(VL i (min t (C x)) x-y)) (hL0 i x)
    have hRsum : (∑ j, ρR j*(VR j (min t (C x)) x-VR j 0 x)) =
        ∑ j, ρR j*(VR j (min t (C x)) x-augX w .right j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun y : ℝ => ρR j*(VR j (min t (C x)) x-y)) (hR0 j x)
    simp only [jointρ,jointV,Sum.elim_inl,Sum.elim_inr,VLs,VRs,L,sub_zero,hLsum,hRsum]
    ring
  have hpath : ∀ᵐ x ∂P, Integrable (d · x) ∧ Integrable (h · x) ∧
      (∀ u v : ℝ≥0, u ≤ v → D v x-D u x = ∫ r in (u:ℝ)..(v:ℝ), d r x) ∧
      (∀ u v : ℝ≥0, u ≤ v → H v x-H u x = ∫ r in (u:ℝ)..(v:ℝ), h r x) ∧
      ∀ᵐ r ∂(volume : Measure ℝ), 0 < r →
        if 0 < n then h r x-(N r.toNNReal x/D r.toNNReal x)*d r x ≤ -(p/8)*d r x
        else (d r x-h r x)-(1-N r.toNNReal x/D r.toNNReal x)*d r x ≤ -(p/8)*d r x := by
    filter_upwards [hpr,hb] with x hx hb'
    obtain ⟨hdi,hhi,hDprimitive,hHprimitive⟩ := gap_primitives 0 0 ρL ρR (augX w .left) (augX w .right)
      (fun i t => VLs i t x) (fun j t => VRs j t x) (fun i r => gL i r x) (fun j r => gR j r x) hx.1 hx.2
    refine ⟨hdi,hhi,fun u v _ => hDprimitive u v,fun u v _ => hHprimitive u v,?_⟩
    have hnullL : ∀ᵐ r : ℝ, 0 < r → VL 0 r.toNNReal x ≠ W r.toNNReal x := by
      apply ae_iff.2
      refine measure_mono_null ?_ (hLp 0 x).2.2.2
      intro r hr
      push Not at hr
      exact ⟨hr.1.le,hr.2⟩
    have hnullR : ∀ᵐ r : ℝ, 0 < r → VR 0 r.toNNReal x ≠ W r.toNNReal x := by
      apply ae_iff.2
      refine measure_mono_null ?_ (hRp 0 x).2.2.2
      intro r hr
      push Not at hr
      exact ⟨hr.1.le,hr.2⟩
    filter_upwards [hnullL,hnullR] with r hnl hnr hr0
    by_cases hr : r ≤ (C x:ℝ)
    · have hrt : r.toNNReal ≤ C x := Real.toNNReal_le_iff_le_coe.2 hr
      have hWb := (hb' r.toNNReal hrt).1.trans hsmallW
      have hLW : VL 0 r.toNNReal x < W r.toNNReal x := lt_of_le_of_ne (geomLW_le hWc _ x _ 0) (hnl hr0)
      have hWR : W r.toNNReal x < VR 0 r.toNNReal x := lt_of_le_of_ne (le_geomRW hWc _ x _ 0) (hnr hr0).symm
      have hdB : VR 0 r.toNNReal x-VL 0 r.toNNReal x ≤ 12*R := by linarith [(abs_le.mp (hb' _ hrt).2.1).1,(abs_le.mp (hb' _ hrt).2.2.1).2]
      have hB' : A/δ*(VR 0 r.toNNReal x-VL 0 r.toNNReal x) ≤ p :=
        (mul_le_mul_of_nonneg_left hdB (div_nonneg hA0 hδ.le)).trans hsmallD
      have hj := shifted_density_drift hw hp hsmall hn hLW hWR
        (VL := fun i => VL i r.toNNReal x) (VR := fun j => VR j r.toNNReal x)
        (fun i hi => by simp only [VL,geomLW,hi,show augX w .left 0 = 0 from rfl])
        (fun j hj => by simp only [VR,geomRW,hj,show augX w .right 0 = 0 from rfl]) hδ
        (fun i hi => remote_left_gap hWc hW0 hw hδ (hsite .left i hi) hWb)
        (fun j hj => remote_right_gap hWc hW0 hw hδ (hsite .right j hj) hWb) hA hB'
      simpa only [d,h,gL,gR,indicator_of_mem (show r ∈ Ioc (0:ℝ) (C x:ℝ) from ⟨hr0,hr⟩),D,N,L,R',VLs,VRs,min_eq_left hrt,ρL,ρR] using hj
    · simp [d,h,gL,gR,show r ∉ Ioc (0:ℝ) (C x:ℝ) from fun h => hr h.2]
  by_cases hn' : 0 < n
  · apply no_gap_entrance hMs hK hMb hDa hDc hDmono hD0 hNc (T := 1) (by positivity) hpos hN (c := p/8) (by positivity)
    filter_upwards [hpath] with x hx
    refine ⟨hx.1.intervalIntegrable,hx.2.1.intervalIntegrable,fun u v huv _ => hx.2.2.1 u v huv,
      fun u v huv _ => hx.2.2.2.1 u v huv,?_⟩
    filter_upwards [hx.2.2.2.2] with r hr hrmem
    exact by simpa [hn'] using hr hrmem.1
  · apply no_gap_entrance (M := fun t x => -M t x) (N := fun t x => D t x-N t x)
      (H := fun t x => D t x-H t x) hMs.neg hK (hMb.mono fun x hx t => by simpa using hx t)
      hDa hDc hDmono hD0 (fun x => (hDc x).sub (hNc x)) (T := 1) (by positivity) hpos
      (hN.mono fun x hx t => ⟨sub_nonneg.2 (hx t).2.1,sub_le_self _ (hx t).1,by rw [(hx t).2.2]; ring⟩)
      (c := p/8) (by positivity)
    filter_upwards [hpath,hpos] with x hx hpx
    refine ⟨hx.1.intervalIntegrable,(hx.1.sub hx.2.1).intervalIntegrable,fun u v huv _ => hx.2.2.1 u v huv,
      fun u v huv _ => ?_,?_⟩
    · change D v x-H v x-(D u x-H u x) = ∫ r in (u:ℝ)..(v:ℝ), d r x-h r x
      rw [intervalIntegral.integral_sub hx.1.intervalIntegrable hx.2.1.intervalIntegrable,←hx.2.2.1 u v huv,←hx.2.2.2.1 u v huv]
      ring
    · filter_upwards [hx.2.2.2.2] with r hr hrmem
      have hh : 0 < D r.toNNReal x := hpx _ (Real.toNNReal_pos.2 hrmem.1)
      have hratio : (D r.toNNReal x-N r.toNNReal x)/D r.toNNReal x = 1-N r.toNNReal x/D r.toNNReal x := by field_simp
      rw [hratio]
      simpa [hn'] using hr hrmem.1

end IGBlueprint.Lib.N29_4
