import IGBlueprint.Lib.N29_4ShiftSample

set_option autoImplicit false
set_option maxHeartbeats 1500000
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
  have hMb : ∀ᵐ x ∂P, ∀ t, |M t x| ≤ K := hb.mono fun x hx t => (hx _ (min_le_right _ _)).2.2.2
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
  have hLa : StronglyAdapted G L := stronglyAdapted_stoppedProcess_of_continuous
    (stronglyAdapted_geomLW hWa hWc measurable_const 0) (fun x => (hLp 0 x).1) hC
  have hRa : StronglyAdapted G R' := stronglyAdapted_stoppedProcess_of_continuous
    (stronglyAdapted_geomRW hWa hWc measurable_const 0) (fun x => (hRp 0 x).1) hC
  have hDa : StronglyAdapted G D := fun t => (hRa t).sub (hLa t)
  have hpos : ∀ᵐ x ∂P, ∀ t : ℝ≥0, 0 < t → 0 < D t x := by
    filter_upwards [hC0] with x hx t ht
    have hL := geomLW_le hWc (fun _ => augX w .left) x (min t (C x)) 0
    have hR := le_geomRW hWc (fun _ => augX w .right) x (min t (C x)) 0
    apply sub_pos.2
    rcases hL.lt_or_eq with hh|hh
    · exact hh.trans_le hR
    · exact hh.trans_lt (lt_of_le_of_ne hR (Ne.symm (geom_sep hWc (fun _ => augX w .left) (fun _ => augX w .right) x _ (lt_min ht hx) 0 0 hh)))
  have hN : ∀ᵐ x ∂P, ∀ t, 0 ≤ N t x ∧ N t x ≤ D t x ∧ N t x = M t x+H t x := ae_of_all _ fun x t => by
    have hL := geomLW_le hWc (fun _ => augX w .left) x (min t (C x)) 0
    have hR := le_geomRW hWc (fun _ => augX w .right) x (min t (C x)) 0
    refine ⟨sub_nonneg.2 hL,sub_le_sub_right hR _,?_⟩
    unfold M H N martProc martValue
    change _ = W (min t (C x)) x-W 0 x+1/2*(∑ i : Fin (w.left.length+1) ⊕ Fin (w.right.length+1), _) + _
    rw [Fintype.sum_sum_type,hW0]
    simp only [jointρ,jointV,Sum.elim_inl,Sum.elim_inr,hL0,hR0]
    rfl
  sorry

end IGBlueprint.Lib.N29_4
