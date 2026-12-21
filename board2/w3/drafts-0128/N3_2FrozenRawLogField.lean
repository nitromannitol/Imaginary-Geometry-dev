import IGBlueprint.Lib.N3_2ProtectedColumnRawBand
import IGBlueprint.Lib.N3_2ZhanDriftFieldAssembly

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The five functions of the actual physical one-time log field.
Their raw parameters are the original force paths and exact frozen
chart quantities, and their four jets are the actual derivatives
of the same smooth numerical function. -/
structure FrozenLogField where
  val : ℝ→ℝ→ℝ
  dx : ℝ→ℝ→ℝ
  dxx : ℝ→ℝ→ℝ
  dxxx : ℝ→ℝ→ℝ
  dt : ℝ→ℝ→ℝ

def actualFrozenLogField (k ρ : ℝ) (W U a V Q J : ℝ→ℝ)
    (φ : ℂ→ℂ) (ζ ζ₀ : ℝ) : FrozenLogField :=
  let m := intermediateFixedParameter W U a V Q J φ ζ ζ₀
  let mt := intermediateFixedParameterTime W U a V Q J φ ζ ζ₀
  let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W U a φ t) x).re
  let v (t x : ℝ) := Fin.append (m t) ![F 0 t x,F 1 t x,x]
  let v₁ (t x : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 1 t x,F 2 t x,1]
  let v₂ (t x : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 2 t x,F 3 t x,0]
  let v₃ (t x : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 3 t x,F 4 t x,0]
  let vt (t x : ℝ) := Fin.append (mt t)
    ![(dHat (ownExt W U a φ t) (W t) x).re,(deriv (dHat (ownExt W U a φ t) (W t)) x).re,0]
  let f := intermediateRawLog k ρ
  ⟨fun t x=>f (v t x),
   fun t x=>jetLift f (v t x,v₁ t x),
   fun t x=>jetLift (jetLift f) ((v t x,v₁ t x),(v₁ t x,v₂ t x)),
   fun t x=>jetLift (jetLift (jetLift f))
      (((v t x,v₁ t x),((v₁ t x),(v₂ t x))),((v₁ t x,v₂ t x),(v₂ t x,v₃ t x))),
   fun t x=>jetLift f (v t x,vt t x)⟩

/-- The fixed-coordinate parameter time vector is the explicit
rational read of the actual driver record. -/
theorem fixedParameterTime_eq_raw {W U a V Q J : ℝ→ℝ} {φ : ℂ→ℂ} {ζ ζ₀ t : ℝ} :
    intermediateFixedParameterTime W U a V Q J φ ζ ζ₀ t =
      rawFixedTimeRead (Fin.append (intermediateFixedParameter W U a V Q J φ ζ ζ₀ t)
        ![frzA W U a φ 0 t,frzA W U a φ 1 t,W t])
        (frzA W U a φ 2 t) (frzA W U a φ 3 t) := by
  funext i
  fin_cases i <;> simp [intermediateFixedParameterTime,rawFixedTimeRead,intermediateFixedParameter,frzRate]

/-- Uniform local log fields along every positive band with actual
safe driver coordinates and the specified force and exterior-map
time equations. The analytic spatial radius is independent of the
band path and of the local time box. -/
theorem exists_actual_frozen_log_boxes {k ρ δ M r m : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hδ : 0<δ) (hr : 0<r) (hm : 0<m) :
    ∃ R>0,∃ C≥0,∀ {W U a V Q J : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T e S ζ ζ₀ : ℝ}
      (h : OwnData W K φ T a U) (heS : e≤S) (hI : Icc e S⊆Icc 0 T)
      (hclear : ∀ t∈Icc e S,Disjoint (ball (W t:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K))
      (hm' : ∀ t∈Icc e S,m≤(deriv (ownExt W U a φ t) (W t)).re)
      (hraw : ∀ t∈Icc e S,Fin.append (intermediateFixedParameter W U a V Q J φ ζ ζ₀ t)
        ![frzA W U a φ 0 t,frzA W U a φ 1 t,W t]∈rawSafeBand δ M)
      (hmc : ContinuousOn (intermediateFixedParameter W U a V Q J φ ζ ζ₀) (Icc e S))
      (hmd : ∀ t∈Icc e S,HasDerivWithinAt (intermediateFixedParameter W U a V Q J φ ζ ζ₀)
        (intermediateFixedParameterTime W U a V Q J φ ζ ζ₀ t) (Icc e S) t)
      (t : ℝ) (ht : t∈Icc e S),
      let L := actualFrozenLogField k ρ W U a V Q J φ ζ ζ₀
      ∃ b c : ℝ,(e<S→b<c) ∧ Icc b c⊆Icc e S ∧ Icc b c∈𝓝[Icc e S] t ∧ t∈Icc b c ∧
        (∀ s∈Icc b c,Disjoint (ball (W t:ℂ) (8*R)) ((fun z=>fwdMap W s z+W s) '' K)) ∧
        (∀ s∈Icc b c,(W s:ℂ)∈ball (W t:ℂ) (4*R)) ∧
        (∀ s∈Icc b c,∀ z∈ball (W t:ℂ) (4*R),dslope (ownExt W U a φ s) (W s) z≠0) ∧
        IsLogField L.val L.dx L.dxx L.dxxx L.dt b c (W t) R C := by
  obtain ⟨R₀,hR₀,C,hC,hbound⟩ := exists_actual_raw_tube_bound hk hk4 hρ hδ hr hm
  obtain ⟨R₁,hR₁,B,hB,hR₁r,hDH⟩ := exists_own_dHat_bounds hr hm
  let R := min (R₀/8) (R₁/8)
  have hR : 0<R := lt_min (by positivity) (by positivity)
  have hR0 : R≤R₀/8 := min_le_left _ _
  have hR1 : R≤R₁/8 := min_le_right _ _
  refine ⟨R,hR,C,hC,?_⟩
  intro W U a V Q J K φ T e S ζ ζ₀ h heS hI hclear hm' hraw hmc hmd t ht L
  have hWc := h.cont.continuousOn.mono hI
  obtain ⟨η,hη,hηnear⟩ := Metric.mem_nhdsWithin_iff.1
    ((hWc t ht).preimage_mem_nhdsWithin (ball_mem_nhds (W t) hR))
  let b := max e (t-η/2)
  let c := min S (t+η/2)
  have hJ : Icc b c⊆Icc e S := fun s hs=>⟨(le_max_left _ _).trans hs.1,hs.2.trans (min_le_left _ _)⟩
  have htJ : t∈Icc b c := ⟨max_le ht.1 (by linarith),le_min ht.2 (by linarith)⟩
  have hJn : Icc b c∈𝓝[Icc e S] t := by
    refine mem_of_superset (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds t (half_pos hη))) self_mem_nhdsWithin) ?_
    intro s hs
    have hh := mem_ball.1 hs.1
    rw [Real.dist_eq,abs_lt] at hh
    exact ⟨max_le hs.2.1 (by linarith),le_min hs.2.2 (by linarith)⟩
  have hnear (s : ℝ) (hs : s∈Icc b c) : |W s-W t|<R := by
    have hs' : s∈ball t η∩Icc e S := by
      refine ⟨?_,hJ hs⟩
      rw [mem_ball,Real.dist_eq,abs_lt]
      have hl := (le_max_right e (t-η/2)).trans hs.1
      have hu := hs.2.trans (min_le_right S (t+η/2))
      constructor <;> linarith
    simpa [mem_ball,Real.dist_eq] using hηnear hs'
  let r' := 4*R
  have hr' : 0<r' := by dsimp [r'];positivity
  have hdisj (s : ℝ) (hs : s∈Icc b c) :
      Disjoint (ball (W t:ℂ) (2*r')) ((fun z=>fwdMap W s z+W s) '' K) := by
    apply (hclear s (hJ hs)).mono_left
    intro z hz
    rw [mem_ball] at hz ⊢
    have hh : dist (W t:ℂ) (W s:ℂ)<R := by
      rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
      exact hnear s hs
    have hRr : R≤r/256 := by linarith
    linarith [dist_triangle z (W t:ℂ) (W s:ℂ)]
  have hWm (s : ℝ) (hs : s∈Icc b c) : (W s:ℂ)∈ball (W t:ℂ) r' := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (hnear s hs).trans (by dsimp [r'];linarith)
  have hq (s : ℝ) (hs : s∈Icc b c) (z : ℂ) (hz : z∈ball (W t:ℂ) r') :
      dslope (ownExt W U a φ s) (W s) z≠0 := by
    have hz' : z∈ball (W s:ℂ) (2*R₁) := by
      rw [mem_ball] at hz ⊢
      have hh : dist (W t:ℂ) (W s:ℂ)<R := by
        rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
        exact hnear s hs
      dsimp [r'] at hz
      linarith [dist_triangle z (W t:ℂ) (W s:ℂ)]
    exact norm_pos_iff.1 ((half_pos hm).trans_le
      (hDH h (hI (hJ hs)) (hclear s (hJ hs)) (hm' s (hJ hs)) z hz').1)
  have hrawc : ContinuousOn (fun s=>Fin.append (intermediateFixedParameter W U a V Q J φ ζ ζ₀ s)
      ![frzA W U a φ 0 s,frzA W U a φ 1 s,W s]) (Icc e S) := by
    apply continuousOn_pi.2
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa using (continuousOn_pi.1 hmc j)
    · fin_cases j <;> simp only [Fin.append_right,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
      · exact (h.continuousOn_frzA 0).mono hI
      · exact (h.continuousOn_frzA 1).mono hI
      · exact hWc
  have hmt : ContinuousOn (intermediateFixedParameterTime W U a V Q J φ ζ ζ₀) (Icc e S) := by
    simp_rw [fixedParameterTime_eq_raw]
    exact rawFixedTimeRead_continuousOn.comp
      (hrawc.prodMk (((h.continuousOn_frzA 2).mono hI).prodMk ((h.continuousOn_frzA 3).mono hI)))
      (fun s hs=>⟨rawSafeBand_subset hδ (hraw s hs),mem_univ _⟩)
  have hTube (s : ℝ) (hs : s∈Icc b c) (z : ℝ) (hz : z∈Icc (W t-3*R) (W t+3*R)) :
      Fin.append (intermediateFixedParameter W U a V Q J φ ζ ζ₀ s)
        ![(ownExt W U a φ s z).re,(deriv (ownExt W U a φ s) z).re,z]∈safeRawLog ∧
      |L.val s z|≤C ∧ |L.dx s z|≤C ∧ |L.dxx s z|≤C ∧ |L.dxxx s z|≤C ∧ |L.dt s z|≤C := by
    have hzW : |z-W s|≤R₀ := by
      have hh : |z-W t|≤3*R := abs_le.2 ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hd := abs_add_le (z-W t) (W t-W s)
      rw [show z-W t+(W t-W s)=z-W s by ring,abs_sub_comm (W t)] at hd
      exact hd.trans (by linarith [hnear s hs])
    simpa [L,actualFrozenLogField,Function.iterate_zero,Function.iterate_one] using
      hbound h (hI (hJ hs)) (hclear s (hJ hs)) (hm' s (hJ hs)) ζ ζ₀
        (by simpa [frzA] using hraw s (hJ hs)) z hzW
  have hbc (heS' : e<S) : b<c := max_lt (lt_min heS' (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  refine ⟨b,c,hbc,hJ,hJn,htJ,?_,hWm,hq,?_⟩
  · simpa [r',show 2*(4*R)=8*R by ring] using hdisj
  · exact actual_own_parameter_box h (hJ.trans hI) hdisj hWm hq hR (by dsimp [r'];linarith)
      (hmc.mono hJ) (hmt.mono hJ) (fun s hs=>(hmd s (hJ hs)).mono hJ) hk hk4 hρ
      (fun s hs z hz=>(hTube s hs z hz).1) C hC (fun s hs z hz=>(hTube s hs z hz).2)

end IGBlueprint.Lib.N3_2
