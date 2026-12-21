import IGBlueprint.Lib.N3_2RawTimeVectorBound

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- The actual free spatial argument perturbs only the last three
raw entries. Native own-map derivative bounds give a uniform
Lipschitz estimate for that perturbation. -/
theorem actual_raw_spatial_perturbation {W U a V Q J : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T t r : ℝ}
    (h : OwnData W K φ T a U) (ht : t∈Icc 0 T) (hr : 0<r)
    (hclear : Disjoint (ball (W t:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K))
    {ζ ζ₀ x : ℝ} (hx : |x-W t|≤r/8) :
    let F (j : ℕ) (z : ℝ) := (deriv^[j] (ownExt W U a φ t) z).re
    let v (z : ℝ) := Fin.append (intermediateFixedParameter W U a V Q J φ ζ ζ₀ t) ![F 0 z,F 1 z,z]
    ‖v x-v (W t)‖≤max 96 (max 1 (384/r))*|x-W t| := by
  intro F v
  let f := ownExt W U a φ t
  have hfd := (h.ownExt_props ht hclear).1
  have hxB : (x:ℂ)∈closedBall (W t:ℂ) (r/8) := by
    rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hx
  have hcB : (W t:ℂ)∈closedBall (W t:ℂ) (r/8) := mem_closedBall_self (by positivity)
  have hsub : closedBall (W t:ℂ) (r/8)⊆ball (W t:ℂ) (r/4) := closedBall_subset_ball (by linarith)
  have hsub' : closedBall (W t:ℂ) (r/8)⊆ball (W t:ℂ) (r/2) :=
    hsub.trans (ball_subset_ball (by linarith))
  have h0 := h.norm_ownExt_sub_le ht hclear (hsub' hxB) (hsub' hcB)
  have h1 := (convex_closedBall (W t:ℂ) (r/8)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz=>(hfd.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (hsub' hz)))
    (fun z hz=>h.norm_deriv2_ownExt_le ht hclear (hsub hz)) hcB hxB
  have h0' := (Complex.abs_re_le_norm (f x-f (W t))).trans h0
  have h1' := (Complex.abs_re_le_norm (deriv f x-deriv f (W t))).trans h1
  simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.sub_re] at h0' h1'
  have hMax : 0≤max 96 (max 1 (384/r)) := (by norm_num : (0:ℝ)≤96).trans (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMax (abs_nonneg _))]
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp [v,mul_nonneg hMax (abs_nonneg _)]
  · fin_cases j <;> simp only [v,Fin.append_right,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_succ,Pi.sub_apply,Real.norm_eq_abs,F,Function.iterate_zero,id_eq,Function.iterate_one]
    · exact h0'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact h1'.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))
    · simpa using mul_le_mul_of_nonneg_right
        ((le_max_left (1:ℝ) (384/r)).trans (le_max_right (96:ℝ) _)) (abs_nonneg (x-W t))

/-- Uniform jet bounds for the actual raw log field in a common
spatial radius around every positively banded driver. The fixed
time parameter is the concrete rational variational read; the
free-coordinate time derivatives are the removable dHat terms. -/
theorem exists_actual_raw_tube_bound {k ρ δ M r m : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hδ : 0<δ) (hr : 0<r) (hm : 0<m) :
    ∃ R>0,∃ C≥0,∀ {W U a V Q J : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T t : ℝ}
      (h : OwnData W K φ T a U) (ht : t∈Icc 0 T)
      (hclear : Disjoint (ball (W t:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K))
      (hm' : m≤(deriv (ownExt W U a φ t) (W t)).re) (ζ ζ₀ : ℝ),
      let F (j : ℕ) (z : ℝ) := (deriv^[j] (ownExt W U a φ t) z).re
      let v (z : ℝ) := Fin.append (intermediateFixedParameter W U a V Q J φ ζ ζ₀ t)
        ![F 0 z,F 1 z,z]
      let v₁ (z : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 1 z,F 2 z,1]
      let v₂ (z : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 2 z,F 3 z,0]
      let v₃ (z : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 3 z,F 4 z,0]
      let vt (z : ℝ) := Fin.append (intermediateFixedParameterTime W U a V Q J φ ζ ζ₀ t)
        ![(dHat (ownExt W U a φ t) (W t) z).re,(deriv (dHat (ownExt W U a φ t) (W t)) z).re,0]
      v (W t)∈rawSafeBand δ M→∀ z,|z-W t|≤R→
        v z∈safeRawLog ∧
        |intermediateRawLog k ρ (v z)|≤C ∧
        |jetLift (intermediateRawLog k ρ) (v z,v₁ z)|≤C ∧
        |jetLift (jetLift (intermediateRawLog k ρ)) ((v z,v₁ z),(v₁ z,v₂ z))|≤C ∧
        |jetLift (jetLift (jetLift (intermediateRawLog k ρ)))
          (((v z,v₁ z),(v₁ z,v₂ z)),((v₁ z,v₂ z),(v₂ z,v₃ z)))|≤C ∧
        |jetLift (intermediateRawLog k ρ) (v z,vt z)|≤C := by
  obtain ⟨R₀,hR₀,B,hB,hR₀r,hDH⟩ := exists_own_dHat_bounds hr hm
  obtain ⟨η,hη,d,hd,hnear⟩ := rawSafeBand_uniform_neighborhood (M:=M) hδ
  let A := max 96 (max 1 (384/r))
  have hA : 0<A := (by norm_num : (0:ℝ)<96).trans_le (le_max_left _ _)
  let R := min R₀ (η/A)
  have hR : 0<R := lt_min hR₀ (div_pos hη hA)
  let J₀ := max 1 (max 96 (max (384/r) (max (3072/r^2) (49152/r^3))))
  have hJ₀ : 0<J₀ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨L,hL,hTime⟩ := raw_fixed_time_uniform_bound (M:=M) (C:=J₀) hδ
  let Jb := max J₀ (max L B)
  obtain ⟨C,hC,hJet⟩ := actual_raw_jet_bound (k:=k) (ρ:=ρ) (δ:=d) (M:=M+η) (J:=Jb) hk hk4 hρ hd
  refine ⟨R,hR,C,hC,?_⟩
  intro W U a V Q J K φ T t h ht hclear hm' ζ ζ₀ F v v₁ v₂ v₃ vt hsafe z hz
  have hz₀ : |z-W t|≤R₀ := hz.trans (min_le_left _ _)
  have hz₈ : |z-W t|≤r/8 := hz₀.trans (hR₀r.trans (by linarith))
  have hPert := actual_raw_spatial_perturbation h ht hr hclear (ζ:=ζ) (ζ₀:=ζ₀) hz₈
  have hvnear : ‖v z-v (W t)‖≤η := by
    apply hPert.trans
    calc A*|z-W t|≤A*(η/A) := mul_le_mul_of_nonneg_left (hz.trans (min_le_right _ _)) hA.le
      _=η := by field_simp [hA.ne']
  have hv := hnear _ hsafe _ hvnear
  have hzB : (z:ℂ)∈ball (W t:ℂ) (r/16) := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hz₀.trans_lt (hR₀r.trans_lt (by linarith))
  have hzDH : (z:ℂ)∈ball (W t:ℂ) (2*R₀) := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hz₀.trans_lt (by linarith)
  have hD₁ (w : ℂ) (hw : w∈ball (W t:ℂ) (r/16)) : ‖deriv (ownExt W U a φ t) w‖≤J₀ :=
    (h.norm_deriv_ownExt_le ht hclear (ball_subset_ball (by linarith) hw)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hD₂ (w : ℂ) (hw : w∈ball (W t:ℂ) (r/16)) : ‖deriv (deriv (ownExt W U a φ t)) w‖≤J₀ :=
    (h.norm_deriv2_ownExt_le ht hclear (ball_subset_ball (by linarith) hw)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hD₃ (w : ℂ) (hw : w∈ball (W t:ℂ) (r/16)) : ‖deriv (deriv (deriv (ownExt W U a φ t))) w‖≤J₀ :=
    (h.norm_deriv3_ownExt_le ht hclear (ball_subset_ball (by linarith) hw)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hD₄ : ‖deriv (deriv (deriv (deriv (ownExt W U a φ t)))) z‖≤J₀ :=
    (h.norm_deriv4_ownExt_le ht hclear hzB).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hA2 : |frzA W U a φ 2 t|≤J₀ := (Complex.abs_re_le_norm _).trans
    (by simpa [frzA,Function.iterate_succ_apply'] using hD₂ (W t) (mem_ball_self (by positivity)))
  have hA3 : |frzA W U a φ 3 t|≤J₀ := (Complex.abs_re_le_norm _).trans
    (by simpa [frzA,Function.iterate_succ_apply'] using hD₃ (W t) (mem_ball_self (by positivity)))
  have hmt : ‖intermediateFixedParameterTime W U a V Q J φ ζ ζ₀ t‖≤L := by
    have hh := hTime (v (W t)) hsafe _ _ hA2 hA3
    convert hh using 1
    funext i
    fin_cases i <;> simp [rawFixedTimeRead,v,F,intermediateFixedParameterTime,intermediateFixedParameter,frzRate,frzA]
  have hJb : 0≤Jb := hJ₀.le.trans (le_max_left _ _)
  have hFj (j : Fin 4) : |F (j.val+1) z|≤Jb := by
    fin_cases j <;> simp only [F,Function.iterate_succ_apply',Function.iterate_zero,id_eq] <;>
      exact (Complex.abs_re_le_norm _).trans ((by first | exact hD₁ _ hzB | exact hD₂ _ hzB |
        exact hD₃ _ hzB | exact hD₄).trans (le_max_left _ _))
  have hvec {P : Fin 10→ℝ} {u : Fin 3→ℝ} (hP : ‖P‖≤Jb) (hu : ∀ i,|u i|≤Jb) :
      Fin.append P u∈closedBall 0 Jb := by
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg hJb]
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa using (pi_norm_le_iff_of_nonneg hJb).1 hP j
    · simpa [Real.norm_eq_abs] using hu j
  have hv₁ : v₁ z∈closedBall 0 Jb := hvec (by simpa using hJb) (by
    intro i;fin_cases i <;> simp [hFj,show 1≤Jb from (le_max_left _ _).trans (le_max_left _ _)])
  have hv₂ : v₂ z∈closedBall 0 Jb := hvec (by simpa using hJb) (by
    intro i;fin_cases i <;> simp [hFj,hJb])
  have hv₃ : v₃ z∈closedBall 0 Jb := hvec (by simpa using hJb) (by
    intro i;fin_cases i <;> simp [hFj,hJb])
  obtain ⟨-,hbD,hbD'⟩ := hDH h ht hclear hm' _ hzDH
  have hvt : vt z∈closedBall 0 Jb := hvec
    (hmt.trans ((le_max_left _ _).trans (le_max_right _ _))) (by
    intro i
    fin_cases i
    · exact (Complex.abs_re_le_norm _).trans (hbD.trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (Complex.abs_re_le_norm _).trans (hbD'.trans ((le_max_right _ _).trans (le_max_right _ _)))
    · simpa using hJb)
  exact ⟨protectedRawRange_subset hd hv,hJet _ hv _ hv₁ _ hv₂ _ hv₃ _ hvt⟩

end IGBlueprint.Lib.N3_2
