import IGBlueprint.Lib.N28_2ClosureOpening
import IGBlueprint.Lib.N29_1OpeningDiskChart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- In a unit-radius opening with a high imaginary target, the
entire closed source cap shrinks uniformly to the driving access.
The estimate is independent of the lifted driving angle. -/
theorem opening_high_target_bound (w v ρ x L : ℝ) (hL : 2<L)
    {y : ℂ} (hy : ‖y‖≤2) :
    ‖(PlaneTurn.before w v ρ ((L:ℂ)*I) 1 x).f y-cis w‖≤4/(L-2) := by
  let o := PlaneTurn.before w v ρ ((L:ℂ)*I) 1 x
  have hL0 : (L:ℂ)≠0 := Complex.ofReal_ne_zero.2 (by linarith)
  have htarget : (L:ℂ)*I≠0 := mul_ne_zero hL0 I_ne_zero
  have hden : y+(L:ℂ)*I≠0 := by
    intro he
    have hh : ‖y‖=L := by
      rw [show y= -((L:ℂ)*I) by linear_combination he,norm_neg,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    linarith
  have hPole : o.poleImage= -cis w := by
    change cis w*star ((L:ℂ)*I)/((L:ℂ)*I)=_
    rw [star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    field_simp [htarget,hL0,I_ne_zero]
    ring
  have hEq : o.f y-cis w= -((2:ℂ)*cis w*y)/(y+(L:ℂ)*I) := by
    unfold Opening.f
    change o.poleImage*(y-(L:ℂ)*I)/(y-star ((L:ℂ)*I))-cis w=_
    rw [hPole,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    rw [show y-((L:ℂ)*(-I))=y+(L:ℂ)*I by ring]
    field_simp [hden]
    ring
  have hnorm : ‖(L:ℂ)*I‖=L := by rw [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have hl : L-2≤‖y+(L:ℂ)*I‖ := by
    have h := norm_sub_le (y+(L:ℂ)*I) y
    rw [show y+(L:ℂ)*I-y=(L:ℂ)*I by ring,hnorm] at h
    linarith
  rw [show (PlaneTurn.before w v ρ ((L:ℂ)*I) 1 x).f y=o.f y from rfl,hEq,norm_div,norm_neg,norm_mul,norm_mul,
    show ‖(2:ℂ)‖=2 by norm_num,show ‖cis w‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
  apply div_le_div₀ (by positivity) (by linarith) (by linarith) hl

/-- The same opening extends continuously on the closed observation
cap and maps it into the closed reciprocal disk. -/
theorem opening_high_target_closed (w v ρ x L : ℝ) (hL : 8<L) :
    let o := PlaneTurn.before w v ρ ((L:ℂ)*I) 1 x
    MapsTo o.f (closure (halfDisk 2)) (closure D) := by
  intro o
  have hzi : 8*(1:ℝ)<((L:ℂ)*I).im := by simpa [Complex.mul_im] using hL
  obtain ⟨hLog,_⟩ := N29_1.opening_log_specs w v ρ ((L:ℂ)*I) 1 x zero_lt_one hzi
  have hBig : closure (halfDisk 2)⊆ball (0:ℂ) (3*1) := by
    refine (closure_mono (inter_subset_right : halfDisk 2⊆ball (0:ℂ) 2)).trans ?_
    rw [closure_ball _ (by norm_num : (2:ℝ)≠0)]
    exact closedBall_subset_ball (by norm_num)
  have hCont : ContinuousOn o.f (closure (halfDisk 2)) :=
    (Complex.continuous_exp.comp_continuousOn (hLog.1.continuousOn.mono hBig)).congr
      (fun z hz=>(hLog.2.2 z (hBig hz)).symm)
  have hMaps : MapsTo o.f (halfDisk 2) D := by
    intro y hy
    have h := (N29_1.opening_full_disk w v ρ ((L:ℂ)*I) 1 x (by linarith)).2.mapsTo hy.1
    exact (show points dWin=D from isOpen_ball.interior_eq) ▸ h
  exact hMaps.closure_of_continuousOn hCont

/-- The normalized closed cap in a fixed actual reciprocal chart
lies in any prescribed physical neighborhood of its tip for all
sufficiently high targets in the explicit countable list. -/
theorem opening_high_target_shrinks {f : SphereMap} {w v ρ x : ℝ} {V : Set Sph}
    (hf : ContinuousOn f (closure disc)) (hV : V∈𝓝 (f (pt (cis w)))) :
    ∀ᶠ n : ℕ in atTop,∀ y∈closure (halfDisk 2),
      f (pt ((PlaneTurn.before w v ρ ((((n:ℝ)+9):ℂ)*I) 1 x).f y))∈V := by
  have hw : cis w∈closure D := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall (SectorSeparation.cis_mem_circle _)
  have hCont : ContinuousWithinAt (f∘pt) (closure D) (cis w) := by
    apply ContinuousOn.comp hf OnePoint.continuous_coe.continuousOn _ _ hw
    intro z hz
    rw [N20_0.closure_disc_eq_image]
    exact mem_image_of_mem _ hz
  have hNear := hCont.eventually hV
  obtain ⟨N,hN,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNear
  obtain ⟨ε,hε,hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨M,hM⟩ := exists_nat_gt (4/ε)
  filter_upwards [eventually_ge_atTop M] with n hn y hy
  have hNorm : ‖y‖≤2 := by
    have h := closure_mono (inter_subset_right : halfDisk 2⊆ball (0:ℂ) 2) hy
    rw [closure_ball _ (by norm_num : (2:ℝ)≠0),mem_closedBall_zero_iff] at h
    exact h
  let L : ℝ := n+9
  let o := PlaneTurn.before w v ρ ((L:ℂ)*I) 1 x
  have hL : 8<L := by dsimp [L];linarith [show 0≤(n:ℝ) from Nat.cast_nonneg _]
  have hM' : 4/ε<L-2 := by
    have hh : (M:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    dsimp [L]
    linarith
  have hsmall : 4/(L-2)<ε := (div_lt_iff₀ (by linarith)).2 (by
    have h := (div_lt_iff₀ hε).1 hM'
    nlinarith)
  apply hSub
  refine ⟨hεN (mem_ball.2 ?_),opening_high_target_closed w v ρ x L hL hy⟩
  rw [dist_eq_norm]
  exact (opening_high_target_bound w v ρ x L (by linarith) hNorm).trans_lt hsmall

end IGBlueprint.Lib.N28_2
