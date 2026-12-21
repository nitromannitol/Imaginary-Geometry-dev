import IGBlueprint.Lib.N76_1ActualDiffLaw
import IGBlueprint.Lib.N76_1ReflectionRead
import IGBlueprint.Lib.N76_1FreeTransferLength
import IGBlueprint.Lib.N21_1DiskKilled

/-! The exact reflected-disk boundary reading has twice the balanced
Dirichlet covariance at real centers. Thus the original disk law itself
satisfies the free boundary-length window estimates. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory QuantumZipper LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1LengthActualWindow

open QuantumZipper.E6 QuantumZipper.SWCore N76_1FreeWindowCore N76_1FreeTransferLength N76_1CirclePatch N76_1ActualDiffLaw
  N76_1ScalarReadings N76_1ReflectionRead N21_1Pair

/-- The real coarse radius is at most half the distance to either end of
the diameter, leaving an actual complex disk buffer for mollification. -/
theorem real_coarse_circle_buffer {x : ℝ} (hx : x∈unitI) :
    ∃ δ : ℝ,0<δ ∧ closedBall (x:ℂ) (coarseRad unitI x+δ)⊆points dWin := by
  have hRp := coarseRad_pos isOpen_unitI compl_nonempty_unitI hx
  refine ⟨coarseRad unitI x/2,half_pos hRp,?_⟩
  have hR : 2*coarseRad unitI x≤1-|x| := by
    have hR' : 2*coarseRad unitI x≤infDist x unitIᶜ := by
      unfold coarseRad
      linarith [min_le_right (1:ℝ) (infDist x unitIᶜ)]
    have hright : (1:ℝ)∈unitIᶜ := by simp [unitI]
    have hleft : (-1:ℝ)∈unitIᶜ := by simp [unitI]
    have h1 := hR'.trans (infDist_le_dist_of_mem (x:=x) hright)
    have h2 := hR'.trans (infDist_le_dist_of_mem (x:=x) hleft)
    change x∈Ioo (-1:ℝ) 1 at hx
    rw [Real.dist_eq,abs_of_neg (sub_neg.2 hx.2)] at h1
    rw [Real.dist_eq,abs_of_pos (sub_pos.2 hx.1)] at h2
    by_cases hx0 : 0≤x
    · rw [abs_of_nonneg hx0];linarith
    · rw [abs_of_neg (lt_of_not_ge hx0)];linarith
  rw [points_diskWin]
  intro y hy
  change y∈ball (0:ℂ) 1
  rw [mem_ball,dist_zero_right]
  calc
    ‖y‖ ≤ ‖y-(x:ℂ)‖+‖(x:ℂ)‖ := by simpa using norm_add_le (y-(x:ℂ)) (x:ℂ)
    _ ≤ coarseRad unitI x+coarseRad unitI x/2+|x| := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add_right (by simpa [mem_closedBall,dist_eq_norm] using hy) _
    _ < 1 := by linarith

/-- At every real center, every positive radius up to the coarse guard,
and every sample having the original raw circle limit, the actual
reflected frozen reading agrees with the scaled original field. -/
theorem reflected_small_read (g : Fld dWin)
    (hraw : ∀ z r,(z,r)∈circleDomain dWin→
      Tendsto (fun n=>g (circleTest (U:=dWin) z r n)) atTop (𝓝 (quantumCircle g z r)))
    {x r : ℝ} (hx : x∈unitI) (hr : 0<r) (hrR : r≤coarseRad unitI x) :
    quantumCircle (reflectedDisk g) (x:ℂ) r=Real.sqrt 2*quantumCircle g (x:ℂ) r := by
  obtain ⟨δ,hδ,hB⟩ := real_coarse_circle_buffer hx
  have hd : ((x:ℂ),r)∈circleDomain dWin :=
    ⟨hr,(closedBall_subset_closedBall (by linarith)).trans hB⟩
  have he : circleTerm g (x:ℂ) r=ᶠ[atTop] fun n=>g (circleTest (U:=dWin) (x:ℂ) r n) := by
    filter_upwards [scales_limit.eventually (Iio_mem_nhds hδ)] with n hn
    unfold circleTerm
    exact if_pos ⟨hr,(closedBall_subset_closedBall (by linarith)).trans hB⟩
  exact (reflected_quantumCircle g x r ((hraw (x:ℂ) r hd).congr' he.symm)).2

/-- On the same original disk probability space, the clipped process of
real reflected reads satisfies all the length window estimates, the
actual frozen vague limit, and its support properties. -/
theorem ae_actual_length_window {γ : ℝ} (hγ : γ∈Ioo 0 2)
    (hraw : ∀ᵐ g∂gffLaw dWin (fun _=>0),∀ z r,(z,r)∈circleDomain dWin→
      Tendsto (fun n=>g (circleTest (U:=dWin) z r n)) atTop (𝓝 (quantumCircle g z r)))
    (hcont : ∀ᵐ g∂gffLaw dWin (fun _=>0),ContinuousOn (fun p : ℂ×ℝ=>quantumCircle g p.1 p.2) (circleDomain dWin)) :
    ∀ᵐ g∂gffLaw dWin (fun _=>0),∃ ν,
      HasWindowProperty volume unitI (γ/2) (γ^2/4) (swC (γ/Real.sqrt 2)) (swC' (γ/Real.sqrt 2))
        (fun x r=>Real.sqrt 2*quantumCircle g (x:ℂ) (min r (coarseRad unitI x))) ν ∧
      LengthLimit γ unitI (reflectedDisk g) ν ∧ lengthLimit γ unitI (reflectedDisk g)=ν ∧
      diffuseSupport unitI (lengthLimit γ unitI (reflectedDisk g)) := by
  let P := gffLaw dWin (fun _=>0)
  letI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw diskWin_admissible locallyIntegrableOn_zero
  let T := ↥(unitI×ˢ Ioi (0:ℝ))
  let R (p : T) := coarseRad unitI p.1.1
  let r (p : T) := min p.1.2 (R p)
  let z (p : T) := (p.1.1:ℂ)
  let X (p : T) (g : Fld dWin) := quantumCircle g (z p) (r p)-quantumCircle g (z p) (R p)
  let Y (g : Fld dWin) (p : ℝ×ℝ) := Real.sqrt 2*quantumCircle g (p.1:ℂ) (min p.2 (coarseRad unitI p.1))
  have hR (p : T) : 0<R p := coarseRad_pos isOpen_unitI compl_nonempty_unitI p.2.1
  have hr (p : T) : 0<r p := lt_min p.2.2 (hR p)
  have hrR (p : T) : r p≤R p := min_le_right _ _
  have hbuf (p : T) := real_coarse_circle_buffer p.2.1
  have hne : (points dWin).Nonempty := by rw [points_diskWin];exact ⟨0,mem_ball_self one_pos⟩
  obtain ⟨hG,hzero,hcov⟩ := actual_difference_law diskWin_admissible hne hraw z r R hr hrR hbuf
  have hdiff (p : T) (g : Fld dWin) : lenDiff (Y g) p.1=Real.sqrt 2*X p g := by
    unfold lenDiff Y X z r R
    rw [min_eq_left (min_le_right _ _),min_self]
    ring
  have hG' : IsGaussianProcess (fun (p : T) g=>lenDiff (Y g) p.1) P := by
    have hscaled := IsGaussianProcess.smul (fun _ : T=>Real.sqrt 2) hG
    convert hscaled using 1
    funext p g
    exact hdiff p g
  have hzero' (p : ℝ×ℝ) (hp : p∈unitI×ˢ Ioi (0:ℝ)) : ∫ g,lenDiff (Y g) p∂P=0 := by
    simp only [hdiff (⟨p,hp⟩:T),integral_const_mul]
    change Real.sqrt 2*(∫ g,X (⟨p,hp⟩:T) g∂P)=0
    rw [show (∫ g,X (⟨p,hp⟩:T) g∂P)=0 from hzero _,mul_zero]
  have hcov' (p : ℝ×ℝ) (hp : p∈unitI×ˢ Ioi (0:ℝ)) (q : ℝ×ℝ) (hq : q∈unitI×ˢ Ioi (0:ℝ)) :
      cov[fun g=>lenDiff (Y g) p,fun g=>lenDiff (Y g) q;P]=lenDiffCov p q := by
    simp only [hdiff (⟨p,hp⟩:T),hdiff (⟨q,hq⟩:T),covariance_const_mul_left,covariance_const_mul_right]
    have hc := hcov (⟨p,hp⟩:T) (⟨q,hq⟩:T)
    change cov[X (⟨p,hp⟩:T),X (⟨q,hq⟩:T);P]=_ at hc
    rw [hc]
    unfold lenDiffCov r R z
    rw [←mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  have hYc : ∀ᵐ g∂P,ContinuousOn (Y g) (unitI×ˢ Ioi (0:ℝ)) := by
    filter_upwards [hcont] with g hg
    apply continuousOn_const.mul (hg.comp (((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (continuous_snd.min ((continuous_coarseRad unitI).comp continuous_fst))).continuousOn) ?_)
    intro p hp
    obtain ⟨δ,hδ,hB⟩ := real_coarse_circle_buffer hp.1
    exact ⟨lt_min hp.2 (coarseRad_pos isOpen_unitI compl_nonempty_unitI hp.1),
      (closedBall_subset_closedBall (by linarith [min_le_right p.2 (coarseRad unitI p.1)])).trans hB⟩
  have hYm (p : ℝ×ℝ) (_hp : p∈unitI×ˢ Ioi (0:ℝ)) : Measurable (fun g=>Y g p) :=
    measurable_const.mul ((measurable_quantumCircle dWin).comp (measurable_id.prodMk measurable_const))
  have hw := ae_hasWindowProperty_length_of_diff_gaussian hγ.1 hγ.2 hYc hYm hG' hzero' hcov'
  filter_upwards [hw,hraw] with g ⟨ν,hν⟩ hg
  refine ⟨ν,hν,lengthLimit_of_hasWindowProperty hν ?_⟩
  intro K hKU hK
  obtain ⟨δ,hδ,hKR⟩ := exists_pos_le_coarseRad_on_compact isOpen_unitI compl_nonempty_unitI hK hKU
  refine ⟨δ,hδ,fun x hx t ht=>?_⟩
  have htR := ht.2.le.trans (hKR x hx)
  obtain ⟨ε,hε,hB⟩ := real_coarse_circle_buffer (hKU hx)
  refine ⟨(closedBall_subset_closedBall (by linarith)).trans hB,?_⟩
  rw [min_eq_left htR,reflected_small_read g hg (hKU hx) ht.1 htR]

end IGBlueprint.Lib.N76_1LengthActualWindow

#print axioms IGBlueprint.Lib.N76_1LengthActualWindow.real_coarse_circle_buffer
#print axioms IGBlueprint.Lib.N76_1LengthActualWindow.reflected_small_read
#print axioms IGBlueprint.Lib.N76_1LengthActualWindow.ae_actual_length_window
