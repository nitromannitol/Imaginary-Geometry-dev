import IGBlueprint.Lib.N27_5GateRemoval
import IGBlueprint.Lib.N27_5RegularOpeningRead

/-! Local boundedness required at the two exceptional launch
points follows from the bounded ordinary disk prescription, the
actual odd harmonic corrections and the common integer lift.
The positive local coordinate also covers an entire smaller
upper half-ball, so the same bound holds in common coordinates. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical Real N25Bank

namespace IGBlueprint.Lib.N27_5GateBound
open N27_5GroundedBank N27_5GateFlankTransfer

/-- Every finite reciprocal disk prescription is globally bounded
as a function of its finite principal arguments. -/
theorem circle_mean_bound (a : CircleWord) (q C : ℝ) :
    ∃ B : ℝ,∀ z : ℂ,|a.harmonic q C z|≤B := by
  let K := C-(a.w+(∑ i,a.ρ i*a.v i)/2)/Real.sqrt q
  refine ⟨|K|+|2/Real.sqrt q|*π+(∑ i,|a.ρ i/Real.sqrt q|*π),?_⟩
  intro z
  let v := 2/Real.sqrt q*(1-z*cis (-a.w)).arg
  let F (i : a.Idx) := a.ρ i/Real.sqrt q*(1-z*cis (-a.v i)).arg
  change |K-v-∑ i,F i|≤_
  have hv : |v|≤|2/Real.sqrt q|*π := by
    unfold v
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)
  have hSum : |∑ i,F i|≤∑ i,|a.ρ i/Real.sqrt q|*π := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_ )
    unfold F
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl hv)) hSum)

/-- The two normalized opening logarithms are holomorphic on the
larger ball. Their correction is bounded on each smaller closed
ball, including all real base points. -/
theorem opening_mean_bound {o : Opening} {p : Seed} {r s : ℝ}
    (hs : s<r) (hL : ContinuousOn o.lift (ball (0:ℂ) r))
    (hD : ContinuousOn o.dlift (ball (0:ℂ) r)) :
    ∃ B : ℝ,∀ z∈halfDisk s,|o.a.harmonic p.q p.C (o.f z)+o.correction p.q p.b z|≤B := by
  obtain ⟨C,hC⟩ := circle_mean_bound o.a p.q p.C
  have hCorr : ContinuousOn (o.correction p.q p.b) (ball (0:ℂ) r) := by
    unfold Opening.correction
    exact (((continuous_im.comp_continuousOn hL).const_mul _).add
      ((continuous_re.comp_continuousOn hL).const_mul _)).sub
        ((continuous_im.comp_continuousOn hD).const_mul _)
  obtain ⟨D,hD'⟩ := isCompact_closedBall.bddAbove_image
    ((hCorr.mono (closedBall_subset_ball hs)).abs)
  refine ⟨C+D,?_⟩
  intro z hz
  exact (abs_add_le _ _).trans (add_le_add (hC (o.f z))
    (hD' (mem_image_of_mem _ (ball_subset_closedBall hz.2))))

/-- The true odd harmonic correction is bounded on a smaller
upper half-ball, because its extension is continuous on the
corresponding compact closed disk. -/
theorem odd_correction_bound {f : ℂ→ℝ} {r s : ℝ} (hs : s<r)
    (hOdd : OddAcrossHyp[r,f]) : ∃ B : ℝ,∀ z∈halfDisk s,|f z|≤B := by
  obtain ⟨v,hv,he,_⟩ := hOdd
  have hc : ContinuousOn v (closedBall (0:ℂ) s) :=
    (N22_1.continuousOn_of_harmonic hv).mono (closedBall_subset_ball hs)
  obtain ⟨B,hB⟩ := isCompact_closedBall.bddAbove_image hc.abs
  refine ⟨B,?_⟩
  intro z hz
  rw [←he ⟨hz.1,ball_subset_ball hs.le hz.2⟩]
  exact hB (mem_image_of_mem _ (ball_subset_closedBall hz.2))

/-- Transfer the bounded earlier-bank correction through its
actual local transition to the other chart. -/
theorem bound_of_bank_comp {f g : ℂ→ℝ} {T : ℂ→ℂ} {r s : ℝ}
    (hMap : MapsTo T (halfDisk s) (halfDisk r))
    (he : EqOn g (f∘T) (halfDisk s))
    (hB : ∃ C : ℝ,∀ z∈halfDisk r,|f z|≤C) :
    ∃ C : ℝ,∀ z∈halfDisk s,|g z|≤C := by
  obtain ⟨C,hC⟩ := hB
  exact ⟨C,fun z hz=>by rw [he hz];exact hC _ (hMap hz)⟩

/-- The common corrected mean restricted to the original opening
has a uniform local bound. Keep the original and union mean
corrections and the actual integer derivative turn in the same
physical chart. -/
theorem corrected_source_bound {F f T : ℂ→ℂ} {m m₀ a b : ℂ→ℝ}
    (k : ℝ) {r : ℝ} {j : ℤ}
    (hEq : EqOn (F∘T) f (halfDisk r))
    (hUnion : ∃ C : ℝ,∀ z∈halfDisk r,|m (f z)-m₀ (f z)|≤C)
    (hOwn : ∃ D : ℝ,∀ z∈halfDisk r,|m₀ (f z)-chi k*b z|≤D)
    (hLift : ∀ z∈halfDisk r,b z-a (T z)=(deriv T z).arg+(j:ℝ)*fullTurn) :
    ∃ E : ℝ,∀ z∈halfDisk r,|m (F (T z))-chi k*a (T z)|≤E := by
  obtain ⟨C,hC⟩ := hUnion
  obtain ⟨D,hD⟩ := hOwn
  refine ⟨C+D+|chi k|*(π+|(j:ℝ)*fullTurn|),?_⟩
  intro z hz
  have h := hEq hz
  change F (T z)=f z at h
  rw [h,show m (f z)-chi k*a (T z)=
    (m (f z)-m₀ (f z))+(m₀ (f z)-chi k*b z)+chi k*(b z-a (T z)) by ring,hLift z hz]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_arg_le_pi _) le_rfl)) (abs_nonneg _)

/-- A reflected coordinate with positive derivative covers an
entire smaller upper half-ball about its real image. Every target
there has a source in the specified actual local collar. -/
theorem exists_upper_cover {T : ℂ→ℂ} {x y r : ℝ} (hr : 0<r)
    (hT : DifferentiableOn ℂ T (ball (x:ℂ) r))
    (hReal : ∀ z∈ball (x:ℂ) r,z.im=0→(T z).im=0)
    (hMap : MapsTo T (ball (x:ℂ) r∩H) H) (hxy : T x=(y:ℂ))
    {d : ℝ} (hd : 0<d) (hDeriv : deriv T x=(d:ℂ)) :
    ∃ R>0,ball (y:ℂ) R∩H⊆T '' (ball (x:ℂ) r∩H) := by
  have hConj := conjugate_of_real hr hT hReal
  obtain ⟨s,hs,hsr,R,hR,_,F,hF,_,_,_,_,hFT,hTF,_,_,_⟩ :=
    N59_2.reflected_inverse_collar hr (show (0:ℝ)<1 by norm_num) hT
      hConj hMap hxy hd hDeriv
  have hFy : F y=x := by rw [←hxy];exact hFT _ (mem_ball_self hs)
  have hFc : ContinuousAt F (y:ℂ) :=
    (hF.differentiableAt (ball_mem_nhds _ hR)).continuousAt
  have hev : ∀ᶠ z in 𝓝 (y:ℂ),F z∈ball (x:ℂ) s := by
    apply hFc.eventually_mem
    rw [hFy]
    exact ball_mem_nhds _ hs
  obtain ⟨R',hR',hNear⟩ := Metric.eventually_nhds_iff.1 hev
  let ε := min R R'/2
  have hε : 0<ε := by dsimp [ε];positivity
  have hεR : ε<R := by dsimp [ε];linarith [min_le_left R R']
  have hεR' : ε<R' := by dsimp [ε];linarith [min_le_right R R']
  refine ⟨ε,hε,?_⟩
  intro w hw
  have hwR := ball_subset_ball hεR.le hw.1
  have hFs := hNear (ball_subset_ball hεR'.le hw.1)
  have hFr := ball_subset_ball hsr.le hFs
  have hTFw := hTF w hwR
  have hSide : F w∈H := by
    change 0<(F w).im
    by_contra! hn
    rcases lt_or_eq_of_le hn with hneg|hzero
    · have hUpper : conj (F w)∈H := by change 0<(conj (F w)).im;rw [conj_im];linarith
      have hContr : T (conj (F w))∈H := hMap ⟨N4_1.conj_mem_ball hFr,hUpper⟩
      rw [hConj _ hFr,hTFw] at hContr
      change 0<(conj w).im at hContr
      rw [conj_im] at hContr
      exact (not_lt_of_ge (show 0≤w.im from hw.2.le)) (by linarith : w.im<0)
    · have hContr := hReal _ hFr hzero
      rw [hTFw] at hContr
      exact (ne_of_gt hw.2) hContr
  exact ⟨F w,⟨hFr,hSide⟩,hTFw⟩

/-- A source bound therefore controls the full common normalized
launch collar, precisely the premise of launch_mean_matches. -/
theorem corrected_target_bound {T : ℂ→ℂ} {m : ℂ→ℝ} {x r : ℝ}
    (hr : 0<r) (hT : DifferentiableOn ℂ T (ball (0:ℂ) r))
    (hReal : ∀ z∈ball (0:ℂ) r,z.im=0→(T z).im=0)
    (hMap : MapsTo T (halfDisk r) H) (hx : T 0=(x:ℂ))
    {d : ℝ} (hd : 0<d) (hDeriv : deriv T 0=(d:ℂ))
    (hBound : ∃ C : ℝ,∀ z∈halfDisk r,|m (T z)|≤C) :
    ∃ R>0,∃ C : ℝ,∀ w∈halfDisk R,|m (w+(x:ℂ))|≤C := by
  obtain ⟨R,hR,hCover⟩ := exists_upper_cover (x:=0) hr hT hReal
    (fun z hz=>hMap ⟨hz.2,hz.1⟩) hx hd hDeriv
  obtain ⟨C,hC⟩ := hBound
  refine ⟨R,hR,C,?_⟩
  intro w hw
  have hw' : w+(x:ℂ)∈ball (x:ℂ) R∩H := by
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
      exact mem_ball_zero_iff.1 hw.2
    · change 0<(w+(x:ℂ)).im
      simpa using hw.1
  obtain ⟨z,hz,he⟩ := hCover hw'
  rw [←he]
  exact hC z ⟨hz.2,hz.1⟩

end IGBlueprint.Lib.N27_5GateBound

#print axioms IGBlueprint.Lib.N27_5GateBound.circle_mean_bound
#print axioms IGBlueprint.Lib.N27_5GateBound.odd_correction_bound
#print axioms IGBlueprint.Lib.N27_5GateBound.corrected_source_bound
#print axioms IGBlueprint.Lib.N27_5GateBound.corrected_target_bound
