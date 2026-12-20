import IGBlueprint.Lib.N5_3RoundPocket
import IGBlueprint.Lib.N5_3PocketGenuineLift
import IGBlueprint.Lib.N5_3LiftEndPair
import IGBlueprint.Lib.N5_3LiftArc

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N4_2 N5_3LiftDivide N5_3LiftTransport N5_3LiftRoundBase N5_3LiftEndPair N5_3LiftComposition
open QuantumZipper.CA (cayley cayleyInv)

private theorem roundPocket_real {c : Curve} {p : Pocket} (hp : p.ofChord c)
    {x : ℝ} (hx : x ∈ p.side.ray) :
    roundPocket p (cayley x) = cayley (localCoord p.chart x) := by
  have hne := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (z := (x : ℂ)) (by simp)
  rw [←sphereRound_pt _ hne,roundPocket]
  have hz : pt (x : ℂ) ∈ closure half := N9_8.realPt_mem_closure_half x
  rw [roundSphere_at hz]
  change sphereRound (p.chart (realPt x)) = cayley (value (p.chart (realPt x)))
  rw [(N4_5ZE.base_pt hp hx).1]
  exact sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))

theorem roundPocket_differentiable {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    DifferentiableOn ℂ (roundPocket p) (ball (0 : ℂ) 1) := by
  obtain ⟨hfd,hfm,_,_,_⟩ := N4_5J.pocket_facts hp
  have h := (roundPocket_facts hp).2.2
  refine DifferentiableOn.congr ?_ h
  intro z hz
  have hne : z ≠ 1 := fun h => by simpa [h] using hz
  have hci := QuantumZipper.CA.differentiableAt_cayleyInv hne
  have hw := QuantumZipper.CA.cayleyInv_mem_H hz
  have hf := hfd.differentiableAt (N1_1.isOpen_H.mem_nhds hw)
  have hco := QuantumZipper.CA.differentiableAt_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg ((hfm hw).le))
  have h₁ : DifferentiableAt ℂ (localCoord p.chart ∘ cayleyInv) z := hf.comp z hci
  have h₂ : DifferentiableAt ℂ (cayley ∘ (localCoord p.chart ∘ cayleyInv)) z := hco.comp z h₁
  exact h₂.differentiableWithinAt

theorem roundPocket_ends {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    roundPocket p (-1) = sphereRound (c.run p.first) ∧
      roundPocket p 1 = sphereRound (c.run p.last) := by
  constructor
  · rw [←sphereRound_zero,roundPocket,roundSphere_at N6_6.pt_zero_mem_closure_half,hp.2.2.2.2.1.1.2.1]
  · rw [←sphereRound_pole,roundPocket,roundSphere_at N4_5.pole_mem_closure_half,hp.2.2.2.2.1.1.2.2]

theorem roundPocket_ends_real_order {c : Curve} (hc : c.Simple ∧ halfChord c)
    {p : Pocket} (hp : p.ofChord c) :
    0 < (roundPocket p 1-roundPocket p (-1)).re := by
  obtain ⟨hf,hl⟩ := roundPocket_ends hp
  rw [hf,hl]
  have h := side_contact_order hc (side_contacts hp rfl).1 (side_contacts hp rfl).2 hp.2.1
  change N3_2.heightOf (c.run p.first) < N3_2.heightOf (c.run p.last) at h
  have hR (z : Sph) : (sphereRound z).re = 2*N3_2.heightOf z-1 := by
    simp [sphereRound,N3_2.heightOf,Complex.mul_re]
    ring
  rw [sub_re,hR,hR]
  linarith

/-- The actual calibrated chart in round coordinates transports the
principal end-pair secant. Its diagonal is the half-plane lift with
the explicit Cayley corrections. -/
theorem actual_round_pocket_lift {c : Curve} (hc : c.Simple ∧ halfChord c)
    {p : Pocket} (hp : p.ofChord c) :
    ∃ B : ℂ × ℂ → ℝ, ContinuousOn B (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, ArgOf (B z) (dd (roundPocket p) z.1 z.2)) ∧
      extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B ((-1 : ℂ),1) =
        arg (roundPocket p 1-roundPocket p (-1)) ∧
      ∀ z ∈ H, B (cayley z,cayley z) =
        cayleyCorrection (localCoord p.chart z) (localCoord p.chart z) +
        p.arg z - cayleyCorrection z z := by
  let D := ball (0 : ℂ) 1
  let f := localCoord p.chart
  obtain ⟨b,hb,hb',hdiag,hbase⟩ := actual_pocket_dd_lift hc hp
  obtain ⟨hfd,hfm,hfi,_,_⟩ := N4_5J.pocket_facts hp
  obtain ⟨hfc,hfic⟩ := pocket_coord_closed hc hp
  obtain ⟨B,hB,hB',hBformula⟩ := N5_3LiftRoundChart.exists_round_dd_lift hfd hfm hfi hb hb'
  obtain ⟨hRc,hRi,hReq⟩ := roundPocket_facts hp
  have hRd := roundPocket_differentiable hp
  have hD : Convex ℝ D := convex_ball _ _
  have hDo : IsOpen D := isOpen_ball
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball _ (by norm_num)
  have hBarg (z : ℂ × ℂ) (hz : z ∈ D ×ˢ D) : ArgOf (B z) (dd (roundPocket p) z.1 z.2) := by
    rw [dd_eq_of_eqOn hDo hReq z hz]
    exact hB' z hz
  refine ⟨B,hB,hBarg,?_,?_⟩
  · let σ := p.side.sign
    have hσ : σ ≠ 0 := by
      have he := N6_6.sign_mul_self p.side
      change σ*σ = 1 at he
      intro h
      rw [h,zero_mul] at he
      norm_num at he
    let S : Set (ℂ × ℂ) := {z | ∃ r t : ℝ, 0 < r ∧ r < t ∧
      z = (cayley ((σ*r : ℝ) : ℂ),cayley ((σ*t : ℝ) : ℂ))}
    have hS : S ⊆ distinctClosurePairs D := by
      rintro _ ⟨r,t,hr,hrt,rfl⟩
      have hs₁ : (σ*r : ℝ) ∈ p.side.ray := by change 0 < σ*(σ*r); rw [←mul_assoc,N6_6.sign_mul_self]; simpa
      have hs₂ : (σ*t : ℝ) ∈ p.side.ray := by change 0 < σ*(σ*t); rw [←mul_assoc,N6_6.sign_mul_self]; simpa using hr.trans hrt
      have hne : σ*r ≠ σ*t := fun he => hrt.ne (mul_left_cancel₀ hσ he)
      have h₁ : cayley ((σ*r : ℝ) : ℂ) ∈ closure D := by
        rw [hcl,←sphereRound_image_closed,←sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))]
        exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half _)
      have h₂ : cayley ((σ*t : ℝ) : ℂ) ∈ closure D := by
        rw [hcl,←sphereRound_image_closed,←sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))]
        exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half _)
      refine ⟨h₁,h₂,?_⟩
      intro he
      apply hne
      have hzr : pt ((σ*r : ℝ) : ℂ) ∈ closure half := N9_8.realPt_mem_closure_half _
      have hzt : pt ((σ*t : ℝ) : ℂ) ∈ closure half := N9_8.realPt_mem_closure_half _
      rw [←sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)),
        ←sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))] at he
      exact Complex.ofReal_injective (OnePoint.coe_injective (sphereRound_inj hzr hzt he))
    have hbasePair (z : ℂ × ℂ) (hz : z ∈ S) :
        extendFrom (D ×ˢ D) B z =
          arg (roundPocket p z.2-roundPocket p z.1)-arg (z.2-z.1) := by
      obtain ⟨r,t,hr,hrt,rfl⟩ := hz
      let x := σ*r
      let y := σ*t
      have hx : x ∈ p.side.ray := by change 0 < σ*(σ*r); rw [←mul_assoc,N6_6.sign_mul_self]; simpa
      have hy : y ∈ p.side.ray := by change 0 < σ*(σ*t); rw [←mul_assoc,N6_6.sign_mul_self]; simpa using hr.trans hrt
      have hne : x ≠ y := fun he => hrt.ne (mul_left_cancel₀ hσ he)
      have hxH : (x : ℂ) ∈ closure H := by change (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im 0]; simp
      have hyH : (y : ℂ) ∈ closure H := by change (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im 0]; simp
      obtain ⟨a,_,ha⟩ := dd_boundary_limit InteractingSLE.convex_H N1_1.isOpen_H hfd hfc hb hb' hxH hyH
        (by exact_mod_cast hne) (fun h => hne (Complex.ofReal_injective (hfic hxH hyH h)))
      have hcl' : ((x : ℂ),(y : ℂ)) ∈ closure (H ×ˢ H) := by rw [closure_prod_eq]; exact ⟨hxH,hyH⟩
      have he := extendFrom_eq hcl' ha
      rw [hbase hx hy hne] at he
      rw [←he] at ha
      have hfx : f x = (p.atReal x : ℂ) := by
        change value (p.chart (realPt x)) = _
        rw [(N4_5ZE.base_pt hp hx).1]
        rfl
      have hfy : f y = (p.atReal y : ℂ) := by
        change value (p.chart (realPt y)) = _
        rw [(N4_5ZE.base_pt hp hy).1]
        rfl
      have hlim := round_dd_boundary_limit ((hfc _ hxH).mono subset_closure) ((hfc _ hyH).mono subset_closure)
        (show (f x).im = 0 by rw [hfx]; simp) (show (f y).im = 0 by rw [hfy]; simp) ha hBformula
      have hz' : (cayley (x : ℂ),cayley (y : ℂ)) ∈ distinctClosurePairs D :=
        hS ⟨r,t,hr,hrt,rfl⟩
      have hzcl : (cayley (x : ℂ),cayley (y : ℂ)) ∈ closure (D ×ˢ D) := by
        rw [closure_prod_eq]; exact ⟨hz'.1,hz'.2.1⟩
      have hArg := extendFrom_eq hzcl hlim
      change extendFrom (D ×ˢ D) B (cayley (x : ℂ),cayley (y : ℂ)) =
        cayleyCorrection (f x) (f y)-cayleyCorrection x y at hArg
      rw [hfx,hfy] at hArg
      have hmono := pocket_atReal_strictMono hp
      have hreadx := (N4_5ZE.base_pt hp hx).2
      have hready := (N4_5ZE.base_pt hp hy).2
      have hcases : (0 ≤ x ∧ x < y ∧ 0 ≤ p.atReal x ∧ p.atReal x < p.atReal y) ∨
          (x ≤ 0 ∧ y < x ∧ p.atReal x ≤ 0 ∧ p.atReal y < p.atReal x) := by
        cases hs : p.side
        · right
          have hxy : y < x := by simp [x,y,σ,hs,Side.sign]; linarith
          have hxr : p.atReal x ≤ 0 := by
            change 0 < p.side.sign*p.atReal x at hreadx
            rw [hs] at hreadx
            norm_num [Side.sign] at hreadx
            linarith
          exact ⟨by simp [x,σ,hs,Side.sign,hr.le],hxy,hxr,hmono hy hx hxy⟩
        · left
          have hxy : x < y := by simpa [x,y,σ,hs,Side.sign] using hrt
          have hxr : 0 ≤ p.atReal x := by
            change 0 < p.side.sign*p.atReal x at hreadx
            rw [hs] at hreadx
            norm_num [Side.sign] at hreadx
            linarith
          exact ⟨by simp [x,σ,hs,Side.sign,hr.le],hxy,hxr,hmono hx hy hxy⟩
      change extendFrom (D ×ˢ D) B (cayley (x : ℂ),cayley (y : ℂ)) = _
      rw [hArg,principal_difference_of_corrections hcases,←hfx,←hfy,←roundPocket_real hp hx,←roundPocket_real hp hy]
    have hEnd : (((-1 : ℂ),1) : ℂ × ℂ) ∈ distinctClosurePairs D := by rw [distinctClosurePairs,hcl]; norm_num
    have hclS : (((-1 : ℂ),1) : ℂ × ℂ) ∈ closure S :=
      round_ray_end_pair_mem_closure (σ := σ) (by dsimp [σ]; cases p.side <;> norm_num [Side.sign])
    have hcal := boundary_end_pair_calibration hD hDo hRd (hcl.symm ▸ hRc) (hcl.symm ▸ hRi)
      hB hBarg hS hEnd hclS (by norm_num) (roundPocket_ends_real_order hc hp) hbasePair
    have harg : Complex.arg ((1 : ℂ)-(-1)) = 0 := by rw [show (1 : ℂ)-(-1) = ((2:ℝ):ℂ) by norm_num,Complex.arg_ofReal_of_nonneg (by norm_num)]
    rw [harg,sub_zero] at hcal
    exact hcal
  · intro z hz
    rw [hBformula _ ⟨QuantumZipper.CA.cayley_mem_ball hz,QuantumZipper.CA.cayley_mem_ball hz⟩,
      QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz.le),hdiag z hz]

end IGBlueprint.Lib.N5_3
