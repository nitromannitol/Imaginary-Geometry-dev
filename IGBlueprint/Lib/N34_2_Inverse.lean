import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N21_3ModeRad
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-! Node 34.2 card 35: the generated reciprocal chain with the driving data of an inward
chain is its pointwise inversion. Both are normalized univalent maps with the same
transition maps, and the difference of two normalized univalent maps vanishes to second
order, so it disappears as the initial time tends to minus infinity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Koebe

private theorem univalent_growth {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 1))
    (hi : InjOn g (ball 0 1)) (h0 : g 0 = 0) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    ‖g w‖ ≤ ‖deriv g 0‖ * (‖w‖ * (1 - ‖w‖) ^ (-koebeDistExp)) := by
  have h := norm_sub_le_growth_global hd hi hw
  rw [h0, sub_zero, dist_zero_right, div_one] at h
  exact h.trans_eq (by ring)

/-- Uniform second order bound for univalent maps of the disc fixing zero. -/
private theorem univalent_second :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → InjOn g (ball 0 1) →
      g 0 = 0 → ∀ w : ℂ, w ∈ ball (0:ℂ) (1/2) →
        ‖g w - deriv g 0 * w‖ ≤ K * ‖deriv g 0‖ * ‖w‖ ^ 2 := by
  set M : ℝ := (1/2) * (1 - 1/2) ^ (-koebeDistExp) + 1/2 with hM
  have hM0 : 0 < M := by
    have : (0:ℝ) ≤ (1 - 1/2) ^ (-koebeDistExp) := Real.rpow_nonneg (by norm_num) _
    rw [hM]; positivity
  refine ⟨M / (1/2) / (1/2), by positivity, fun g hd hi h0 w hw => ?_⟩
  set a := deriv g 0 with ha
  set h : ℂ → ℂ := fun w => g w - a * w with hh
  have hsub : ball (0:ℂ) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hn : ball (0:ℂ) (1/2) ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  have hhd : DifferentiableOn ℂ h (ball 0 (1/2)) :=
    (hd.mono hsub).sub (differentiableOn_id.const_mul a)
  have hh0 : h 0 = 0 := by simp [hh, h0]
  have hdg : DifferentiableAt ℂ g 0 :=
    hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hmap : MapsTo h (ball 0 (1/2)) (closedBall (h 0) (‖a‖ * M)) := by
    intro u hu
    rw [hh0, mem_closedBall_zero_iff]
    have hu' : ‖u‖ < 1/2 := mem_ball_zero_iff.1 hu
    have h1 := univalent_growth hd hi h0 (hsub hu)
    rw [← ha] at h1
    have h2 : (1 - ‖u‖) ^ (-koebeDistExp) ≤ (1 - 1/2) ^ (-koebeDistExp) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith [koebeDistExp_pos])
    show ‖g u - a * u‖ ≤ ‖a‖ * M
    calc ‖g u - a * u‖ ≤ ‖g u‖ + ‖a * u‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * ((1/2) * (1 - 1/2) ^ (-koebeDistExp)) + ‖a‖ * (1/2) := by
          rw [norm_mul]
          refine add_le_add (h1.trans ?_) (mul_le_mul_of_nonneg_left hu'.le (norm_nonneg _))
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul hu'.le h2 (Real.rpow_nonneg (by linarith) _) (by norm_num)
      _ = ‖a‖ * M := by rw [hM]; ring
  set k := dslope h 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 (1/2)) := (Complex.differentiableOn_dslope hn).2 hhd
  have hk0 : k 0 = 0 := by
    rw [hk, dslope_same]
    have : HasDerivAt h (a - a * 1) 0 :=
      hdg.hasDerivAt.sub ((hasDerivAt_id (0:ℂ)).const_mul a)
    rw [this.deriv]; ring
  have hkmap : MapsTo k (ball 0 (1/2)) (closedBall (k 0) (‖a‖ * M / (1/2))) := fun u hu => by
    rw [hk0, mem_closedBall_zero_iff]
    exact Complex.norm_dslope_le_div_of_mapsTo_ball hhd hmap hu
  have hb := Complex.norm_dslope_le_div_of_mapsTo_ball hkd hkmap hw
  have e1 : h w = w * k w := by
    have := sub_smul_dslope h 0 w
    rw [hh0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have e2 : k w = w * dslope k 0 w := by
    have := sub_smul_dslope k 0 w
    rw [hk0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  show ‖h w‖ ≤ _
  rw [e1, e2, ← mul_assoc, norm_mul, norm_mul, ← sq]
  calc ‖w‖ ^ 2 * ‖dslope k 0 w‖ ≤ ‖w‖ ^ 2 * (‖a‖ * M / (1/2) / (1/2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M / (1/2) / (1/2) * ‖a‖ * ‖w‖ ^ 2 := by ring

private theorem cis_fracTurn_eq (x : ℝ) : cis (fracTurn x) = cis x := by
  unfold fracTurn cis
  have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((x:ℂ) * Complex.I))
  rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h

private theorem cis_sum (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

private theorem cis_opp (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
  unfold cis
  rw [← Complex.exp_neg]
  congr 1
  push_cast; ring

private theorem cis_eq_turns {a b : ℝ} (h : cis a = cis b) : ∃ n : ℤ, a = b + n * fullTurn := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [fullTurn] using this

private theorem radialInv_congr_cis {W W' : Angle} (h : ∀ u, cis (W' u) = cis (W u)) (t : ℝ≥0) :
    radialInv W' t = radialInv W t := by
  have h' : ∀ u, cis (-W' u) = cis (-W u) := fun u => by rw [cis_opp, cis_opp, h]
  have hs : ∀ z, DiskSol W' t z = DiskSol W t z := fun z => by
    funext y
    unfold DiskSol
    simp only [h']
  have hd : radialDomain W' t = radialDomain W t := by
    ext z
    simp only [radialDomain, mem_setOf_eq, hs]
  have hm : radialMap W' t = radialMap W t := by
    funext z
    simp only [radialMap, hs]
  funext z
  simp only [radialInv, hd, hm]

private theorem transition_facts {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) :
    DifferentiableOn ℂ (radialInv W t) (ball 0 1) ∧ InjOn (radialInv W t) (ball 0 1) ∧
      MapsTo (radialInv W t) (ball 0 1) (ball 0 1) ∧ radialInv W t 0 = 0 ∧
      deriv (radialInv W t) 0 = (Real.exp (-(t:ℝ)) : ℂ) := by
  obtain ⟨-, hd, hbij, hinv, hder, hU⟩ := h
  have h0D : (0:ℂ) ∈ D := mem_ball_self one_pos
  have hUD : connectedComponentIn (D \ radialTip W '' Icc 0 (t:ℝ≥0)) 0 ⊆ D :=
    (connectedComponentIn_subset _ _).trans diff_subset
  rw [hU] at hbij hinv
  have h0U : (0:ℂ) ∈ connectedComponentIn (D \ radialTip W '' Icc 0 (t:ℝ≥0)) 0 := by
    have hne : (connectedComponentIn (D \ radialTip W '' Icc 0 (t:ℝ≥0)) 0).Nonempty :=
      ⟨_, hbij.mapsTo h0D⟩
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  have hg0 : radialMap W t 0 = 0 := Lib.N21_3.radialMap_zero W t
  have hf0 : radialInv W t 0 = 0 := by
    have := hinv.2 h0U
    rwa [hg0] at this
  refine ⟨hd, hbij.injOn, fun y hy => hUD (hbij.mapsTo hy), hf0, ?_⟩
  have hfd : DifferentiableAt ℂ (radialInv W t) 0 := hd.differentiableAt (isOpen_ball.mem_nhds h0D)
  have hgne : deriv (radialMap W t) 0 ≠ 0 := by
    rw [hder]; exact_mod_cast (Real.exp_pos _).ne'
  have hgd : DifferentiableAt ℂ (radialMap W t) (radialInv W t 0) := by
    rw [hf0]; exact differentiableAt_of_deriv_ne_zero hgne
  have hcomp := hgd.hasDerivAt.comp 0 hfd.hasDerivAt
  have hid : HasDerivAt (radialMap W t ∘ radialInv W t) 1 0 := by
    refine (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (show (0:ℂ) ∈ ball (0:ℂ) 1 from h0D)] with y hy
    exact hinv.1 hy
  have h1 := hcomp.unique hid
  rw [hf0, hder] at h1
  rw [Real.exp_neg, Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_right h1

private theorem invert_invert_eq (x : Sph) : invert (invert x) = x := by
  induction x using OnePoint.rec with
  | infty =>
    show invert (pt 0) = pole
    show (if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹) = pole
    rw [if_pos rfl]
  | coe w =>
    by_cases hw : w = 0
    · subst hw
      have h1 : invert (pt 0) = pole := by
        show (if (0:ℂ) = 0 then pole else pt (0:ℂ)⁻¹) = pole
        rw [if_pos rfl]
      change invert (invert (pt 0)) = pt 0
      rw [h1]
      rfl
    · have h1 : invert (pt w) = pt w⁻¹ := by
        show (if w = 0 then pole else pt w⁻¹) = pt w⁻¹
        rw [if_neg hw]
      have h2 : invert (pt w⁻¹) = pt w := by
        show (if w⁻¹ = 0 then pole else pt (w⁻¹)⁻¹) = pt w
        rw [if_neg (inv_ne_zero hw), inv_inv]
      change invert (invert (pt w)) = pt w
      rw [h1, h2]

private theorem disk_chart (e : Inward) (s : ℝ) (h : normalizedDisk (e.U s) s (e.f s)) :
    (∀ y ∈ ball (0:ℂ) 1, e.f s (pt y) = pt (localCoord (e.f s) y)) ∧
      DifferentiableOn ℂ (localCoord (e.f s)) (ball 0 1) ∧
      InjOn (localCoord (e.f s)) (ball 0 1) ∧ localCoord (e.f s) 0 = 0 ∧
      deriv (localCoord (e.f s)) 0 = (Real.exp (-s) : ℂ) := by
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, h0, hder⟩ := h
  have hval : ∀ y ∈ ball (0:ℂ) 1, e.f s (pt y) = pt (localCoord (e.f s) y) := by
    intro y hy
    obtain ⟨w, -, hw⟩ := hbij.mapsTo (show pt y ∈ disc from mem_image_of_mem pt hy)
    have : localCoord (e.f s) y = w := by
      show value (e.f s (pt y)) = w
      rw [← hw]; rfl
    rw [this, hw]
  refine ⟨hval, ?_, ?_, ?_, hder⟩
  · intro y hy
    refine (hdiff y (mem_image_of_mem pt hy) ?_).differentiableWithinAt
    rw [hval y hy]
    exact OnePoint.coe_ne_infty _
  · intro y hy y' hy' hyy
    have : e.f s (pt y) = e.f s (pt y') := by rw [hval y hy, hval y' hy', hyy]
    exact OnePoint.coe_injective
      (hbij.injOn (mem_image_of_mem pt hy) (mem_image_of_mem pt hy') this)
  · show value (e.f s (pt 0)) = 0
    rw [h0]; rfl

private theorem reciprocal_chart (K : Set ℂ) (hK : (0:ℂ) ∈ K) (s : ℝ) (f : SphereMap)
    (h : reciprocalDisk K s f) :
    (∀ y ∈ ball (0:ℂ) 1, invert (f (pt y)) = pt (localCoord (invert ∘ f) y)) ∧
      DifferentiableOn ℂ (localCoord (invert ∘ f)) (ball 0 1) ∧
      InjOn (localCoord (invert ∘ f)) (ball 0 1) ∧ localCoord (invert ∘ f) 0 = 0 ∧
      deriv (localCoord (invert ∘ f)) 0 = (Real.exp (-s) : ℂ) := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, h0, hder⟩ := h
  have hmem : ∀ y ∈ ball (0:ℂ) 1, pt y ∈ disc := fun y hy => mem_image_of_mem pt hy
  have hne0 : ∀ y ∈ ball (0:ℂ) 1, f (pt y) ≠ pt 0 := by
    intro y hy he
    have := connectedComponentIn_subset _ _ (hbij.mapsTo (hmem y hy))
    exact this ⟨0, hK, he.symm⟩
  have hinv0 : invert pole = pt 0 := rfl
  have hfin : ∀ y ∈ ball (0:ℂ) 1, y ≠ 0 → ∃ w : ℂ, w ≠ 0 ∧ f (pt y) = pt w := by
    intro y hy hy0
    have hp : f (pt y) ≠ pole := by
      intro he
      have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
      exact hy0 (OnePoint.coe_injective
        (hbij.injOn (hmem y hy) (hmem 0 h00) (he.trans h0.symm)))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hp
    refine ⟨w, fun hw0 => hne0 y hy ?_, hw.symm⟩
    rw [← hw, hw0]; rfl
  have hinvw : ∀ w : ℂ, w ≠ 0 → invert (pt w) = pt w⁻¹ := fun w hw => by
    show (if w = 0 then pole else pt w⁻¹) = pt w⁻¹
    rw [if_neg hw]
  have hval : ∀ y ∈ ball (0:ℂ) 1, invert (f (pt y)) = pt (localCoord (invert ∘ f) y) := by
    intro y hy
    have hG : localCoord (invert ∘ f) y = value (invert (f (pt y))) := rfl
    rw [hG]
    by_cases hy0 : y = 0
    · rw [hy0, h0, hinv0]; rfl
    · obtain ⟨w, hw0, hw⟩ := hfin y hy hy0
      rw [hw, hinvw w hw0]; rfl
  have hG0 : localCoord (invert ∘ f) 0 = 0 := by
    show value (invert (f (pt 0))) = 0
    rw [h0, hinv0]; rfl
  refine ⟨hval, ?_, ?_, hG0, hder⟩
  · intro y hy
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hy0 : y = 0
    · rw [hy0]
      refine differentiableAt_of_deriv_ne_zero ?_
      rw [hder]; exact_mod_cast (Real.exp_pos _).ne'
    · obtain ⟨w, hw0, hw⟩ := hfin y hy hy0
      have hlc : localCoord f y = w := by
        show value (f (pt y)) = w
        rw [hw]; rfl
      have hfd : DifferentiableAt ℂ (localCoord f) y := by
        refine hdiff y (hmem y hy) ?_
        rw [hw]; exact OnePoint.coe_ne_infty _
      have hinvd : DifferentiableAt ℂ (fun x => (localCoord f x)⁻¹) y :=
        hfd.inv (by rw [hlc]; exact hw0)
      refine hinvd.congr_of_eventuallyEq ?_
      have hopen : IsOpen (ball (0:ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨hy, hy0⟩] with x hx
      obtain ⟨u, hu0, hu⟩ := hfin x hx.1 hx.2
      show value (invert (f (pt x))) = (value (f (pt x)))⁻¹
      rw [hu, hinvw u hu0]; rfl
  · intro y hy y' hy' hyy
    have h1 : invert (f (pt y)) = invert (f (pt y')) := by rw [hval y hy, hval y' hy', hyy]
    have h2 := congrArg invert h1
    rw [invert_invert_eq, invert_invert_eq] at h2
    exact OnePoint.coe_injective (hbij.injOn (hmem y hy) (hmem y' hy') h2)

theorem Inverse (e : Inward) (he : e.chain) (X : PlaneRay) (hg : X.generated)
    (ha : (X.U,X.X) = (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0), fun s => e.w s-e.v s)) :
    e.inverts X := by
  have hU : X.U = fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0) := congrArg Prod.fst ha
  have hX : X.X = fun s => e.w s - e.v s := congrArg Prod.snd ha
  have hUs : ∀ s, X.U s = -e.w s + (fracTurn (-e.w 0)+e.w 0) := fun s => congrFun hU s
  have hU0 : X.U 0 = fracTurn (-e.w 0) := by rw [hUs]; ring
  have hc : cis (fracTurn (-e.w 0)+e.w 0) = 1 := by
    rw [cis_sum, cis_fracTurn_eq, ← cis_sum, neg_add_cancel]
    simp [cis]
  refine ⟨?_, ?_, ?_⟩
  · show X.U 0 = fracTurn (X.U 0)
    rw [hU0]
    show fracTurn (-e.w 0) = (cis (fracTurn (-e.w 0))).arg
    rw [cis_fracTurn_eq]; rfl
  · obtain ⟨i, hi⟩ := cis_eq_turns (cis_fracTurn_eq (-e.w 0))
    refine ⟨i, fun s => ⟨?_, congrFun hX s⟩⟩
    rw [hUs, hi]; ring
  obtain ⟨-, -, -, hnorm, htr⟩ := he
  intro T z hz
  have hzB : z ∈ ball (0:ℂ) 1 := hz
  have hF := fun s => disk_chart e s (hnorm s)
  have hG : ∀ s, _ := fun s =>
    reciprocal_chart (X.trace s) (mem_insert _ _) s (X.inv s)
      ((hg s).2.2.2 s le_rfl).2.1.1
  obtain ⟨K, hK0, hK⟩ := univalent_second
  set F : ℝ → ℂ → ℂ := fun s => localCoord (e.f s) with hFdef
  set G : ℝ → ℂ → ℂ := fun s => localCoord (invert ∘ X.inv s) with hGdef
  set M : ℝ := ‖z‖ * (1 - ‖z‖) ^ (-koebeDistExp) with hM
  have hM0 : 0 ≤ M := by
    have : ‖z‖ < 1 := mem_ball_zero_iff.1 hzB
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-(n:ℝ)) * M < 1/2 := by
    have := hexp.mul_const M
    rw [zero_mul] at this
    exact this.eventually_lt_const (by norm_num)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖F T z - G T z‖ ≤ 2 * K * M ^ 2 * Real.exp (-T) * Real.exp (-(n:ℝ)) := by
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
    set s : ℝ := T - n with hs
    set τ : ℝ≥0 := (n:ℝ≥0) with hτ
    have hτr : (τ:ℝ) = n := by simp [hτ]
    have hst : s < T := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn1
      rw [hs]; linarith
    have hsτ : s + (τ:ℝ) = T := by rw [hτr, hs]; ring
    have hstep := ((hg T).2.2.2 s hst.le).2.2.2 τ hsτ.le
    set W : Angle := fun u => e.w (s + u) with hW
    have hWX : ∀ u, cis ((X.inward s).W u) = cis (W u) := by
      intro u
      have hXw : cis (X.w s) = cis (e.w s) := by
        show cis (-fracTurn (X.U s)) = cis (e.w s)
        rw [cis_opp, cis_fracTurn_eq, hUs, cis_sum, hc, mul_one, cis_opp, inv_inv]
      show cis (X.w s - (X.U (s+u) - X.U s)) = cis (e.w (s+u))
      rw [show X.w s - (X.U (s+u) - X.U s) = X.w s + (e.w (s+u) + -e.w s) by
        rw [hUs, hUs]; ring, cis_sum, cis_sum, hXw, cis_opp]
      have : cis (e.w s) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    have hφX : radialInv (X.inward s).W τ = radialInv W τ := radialInv_congr_cis hWX τ
    have hgen : diskGenerated (X.inward s).W τ := hstep.1
    have hφ := transition_facts hgen
    rw [hφX] at hφ
    obtain ⟨hφd, hφi, hφm, hφ0, hφ'⟩ := hφ
    set u : ℂ := radialInv W τ z with hu
    have huB : u ∈ ball (0:ℂ) 1 := hφm hzB
    have huM : ‖u‖ ≤ Real.exp (-(n:ℝ)) * M := by
      have := univalent_growth hφd hφi hφ0 hzB
      rwa [hφ', Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hτr] at this
    have hu2 : u ∈ ball (0:ℂ) (1/2) := mem_ball_zero_iff.2 (huM.trans_lt hn)
    have hFT : F T z = F s u := by
      have h1 := htr s T hst z hz
      have h2 : (T - s).toNNReal = τ := by
        rw [show T - s = (n:ℝ) by rw [hs]; ring, Real.toNNReal_natCast]
      have h3 : (e.future s 0).inv τ = radialInv W τ := by
        refine radialInv_congr_cis (fun v => ?_) τ
        show cis (e.w (s+v) + ((0:ℤ):ℝ) * fullTurn) = cis (e.w (s+v))
        rw [Int.cast_zero, zero_mul, add_zero]
      rw [h2, h3] at h1
      exact h1
    have hGT : G T z = G s u := by
      have h1 := hstep.2.2 z (subset_closure hz)
      rw [hsτ] at h1
      have h2 : (X.inward s).inv τ z = u := congrFun hφX z
      rw [h2] at h1
      show value (invert (X.inv T (pt z))) = value (invert (X.inv s (pt u)))
      rw [h1]
    have hbd : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → InjOn g (ball 0 1) → g 0 = 0 →
        deriv g 0 = (Real.exp (-s) : ℂ) → ‖g u - (Real.exp (-s) : ℂ) * u‖ ≤
          K * Real.exp (-s) * (Real.exp (-(n:ℝ)) * M) ^ 2 := by
      intro g h1 h2 h3 h4
      have := hK g h1 h2 h3 u hu2
      rw [h4, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg hK0.le (Real.exp_pos _).le))
      exact pow_le_pow_left₀ (norm_nonneg _) huM 2
    have hA := hbd (F s) (hF s).2.1 (hF s).2.2.1 (hF s).2.2.2.1 (hF s).2.2.2.2
    have hB := hbd (G s) (hG s).2.1 (hG s).2.2.1 (hG s).2.2.2.1 (hG s).2.2.2.2
    have hee : Real.exp (-s) * Real.exp (-(n:ℝ)) ^ 2 = Real.exp (-T) * Real.exp (-(n:ℝ)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hs]; ring
    calc ‖F T z - G T z‖
        = ‖(F s u - (Real.exp (-s) : ℂ) * u) - (G s u - (Real.exp (-s) : ℂ) * u)‖ := by
          rw [hFT, hGT]; congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ K * Real.exp (-s) * (Real.exp (-(n:ℝ)) * M) ^ 2 +
            K * Real.exp (-s) * (Real.exp (-(n:ℝ)) * M) ^ 2 := add_le_add hA hB
      _ = 2 * K * M ^ 2 * (Real.exp (-s) * Real.exp (-(n:ℝ)) ^ 2) := by ring
      _ = 2 * K * M ^ 2 * Real.exp (-T) * Real.exp (-(n:ℝ)) := by rw [hee]; ring
  have hzero : ‖F T z - G T z‖ ≤ 0 := by
    have := hexp.const_mul (2 * K * M ^ 2 * Real.exp (-T))
    rw [mul_zero] at this
    exact ge_of_tendsto this hbound
  have heq : G T z = F T z := (sub_eq_zero.1 (norm_le_zero_iff.1 hzero)).symm
  rw [(hG T).1 z hzB, (hF T).1 z hzB]
  exact congrArg pt heq

end IGBlueprint.Lib.N34_2
