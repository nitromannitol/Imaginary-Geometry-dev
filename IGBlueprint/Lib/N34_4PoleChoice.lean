import IGBlueprint.Lib.N34_4LateBox

/-! The choice of the disk and of the pole at a late contact (node 34.4). The free set `E` leaves
every small disk around the contact, because it contains a point far away. The component inside the
disk of the germ `S` therefore reaches the circle at a point `y` of `E`; the pole is put beside `y`.
Then the germ is joined to infinity in the half-plane off the clipped obstacle, so its image lies
outside the filled obstacle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- A rational point near a given point. -/
theorem pole_rat (p : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ x y : ℚ, dist p (⟨x,y⟩ : ℂ) < ε := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show p.re < p.re + ε / 2 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show p.im < p.im + ε / 2 by linarith)
  refine ⟨x, y, ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h1 : |(p - (⟨x,y⟩ : ℂ)).re| < ε / 2 := by
    change |p.re - (x : ℝ)| < ε / 2
    rw [abs_lt]
    constructor <;> linarith
  have h2 : |(p - (⟨x,y⟩ : ℂ)).im| < ε / 2 := by
    change |p.im - (y : ℝ)| < ε / 2
    rw [abs_lt]
    constructor <;> linarith
  linarith

/-- A rational closed ball inside a given neighbourhood. -/
theorem pole_box {W : Set ℂ} {p : ℂ} (hW : W ∈ 𝓝 p) :
    ∃ M : Set ℂ, Box44 M ∧ p ∈ interior M ∧ M ⊆ W := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨x, y, hxy⟩ := pole_rat p (show 0 < ε / 4 by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hρ0 : (0:ℚ) < ρ := by exact_mod_cast (show (0:ℝ) < ρ by linarith)
  refine ⟨closedBall (⟨x,y⟩ : ℂ) (ρ : ℝ), ⟨x, y, ρ, hρ0, rfl⟩,
    ball_subset_interior_closedBall (mem_ball.2 (hxy.trans hρ1)), fun z hz => hb ?_⟩
  rw [mem_closedBall] at hz
  rw [mem_ball]
  have h1 := dist_triangle z (⟨x,y⟩ : ℂ) p
  rw [dist_comm (⟨x,y⟩ : ℂ) p] at h1
  linarith

/-- An injective holomorphic map of a domain is open. -/
theorem pole_open_image {φ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hd : DifferentiableOn ℂ φ V) (hi : InjOn φ V) {A : Set ℂ} (hA : IsOpen A) (hAV : A ⊆ V) :
    IsOpen (φ '' A) := by
  rcases (hd.analyticOnNhd hV).is_constant_or_isOpen hVc with ⟨w, hw⟩ | h
  · rcases A.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    exfalso
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hA z hz
    have hz' : z + ((ρ / 2 : ℝ) : ℂ) ∈ A := hb (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith)
    have h1 := hi (hAV hz') (hAV hz) ((hw _ (hAV hz')).trans (hw _ (hAV hz)).symm)
    have h2 : ((ρ / 2 : ℝ) : ℂ) = 0 := by simpa using h1
    have h3 : ρ / 2 = 0 := ofReal_eq_zero.1 h2
    linarith
  · exact h A hAV hA

/-- A component of `E` inside an open set `A` reaches a point of `E` outside `A`. -/
theorem pole_exit {E A : Set ℂ} (hE : IsOpen E) (hEc : IsPreconnected E) (hA : IsOpen A) {z e₀ : ℂ}
    (hzE : z ∈ E) (hz : z ∈ A) (he : e₀ ∈ E) (heA : e₀ ∉ A) :
    ∃ y ∈ E, y ∉ A ∧ y ∈ closure (connectedComponentIn (E ∩ A) z) := by
  by_contra hno
  have hno' : ∀ y ∈ E, y ∉ A → y ∉ closure (connectedComponentIn (E ∩ A) z) :=
    fun y h1 h2 h3 => hno ⟨y, h1, h2, h3⟩
  have hcl : ∀ y ∈ E, y ∈ closure (connectedComponentIn (E ∩ A) z) →
      y ∈ connectedComponentIn (E ∩ A) z := by
    intro y hy hyc
    by_cases hyA : y ∈ A
    · have h1 : IsOpen (connectedComponentIn (E ∩ A) y) := (hE.inter hA).connectedComponentIn
      have h0 : y ∈ connectedComponentIn (E ∩ A) y := mem_connectedComponentIn ⟨hy, hyA⟩
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hyc _ h1 h0
      rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
      exact h0
    · exact absurd hyc (hno' y hy hyA)
  have h1 : E ⊆ connectedComponentIn (E ∩ A) z :=
    hEc.subset_of_closure_inter_subset (hE.inter hA).connectedComponentIn
      ⟨z, hzE, mem_connectedComponentIn ⟨hzE, hz⟩⟩ (fun y hy => hcl y hy.2 hy.1)
  exact heA (connectedComponentIn_subset _ _ (h1 he)).2

/-- The half-plane map of a disk is large at the points close to the pole. -/
theorem pole_far {D : SepDisk} (hD : D.valid) {w : ℂ} (hw : ‖w‖ = 1) {η : ℝ} (h0 : 0 < η)
    (h1 : η < 1) :
    D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * w) ∈ D.ball ∧
    dist (D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * w)) (rotPole D w)
      = η * (D.rad : ℝ) ∧
    1 / η ≤ ‖rotMobiusDiskToH D w (D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * w))‖ := by
  have hr : (0:ℝ) < D.rad := hD.1
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hR0 : ((D.rad : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  refine ⟨?_, ?_, ?_⟩
  · change _ ∈ Metric.ball D.center (D.rad : ℝ)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, hw, mul_one, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr.le]
    nlinarith
  · have e2 : D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * w) - rotPole D w
        = -((η : ℂ) * (((D.rad : ℝ) : ℂ) * w)) := by
      rw [rotPole]
      push_cast
      ring
    rw [dist_eq_norm, e2, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hw,
      mul_one, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hr.le]
  · set z := D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * w) with hz
    have e0 : z - D.center = ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * w) := by
      rw [hz, add_sub_cancel_left]
    have e3 : (rotToNorth D w z - D.center) / (((D.rad : ℝ) : ℂ) * I) = ((1 - η : ℝ) : ℂ) := by
      rw [div_eq_iff (mul_ne_zero hR0 I_ne_zero), rotToNorth, add_sub_cancel_left, e0]
      linear_combination (I * ((1 - η : ℝ) : ℂ) * ((D.rad : ℝ) : ℂ)) * inv_mul_cancel₀ hw0
    have e4 : rotMobiusDiskToH D w z = (((2 - η) / η : ℝ) : ℂ) * I := by
      change I * ((1 + (rotToNorth D w z - D.center) / (((D.rad : ℝ) : ℂ) * I)) /
        (1 - (rotToNorth D w z - D.center) / (((D.rad : ℝ) : ℂ) * I))) = _
      have h5 : (1:ℂ) - ((1 - η : ℝ) : ℂ) = (η : ℂ) := by
        push_cast
        ring
      rw [e3, h5]
      push_cast
      ring
    rw [e4, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) h0.le)]
    exact div_le_div_of_nonneg_right (by linarith) h0.le

/-- G6. The free component `E` leaves every small disk around the contact; the pole is put beside
its first exit point, so that the germ `S` is joined to infinity off the clipped obstacle. -/
theorem pole_choice {C : GateChart} {O : Window} (hC : C.good O) {a b : Passage}
    {s t u v r σ : ℝ} (hs : a.pos s ∈ points C.cap) (hq : (s,t) ∈ a.gateContacts b) (hu : s < u)
    (hv : t < v) (hau : a.gateArc u) (hbv : b.gateArc v) (hca : ContinuousOn a.pos (Icc 0 u))
    (hcb : ContinuousOn b.pos (Icc 0 v)) (hr : 0 < r) {E : Set ℂ} {e₀ : ℂ} (hE : IsOpen E)
    (hEc : IsPreconnected E) (he : e₀ ∈ E)
    (hEd : Disjoint E (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t))
    (hg : ∀ N ∈ 𝓝 (a.pos s), ∃ S δ, GermAt a.pos b.pos σ s t u v E N S δ) :
    ∃ (c : Code44) (M P S : Set ℂ) (δ : ℝ), GermAt a.pos b.pos σ s t u v E univ S δ ∧
      Pole44 c C a b s t u r δ M P S := by
  obtain ⟨-, hVc, hd, hi, -⟩ := id hC
  have hVo : IsOpen (points C.cap) := C.cap.isOpen
  have hs0 : 0 < s := hq.1.1
  have ht0 : 0 < t := hq.2.1.1
  have hst : a.pos s = b.pos t := hq.2.2
  have hia : InjOn a.pos (Icc 0 u) := hau.2.2.1
  have hib : InjOn b.pos (Icc 0 v) := hbv.2.2.1
  have hpK : a.pos s ∈ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t := Or.inl ⟨s, ⟨hs0.le, hu.le⟩, rfl⟩
  have hp1 : a.pos s ≠ a.pos 0 := fun h =>
    hs0.ne' (hia ⟨hs0.le, hu.le⟩ ⟨le_rfl, hs0.le.trans hu.le⟩ h)
  have hp2 : a.pos s ≠ a.pos u := fun h =>
    hu.ne (hia ⟨hs0.le, hu.le⟩ ⟨hs0.le.trans hu.le, le_rfl⟩ h)
  have hp3 : a.pos s ≠ b.pos 0 := fun h =>
    ht0.ne' (hib ⟨ht0.le, hv.le⟩ ⟨le_rfl, ht0.le.trans hv.le⟩ (hst.symm.trans h))
  have hp4 : a.pos s ≠ e₀ := fun h => disjoint_left.1 hEd he (by rw [← h]; exact hpK)
  -- the box in the source plane
  obtain ⟨M, hMb, hpM, hMW⟩ := pole_box (p := a.pos s)
    (W := points C.cap ∩ ball (a.pos s) r ∩ {a.pos 0, b.pos 0, a.pos u, e₀}ᶜ)
    (inter_mem (inter_mem (hVo.mem_nhds hs) (ball_mem_nhds _ hr))
      ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by
        rw [mem_compl_iff]
        rintro (h | h | h | h)
        exacts [hp1 h, hp3 h, hp2 h, hp4 h])))
  have hMV : M ⊆ points C.cap := fun z hz => (hMW hz).1.1
  have hMr : M ⊆ ball (a.pos s) r := fun z hz => (hMW hz).1.2
  have hMx : ∀ z ∈ M, z ≠ a.pos 0 ∧ z ≠ b.pos 0 ∧ z ≠ a.pos u ∧ z ≠ e₀ := fun z hz =>
    ⟨fun h => (hMW hz).2 (Or.inl h), fun h => (hMW hz).2 (Or.inr (Or.inl h)),
      fun h => (hMW hz).2 (Or.inr (Or.inr (Or.inl h))),
      fun h => (hMW hz).2 (Or.inr (Or.inr (Or.inr h)))⟩
  have hMc : IsCompact M := by
    obtain ⟨x, y, ρ, -, rfl⟩ := hMb
    exact isCompact_closedBall _ _
  have hMiV : interior M ⊆ points C.cap := interior_subset.trans hMV
  have hIo : ∀ A : Set ℂ, IsOpen A → A ⊆ points C.cap → IsOpen (C.map '' A) := fun A hA hAV =>
    pole_open_image hVo hVc.isPreconnected hd hi hA hAV
  -- the box in the chart plane
  obtain ⟨P, hPb, hpP, hPM⟩ :=
    pole_box ((hIo _ isOpen_interior hMiV).mem_nhds (mem_image_of_mem C.map hpM))
  -- the disk
  obtain ⟨ρ, hρ, hρP⟩ := Metric.isOpen_iff.1 (isOpen_interior (s := P)) _ hpP
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hρ₁1⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ ρ₁ ≤ 1 :=
    ⟨min ρ 1, lt_min hρ one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 - (C.map (a.pos s)).im)
  obtain ⟨x, y, hxy⟩ := pole_rat (C.map (a.pos s) + (n : ℂ) * I) (show 0 < ρ₁ / 8 by linarith)
  obtain ⟨R, hR1, hR2⟩ := exists_rat_btwn (show ρ₁ / 4 < ρ₁ / 2 by linarith)
  have hR0 : (0:ℝ) < R := by linarith
  have hy : (R:ℝ) < y := by
    have h1 := (Complex.abs_im_le_norm (C.map (a.pos s) + (n : ℂ) * I - (⟨x,y⟩ : ℂ))).trans_lt
      (by rwa [← dist_eq_norm])
    have h2 : (C.map (a.pos s) + (n : ℂ) * I - (⟨x,y⟩ : ℂ)).im
        = (C.map (a.pos s)).im + n - y := by simp
    rw [h2, abs_lt] at h1
    linarith [h1.1, h1.2]
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℂ, q₀ = (⟨x,y⟩ : ℂ) := ⟨_, rfl⟩
  rw [← hq₀] at hxy
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ, ψ = fun z => C.map z + (n : ℂ) * I := ⟨_, rfl⟩
  have hψa : ∀ z, ψ z = C.map z + (n : ℂ) * I := fun z => by rw [hψ]
  have hψi : ∀ z ∈ points C.cap, ∀ z' ∈ points C.cap, ψ z = ψ z' → z = z' := by
    intro z hz z' hz' h
    rw [hψa, hψa] at h
    exact hi hz hz' (add_right_cancel h)
  have hψc : ContinuousOn ψ M := by
    rw [hψ]
    exact (hd.continuousOn.mono hMV).add continuousOn_const
  have hdisk : ∀ z : ℂ, z + (n : ℂ) * I ∈ closedBall q₀ (R:ℝ) → z ∈ interior P := by
    intro z hz
    refine hρP ?_
    rw [mem_closedBall] at hz
    rw [mem_ball, ← dist_add_right z (C.map (a.pos s)) ((n : ℂ) * I)]
    have h1 := dist_triangle (z + (n : ℂ) * I) q₀ (C.map (a.pos s) + (n : ℂ) * I)
    rw [dist_comm q₀] at h1
    linarith
  -- the germ in the inner half of the disk
  have hNo : interior M ∩ ψ ⁻¹' ball q₀ ((R:ℝ) / 2) ∈ 𝓝 (a.pos s) := by
    refine ((hψc.mono interior_subset).isOpen_inter_preimage isOpen_interior
      isOpen_ball).mem_nhds ⟨hpM, ?_⟩
    rw [mem_preimage, mem_ball, hψa]
    linarith
  obtain ⟨S, δ, hS⟩ := hg _ hNo
  have hsS : a.pos s ∈ closure S := hS.arcs (Or.inl ⟨s, ⟨le_rfl, by linarith [hS.pos]⟩, rfl⟩)
  obtain ⟨z₀, hz₀⟩ : S.Nonempty := closure_nonempty_iff.1 ⟨_, hsS⟩
  have hSN : S ⊆ interior M ∩ ψ ⁻¹' ball q₀ ((R:ℝ) / 2) := fun z hz => (hS.sub hz).1
  have hSE : S ⊆ E := fun z hz => (hS.sub hz).2
  have hAo : IsOpen (interior M ∩ ψ ⁻¹' ball q₀ (R:ℝ)) :=
    (hψc.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_ball
  have hSA : S ⊆ interior M ∩ ψ ⁻¹' ball q₀ (R:ℝ) := fun z hz =>
    ⟨(hSN hz).1, ball_subset_ball (by linarith) (hSN hz).2⟩
  -- the exit point
  obtain ⟨y₀, hyE, hyA, hyc⟩ := pole_exit hE hEc hAo (hSE hz₀) (hSA hz₀) he
    (fun h => (hMx _ (interior_subset h.1)).2.2.2 rfl)
  obtain ⟨Q, hQ⟩ : ∃ Q : Set ℂ,
      Q = connectedComponentIn (E ∩ (interior M ∩ ψ ⁻¹' ball q₀ (R:ℝ))) z₀ := ⟨_, rfl⟩
  rw [← hQ] at hyc
  have hQc : IsPreconnected Q := hQ ▸ isPreconnected_connectedComponentIn
  have hQs : Q ⊆ E ∩ (interior M ∩ ψ ⁻¹' ball q₀ (R:ℝ)) := hQ ▸ connectedComponentIn_subset _ _
  have hSQ : S ⊆ Q := by
    rw [hQ]
    exact hS.conn.subset_connectedComponentIn hz₀ fun z hz => ⟨hSE hz, hSA hz⟩
  have hQM : Q ⊆ M := fun z hz => interior_subset (hQs hz).2.1
  have hQG : Q ⊆ M ∩ ψ ⁻¹' closedBall q₀ (R:ℝ) := fun z hz =>
    ⟨hQM hz, ball_subset_closedBall (hQs hz).2.2⟩
  have hyG : y₀ ∈ M ∩ ψ ⁻¹' closedBall q₀ (R:ℝ) :=
    closure_minimal hQG
      (hψc.preimage_isClosed_of_isClosed hMc.isClosed isClosed_closedBall) hyc
  have hyi : y₀ ∈ interior M := by
    have h0 : C.map y₀ + (n : ℂ) * I ∈ closedBall q₀ (R:ℝ) := by
      rw [← hψa]
      exact hyG.2
    obtain ⟨z', hz', h⟩ := hPM (interior_subset (hdisk _ h0))
    rwa [← hi (hMiV hz') (hMV hyG.1) h]
  have hyR : dist (ψ y₀) q₀ = R :=
    le_antisymm (mem_closedBall.1 hyG.2) (not_lt.1 fun h => hyA ⟨hyi, mem_ball.2 h⟩)
  have hWo : IsOpen (ψ '' (E ∩ interior M)) := by
    have h1 := hIo (E ∩ interior M) (hE.inter isOpen_interior) (inter_subset_right.trans hMiV)
    have h2 : ψ '' (E ∩ interior M)
        = (Homeomorph.addRight ((n : ℂ) * I)) '' (C.map '' (E ∩ interior M)) := by
      rw [image_image, hψ]
      rfl
    rw [h2]
    exact (Homeomorph.addRight ((n : ℂ) * I)).isOpenMap _ h1
  obtain ⟨κ, hκ, hbW⟩ := Metric.isOpen_iff.1 hWo (ψ y₀) (mem_image_of_mem ψ ⟨hyE, hyi⟩)
  -- the pole
  have hu1 : ‖(ψ y₀ - q₀) / ((R:ℝ) : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le, ← dist_eq_norm, hyR,
      div_self hR0.ne']
  obtain ⟨w, hw⟩ := exists_pythUnit_near hu1 (div_pos (half_pos hκ) hR0)
  obtain ⟨d, hd0, hd1⟩ := exists_rat_btwn
    (show (0:ℝ) < min (κ / 4) ((R:ℝ) / 4) from lt_min (by linarith) (by linarith))
  obtain ⟨D, hDc, hDr, hDd, hDv⟩ : ∃ D : SepDisk, D.center = q₀ ∧ (D.rad : ℝ) = R ∧
      (D.δ : ℝ) = d ∧ D.valid :=
    ⟨⟨x, y, R, d⟩, hq₀.symm, rfl, rfl, hR0, hd0, hy, hd1.trans_le (min_le_right _ _)⟩
  have hDb : D.ball = ball q₀ (R:ℝ) := by rw [SepDisk.ball, hDc, hDr]
  have hDcb : D.cball = closedBall q₀ (R:ℝ) := by rw [SepDisk.cball, hDc, hDr]
  have hδ1 : (D.δ : ℝ) < κ / 4 := hDd ▸ hd1.trans_le (min_le_left _ _)
  have hδ2 : (D.δ : ℝ) < (R:ℝ) / 4 := hDd ▸ hd1.trans_le (min_le_right _ _)
  have hw1 := norm_pythUnit w
  have hpe : rotPole D (pythUnit w) = q₀ + ((R:ℝ) : ℂ) * pythUnit w := by
    rw [rotPole, hDc, ← hDr, Complex.ofReal_ratCast]
  have hpy : dist (rotPole D (pythUnit w)) (ψ y₀) < κ / 2 := by
    have h1 : rotPole D (pythUnit w) - ψ y₀
        = ((R:ℝ) : ℂ) * (pythUnit w - (ψ y₀ - q₀) / ((R:ℝ) : ℂ)) := by
      rw [hpe, mul_sub, mul_div_cancel₀ _ (ofReal_ne_zero.2 hR0.ne')]
      ring
    rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have h3 := mul_lt_mul_of_pos_left hw hR0
    rwa [mul_div_cancel₀ _ hR0.ne'] at h3
  have hpq : dist (rotPole D (pythUnit w)) q₀ = R := by
    rw [hpe, dist_eq_norm, add_sub_cancel_left, norm_mul, hw1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR0.le]
  have hpn : rotPole D (pythUnit w) ∉ D.ball := by
    rw [hDb, mem_ball, hpq]
    exact lt_irrefl _
  have hball : closedBall (rotPole D (pythUnit w)) (D.δ : ℝ) ⊆ ball (ψ y₀) κ :=
    closedBall_subset_ball' (by linarith)
  obtain ⟨c, hcD, hcu, hcn⟩ : ∃ c : Code44, c.D.1 = D ∧ c.u = w ∧ c.n = n :=
    ⟨⟨⟨D, hDv⟩, w, ⟨1, one_pos⟩, n⟩, rfl, rfl, rfl⟩
  have hNU : interior M ∩ ψ ⁻¹' ball q₀ ((R:ℝ) / 2) ⊆ lateU c C M P := by
    rintro z ⟨hz1, hz2⟩
    rw [mem_preimage, hψa] at hz2
    have h3 : C.map z + (n : ℂ) * I ∈ ball q₀ (R:ℝ) := ball_subset_ball (by linarith) hz2
    refine ⟨hz1, hdisk _ (ball_subset_closedBall h3), ?_⟩
    change C.map z + (c.n : ℂ) * I ∈ interior (rotCompactBase c.D.1 (pythUnit c.u))
    rw [hcD, hcu, hcn]
    refine late_ball_base (hDb ▸ h3) fun h4 => ?_
    rw [mem_closedBall, dist_comm] at h4
    rw [mem_ball] at hz2
    have h6 := dist_triangle (rotPole D (pythUnit w)) (C.map z + (n : ℂ) * I) q₀
    rw [hpq] at h6
    linarith
  have hP₀ : ∀ S' ⊆ interior M ∩ ψ ⁻¹' ball q₀ ((R:ℝ) / 2),
      lateT c C '' S' ⊆ H \ InteractingSLE.fillH (obs44 c C M P a b u t) →
      Pole44 c C a b s t u r δ M P S' := by
    intro S' hS' hdom
    refine ⟨hMb, hMV, hMr, hPb, hPM, hS.inN.trans hNU, hS'.trans hNU, ?_, ?_, ?_, hdom⟩
    · rw [hcD, hcn, hDcb]
      exact hdisk
    · exact fun z hz _ => ⟨(hMx z hz).1, (hMx z hz).2.1, (hMx z hz).2.2.1⟩
    · rw [hcD, hcu, hcn]
      intro z hz hzK h
      obtain ⟨z', hz', h1⟩ := hbW (hball h)
      have h2 : z' = z := hψi _ (hMiV hz'.2) _ (hMV hz) (h1.trans (hψa z).symm)
      exact disjoint_left.1 hEd (h2 ▸ hz'.1) hzK
  -- the clipped obstacle is compact
  have hBox := late_box hC (hP₀ ∅ (empty_subset _) (by rw [image_empty]; exact empty_subset _))
  have hKc : IsCompact (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hca).union
      (isCompact_Icc.image_of_continuousOn (hcb.mono (Icc_subset_Icc_right hv.le)))
  have hBc : IsCompact (obs44 c C M P a b u t) := by
    rw [late_obs]
    exact (hBox.compG.inter_right hKc.isClosed).image_of_continuousOn
      (hBox.cont.mono inter_subset_left)
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ obs44 c C M P a b u t ⊆ closedBall 0 L := by
    obtain ⟨L, hL⟩ := hBc.isBounded.subset_closedBall 0
    exact ⟨max L 0, le_max_right _ _, hL.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  -- a connected set from the germ to the pole
  obtain ⟨Y, hY⟩ : ∃ Y : Set ℂ, Y = ψ '' Q ∪ ball (ψ y₀) κ ∩ ball q₀ (R:ℝ) := ⟨_, rfl⟩
  have hQD : ψ '' Q ⊆ ball q₀ (R:ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hQs hz).2.2
  obtain ⟨z₂, hz₂, hz₂'⟩ : (ψ '' Q ∩ (ball (ψ y₀) κ ∩ ball q₀ (R:ℝ))).Nonempty := by
    have h1 : ψ y₀ ∈ closure (ψ '' Q) := ((hψc y₀ hyG.1).mono hQM).mem_closure_image hyc
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 _ isOpen_ball (mem_ball_self hκ)
    exact ⟨z, hz2, hz1, hQD hz2⟩
  have hYc : IsPreconnected Y := hY ▸ IsPreconnected.union z₂ hz₂ hz₂'
    (hQc.image ψ (hψc.mono hQM)) ((convex_ball (ψ y₀) κ).inter (convex_ball q₀ (R:ℝ))).isPreconnected
  have hYD : Y ⊆ D.ball := by
    rw [hY, hDb]
    exact union_subset hQD inter_subset_right
  have hYW : Y ⊆ ψ '' (E ∩ interior M) := by
    rw [hY]
    exact union_subset (image_mono fun z hz => ⟨(hQs hz).1, (hQs hz).2.1⟩)
      (inter_subset_left.trans hbW)
  have hTc : IsPreconnected (rotMobiusDiskToH D (pythUnit w) '' Y) :=
    hYc.image _ ((continuousOn_rotMobiusDiskToH hDv hw1 hpn).mono hYD)
  have hT : ∀ z, lateT c C z = rotMobiusDiskToH D (pythUnit w) (ψ z) := by
    intro z
    rw [hψa, ← hcD, ← hcu, ← hcn]
    rfl
  have hTs : rotMobiusDiskToH D (pythUnit w) '' Y ⊆ (lineSeg L ∪ obs44 c C M P a b u t)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_compl_iff]
    intro h
    have h1 : 0 < (rotMobiusDiskToH D (pythUnit w) z).im :=
      rotMobiusDiskToH_im_pos hDv hw1 (hYD hz)
    rcases h with ⟨x', -, hx'⟩ | h
    · rw [← hx', ofReal_im] at h1
      exact lt_irrefl _ h1
    · rw [late_obs] at h
      obtain ⟨z', ⟨hz'G, hz'K⟩, h2⟩ := h
      have hz'b : ψ z' ∈ rotCompactBase D (pythUnit w) := by
        rw [hψa, ← hcD, ← hcu, ← hcn]
        exact hz'G.2.2
      have h3 : ψ z' = z := by
        rw [hT] at h2
        have h4 := congrArg (rotMobiusHToDisk D (pythUnit w)) h2
        rwa [rotMobiusHToDisk_rotMobiusDiskToH hDv hw1 (fun h =>
            rotPole_notMem_rotCompactBase hDv (pythUnit w) (by rw [← h]; exact hz'b)),
          rotMobiusHToDisk_rotMobiusDiskToH hDv hw1 (fun h => hpn (by rw [← h]; exact hYD hz))]
          at h4
      obtain ⟨z'', hz'', h5⟩ := hYW hz
      have h6 : z'' = z' := hψi _ (hMiV hz''.2) _ (hMV hz'G.1) (h5.trans h3.symm)
      exact disjoint_left.1 hEd (h6 ▸ hz''.1) hz'K
  -- a far point
  obtain ⟨η, ⟨⟨hη0, hη1⟩, hη2⟩, hη3⟩ : ∃ η : ℝ, ((0 < η ∧ η < 1) ∧ η < κ / 2 / R) ∧
      η < 1 / (L + 1) := by
    have hE : ∀ c : ℝ, 0 < c → ∀ᶠ η in 𝓝[>] (0:ℝ), η < c := fun c hc =>
      nhdsWithin_le_nhds (Iio_mem_nhds hc)
    have h0 : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := eventually_mem_nhdsWithin
    exact (((h0.and (hE 1 one_pos)).and (hE _ (div_pos (half_pos hκ) hR0))).and
      (hE _ (one_div_pos.2 (by linarith)))).exists
  obtain ⟨f1, f2, f3⟩ := pole_far hDv hw1 hη0 hη1
  have h7 : η * (R:ℝ) < κ / 2 := (lt_div_iff₀ hR0).1 hη2
  have h8 : L + 1 < 1 / η := (lt_one_div hη0 (by linarith)).1 hη3
  have h7' : η * (D.rad : ℝ) < κ / 2 := by rwa [hDr]
  have hfar : D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * pythUnit w) ∈ Y := by
    rw [hY]
    refine Or.inr ⟨?_, hDb ▸ f1⟩
    rw [mem_ball]
    have h9 := dist_triangle (D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * pythUnit w))
      (rotPole D (pythUnit w)) (ψ y₀)
    rw [f2] at h9
    linarith
  refine ⟨c, M, P, S, δ, ⟨hS.pos, hS.fit, hS.conn, fun z hz => ⟨mem_univ _, hSE hz⟩,
    subset_univ _, hS.arcs, hS.side⟩, hP₀ S hSN ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzH : lateT c C z ∈ H := late_up (hNU (hSN hz))
  refine ⟨hzH, ob_notMem_fillH hL0 hBc.isClosed hL hzH (w := rotMobiusDiskToH D (pythUnit w)
    (D.center + ((1 - η : ℝ) : ℂ) * (((D.rad : ℝ) : ℂ) * pythUnit w))) ?_ ?_⟩
  · rw [mem_closedBall_zero_iff, not_le]
    linarith
  · refine hTc.subset_connectedComponentIn ?_ hTs (mem_image_of_mem _ hfar)
    rw [hT]
    exact mem_image_of_mem _ (hY ▸ Or.inl (mem_image_of_mem ψ (hSQ hz)))

end IGBlueprint.Lib.N34_4
