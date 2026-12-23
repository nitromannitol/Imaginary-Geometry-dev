import IGBlueprint.Lib.N29_5FinUnif
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 29.5: which boundary arc is which

`Cell.exists_banks`: in the half plane coordinate of a cell with `0` at the opening and `∞` at the
closing the positive real axis goes to the lower wall and the negative real axis to the upper wall.
The proof compares the turns of the two walls about an interior point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)
open QuantumZipper.CA (cayley cayleyInv)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

variable {D J : Set ℂ} {φ : ℂ → ℂ}

theorem DiskMap.mem (h : DiskMap D J φ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : φ w ∈ D :=
  h.ball_eq ▸ ⟨w, hw, rfl⟩

theorem DiskMap.pk_log (h : DiskMap D J φ) (hD : D ⊆ Diam) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    pk ((unpk ∘ φ) w) = φ w := pk_unpk (hD (h.mem hw))

theorem DiskMap.log_inj (h : DiskMap D J φ) (hD : D ⊆ Diam) : InjOn (unpk ∘ φ) (ball 0 1) := by
  intro w hw v hv he
  have := congrArg pk he
  rw [h.pk_log hD hw, h.pk_log hD hv] at this
  exact h.inj (ball_subset_closedBall hw) (ball_subset_closedBall hv) this

/-- **The continuous logarithm of the quotient `(φ w - φ 0) / w`** up to the unit circle. -/
theorem DiskMap.exists_log (h : DiskMap D J φ) (hD : D ⊆ Diam) :
    ∃ m : ℂ → ℂ, ContinuousOn m (closedBall 0 1 \ {0}) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1 \ {0}, Complex.exp (m w) = (φ w - φ 0) / w := by
  set L := unpk ∘ φ with hL
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hLi := h.log_inj hD
  have hds : ContinuousOn (dslope L 0) (ball 0 1) :=
    (continuousOn_dslope isOpen_ball h.diff).comp (f := fun w : ℂ => ((0 : ℂ), w))
      (Continuous.prodMk_right 0).continuousOn fun w hw => ⟨h0, hw⟩
  obtain ⟨l, hl, hle⟩ := exists_log_convex (convex_ball (0 : ℂ) 1) isOpen_ball ⟨0, h0⟩ hds
    fun w hw => dslope_ne_zero isOpen_ball h.diff hLi h0 hw
  have hLne : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, L 0 ≠ L w := fun w hw he => hw.2 (hLi h0 hw.1 he).symm
  set S : Set ℂ := ball 0 1 \ {0} with hS
  set T : Set ℂ := closedBall 0 1 \ {0} with hT
  have hST : S ⊆ T := sdiff_subset_sdiff_left ball_subset_closedBall
  have hTS : T ⊆ closure S := by
    rintro w ⟨hw, hw0⟩
    have h1 : w ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    rw [_root_.mem_closure_iff] at h1 ⊢
    intro o ho hwo
    obtain ⟨x, ⟨h2, h3⟩, h4⟩ := h1 _ (ho.inter isOpen_compl_singleton) ⟨hwo, hw0⟩
    exact ⟨x, h2, h4, h3⟩
  have hLc : ContinuousOn L (ball 0 1) := h.diff.continuousOn
  obtain ⟨m, hm, hme, -⟩ := extend_log (S := S) (T := T) (q := fun w => (φ w - φ 0) / w)
    (ℓ := fun w => Complex.log ((pk (L w) - pk (L 0)) / (L w - L 0)) + l w) hST hTS
    (((h.cont.mono sdiff_subset).sub continuousOn_const).div continuousOn_id fun w hw => hw.2)
    (fun w hw => div_ne_zero (sub_ne_zero.2 fun he =>
      hw.2 (h.inj hw.1 (ball_subset_closedBall h0) he)) hw.2)
    (by
      refine ContinuousOn.add (ContinuousOn.clog (ContinuousOn.div ?_ ?_ ?_) ?_)
        (hl.mono sdiff_subset)
      · exact (continuous_pk.comp_continuousOn (hLc.mono sdiff_subset)).sub continuousOn_const
      · exact (hLc.mono sdiff_subset).sub continuousOn_const
      · exact fun w hw => sub_ne_zero.2 (hLne w hw).symm
      · exact fun w hw => pk_slit (hLne w hw))
    (fun w hw => by
      have h1 := hLne w hw
      have h2 : L w - L 0 ≠ 0 := sub_ne_zero.2 h1.symm
      have h3 : w ≠ 0 := hw.2
      have h4 : pk (L w) - pk (L 0) ≠ 0 := sub_ne_zero.2 fun he => h1 (pk_injective he).symm
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero h4 h2), hle w hw.1, dslope_of_ne _ h3,
        slope_def_field, ← h.pk_log hD hw.1, ← h.pk_log hD h0, sub_zero]
      field_simp
      rfl)
    (by
      intro b hb U hU
      have hU' : U ∩ {0}ᶜ ∈ 𝓝 b := inter_mem hU (isOpen_compl_singleton.mem_nhds hb.2)
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU'
      refine ⟨ball b ε, ball_mem_nhds b hε, hεU.trans inter_subset_left, ?_⟩
      have e : ball b ε ∩ S = ball b ε ∩ ball 0 1 := by
        ext p
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hεU h.1).2⟩⟩
      rw [e]
      exact ((convex_ball b ε).inter (convex_ball 0 1)).isPreconnected)
  exact ⟨m, hm, hme⟩

/-- A path along the unit circle from the angle `α` to the angle `β`. -/
def circ (φ : ℂ → ℂ) (v : ℂ) (x : ℝ) : ℂ := φ (v * Complex.exp ((x : ℂ) * Complex.I))

theorem circ_mem {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) : v * Complex.exp ((x : ℂ) * Complex.I) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_mul, hv, one_mul, Complex.norm_exp_ofReal_mul_I]

theorem DiskMap.circ_cont (h : DiskMap D J φ) {v : ℂ} (hv : ‖v‖ = 1) : Continuous (circ φ v) :=
  h.cont.comp_continuous (by fun_prop) fun x => sphere_subset_closedBall (circ_mem hv x)

theorem DiskMap.circ_turn (h : DiskMap D J φ) (hD : D ⊆ Diam) {v : ℂ} (hv : ‖v‖ = 1) :
    ∃ m : ℝ → ℂ, m (-(2 * Real.pi)) = m 0 ∧ ∀ α β : ℝ,
      turn (fun t => circ φ v (α + (β - α) * t)) 0 1 (φ 0) = m β - m α + ((β - α : ℝ) : ℂ) * Complex.I := by
  obtain ⟨m, hm, hme⟩ := h.exists_log hD
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hmem : ∀ x : ℝ, v * Complex.exp ((x : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) 1 \ {0} := fun x =>
    ⟨sphere_subset_closedBall (circ_mem hv x), mul_ne_zero hv0 (Complex.exp_ne_zero _)⟩
  refine ⟨fun x => m (v * Complex.exp ((x : ℂ) * Complex.I)), ?_, fun α β => ?_⟩
  · have : (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) := by push_cast; ring
    simp only [this, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp
  · have hL : LiftOn (fun t => circ φ v (α + (β - α) * t)) 0 1 (φ 0) (fun t =>
        m (v * Complex.exp (((α + (β - α) * t : ℝ) : ℂ) * Complex.I)) +
          ((α + (β - α) * t : ℝ) : ℂ) * Complex.I + Complex.log v) := by
      refine ⟨?_, fun t _ => ?_⟩
      · refine ((hm.comp_continuous (by fun_prop) fun t => hmem _).add (by fun_prop)
          |>.add continuous_const).continuousOn
      · rw [Complex.exp_add, Complex.exp_add, hme _ (hmem _), Complex.exp_log hv0]
        unfold circ
        have := Complex.exp_ne_zero (((α + (β - α) * t : ℝ) : ℂ) * Complex.I)
        field_simp
    rw [hL.turn_eq zero_le_one]
    simp only [mul_one, mul_zero, add_zero, add_sub_cancel]
    push_cast; ring

/-- Two paths with the same ends, one inside the other simple arc, turn alike. -/
theorem turn_of_image {u r : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hui : InjOn u (Icc a b)) (hr : ContinuousOn r (Icc 0 1)) (hsub : r '' Icc 0 1 ⊆ u '' Icc a b)
    (h0 : r 0 = u a) (h1 : r 1 = u b) {z : ℂ} (hz : ∀ t ∈ Icc a b, u t ≠ z) :
    turn r 0 1 z = turn u a b z := by
  set ψ : ℝ → ℝ := invFunOn u (Icc a b) ∘ r with hψ
  have hm : MapsTo r (Icc 0 1) (u '' Icc a b) := fun t ht => hsub ⟨t, ht, rfl⟩
  have hψc : ContinuousOn ψ (Icc 0 1) := (continuousOn_invFunOn isCompact_Icc hu hui).comp hr hm
  have hψm : MapsTo ψ (Icc 0 1) (Icc a b) := fun t ht => invFunOn_mem (hm ht)
  have hψe : EqOn r (u ∘ ψ) (Icc 0 1) := fun t ht => (invFunOn_eq (hm ht)).symm
  have e0 : ψ 0 = a := by
    show invFunOn u (Icc a b) (r 0) = a
    rw [h0]; exact hui.leftInvOn_invFunOn (left_mem_Icc.2 hab)
  have e1 : ψ 1 = b := by
    show invFunOn u (Icc a b) (r 1) = b
    rw [h1]; exact hui.leftInvOn_invFunOn (right_mem_Icc.2 hab)
  rw [turn_congr zero_le_one hψe, turn_comp hab zero_le_one hu hz hψc hψm e0 e1]

/-! ### The Cayley transform on the real line -/

/-- The angle of the Cayley transform. -/
def ang (x : ℝ) : ℝ := 2 * Real.arctan x - Real.pi

theorem cayley_ang (x : ℝ) : cayley x = Complex.exp ((ang x : ℂ) * Complex.I) := by
  have hc := Real.cos_arctan_pos x
  have h1 : Complex.exp ((ang x : ℂ) * Complex.I) =
      -(Complex.exp ((Real.arctan x : ℂ) * Complex.I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    have : (ang x : ℂ) * Complex.I = ((2 : ℕ) : ℂ) * ((Real.arctan x : ℂ) * Complex.I) - Real.pi * Complex.I := by
      simp only [ang]; push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have h2 : (x : ℂ) * (Real.cos (Real.arctan x) : ℂ) = (Real.sin (Real.arctan x) : ℂ) := by
    have := Real.tan_mul_cos hc.ne'
    rw [Real.tan_arctan] at this
    exact_mod_cast this
  have h3 : ((Real.sin (Real.arctan x) : ℂ)) ^ 2 + (Real.cos (Real.arctan x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.arctan x)
  have hne : (x : ℂ) + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  have hc' : (Real.cos (Real.arctan x) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, QuantumZipper.CA.cayley,
    div_eq_iff hne]
  apply mul_left_cancel₀ hc'
  have hI := Complex.I_sq
  set c : ℂ := (Real.cos (Real.arctan x) : ℂ)
  set d : ℂ := (Real.sin (Real.arctan x) : ℂ)
  linear_combination (1 + (c + d * Complex.I) ^ 2) * h2 + ((c + d * Complex.I) * Complex.I) * h3 +
    ((c + d * Complex.I) * d * c + d) * hI

theorem ang_mem (x : ℝ) : ang x ∈ Ioo (-(2 * Real.pi)) 0 := by
  have h3 := Real.neg_pi_div_two_lt_arctan x
  have h4 := Real.arctan_lt_pi_div_two x
  constructor <;> unfold ang <;> linarith

theorem ang_strictMono : StrictMono ang := fun x y h => by
  have := Real.arctan_strictMono h
  unfold ang; linarith

theorem exists_ang {α : ℝ} (h : α ∈ Ioo (-(2 * Real.pi)) 0) : ∃ x, ang x = α := by
  refine ⟨Real.tan ((α + Real.pi) / 2), ?_⟩
  rw [ang, Real.arctan_tan (by linarith [h.1]) (by linarith [h.2])]
  ring

/-- Two points of the unit circle are related by the Cayley transform of a real number. -/
theorem exists_shift {v s : ℂ} (hv : ‖v‖ = 1) (hs : ‖s‖ = 1) (hne : s ≠ v) :
    ∃ a : ℝ, v * cayley a = s := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  set t := v⁻¹ * s with ht
  have hvt : v * t = s := by rw [ht, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
  have ht1 : ‖t‖ = 1 := by rw [ht, norm_mul, norm_inv, hv, hs, inv_one, one_mul]
  have htne : t ≠ 1 := by rintro h; rw [h, mul_one] at hvt; exact hne hvt.symm
  have htb : t ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall, dist_zero_right, ht1]
  have hre : cayleyInv t ∉ QuantumZipper.H := by
    intro hm
    have := QuantumZipper.CA.cayley_mem_ball hm
    rw [QuantumZipper.CA.cayley_cayleyInv htne, mem_ball_zero_iff, ht1] at this
    exact lt_irrefl _ this
  have him : (cayleyInv t).im = 0 :=
    le_antisymm (not_lt.1 hre) (QuantumZipper.CA.cayleyInv_mem_Hbar htb)
  refine ⟨(cayleyInv t).re, ?_⟩
  have : (((cayleyInv t).re : ℝ) : ℂ) = cayleyInv t := by apply Complex.ext <;> simp [him]
  rw [this, QuantumZipper.CA.cayley_cayleyInv htne, hvt]

end IGBlueprint.Lib.N29_5Fin
