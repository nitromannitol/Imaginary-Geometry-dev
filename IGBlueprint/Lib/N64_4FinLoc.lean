import IGBlueprint.Lib.N64_4FinLif

/-!
# Node 64.4: the contacts in the cover, read from the last chord (`liftStep`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {a : Arrival} {Z : Curve} {K : ℝ} {s e : Side} {Λ : ℂ → ℂ}

/-- The coordinate of the point `y` of the last chord. -/
def yz (a : Arrival) (y : ℝ) : ℝ := -(a.port a.chosen + a.chosen.sign*y - a.seam)⁻¹

theorem sign_cases (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s; exacts [.inr rfl, .inl rfl]

section Coord

variable (S : Slit a.stem a.z a.x a.port a.seam)
include S

omit S in
theorem port_far (a : Arrival) : a.port a.chosen + a.chosen.sign*(-a.width) = a.port a.chosen.opp := by
  have := entry_real a a.chosen (-a.width)
  rw [entry_far] at this
  exact (N43_3Fin.realPt_injective this).symm

theorem yz_facts {y : ℝ} (hy : y ≤ -a.width) : yz a y ∈ Icc (yR a) (yL a) ∧ 0 < a.chosen.sign*yz a y ∧
    a.port a.chosen + a.chosen.sign*y ≠ a.seam ∧ yo a.seam (a.entry a.chosen (realPt y)) = (yz a y : ℂ) := by
  have h5 := yc_sign S
  have hp := port_far a
  rw [entry_real]
  unfold yz
  rcases hc : a.chosen with _ | _
  · rw [hc] at hp
    simp only [Side.sign, Side.opp] at hp ⊢
    obtain ⟨h7, h8⟩ := (yo_outer S (v := a.port .left + -1*y)).2 (by linarith)
    exact ⟨⟨h8.1, (h8.2.trans h5.2).le⟩, by linarith [h8.2], h7, yo_real h7⟩
  · rw [hc] at hp
    simp only [Side.sign, Side.opp] at hp ⊢
    obtain ⟨h7, h8⟩ := (yo_outer S (v := a.port .right + 1*y)).1 (by linarith)
    exact ⟨⟨(h5.1.trans h8.1).le, h8.2⟩, by linarith [h8.1], h7, yo_real h7⟩

theorem yz_mono {y y' : ℝ} (hy' : y' ≤ -a.width) (h : y < y') : a.chosen.sign*yz a y < a.chosen.sign*yz a y' := by
  have hm := S.mid
  have hp := port_far a
  unfold yz
  rcases hc : a.chosen with _ | _
  · rw [hc] at hp
    simp only [Side.sign, Side.opp] at hp ⊢
    have h1 : 0 < a.port .left + -1*y' - a.seam := by linarith [hm.2]
    have := (inv_lt_inv₀ (show 0 < a.port .left + -1*y - a.seam by linarith) h1).2 (by linarith)
    linarith
  · rw [hc] at hp
    simp only [Side.sign, Side.opp] at hp ⊢
    have h1 : 0 < a.seam - (a.port .right + 1*y') := by linarith [hm.1]
    have := (inv_lt_inv₀ (show 0 < a.seam - (a.port .right + 1*y) by linarith) h1).2 (by linarith)
    rw [← neg_sub a.seam, ← neg_sub a.seam, inv_neg, inv_neg]
    linarith

theorem yz_surj {y : ℝ} (hy : y ∈ Icc (yR a) (yL a)) (h : 0 < a.chosen.sign*y) : ∃ y' ≤ -a.width, y = yz a y' := by
  have hm := S.mid
  have hp := port_far a
  have hy0 : y ≠ 0 := by rintro rfl; simp at h
  refine ⟨a.chosen.sign*(-y⁻¹ + a.seam - a.port a.chosen), ?_, ?_⟩
  · unfold yR yL yc at hy
    rcases hc : a.chosen with _ | _
    · rw [hc] at hp h
      simp only [Side.sign, Side.opp] at hp h ⊢
      have h1 : 0 < a.port .right - a.seam := by linarith [hm.2]
      have h2 : (-y) ≤ (a.port .right - a.seam)⁻¹ := by linarith [hy.1]
      have h3 := (le_inv_comm₀ (by linarith) h1).1 h2
      rw [inv_neg] at h3
      linarith
    · rw [hc] at hp h
      simp only [Side.sign, Side.opp] at hp h ⊢
      have h1 : 0 < a.seam - a.port .left := by linarith [hm.1]
      have h2 : y ≤ (a.seam - a.port .left)⁻¹ := by
        rw [← neg_sub (a.port .left), inv_neg]; exact hy.2
      have h3 := (le_inv_comm₀ (by linarith) h1).1 h2
      linarith
  · unfold yz
    rw [sign_cancel, add_sub_cancel, add_sub_cancel_right, inv_neg, inv_inv, neg_neg]

end Coord

section Angle

variable (S : Slit a.stem a.z a.x a.port a.seam) (A : Ang a Λ)
include S A

/-- The signs of the angle. -/
theorem ang_facts {y : ℝ} (hy : y ∈ Icc (yR a) (yL a)) : (Λ (y:ℂ)).im ∈ Ioo (-(2*π)) (2*π) ∧
    (0 < a.chosen.sign*y → 0 < a.chosen.sign*(Λ (y:ℂ)).im) ∧ (a.chosen.sign*y ≤ 0 → a.chosen.sign*(Λ (y:ℂ)).im ≤ 0) ∧
      (a.chosen.sign*y < 0 → a.chosen.sign*(Λ (y:ℂ)).im < 0) := by
  have h5 := yc_sign S
  have hl : yL a ∈ Icc (yR a) (yL a) := ⟨(h5.1.trans h5.2).le, le_rfl⟩
  have hr : yR a ∈ Icc (yR a) (yL a) := ⟨le_rfl, (h5.1.trans h5.2).le⟩
  have h0 : (0:ℝ) ∈ Icc (yR a) (yL a) := ⟨h5.1.le, h5.2.le⟩
  have e0 : (Λ ((0:ℝ):ℂ)).im = 0 := by rw [Complex.ofReal_zero, A.zero, Complex.zero_im]
  have ht : (Λ (yL a : ℂ)).im = (Λ (yR a : ℂ)).im + 2*π := by rw [A.turn]; simp
  have b1 : (Λ (yR a : ℂ)).im < 0 := by have := A.mono hr h0 h5.1; simp only at this; rwa [e0] at this
  have b2 : 0 < (Λ (yL a : ℂ)).im := by have := A.mono h0 hl h5.2; simp only at this; rwa [e0] at this
  have b3 : (Λ (yR a : ℂ)).im ≤ (Λ (y:ℂ)).im := A.mono.monotoneOn hr hy hy.1
  have b4 : (Λ (y:ℂ)).im ≤ (Λ (yL a : ℂ)).im := A.mono.monotoneOn hy hl hy.2
  have p1 : 0 < y → 0 < (Λ (y:ℂ)).im := fun h => by have := A.mono h0 hy h; simp only at this; rwa [e0] at this
  have p2 : y < 0 → (Λ (y:ℂ)).im < 0 := fun h => by have := A.mono hy h0 h; simp only at this; rwa [e0] at this
  have p3 : y = 0 → (Λ (y:ℂ)).im = 0 := fun h => by rw [h]; exact e0
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rcases sign_cases a.chosen with hc | hc <;> rw [hc] <;> intro h
    · have := p1 (by linarith); linarith
    · have := p2 (by linarith); linarith
  · rcases sign_cases a.chosen with hc | hc <;> rw [hc] <;> intro h
    · rcases (show y ≤ 0 by linarith).eq_or_lt with h' | h'
      · rw [p3 h']; simp
      · have := p2 h'; linarith
    · rcases (show 0 ≤ y by linarith).eq_or_lt with h' | h'
      · rw [p3 h'.symm]; simp
      · have := p1 h'; linarith
  · rcases sign_cases a.chosen with hc | hc <;> rw [hc] <;> intro h
    · have := p2 (by linarith); linarith
    · have := p1 (by linarith); linarith

omit S in
theorem ang_mono {y y' : ℝ} (hy : y ∈ Icc (yR a) (yL a)) (hy' : y' ∈ Icc (yR a) (yL a)) (h : a.chosen.sign*y < a.chosen.sign*y') :
    a.chosen.sign*(Λ (y:ℂ)).im < a.chosen.sign*(Λ (y':ℂ)).im := by
  rcases sign_cases a.chosen with hc | hc <;> rw [hc] at h ⊢
  · have := A.mono hy hy' (by linarith); simp only at this; linarith
  · have := A.mono hy' hy (by linarith); simp only at this; linarith

end Angle

/-- The point of the cover of the point `y` of the last chord. -/
def bt (a : Arrival) (Λ : ℂ → ℂ) (y : ℝ) : ℝ := -((Λ (yz a y : ℂ)).im)⁻¹

theorem sign_inv (s : Side) (t : ℝ) : s.sign * (-t⁻¹) = -(s.sign*t)⁻¹ := by
  rcases sign_cases s with h | h <;> rw [h]
  · simp
  · rw [neg_one_mul, neg_one_mul, inv_neg]

theorem lap_eq {v : ℝ} (hv : v ≠ 0) : coverLap v = -v⁻¹/(2*π) := by
  unfold coverLap fullTurn
  have := Real.pi_pos
  field_simp

theorem mm_sign (a : Arrival) (j : ℕ) : a.chosen.sign * (mm a j : ℝ) = (j:ℝ) - a.turns := by
  unfold mm; cases a.chosen <;> simp [Side.select, Side.sign]

/-- **The contacts in the cover.** -/
theorem liftStep : LiftStep := by
  intro K s e a Z h
  obtain ⟨T, hT⟩ := h.lift
  obtain ⟨Λ, c1, c2, c3, c4, c5, c6⟩ := exists_angle h.slit hT
  have A : Ang a Λ := ⟨c1, c2, c3, c4, c5, c6⟩
  have S := h.slit
  have hpi := Real.two_pi_pos
  set σ := a.chosen.sign with hσ
  have hσσ : σ*σ = 1 := sign_sq _
  -- a contact on the far side is one of the last chord
  have far : ∀ v : ℝ, σ*v < 0 → realPt v ∈ Z.trace → ∃ y ≤ -a.width, realPt y ∈ (slitChord a a.turns).trace ∧ v = bt a Λ y := by
    intro v hv hvZ
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨j, hj, s, hs, y, hy, hyo, hvy⟩ := contact h A hv0 hvZ
    obtain ⟨t1, t2, t3, -⟩ := ang_facts S A hy
    have h1 : 0 < σ*(-v⁻¹) := by rw [sign_inv]; exact neg_pos.2 (inv_lt_zero.2 hv)
    rw [hvy, mul_add, ← mul_assoc, mm_sign] at h1
    have hsy : 0 < σ*y := by
      by_contra hn
      have h2 := t3 (not_lt.1 hn)
      have h3 : (j:ℝ) - a.turns ≤ 0 := by have : (j:ℝ) ≤ a.turns := by exact_mod_cast hj
                                          linarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h3 (neg_nonpos.2 hpi.le)]
    have hjt : j = a.turns := by
      by_contra hn
      have h3 : (j:ℝ) - a.turns ≤ -1 := by
        have : j + 1 ≤ a.turns := by omega
        have : (j:ℝ) + 1 ≤ a.turns := by exact_mod_cast this
        linarith
      have h4 : σ*(Λ (y:ℂ)).im < 2*π := by
        rcases sign_cases a.chosen with hc | hc <;> rw [hσ, hc] <;> linarith [t1.1, t1.2]
      nlinarith
    subst hjt
    obtain ⟨y', hy', e1⟩ := yz_surj S hy hsy
    obtain ⟨k1, k2, k3, k4⟩ := yz_facts S hy'
    refine ⟨y', hy', ⟨s, hs, ?_⟩, ?_⟩
    · refine (turn_entry a a.chosen).inj ?_
      show en a a.turns s = _
      rw [← qm_yo (en_ne h le_rfl hs), hyo, e1, ← k4, qm_yo]
      rw [entry_real]; exact fun e => k3 (N43_3Fin.realPt_injective e)
    · have h2 : (mm a a.turns : ℝ) = 0 := by unfold mm; cases a.chosen <;> simp [Side.select]
      rw [h2, zero_mul, add_zero] at hvy
      unfold bt; rw [← e1, ← hvy, inv_neg, inv_inv, neg_neg]
  have btneg : ∀ y ≤ -a.width, σ*bt a Λ y < 0 := fun y hy => by
    obtain ⟨k1, k2, -, -⟩ := yz_facts S hy
    unfold bt; rw [sign_inv]
    exact neg_neg_of_pos (inv_pos.2 ((ang_facts S A k1).2.1 k2))
  have btlap : ∀ y ≤ -a.width, σ*coverLap (bt a Λ y) ∈ Ioo 0 1 := fun y hy => by
    obtain ⟨k1, k2, -, -⟩ := yz_facts S hy
    obtain ⟨t1, t2, -⟩ := ang_facts S A k1
    have h0 : bt a Λ y ≠ 0 := fun e => by have := btneg y hy; rw [e] at this; simp at this
    rw [lap_eq h0]
    have h1 : -(bt a Λ y)⁻¹ = (Λ (yz a y : ℂ)).im := by unfold bt; rw [inv_neg, inv_inv, neg_neg]
    rw [h1, ← mul_div_assoc]
    refine ⟨div_pos (t2 k2) hpi, (div_lt_one hpi).2 ?_⟩
    rcases sign_cases a.chosen with hc | hc <;> rw [hσ, hc] <;> linarith [t1.1, t1.2]
  have btmono : StrictMonoOn (fun y => σ*bt a Λ y) (Iic (-a.width)) := fun y hy y' hy' hyy => by
    have h1 := yz_facts S (show y ≤ -a.width from hy)
    have h2 := yz_facts S (show y' ≤ -a.width from hy')
    have h3 := ang_mono A h1.1 h2.1 (yz_mono S hy' hyy)
    have h4 := (ang_facts S A h1.1).2.1 h1.2.1
    simp only [bt, hσ, sign_inv]
    have := (inv_lt_inv₀ (h4.trans h3) h4).2 h3
    linarith
  refine ⟨fun v hv hvZ => ?_, ⟨bt a Λ, btmono, fun y hy => ⟨btneg y hy, ?_, ⟨?_, ?_⟩, ?_⟩⟩, fun ht v hv hvZ => ?_, fun ht => ?_⟩
  · obtain ⟨y, hy, h1, h2⟩ := far v hv hvZ
    exact ⟨h2 ▸ btlap y hy, y, hy, h1⟩
  · -- the place
    obtain ⟨k1, k2, k3, k4⟩ := yz_facts S hy
    have h0 := (ang_facts S A k1).2.1 k2
    have h0' : (Λ (yz a y : ℂ)).im ≠ 0 := fun e => by rw [e] at h0; simp at h0
    have hq : a.entry a.chosen (realPt y) ∈ closure half := (turn_entry a a.chosen).maps' (Slit.realPt_closure y)
    have hq' : a.entry a.chosen (realPt y) ≠ realPt a.seam := by
      rw [entry_real]; exact fun e => k3 (N43_3Fin.realPt_injective e)
    have h1 : realPt (bt a Λ y) = up (Λ (yz a y : ℂ)) := by
      have h3 : Λ (yz a y : ℂ) = ((Λ (yz a y : ℂ)).im : ℂ) * Complex.I := Complex.ext (by simp [A.re _ k1]) (by simp)
      rw [h3]
      unfold up bt
      rw [show -Complex.I * (((Λ (yz a y : ℂ)).im : ℂ) * Complex.I) = ((Λ (yz a y : ℂ)).im : ℂ) by
        linear_combination -((Λ (yz a y : ℂ)).im : ℂ) * Complex.I_sq, exchange_of_ne (Complex.ofReal_ne_zero.2 h0')]
      show pt _ = pt _
      congr 1; push_cast; rfl
    rw [h1]
    refine cover_any S.seed (S.mapsTo hq) ?_
    rw [← k4, A.exp _ (yo_mem hq hq')]
    unfold ph; rw [qm_yo hq']; rfl
  · rintro ⟨s, hs, h1⟩
    obtain ⟨k1, k2, k3, k4⟩ := yz_facts S hy
    have h0 := (ang_facts S A k1).2.1 k2
    have h0' : (Λ (yz a y : ℂ)).im ≠ 0 := fun e => by rw [e] at h0; simp at h0
    refine (contact' h A hs k1 ?_ h0').2
    unfold en; rw [h1]; exact k4
  · intro hyZ
    obtain ⟨y', hy', h1, h2⟩ := far _ (btneg y hy) hyZ
    have : y = y' := btmono.injOn (show y ∈ Iic _ from hy) (show y' ∈ Iic _ from hy') (by simp only [h2])
    rw [this]; exact h1
  · intro v hv hvZ
    obtain ⟨y', hy', -, h2⟩ := far v hv hvZ
    exact ⟨y', hy', h2⟩
  · -- the near side, for one chord
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨j, hj, s, hs, y, hy, hyo, hvy⟩ := contact h A hv0 hvZ
    obtain ⟨t1, -⟩ := ang_facts S A hy
    have hj0 : j = a.turns := by omega
    have h2 : (mm a j : ℝ) = 0 := by rw [hj0]; unfold mm; cases a.chosen <;> simp [Side.select]
    rw [h2, zero_mul, add_zero] at hvy
    have h1 : σ*(-v⁻¹) < 0 := by rw [sign_inv]; exact neg_neg_of_pos (inv_pos.2 hv)
    rw [hvy] at h1
    rw [lap_eq hv0, hvy, ← mul_div_assoc]
    refine ⟨?_, div_neg_of_neg_of_pos h1 hpi⟩
    rw [lt_div_iff₀ hpi]
    rcases sign_cases a.chosen with hc | hc <;> rw [hc] <;> linarith [t1.1, t1.2]
  · -- the landing point
    have h5 := yc_sign S
    have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    set y₀ := yc a.seam a.port a.chosen with hy₀
    have hy0 : y₀ ∈ Icc (yR a) (yL a) ∧ σ*y₀ < 0 ∧ ∀ y ∈ Icc (yR a) (yL a), y = y₀ ∨ σ*y₀ < σ*y := by
      rcases hc : a.chosen with _ | _
      · have e1 : y₀ = yL a := by rw [hy₀, hc]
        rw [hσ, hc, e1]
        refine ⟨⟨(h5.1.trans h5.2).le, le_rfl⟩, by simp only [Side.sign]; linarith [h5.2], fun y hy => ?_⟩
        rcases hy.2.eq_or_lt with h6 | h6
        · exact .inl h6
        · right; simp only [Side.sign]; linarith
      · have e1 : y₀ = yR a := by rw [hy₀, hc]
        rw [hσ, hc, e1]
        refine ⟨⟨le_rfl, (h5.1.trans h5.2).le⟩, by simp only [Side.sign]; linarith [h5.1], fun y hy => ?_⟩
        rcases hy.1.eq_or_lt with h6 | h6
        · exact .inl h6.symm
        · right; simp only [Side.sign]; linarith
    obtain ⟨m1, m2, m3⟩ := hy0
    have h0 := (ang_facts S A m1).2.2.2 m2
    have h0' : (Λ (y₀ : ℂ)).im ≠ 0 := fun e => by rw [e] at h0; simp at h0
    obtain ⟨n1, n2⟩ := contact' h A h00 m1 (by rw [en_zero h le_rfl]; exact yo_port h _) h0'
    refine ⟨_, ?_, n2, ?_, fun v hv hvZ => ?_⟩
    · rw [sign_inv]; exact neg_pos.2 (inv_lt_zero.2 h0)
    · rw [← n1, V_proj h A le_rfl h00, show (slitChord a a.turns).run 0 = pt 0 from h.start _ le_rfl]
      exact (place_facts S a.chosen).2.1
    · have hv0 : v ≠ 0 := by rintro rfl; simp at hv
      obtain ⟨j, hj, s, hs, y, hy, hyo, hvy⟩ := contact h A hv0 hvZ
      have hj0 : j = a.turns := by omega
      have h2 : (mm a j : ℝ) = 0 := by rw [hj0]; unfold mm; cases a.chosen <;> simp [Side.select]
      rw [h2, zero_mul, add_zero] at hvy
      have h1 : σ*(-v⁻¹) < 0 := by rw [sign_inv]; exact neg_neg_of_pos (inv_pos.2 hv)
      rw [hvy] at h1
      have h3 : σ*(Λ (y₀:ℂ)).im ≤ σ*(Λ (y:ℂ)).im := by
        rcases m3 y hy with h6 | h6
        · rw [h6]
        · exact (ang_mono A m1 hy h6).le
      have h4 : v = -((Λ (y:ℂ)).im)⁻¹ := by rw [← hvy, inv_neg, inv_inv, neg_neg]
      have h6 : |(Λ (y:ℂ)).im| ≤ |(Λ (y₀:ℂ)).im| := by
        have a1 : ∀ t : ℝ, |σ*t| = |t| := fun t => by
          rcases sign_cases a.chosen with hc | hc <;> rw [hσ, hc] <;> simp
        rw [← a1, ← a1 (Λ (y₀:ℂ)).im, abs_of_neg h1, abs_of_neg h0]; linarith
      rw [h4, abs_neg, abs_neg, abs_inv, abs_inv]
      have h7 : 0 < |(Λ (y:ℂ)).im| := abs_pos.2 fun e => by rw [e] at h1; simp at h1
      exact (inv_le_inv₀ (h7.trans_le h6) h7).2 h6

end IGBlueprint.Lib.N64_4Fin
