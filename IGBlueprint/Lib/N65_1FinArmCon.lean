import IGBlueprint.Lib.N65_1FinArmTim
import IGBlueprint.Lib.N63_3FinBCpy

/-!
# Node 65.1, `ArmStep`: a contact of the bank is a contact of one of its chords

`exists_cnt`: a genuine point `realPt v` of the bank which does not go to the landing point is a real point `x₀` of a chord `j`, beyond one of the two corners.
`Cnt.place`: if its lap number is positive then `x₀` is on the side which is not the matching one, and the lap is the number of the turns which remain at `x₀`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Clk width_pos)
open IGBlueprint.Lib.N64_4Fin (Ang V mm en slitChord chd yo yR yL V_proj contact ang_facts mm_sign lap_eq qm_yo en_ne yo_pole en_mem real_inj realPt_ne_pole)
open IGBlueprint.Lib.N63_3Fin (nmap nrun zr ze Rep vv Oki nmap_vv lft)

variable {K : ℝ} {s e : Side} {a : Arrival} {Z : Curve} {Λ : ℂ → ℂ} {Θ : ℝ → ℝ} {κ : ℕ → ℝ → ℝ}

theorem sgn (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

/-- The place of a real point of a chord before the slit chart. -/
theorem en_vv (T : Theta a Z Λ Θ κ) (S : Slit a.stem a.z a.x a.port a.seam) {j : ℕ} {τ x₀ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (hr : (nrun a j).run τ = realPt x₀) :
    (Oki a j x₀ → en a j (κ j τ) = realPt (vv a j x₀)) ∧ (¬ Oki a j x₀ → en a j (κ j τ) = pole) := by
  have hs := sgn a.chosen
  have hw := width_pos S
  have h1 : (chd a j).run τ = realPt (a.chosen.sign * x₀) := by
    have h2 : (nrun a j).run τ = a.chosen.toRight ((chd a j).run τ) := N64_4Fin.run_toRight _ _ _
    rw [hr] at h2
    have h3 := congrArg a.chosen.toRight h2
    rw [N1_1.toRight_invol, N64_4Fin.toRight_real] at h3; exact h3.symm
  unfold en
  rw [T.slt j τ hτ, h1]
  unfold tt Oki vv
  by_cases hj : j < a.turns
  · rw [ite_eq_left hj, ite_eq_left hj]
    constructor
    · intro hO
      have hO := hO hj
      have h4 : a.width - a.chosen.sign * x₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hO)
      have h5 : targetMap (-a.width) (realPt (a.chosen.sign * x₀)) = realPt (a.width * (a.chosen.sign * x₀) / (a.width - a.chosen.sign * x₀)) := by
        show (if _ then _ else _) = _
        rw [ite_eq_right fun h => hO (by
          have h6 : ((a.chosen.sign * x₀ : ℝ) : ℂ) = ((a.width : ℝ) : ℂ) := by rw [h]; push_cast; ring
          exact_mod_cast h6)]
        show pt _ = pt _
        congr 1
        have h7 : (a.width : ℂ) - ((a.chosen.sign * x₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4
        have h8 : ((-a.width : ℝ) : ℂ) + ((a.chosen.sign * x₀ : ℝ) : ℂ) ≠ 0 := fun h => h7 (by push_cast at h ⊢; linear_combination -h)
        rw [Complex.ofReal_div, div_eq_div_iff h8 (by push_cast at h7 ⊢; exact h7)]
        push_cast; ring
      rw [h5, N62_7Fin.entry_real]
      congr 2
      rw [mul_div_assoc']; congr 1; linear_combination (a.width * x₀) * hs
    · intro hO
      have hO : a.chosen.sign * x₀ = a.width := by by_contra h; exact hO fun _ => h
      rw [hO]
      have h5 : targetMap (-a.width) (realPt a.width) = pole := by
        show (if _ then _ else _) = _
        exact ite_eq_left (by push_cast; ring)
      rw [h5]; exact N64_4Fin.entry_pole a _
  · rw [ite_eq_right hj, ite_eq_right hj]
    refine ⟨fun _ => ?_, fun h => absurd (fun h' => absurd h' hj) h⟩
    show a.entry a.chosen (realPt (a.chosen.sign * x₀)) = _
    rw [N62_7Fin.entry_real, ← mul_assoc, hs, one_mul]

/-- **A contact of the bank**, at a real point of the chord `j`. -/
structure Cnt (a : Arrival) (Θ : ℝ → ℝ) (t v : ℝ) (j : ℕ) (τ x₀ y₀ : ℝ) : Prop where
  hj : j ≤ a.turns
  hτ : τ ∈ Ioo (0:ℝ) 1
  time : Θ (j + 1 + τ) = t
  run : (nrun a j).run τ = realPt x₀
  oki : Oki a j x₀
  img : nmap a j (realPt x₀) = realPt y₀
  side : (a.chosen.sign * vv a j x₀ > a.chosen.sign * a.port a.chosen ∧ a.chosen.sign * coverLap v ∈ Ioo ((j:ℝ) - a.turns - 1) (j - a.turns)) ∨
    (a.chosen.opp.sign * vv a j x₀ > a.chosen.opp.sign * a.port a.chosen.opp ∧ a.chosen.sign * coverLap v ∈ Ioo ((j:ℝ) - a.turns) (j - a.turns + 1))

theorem corner_img (S : Slit a.stem a.z a.x a.port a.seam) (σ : Side) : a.stem.hydroChart (realPt (a.port σ)) = realPt a.x :=
  (S.corner _).2 (by cases σ; exacts [.inl rfl, .inr rfl])

theorem exists_cnt (h : N64_4Fin.Known K s e a Z) (A : Ang a Λ) (R : Rep a) (T : Theta a Z Λ Θ κ) {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : Z.run t = realPt v)
    (hv0 : v ≠ 0) (hx : coverOut (-a.z⁻¹) (Z.run t) ≠ realPt a.x) : ∃ j τ x₀ y₀, Cnt a Θ t v j τ x₀ y₀ ∧ coverOut (-a.z⁻¹) (Z.run t) = realPt y₀ := by
  have S := h.slit
  have htI : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  have hpi := Real.two_pi_pos
  obtain ⟨j, hj, s₀, hs₀, y, hy, hyo, hvy⟩ := contact h A hv0 (hv ▸ ⟨t, htI, rfl⟩)
  obtain ⟨τ, hτ, rfl⟩ := (T.clk j).surj hs₀
  have hV : V a Λ j (κ j τ) = realPt v := by
    unfold V
    have h3 : Λ (y:ℂ) = ((Λ (y:ℂ)).im : ℂ) * Complex.I := Complex.ext (by simp [A.re y hy]) (by simp)
    have h4 : (Λ (y:ℂ)).im + mm a j * (2 * π) ≠ 0 := by rw [← hvy]; exact neg_ne_zero.2 (inv_ne_zero hv0)
    rw [hyo, h3]
    have h5 : ((Λ (y:ℂ)).im : ℂ) * Complex.I + (mm a j : ℂ) * (2 * π * Complex.I) = (((Λ (y:ℂ)).im + mm a j * (2 * π) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h5]
    unfold N62_7Fin.up
    rw [show -Complex.I * ((((Λ (y:ℂ)).im + mm a j * (2 * π) : ℝ) : ℂ) * Complex.I) = (((Λ (y:ℂ)).im + mm a j * (2 * π) : ℝ) : ℂ) by
      linear_combination -(((Λ (y:ℂ)).im + mm a j * (2 * π) : ℝ) : ℂ) * Complex.I_sq, N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 h4), ← hvy]
    show pt _ = pt _
    congr 1; push_cast; simp
  have hrun := T.run j hj τ hτ
  have htime : Θ (j + 1 + τ) = t := h.arm.simple (T.maps (tim_mem hj hτ)) htI (by rw [hrun, hV, hv])
  have hproj : coverOut (-a.z⁻¹) (Z.run t) = a.stem.hydroChart (en a j (κ j τ)) := by
    rw [← htime, hrun, V_proj h A hj hs₀]; rfl
  have hen : ∀ x, en a j (κ j τ) = x → x ≠ pole := fun x hx' hp => h.once t ht (by rw [hproj, hx', hp]; exact S.f_pole)
  have hcor : ∀ σ, en a j (κ j τ) ≠ realPt (a.port σ) := fun σ hσ => hx (by rw [hproj, hσ, corner_img S])
  have hy0 : y ≠ 0 := fun h0 => by
    refine hen _ rfl ?_
    rw [← qm_yo (en_ne h hj hs₀), hyo, h0, Complex.ofReal_zero, N62_7Fin.qm_zero]
  -- the real point of the chord
  have hcl : (nrun a j).run τ ∈ closure half := R.run_cl hj hτ
  have hchd : (chd a j).run τ = a.chosen.toRight ((nrun a j).run τ) := by
    rw [show (nrun a j).run τ = a.chosen.toRight ((chd a j).run τ) from N64_4Fin.run_toRight _ _ _, N1_1.toRight_invol]
  have hreal : ∃ x₀, (nrun a j).run τ = realPt x₀ := by
    have himg : nmap a j ((nrun a j).run τ) = a.stem.hydroChart (en a j (κ j τ)) := by
      rw [tt_place, ← T.slt j τ hτ]; rfl
    have hv1 : en a j (κ j τ) = realPt (-y⁻¹ + a.seam) := by rw [← qm_yo (en_ne h hj hs₀), hyo, N62_7Fin.qm_real _ hy0]
    generalize hq : (nrun a j).run τ = q at hcl himg
    induction q using OnePoint.rec with
    | infty =>
      exfalso
      have h1 : en a j (κ j τ) = a.entry a.chosen (tt a j pole) := by
        unfold en; rw [T.slt j τ hτ, hchd, hq]; cases a.chosen <;> rfl
      unfold tt at h1
      split_ifs at h1 with hjt
      · rw [N62_7Fin.target_pole, N64_4Fin.entry_far] at h1; exact hcor _ h1
      · exact hen _ h1 (N64_4Fin.entry_pole a _)
    | coe z =>
      have hz : 0 ≤ z.im := N59_2Fin.closure_half_im hcl
      rcases hz.lt_or_eq with h1 | h1
      · exfalso
        -- an interior point goes to the inside
        have h2 : en a j (κ j τ) ∈ half := by
          unfold en
          rw [T.slt j τ hτ, hchd, hq]
          have h3 : a.chosen.toRight (pt z) ∈ half := by
            cases a.chosen
            · exact ⟨-(starRingEnd ℂ z), by show 0 < (-(starRingEnd ℂ z)).im; simpa using h1, rfl⟩
            · exact ⟨z, h1, rfl⟩
          have h4 : tt a j (a.chosen.toRight (pt z)) ∈ half := by
            unfold tt; split_ifs
            · exact (N47_2Fin.turn_target (neg_ne_zero.2 (width_pos S).ne')).maps h3
            · exact h3
          exact (N62_7Fin.turn_entry a a.chosen).maps h4
        rw [hv1] at h2
        exact N62_7Fin.Slit.real_notMem_half _ h2
      · exact ⟨z.re, by show pt z = pt _; congr 1; exact Complex.ext rfl (by simpa using h1.symm)⟩
  obtain ⟨x₀, hx₀⟩ := hreal
  have E := en_vv T S hτ hx₀
  have hO : Oki a j x₀ := by by_contra hO; exact hen _ (E.2 hO) rfl
  have hv1 := E.1 hO
  set v₁ := vv a j x₀ with hv₁
  have hvs : v₁ ≠ a.seam := fun e' => en_ne h hj hs₀ (by rw [hv1, e'])
  have hyv : y = -(v₁ - a.seam)⁻¹ := by
    rw [hv1, N64_4Fin.yo_real hvs] at hyo
    exact_mod_cast hyo.symm
  have hm := S.mid
  obtain ⟨f1, f2, -, f4⟩ := ang_facts S A hy
  have hL : v₁ ≠ a.port .left := fun e' => hcor .left (by rw [hv1, e'])
  have hR : v₁ ≠ a.port .right := fun e' => hcor .right (by rw [hv1, e'])
  have hpos : 0 < y → v₁ < a.port .left := fun h1 => by
    have h2 : 0 < a.seam - v₁ := by
      have h3 : 0 < (a.seam - v₁)⁻¹ := by rw [← neg_sub, inv_neg, ← hyv]; exact h1
      exact inv_pos.1 h3
    have h3 : y ≤ (a.seam - a.port .left)⁻¹ := by rw [← neg_sub (a.port .left), inv_neg]; exact hy.2
    rw [hyv, ← inv_neg, neg_sub] at h3
    have h4 := (inv_le_inv₀ h2 (by linarith [hm.1])).1 h3
    exact lt_of_le_of_ne (by linarith) hL
  have hneg : y < 0 → a.port .right < v₁ := fun h1 => by
    have h2 : 0 < v₁ - a.seam := by
      have h3 : 0 < (v₁ - a.seam)⁻¹ := by linarith [hyv]
      exact inv_pos.1 h3
    have h3 : -(a.port .right - a.seam)⁻¹ ≤ y := hy.1
    rw [hyv, neg_le_neg_iff] at h3
    have h4 := (inv_le_inv₀ h2 (by linarith [hm.2])).1 h3
    exact lt_of_le_of_ne (by linarith) (Ne.symm hR)
  have hlap : a.chosen.sign * coverLap v = a.chosen.sign * (Λ (y:ℂ)).im / (2 * π) + (j - a.turns) := by
    rw [lap_eq hv0, hvy, ← mm_sign a j]; field_simp
  have hyreal : ∃ y₀, a.stem.hydroChart (realPt v₁) = realPt y₀ := by
    rcases lt_or_gt_of_ne hy0 with h1 | h1
    · obtain ⟨p, hp, -⟩ := N63_3Fin.out_pt S .right (v := v₁) (by simpa [Side.sign] using hneg h1); exact ⟨p, hp⟩
    · obtain ⟨p, hp, -⟩ := N63_3Fin.out_pt S .left (v := v₁) (by simpa [Side.sign] using hpos h1); exact ⟨p, hp⟩
  obtain ⟨y₀, hy₀⟩ := hyreal
  have hτ' : τ ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hτ.1 fun h0 => ?_, lt_of_le_of_ne hτ.2 fun h0 => ?_⟩
    · have h1 := R.start j hj
      rw [h0, hx₀, nmap_vv hO, hy₀] at h1
      exact hx (by rw [hproj, hv1, hy₀, h1])
    · have h1 := R.one j hj
      rw [← h0, hx₀] at h1; exact realPt_ne_pole _ h1
  refine ⟨j, τ, x₀, y₀, ⟨hj, hτ', htime, hx₀, hO, by rw [nmap_vv hO, hy₀], ?_⟩, by rw [hproj, hv1, hy₀]⟩
  have hdiv : ∀ {x : ℝ}, x / (2*π) ∈ Ioo (-1:ℝ) 0 ↔ x ∈ Ioo (-(2*π)) 0 := fun {x} =>
    ⟨fun h1 => ⟨by have := (lt_div_iff₀ hpi).1 h1.1; linarith, by have := (div_lt_iff₀ hpi).1 h1.2; linarith⟩,
      fun h1 => ⟨by rw [lt_div_iff₀ hpi]; linarith [h1.1], by rw [div_lt_iff₀ hpi]; linarith [h1.2]⟩⟩
  have hdiv' : ∀ {x : ℝ}, x ∈ Ioo 0 (2*π) → x / (2*π) ∈ Ioo (0:ℝ) 1 := fun {x} h1 => ⟨div_pos h1.1 hpi, (div_lt_one hpi).2 h1.2⟩
  have hbd : a.chosen.sign * (Λ (y:ℂ)).im ∈ Ioo (-(2*π)) (2*π) := by
    rcases N64_4Fin.sign_cases a.chosen with hc | hc <;> rw [hc] <;> constructor <;> linarith [f1.1, f1.2]
  rw [hlap]
  have hy0' : a.chosen.sign * y ≠ 0 := mul_ne_zero (by cases a.chosen <;> simp [Side.sign]) hy0
  rcases lt_or_gt_of_ne hy0' with h1 | h1
  · left
    have h2 := hdiv.2 ⟨hbd.1, f4 h1⟩
    refine ⟨?_, by constructor <;> linarith [h2.1, h2.2]⟩
    cases hc : a.chosen <;> rw [hc] at h1 <;> simp only [Side.sign] at h1 ⊢
    · linarith [hpos (by linarith)]
    · linarith [hneg (by linarith)]
  · right
    have h2 := hdiv' ⟨f2 h1, hbd.2⟩
    refine ⟨?_, by constructor <;> linarith [h2.1, h2.2]⟩
    cases hc : a.chosen <;> rw [hc] at h1 <;> simp only [Side.sign, Side.opp] at h1 ⊢
    · linarith [hneg (by linarith)]
    · linarith [hpos (by linarith)]

end IGBlueprint.Lib.N65_1Fin.ArmS
