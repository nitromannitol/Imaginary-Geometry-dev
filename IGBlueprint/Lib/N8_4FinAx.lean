import IGBlueprint.Lib.N8_1FinCv
import IGBlueprint.Lib.N8_1FinIso

/-!
# Node 8.4: the boundary homeomorphism of a stopped piece

`Ax s Z x c A`: the homeomorphism `A` of the line follows the chart `Z` beyond a stopped piece `c` that
lands at `x`: over the opposite side and beyond the landing point the chart returns the real point `A q`,
and in between it returns points of the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Stop Drv loc Emb Trav Walk realPt_mem sign_ne sign_sq sign_opp
  realPt_zero mem_opp)
open IGBlueprint.Lib.N6_4Fin (Al img)

/-- Two increasing pieces are joined by an affine one. -/
theorem glue {f₁ f₂ : ℝ → ℝ} {X : ℝ} (hX : 0 < X) (h1 : StrictMonoOn f₁ (Iic 0)) (h10 : f₁ 0 < 0)
    (s1 : ∀ q ≤ f₁ 0, ∃ r ≤ 0, f₁ r = q) (h2 : StrictMonoOn f₂ (Ici X)) (h20 : f₂ X = 0)
    (s2 : ∀ q, 0 ≤ q → ∃ r, X ≤ r ∧ f₂ r = q) :
    ∃ L : ℝ ≃o ℝ, (∀ r ≤ 0, L r = f₁ r) ∧ ∀ r, X ≤ r → L r = f₂ r := by
  set m : ℝ → ℝ := fun r => f₁ 0 + (-f₁ 0) / X * r with hm
  have hsl : 0 < (-f₁ 0) / X := div_pos (neg_pos.2 h10) hX
  have hmm : StrictMono m := fun a b hab => by
    simp only [hm]
    linarith [mul_lt_mul_of_pos_left hab hsl]
  have hm0 : m 0 = f₁ 0 := by simp [hm]
  have hmX : m X = 0 := by
    simp only [hm]
    rw [div_mul_cancel₀ _ hX.ne']
    ring
  set F : ℝ → ℝ := fun r => if r ≤ 0 then f₁ r else if r ≤ X then m r else f₂ r with hF
  have F1 : ∀ r ≤ 0, F r = f₁ r := fun r hr => by simp only [hF]; rw [ite_eq_left hr]
  have F2 : ∀ r, 0 ≤ r → r ≤ X → F r = m r := fun r hr hr' => by
    rcases hr.eq_or_lt with e | h
    · subst e; rw [F1 0 le_rfl, hm0]
    · simp only [hF]; rw [ite_eq_right (not_le.2 h), ite_eq_left hr']
  have F3 : ∀ r, X ≤ r → F r = f₂ r := fun r hr => by
    rcases hr.eq_or_lt with e | h
    · subst e; rw [F2 X hX.le le_rfl, hmX, h20]
    · simp only [hF]; rw [ite_eq_right (not_le.2 (hX.trans h)), ite_eq_right (not_le.2 h)]
  have hFm : StrictMono F := by
    refine StrictMonoOn.Iic_union_Ici (a := 0) (fun a ha b hb hab => ?_) ?_
    · rw [F1 a ha, F1 b hb]; exact h1 ha hb hab
    · have h3 : Ici (0 : ℝ) = Icc 0 X ∪ Ici X := (Icc_union_Ici_eq_Ici hX.le).symm
      rw [h3]
      refine StrictMonoOn.union (c := X) (fun a ha b hb hab => ?_) (fun a ha b hb hab => ?_)
        (isGreatest_Icc hX.le) isLeast_Ici
      · rw [F2 a ha.1 ha.2, F2 b hb.1 hb.2]; exact hmm hab
      · rw [F3 a ha, F3 b hb]; exact h2 ha hb hab
  have hFs : Function.Surjective F := by
    intro q
    rcases le_or_gt q (f₁ 0) with h | h
    · obtain ⟨r, hr, e⟩ := s1 q h
      exact ⟨r, by rw [F1 r hr, e]⟩
    rcases le_or_gt 0 q with h' | h'
    · obtain ⟨r, hr, e⟩ := s2 q h'
      exact ⟨r, by rw [F3 r hr, e]⟩
    · refine ⟨(q - f₁ 0) / ((-f₁ 0) / X), ?_⟩
      have e : m ((q - f₁ 0) / ((-f₁ 0) / X)) = q := by
        simp only [hm]
        rw [mul_div_cancel₀ _ hsl.ne']
        ring
      rw [F2 _ (div_pos (sub_pos.2 h) hsl).le, e]
      refine hmm.le_iff_le.1 ?_
      rw [e, hmX]
      exact h'.le
  exact ⟨hFm.orderIsoOfSurjective F hFs, F1, F3⟩

/-- The homeomorphism `A` follows the chart `Z` beyond the piece `c` that lands at `x`. -/
structure Ax (s : Side) (Z : SphereMap) (x : ℝ) (c : Curve) (A : ℝ ≃o ℝ) : Prop where
  zero : A 0 = x
  pos : 0 < s.sign * x
  real : ∀ q, 0 ≤ s.sign * q ∨ s.sign * A q ≤ 0 → Z (realPt q) = realPt (A q)
  off : ∀ q, 0 < s.sign * q ∨ s.sign * A q < 0 → realPt (A q) ∉ c.trace
  on : ∀ q, s.sign * q ≤ 0 → 0 ≤ s.sign * A q → Z (realPt q) ∈ c.trace

section

variable {s : Side} {W : ℝ → ℝ} {t : ℝ} {D : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}

theorem ss (s : Side) (r : ℝ) : s.sign * (s.sign * r) = r := by rw [← mul_assoc, sign_sq, one_mul]

theorem os (s : Side) (r : ℝ) : s.opp.sign * (s.sign * r) = -r := by
  rw [sign_opp, neg_mul, ss]

theorem ax_of_stop (h : Stop s W t D Z x c) : ∃ A, Ax s Z x c A := by
  have hX := h.lnd.pos
  have hal : ∀ {z : ℝ}, 0 < s.opp.sign * z → Al W t z := fun {z} hz => by
    rw [sign_opp] at hz
    exact h.opp_alive (by linarith)
  -- the opposite side
  have i1 : ∀ {m m' : ℝ}, 0 ≤ s.opp.sign * m → 0 ≤ s.opp.sign * m' →
      loc s.opp W t m = loc s.opp W t m' → m = m' := fun h1 h2 e =>
    N7_3Fin.realPt_inj ((back_opp h h1).symm.trans (e ▸ back_opp h h2))
  have m1 : ∀ {m z : ℝ}, 0 ≤ s.opp.sign * m → s.opp.sign * m < s.opp.sign * z →
      s.opp.sign * loc s.opp W t m < s.opp.sign * loc s.opp W t z := fun {m z} hm hmz => by
    have hz := hm.trans_lt hmz
    have hne : m ≠ z := by rintro rfl; exact lt_irrefl _ hmz
    have h1 := (h.drv.order hz (hal hz) hne).2 hmz
    rw [← h.drv.loc_self hz (hal hz)] at h1
    exact lt_of_le_of_ne h1 fun e => hne (i1 hm hz.le (mul_left_cancel₀ (sign_ne _) e))
  -- the side of the walk
  have i2 : ∀ {m m' : ℝ}, s.sign * x ≤ s.sign * m → s.sign * x ≤ s.sign * m' →
      loc s W t m = loc s W t m' → m = m' := fun h1 h2 e =>
    N7_3Fin.realPt_inj ((back_side h h1).symm.trans (e ▸ back_side h h2))
  have m2 : ∀ {m z : ℝ}, s.sign * x ≤ s.sign * m → s.sign * m < s.sign * z →
      s.sign * loc s W t m < s.sign * loc s W t z := fun {m z} hm hmz => by
    have hz := hm.trans_lt hmz
    have ha := h.lnd.beyond h.drv hz
    have hne : m ≠ z := by rintro rfl; exact lt_irrefl _ hmz
    have h1 := (h.drv.order (hX.trans hz) ha hne).2 hmz
    rw [← h.drv.loc_self (hX.trans hz) ha] at h1
    exact lt_of_le_of_ne h1 fun e => hne (i2 hm hz.le (mul_left_cancel₀ (sign_ne _) e))
  set f₁ : ℝ → ℝ := fun r => s.sign * loc s.opp W t (s.sign * r) with hf1
  set f₂ : ℝ → ℝ := fun r => s.sign * loc s W t (s.sign * r) with hf2
  have b1 : ∀ r ≤ 0, Z (realPt (s.sign * f₁ r)) = realPt (s.sign * r) := fun r hr => by
    rw [hf1, ss]
    exact back_opp h (by rw [os]; linarith)
  have b2 : ∀ r, s.sign * x ≤ r → Z (realPt (s.sign * f₂ r)) = realPt (s.sign * r) := fun r hr => by
    rw [hf2, ss]
    exact back_side h (by rw [ss]; exact hr)
  have h20 : f₂ (s.sign * x) = 0 := by
    simp only [hf2, ss]
    rw [(h.lnd.iff x).2 le_rfl, mul_zero]
  have h10 : f₁ 0 < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) fun e => ?_
    · obtain ⟨z, h1, -, -, h4⟩ := h.side_val (y := s.sign * f₁ 0) (by rw [ss]; exact hn)
      rw [b1 0 le_rfl, mul_zero] at h4
      rw [← N7_3Fin.realPt_inj h4, mul_zero] at h1
      linarith
    · have := opp_ne h (m := 0) (by simp)
      simp only [hf1, mul_zero] at e
      exact this ((mul_eq_zero.1 e).resolve_left (sign_ne _))
  obtain ⟨L, L1, L2⟩ := glue hX (f₁ := f₁) (f₂ := f₂) (fun a ha b hb hab => by
      have := m1 (m := s.sign * b) (z := s.sign * a) (by rw [os]; linarith [mem_Iic.1 hb])
        (by rw [os, os]; linarith)
      rw [sign_opp, neg_mul, neg_mul] at this
      simp only [hf1]
      linarith) h10 (fun q hq => by
      rcases hq.eq_or_lt with e | hq
      · exact ⟨0, le_rfl, e.symm⟩
      · obtain ⟨z, h1, h2, h3⟩ := h.drv.surj (s := s.opp) (m := 0) (y := s.sign * q) (by simp) (by
          rw [os, sign_opp]
          simp only [hf1, mul_zero] at hq
          linarith)
        rw [mul_zero] at h1
        refine ⟨s.sign * z, by rw [sign_opp] at h1; linarith, ?_⟩
        simp only [hf1, ss]
        rw [h.drv.loc_self h1 h2, h3, ss]) (fun a ha b hb hab => by
      have := m2 (m := s.sign * a) (z := s.sign * b) (by rw [ss]; exact ha) (by rw [ss, ss]; exact hab)
      exact this) h20 fun q hq => by
      rcases hq.eq_or_lt with e | hq
      · exact ⟨s.sign * x, le_rfl, by rw [h20, e]⟩
      · obtain ⟨z, h1, h2, h3, -⟩ := h.side_val (y := s.sign * q) (by rw [ss]; exact hq)
        refine ⟨s.sign * z, h1.le, ?_⟩
        simp only [hf2, ss]
        rw [h.drv.loc_self (hX.trans h1) h2, h3, ss]
  -- the homeomorphism
  let A : ℝ ≃o ℝ :=
    { toFun := fun q => s.sign * L.symm (s.sign * q)
      invFun := fun r => s.sign * L (s.sign * r)
      left_inv := fun q => by simp only [ss, L.apply_symm_apply]
      right_inv := fun q => by simp only [ss, L.symm_apply_apply]
      map_rel_iff' := by
        intro a b
        show s.sign * L.symm (s.sign * a) ≤ s.sign * L.symm (s.sign * b) ↔ a ≤ b
        rw [sign_mv]
        cases s <;> simp [Side.sign] }
  have hA : ∀ q, A q = s.sign * L.symm (s.sign * q) := fun q => rfl
  have hsA : ∀ q, s.sign * A q = L.symm (s.sign * q) := fun q => by rw [hA, ss]
  have hLA : ∀ q, q = s.sign * L (s.sign * A q) := fun q => by rw [hsA, L.apply_symm_apply, ss]
  have hge : ∀ q, 0 ≤ s.sign * q ↔ s.sign * x ≤ s.sign * A q := fun q => by
    rw [hsA, L.le_symm_apply, L2 _ le_rfl, h20]
  have hle : ∀ q, s.sign * A q ≤ 0 → Z (realPt q) = realPt (A q) := fun q hq => by
    conv_lhs => rw [hLA q, L1 _ hq, b1 _ hq, ss]
  have hge' : ∀ q, 0 ≤ s.sign * q → Z (realPt q) = realPt (A q) := fun q hq => by
    have := (hge q).1 hq
    conv_lhs => rw [hLA q, L2 _ this, b2 _ this, ss]
  have h0 : A 0 = x := by
    have := hge' 0 (by simp)
    rw [realPt_zero, h.zero] at this
    exact (N7_3Fin.realPt_inj this).symm
  refine ⟨A, h0, hX, fun q hq => hq.elim (hge' q) (hle q), fun q hq hm => ?_, fun q hq hq' => ?_⟩
  · rcases hq with hq | hq
    · refine absurd (h.real_le hm) (not_le.2 ?_)
      have h1 := (hge q).1 hq.le
      refine lt_of_le_of_ne h1 fun e => ?_
      have h2 : A q = A 0 := by rw [h0]; exact (mul_left_cancel₀ (sign_ne s) e).symm
      rw [A.injective h2] at hq
      simp at hq
    · exact disjoint_left.1 h.walk.off hm (mem_opp.2 hq)
  · have h1 : Z (realPt q) ∈ s.opp.physicalRay ∪ c.trace := by
      rw [← h.trav.left]
      exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine h1.resolve_left fun h2 => ?_
    obtain ⟨z, hz, e⟩ := h2
    have hz' : 0 < s.opp.sign * z := hz
    have h3 := back_opp h hz'.le
    have h4 := N7_3Fin.realPt_inj (h.emb.inj (realPt_mem _) (realPt_mem _) (h3.trans e))
    have h5 : s.sign * q = f₁ (s.sign * z) := by rw [← h4]; simp only [hf1, ss]
    have hz2 : s.sign * z < 0 := by rw [sign_opp] at hz'; linarith
    rw [hsA, h5, ← L1 _ hz2.le, L.symm_apply_apply] at hq'
    linarith

theorem Ax.scaled {A : ℝ ≃o ℝ} (h : Ax s Z x c A) {d : ℝ} (hd : 0 < d) :
    Ax s (dilation d ∘ Z ∘ dilation d⁻¹) (d * x) (c.map (dilation d))
      (((OrderIso.mulLeft₀ d hd).symm.trans A).trans (OrderIso.mulLeft₀ d hd)) := by
  set A' := ((OrderIso.mulLeft₀ d hd).symm.trans A).trans (OrderIso.mulLeft₀ d hd) with hA'
  have e : ∀ q, A' q = d * A (d⁻¹ * q) := fun q => rfl
  have hdr : ∀ {d : ℝ} (r : ℝ), dilation d (realPt r) = realPt (d * r) := fun {d} r => by
    rw [N17_2Chart.dilation_eq]
    show pt _ = pt _
    congr 1
    push_cast
    ring
  have hi : 0 < d⁻¹ := inv_pos.2 hd
  have hp : ∀ r, 0 < s.sign * (d⁻¹ * r) ↔ 0 < s.sign * r := fun r => by
    rw [mul_left_comm]; exact mul_pos_iff_of_pos_left hi
  have hn : ∀ r, 0 ≤ s.sign * (d⁻¹ * r) ↔ 0 ≤ s.sign * r := fun r => by
    rw [mul_left_comm]; exact mul_nonneg_iff_of_pos_left hi
  have hn' : ∀ q, 0 ≤ s.sign * A' q ↔ 0 ≤ s.sign * A (d⁻¹ * q) := fun q => by
    rw [e, mul_left_comm]; exact mul_nonneg_iff_of_pos_left hd
  have hp' : ∀ q, 0 < s.sign * A' q ↔ 0 < s.sign * A (d⁻¹ * q) := fun q => by
    rw [e, mul_left_comm]; exact mul_pos_iff_of_pos_left hd
  have htr : (c.map (dilation d)).trace = dilation d '' c.trace :=
    N7_1C.trace_map _ (N61_1.continuous_dilation hd.ne')
  have hinj : ∀ {p q : Sph}, dilation d p = dilation d q → p = q := fun {p q} h => by
    have := congrArg (dilation d⁻¹) h
    have hc : ∀ p : Sph, dilation d⁻¹ (dilation d p) = p := fun p => by
      rw [N17_2Chart.dilation_eq, N17_2Chart.dilation_eq]
      induction p using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show pt (((d⁻¹ : ℝ) : ℂ) * ((d : ℂ) * z + ((0 : ℝ) : ℂ)) + ((0 : ℝ) : ℂ)) = pt z
        congr 1
        push_cast
        have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        field_simp
        simp
    rwa [hc, hc] at this
  refine ⟨?_, ?_, fun q hq => ?_, fun q hq hm => ?_, fun q hq hq' => ?_⟩
  · rw [e, mul_zero, h.zero]
  · rw [mul_left_comm]; exact mul_pos hd h.pos
  · show dilation d (Z (dilation d⁻¹ (realPt q))) = _
    rw [hdr, h.real _ (hq.imp (hn q).2 fun h1 => not_lt.1 fun h2 => absurd ((hp' q).2 h2)
      (not_lt.2 h1)), hdr, ← e]
  · rw [htr, e, ← hdr] at hm
    obtain ⟨p, hp1, hp2⟩ := hm
    rw [hinj hp2] at hp1
    exact h.off _ (hq.imp (hp q).2 fun h1 => not_le.1 fun h2 => absurd ((hn' q).2 h2)
      (not_le.2 h1)) hp1
  · rw [htr]
    refine ⟨Z (dilation d⁻¹ (realPt q)), ?_, rfl⟩
    rw [hdr]
    exact h.on _ (not_lt.1 fun h1 => absurd ((hp q).1 h1) (not_lt.2 hq)) ((hn' q).1 hq')

end

end IGBlueprint.Lib.N8_4Fin
