import MoT.S28K1D

/-!
# Piece 28.K1, proof, part 5: two charts of one piece

`chart_eq`: the chart of a piece between the walls is the chart of its lens after a dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin

variable {a c : Passage} {F : SphereMap} {L : ℂ → ℂ} {l : Lens} {τ σ : ℝ → ℝ} {V : Region}

/-- A quadratic polynomial which is nonnegative on the right and nonpositive on the left is linear. -/
theorem quad_sign {A B C : ℝ} (h : ∀ t > 0, 0 ≤ A * t ^ 2 + B * t + C) (h' : ∀ t > 0, A * t ^ 2 - B * t + C ≤ 0) :
    A = 0 ∧ C = 0 ∧ 0 ≤ B := by
  have key : ∀ X Y Z : ℝ, (∀ t > 0, 0 ≤ X * t ^ 2 + Y * t + Z) → 0 ≤ Z := fun X Y Z hX => by
    have h1 : Tendsto (fun t : ℝ => X * t ^ 2 + Y * t + Z) (𝓝[>] 0) (𝓝 Z) := by
      have : Tendsto (fun t : ℝ => X * t ^ 2 + Y * t + Z) (𝓝 0) (𝓝 (X * 0 ^ 2 + Y * 0 + Z)) :=
        (by fun_prop : Continuous fun t : ℝ => X * t ^ 2 + Y * t + Z).tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with t ht using hX t ht)
  have inv : ∀ X Y Z : ℝ, (∀ t > 0, 0 ≤ X * t ^ 2 + Y * t + Z) → ∀ t > 0, 0 ≤ Z * t ^ 2 + Y * t + X := fun X Y Z hX t ht => by
    have h1 := mul_nonneg (hX t⁻¹ (inv_pos.2 ht)) (sq_nonneg t)
    have h2 : (X * t⁻¹ ^ 2 + Y * t⁻¹ + Z) * t ^ 2 = Z * t ^ 2 + Y * t + X := by field_simp; ring
    rwa [h2] at h1
  have hn : ∀ t > 0, 0 ≤ (-A) * t ^ 2 + B * t + (-C) := fun t ht => by have := h' t ht; linarith
  have c1 := key _ _ _ h
  have c2 := key _ _ _ hn
  have a1 := key _ _ _ (inv _ _ _ h)
  have a2 := key _ _ _ (inv _ _ _ hn)
  have hA : A = 0 := by linarith
  have hC : C = 0 := by linarith
  refine ⟨hA, hC, ?_⟩
  have := h 1 one_pos
  rw [hA, hC] at this; linarith

theorem mobius_dil {a b c d : ℝ} (hdet : 0 < a * d - b * c) (h : ∀ x : ℝ, x ≠ 0 → 0 ≤ x * ((a * x + b) * (c * x + d))) :
    b = 0 ∧ c = 0 ∧ 0 < a / d := by
  obtain ⟨h1, h2, h3⟩ := quad_sign (A := a * c) (B := a * d + b * c) (C := b * d)
    (fun t ht => by
      have := h t ht.ne'
      have h4 := nonneg_of_mul_nonneg_right this ht
      linarith [h4, show (a * t + b) * (c * t + d) = a * c * t ^ 2 + (a * d + b * c) * t + b * d by ring])
    (fun t ht => by
      have h4 := h (-t) (neg_ne_zero.2 ht.ne')
      have h5 : 0 ≤ t * -((a * -t + b) * (c * -t + d)) := by linarith
      have h6 := nonneg_of_mul_nonneg_right h5 ht
      linarith [h6, show (a * -t + b) * (c * -t + d) = a * c * t ^ 2 - (a * d + b * c) * t + b * d by ring])
  have ha : a ≠ 0 := by rintro rfl; linarith
  have hc : c = 0 := (mul_eq_zero.1 h1).resolve_left ha
  subst hc
  have hd : 0 < a * d := by linarith
  have hd0 : d ≠ 0 := by rintro rfl; linarith
  refine ⟨(mul_eq_zero.1 h2).resolve_right hd0, rfl, ?_⟩
  have : a / d = a * d / (d * d) := by field_simp
  rw [this]; exact div_pos hd (mul_self_pos.2 hd0)

/-- **Two lifted charts of one component differ by a dilation.** -/
theorem chart_eq (hS : Sec a c) (hi : l.incident a c) (hF : BijOn F half V) (hV : V = proj '' points l.dom) (hL : LiftC F (points l.dom) L)
    {w w' : ℝ → ℝ} (hwc : ContinuousOn w (Ioi 0)) (hwm : StrictMonoOn w (Ioi 0)) (hwc' : ContinuousOn w' (Ioi 0))
    (hwm' : StrictMonoOn w' (Ioi 0)) (h : ∀ x > 0, L ((-1 * x : ℝ) : ℂ) = c.pos (w x)) (h' : ∀ x > 0, L ((1 * x : ℝ) : ℂ) = a.pos (w' x)) :
    ∃ r > 0, ∀ z ∈ closure H \ {0}, L z = l.liftMap ((r : ℝ) * z) := by
  obtain ⟨hl, τ, σ, W⟩ := exists_walls hS.str.la hS.str.lc hi.1 hi.2.2
  have hli : InjOn l.liftMap H := hl.inj.mono fun z hz => H_sub hz
  set M : ℂ → ℂ := fun z => (QuantumZipper.CA.univalentOPH isOpen_H hl.diff hli).symm (L z) with hMd
  have himg : ∀ z ∈ H, L z ∈ l.liftMap '' H := fun z hz => hl.surj (hL.maps hz)
  have hM : ∀ z ∈ H, M z ∈ H ∧ l.liftMap (M z) = L z := fun z hz =>
    ⟨(QuantumZipper.CA.univalentOPH isOpen_H hl.diff hli).map_target (himg z hz),
      QuantumZipper.CA.univalentOPH_apply_symm_apply isOpen_H hl.diff hli (himg z hz)⟩
  have hMdiff : DifferentiableOn ℂ M H :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_H hl.diff hli).comp hL.diff himg
  have hgi := (N40_4Fin.gap_injOn hS.str.la hS.str.h1 hS.str.h2).mono (inc_sub hi)
  have hMb : BijOn M H H := by
    refine ⟨fun z hz => (hM z hz).1, fun z hz z' hz' e => hL.inj hz hz' ?_, fun u hu => ?_⟩
    · rw [← (hM z hz).2, ← (hM z' hz').2, e]
    · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hF.surjOn (hV ▸ mem_image_of_mem proj (hl.maps hu) : proj (l.liftMap u) ∈ V)
      refine ⟨z, hz, hli (hM z hz).1 hu ?_⟩
      rw [(hM z hz).2]
      exact hgi (hL.maps hz) (hl.maps hu) (OnePoint.coe_injective ((hL.eq z (H_sub hz)).symm.trans e))
  obtain ⟨p, q, r, s, hdet, hE⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hMdiff hMb
  -- the values at real points
  have hreal : ∀ x : ℝ, x ≠ 0 → r * x + s ≠ 0 → p * x + q ≠ 0 → L x = l.liftMap (((p * x + q) / (r * x + s) : ℝ) : ℂ) := fun x hx h1 h2 => by
    have hx' : (x : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH _, by simpa using hx⟩
    have hy' : (((p * x + q) / (r * x + s) : ℝ) : ℂ) ∈ closure H \ {0} :=
      ⟨ofReal_clH _, fun h => div_ne_zero h2 h1 (Complex.ofReal_eq_zero.1 (mem_singleton_iff.1 h))⟩
    have hne : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx'.1
    have e1 : Tendsto L (𝓝[H] (x : ℂ)) (𝓝 (L x)) := (hL.cont _ hx').mono_left (nhdsWithin_mono _ fun z hz => H_sub hz)
    have e2 : Tendsto M (𝓝[H] (x : ℂ)) (𝓝 (((p * x + q) / (r * x + s) : ℝ) : ℂ)) := by
      have e3 : ContinuousAt (fun z : ℂ => ((p : ℂ) * z + q) / (r * z + s)) (x : ℂ) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by exact_mod_cast h1)
      have e4 := e3.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      push_cast
      refine e4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hE hz).symm
    have e3 : Tendsto (fun z => l.liftMap (M z)) (𝓝[H] (x : ℂ)) (𝓝 (l.liftMap (((p * x + q) / (r * x + s) : ℝ) : ℂ))) := by
      refine (hl.cont _ hy').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨e2, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz using H_sub (hM z hz).1
    refine tendsto_nhds_unique e1 (e3.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hM z hz).2
  -- no point is carried to the other ray
  have hsign : ∀ x : ℝ, x ≠ 0 → 0 ≤ x * ((p * x + q) * (r * x + s)) := fun x hx => by
    by_contra hneg
    push Not at hneg
    have hopen : IsOpen {t : ℝ | t * ((p * t + q) * (r * t + s)) < 0 ∧ 0 < x * t} :=
      (isOpen_lt (f := fun t : ℝ => t * ((p * t + q) * (r * t + s))) (g := fun _ => 0) (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (f := fun _ : ℝ => 0) (g := fun t => x * t) (by fun_prop) (by fun_prop))
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hopen x ⟨hneg, mul_self_pos.2 hx⟩
    have hv : ∀ t ∈ Ioo (x - ε) (x + ε), 0 < x * t ∧ t * ((p * t + q) / (r * t + s)) < 0 ∧
        L t = l.liftMap (((p * t + q) / (r * t + s) : ℝ) : ℂ) := fun t ht => by
      obtain ⟨g1, g2⟩ := hB (by rw [Real.ball_eq_Ioo]; exact ht : t ∈ ball x ε)
      have g1' : t * ((p * t + q) * (r * t + s)) < 0 := g1
      have n1 : r * t + s ≠ 0 := fun h => by rw [h] at g1'; simp at g1'
      have n2 : p * t + q ≠ 0 := fun h => by rw [h] at g1'; simp at g1'
      have n3 : t ≠ 0 := fun h => by rw [h] at g1'; simp at g1'
      refine ⟨g2, ?_, hreal t n3 n1 n2⟩
      have : t * ((p * t + q) / (r * t + s)) = t * ((p * t + q) * (r * t + s)) / ((r * t + s) * (r * t + s)) := by field_simp
      rw [this]; exact div_neg_of_neg_of_pos g1' (mul_self_pos.2 n1)
    rcases lt_or_gt_of_ne hx with hx0 | hx0
    · have hmap : MapsTo (fun t : ℝ => -1 * t) (Ioo (-x - ε) (-x + ε)) (Ioo (x - ε) (x + ε)) := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hpos : ∀ t ∈ Ioo (-x - ε) (-x + ε), 0 < t := fun t ht => by
        have := (hv _ (hmap ht)).1; nlinarith
      obtain ⟨u, v, huv, hs⟩ := arc_of_clock (f := c.pos) (S := range a.pos) (α := w) (u := -x - ε) (v := -x + ε) (by linarith)
        (hwc.mono hpos) (hwm.injOn.mono hpos) fun t ht => by
          obtain ⟨-, g2, g3⟩ := hv _ (hmap ht)
          have ht0 := hpos t ht
          rw [← h t ht0, g3, W.right _ (by nlinarith)]; exact ⟨_, rfl⟩
      exact hS.str.nc u v huv hs
    · have hpos : ∀ t ∈ Ioo (x - ε) (x + ε), 0 < t := fun t ht => by
        have := (hv _ ht).1; exact (mul_pos_iff_of_pos_left hx0).1 this
      obtain ⟨u, v, huv, hs⟩ := arc_of_clock (f := a.pos) (S := range c.pos) (α := w') (u := x - ε) (v := x + ε) (by linarith)
        (hwc'.mono hpos) (hwm'.injOn.mono hpos) fun t ht => by
          obtain ⟨-, g2, g3⟩ := hv _ ht
          have ht0 := hpos t ht
          have e1 : L ((1 * t : ℝ) : ℂ) = L t := by rw [one_mul]
          have g4 : (p * t + q) / (r * t + s) < 0 := by by_contra hh; push Not at hh; nlinarith
          rw [← h' t ht0, e1, g3, W.left _ g4]; exact ⟨_, rfl⟩
      exact hS.str.na u v huv hs
  obtain ⟨rfl, rfl, hr⟩ := mobius_dil hdet hsign
  have hdil : ∀ z ∈ H, L z = l.liftMap (((p / s : ℝ) : ℂ) * z) := fun z hz => by
    have e := hE hz
    rw [← (hM z hz).2, e]
    congr 1
    show ((p : ℂ) * z + (0:ℝ)) / ((0:ℝ) * z + s) = _
    push_cast; rw [zero_mul, zero_add, add_zero]; ring
  refine ⟨p / s, hr, fun z hz => ?_⟩
  have hne : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz.1
  have hmem : ∀ z ∈ closure H \ {0}, ((p / s : ℝ) : ℂ) * z ∈ closure H \ {0} := fun z hz =>
    ⟨mem_clH.2 (by rw [Complex.im_ofReal_mul]; exact mul_nonneg hr.le (mem_clH.1 hz.1)), fun h =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hz.2 (mem_singleton_iff.1 h)⟩
  have e1 : Tendsto L (𝓝[H] z) (𝓝 (L z)) := (hL.cont _ hz).mono_left (nhdsWithin_mono _ fun z hz => H_sub hz)
  have e2 : Tendsto (fun z => l.liftMap (((p / s : ℝ) : ℂ) * z)) (𝓝[H] z) (𝓝 (l.liftMap (((p / s : ℝ) : ℂ) * z))) := by
    have : ContinuousOn (fun z => l.liftMap (((p / s : ℝ) : ℂ) * z)) (closure H \ {0}) :=
      hl.cont.comp (by fun_prop) hmem
    exact (this z hz).mono_left (nhdsWithin_mono _ fun z hz => H_sub hz)
  refine tendsto_nhds_unique e1 (e2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using (hdil z hz).symm

end MoT.S28K1
