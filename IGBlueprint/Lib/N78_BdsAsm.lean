import IGBlueprint.Lib.N78_BdsDefs

/-!
# 78.1, `boundary_steps`: from the two sides of each angle to finitely many steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3

variable {p : PairParameters} {e : Exp} {m : Curve × Curve}

/-- Both lines meet the pole at time 1 only, and miss 0. -/
structure Off (m : Curve × Curve) : Prop where
  pole : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, (Datum.lineOf m j).run t ≠ IGBlueprint.pole
  zero : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, (Datum.lineOf m j).run t ≠ pt 0

theorem eq_of_value {a b : Sph} (ha : a ≠ pole) (hb : b ≠ pole) (h : value a = value b) : a = b := by
  induction a using OnePoint.rec with
  | infty => exact absurd rfl ha
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact absurd rfl hb
    | coe b => exact congrArg _ h

theorem fullTurn_ne : ((fullTurn : ℝ) : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (by unfold fullTurn; positivity)) Complex.I_ne_zero

theorem mem_logDom {y : ℝ} (h : Datum.edge e m y ≠ pole) : (y : ℂ) * Complex.I ∈ Datum.logDom e m :=
  ⟨by simp, h⟩

theorem exp_edgeLog (hL : Logs e m) {y : ℝ} (h : Datum.edge e m y ≠ pole) :
    Complex.exp (Datum.edgeLog e m y) = value (Datum.edge e m y) := hL.1.2.1 _ (mem_logDom h)

theorem cont_edgeLog (hL : Logs e m) {S : Set ℝ} (h : ∀ y ∈ S, Datum.edge e m y ≠ pole) :
    ContinuousOn (Datum.edgeLog e m) S :=
  hL.1.1.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn fun y hy => mem_logDom (h y hy)

/-- The integer of a continuous function with values in the multiples of a full turn. -/
theorem const_turn {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℂ} (hf : ContinuousOn f S)
    (h : ∀ y ∈ S, ∃ k : ℤ, f y = (k : ℂ) * (fullTurn : ℂ) * Complex.I) :
    ∃ k : ℤ, ∀ y ∈ S, f y = (k : ℂ) * (fullTurn : ℂ) * Complex.I := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨k, hk⟩ := h a ha
  have hT := fullTurn_ne
  set g : ℝ → ℝ := fun y => (f y / ((fullTurn : ℂ) * Complex.I)).re with hg
  have hgc : ContinuousOn g S := Complex.continuous_re.comp_continuousOn (hf.div_const _)
  have hgv : ∀ y ∈ S, ∀ n : ℤ, f y = (n : ℂ) * (fullTurn : ℂ) * Complex.I → g y = n := by
    intro y _ n hn
    simp only [hg, hn, mul_assoc]
    rw [mul_div_assoc, div_self hT, mul_one, Complex.intCast_re]
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := h y hy
  have hZ : MapsTo g S (range ((↑) : ℤ → ℝ)) := fun z hz => by
    obtain ⟨i, hi⟩ := h z hz
    exact ⟨i, (hgv z hz i hi).symm⟩
  have hd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    (Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range).2 inferInstance
  have h1 : g y = g a := (hd _ hZ.image_subset (hS.image g hgc)) (mem_image_of_mem _ hy) (mem_image_of_mem _ ha)
  rw [hgv y hy n hn, hgv a ha k hk] at h1
  rw [hn, Int.cast_injective h1]

/-- A reading gives one height. -/
theorem height_of_reads (ho : Off m) (hL : Logs e m) {S : Set ℝ} (hS : IsOpen S) (hSc : IsPreconnected S)
    (h : Reads e m S) : ∃ v, ∀ y ∈ S, Datum.HeightAt p e m y v := by
  obtain ⟨j, τ, hτ, hd, hr⟩ := h
  have hne : ∀ y ∈ S, Datum.edge e m y ≠ pole := fun y hy => (hr y hy).2 ▸ ho.pole j _ (hr y hy).1
  have hc : ContinuousOn (fun y => Datum.edgeLog e m y - Datum.lineLift e m j (τ y)) S :=
    (cont_edgeLog hL hne).sub ((hL.2 j).1.comp hτ fun y hy => (hr y hy).1)
  obtain ⟨k, hk⟩ := const_turn hSc hc fun y hy => by
    have h1 : Complex.exp (Datum.edgeLog e m y) = Complex.exp (Datum.lineLift e m j (τ y)) := by
      rw [exp_edgeLog hL (hne y hy), (hL.2 j).2.1 _ (hr y hy).1, (hr y hy).2]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    rw [hn]; unfold fullTurn; push_cast; ring
  have hk' : ∀ y ∈ S, Datum.edgeLog e m y =
      Datum.lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I := fun y hy => by
    rw [← hk y hy]; ring
  have hb : ∀ y ∈ S, ∃ ε > 0, Ioo (y - ε) (y + ε) ⊆ S := fun y hy => by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hS y hy
    exact ⟨ε, hε, by rwa [Real.ball_eq_Ioo] at h⟩
  rcases hd with hd | hd
  · refine ⟨Datum.leftValue p - Datum.colour p j - (k : ℝ) * p.r, fun y hy => ?_⟩
    obtain ⟨ε, hε, h⟩ := hb y hy
    exact ⟨j, k, ε, hε, τ, fun z hz => ⟨(hr z (h hz)).1, hk' z (h hz)⟩, Or.inl ⟨hd.mono h, rfl⟩⟩
  · refine ⟨Datum.rightValue p - Datum.colour p j - (k : ℝ) * p.r, fun y hy => ?_⟩
    obtain ⟨ε, hε, h⟩ := hb y hy
    exact ⟨j, k, ε, hε, τ, fun z hz => ⟨(hr z (h hz)).1, hk' z (h hz)⟩, Or.inr ⟨hd.mono h, rfl⟩⟩

/-- Good angles are dense where a line is read. -/
theorem good_angle (hO : Once m) {j : Bool} {τ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hτ : ContinuousOn τ (Icc a b))
    (hi : InjOn τ (Icc a b)) (hr : ∀ y ∈ Icc a b, τ y ∈ Ico (0 : ℝ) 1) :
    ∃ y ∈ Icc a b, (Datum.lineOf m j).times ((Datum.lineOf m j).run (τ y)) = {τ y} ∧
      (Datum.lineOf m j).run (τ y) ∉ (Datum.lineOf m (!j)).trace := by
  have hA : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hB : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hne : τ a ≠ τ b := fun h => hab.ne (hi hA hB h)
  have hlt : min (τ a) (τ b) < max (τ a) (τ b) := min_lt_max.2 hne
  obtain ⟨t, ht, h1, h2⟩ := hO j _ _ (le_min (hr a hA).1 (hr b hB).1) hlt (max_le (hr a hA).2.le (hr b hB).2.le)
  obtain ⟨y, hy, rfl⟩ : t ∈ τ '' uIcc a b := intermediate_value_uIcc (by rwa [uIcc_of_le hab.le]) (Ioo_subset_Icc_self ht)
  rw [uIcc_of_le hab.le] at hy
  exact ⟨y, hy, h1, h2⟩

/-- **The height is unique** where a line is read. -/
theorem height_unique (ho : Off m) (hL : Logs e m) (hO : Once m) {S : Set ℝ} (hS : IsOpen S) (h : Reads e m S) {y v w : ℝ}
    (hy : y ∈ S) (hv : Datum.HeightAt p e m y v) (hw : Datum.HeightAt p e m y w) : v = w := by
  obtain ⟨j, τ, hτ, hd, hr⟩ := h
  have hne : ∀ y ∈ S, Datum.edge e m y ≠ pole := fun y hy => (hr y hy).2 ▸ ho.pole j _ (hr y hy).1
  have hi : InjOn τ S := hd.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hrun : ∀ (i : Bool) (k : ℤ) (z s : ℝ), z ∈ S → s ∈ Ico (0 : ℝ) 1 →
      Datum.edgeLog e m z = Datum.lineLift e m i s + (k : ℂ) * (fullTurn : ℂ) * Complex.I →
      (Datum.lineOf m i).run s = Datum.edge e m z := by
    intro i k z s hz hs he
    refine eq_of_value (ho.pole i s hs) (hne z hz) ?_
    rw [← exp_edgeLog hL (hne z hz), he, ← (hL.2 i).2.1 s hs, Complex.exp_add,
      show (k : ℂ) * (fullTurn : ℂ) * Complex.I = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        unfold fullTurn; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- at a good angle everything is read off
  have hgood : ∀ (i : Bool) (s z : ℝ), z ∈ S → s ∈ Ico (0 : ℝ) 1 → (Datum.lineOf m i).run s = Datum.edge e m z →
      (Datum.lineOf m j).times ((Datum.lineOf m j).run (τ z)) = {τ z} →
      (Datum.lineOf m j).run (τ z) ∉ (Datum.lineOf m (!j)).trace → i = j ∧ s = τ z := by
    intro i s z hz hs he h1 h2
    rw [← (hr z hz).2] at he
    by_cases hij : i = j
    · subst hij
      have : s ∈ (Datum.lineOf m i).times ((Datum.lineOf m i).run (τ z)) := ⟨⟨hs.1, hs.2.le⟩, he⟩
      rw [h1] at this
      exact ⟨rfl, this⟩
    · have : i = !j := by cases i <;> cases j <;> simp_all
      subst this
      exact absurd ⟨s, ⟨hs.1, hs.2.le⟩, he⟩ h2
  -- every representation of a height is the one of the reading
  have key : ∀ u, Datum.HeightAt p e m y u → ∃ δ > 0, ∀ a b, y - δ < a → a < b → b < y + δ → ∃ z ∈ Icc a b, z ∈ S ∧
      ∃ k : ℤ, Datum.edgeLog e m z = Datum.lineLift e m j (τ z) + (k : ℂ) * (fullTurn : ℂ) * Complex.I ∧
        (StrictMonoOn τ S ∧ u = Datum.leftValue p - Datum.colour p j - (k : ℝ) * p.r ∨
          StrictAntiOn τ S ∧ u = Datum.rightValue p - Datum.colour p j - (k : ℝ) * p.r) := by
    rintro u ⟨i, k, ε, hε, σ, hσ, hdir⟩
    obtain ⟨ε', hε', hsub⟩ := Metric.isOpen_iff.1 hS y hy
    rw [Real.ball_eq_Ioo] at hsub
    refine ⟨min ε ε', lt_min hε hε', fun a b ha hab hb => ?_⟩
    have h1 : min ε ε' ≤ ε := min_le_left _ _
    have h2 : min ε ε' ≤ ε' := min_le_right _ _
    have hin : ∀ z ∈ Icc a b, z ∈ Ioo (y - ε) (y + ε) ∧ z ∈ S := fun z hz =>
      ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
    have get : ∀ a' b', a ≤ a' → a' < b' → b' ≤ b → ∃ z ∈ Icc a' b', i = j ∧ σ z = τ z := by
      intro a' b' h1' h2' h3'
      have hs' : Icc a' b' ⊆ Icc a b := Icc_subset_Icc h1' h3'
      obtain ⟨z, hz, g1, g2⟩ := good_angle hO (j := j) h2' (hτ.mono fun z hz => (hin z (hs' hz)).2)
        (hi.mono fun z hz => (hin z (hs' hz)).2) fun z hz => (hr z (hin z (hs' hz)).2).1
      obtain ⟨q1, q2⟩ := hin z (hs' hz)
      exact ⟨z, hz, hgood i (σ z) z q2 (hσ z q1).1 (hrun i k z _ q2 (hσ z q1).1 (hσ z q1).2) g1 g2⟩
    set c := (2 * a + b) / 3 with hc
    set d := (a + 2 * b) / 3 with hd'
    obtain ⟨z, hz, hij, e1⟩ := get a c le_rfl (by rw [hc]; linarith) (by rw [hc]; linarith)
    obtain ⟨z', hz', -, e2⟩ := get d b (by rw [hd']; linarith) (by rw [hd']; linarith) le_rfl
    have hzz : z < z' := lt_of_le_of_lt hz.2 (lt_of_lt_of_le (by rw [hc, hd']; linarith) hz'.1)
    have m1 : z ∈ Icc a b := ⟨hz.1, hz.2.trans (by rw [hc]; linarith)⟩
    have m2 : z' ∈ Icc a b := ⟨le_trans (by rw [hd']; linarith) hz'.1, hz'.2⟩
    subst hij
    refine ⟨z, m1, (hin z m1).2, k, ?_, ?_⟩
    · rw [← e1]; exact (hσ z (hin z m1).1).2
    · rcases hdir with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have q1 := q (hin z m1).1 (hin z' m2).1 hzz
        rw [e1, e2] at q1
        exact Or.inl ⟨hd.resolve_right fun q' => absurd (q' (hin z m1).2 (hin z' m2).2 hzz) q1.not_gt, rfl⟩
      · have q1 := q (hin z m1).1 (hin z' m2).1 hzz
        rw [e1, e2] at q1
        exact Or.inr ⟨hd.resolve_left fun q' => absurd (q' (hin z m1).2 (hin z' m2).2 hzz) q1.not_gt, rfl⟩
  -- the integer does not depend on the angle
  have hone : ∀ z z' : ℝ, z ∈ S → z' ∈ S → uIcc z z' ⊆ S → ∀ k k' : ℤ,
      Datum.edgeLog e m z = Datum.lineLift e m j (τ z) + (k : ℂ) * (fullTurn : ℂ) * Complex.I →
      Datum.edgeLog e m z' = Datum.lineLift e m j (τ z') + (k' : ℂ) * (fullTurn : ℂ) * Complex.I → k = k' := by
    intro z z' hz hz' hu k k' h1 h2
    have hc : ContinuousOn (fun y => Datum.edgeLog e m y - Datum.lineLift e m j (τ y)) (uIcc z z') :=
      (cont_edgeLog hL fun y hy => hne y (hu hy)).sub ((hL.2 j).1.comp (hτ.mono hu) fun y hy => (hr y (hu hy)).1)
    obtain ⟨n, hn⟩ := const_turn isPreconnected_uIcc hc fun y hy => by
      have h1 : Complex.exp (Datum.edgeLog e m y) = Complex.exp (Datum.lineLift e m j (τ y)) := by
        rw [exp_edgeLog hL (hne y (hu hy)), (hL.2 j).2.1 _ (hr y (hu hy)).1, (hr y (hu hy)).2]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      refine ⟨n, ?_⟩
      rw [hn]; unfold fullTurn; push_cast; ring
    have e1 := hn z left_mem_uIcc
    have e2 := hn z' right_mem_uIcc
    simp only [h1, h2, add_sub_cancel_left, mul_assoc] at e1 e2
    have a1 := mul_right_cancel₀ fullTurn_ne e1
    have a2 := mul_right_cancel₀ fullTurn_ne e2
    exact Int.cast_injective (α := ℂ) (a1.trans a2.symm)
  obtain ⟨δ, hδ, H⟩ := key v hv
  obtain ⟨δ', hδ', H'⟩ := key w hw
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hS y hy
  rw [Real.ball_eq_Ioo] at hsub
  set ρ := min (min δ δ') η / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; exact half_pos (lt_min (lt_min hδ hδ') hη)
  have l0 : 2 * ρ = min (min δ δ') η := by rw [hρ]; ring
  have l1 : 2 * ρ ≤ δ := l0.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : 2 * ρ ≤ δ' := l0.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : 2 * ρ ≤ η := l0.le.trans (min_le_right _ _)
  obtain ⟨z, hz, hzS, k, hk, hk'⟩ := H (y - ρ) (y + ρ) (by linarith) (by linarith) (by linarith)
  obtain ⟨z', hz', hzS', k', hl, hl'⟩ := H' (y - ρ) (y + ρ) (by linarith) (by linarith) (by linarith)
  have hu : uIcc z z' ⊆ S := (uIcc_subset_Icc hz hz').trans fun q hq =>
    hsub ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain rfl := hone z z' hzS hzS' hu k k' hk hl
  have hcon : ¬ (StrictMonoOn τ S ∧ StrictAntiOn τ S) := by
    rintro ⟨q1, q2⟩
    have h1 : y ∈ S := hy
    have h2 : y + ρ ∈ S := hsub ⟨by linarith, by linarith⟩
    exact absurd (q1 h1 h2 (by linarith)) (q2 h1 h2 (by linarith)).not_gt
  rcases hk' with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> rcases hl' with ⟨q', rfl⟩ | ⟨q', rfl⟩
  · rfl
  · exact absurd ⟨q, q'⟩ hcon
  · exact absurd ⟨q', q⟩ hcon
  · rfl

/-- One height just above every angle of `[a, b)` if a line is read on `(a, b)`. -/
theorem from_const (ho : Off m) (hL : Logs e m) (hO : Once m) {a b : ℝ} (h : Reads e m (Ioo a b)) :
    ∃ v, ∀ x ∈ Ico a b, Datum.heightFrom p e m x = v := by
  obtain ⟨v, hv⟩ := height_of_reads (p := p) ho hL isOpen_Ioo isPreconnected_Ioo h
  refine ⟨v, fun x hx => ?_⟩
  have hex : ∃ w, ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), Datum.HeightAt p e m y w :=
    ⟨v, b - x, sub_pos.2 hx.2, fun y hy => hv y ⟨hx.1.trans_lt hy.1, by linarith [hy.2]⟩⟩
  obtain ⟨ε, hε, hs⟩ := Classical.epsilon_spec hex
  set y := x + min ε (b - x) / 2 with hy
  have h0 : 0 < min ε (b - x) := lt_min hε (sub_pos.2 hx.2)
  have h1 : min ε (b - x) ≤ ε := min_le_left _ _
  have h2 : min ε (b - x) ≤ b - x := min_le_right _ _
  have hyS : y ∈ Ioo a b := ⟨by rw [hy]; linarith [hx.1], by rw [hy]; linarith⟩
  exact height_unique ho hL hO isOpen_Ioo h hyS (hs y ⟨by rw [hy]; linarith, by rw [hy]; linarith⟩) (hv y hyS)

/-- **Finitely many steps.** -/
theorem stepped_of (ho : Off m) (hL : Logs e m) (hO : Once m) (h : ∀ x, SideReads e m x) : Stepped p e m := by
  constructor
  · by_contra hinf
    have hsub : Datum.breaks p e m ⊆ Icc 0 fullTurn := fun x hx => Ioo_subset_Icc_self hx.1
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hsub
    obtain ⟨ε, hε, h1, h2⟩ := h x
    have key : ∀ a b, Reads e m (Ioo a b) → ∀ y ∈ Ioo a b, y ∉ Datum.breaks p e m := by
      intro a b hr y hy hb
      obtain ⟨v, hv⟩ := from_const (p := p) ho hL hO hr
      refine hb.2 ⟨min (y - a) (b - y), lt_min (sub_pos.2 hy.1) (sub_pos.2 hy.2), fun z hz => ?_⟩
      have l1 : min (y - a) (b - y) ≤ y - a := min_le_left _ _
      have l2 : min (y - a) (b - y) ≤ b - y := min_le_right _ _
      rw [hv z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hv y ⟨hy.1.le, hy.2⟩]
    rw [accPt_iff_nhds] at hx
    obtain ⟨y, ⟨hy, hyb⟩, hne⟩ := hx (Ioo (x - ε) (x + ε)) (Ioo_mem_nhds (by linarith) (by linarith))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key _ _ h1 y ⟨hy.1, hlt⟩ hyb
    · exact key _ _ h2 y ⟨hlt, hy.2⟩ hyb
  · intro b _
    obtain ⟨ε, hε, -, h2⟩ := h b
    obtain ⟨v, hv⟩ := from_const (p := p) ho hL hO h2
    exact ⟨ε, hε, fun y hy => by rw [hv y ⟨hy.1.le, hy.2⟩, hv b ⟨le_rfl, by linarith⟩]⟩

end IGBlueprint.Lib.N78_Bds
