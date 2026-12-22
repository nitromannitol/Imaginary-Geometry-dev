import IGBlueprint.Lib.N6_5FinFine
import IGBlueprint.Lib.N6_5FinKern

/-!
# Node 6.5: comparison of the reversed law with the law of the reversed word

`core_of`: from the two pair laws, the reversal of the resampling laws beside typical holders, and
nodes 6.3 and 6.4, the reversed law is a multiple of the law of the reversed word weighted by the
two side factors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

local notation "I" => unitInterval

/-- The statement of node 6.4. -/
def H64 : Prop := ∀ (k : ℝ) (s : Side) (w : Word) (b : ℝ), flowing k → w.ordered →
  (∀ r, 0 ≤ r → -2 < w.cum s r) → -2 < b → ∀ c d : Curve, Holder c s w → Holder d s w →
  SameEndsOff s c d →
    HolderLaw k w s b c (holderDraw k w s b c) ∧ HolderLaw k w s b d (holderDraw k w s b d) ∧
      CommonPart (holderDraw k w s b c) (holderDraw k w s b d)

theorem H64.middle (h : H64) {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (τ : Side) {b : ℝ}
    (hb : -2 < b) : MiddleInput k w τ b := fun c d hc hd hm =>
  h k τ w b hk hw.1 (hw.2 τ) hb c d hc hd hm

/-- Typical holders without contacts between the ends are compared directly. -/
theorem same_ends_off {k b : ℝ} {w : Word} {τ : Side} {g h : Curve → ℝ} (hk : ordinary k)
    (hw : w.legal) (hb : -2 < b) (h64 : MiddleInput k w τ b) {x₁ x₂ : Curve}
    (f1 : Fit k w b τ g h x₁) (f2 : Fit k w b τ g h x₂)
    (o1 : ∀ t ∈ Ioo (0 : ℝ) 1, x₁.run t ∉ shore τ) (o2 : ∀ t ∈ Ioo (0 : ℝ) 1, x₂.run t ∉ shore τ)
    {a b' u v : ℝ} (ha : 0 < a) (hab : a < b') (hb1 : b' < 1) (hu : 0 < u) (huv : u < v)
    (hv : v < 1) (hs : x₁.part 0 a = x₂.part 0 u) (ht : x₁.part b' 1 = x₂.part v 1) :
    g x₁ = g x₂ := by
  refine Fit.middle hk hw hb h64 f1 f2 ⟨a, b', u, v, ha, hab.le, hb1, hu, huv.le, hv, hs, ht, ?_⟩
  rw [disjoint_union_left, N15_1.trace_part _ ha.le hab.le hb1.le,
    N15_1.trace_part _ hu.le huv.le hv.le, disjoint_left, disjoint_left]
  constructor
  · rintro _ ⟨t, ht, rfl⟩ h
    exact o1 t ⟨ha.trans_le ht.1, ht.2.trans_lt hb1⟩ h
  · rintro _ ⟨t, ht, rfl⟩ h
    exact o2 t ⟨hu.trans_le ht.1, ht.2.trans_lt hv⟩ h

theorem changeEnds_ae {μ : Measure Curve} [IsProbabilityMeasure μ] {p : Curve → Prop}
    (h : ∀ᵐ c ∂μ, p (changeEnds c)) : ∀ᵐ x ∂reverseLaw μ, p x :=
  AeFactor.ae_map_of_ae N17_2Rev.measurable_changeEnds h

/-- The holder law beside a typical holder is the resampling law. -/
theorem sample_of {k b : ℝ} {w : Word} {σ : Side} (hk : ordinary k) (hw : w.legal) (hb : -2 < b)
    {μ : Measure Curve} (hg : ∀ᵐ c ∂μ, Good c) {κ : Curve → Measure Curve}
    (h : ∀ᵐ c ∂μ, HolderLaw k w σ b c (κ c)) : ∀ᵐ c ∂μ, κ c = sample k w b σ c := by
  filter_upwards [hg, h] with c h1 h2
  rw [sample_eq h1]
  exact holder_unique hk h1 hw hb h2

/-- The reversal of the resampling laws beside typical holders. -/
def Flips (k b : ℝ) (v : Word) (σ : Side) (T : Curve → ℝ) (μ : Measure Curve) : Prop :=
  ∃ N : ℝ, 0 < N ∧ ∀ᵐ c ∂μ, (sample k v b σ c).map changeEnds =
    weight (sample k v.check b σ.opp (changeEnds c)) fun y => T y / (N * T (changeEnds c))

variable {k b : ℝ} {w v : Word} {P J : Measure (Curve × Curve)} {T R : Curve → ℝ}

theorem map_fst_compProd {μ : Measure Curve} [IsProbabilityMeasure μ] (κ : Kernel Curve Curve)
    [IsMarkovKernel κ] : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ

/-- **The comparison.** Here `v` is the word of the additional curve of the second pair. -/
theorem core_of (h63 : H63) (h64 : H64) (hk : flowing k) (hb : -2 < b) (hw : w.legal)
    (hv : v.legal) (hP : PairLaw k w.check v.check .right b P) (hJ : PairLaw k v w .right b J)
    (mT : Measurable T) (mR : Measurable R) (T0 : ∀ y, 0 < T y) (R0 : ∀ y, 0 < R y)
    (FL : Flips k b v .left T (chordal k w)) (FR : Flips k b w .right R (chordal k v))
    (hcase : ((∀ᵐ y ∂chordal k v.check, Far .left y) ∧ ∀ᵐ y ∂reverseLaw (chordal k v), Far .left y) ∨
      ((∀ᵐ x ∂chordal k w.check, ∀ t ∈ Ioo (0 : ℝ) 1, x.run t ∉ shore .right) ∧
        ∀ᵐ x ∂reverseLaw (chordal k w), ∀ t ∈ Ioo (0 : ℝ) 1, x.run t ∉ shore .right)) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ reverseLaw (chordal k w) =
      C • (chordal k w.check).withDensity fun x => ENNReal.ofReal (R x * T x) := by
  have ho := flow_ordinary hk
  have hwc := N7_1K.legal_check hw
  have hvc := N7_1K.legal_check hv
  have i1 := prob_chordal hk.1 hw
  have i2 := prob_chordal hk.1 hv
  have i3 := prob_chordal hk.1 hwc
  have i4 := prob_chordal hk.1 hvc
  have me := N17_2Rev.measurable_changeEnds
  have i5 : IsProbabilityMeasure (reverseLaw (chordal k w)) :=
    (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 i1
  have i6 : IsProbabilityMeasure (reverseLaw (chordal k v)) :=
    (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 i2
  obtain ⟨N, hN, FL⟩ := FL
  obtain ⟨N', hN', FR⟩ := FR
  obtain ⟨⟨κ, hκ, P1, κ1⟩, ⟨η, hη, P2, η1⟩⟩ := hP
  obtain ⟨⟨κ', hκ', J1, κ1'⟩, ⟨η', hη', J2, η1'⟩⟩ := hJ
  -- typical chords
  have fX : ∀ᵐ x ∂(chordal k w.check + reverseLaw (chordal k w)), Fine v.check x :=
    ae_add_measure_iff.2 ⟨ae_fine ho hwc _, ae_fine_rev ho hw _⟩
  have fY : ∀ᵐ y ∂(chordal k v.check + reverseLaw (chordal k v)), Fine w.check y :=
    ae_add_measure_iff.2 ⟨ae_fine ho hvc _, ae_fine_rev ho hv _⟩
  have pr : ∀ {u : Word} (_ : u.legal) (σ : Side) {c : Curve} (_ : Good c),
      IsProbabilityMeasure (sample k u b σ c) := fun hu σ c hc => by
    rw [sample_eq hc]; exact prob_resample ho hu hb hc
  -- one kernel in each order
  obtain ⟨K, iK, K1, K2, K3⟩ := common_kernel (PX := chordal k w.check)
    (QX := reverseLaw (chordal k w)) (w := v.check) (σ := .right) (b := b) (k := k)
    me changeEnds_invol mT T0 hN κ η'
    (sample_of ho hvc hb ((ae_add_measure_iff.1 fX).1.mono fun _ h => h.good) κ1)
    (by
      filter_upwards [FL, sample_of ho hv hb (legal_good ho hw) η1'] with c h1 h2
      have h3 : η' c = sample k v b .left c := h2
      rw [h3]; exact h1) rfl
    (fX.mono fun x hx => pr hvc _ hx.good)
  obtain ⟨H, iH, H1, H2, H3⟩ := common_kernel (PX := chordal k v.check)
    (QX := reverseLaw (chordal k v)) (w := w.check) (σ := .left) (b := b) (k := k)
    me changeEnds_invol mR R0 hN' η κ'
    (sample_of ho hwc hb ((ae_add_measure_iff.1 fY).1.mono fun _ h => h.good) η1)
    (by
      filter_upwards [FR, sample_of ho hw hb (legal_good ho hv) κ1'] with c h1 h2
      rw [h2]; exact h1) rfl
    (fY.mono fun x hx => pr hwc _ hx.good)
  -- the second pair in the reversed order
  set Q : Measure (Curve × Curve) := (J.map Prod.swap).map (Prod.map changeEnds changeEnds) with hQ
  have mee := me.prodMap me
  have Q1 : Q = (reverseLaw (chordal k w) ⊗ₘ K).withDensity
      fun p => ENNReal.ofReal (T p.2) * ENNReal.ofReal (1 / (N * T p.1)) := by rw [hQ, J2, K3]
  have Q2 : Q.map Prod.swap = (reverseLaw (chordal k v) ⊗ₘ H).withDensity
      fun p => ENNReal.ofReal (R p.2) * ENNReal.ofReal (1 / (N' * R p.1)) := by
    rw [← H3, ← J1, hQ, Measure.map_map measurable_swap mee,
      Measure.map_map (measurable_swap.comp mee) measurable_swap]
    rfl
  have P1' : P = chordal k w.check ⊗ₘ K := P1.trans K2
  have P2' : P.map Prod.swap = chordal k v.check ⊗ₘ H := P2.trans H2
  have pp : ∀ {N : ℝ} {S : Curve → ℝ} (_ : 0 < N) (_ : ∀ y, 0 < S y) (x : Curve),
      ENNReal.ofReal (1 / (N * S x)) ≠ 0 := fun hN h0 x =>
    (ENNReal.ofReal_pos.2 (one_div_pos.2 (mul_pos hN (h0 x)))).ne'
  have mr : ∀ {N : ℝ} {S : Curve → ℝ} (_ : Measurable S),
      Measurable fun x : Curve => ENNReal.ofReal (1 / (N * S x)) := fun hS =>
    (measurable_const.div (measurable_const.mul hS)).ennreal_ofReal
  obtain ⟨g, h, mg, mh, hgh, hC⟩ := density_core K H mT.ennreal_ofReal (mr mR) mR.ennreal_ofReal
    (mr mT) (fun y => (ENNReal.ofReal_pos.2 (T0 y)).ne') (fun _ => ENNReal.ofReal_ne_top)
    (fun y => (ENNReal.ofReal_pos.2 (R0 y)).ne') (fun _ => ENNReal.ofReal_ne_top)
    (fun _ => ENNReal.ofReal_ne_top) (pp hN T0) (fun _ => ENNReal.ofReal_ne_top) P1' P2' Q1 Q2
  -- marginals
  have mQ1 : Q.map Prod.fst = reverseLaw (chordal k w) := by
    rw [hQ, Measure.map_map measurable_fst mee, J2]
    have : Prod.fst ∘ Prod.map changeEnds changeEnds = changeEnds ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map me measurable_fst, map_fst_compProd]
    rfl
  have mQ2 : (Q.map Prod.swap).map Prod.fst = reverseLaw (chordal k v) := by
    rw [hQ, Measure.map_map measurable_swap mee, Measure.map_map (measurable_swap.comp mee)
      measurable_swap, Measure.map_map measurable_fst
      ((measurable_swap.comp mee).comp measurable_swap), J1]
    have : Prod.fst ∘ (Prod.swap ∘ Prod.map changeEnds changeEnds) ∘ Prod.swap =
      changeEnds ∘ (Prod.fst : Curve × Curve → Curve) := rfl
    rw [this, ← Measure.map_map me measurable_fst, map_fst_compProd]
    rfl
  have mM1 : (P + Q).map Prod.fst = chordal k w.check + reverseLaw (chordal k w) := by
    rw [Measure.map_add _ _ measurable_fst, mQ1, P1', map_fst_compProd]
  have iP : IsProbabilityMeasure P := by rw [P1']; infer_instance
  have iJ : IsProbabilityMeasure J := by rw [J1]; infer_instance
  have iQ : IsProbabilityMeasure Q := by
    have : IsProbabilityMeasure (J.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 iJ
    exact (Measure.isProbabilityMeasure_map_iff mee.aemeasurable).2 this
  have mM2 : ((P + Q).map Prod.swap).map Prod.fst =
      chordal k v.check + reverseLaw (chordal k v) := by
    rw [Measure.map_add _ _ measurable_swap, Measure.map_add _ _ measurable_fst, mQ2, P2',
      map_fst_compProd]
  have mf : ∀ {N : ℝ} {S : Curve → ℝ} (_ : Measurable S), Measurable fun p : Curve × Curve =>
      ENNReal.ofReal (S p.2) * ENNReal.ofReal (1 / (N * S p.1)) := fun hS =>
    (hS.comp measurable_snd).ennreal_ofReal.mul ((mr hS).comp measurable_fst)
  have f0 : ∀ {N : ℝ} {S : Curve → ℝ} (_ : 0 < N) (_ : ∀ y, 0 < S y) (p : Curve × Curve),
      ENNReal.ofReal (S p.2) * ENNReal.ofReal (1 / (N * S p.1)) ≠ 0 := fun hN h0 p =>
    mul_ne_zero (ENNReal.ofReal_pos.2 (h0 _)).ne' (pp hN h0 _)
  have dX : Dis (P + Q) k v.check b .right :=
    dis_of (fX.mono fun _ h => h.good) K1 P1' (mf mT) (f0 hN T0) Q1 mM1
  have dY : Dis ((P + Q).map Prod.swap) k w.check b .left := by
    rw [Measure.map_add _ _ measurable_swap]
    refine dis_of (fY.mono fun _ h => h.good) H1 P2' (mf mR) (f0 hN' R0) Q2 ?_
    rw [← Measure.map_add _ _ measurable_swap]; exact mM2
  have hup : ∀ᵐ x ∂(P + Q).map Prod.fst, Holder x .right v.check ∧
      ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ioo 0 ε, x.run a ∈ half := by
    rw [mM1]; exact fX.mono fun x hx => ⟨hx.holder _, hx.up⟩
  have hmid := h64.middle hk hvc .right hb
  -- the function does not see the middle of the curve
  have hS : ∃ S : Set Curve, (∀ᵐ x ∂(P + Q).map Prod.fst, x ∈ S) ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      ∀ a b u v : ℝ, 0 < a → a < b → b < 1 → 0 < u → u < v → v < 1 → x₁.part 0 a = x₂.part 0 u →
      x₁.part b 1 = x₂.part v 1 → g x₁ = g x₂ := by
    rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · refine same_ends_eq (w₂ := w.check) (b₂ := b) hk hvc hb hwc hb hmid dX dY hgh ?_ hup
      have h1 : ∀ᵐ y ∂((P + Q).map Prod.swap).map Prod.fst, Far .left y := by
        rw [mM2]; exact ae_add_measure_iff.2 ⟨c1, c2⟩
      exact ae_of_ae_map measurable_swap.aemeasurable
        (ae_of_ae_map measurable_fst.aemeasurable h1)
    · have hfit := (ae_changes hk hwc hb dX dY hgh hup).1
      have hoff : ∀ᵐ x ∂(P + Q).map Prod.fst, ∀ t ∈ Ioo (0 : ℝ) 1, x.run t ∉ shore .right := by
        rw [mM1]; exact ae_add_measure_iff.2 ⟨c1, c2⟩
      exact ⟨_, hfit.and hoff, fun x₁ h1 x₂ h2 a b' u v' ha hab hb1 hu huv hv1 hs ht =>
        same_ends_off ho hvc hb hmid h1.1 h2.1 h1.2 h2.2 ha hab hb1 hu huv hv1 hs ht⟩
  obtain ⟨S, hS1, hS2⟩ := hS
  rw [mM1] at hS1
  -- so it is a function of the germs at the ends
  obtain ⟨c, hc⟩ := germ_const (μ := chordal k w.check) (ν := reverseLaw (chordal k w))
    (fun A hA => germ_same h63 hk hw hA) (g := g) fun U hU =>
      germ_read mg (hS1.and (fX.mono fun _ h => h.good)) (r₀ := 1) one_pos
        (fun x₁ h1 x₂ h2 r hr hr1 he => by
          obtain ⟨a, b', u, v', ha, hab, hb1, hu, huv, hv1, hs, ht⟩ :=
            stubs_parts h1.2 h2.2 hr hr1.le he
          exact hS2 x₁ h1.1 x₂ h2.1 a b' u v' ha hab hb1 hu huv hv1 hs ht) hU
  obtain ⟨C, C0, C1, hCe⟩ := hC c hc
  refine ⟨C * ENNReal.ofReal N, mul_ne_zero C0 (ENNReal.ofReal_pos.2 hN).ne',
    ENNReal.mul_ne_top C1 ENNReal.ofReal_ne_top, ?_⟩
  conv_lhs => rw [hCe]
  have m5 : Measurable fun x => ENNReal.ofReal (R x * T x) := (mR.mul mT).ennreal_ofReal
  rw [mul_smul, ← withDensity_smul _ m5]
  congr 2
  funext x
  show _ = ENNReal.ofReal N * ENNReal.ofReal (R x * T x)
  rw [← ENNReal.ofReal_inv_of_pos (one_div_pos.2 (mul_pos hN (T0 x))), one_div, inv_inv,
    ← ENNReal.ofReal_mul (R0 x).le, ← ENNReal.ofReal_mul hN.le]
  congr 1
  ring

end IGBlueprint.Lib.N6_5Fin
