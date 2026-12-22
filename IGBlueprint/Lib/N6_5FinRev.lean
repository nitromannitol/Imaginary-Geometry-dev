import IGBlueprint.Lib.N6_5FinTilt
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N6_5FinKern

/-!
# Node 6.5: the reversal statement and its symmetries

`Rev k w` is the assertion of node 6.5 for the word `w` with the measurable side factors. It gives
the frozen statement (`reversal_of_rev`), and it is invariant under the mirror (`rev_swap`) and
under the end exchange (`rev_check`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N1_1 (cmap iso_mirror map_eq_cmap measurable_cmap)

/-- The product of the two side factors. -/
def Gv (k : ℝ) (w : Word) (c : Curve) : ℝ := Tv k w.right c * Tv k w.left c

theorem Gv_pos (k : ℝ) (w : Word) (c : Curve) : 0 < Gv k w c := mul_pos (Tv_pos _ _ _) (Tv_pos _ _ _)

theorem measurable_Gv (k : ℝ) (w : Word) : Measurable (Gv k w) :=
  (measurable_Tv _ _).mul (measurable_Tv _ _)

def Rev (k : ℝ) (w : Word) : Prop := ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
  reverseLaw (chordal k w) = C • (chordal k w.check).withDensity fun x => ENNReal.ofReal (Gv k w x)

/-- The chord misses the marks and their images under the end exchange. -/
def Clear (w : Word) (x : Curve) : Prop := Good x ∧ ∀ s : Side, ∀ m ∈ w.atSide s, m.1 ≠ 0 →
  realPt m.1 ∉ x.trace ∧ realPt (-(m.1)⁻¹) ∉ x.trace

theorem clear_of_fine {w : Word} {x : Curve} (h1 : Fine w x) (h2 : Fine (flipMarks w) x) :
    Clear w x := by
  refine ⟨h1.good, fun s m hm h0 => ⟨h1.marks s m.1 ⟨m.2, hm⟩ h0, ?_⟩⟩
  refine h2.marks s.opp (-(m.1)⁻¹) ⟨m.2, ?_⟩ (neg_ne_zero.2 (inv_ne_zero h0))
  cases s
  · exact List.mem_map.2 ⟨m, hm, rfl⟩
  · exact List.mem_map.2 ⟨m, hm, rfl⟩

theorem ae_clear {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (w : Word) :
    ∀ᵐ x ∂chordal k v, Clear w x := by
  filter_upwards [ae_fine hk hv w, ae_fine hk hv (flipMarks w)] with x h1 h2
  exact clear_of_fine h1 h2

theorem ae_clear_rev {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (w : Word) :
    ∀ᵐ x ∂reverseLaw (chordal k v), Clear w x := by
  filter_upwards [ae_fine_rev hk hv w, ae_fine_rev hk hv (flipMarks w)] with x h1 h2
  exact clear_of_fine h1 h2

theorem Clear.tilt {k : ℝ} {w : Word} {x : Curve} (h : Clear w x) (s : Side) :
    Tv k (w.atSide s) x = sideTilt k (w.atSide s) x :=
  Tv_eq h.1 fun m hm h0 => (h.2 s m hm h0).2

theorem Clear.powers {k : ℝ} {w : Word} {x : Curve} (h : Clear w x) : Gv k w x = powers k w x := by
  have h1 := h.tilt (k := k) .right
  have h2 := h.tilt (k := k) .left
  unfold Gv IGBlueprint.powers
  exact congrArg₂ (· * ·) h1 h2

theorem prob_reverse {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) :
    IsProbabilityMeasure (reverseLaw (chordal k w)) :=
  have := prob_chordal hk hw
  (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 this

/-- A multiple of a weighted probability law is a tilt. -/
theorem tilt_of_smul {Z : Type} [MeasurableSpace Z] {μ ν : Measure Z} [IsProbabilityMeasure ν]
    {g f : Z → ℝ} (hg : Measurable g) (g0 : ∀ z, 0 < g z) (hf : ∀ᵐ z ∂μ, g z = f z) {C : ℝ≥0∞}
    (C0 : C ≠ 0) (h : ν = C • μ.withDensity fun z => ENNReal.ofReal (g z)) :
    IsTilt ν μ f := by
  have hu : 1 = C * ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
    have := congrArg (fun m : Measure Z => m univ) h
    simpa using this
  set Λ := ∫⁻ z, ENNReal.ofReal (g z) ∂μ with hΛ
  have hΛ1 : Λ ≠ ∞ := fun h1 => by rw [h1, ENNReal.mul_top C0] at hu; exact ENNReal.one_ne_top hu
  have hΛ0 : Λ ≠ 0 := fun h1 => by rw [h1, mul_zero] at hu; exact one_ne_zero hu
  have hi : Integrable g μ := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (g0 z).le)]
    exact hΛ1.lt_top
  have hint : ∫ z, g z ∂μ = Λ.toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => (g0 z).le)
      hg.aestronglyMeasurable
  refine ⟨hi.congr hf, hf.mono fun z hz => hz ▸ (g0 z).le, ?_, ?_⟩
  · rw [← integral_congr_ae hf, hint]
    exact ENNReal.toReal_pos hΛ0 hΛ1
  · have e : weight μ f = μ.withDensity fun z => ENNReal.ofReal (g z) :=
      withDensity_congr_ae (hf.mono fun z hz => by
        show ENNReal.ofReal (f z) = _; rw [← hz])
    unfold normalize
    rw [e, h]
    congr 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact ENNReal.eq_inv_of_mul_eq_one_left hu.symm

/-- A tilt is a multiple of a weighted law. -/
theorem smul_of_tilt {Z : Type} [MeasurableSpace Z] {μ ν : Measure Z} {g f : Z → ℝ}
    (hf : ∀ᵐ z ∂μ, g z = f z) (h : IsTilt ν μ f) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ν = C • μ.withDensity fun z => ENNReal.ofReal (g z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : weight μ f = μ.withDensity fun z => ENNReal.ofReal (g z) :=
    withDensity_congr_ae (hf.mono fun z hz => by show ENNReal.ofReal (f z) = _; rw [← hz])
  have hu : weight μ f univ = ENNReal.ofReal (∫ z, f z ∂μ) := by
    rw [weight, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal h1 h2]
  refine ⟨(weight μ f univ)⁻¹, ?_, ?_, ?_⟩
  · rw [hu]; exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  · rw [hu]; exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h3).ne'
  · rw [← e]; exact h4

theorem reversal_of_rev {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal) (h : Rev k w) :
    ReversalByPowers k w := by
  obtain ⟨C, C0, C1, h⟩ := h
  have := prob_reverse hk.1 hw
  exact tilt_of_smul (measurable_Gv k w) (Gv_pos k w)
    ((ae_clear (flow_ordinary hk) (N7_1K.legal_check hw) w).mono fun _ hx => hx.powers) C0 h

/-! ### Involutions -/

theorem invol_withDensity {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {e : Z → Z}
    (he : Measurable e) (hee : ∀ z, e (e z) = z) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ((μ.map e).withDensity g).map e = μ.withDensity (g ∘ e) := by
  ext s hs
  have h2 : e ⁻¹' (e ⁻¹' s) = s := by ext z; show e (e z) ∈ s ↔ _; rw [hee]
  rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs,
    setLIntegral_map (he hs) hg he, h2]
  rfl

theorem map_invol {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {e : Z → Z}
    (he : Measurable e) (hee : ∀ z, e (e z) = z) : (μ.map e).map e = μ := by
  rw [Measure.map_map he he]
  have : e ∘ e = id := funext hee
  rw [this, Measure.map_id]

/-! ### The factors of the changed words -/

/-- The factor of one mark. -/
def markD (k : ℝ) (c : Curve) (m : ℝ × ℝ) : ℝ :=
  if m.1 = 0 then 1 else sideD c (-(m.1)⁻¹) ^ reversalExponent k (-m.2)

theorem sideTilt_prod (k : ℝ) (l : Marks) (c : Curve) :
    sideTilt k l c = (l.map (markD k c)).prod := by
  exact Fin.prod_univ_fun_getElem l (markD k c)

theorem mirror_factor {k : ℝ} {l : Marks} {c : Curve} (hc : Good c)
    (h : ∀ m ∈ l, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace) :
    sideTilt k (l.map fun p => (-p.1, p.2)) (c.map mirror) = sideTilt k l c := by
  rw [sideTilt_prod, sideTilt_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  by_cases h0 : m.1 = 0
  · simp [markD, h0]
  · have h1 := sideD_mirror hc (neg_ne_zero.2 (inv_ne_zero h0)) (h m hm h0)
    simp only [markD, Function.comp_apply, neg_eq_zero, h0, ite_false, inv_neg]
    rw [h1]

theorem prod_tail (l : Marks) (F : ℝ × ℝ → ℝ) :
    (((l.filter fun m => m.1 ≠ 0).reverse.map fun m => (-(m.1)⁻¹, -m.2)).map F).prod =
      (l.map fun m => if m.1 = 0 then 1 else F (-(m.1)⁻¹, -m.2)).prod := by
  rw [List.map_map, List.map_reverse, List.prod_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 = 0
    · rw [List.filter_cons_of_neg (by simp [ha]), ih, List.map_cons, List.prod_cons, ite_eq_left ha,
        one_mul]
    · rw [List.filter_cons_of_pos (by simp [ha]), List.map_cons, List.prod_cons, ih,
        List.map_cons, List.prod_cons, ite_eq_right ha]
      rfl

theorem exponent_neg (k b : ℝ) : reversalExponent k (-b) = -reversalExponent k b := by
  unfold reversalExponent; ring

/-- The factors of the reversed word on the reversed curve are the inverse factors. -/
theorem check_factor {k : ℝ} {w : Word} {c : Curve} (s : Side) (hc : Clear w c) :
    sideTilt k (w.checkSide s) (changeEnds c) * sideTilt k (w.atSide s) c = 1 := by
  rw [sideTilt_prod, sideTilt_prod]
  unfold Word.checkSide
  rw [List.map_cons, List.prod_cons, prod_tail]
  have h0 : markD k (changeEnds c) (0, w.total s) = 1 := by simp [markD]
  rw [h0, one_mul]
  have key : ∀ l : Marks, (∀ m ∈ l, m.1 ≠ 0 → realPt (-(m.1)⁻¹) ∉ c.trace) →
      (l.map fun m => if m.1 = 0 then 1 else markD k (changeEnds c) (-(m.1)⁻¹, -m.2)).prod *
        (l.map (markD k c)).prod = 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_mul_mul_comm,
        ih fun m hm => h m (List.mem_cons_of_mem _ hm), mul_one]
      by_cases ha : a.1 = 0
      · simp [markD, ha]
      · have hn : -(a.1)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero ha)
        have h1 := h a List.mem_cons_self ha
        have h2 := sideD_exchange hc.1 hn h1
        have h3 := sideD_pos hc.1 h1
        rw [ite_eq_right ha]
        simp only [markD, hn, ha, ite_false]
        rw [h2, neg_neg, ← Real.rpow_add h3, exponent_neg, add_neg_cancel, Real.rpow_zero]
  exact key _ fun m hm h => (hc.2 s m hm h).2

/-! ### Cumulatives -/

theorem check_check_cum (w : Word) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    w.check.check.cum s r = w.cum s r := by
  have e : w.check.check.atSide s = w.check.checkSide s.opp := by cases s <;> rfl
  have e2 : w.check.atSide s.opp = w.checkSide s := by cases s <;> rfl
  rw [N6_3.cum_eq', N6_3.cum_eq', e, N7_1K.cum_checkSide w.check s.opp hr, e2]
  unfold Word.checkSide
  rw [List.map_cons, List.sum_cons, ite_eq_left (Or.inl rfl), N7_1H.sum_tail, N7_1H.total_eq]
  have key : ∀ l : Marks, (l.map Prod.snd).sum + (l.map fun m => if m.1 ≠ 0 then
      (if (-(m.1)⁻¹, -m.2).1 = 0 ∨ r < |(-(m.1)⁻¹, -m.2).1|⁻¹ then (-(m.1)⁻¹, -m.2).2 else 0)
        else 0).sum = (l.map fun p => if |p.1| ≤ r then p.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      by_cases ha : a.1 = 0
      · simp [ha, hr]; ring
      · by_cases hle : |a.1| ≤ r
        · simp [ha, hle, abs_inv, hle.not_gt]; ring
        · simp [ha, hle, abs_inv, not_le.1 hle]; ring
  exact key _

theorem check_swap_cum (w : Word) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    w.swap.check.cum s r = w.check.swap.cum s r := by
  rw [N5_4.cum_swap]
  have e : w.swap.check.atSide s = w.swap.checkSide s.opp := by cases s <;> rfl
  have e2 : w.check.atSide s.opp = w.checkSide s := by cases s <;> rfl
  have e3 : w.swap.atSide s.opp = (w.atSide s).map fun p => (-p.1, p.2) := by cases s <;> rfl
  rw [N6_3.cum_eq', N6_3.cum_eq', e, e2, N7_1K.cum_checkSide _ _ hr, N7_1K.cum_checkSide _ _ hr, e3,
    List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [Function.comp]

theorem chordal_check_check {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    chordal k w.check.check = chordal k w :=
  N14_1.chordal_eq_of_cum hk (N7_1K.legal_check (N7_1K.legal_check hw)).1 hw.1
    fun s r hr => check_check_cum w s hr

theorem legal_swap {w : Word} (hw : w.legal) : w.swap.legal :=
  ⟨N15_3.ordered_swap hw.1, fun s r hr => by rw [N5_4.cum_swap]; exact hw.2 _ r hr⟩

theorem chordal_swap_check {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    chordal k w.swap.check = (chordal k w.check).map (cmap iso_mirror) := by
  rw [← N15_3.chordal_swap hk (N7_1K.legal_check hw).1]
  exact N14_1.chordal_eq_of_cum hk (N7_1K.legal_check (legal_swap hw)).1
    (legal_swap (N7_1K.legal_check hw)).1 fun s r hr => check_swap_cum w s hr

theorem mirror_invol (c : Curve) : cmap iso_mirror (cmap iso_mirror c) = c :=
  N1_1.cmap_invol iso_mirror N1_1.mirror_mirror c

theorem mirror_exchange (z : Sph) : exchange (mirror z) = mirror (exchange z) := by
  induction z using OnePoint.rec with
  | infty =>
    show exchange (mirror pole) = mirror (exchange pole)
    rw [N1_1.mirror_pole, N6_3.exchange_pole, N1_1.mirror_pt]; simp
  | coe u =>
    show exchange (mirror (pt u)) = mirror (exchange (pt u))
    by_cases hu : u = 0
    · subst hu
      rw [N1_1.mirror_pt, N6_3.exchange_zero, N1_1.mirror_pole]
      simp only [star_zero, neg_zero]
      exact N6_3.exchange_zero
    · have h1 : -star u ≠ 0 := neg_ne_zero.2 (star_ne_zero.2 hu)
      rw [N1_1.mirror_pt, N6_3.exchange_pt hu, N6_3.exchange_pt h1, N1_1.mirror_pt]
      congr 1
      simp

theorem changeEnds_mirror (c : Curve) :
    changeEnds (cmap iso_mirror c) = cmap iso_mirror (changeEnds c) := by
  rw [changeEnds_cmap, changeEnds_cmap]
  conv_lhs => rw [← N1_2.ofRaw_rep (N4_3Rep.hasRep c)]
  rw [N1_1.cmap_ofRaw, N17_2Rev.rev_ofRaw, N17_2Rev.rev_eq, N1_1.cmap_ofRaw, N1_1.cmap_ofRaw,
    N1_1.cmap_ofRaw]
  congr 1
  ext u
  exact mirror_exchange _

/-- **The mirror.** -/
theorem rev_swap {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (h : Rev k w.swap) : Rev k w := by
  obtain ⟨C, C0, C1, h⟩ := h
  refine ⟨C, C0, C1, ?_⟩
  have m := measurable_cmap iso_mirror
  have me := N17_2Rev.measurable_changeEnds
  have mG : Measurable fun x => ENNReal.ofReal (Gv k w.swap x) := (measurable_Gv _ _).ennreal_ofReal
  have e1 : reverseLaw (chordal k w.swap) = (reverseLaw (chordal k w)).map (cmap iso_mirror) := by
    unfold reverseLaw
    rw [N15_3.chordal_swap hk.1 hw.1, Measure.map_map me m, Measure.map_map m me]
    congr 1
    funext c
    exact changeEnds_mirror c
  have h1 := congrArg (Measure.map (cmap iso_mirror)) h
  rw [e1, map_invol m mirror_invol, Measure.map_smul _ m.aemeasurable, chordal_swap_check hk.1 hw,
    invol_withDensity m mirror_invol mG] at h1
  rw [h1]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_clear (flow_ordinary hk) (N7_1K.legal_check hw) w] with x hx
  show ENNReal.ofReal (Gv k w.swap (cmap iso_mirror x)) = ENNReal.ofReal (Gv k w x)
  rw [← map_eq_cmap iso_mirror]
  have hx' : Clear w.swap (x.map mirror) := by
    refine ⟨good_mirror hx.1, fun s p hp h0 => ?_⟩
    have e3 : w.swap.atSide s = (w.atSide s.opp).map fun p => (-p.1, p.2) := by cases s <;> rfl
    rw [e3] at hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    have ha0 : a.1 ≠ 0 := fun h => h0 (by simp [h])
    obtain ⟨b1, b2⟩ := hx.2 _ a ha ha0
    have ht := N7_1C.trace_map x iso_mirror.continuous
    have hr : ∀ y : ℝ, y ≠ 0 → (realPt (-y) ∈ (x.map mirror).trace ↔ realPt y ∈ x.trace) := by
      intro y hy
      rw [ht, ← sym_mirror.real y hy, sym_mirror.inj.mem_set_image]
    refine ⟨fun h => b1 ((hr _ ha0).1 h), fun h => b2 ((hr _ (neg_ne_zero.2 (inv_ne_zero ha0))).1 ?_)⟩
    simpa using h
  congr 1
  rw [hx'.powers, hx.powers]
  unfold IGBlueprint.powers
  have e4 : w.swap.right = w.left.map fun p => (-p.1, p.2) := rfl
  have e5 : w.swap.left = w.right.map fun p => (-p.1, p.2) := rfl
  have e6 := mirror_factor (k := k) (l := w.left) hx.1 fun m hm h => (hx.2 .left m hm h).2
  have e7 := mirror_factor (k := k) (l := w.right) hx.1 fun m hm h => (hx.2 .right m hm h).2
  rw [e4, e5, e6, e7, mul_comm]

/-- **The end exchange.** -/
theorem rev_check {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (h : Rev k w.check) :
    Rev k w := by
  obtain ⟨C, C0, C1, h⟩ := h
  have me := N17_2Rev.measurable_changeEnds
  have mG : Measurable fun x => ENNReal.ofReal (Gv k w.check x) := (measurable_Gv _ _).ennreal_ofReal
  have hwc := N7_1K.legal_check hw
  -- the inverse relation
  have h1 : (reverseLaw (chordal k w)).withDensity
      (fun x => ENNReal.ofReal (Gv k w.check (changeEnds x))) = C⁻¹ • chordal k w.check := by
    have h2 := congrArg (Measure.map changeEnds) h
    rw [reverseLaw, map_invol me changeEnds_invol, Measure.map_smul _ me.aemeasurable, chordal_check_check hk.1 hw] at h2
    have h3 : ((chordal k w).withDensity fun x => ENNReal.ofReal (Gv k w.check x)).map changeEnds =
        (reverseLaw (chordal k w)).withDensity
          (fun x => ENNReal.ofReal (Gv k w.check (changeEnds x))) := by
      have h4 := invol_withDensity (μ := reverseLaw (chordal k w)) me changeEnds_invol mG
      rw [reverseLaw, map_invol me changeEnds_invol] at h4
      exact h4
    rw [← h3, h2, smul_smul, ENNReal.inv_mul_cancel C0 C1, one_smul]
  refine ⟨C⁻¹, ENNReal.inv_ne_zero.2 C1, ENNReal.inv_ne_top.2 C0, ?_⟩
  have mG' : Measurable fun x => ENNReal.ofReal (Gv k w.check (changeEnds x)) := mG.comp me
  have p0 : ∀ x, ENNReal.ofReal (Gv k w.check (changeEnds x)) ≠ 0 := fun x =>
    (ENNReal.ofReal_pos.2 (Gv_pos _ _ _)).ne'
  have h5 := withDensity_inv (μ := reverseLaw (chordal k w)) mG' p0 fun _ => ENNReal.ofReal_ne_top
  rw [h1, withDensity_smul_measure] at h5
  rw [← h5]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_clear (flow_ordinary hk) hwc w,
    ae_clear (flow_ordinary hk) hwc w.check,
    ae_clear_rev (flow_ordinary hk) hwc w.check |> ae_of_ae_map me.aemeasurable] with x hx _ hx'
  have e1 : Gv k w.check (changeEnds x) * Gv k w x = 1 := by
    rw [hx'.powers, hx.powers]
    unfold IGBlueprint.powers
    have a1 := check_factor (k := k) .left hx
    have a2 := check_factor (k := k) .right hx
    calc _ = (sideTilt k (w.checkSide .left) (changeEnds x) * sideTilt k (w.atSide .left) x) *
          (sideTilt k (w.checkSide .right) (changeEnds x) * sideTilt k (w.atSide .right) x) := by
            show sideTilt k (w.checkSide .left) (changeEnds x) *
              sideTilt k (w.checkSide .right) (changeEnds x) *
                (sideTilt k (w.atSide .right) x * sideTilt k (w.atSide .left) x) = _
            ring
      _ = 1 := by rw [a1, a2, one_mul]
  show (ENNReal.ofReal _)⁻¹ = ENNReal.ofReal _
  rw [← ENNReal.ofReal_inv_of_pos (Gv_pos _ _ _)]
  congr 1
  exact inv_eq_of_mul_eq_one_right e1

end IGBlueprint.Lib.N6_5Fin
