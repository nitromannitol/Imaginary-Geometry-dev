import IGBlueprint.Lib.N29_8PropShift
import IGBlueprint.Lib.N29_2LineDeck
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N30_1ExteriorNormalization

/-!
# Node 36.2, step `WideStep`: a lens on another sheet, without a bound for the lens

The translation `deck j` of the log plane extends to a homeomorphism `dk j` of the sphere, in the compactified coordinates; it fixes
the points outside the diamond. So the lens `dl l j`, the translate of `l`, is valid also if `l` is unbounded (`valid_dl`). It has the
same projection to the plane (`chartAt_dl`, `scaled_dl`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-! ### The homeomorphism -/

section Hom

/-- The translation of the height on a vertical line of the diamond. -/
def ph (c s : ℝ) : ℝ := if |s| < 1 then squeeze (spread s + c) else s

theorem spread_squeeze (y : ℝ) : spread (squeeze y) = y :=
  strictMono_squeeze.injective (squeeze_spread (abs_squeeze_lt y))

theorem ph_squeeze (c y : ℝ) : ph c (squeeze y) = squeeze (y + c) := by
  unfold ph
  rw [ite_eq_left (abs_squeeze_lt y), spread_squeeze]

theorem ph_out {c s : ℝ} (h : 1 ≤ |s|) : ph c s = s := ite_eq_right (not_lt.2 h)

theorem ph_cases (s : ℝ) : (∃ y, s = squeeze y) ∨ 1 ≤ |s| := by
  rcases lt_or_ge |s| 1 with h | h
  · exact Or.inl ⟨spread s, (squeeze_spread h).symm⟩
  · exact Or.inr h

theorem ph_neg (c s : ℝ) : ph (-c) (ph c s) = s := by
  rcases ph_cases s with ⟨y, rfl⟩ | h
  · rw [ph_squeeze, ph_squeeze, add_neg_cancel_right]
  · rw [ph_out h, ph_out h]

theorem strictMono_ph (c : ℝ) : StrictMono (ph c) := by
  intro s t hst
  rcases ph_cases s with ⟨y, rfl⟩ | h <;> rcases ph_cases t with ⟨x, rfl⟩ | h'
  · rw [ph_squeeze, ph_squeeze]
    exact strictMono_squeeze (add_lt_add_left (strictMono_squeeze.lt_iff_lt.1 hst) c)
  · rw [ph_squeeze, ph_out h']
    have h1 := abs_lt.1 (abs_squeeze_lt y)
    have h2 := abs_lt.1 (abs_squeeze_lt (y + c))
    rcases le_abs.1 h' with h3 | h3 <;> linarith
  · rw [ph_squeeze, ph_out h]
    have h1 := abs_lt.1 (abs_squeeze_lt x)
    have h2 := abs_lt.1 (abs_squeeze_lt (x + c))
    rcases le_abs.1 h with h3 | h3 <;> linarith
  · rw [ph_out h, ph_out h']; exact hst

theorem continuous_ph (c : ℝ) : Continuous (ph c) :=
  (strictMono_ph c).monotone.continuous_of_surjective fun s => ⟨ph (-c) s, by
    have := ph_neg (-c) s
    rwa [neg_neg] at this⟩

theorem ph_dist (c s : ℝ) : |ph c s - s| ≤ 2 := by
  rcases ph_cases s with ⟨y, rfl⟩ | h
  · rw [ph_squeeze]
    have h1 := abs_lt.1 (abs_squeeze_lt y)
    have h2 := abs_lt.1 (abs_squeeze_lt (y + c))
    rw [abs_le]; constructor <;> linarith
  · rw [ph_out h, sub_self, abs_zero]; norm_num

/-- The translation in the compactified coordinates. -/
def tw (c : ℝ) (w : ℂ) : ℂ :=
  if |w.re| < 1 then (w.re : ℂ) + (((1 - |w.re|) * ph c (w.im / (1 - |w.re|)) : ℝ) : ℂ) * Complex.I else w

theorem tw_out {c : ℝ} {w : ℂ} (h : 1 ≤ |w.re|) : tw c w = w := ite_eq_right (not_lt.2 h)

theorem tw_re (c : ℝ) (w : ℂ) : (tw c w).re = w.re := by
  unfold tw; split_ifs <;> simp

theorem tw_im {c : ℝ} {w : ℂ} (h : |w.re| < 1) : (tw c w).im = (1 - |w.re|) * ph c (w.im / (1 - |w.re|)) := by
  unfold tw; rw [ite_eq_left h]; simp

theorem tw_notMem {c : ℝ} {w : ℂ} (h : w ∉ Diam) : tw c w = w := by
  rcases lt_or_ge |w.re| 1 with h1 | h1
  · refine Complex.ext (tw_re c w) ?_
    have h2 : 0 < 1 - |w.re| := sub_pos.2 h1
    have h3 : 1 ≤ |w.im / (1 - |w.re|)| := by
      rw [abs_div, abs_of_pos h2, le_div_iff₀ h2]
      have : ¬ |w.re| + |w.im| < 1 := h
      linarith
    rw [tw_im h1, ph_out h3, mul_div_cancel₀ _ h2.ne']
  · exact tw_out h1

theorem tw_pk (c : ℝ) (z : ℂ) : tw c (pk z) = pk (z + c * Complex.I) := by
  have h1 : |(pk z).re| < 1 := by rw [pk_re]; exact abs_squeeze_lt _
  have h2 : 0 < 1 - |(pk z).re| := sub_pos.2 h1
  refine Complex.ext ?_ ?_
  · rw [tw_re, pk_re, pk_re]; simp
  · rw [tw_im h1, pk_im, pk_im]
    rw [pk_re] at h2 ⊢
    rw [mul_div_cancel_left₀ _ h2.ne', ph_squeeze]
    simp

theorem tw_neg (c : ℝ) (w : ℂ) : tw (-c) (tw c w) = w := by
  by_cases h : w ∈ Diam
  · rw [← pk_unpk h, tw_pk, tw_pk]
    congr 1; push_cast; ring
  · rw [tw_notMem h, tw_notMem h]

theorem continuous_tw (c : ℝ) : Continuous (tw c) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rcases lt_or_ge |w₀.re| 1 with h | h
  · have ho : ∀ᶠ w : ℂ in 𝓝 w₀, |w.re| < 1 :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).mem_nhds h
    have h2 : 1 - |w₀.re| ≠ 0 := (sub_pos.2 h).ne'
    have h3 : ContinuousAt (fun w : ℂ => ph c (w.im / (1 - |w.re|))) w₀ :=
      (continuous_ph c).continuousAt.comp (Complex.continuous_im.continuousAt.div
        (continuous_const.sub (continuous_abs.comp Complex.continuous_re)).continuousAt h2)
    have h4 : ContinuousAt (fun w : ℂ => (w.re : ℂ) + (((1 - |w.re|) * ph c (w.im / (1 - |w.re|)) : ℝ) : ℂ) * Complex.I) w₀ := by
      refine (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.add
        (ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp ?_) continuousAt_const)
      exact (continuous_const.sub (continuous_abs.comp Complex.continuous_re)).continuousAt.mul h3
    refine h4.congr (ho.mono fun w hw => ?_)
    unfold tw; rw [ite_eq_left hw]
  · have hb : ∀ w, ‖tw c w - w‖ ≤ 2 * max 0 (1 - |w.re|) := fun w => by
      rcases lt_or_ge |w.re| 1 with h1 | h1
      · have h2 : 0 < 1 - |w.re| := sub_pos.2 h1
        have h3 : tw c w - w = (((1 - |w.re|) * (ph c (w.im / (1 - |w.re|)) - w.im / (1 - |w.re|)) : ℝ) : ℂ) * Complex.I := by
          refine Complex.ext ?_ ?_
          · rw [Complex.sub_re, tw_re, sub_self, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
          · rw [Complex.sub_im, tw_im h1, mul_sub, mul_div_cancel₀ _ h2.ne']; simp
        rw [h3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h2, max_eq_right h2.le,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (ph_dist c _) h2.le
      · rw [tw_out h1, sub_self, norm_zero]; positivity
    show Tendsto (tw c) (𝓝 w₀) (𝓝 (tw c w₀))
    rw [tw_out h]
    have h1 : Tendsto (fun w : ℂ => 2 * max 0 (1 - |w.re|)) (𝓝 w₀) (𝓝 0) := by
      have : Continuous fun w : ℂ => 2 * max 0 (1 - |w.re|) :=
        continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_abs.comp Complex.continuous_re)))
      have h2 := this.tendsto w₀
      rwa [max_eq_left (by linarith), mul_zero] at h2
    have h2 := (squeeze_zero_norm hb h1).add (tendsto_id (x := 𝓝 w₀))
    simpa using h2

def twH (c : ℝ) : ℂ ≃ₜ ℂ where
  toFun := tw c
  invFun := tw (-c)
  left_inv := tw_neg c
  right_inv := fun w => by have := tw_neg (-c) w; rwa [neg_neg] at this
  continuous_toFun := continuous_tw c
  continuous_invFun := continuous_tw (-c)

/-- **The deck translation of the compactified log plane**, as a homeomorphism of the sphere. -/
def dk (j : ℤ) : Sph ≃ₜ Sph := (twH (fullTurn * j)).onePointCongr

theorem dk_pt (j : ℤ) (w : ℂ) : dk j (pt w) = pt (tw (fullTurn * j) w) := rfl

theorem dk_pole (j : ℤ) : dk j pole = pole := rfl

theorem dk_pk (j : ℤ) (z : ℂ) : dk j (pt (pk z)) = pt (pk (deck j z)) := by
  rw [dk_pt, tw_pk]; unfold deck; push_cast; rfl

theorem dk_vertex (j : ℤ) : dk j (pt (-1)) = pt (-1) ∧ dk j (pt 1) = pt 1 := by
  constructor <;> rw [dk_pt, tw_out (by simp)]

theorem exp_deck' (j : ℤ) (z : ℂ) : cexp (deck j z) = cexp z := N29_1.exp_deck j z

theorem exp_unpack_dk (j : ℤ) (x : Sph) : cexp (unpack (dk j x)) = cexp (unpack x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show cexp (unpack (dk j (pt w))) = cexp (unpack (pt w))
    by_cases h : w ∈ Diam
    · rw [← pk_unpk h, dk_pk, unpack_pk, unpack_pk, exp_deck']
    · rw [dk_pt, tw_notMem h]

theorem expPacked_dk (j : ℤ) (x : Sph) : expPacked (dk j x) = expPacked x := by
  obtain ⟨h1, h2⟩ := dk_vertex j
  have e1 : dk j x = pt (-1) ↔ x = pt (-1) := by
    conv_lhs => rw [← h1]
    exact (dk j).injective.eq_iff
  have e2 : dk j x = pt 1 ↔ x = pt 1 := by
    conv_lhs => rw [← h2]
    exact (dk j).injective.eq_iff
  unfold expPacked
  rw [exp_unpack_dk]
  by_cases a1 : x = pt (-1)
  · rw [ite_eq_left (e1.2 a1), ite_eq_left a1]
  · rw [ite_eq_right (mt e1.1 a1), ite_eq_right a1]
    by_cases a2 : x = pt 1
    · rw [ite_eq_left (e2.2 a2), ite_eq_left a2]
    · rw [ite_eq_right (mt e2.1 a2), ite_eq_right a2]

end Hom

/-! ### The translated lens -/

section Lns

variable {l : Lens} {j : ℤ}

/-- The translation of the log plane. -/
def dH (j : ℤ) : ℂ ≃ₜ ℂ := Homeomorph.addRight (fullTurn * j * Complex.I)

theorem dH_apply (j : ℤ) (w : ℂ) : dH j w = deck j w := rfl

/-- The lens on another sheet. -/
def dl (l : Lens) (j : ℤ) : Lens := ⟨⟨deck j '' points l.dom, (dH j).isOpenMap _ l.dom.isOpen⟩, dk j ∘ l.chart, l.turn⟩

theorem dom_dl (l : Lens) (j : ℤ) : points (dl l j).dom = deck j '' points l.dom := rfl

theorem room_dl (l : Lens) (j : ℤ) : (dl l j).room = dk j '' l.room := by
  show packed '' (deck j '' points l.dom) = dk j '' (packed '' points l.dom)
  rw [image_image, image_image]
  exact image_congr fun w _ => (dk_pk j w).symm

theorem project_dl (l : Lens) (j : ℤ) : (dl l j).project = l.project :=
  funext fun z => exp_unpack_dk j (l.chart (pt z))

theorem physical_dl (l : Lens) (j : ℤ) : (dl l j).physical = l.physical := by
  show cexp '' (deck j '' points l.dom) = cexp '' points l.dom
  rw [image_image]
  exact image_congr fun w _ => exp_deck' j w

theorem scaled_dl : (dl l j).scaled ↔ l.scaled := by
  unfold Lens.scaled
  rw [project_dl, physical_dl]

theorem chartAt_dl (l : Lens) (j : ℤ) (z : ℂ) : (dl l j).chartAt z = l.chartAt z :=
  funext fun x => congrArg (translate z) (expPacked_dk j (l.chart x))

theorem liftMap_dl (h : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : (dl l j).liftMap z = deck j (l.liftMap z) := by
  show unpack (dk j (l.chart (pt z))) = _
  rw [h.chart z hz, dk_pk, unpack_pk]

theorem H_sub : H ⊆ closure H \ {0} := fun z hz => ⟨subset_closure hz, by
  rintro rfl; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)⟩

theorem isRegion_dH {S : Set ℂ} (h : IsRegion (pt '' S)) (hS : IsOpen S) (j : ℤ) : IsRegion (pt '' (deck j '' S)) := by
  have := N29_8Prop.isRegion_shL h hS (-(fullTurn * j * Complex.I))
  have e : (fun w : ℂ => w - -(fullTurn * j * Complex.I)) = deck j := funext fun w => sub_neg_eq_add _ _
  rwa [e] at this

theorem valid_dl (hv : l.valid) (h : LiftOK l) (j : ℤ) : (dl l j).valid := by
  obtain ⟨⟨hH, hU, hbij, hcont, hdiff⟩, h2, h3, h4, h5⟩ := hv
  let T : Sph ≃ₜ Sph := (dH j).onePointCongr
  have hT : ∀ w, T (pt w) = pt (deck j w) := fun w => rfl
  have he : EqOn (pt ∘ unpack ∘ (dl l j).chart) (T ∘ (pt ∘ unpack ∘ l.chart)) half := by
    rintro _ ⟨z, hz, rfl⟩
    show pt ((dl l j).liftMap z) = T (pt (l.liftMap z))
    rw [liftMap_dl h (H_sub hz), hT]
  have hon : onSphere (dl l j).dom = T '' onSphere l.dom := by
    show pt '' (deck j '' points l.dom) = T '' (pt '' points l.dom)
    rw [image_image, image_image]; rfl
  refine ⟨⟨hH, isRegion_dH hU l.dom.isOpen j, ?_, ?_, ?_⟩, ?_, (dk j).continuous.comp_continuousOn h3, ?_, h5.1, ?_⟩
  · rw [hon]
    exact ((T.injective.injOn.bijOn_image).comp hbij).congr he.symm
  · exact (T.continuous.comp_continuousOn hcont).congr he
  · rintro z hz -
    obtain ⟨z', hz', e⟩ := hz
    obtain rfl : z' = z := OnePoint.coe_injective e
    have h6 : DifferentiableAt ℂ l.liftMap z' := hdiff z' ⟨z', hz', rfl⟩ (OnePoint.coe_ne_infty _)
    have h7 : (dl l j).liftMap =ᶠ[𝓝 z'] fun w => deck j (l.liftMap w) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw
      exact liftMap_dl h (H_sub hw)
    exact (h6.add_const _).congr_of_eventuallyEq h7
  · intro x hx
    obtain ⟨w, hw, e⟩ := h2 hx
    exact ⟨deck j w, mem_image_of_mem _ hw, by rw [show (dl l j).chart x = dk j (l.chart x) from rfl, ← e]; exact (dk_pk j w).symm⟩
  · rw [room_dl, ← (dk j).image_closure]
    exact ((dk j).injective.injOn.bijOn_image).comp h4
  · intro z hz w hw hzw
    have h6 := h5.2 z hz w hw hzw
    rw [liftMap_dl h hz, liftMap_dl h hw, show deck j (l.liftMap w) - deck j (l.liftMap z) = l.liftMap w - l.liftMap z by unfold deck; ring]
    exact h6

/-! ### The walls -/

theorem arc_deck {f g : ℝ → ℂ} (h : g = deck j ∘ f) (t : ℝ) : pt (lineArc g t) = dk j (pt (lineArc f t)) := by
  by_cases h0 : t ≤ 0
  · rw [lineArc, lineArc, ite_eq_left h0, ite_eq_left h0, (dk_vertex j).1]
  · by_cases h1 : 1 ≤ t
    · rw [lineArc, lineArc, ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, ite_eq_left h1, (dk_vertex j).2]
    · have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h0, not_le.1 h1⟩
      rw [lineArc_mid ht, lineArc_mid ht, dk_pk, h]; rfl

theorem wall_dl (hv : l.valid) {a a' : Passage} (ha : ProperLine a.pos) (ha' : ProperLine a'.pos) (e : a'.pos = deck j ∘ a.pos)
    {s : Side} (hp : a.packedLine.precedes l.entry l.exit)
    (hb : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    a'.packedLine.precedes (dl l j).entry (dl l j).exit ∧
      (a'.packedLine.between (dl l j).entry (dl l j).exit).openTrace = bank (dl l j).chart s := by
  obtain ⟨s₀, s₁, h0, h01, h1, hen, hex, hbk⟩ := wall_times ha (entry_ne_exit hv) hp hb
  have m0 : s₀ ∈ Icc (0 : ℝ) 1 := ⟨h0, h01.le.trans h1⟩
  have m1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h01.le, h1⟩
  have e1 : (dl l j).entry = pt (lineArc a'.pos s₀) := by rw [arc_deck e, ← hen]; rfl
  have e2 : (dl l j).exit = pt (lineArc a'.pos s₁) := by rw [arc_deck e, ← hex]; rfl
  rw [e1, e2]
  refine ⟨(precedes_iff ha' m0 m1).2 h01.le, ?_⟩
  rw [(between_eq ha' m0 m1 h01).2]
  unfold bank at hbk ⊢
  rw [show (dl l j).chart = dk j ∘ l.chart from rfl, image_comp, hbk, image_image, image_image, image_image]
  exact image_congr fun t _ => arc_deck e t

/-- **A lens of two proper lines, on another sheet.** -/
theorem incident_dl {a a' c c' : Passage} (ha : ProperLine a.pos) (ha' : ProperLine a'.pos) (hc : ProperLine c.pos)
    (hc' : ProperLine c'.pos) (ea : a'.pos = deck j ∘ a.pos) (ec : c'.pos = deck j ∘ c.pos) (h : l.incident a c) :
    LiftOK l ∧ (dl l j).incident a' c' := by
  obtain ⟨hv, hC, hw⟩ := h
  have hok := (exists_walls ha hc hv hw).1
  obtain ⟨a1, a2⟩ := wall_dl hv ha ha' ea hw.1 hw.2.2.1
  obtain ⟨c1, c2⟩ := wall_dl hv hc hc' ec hw.2.1 hw.2.2.2
  refine ⟨hok, valid_dl hv hok j, ?_, a1, c1, a2, c2⟩
  have hg : a'.gapRegion c' = dH j '' a.gapRegion c := by
    have h1 := fun z => (sides_translate ha ha' (w := fullTurn * j * Complex.I) (by rw [ea, range_comp]; rfl) z).1
    have h2 := fun z => (sides_translate hc hc' (w := fullTurn * j * Complex.I) (by rw [ec, range_comp]; rfl) z).2
    ext z
    constructor
    · intro hz
      refine ⟨(dH j).symm z, ⟨(h1 _).1 ?_, (h2 _).1 ?_⟩, (dH j).apply_symm_apply z⟩
      · show dH j ((dH j).symm z) ∈ _; rw [Homeomorph.apply_symm_apply]; exact hz.1
      · show dH j ((dH j).symm z) ∈ _; rw [Homeomorph.apply_symm_apply]; exact hz.2
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(h1 w).2 hw.1, (h2 w).2 hw.2⟩
  rw [hg]
  exact N30_1ExteriorNormalization.isComp_image_equiv hC (dH j).toEquiv (dH j).continuous.continuousOn (dH j).symm.continuous.continuousOn

theorem agrees_dl (h : LiftOK l) {a a' : Passage} (ea : a'.pos = deck j ∘ a.pos) (eI : a'.I = a.I) (eg : a'.arg = a.arg) {e : Side}
    (ha : l.agrees a e) : (dl l j).agrees a' e := by
  have hm : ∀ {x : ℝ}, x ∈ e.ray → (x : ℂ) ∈ closure H \ {0} := fun {x} hx => ⟨ofReal_clH x, by
    have : x ≠ 0 := by
      cases e
      · exact (mem_ray.2.1 hx).ne
      · exact (mem_ray.1.1 hx).ne'
    simpa using this⟩
  have hd : ∀ {v w : ℂ}, deck j v = deck j w → v = w := fun h => add_right_cancel h
  intro s hs t ht hst x hx y hy h1 h2
  rw [liftMap_dl h (hm hx), ea] at h1
  rw [liftMap_dl h (hm hy), ea] at h2
  rw [eg]
  exact ha s (eI ▸ hs) t (eI ▸ ht) hst x hx y hy (hd h1) (hd h2)

end Lns

end IGBlueprint.Lib.N36_2Fin
