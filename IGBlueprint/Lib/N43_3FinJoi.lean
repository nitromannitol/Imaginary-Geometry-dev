import IGBlueprint.Lib.N43_3FinPosDefs
import IGBlueprint.Lib.N43_3FinChoWrd
import IGBlueprint.Lib.N4_1PartsCurve
import IGBlueprint.Lib.PathLimitMeas
import IGBlueprint.Lib.N7_3FinJoin

/-!
# Node 43.3: the two arcs together

`joinAt : JoinAt`. The chart of the slit takes `η s`, `s ∈ [0, t]`, to `Φ (preC l (η s))`. This is the landing point for `s = 0`, a
point of the half-plane off the first arc, or a real point other than `0` and the landing point: positive before `t`,
negative at `t` (`Val`, `val`). So the image is simple and meets the first arc only at the landing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open scoped NNReal ENNReal
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_3Fin.Joi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin.Cho

variable {a : ArmInput} {l : ArmSlit} {Φ : ℂ → ℂ} {τ : ℂ → ℝ}

/-! ### The path of the stopped stage -/

/-- The path of a stopped stage is the segment. -/
theorem path_eq {y : Stage} (hc : Continuous y.η) (t : ℝ≥0) :
    (RootData.stopped y t).path = Curve.ofRaw (N4_1Parts.segRaw y hc t) := by
  have hg := PathLimitMeas.stopped_good hc t
  rw [PathMeasurable.path_eq_raw hg, N4_1Parts.ofRaw_raw_of_end (S := t) hg rfl fun s hs => ?_]
  · refine N1_2.ofFun_eq_ofRaw fun u => ?_
    show pt (y.η ((t : ℝ) * u).toNNReal) = pt (y.η (min t ((t : ℝ) * u).toNNReal))
    rw [min_eq_right]
    exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2)
  · show y.η (min t s) = y.η (min t t)
    rw [min_eq_left hs, min_self]

theorem path_facts {y : Stage} (hc : Continuous y.η) {t : ℝ≥0} (ht : 0 < t) (hi : InjOn y.η (Icc 0 t)) :
    (RootData.stopped y t).path.Simple ∧ (RootData.stopped y t).path.start = pt (y.η 0) ∧
    (RootData.stopped y t).path.finish = pt (y.η t) ∧
    (RootData.stopped y t).path.trace = (fun s => pt (y.η s)) '' Icc 0 t := by
  have ht' : (0 : ℝ) < t := ht
  have hm : ∀ u : unitInterval, ((t : ℝ) * u).toNNReal ∈ Icc 0 t := fun u =>
    ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2)⟩
  rw [path_eq hc]
  refine ⟨N4_5B.simple_ofRaw fun u v e => ?_, ?_, ?_, ?_⟩
  · have h1 := hi (hm u) (hm v) (OnePoint.coe_injective e)
    have h2 := (Real.toNNReal_eq_toNNReal_iff (mul_nonneg ht'.le u.2.1) (mul_nonneg ht'.le v.2.1)).1 h1
    exact Subtype.ext (mul_left_cancel₀ ht'.ne' h2)
  · rw [N4_3Rep.start_ofRaw]
    show pt (y.η ((t : ℝ) * (0 : ℝ)).toNNReal) = _
    rw [mul_zero, Real.toNNReal_zero]
  · rw [N4_3Rep.finish_ofRaw]
    show pt (y.η ((t : ℝ) * (1 : ℝ)).toNNReal) = _
    rw [mul_one, Real.toNNReal_coe]
  · rw [N19_2.trace_ofRaw]
    ext p
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, hm u, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      have hs' : (s : ℝ) ≤ t := hs.2
      refine ⟨⟨s / t, div_nonneg s.coe_nonneg ht'.le, (div_le_one ht').2 hs'⟩, ?_⟩
      show pt (y.η ((t : ℝ) * (s / t : ℝ)).toNNReal) = _
      rw [mul_div_cancel₀ _ ht'.ne', Real.toNNReal_coe]

/-! ### The chart -/

/-- The point of the slit chart above `z`. -/
def preC (l : ArmSlit) (z : ℂ) : ℂ := l.opening + (l.q - z)⁻¹

theorem preC_real (x : ℝ) : preC l x = ((pre l x : ℝ) : ℂ) := by unfold preC pre; push_cast; rfl

theorem preC_im (z : ℂ) : (preC l z).im = z.im / Complex.normSq (l.q - z) := by
  unfold preC; simp [Complex.inv_im]

theorem preC_Hbar {z : ℂ} (hz : z ∈ Hbar) : preC l z ∈ Hbar := by
  show 0 ≤ (preC l z).im
  rw [preC_im]; exact div_nonneg hz (Complex.normSq_nonneg _)

theorem ne_q {z : ℂ} (hz : z ∈ H) : (l.q : ℂ) - z ≠ 0 := fun e => by
  have h1 : 0 < z.im := hz
  rw [← sub_eq_zero.1 e] at h1; simp at h1

theorem preC_H {z : ℂ} (hz : z ∈ H) : preC l z ∈ H := by
  show 0 < (preC l z).im
  rw [preC_im]; exact div_pos hz (Complex.normSq_pos.2 (ne_q hz))

theorem preC_inj {z w : ℂ} (e : preC l z = preC l w) : z = w :=
  sub_right_injective (inv_injective (add_right_injective _ e))

theorem chart_pt (hf : ∀ z ∈ Hbar, l.f (pt z) = pt (Φ z)) {z : ℂ} (hz : z ∈ Hbar) (hq : z ≠ l.q) :
    l.chart (pt z) = pt (Φ (preC l z)) := by
  have h1 : l.invM (pt z) = pt (preC l z) := by
    show translate l.opening (exchange (pt (z + -(l.q : ℂ)))) = _
    rw [N6_3.exchange_pt (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hq)]
    show pt (-(z + -(l.q : ℂ))⁻¹ + l.opening) = _
    congr 1
    unfold preC
    rw [← inv_neg, add_comm]; congr 2; ring
  show l.f (l.invM (pt z)) = _
  rw [h1, hf _ (preC_Hbar hz)]

/-! ### The values on the chord -/

/-- What the chart does with the point `z` of the chord at the time `s`. -/
def Val (a : ArmInput) (l : ArmSlit) (Φ : ℂ → ℂ) (t s : ℝ≥0) (z : ℂ) : Prop :=
  (s = 0 ∧ Φ (preC l z) = a.x) ∨ (0 < s ∧ s < t ∧ z ∈ H ∧ Φ (preC l z) ∈ H \ a.first.finiteTrace) ∨
    ∃ x r : ℝ, 0 < s ∧ z = x ∧ x ≠ l.q ∧ Φ (preC l z) = r ∧ (pre l x < 0 ∨ l.other < pre l x) ∧ r ≠ a.x ∧ r ≠ 0 ∧
      (s < t → 0 < r) ∧ (s = t → r < 0)

theorem val (P : Pln a Φ τ l.opening l.seed l.other) (h : Arc a) {y : Stage} {S : Finset ℝ} {t : ℝ≥0}
    (hR : Reaches y (l.M l.other) l.q S t) {s : ℝ≥0} (hs : s ∈ Icc 0 t) : Val a l Φ t s (y.η s) := by
  have hq := q_pos P
  have hreal : ∀ x : ℝ, (pre l x < 0 ∨ l.other < pre l x) → Φ (preC l x) = ((Φ (pre l x)).re : ℂ) := fun x hx => by
    rw [preC_real]
    refine Complex.ext (by rw [Complex.ofReal_re]) ?_
    rw [Complex.ofReal_im]
    rcases hx with hx | hx
    · exact (P.realL _ hx.le).1
    · exact (P.realR _ hx.le).1
  rcases hs.1.eq_or_lt with h0 | h0
  · refine .inl ⟨h0.symm, ?_⟩
    have e : pre l 0 = 0 := by unfold pre ArmSlit.q; rw [sub_zero, ← inv_neg, inv_inv]; ring
    rw [← h0, hR.zero, ← Complex.ofReal_zero, preC_real, e, P.at0]
  rcases hs.2.eq_or_lt with h1 | h1
  · obtain ⟨⟨-, x, hx, e⟩, -⟩ := hR.least
    have hb := hR.beyond
    rw [← e, Complex.ofReal_re] at hb
    have hp := pre_top hb
    have hneg := re_top P h.pos hp
    have hx' : pre l x < 0 := hp.trans P.opn
    refine .inr (.inr ⟨x, _, h0, by rw [h1, ← e], hb.ne', by rw [h1, ← e]; exact hreal x (.inl hx'), .inl hx', ?_, hneg.ne, ?_, ?_⟩)
    · exact (hneg.trans h.pos).ne
    · exact fun h2 => absurd h1 h2.ne
    · exact fun _ => hneg
  · rcases hR.before s ⟨h0, h1⟩ with hz | ⟨x, e, hx⟩
    · exact .inr (.inl ⟨h0, h1, hz, P.conf.2.mapsTo (preC_H hz)⟩)
    · rw [e]
      rcases hx with hx | hx
      · obtain ⟨p1, p2⟩ := pre_neg P hx
        have hr := re_low P h.pos p1 p2
        exact .inr (.inr ⟨x, _, h0, rfl, (hx.trans hq).ne, hreal x (.inl p2), .inl p2, (P.ltL _ p2).ne, hr.ne',
          fun _ => hr, fun h2 => absurd h2 h1.ne⟩)
      · have p1 := pre_far hx.1 hx.2
        have hr := P.ltR _ p1
        exact .inr (.inr ⟨x, _, h0, rfl, hx.2.ne, hreal x (.inr p1), .inr p1, hr.ne', (h.pos.trans hr).ne',
          fun _ => h.pos.trans hr, fun h2 => absurd h2 h1.ne⟩)

theorem Val.mem {t s : ℝ≥0} {z : ℂ} (P : Pln a Φ τ l.opening l.seed l.other) (h : Val a l Φ t s z) (h0 : s = 0 → z = 0) :
    z ∈ Hbar ∧ z ≠ l.q := by
  rcases h with ⟨e, -⟩ | ⟨-, -, hz, -⟩ | ⟨x, r, -, rfl, hx, -⟩
  · rw [h0 e]
    exact ⟨by show (0 : ℝ) ≤ (0 : ℂ).im; simp, by exact_mod_cast (q_pos P).ne⟩
  · exact ⟨le_of_lt (show 0 < z.im from hz), fun e => ne_q (l := l) hz (by rw [e, sub_self])⟩
  · exact ⟨ofReal_Hbar x, by exact_mod_cast hx⟩

theorem not_real {z : ℂ} {r : ℝ} (hz : z ∈ H) (e : z = r) : False := by
  have h1 : 0 < z.im := hz
  rw [e] at h1; simp at h1

/-- Two points of the chord with the same value agree. -/
theorem val_inj (P : Pln a Φ τ l.opening l.seed l.other) {t s s' : ℝ≥0} {z z' : ℂ} (h : Val a l Φ t s z)
    (h' : Val a l Φ t s' z') (h0 : s = 0 → z = 0) (h0' : s' = 0 → z' = 0) (e : Φ (preC l z) = Φ (preC l z')) : z = z' := by
  rcases h with ⟨h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨x, r, -, rfl, -, h2, -, h3, -⟩ <;>
    rcases h' with ⟨k1, k2⟩ | ⟨-, -, k1, k2⟩ | ⟨x', r', -, rfl, -, k2, -, k3, -⟩
  · rw [h0 h1, h0' k1]
  · exact (not_real k2.1 (e.symm.trans h2)).elim
  · exact absurd (by exact_mod_cast k2.symm.trans (e.symm.trans h2)) k3
  · exact (not_real h2.1 (e.trans k2)).elim
  · exact preC_inj (P.conf.2.injOn (preC_H h1) (preC_H k1) e)
  · exact (not_real h2.1 (e.trans k2)).elim
  · exact absurd (by exact_mod_cast h2.symm.trans (e.trans k2)) h3
  · exact (not_real k2.1 (e.symm.trans h2)).elim
  · have h5 : pre l x = pre l x' := P.injO r (by simp) (by exact_mod_cast h3) _ _ (by rw [← preC_real, h2])
      (by rw [← preC_real, ← e, h2])
    rw [← M_pre (l := l) (t := x), h5, M_pre]

/-- **The chord does not land at a break or at a point of `extra`.** -/
theorem val_avoid (P : Pln a Φ τ l.opening l.seed l.other) (h : Arc a) (hf : ∀ z ∈ Hbar, l.f (pt z) = pt (Φ z))
    {extra : Finset ℝ} (hx : a.x ∉ extra) {t s : ℝ≥0} {z : ℂ} (hv : Val a l Φ t s z)
    (hS : 0 < s → ∀ x ∈ joinSet l a.w extra, z ≠ (x : ℂ)) {b : ℝ} (hb : b ∈ a.w.breaks ∪ extra) : Φ (preC l z) ≠ b := by
  intro e
  have hne : b ≠ a.x := by
    rintro rfl
    rcases Finset.mem_union.1 hb with hb | hb
    exacts [h.off hb, hx hb]
  rcases hv with ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨x, r, hs, rfl, -, h2, ho, -⟩
  · exact hne (by exact_mod_cast e.symm.trans h2)
  · exact not_real h2.1 e
  · have hex : ∃ r : ℝ, (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt b :=
      ⟨pre l x, ho, (hf _ (ofReal_Hbar _)).trans (congrArg pt (by rw [← preC_real, e]))⟩
    have hsp := Classical.epsilon_spec hex
    have hj : Classical.epsilon (fun r : ℝ => (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt b) = pre l x :=
      P.injO b (by simp) (by exact_mod_cast hne) _ _ (OnePoint.coe_injective ((hf _ (ofReal_Hbar _)).symm.trans hsp.2))
        (by rw [← preC_real, e])
    refine hS hs x (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, hb, ?_⟩)) rfl
    show l.M (Classical.epsilon _) = x
    rw [hj, M_pre]

end IGBlueprint.Lib.N43_3Fin.Joi

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

open Joi Cho in
/-- **The two arcs together** (deterministic), with the explicit set of avoided points. -/
theorem joinAt : JoinAt := by
  intro a extra _ h hx hl hv hr t hR
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  set l := a.slit with hldef
  set y := l.stage a with hy
  have hhit : l.hit a = t := hR.least.csInf_eq
  have ht := hR.pos
  have hV : ∀ s ∈ Icc 0 t, Val a l Φ t s (y.η s) := fun s hs => val P h hR hs
  have h0 : ∀ s : ℝ≥0, s = 0 → y.η s = 0 := fun s e => by rw [e]; exact hR.zero
  have hm : ∀ s ∈ Icc 0 t, y.η s ∈ Hbar ∧ y.η s ≠ l.q := fun s hs => (hV s hs).mem P (h0 s)
  have hch : ∀ s ∈ Icc 0 t, l.chart (pt (y.η s)) = pt (Φ (preC l (y.η s))) := fun s hs =>
    chart_pt hf (hm s hs).1 (hm s hs).2
  obtain ⟨c1, c2, c3, c4⟩ := path_facts hR.cont ht hR.inj
  have h0t : (0 : ℝ≥0) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have htt : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  set K : Set Sph := (fun s => pt (y.η s)) '' Icc 0 t with hK
  have hKc : IsCompact K := isCompact_Icc.image (OnePoint.continuous_coe.comp hR.cont)
  have hcont : ContinuousOn l.chart K := by
    have h1 : ContinuousOn (fun z : ℂ => pt (Φ (preC l z))) {z | z ∈ Hbar ∧ z ≠ l.q} := by
      refine OnePoint.continuous_coe.comp_continuousOn (P.cont.comp ?_ fun z hz => preC_Hbar hz.1)
      exact continuousOn_const.add ((continuousOn_const.sub continuousOn_id).inv₀ fun z hz => sub_ne_zero.2 (Ne.symm hz.2))
    rintro _ ⟨s, hs, rfl⟩
    have h2 : ContinuousOn (fun p : Sph => pt (Φ (preC l (value p)))) (pt '' {z | z ∈ Hbar ∧ z ≠ l.q}) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ContinuousWithinAt.comp (g := fun z : ℂ => pt (Φ (preC l z))) (t := {z | z ∈ Hbar ∧ z ≠ l.q}) (h1 z hz)
        (N59_2Fin.continuousAt_value' (OnePoint.coe_ne_infty z)).continuousWithinAt ?_
      rintro _ ⟨w, hw, rfl⟩; exact hw
    have h3 : K ⊆ pt '' {z | z ∈ Hbar ∧ z ≠ l.q} := by rintro _ ⟨u, hu, rfl⟩; exact ⟨_, hm u hu, rfl⟩
    refine ((h2.mono h3).congr ?_) _ ⟨s, hs, rfl⟩
    rintro _ ⟨u, hu, rfl⟩; exact hch u hu
  have hinj : InjOn l.chart K := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ e
    have e' : l.chart (pt (y.η s)) = l.chart (pt (y.η s')) := e
    rw [hch s hs, hch s' hs'] at e'
    exact congrArg pt (val_inj P (hV s hs) (hV s' hs') (h0 s) (h0 s') (OnePoint.coe_injective e'))
  have htail : l.tail a = (RootData.stopped y t).path.map l.chart := by
    show (RootData.stopped (l.stage a) (l.hit a)).path.map l.chart = _
    rw [hhit]
  obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' hKc c4.subset hcont
  have hts : (l.tail a).Simple := by rw [htail]; exact N59_2Fin.simple_map' hKc c1 c4.subset hcont hinj
  rw [← htail] at m1 m2 m3
  have hx0 : Φ (preC l (y.η 0)) = a.x := by
    rcases hV 0 h0t with ⟨-, e⟩ | ⟨h1, -⟩ | ⟨_, _, h1, -⟩
    exacts [e, absurd h1 (lt_irrefl _), absurd h1 (lt_irrefl _)]
  have hst : (l.tail a).start = a.first.finish := by rw [m1, c2, hch 0 h0t, hx0, h.finish]; rfl
  have htr : (l.tail a).trace = (fun s => pt (Φ (preC l (y.η s)))) '' Icc 0 t := by
    rw [m3, c4, image_image]; exact image_congr hch
  -- the end
  obtain ⟨X, r, -, hX, hXq, hr1, -, -, -, -, hrt⟩ : ∃ X r : ℝ, 0 < t ∧ y.η t = X ∧ X ≠ l.q ∧ Φ (preC l (y.η t)) = r ∧
      (pre l X < 0 ∨ l.other < pre l X) ∧ r ≠ a.x ∧ r ≠ 0 ∧ (t < t → 0 < r) ∧ (t = t → r < 0) := by
    rcases hV t htt with ⟨h1, -⟩ | ⟨-, h1, -⟩ | h1
    exacts [absurd h1 ht.ne', absurd h1 (lt_irrefl _), h1]
  have hrn := hrt rfl
  have hre : l.realAt (y.η t).re = r := by
    rw [hX, Complex.ofReal_re, realAt_eq hf hXq, ← preC_real, ← hX, hr1, Complex.ofReal_re]
  have hfin : (l.tail a).finish = realPt r := by rw [m2, c3, hch t htt, hr1]; rfl
  have hj : a.first.finish = (l.tail a).start := hst.symm
  have hd : ∀ p ∈ a.first.trace, p ∈ (l.tail a).trace → p = (l.tail a).start := by
    intro p hp hp'
    rw [hst, h.finish]
    rw [htr] at hp'
    obtain ⟨s, hs, rfl⟩ := hp'
    rcases hV s hs with ⟨-, e⟩ | ⟨-, -, -, h2⟩ | ⟨x, u, -, -, -, h2, -⟩
    · show pt _ = _; rw [e]; rfl
    · exact absurd hp h2.2
    · rcases h.cases hp with h3 | ⟨w, hw, h3⟩
      · exact h3
      · exact (not_real hw ((OnePoint.coe_injective h3).trans h2)).elim
  have hsim := N7_3Fin.simple_join hj h.simple hts hd
  have hJ := N7_3Fin.trace_join hj
  refine ⟨hl, hv, hr, hhit ▸ hR.least, hhit ▸ ht, hhit ▸ hR.beyond, hst, ?_, ?_, hsim, ?_, ?_⟩
  · rw [hhit, hre]; exact hfin
  · rw [hhit, hre]; exact hrn
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
    have hne : (a.first.join (l.tail a)).run u ≠ realPt r := fun e => by
      have e1 : (a.first.join (l.tail a)).finish = realPt r := (join_finish hj).trans hfin
      exact hu.2.ne (hsim hu' ⟨zero_le_one, le_rfl⟩ (e.trans e1.symm))
    have hmem : (a.first.join (l.tail a)).run u ∈ a.first.trace ∪ (l.tail a).trace := hJ ▸ ⟨u, hu', rfl⟩
    have hray : ∀ x : ℝ, 0 < x → realPt x ∈ Side.right.physicalRay := fun x hx =>
      ⟨x, by show 0 < Side.sign .right * x; simpa [Side.sign] using hx, rfl⟩
    rcases hmem with hp | hp
    · rcases h.cases hp with e | hp
      · rw [e]; exact .inr (hray _ h.pos)
      · exact .inl hp
    · rw [htr] at hp
      obtain ⟨s, hs, e⟩ := hp
      rw [← e] at hne ⊢
      rcases hV s hs with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ | ⟨x, v, -, -, -, h1, -, -, -, h2, -⟩
      · refine .inr ?_; show pt _ ∈ _; rw [h1]; exact hray _ h.pos
      · exact .inl ⟨_, h1.1, rfl⟩
      · rcases hs.2.eq_or_lt with h3 | h3
        · exact absurd (by show pt _ = _; rw [h3, hr1]; rfl) hne
        · refine .inr ?_; show pt _ ∈ _; rw [h1]; exact hray _ (h2 h3)
  · rw [Set.disjoint_left, hJ]
    rintro p (hp | hp) (hq | ⟨b, hb, rfl⟩)
    · rcases h.cases hp with e | ⟨w, -, e⟩
      · exact OnePoint.coe_ne_infty _ (e.symm.trans hq)
      · exact OnePoint.coe_ne_infty _ (e.trans hq)
    · rcases h.cases hp with e | ⟨w, hw, e⟩
      · have e1 : b = a.x := realPt_injective e
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with h1 | h1
        · exact h.off (e1 ▸ h1)
        · exact hx (e1 ▸ h1)
      · exact not_real hw (OnePoint.coe_injective e)
    · rw [htr] at hp
      obtain ⟨s, -, e⟩ := hp
      exact OnePoint.coe_ne_infty _ (e.trans hq)
    · rw [htr] at hp
      obtain ⟨s, hs, e⟩ := hp
      exact val_avoid P h hf hx (hV s hs) (hR.avoids s hs) (Finset.mem_coe.1 hb) (OnePoint.coe_injective e)

end IGBlueprint.Lib.N43_3Fin
