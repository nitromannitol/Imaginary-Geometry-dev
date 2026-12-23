import IGBlueprint.Lib.N11_4CardMVisit
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N11_4CupMass
import IGBlueprint.Lib.N11_1FinOneSeg
import IGBlueprint.Lib.N12_1FinJ
import IGBlueprint.Lib.N10_9FinMod
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N47_2FinLawDrw
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N14_1RecordRead

/-!
# Node 11.4: what a curve takes from a curve with the same visits near an end

Two half chords `y₁`, `y₂` which share all their visits to the neighbourhood `e.near (d - 40 L)` of an
end satisfy the same local label test at the height `d`, and one of them has a prefix without a wall
interval which holds all its visits as soon as the other one has.  This carries the two clauses of
the side test read on the shield over to the first walk.
-/

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-- Two simple curves from a point of `Z` to a common point outside which share their visits to `Z`
match in order there. -/
theorem orderedMatch_of_sameEndVisits {Z : Region} (hZ : IsOpen Z) {a b : Curve} (ha : a.Simple)
    (hb : b.Simple) (h0 : a.run 0 ∈ Z) (h1 : a.run 1 = b.run 1) (h : SameEndVisits Z a b) :
    OrderedMatch Z a b := by
  obtain ⟨a1, b1, eq⟩ := (sameEndVisits_iff hZ ha hb).1 h
  have oa : ∀ u ∈ Icc (lastIn Z a) 1, a.run u ∉ Z := fun u hu => after_lastIn hZ a1 hu
  have ob : ∀ u ∈ Icc (lastIn Z b) 1, b.run u ∉ Z := fun u hu => after_lastIn hZ b1 hu
  have hp := lastIn_mem Z a
  have hq := lastIn_mem Z b
  set p := lastIn Z a with hpdef
  set q := lastIn Z b with hqdef
  have p0 : 0 < p := lt_of_le_of_ne hp.1 fun k => oa 0 ⟨k.ge, zero_le_one⟩ h0
  have fin : ∀ (c : Curve) (r : ℝ), (c.part 0 r).finish = c.run r ∧ (c.part 0 r).start = c.run 0 := by
    intro c r
    rw [N4_5B.part_eq, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw]
    constructor
    · show c.run (0 + (r - 0) * ((1 : unitInterval) : ℝ)) = c.run r
      simp
    · show c.run (0 + (r - 0) * ((0 : unitInterval) : ℝ)) = c.run 0
      simp
  have fe : a.run p = b.run q := by rw [← (fin a p).1, eq, (fin b q).1]
  have se : a.run 0 = b.run 0 := by rw [← (fin a p).2, eq, (fin b q).2]
  have zi : (0 : ℝ) ∈ unitInterval := unitInterval.zero_mem
  have oi : (1 : ℝ) ∈ unitInterval := unitInterval.one_mem
  have q0 : 0 < q := lt_of_le_of_ne hq.1 fun k => by
    rw [← k, ← se] at fe
    exact p0.ne' (ha hp zi fe)
  have p1 : p = 1 → q = 1 := fun k => by
    rw [k, h1] at fe
    exact (hb oi hq fe).symm
  have q1 : q = 1 → p = 1 := fun k => by
    rw [k, ← h1] at fe
    exact ha hp oi fe
  have inj : ∀ (c : Curve), c.Simple → ∀ r, 0 < r → r ≤ 1 →
      InjOn (N4_5B.partP c 0 r) {u : unitInterval | (u : ℝ) < 1} := fun c hc r r0 r1 =>
    (N4_5B.partP_inj hc le_rfl r0 r1).injOn
  have raw : Curve.ofRaw (N4_5B.partP a 0 p) = Curve.ofRaw (N4_5B.partP b 0 q) := by
    rw [← N4_5B.part_eq, ← N4_5B.part_eq, eq]
  obtain ⟨g, hg⟩ := N11_1FinOne.exists_clock (inj a ha p p0 hp.2) (inj b hb q q0 hq.2) raw
  have clk : ∀ s : unitInterval, a.run (p * s) = b.run (q * (g s : ℝ)) := by
    intro s
    have h := hg s
    change a.run (0 + (p - 0) * s) = b.run (0 + (q - 0) * (g s : ℝ)) at h
    simpa using h
  rcases hp.2.lt_or_eq with plt | peq
  swap
  · have qeq := p1 peq
    refine ⟨g, fun t _ => ?_⟩
    have h := clk t
    rw [peq, qeq, one_mul, one_mul, N17_2Chart.run_coe, N17_2Chart.run_coe] at h
    exact h
  have qlt : q < 1 := lt_of_le_of_ne hq.2 fun k => plt.ne (q1 k)
  set G : ℝ → ℝ := fun x => (g (projIcc 0 1 zero_le_one x) : ℝ) with hG
  have Gm : ∀ x y, x ∈ unitInterval → y ∈ unitInterval → x < y → G x < G y := by
    intro x y hx hy hxy
    simp only [hG, projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy]
    exact Subtype.coe_lt_coe.2 (g.strictMono (Subtype.mk_lt_mk.2 hxy))
  have G01 : ∀ x, G x ∈ unitInterval := fun x => (g _).2
  have div : ∀ t ∈ unitInterval, t ≤ p → t / p ∈ unitInterval := fun t ht tp =>
    ⟨div_nonneg ht.1 p0.le, (div_le_one p0).2 tp⟩
  set φ : ℝ → ℝ := fun t =>
    if t ≤ p then q * G (t / p) else q + (t - p) * ((1 - q) / (1 - p)) with hφ
  have sl : 0 < (1 - q) / (1 - p) := div_pos (by linarith) (by linarith)
  have low : ∀ t, t ≤ p → φ t = q * G (t / p) := fun t ht => if_pos ht
  have high : ∀ t, p < t → φ t = q + (t - p) * ((1 - q) / (1 - p)) := fun t ht =>
    if_neg (not_le.2 ht)
  have top : (1 - p) * ((1 - q) / (1 - p)) = 1 - q := mul_div_cancel₀ _ (by linarith)
  have lowle : ∀ t, t ≤ p → φ t ≤ q := fun t ht => by
    rw [low t ht]
    exact mul_le_of_le_one_right q0.le (G01 _).2
  have highlt : ∀ t, p < t → q < φ t := fun t ht => by
    rw [high t ht]
    have := mul_pos (sub_pos.2 ht) sl
    linarith
  have mem : ∀ t ∈ unitInterval, φ t ∈ unitInterval := by
    intro t ht
    rcases le_or_gt t p with tp | tp
    · refine ⟨?_, (lowle t tp).trans hq.2⟩
      rw [low t tp]
      exact mul_nonneg q0.le (G01 _).1
    · refine ⟨q0.le.trans (highlt t tp).le, ?_⟩
      rw [high t tp]
      have := mul_le_mul_of_nonneg_right (show t - p ≤ 1 - p by linarith [ht.2]) sl.le
      linarith
  have mono : StrictMonoOn φ unitInterval := by
    intro s hs t ht st
    rcases le_or_gt t p with tp | tp
    · have sp := st.le.trans tp
      rw [low s sp, low t tp]
      exact mul_lt_mul_of_pos_left (Gm _ _ (div s hs sp) (div t ht tp)
        (div_lt_div_of_pos_right st p0)) q0
    · rcases le_or_gt s p with sp | sp
      · exact (lowle s sp).trans_lt (highlt t tp)
      · rw [high s sp, high t tp]
        have := mul_lt_mul_of_pos_right (show s - p < t - p by linarith) sl
        linarith
  have surj : ∀ v ∈ unitInterval, ∃ t ∈ unitInterval, φ t = v := by
    intro v hv
    rcases le_or_gt v q with vq | vq
    · have m : v / q ∈ unitInterval := ⟨div_nonneg hv.1 q0.le, (div_le_one q0).2 vq⟩
      set w : unitInterval := g.symm ⟨v / q, m⟩ with hw
      have tp : p * (w : ℝ) ≤ p := mul_le_of_le_one_right p0.le w.2.2
      refine ⟨p * w, ⟨mul_nonneg p0.le w.2.1, tp.trans hp.2⟩, ?_⟩
      rw [low _ tp, mul_div_cancel_left₀ _ p0.ne']
      have : G w = v / q := by
        simp only [hG, projIcc_val, hw, OrderIso.apply_symm_apply]
      rw [this, mul_div_cancel₀ _ q0.ne']
    · set t := p + (v - q) * ((1 - p) / (1 - q)) with ht
      have sl' : 0 < (1 - p) / (1 - q) := div_pos (by linarith) (by linarith)
      have pt : p < t := by
        have := mul_pos (sub_pos.2 vq) sl'
        linarith
      have t1 : t ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right (show v - q ≤ 1 - q by linarith [hv.2]) sl'.le
        rw [mul_div_cancel₀ _ (by linarith : (1:ℝ) - q ≠ 0)] at h
        linarith
      refine ⟨t, ⟨p0.le.trans pt.le, t1⟩, ?_⟩
      rw [high t pt, ht]
      have : (1:ℝ) - p ≠ 0 := by linarith
      have : (1:ℝ) - q ≠ 0 := by linarith
      field_simp
      ring
  obtain ⟨u, hu⟩ := N12_1Fin.iso_of mem mono surj
  refine ⟨u, fun t ht => ?_⟩
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, hu t] at ht ⊢
  rcases le_or_gt (t : ℝ) p with tp | tp
  · rw [low _ tp]
    have h := clk ⟨_, div t t.2 tp⟩
    rw [show ((⟨_, div t t.2 tp⟩ : unitInterval) : ℝ) = (t : ℝ) / p from rfl,
      mul_div_cancel₀ _ p0.ne'] at h
    rw [h]
    simp only [hG, projIcc_of_mem zero_le_one (div t t.2 tp)]
  · exfalso
    rcases ht with ht | ht
    · exact oa _ ⟨tp.le, t.2.2⟩ ht
    · exact ob _ ⟨(highlt _ tp).le, (mem _ t.2).2⟩ ht

/-- Matching in order does not depend on the direction of time. -/
theorem orderedMatch_rev {Z : Region} {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (hm : OrderedMatch Z c d) : OrderedMatch Z c.rev d.rev := by
  obtain ⟨e, he⟩ := hm
  obtain ⟨a, ha⟩ := N12_1Fin.rev_iso hc
  obtain ⟨b, hb⟩ := N12_1Fin.rev_iso hd
  let f : unitInterval → unitInterval := fun t => unitInterval.symm (e (unitInterval.symm t))
  have h1 : StrictMono f := fun x y hxy =>
    unitInterval.strictAnti_symm (e.strictMono (unitInterval.strictAnti_symm hxy))
  have h2 : Function.Surjective f := fun u =>
    ⟨unitInterval.symm (e.symm (unitInterval.symm u)), by simp [f]⟩
  let g : unitInterval ≃o unitInterval := h1.orderIsoOfSurjective f h2
  refine ⟨(a.symm.trans g).trans b, fun t ht => ?_⟩
  have e1 : c.rev.rep t = c.rep (unitInterval.symm (a.symm t)) := by
    rw [← ha, OrderIso.apply_symm_apply]
  have e2 : d.rev.rep (((a.symm.trans g).trans b) t) = d.rep (e (unitInterval.symm (a.symm t))) := by
    show d.rev.rep (b (f (a.symm t))) = _
    rw [hb]
    simp [f]
  rw [e1, e2] at ht ⊢
  exact he _ ht

/-- Matching in order is carried by a dilation. -/
theorem orderedMatch_dilation {Z Z' : Region} {r : ℝ} (r0 : 0 < r)
    (hZ : ∀ z, dilation r z ∈ Z' ↔ z ∈ Z) {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (hm : OrderedMatch Z c d) : OrderedMatch Z' (c.map (dilation r)) (d.map (dilation r)) := by
  have clk : ∀ x : Curve, x.Simple → ∃ g : unitInterval ≃o unitInterval,
      ∀ t, (x.map (dilation r)).rep t = dilation r (x.rep (g t)) := by
    intro x hx
    have cont := N17_2Rev.continuous_dilation r0
    have m := N17_2Chart.map_eq (c := x) (g := dilation r) isCompact_univ (subset_univ _)
      cont.continuousOn
    set q : RawCurve := N17_2Chart.comp (dilation r) x.rep cont.continuousOn
      (fun u => subset_univ x.trace (N17_2Chart.rep_mem_trace x u)) with hq
    have sm := N6_5.simple_map_dilation hx r0
    have qi : InjOn q {u : unitInterval | (u : ℝ) < 1} := fun u _ v _ h =>
      N10_9Fin.rep_inj hx (N6_5.dilation_inj r0.ne' h)
    have pi : InjOn (x.map (dilation r)).rep {u : unitInterval | (u : ℝ) < 1} := fun u _ v _ h =>
      N10_9Fin.rep_inj sm h
    have e : Curve.ofRaw (x.map (dilation r)).rep = Curve.ofRaw q := by
      rw [N17_2Chart.ofRaw_rep, m]
    obtain ⟨g, hg⟩ := N11_1FinOne.exists_clock pi qi e
    exact ⟨g, fun t => hg t⟩
  obtain ⟨u, hu⟩ := hm
  obtain ⟨g₁, h₁⟩ := clk c hc
  obtain ⟨g₂, h₂⟩ := clk d hd
  refine ⟨(g₁.trans u).trans g₂.symm, fun t ht => ?_⟩
  have e2 : (d.map (dilation r)).rep (((g₁.trans u).trans g₂.symm) t) =
      dilation r (d.rep (u (g₁ t))) := by
    rw [h₂]
    show dilation r (d.rep (g₂ (g₂.symm (u (g₁ t))))) = _
    rw [OrderIso.apply_symm_apply]
  rw [h₁, e2] at ht ⊢
  rw [hu (g₁ t) (ht.imp (hZ _).1 (hZ _).1)]

/-- The neighbourhoods of an end move with the zoom at that end. -/
theorem zoom_mem_near (e : End) (d r : ℝ) (z : Sph) :
    dilation (Real.exp (-(e.sign * d))) z ∈ e.near r ↔ z ∈ e.near (d + r) := by
  cases e
  · show low (-r) (dilation (Real.exp (-((-1 : ℝ) * d))) z) ↔ low (-(d + r)) z
    rw [low_dil]
    ring_nf
  · show low (-r) (exchange (dilation (Real.exp (-((1 : ℝ) * d))) z)) ↔ low (-(d + r)) (exchange z)
    rw [one_mul, Real.exp_neg, N47_2FinLaw.exch_dil (Real.exp_pos d), low_dil]
    ring_nf

/-- The two ends of the reversed curve. -/
theorem rev_ends (c : Curve) : c.rev.start = c.finish ∧ c.rev.finish = c.start := by
  rw [show c.rev = c.part 1 0 from rfl, N4_5B.part_eq, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw]
  constructor
  · show c.run (1 + (0 - 1) * ((0 : unitInterval) : ℝ)) = c.run 1
    simp
  · show c.run (1 + (0 - 1) * ((1 : unitInterval) : ℝ)) = c.run 0
    simp

/-- Both ends see the start of the outward curve. -/
theorem outward_start_mem {y : Curve} (hy : halfChord y) (e : End) (d : ℝ) :
    (e.outward y).run 0 ∈ e.near d := by
  cases e
  · show low (-d) (y.run 0)
    rw [show y.run 0 = y.start from rfl, hy.1]
    exact Or.inl rfl
  · show low (-d) (exchange (y.rev.run 0))
    rw [show y.rev.run 0 = y.rev.start from rfl, (rev_ends y).1, hy.2.1]
    exact Or.inl N6_3.exchange_pole

/-- The label test at the height `d` is the same for two half chords with the same visits to the end
neighbourhood of height `d - 40 L`. -/
theorem fits_of_sameEndVisits {A : ArcLabel} {e : End} {L d : ℝ} (hA : A.localTest e L false)
    {y₁ y₂ : Curve} (s₁ : y₁.Simple) (s₂ : y₂.Simple) (h₁ : halfChord y₁) (h₂ : halfChord y₂)
    (h : SameEndVisits (e.near (d - 40 * L)) (e.outward y₁) (e.outward y₂))
    (hf : A.fits e d false y₂) : A.fits e d false y₁ := by
  set Z := e.near (d - 40 * L) with hZ
  have Zo : IsOpen Z := N10_9Fin.isOpen_near _ _
  have m : OrderedMatch Z y₁ y₂ := by
    have os : ∀ y : Curve, y.Simple → (e.outward y).Simple := fun y hy => by
      cases e
      · exact hy
      · exact N14_1.simple_rev hy
    have fin : (e.outward y₁).run 1 = (e.outward y₂).run 1 := by
      cases e
      · show y₁.finish = y₂.finish
        rw [h₁.2.1, h₂.2.1]
      · show y₁.rev.finish = y₂.rev.finish
        rw [(rev_ends y₁).2, (rev_ends y₂).2, h₁.1, h₂.1]
    have o := orderedMatch_of_sameEndVisits Zo (os _ s₁) (os _ s₂) (outward_start_mem h₁ _ _) fin h
    cases e
    · exact o
    · have := orderedMatch_rev (os _ s₁) (os _ s₂) o
      change OrderedMatch Z y₁.rev.rev y₂.rev.rev at this
      rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
  set r := Real.exp (-(e.sign * d)) with hr
  have r0 : 0 < r := Real.exp_pos _
  have mm : OrderedMatch (e.near (-40 * L)) (zoomEnd e d y₁) (zoomEnd e d y₂) := by
    refine orderedMatch_dilation r0 (fun z => ?_) s₁ s₂ m
    rw [zoom_mem_near, hZ, show d + -40 * L = d - 40 * L by ring]
  exact (hA.2 _ _ (N6_5.halfChord_map_dilation h₁ r0) (N6_5.halfChord_map_dilation h₂ r0)
    (N6_5.simple_map_dilation s₁ r0) (N6_5.simple_map_dilation s₂ r0) mm).2 hf

/-- A prefix without wall interval which holds all visits is shared by curves with the same
visits. -/
theorem noReal_of_sameEndVisits {Z : Region} (hZ : IsOpen Z) {s : Side} {a b : Curve}
    (ha : a.Simple) (hb : b.Simple) (h : SameEndVisits Z a b)
    (hd : ∃ d, d.Prefix b ∧ noRealInterval d s ∧ Disjoint (b.after d).trace Z) :
    ∃ d, d.Prefix a ∧ noRealInterval d s ∧ Disjoint (a.after d).trace Z := by
  obtain ⟨a1, _, eq⟩ := (sameEndVisits_iff hZ ha hb).1 h
  refine (prefix_after_iff hZ ha _ fun d e => noRealInterval_mono).2 ⟨a1, ?_⟩
  rw [eq]
  exact ((prefix_after_iff hZ hb _ fun d e => noRealInterval_mono).1 hd).2

end IGBlueprint.Lib.N11_4
