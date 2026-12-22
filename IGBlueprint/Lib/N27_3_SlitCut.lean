import IGBlueprint.Lib.N27_3_SlitCaps
import IGBlueprint.Lib.N27_3SlitDefs
import IGBlueprint.Lib.N27_3_Continuation
import IGBlueprint.Lib.N27_3_Match

/-!
# Node 27.3: a fresh match gives a common slit cut, and equal continuations give a match
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

/-! ### Reversal -/

def symmRaw (p : RawCurve) : RawCurve :=
  p.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

def symmIso (e : unitInterval ≃o unitInterval) : unitInterval ≃o unitInterval where
  toFun x := unitInterval.symm (e (unitInterval.symm x))
  invFun x := unitInterval.symm (e.symm (unitInterval.symm x))
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    show unitInterval.symm (e (unitInterval.symm x)) ≤
      unitInterval.symm (e (unitInterval.symm y)) ↔ x ≤ y
    rw [unitInterval.symm_le_symm, e.le_iff_le, unitInterval.symm_le_symm]

theorem matchCost_symm_eq_zero {p q : RawCurve} (h : matchCost p q = 0) :
    matchCost (symmRaw p) (symmRaw q) = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (matchCost_nonneg' _ _)
  obtain ⟨e, he⟩ := exists_costOf_lt p q hε
  rw [h, zero_add] at he
  have hc : costOf (symmRaw p) (symmRaw q) (symmIso e) = costOf p q e := by
    have : (fun u => sdist (symmRaw p u) (symmRaw q (symmIso e u)))
        = (fun v => sdist (p v) (q (e v))) ∘ unitInterval.symm := by
      funext u
      show sdist (p (unitInterval.symm u))
        (q (unitInterval.symm (unitInterval.symm (e (unitInterval.symm u))))) = _
      rw [unitInterval.symm_symm]
      rfl
    unfold costOf
    rw [this, unitInterval.symm_involutive.surjective.range_comp]
  have := matchCost_le_costOf (symmRaw p) (symmRaw q) (symmIso e)
  linarith [hc ▸ this]

/-- The reversed passage.  Only its positions are used. -/
def backward (a : Passage) : Passage := ⟨Neg.neg ⁻¹' a.I, fun x => a.pos (-x), a.arg, a.offset⟩

theorem piece_backward {a : Passage} {s u : ℝ} (hsu : s ≤ u)
    (hc : ContinuousOn a.pos (Icc s u)) {p : RawCurve} (hp : ∀ x, p x = pt (a.pos (seg s u x))) :
    (backward a).piece (-u) (-s) = Curve.ofRaw (symmRaw p) := by
  have hc' : ContinuousOn (backward a).pos (Icc (-u) (-s)) :=
    hc.comp continuous_neg.continuousOn fun x hx => ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩
  obtain ⟨q, hq, hqa⟩ := piece_eq_ofRaw (a := backward a) (neg_le_neg hsu) hc'
  have : q = symmRaw p := by
    refine ContinuousMap.ext fun x => ?_
    show q x = p (unitInterval.symm x)
    rw [hq, hp]
    show pt (a.pos (-(-u + (-s - -u) * (x : ℝ)))) =
      pt (a.pos (s + (u - s) * (1 - (x : ℝ))))
    congr 2
    ring
  rw [hqa, this]

/-- `piece_trim` at the final end. -/
theorem piece_trim_end {a b : Passage} {u s v t c : ℝ} (huc : u ≤ c) (hcs : c < s) (hvt : v < t)
    (ha : ContinuousOn a.pos (Icc u s)) (hi : InjOn a.pos (Icc c s))
    (hb : ContinuousOn b.pos (Icc v t)) (h : a.piece u s = b.piece v t) :
    ∃ w ∈ Ico v t, a.piece c s = b.piece w t := by
  have hus : u ≤ s := huc.trans hcs.le
  obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw hus ha
  obtain ⟨q, hq, hqb⟩ := piece_eq_ofRaw hvt.le hb
  have h0 : matchCost p q = 0 := matchCost_eq_zero_of_ofRaw_eq (hpa ▸ hqb ▸ h)
  have hba : (backward a).piece (-s) (-u) = (backward b).piece (-t) (-v) := by
    rw [piece_backward hus ha hp, piece_backward hvt.le hb hq]
    exact Quot.sound (matchCost_symm_eq_zero h0)
  have hbc : ∀ (f : Passage) (l r : ℝ), ContinuousOn f.pos (Icc l r) →
      ContinuousOn (backward f).pos (Icc (-r) (-l)) := fun f l r hf =>
    hf.comp continuous_neg.continuousOn fun x hx => ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩
  have hinj : InjOn (backward a).pos (Icc (-s) (-c)) := by
    intro x hx y hy hxy
    have := hi (x₁ := -x) ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩ (x₂ := -y)
      ⟨le_neg.1 hy.2, neg_le.1 hy.1⟩ hxy
    exact neg_injective this
  obtain ⟨w, hw, he⟩ := piece_trim (a := backward a) (b := backward b) (u := -s) (u1 := -u)
    (w := -t) (w1 := -v) (c := -c) (neg_lt_neg hcs) (neg_le_neg huc) (neg_lt_neg hvt)
    (hbc a u s ha) hinj (hbc b v t hb) hba
  have hwt : -w < t := neg_lt.1 hw.1
  have hvw : v ≤ -w := le_neg.1 hw.2
  refine ⟨-w, ⟨hvw, hwt⟩, ?_⟩
  have hac : ContinuousOn a.pos (Icc c s) := ha.mono (Icc_subset_Icc_left huc)
  have hbw : ContinuousOn b.pos (Icc (-w) t) := hb.mono (Icc_subset_Icc_left hvw)
  obtain ⟨p', hp', hpa'⟩ := piece_eq_ofRaw hcs.le hac
  obtain ⟨q', hq', hqb'⟩ := piece_eq_ofRaw hwt.le hbw
  have e1 := piece_backward hcs.le hac hp'
  have e2 := piece_backward hwt.le hbw hq'
  rw [neg_neg] at e2
  rw [e1, e2] at he
  have h1 := matchCost_symm_eq_zero (matchCost_eq_zero_of_ofRaw_eq he)
  have hss : ∀ r : RawCurve, symmRaw (symmRaw r) = r := fun r =>
    ContinuousMap.ext fun x => by
      show r (unitInterval.symm (unitInterval.symm x)) = r x
      rw [unitInterval.symm_symm]
  rw [hss, hss] at h1
  rw [hpa', hqb']
  exact Quot.sound h1

/-! ### Heights on all secants -/

/-- Lifted heights of corresponding secants differ by a constant; agreement at one pair suffices. -/
theorem heights_eq {a b : Passage} {k s u t w : ℝ} {φ : ℝ → ℝ} {J K : Set ℝ}
    (h : Corr a b s u t w φ) (hsu : s < u) (ha : liftedSecants J a.pos a.arg)
    (hb : liftedSecants K b.pos b.arg) (haJ : Icc s u ⊆ J) (hbK : Icc t w ⊆ K)
    {p₀ q₀ : ℝ} (h₀ : (p₀, q₀) ∈ secantDomain (Icc s u))
    (he : a.offset + chi k * a.arg p₀ q₀ = b.offset + chi k * b.arg (φ p₀) (φ q₀))
    {p q : ℝ} (hpq : (p, q) ∈ secantDomain (Icc s u)) :
    a.offset + chi k * a.arg p q = b.offset + chi k * b.arg (φ p) (φ q) := by
  set D := secantDomain (Icc s u) with hD
  set F : ℝ × ℝ → ℝ := fun r => a.arg r.1 r.2 - b.arg (φ r.1) (φ r.2) with hF
  have hm : ∀ r ∈ D, (φ r.1, φ r.2) ∈ secantDomain K := fun r hr =>
    ⟨hbK (h.maps hsu.le hr.1), hbK (h.maps hsu.le hr.2.1), h.mono hr.1 hr.2.1 hr.2.2⟩
  have haD : D ⊆ secantDomain J := fun r hr => ⟨haJ hr.1, haJ hr.2.1, hr.2.2⟩
  have hFc : ContinuousOn F D := by
    refine (ha.1.mono haD).sub (hb.1.comp ?_ hm)
    exact (h.cont.comp continuous_fst.continuousOn fun r hr => hr.1).prodMk
      (h.cont.comp continuous_snd.continuousOn fun r hr => hr.2.1)
  have hdisc : ∀ r ∈ D, ∃ j : ℤ, F r = j * fullTurn := fun r hr => by
    have h1 := ha.2 r (haD hr)
    have h2 := hb.2 _ (hm r hr)
    have e : b.pos (φ r.2) - b.pos (φ r.1) = a.pos r.2 - a.pos r.1 := by
      rw [← h.pos r.1 hr.1, ← h.pos r.2 hr.2.1]
    rw [show b.pos (φ r.1, φ r.2).2 - b.pos (φ r.1, φ r.2).1 = a.pos r.2 - a.pos r.1 from e] at h2
    exact argOf_sub h1 h2
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hconst : F (p, q) = F (p₀, q₀) := by
    have hpre : IsPreconnected (F '' D) :=
      (convex_secantDomain_Icc s u).isPreconnected.image F hFc
    by_contra hne
    obtain ⟨j, hj⟩ := hdisc _ hpq
    obtain ⟨j₀, hj₀⟩ := hdisc _ h₀
    have hjne : j ≠ j₀ := fun hjj => hne (by rw [hj, hj₀, hjj])
    set lo := min j j₀ with hlo
    have hmid : ((lo : ℝ) + 1 / 2) * fullTurn ∈ F '' D := by
      have h1 : F (p, q) ∈ F '' D := mem_image_of_mem F hpq
      have h2 : F (p₀, q₀) ∈ F '' D := mem_image_of_mem F h₀
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have : lo = j := min_eq_left hlt.le
        refine hpre.ordConnected.out h1 h2 ⟨?_, ?_⟩
        · rw [hj, this]; nlinarith
        · have : (j : ℝ) + 1 ≤ j₀ := by exact_mod_cast hlt
          rw [hj₀, ‹lo = j›]; nlinarith
      · have : lo = j₀ := min_eq_right hgt.le
        refine hpre.ordConnected.out h2 h1 ⟨?_, ?_⟩
        · rw [hj₀, this]; nlinarith
        · have : (j₀ : ℝ) + 1 ≤ j := by exact_mod_cast hgt
          rw [hj, ‹lo = j₀›]; nlinarith
    obtain ⟨r, hr, hFr⟩ := hmid
    obtain ⟨m, hm'⟩ := hdisc r hr
    have h3 : ((lo : ℝ) + 1 / 2) = m := mul_right_cancel₀ hT.ne' (hFr.symm.trans hm')
    have h4 : (2 * lo + 1 : ℤ) = 2 * m := by
      have : (2 * (lo : ℝ) + 1) = 2 * m := by linarith
      exact_mod_cast this
    omega
  have e0 : a.offset + chi k * a.arg p₀ q₀ - (b.offset + chi k * b.arg (φ p₀) (φ q₀)) = 0 :=
    sub_eq_zero.2 he
  have e1 : a.arg p q - b.arg (φ p) (φ q) = a.arg p₀ q₀ - b.arg (φ p₀) (φ q₀) := hconst
  linear_combination e0 + chi k * e1

/-! ### The match before the split point -/

/-- The data of a local arc at `s`. -/
structure ArcNear (a : Passage) (s d : ℝ) : Prop where
  pos : 0 < d
  sub : Icc (s - d) (s + d) ⊆ a.I
  cont : ContinuousOn a.pos (Icc (s - d) (s + d))
  inj : InjOn a.pos (Icc (s - d) (s + d))
  lift : liftedSecants (Icc (s - d) (s + d)) a.pos a.arg

theorem arcNear_of_localArc {a : Passage} {s : ℝ} (h : a.localArc s) : ∃ d, ArcNear a s d := by
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := h
  exact ⟨d, ⟨h1, h2, h3, h4, h5⟩⟩

theorem germ_before {U : Set ℂ} {a b : Passage} {k s t da db : ℝ} (ha : Arc U a) (hb : Arc U b)
    (hna : ArcNear a s da) (hnb : ArcNear b t db) (hm : a.matchedIn b k s t) :
    ∃ (c w : ℝ) (φ : ℝ → ℝ), s - da ≤ c ∧ c < s ∧ t - db ≤ w ∧ w < t ∧
      Corr a b c s w t φ ∧ ∀ p q, (p, q) ∈ secantDomain (Icc c s) →
        a.offset + chi k * a.arg p q = b.offset + chi k * b.arg (φ p) (φ q) := by
  obtain ⟨u0, hu0, v0, hv0, hus, hvt, hag⟩ := hm
  have hsI : s ∈ a.I := hna.sub ⟨by linarith [hna.pos], by linarith [hna.pos]⟩
  have htI : t ∈ b.I := hnb.sub ⟨by linarith [hnb.pos], by linarith [hnb.pos]⟩
  have hac : ContinuousOn a.pos (Icc u0 s) := ha.cont.mono fun y hy => ha.down s hsI hy.2
  have hbc : ContinuousOn b.pos (Icc v0 t) := hb.cont.mono fun y hy => hb.down t htI hy.2
  set c := max u0 (s - da / 2) with hc
  have hcs : c < s := max_lt hus (by linarith [hna.pos])
  have huc : u0 ≤ c := le_max_left _ _
  have hdc : s - da ≤ c := le_trans (by linarith [hna.pos]) (le_max_right _ _)
  have hcsub : Icc c s ⊆ Icc (s - da) (s + da) :=
    Icc_subset_Icc hdc (by linarith [hna.pos])
  have hci : InjOn a.pos (Icc c s) := hna.inj.mono hcsub
  obtain ⟨w, hw, hpc⟩ := piece_trim_end huc hcs hvt hac hci hbc hag.1
  have hacc : ContinuousOn a.pos (Icc c s) := hac.mono (Icc_subset_Icc_left huc)
  have hbcc : ContinuousOn b.pos (Icc w t) := hbc.mono (Icc_subset_Icc_left hw.1)
  have hmb : Moving b w t := fun y hy => hb.loc y (hb.down t htI hy.2)
  have hma : Moving a c s := fun y hy => ha.loc y (ha.down s hsI hy.2)
  have hag' : a.agreesOn b k c s w t := by
    refine ⟨hpc, fun x hx y hy hxy => ?_⟩
    filter_upwards [hag.2 x (Icc_subset_Icc_left huc hx) y (Icc_subset_Icc_left hw.1 hy) hxy]
      with z hz
    intro p q h1 h2 h3 h4 h5 h6 h7 h8
    exact hz (Icc_subset_Icc_left huc h1) (Icc_subset_Icc_left hw.1 h2)
      (Icc_subset_Icc_left huc h3) (Icc_subset_Icc_left hw.1 h4) h5 h6 h7 h8
  obtain ⟨φ, hφ, hg⟩ := corr_of_agreesOn hcs hw.2 hacc hci hbcc hmb hag'
  have hgood : ∀ x ∈ Icc c s, Good a b k c s φ x := fun x hx =>
    good_const hcs hφ hma hmb (left_mem_Icc.2 hcs.le) hx hg
  -- shrink so that the image lies in the arc of `b` at `t`
  have hφs : Tendsto φ (𝓝[Icc c s] s) (𝓝 t) :=
    hφ.right ▸ hφ.cont s (right_mem_Icc.2 hcs.le)
  have hev : ∀ᶠ x in 𝓝[<] s, x ∈ Ioo c s ∧ t - db < φ x := by
    have h1 : ∀ᶠ x in 𝓝[Icc c s] s, t - db < φ x :=
      hφs.eventually (Ioi_mem_nhds (by linarith [hnb.pos]))
    have h2 : 𝓝[<] s ≤ 𝓝[Icc c s] s := by
      refine nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hcs) Ioo_subset_Icc_self)
    filter_upwards [h2 h1, Ioo_mem_nhdsLT hcs] with x hx hx' using ⟨hx', hx⟩
  obtain ⟨c', hc', hφc'⟩ := hev.exists
  have hsubc : Icc c' s ⊆ Icc c s := Icc_subset_Icc_left hc'.1.le
  have hw' : φ c' < t := hφ.right ▸ hφ.mono (Ioo_subset_Icc_self hc') (right_mem_Icc.2 hcs.le) hc'.2
  have hwc' : w ≤ φ c' := (hφ.maps hcs.le (Ioo_subset_Icc_self hc')).1
  have hφ' : Corr a b c' s (φ c') t φ := by
    refine ⟨hφ.mono.mono hsubc, hφ.cont.mono hsubc, rfl, hφ.right, fun y hy => ?_,
      fun x hx => hφ.pos x (hsubc hx)⟩
    obtain ⟨x, hx, rfl⟩ := hφ.onto ⟨hwc'.trans hy.1, hy.2⟩
    refine ⟨x, ⟨le_of_not_gt fun hlt => ?_, hx.2⟩, rfl⟩
    exact absurd hy.1 (not_le.2 (hφ.mono hx (Ioo_subset_Icc_self hc') hlt))
  refine ⟨c', φ c', φ, hdc.trans hc'.1.le, hc'.2, hφc'.le, hw', hφ', fun p q hpq => ?_⟩
  -- one pair near the left end, then continuity
  have hg0 := hgood c' (Ioo_subset_Icc_self hc')
  have hr : ∀ᶠ r in 𝓝[>] c', r ∈ Ioo c' s ∧
      a.offset + chi k * a.arg c' r = b.offset + chi k * b.arg (φ c') (φ r) := by
    have h1 : Tendsto (fun r => (c', r)) (𝓝[>] c') (𝓝 (c', c')) :=
      (Continuous.prodMk_right c').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually hg0, Ioo_mem_nhdsGT hc'.2] with r hr hr'
    exact ⟨hr', hr (Ioo_subset_Icc_self hc') ⟨hc'.1.le.trans hr'.1.le, hr'.2.le⟩ hr'.1⟩
  obtain ⟨r, hr1, hr2⟩ := hr.exists
  refine heights_eq hφ' hc'.2 hna.lift hnb.lift (hsubc.trans hcsub)
    (Icc_subset_Icc hφc'.le (by linarith [hnb.pos]))
    (p₀ := c') (q₀ := r) ⟨left_mem_Icc.2 hc'.2.le, Ioo_subset_Icc_self hr1, hr1.1⟩ hr2 hpq

/-! ### Disks with rational data -/

theorem exists_qdisk (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : QDisk, (0 : ℝ) < d.r ∧ p ∈ d.disk ∧ closure d.disk ⊆ ball p ε := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show p.re - ε / 8 < p.re + ε / 8 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show p.im - ε / 8 < p.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist p (⟨x, y⟩ : ℂ) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |p.re - x| ≤ ε / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |p.im - y| ≤ ε / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  refine ⟨⟨x, y, r⟩, lt_trans (by linarith) hr1, ?_, ?_⟩
  · exact lt_of_le_of_lt hd hr1
  · refine closure_ball_subset_closedBall.trans fun z hz => ?_
    have h1 : dist z (⟨x, y⟩ : ℂ) ≤ r := hz
    have h2 := dist_triangle z (⟨x, y⟩ : ℂ) p
    rw [dist_comm (⟨x, y⟩ : ℂ) p] at h2
    exact mem_ball.2 (by linarith)

/-! ### The common slit cut -/

/-- Freshness gives a positive distance from the earlier part. -/
theorem fresh_dist {a : Passage} {s c : ℝ} (h : a.fresh s) (hcs : c < s)
    (hdown : ∀ t ∈ a.I, Iic t ⊆ a.I) :
    ∃ ε > 0, ∀ x ∈ a.I, x ≤ c → ε ≤ dist (a.pos x) (a.pos s) := by
  have h1 := h.2.2 (Ioi c) (Ioi_mem_nhds hcs)
  rw [Metric.mem_closure_iff] at h1
  push_neg at h1
  obtain ⟨ε, hε, h2⟩ := h1
  refine ⟨ε, hε, fun x hx hxc => ?_⟩
  rw [dist_comm]
  exact h2 _ ⟨x, ⟨⟨hx, hxc.trans hcs.le⟩, not_lt.2 hxc⟩, rfl⟩

theorem slitCut {k : ℝ} {U : Set ℂ} {a b : Passage} {s t : ℝ} {z : Fin 2 → ℂ}
    (hU : IsOpen U) (ha : Arc U a) (hb : Arc U b) (hf : a.freshAt b s t)
    (hm : a.matchedIn b k s t) (hz : ∀ i, a.pos s ≠ z i) :
    ∃ (c : SlitCode) (r r' : ℚ) (u τ σ u' τ' σ' : ℝ), c.clear U z ∧
      Cut a c r u τ σ ∧ Cut b c r' u' τ' σ' ∧ datum k a u τ = datum k b u' τ' ∧
      τ < s ∧ s < σ ∧ τ' < t ∧ t < σ' := by
  obtain ⟨hfa, hfb, hpos⟩ := hf
  set p := a.pos s with hp
  obtain ⟨da, hna⟩ := arcNear_of_localArc hfa.1
  obtain ⟨db, hnb⟩ := arcNear_of_localArc hfb.1
  have hda := hna.pos
  have hdb := hnb.pos
  have hsI : s ∈ a.I := hna.sub ⟨by linarith, by linarith⟩
  have htI : t ∈ b.I := hnb.sub ⟨by linarith, by linarith⟩
  obtain ⟨c0, w0, φ, hac0, hc0s, hbw0, hw0t, hφ, hh⟩ := germ_before (k := k) ha hb hna hnb hm
  -- the radius
  obtain ⟨εa, hεa, hfar_a⟩ := fresh_dist hfa hc0s ha.down
  obtain ⟨εb, hεb, hfar_b⟩ := fresh_dist hfb hw0t hb.down
  rw [← hpos] at hfar_b
  obtain ⟨εU, hεU, hballU⟩ := Metric.isOpen_iff.1 hU p (ha.mem s hsI)
  have haR : s + da ∈ Icc (s - da) (s + da) := ⟨by linarith, le_rfl⟩
  have hbR : t + db ∈ Icc (t - db) (t + db) := ⟨by linarith, le_rfl⟩
  have hsm : s ∈ Icc (s - da) (s + da) := ⟨by linarith, by linarith⟩
  have htm : t ∈ Icc (t - db) (t + db) := ⟨by linarith, by linarith⟩
  have hdR : 0 < dist (a.pos (s + da)) p := dist_pos.2 fun h => by
    have := hna.inj haR hsm h
    linarith
  have hdR' : 0 < dist (b.pos (t + db)) p := dist_pos.2 fun h => by
    have := hnb.inj hbR htm (h.trans hpos)
    linarith
  have hdz : ∀ i, 0 < dist (z i) p := fun i => dist_pos.2 (Ne.symm (hz i))
  obtain ⟨ε, hε, hεa', hεb', hεU', hεR, hεR', hεz0, hεz1⟩ : ∃ ε > 0, ε ≤ εa ∧ ε ≤ εb ∧ ε ≤ εU ∧
      ε ≤ dist (a.pos (s + da)) p ∧ ε ≤ dist (b.pos (t + db)) p ∧ ε ≤ dist (z 0) p ∧
      ε ≤ dist (z 1) p := by
    refine ⟨min εa (min εb (min εU (min (dist (a.pos (s + da)) p)
      (min (dist (b.pos (t + db)) p) (min (dist (z 0) p) (dist (z 1) p)))))), ?_, ?_⟩
    · exact lt_min hεa (lt_min hεb (lt_min hεU (lt_min hdR (lt_min hdR'
        (lt_min (hdz 0) (hdz 1))))))
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨Δ, -, hpΔ, hΔ⟩ := exists_qdisk p hε
  have hΔo : IsOpen Δ.disk := isOpen_ball
  -- a time before `s` from which the passage stays in `Δ`
  have hcaon : ContinuousOn a.pos (Icc c0 s) :=
    hna.cont.mono (Icc_subset_Icc hac0 (by linarith))
  obtain ⟨m, hm0, hms, hmΔ⟩ : ∃ m, c0 < m ∧ m < s ∧ ∀ x ∈ Icc m s, a.pos x ∈ Δ.disk := by
    have hca : ContinuousAt a.pos s :=
      hna.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1
      (hca.preimage_mem_nhds (hΔo.mem_nhds hpΔ))
    set m := max (s - η / 2) ((c0 + s) / 2) with hmdef
    have h2 : c0 < m := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h3 : m < s := max_lt (by linarith) (by linarith)
    refine ⟨m, h2, h3, fun x hx => h1 ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h4 : s - η / 2 ≤ x := (le_max_left _ _).trans hx.1
    exact ⟨by linarith, by linarith [hx.2]⟩
  have hmem_m : m ∈ Icc (s - da) (s + da) := ⟨by linarith, by linarith⟩
  set q := a.pos m with hq
  have hqp : 0 < dist q p := dist_pos.2 fun h => by
    have := hna.inj hmem_m hsm h
    linarith
  obtain ⟨η1, hη1, hηΔ⟩ := Metric.isOpen_iff.1 hΔo q (hmΔ m ⟨le_rfl, hms.le⟩)
  obtain ⟨δ, -, hqδ, hδ⟩ := exists_qdisk q (lt_min hη1 (half_pos hqp))
  have hδo : IsOpen δ.disk := isOpen_ball
  have hδΔ : closure δ.disk ⊆ Δ.disk :=
    hδ.trans ((ball_subset_ball (min_le_left _ _)).trans hηΔ)
  have hpδ : p ∉ closure δ.disk := fun h => by
    have h1 : dist p q < min η1 (dist q p / 2) := hδ h
    rw [dist_comm] at h1
    linarith [min_le_right η1 (dist q p / 2)]
  -- the rational time
  obtain ⟨r, hmr, hrs, hrδ⟩ : ∃ r : ℚ, m < r ∧ (r : ℝ) < s ∧ a.pos r ∈ δ.disk := by
    have hca : ContinuousAt a.pos m :=
      hna.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have h1 : ∀ᶠ x in 𝓝[>] m, a.pos x ∈ δ.disk ∧ x ∈ Ioo m s :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hca.preimage_mem_nhds (hδo.mem_nhds hqδ)))
        (Ioo_mem_nhdsGT hms)
    obtain ⟨l, hl, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show m < l from hl)
    exact ⟨r, hr1, (h2 ⟨hr1, hr2⟩).2.2, (h2 ⟨hr1, hr2⟩).1⟩
  -- the tip
  have hcr : c0 < (r : ℝ) := hm0.trans hmr
  have hrsc : ContinuousOn a.pos (Icc (r : ℝ) s) := hcaon.mono (Icc_subset_Icc_left hcr.le)
  obtain ⟨τ, hτ, hτδ, hbefore, hτcl⟩ := first_exit hδo hrs.le hrsc hrδ
    (fun h => hpδ (subset_closure h))
  have hτs : τ < s := lt_of_le_of_ne hτ.2 fun h => hpδ (by rw [hp, ← h]; exact hτcl)
  -- the entry
  set S : Set ℝ := Icc c0 (r : ℝ) ∩ a.pos ⁻¹' closure Δ.disk with hS
  have hScl : IsClosed S :=
    (hcaon.mono (Icc_subset_Icc_right hrs.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_closure
  have hrΔ : a.pos r ∈ Δ.disk := hmΔ r ⟨hmr.le, hrs.le⟩
  have hSne : S.Nonempty := ⟨r, right_mem_Icc.2 hcr.le, subset_closure hrΔ⟩
  have hSb : BddBelow S := ⟨c0, fun x hx => hx.1.1⟩
  set u := sInf S with hu
  have huS : u ∈ S := hScl.csInf_mem hSne hSb
  have hc0I : c0 ∈ a.I := ha.down s hsI hc0s.le
  have hfar_cl : ∀ y ∈ closure Δ.disk, dist y p < ε := fun y hy => hΔ hy
  have hc0u : c0 < u := by
    refine lt_of_le_of_ne huS.1.1 fun h => ?_
    have h1 := hfar_cl _ (h ▸ huS.2 : a.pos c0 ∈ closure Δ.disk)
    have h2 := hfar_a c0 hc0I le_rfl
    linarith
  have hbeforeS : ∀ x ∈ Ico c0 u, a.pos x ∉ closure Δ.disk := fun x hx h =>
    absurd (csInf_le hSb ⟨⟨hx.1, hx.2.le.trans huS.1.2⟩, h⟩) (not_le.2 hx.2)
  have huΔ : a.pos u ∉ Δ.disk := by
    intro h
    have hcu : ContinuousAt a.pos u :=
      hna.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith [huS.1.2]))
    have h1 : ∀ᶠ x in 𝓝[<] u, a.pos x ∈ Δ.disk ∧ x ∈ Ioo c0 u :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hcu.preimage_mem_nhds (hΔo.mem_nhds h)))
        (Ioo_mem_nhdsLT hc0u)
    obtain ⟨x, hx1, hx2⟩ := h1.exists
    exact hbeforeS x ⟨hx2.1.le, hx2.2⟩ (subset_closure hx1)
  have hur : u < (r : ℝ) := lt_of_le_of_ne huS.1.2 fun h => huΔ (h ▸ hrΔ)
  have hbefore_a : ∀ x ∈ a.I, x < u → a.pos x ∉ closure Δ.disk := by
    intro x hx hxu h
    rcases le_or_gt x c0 with h1 | h1
    · have h2 := hfar_a x hx h1
      have h3 := hfar_cl _ h
      linarith
    · exact hbeforeS x ⟨h1.le, hxu⟩ h
  -- the exits
  have hRfar : a.pos (s + da) ∉ Δ.disk := fun h => by
    have := hfar_cl _ (subset_closure h)
    linarith
  obtain ⟨σ, hσ, hσΔ, hstay, hσcl⟩ := first_exit hΔo (show s ≤ s + da by linarith)
    (hna.cont.mono (Icc_subset_Icc_left (by linarith))) hpΔ hRfar
  have hRfar' : b.pos (t + db) ∉ Δ.disk := fun h => by
    have := hfar_cl _ (subset_closure h)
    linarith
  obtain ⟨σ', hσ', hσΔ', hstay', -⟩ := first_exit hΔo (show t ≤ t + db by linarith)
    (hnb.cont.mono (Icc_subset_Icc_left (by linarith))) (hpos ▸ hpΔ) hRfar'
  -- order of the times
  have huτ : u < τ := hur.trans hτ.1
  have hmemu : u ∈ Icc c0 s := ⟨hc0u.le, huS.1.2.trans hrs.le⟩
  have hmemτ : τ ∈ Icc c0 s := ⟨(hcr.trans hτ.1).le, hτs.le⟩
  have hmemr : (r : ℝ) ∈ Icc c0 s := ⟨hcr.le, hrs.le⟩
  have hφu_lt : φ u < φ r := hφ.mono hmemu hmemr hur
  have hφr_lt : φ r < φ τ := hφ.mono hmemr hmemτ hτ.1
  have hφτ_lt : φ τ < t := hφ.right ▸ hφ.mono hmemτ (right_mem_Icc.2 hc0s.le) hτs
  have hwφu : w0 < φ u :=
    hφ.left ▸ hφ.mono (left_mem_Icc.2 hc0s.le) hmemu hc0u
  obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn hφr_lt
  -- injectivity on the two arcs
  have hsubA : Icc u σ ⊆ Icc (s - da) (s + da) :=
    Icc_subset_Icc (hac0.trans hc0u.le) hσ.2
  have hsubB : Icc (φ u) σ' ⊆ Icc (t - db) (t + db) :=
    Icc_subset_Icc (hbw0.trans hwφu.le) hσ'.2
  have himg : ∀ e ∈ Icc c0 s, u ≤ e → b.pos '' Icc (φ u) (φ e) = a.pos '' Icc u e := by
    intro e he hue
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxw : x ∈ Icc w0 t :=
        ⟨hwφu.le.trans hx.1, hx.2.trans (hφ.maps hc0s.le he).2⟩
      obtain ⟨x', hx', rfl⟩ := hφ.onto hxw
      refine ⟨x', ⟨?_, ?_⟩, hφ.pos x' hx'⟩
      · exact (hφ.mono.le_iff_le hmemu hx').1 hx.1
      · exact (hφ.mono.le_iff_le hx' he).1 hx.2
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Icc c0 s := ⟨hc0u.le.trans hx.1, hx.2.trans he.2⟩
      exact ⟨φ x, ⟨hφ.mono.monotoneOn hmemu hx' hx.1, hφ.mono.monotoneOn hx' he hx.2⟩,
        (hφ.pos x hx').symm⟩
  have hK : b.pos '' Icc (φ u) (φ τ) = a.pos '' Icc u τ := himg τ hmemτ huτ.le
  -- the outer condition
  have houtA : ∀ x ∈ Ico τ σ, a.pos x ∈ Δ.disk := by
    intro x hx
    rcases le_or_gt x s with h | h
    · exact hmΔ x ⟨(hmr.trans hτ.1).le.trans hx.1, h⟩
    · exact hstay x ⟨h.le, hx.2⟩
  have houtB : ∀ x ∈ Ico (φ τ) σ', b.pos x ∈ Δ.disk := by
    intro x hx
    rcases le_or_gt x t with h | h
    · have hxw : x ∈ Icc w0 t := ⟨(hwφu.trans (hφu_lt.trans hφr_lt)).le.trans hx.1, h⟩
      obtain ⟨y, hy, rfl⟩ := hφ.onto hxw
      rw [← hφ.pos y hy]
      have hτy : τ ≤ y := (hφ.mono.le_iff_le hmemτ hy).1 hx.1
      exact hmΔ y ⟨(hmr.trans hτ.1).le.trans hτy, hy.2⟩
    · exact hstay' x ⟨h.le, hx.2⟩
  -- the side disk
  obtain ⟨x1, hτx1, hx1s⟩ := exists_between hτs
  have hx1 : x1 ∈ Icc c0 s := ⟨hmemτ.1.trans hτx1.le, hx1s.le⟩
  have hKc : IsClosed (a.pos '' Icc u τ) :=
    (isCompact_Icc.image_of_continuousOn
      (hcaon.mono (Icc_subset_Icc hc0u.le hτs.le))).isClosed
  set V : Set ℂ := Δ.disk \ a.pos '' Icc u τ with hV
  have hVo : IsOpen V := hΔo.sdiff hKc
  have hsubV_a : a.pos '' Ioo τ σ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨houtA x (Ioo_subset_Ico_self hx), ?_⟩
    rintro ⟨y, hy, hxy⟩
    have := hna.inj (hsubA ⟨hy.1, hy.2.trans (hτs.le.trans hσ.1.le)⟩)
      (hsubA ⟨huτ.le.trans hx.1.le, hx.2.le⟩) hxy
    exact absurd (this ▸ hy.2) (not_le.2 hx.1)
  have hx1σ : x1 ∈ Ioo τ σ := ⟨hτx1, hx1s.trans hσ.1⟩
  have hx1V : a.pos x1 ∈ V := hsubV_a (mem_image_of_mem _ hx1σ)
  obtain ⟨η2, hη2, hηV⟩ := Metric.isOpen_iff.1 hVo _ hx1V
  obtain ⟨side, hsr, hx1side, hside⟩ := exists_qdisk (a.pos x1) hη2
  have hsideV : side.disk ⊆ V := subset_closure.trans (hside.trans hηV)
  have hcen : side.center ∈ side.disk := by
    have : side.center ∈ ball side.center (side.r : ℝ) := mem_ball_self hsr
    exact this
  have hsidec : IsPreconnected side.disk := (convex_ball _ _).isPreconnected
  have hcomp : ∀ A : Set ℂ, IsPreconnected A → A ⊆ V → a.pos x1 ∈ A →
      A ⊆ connectedComponentIn V side.center := by
    intro A hA hAV hxA
    have h1 : IsPreconnected (side.disk ∪ A) :=
      hsidec.union _ hx1side hxA hA
    exact subset_union_right.trans
      (h1.subset_connectedComponentIn (Or.inl hcen) (union_subset hsideV hAV))
  have hafterA : a.pos '' Ioo τ σ ⊆ connectedComponentIn V side.center :=
    hcomp _ (isPreconnected_Ioo.image _ (hna.cont.mono fun x hx =>
      hsubA ⟨huτ.le.trans hx.1.le, hx.2.le⟩)) hsubV_a (mem_image_of_mem _ hx1σ)
  have hφx1 : φ x1 ∈ Ioo (φ τ) σ' := by
    refine ⟨hφ.mono hmemτ hx1 hτx1, lt_of_lt_of_le ?_ hσ'.1.le⟩
    exact hφ.right ▸ hφ.mono hx1 (right_mem_Icc.2 hc0s.le) hx1s
  have hsubV_b : b.pos '' Ioo (φ τ) σ' ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨houtB x (Ioo_subset_Ico_self hx), ?_⟩
    rw [← hK]
    rintro ⟨y, hy, hxy⟩
    have := hnb.inj (hsubB ⟨hy.1, hy.2.trans (hφτ_lt.le.trans hσ'.1.le)⟩)
      (hsubB ⟨(hφu_lt.trans hφr_lt).le.trans hx.1.le, hx.2.le⟩) hxy
    exact absurd (this ▸ hy.2) (not_le.2 hx.1)
  have hafterB : b.pos '' Ioo (φ τ) σ' ⊆ connectedComponentIn V side.center :=
    hcomp _ (isPreconnected_Ioo.image _ (hnb.cont.mono fun x hx =>
      hsubB ⟨(hφu_lt.trans hφr_lt).le.trans hx.1.le, hx.2.le⟩)) hsubV_b
      ⟨φ x1, hφx1, (hφ.pos x1 hx1).symm⟩
  -- assemble
  set C : SlitCode := ⟨Δ, δ, side⟩ with hC
  have hclear : C.clear U z := by
    refine ⟨fun y hy => hballU (ball_subset_ball hεU' (hΔ hy)), fun i h => ?_⟩
    have h1 : dist (z i) p < ε := hΔ h
    fin_cases i
    · exact absurd h1 (not_lt.2 hεz0)
    · exact absurd h1 (not_lt.2 hεz1)
  have cutA : Cut a C r u τ σ := by
    refine ⟨hur, hτ.1, hτs.trans hσ.1, hna.sub (hsubA ⟨(huτ.trans (hτs.trans hσ.1)).le, le_rfl⟩),
      hbefore, hτδ, hδΔ, huΔ, houtA, hσΔ, hbefore_a, hna.inj.mono hsubA, hna.cont.mono hsubA,
      hsr, hsideV, hafterA, huS.2⟩
  have huτ' : φ u < φ τ := hφu_lt.trans hφr_lt
  have cutB : Cut b C r' (φ u) (φ τ) σ' := by
    have hmemB : σ' ∈ Icc (φ u) σ' := ⟨(huτ'.trans (hφτ_lt.trans hσ'.1)).le, le_rfl⟩
    refine ⟨hφu_lt.trans hr'1, hr'2, hφτ_lt.trans hσ'.1, hnb.sub (hsubB hmemB), ?_, ?_, hδΔ, ?_,
      houtB, hσΔ', ?_, hnb.inj.mono hsubB, hnb.cont.mono hsubB, hsr, ?_, ?_, ?_⟩
    · intro x hx
      have hxw : x ∈ Icc w0 t :=
        ⟨(hwφu.trans (hφu_lt.trans hr'1)).le.trans hx.1, (hx.2.trans hφτ_lt).le⟩
      obtain ⟨y, hy, rfl⟩ := hφ.onto hxw
      rw [← hφ.pos y hy]
      have h1 : (r : ℝ) ≤ y := (hφ.mono.le_iff_le hmemr hy).1 (hr'1.le.trans hx.1)
      have h2 : y < τ := (hφ.mono.lt_iff_lt hy hmemτ).1 hx.2
      exact hbefore y ⟨h1, h2⟩
    · show b.pos (φ τ) ∉ δ.disk
      rw [← hφ.pos τ hmemτ]; exact hτδ
    · show b.pos (φ u) ∉ Δ.disk
      rw [← hφ.pos u hmemu]; exact huΔ
    · intro y hy hyu h
      rcases le_or_gt y w0 with h1 | h1
      · have h2 := hfar_b y hy h1
        have h3 := hfar_cl _ h
        linarith
      · have hyw : y ∈ Icc w0 t := ⟨h1.le, hyu.le.trans (hφ.maps hc0s.le hmemu).2⟩
        obtain ⟨x, hx, rfl⟩ := hφ.onto hyw
        have hxu : x < u := (hφ.mono.lt_iff_lt hx hmemu).1 hyu
        rw [← hφ.pos x hx] at h
        exact hbefore_a x (ha.down s hsI hx.2) hxu h
    · show side.disk ⊆ Δ.disk \ b.pos '' Icc (φ u) (φ τ)
      rw [hK]; exact hsideV
    · show b.pos '' Ioo (φ τ) σ' ⊆ connectedComponentIn (Δ.disk \ b.pos '' Icc (φ u) (φ τ))
        side.center
      rw [hK]; exact hafterB
    · show b.pos (φ u) ∈ closure Δ.disk
      rw [← hφ.pos u hmemu]; exact huS.2
  have hdat : datum k a u τ = datum k b (φ u) (φ τ) := by
    have hsub : Icc u τ ⊆ Icc c0 s := Icc_subset_Icc hc0u.le hτs.le
    have hcorr : Corr a b u τ (φ u) (φ τ) φ := by
      refine ⟨hφ.mono.mono hsub, hφ.cont.mono hsub, rfl, rfl, fun y hy => ?_,
        fun x hx => hφ.pos x (hsub hx)⟩
      have hyw : y ∈ Icc w0 t := ⟨hwφu.le.trans hy.1, hy.2.trans hφτ_lt.le⟩
      obtain ⟨x, hx, rfl⟩ := hφ.onto hyw
      exact ⟨x, ⟨(hφ.mono.le_iff_le hmemu hx).1 hy.1, (hφ.mono.le_iff_le hx hmemτ).1 hy.2⟩, rfl⟩
    have hIa : ∀ y ∈ Icc u τ, y ∈ a.I := fun y hy => ha.down s hsI (hsub hy).2
    have hma : Moving a u τ := fun y hy => ha.loc y (hIa y hy)
    have hmb : Moving b (φ u) (φ τ) := fun y hy =>
      hb.loc y (hb.down t htI (hy.2.trans hφτ_lt.le))
    refine Prod.ext (piece_eq_of_corr huτ huτ' hcorr (hcaon.mono hsub)
      (hnb.cont.mono (Icc_subset_Icc (hbw0.trans hwφu.le)
        (hφτ_lt.le.trans (by linarith [hnb.pos]))))) ?_
    ext v
    constructor
    · rintro ⟨x, y, hux, hxy, hyτ, rfl⟩
      have hx : x ∈ Icc c0 s := hsub ⟨hux, hxy.le.trans hyτ⟩
      have hy : y ∈ Icc c0 s := hsub ⟨hux.trans hxy.le, hyτ⟩
      refine ⟨φ x, φ y, hφ.mono.monotoneOn hmemu hx hux, hφ.mono hx hy hxy,
        hφ.mono.monotoneOn hy hmemτ hyτ, ?_⟩
      rw [hφ.pos x hx, hφ.pos y hy, hh x y ⟨hx, hy, hxy⟩]
    · rintro ⟨x', y', hux, hxy, hyτ, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hcorr.onto (show x' ∈ Icc (φ u) (φ τ) from
        ⟨hux, hxy.le.trans hyτ⟩)
      obtain ⟨y, hy, rfl⟩ := hcorr.onto (show y' ∈ Icc (φ u) (φ τ) from
        ⟨hux.trans hxy.le, hyτ⟩)
      have hxy' : x < y := (hcorr.mono.lt_iff_lt hx hy).1 hxy
      refine ⟨x, y, hx.1, hxy', hy.2, ?_⟩
      rw [hφ.pos x (hsub hx), hφ.pos y (hsub hy), hh x y ⟨hsub hx, hsub hy, hxy'⟩]
  exact ⟨C, r, r', u, τ, σ, φ u, φ τ, σ', hclear, cutA, cutB, hdat, hτs, hσ.1, hφτ_lt, hσ'.1⟩

/-! ### From equal continuations to a match -/

theorem slitMatch {k : ℝ} {U : Set ℂ} {a b : Passage} {s t : ℝ} {c : SlitCode} {r r' : ℚ}
    {u τ σ u' τ' σ' : ℝ} (ha : Arc U a) (hb : Arc U b) (hf : a.freshAt b s t)
    (hm : a.matchedIn b k s t) (hca : Cut a c r u τ σ) (hcb : Cut b c r' u' τ' σ')
    (hs : τ < s) (hs' : s < σ) (ht : τ' < t) (ht' : t < σ')
    (he : a.piece τ σ = b.piece τ' σ') : a.matchedOut b k s t := by
  obtain ⟨hfa, hfb, hpos⟩ := hf
  obtain ⟨da, hna⟩ := arcNear_of_localArc hfa.1
  obtain ⟨db, hnb⟩ := arcNear_of_localArc hfb.1
  have hda := hna.pos
  have hdb := hnb.pos
  have hsI : s ∈ a.I := hna.sub ⟨by linarith, by linarith⟩
  have htI : t ∈ b.I := hnb.sub ⟨by linarith, by linarith⟩
  have huτ : u < τ := hca.ur.trans hca.rτ
  have huτ' : u' < τ' := hcb.ur.trans hcb.rτ
  have hsubA : Icc τ σ ⊆ Icc u σ := Icc_subset_Icc_left huτ.le
  have hsubB : Icc τ' σ' ⊆ Icc u' σ' := Icc_subset_Icc_left huτ'.le
  have hmb : Moving b τ' σ' := fun y hy => hb.loc y (hb.down σ' hcb.mem hy.2)
  obtain ⟨ψ, hψ⟩ := corr_of_piece_eq hca.τσ hcb.τσ (hca.cont.mono hsubA)
    (hca.simple.mono hsubA) (hcb.cont.mono hsubB) hmb he
  have hsm : s ∈ Icc τ σ := ⟨hs.le, hs'.le⟩
  have hψs : ψ s = t := by
    refine hcb.simple (hsubB (hψ.maps hca.τσ.le hsm)) (hsubB ⟨ht.le, ht'.le⟩) ?_
    rw [← hψ.pos s hsm, hpos]
  obtain ⟨c0, w0, φ, hac0, hc0s, hbw0, hw0t, hφ, hh⟩ := germ_before (k := k) ha hb hna hnb hm
  have hψc : ContinuousAt ψ s := hψ.cont.continuousAt (Icc_mem_nhds hs hs')
  have hψt : Tendsto ψ (𝓝 s) (𝓝 t) := hψs ▸ hψc.tendsto
  -- the right end
  obtain ⟨e, he1, he2⟩ : ∃ e, e ∈ Ioo s (min σ (s + da)) ∧ ψ e < t + db := by
    have h1 : ∀ᶠ x in 𝓝[>] s, x ∈ Ioo s (min σ (s + da)) ∧ ψ x < t + db :=
      Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hs' (by linarith)))
        (mem_nhdsWithin_of_mem_nhds (hψt.eventually (Iio_mem_nhds (by linarith))))
    exact h1.exists
  -- the left end, where `ψ` is the germ
  obtain ⟨c', hc'1, hc'2⟩ : ∃ c', c' ∈ Ioo (max c0 τ) s ∧ t - db < ψ c' := by
    have h1 : ∀ᶠ x in 𝓝[<] s, x ∈ Ioo (max c0 τ) s ∧ t - db < ψ x :=
      Filter.Eventually.and (Ioo_mem_nhdsLT (max_lt hc0s hs))
        (mem_nhdsWithin_of_mem_nhds (hψt.eventually (Ioi_mem_nhds (by linarith))))
    exact h1.exists
  have hc0c' : c0 < c' := (le_max_left _ _).trans_lt hc'1.1
  have hτc' : τ < c' := (le_max_right _ _).trans_lt hc'1.1
  have heσ : e < σ := he1.2.trans_le (min_le_left _ _)
  have heda : e < s + da := he1.2.trans_le (min_le_right _ _)
  have hce : c' < e := hc'1.2.trans he1.1
  have hsub : Icc c' e ⊆ Icc τ σ := Icc_subset_Icc hτc'.le heσ.le
  have hc'm : c' ∈ Icc τ σ := hsub (left_mem_Icc.2 hce.le)
  have hem : e ∈ Icc τ σ := hsub (right_mem_Icc.2 hce.le)
  have hmono : StrictMonoOn ψ (Icc c' e) := hψ.mono.mono hsub
  have hψe : t < ψ e := hψs ▸ hψ.mono hsm hem he1.1
  have hcorr : Corr a b c' e (ψ c') (ψ e) ψ := by
    refine ⟨hmono, hψ.cont.mono hsub, rfl, rfl, fun y hy => ?_, fun x hx => hψ.pos x (hsub hx)⟩
    have hy' : y ∈ Icc τ' σ' :=
      ⟨(hψ.maps hca.τσ.le hc'm).1.trans hy.1, hy.2.trans (hψ.maps hca.τσ.le hem).2⟩
    obtain ⟨x, hx, rfl⟩ := hψ.onto hy'
    exact ⟨x, ⟨(hψ.mono.le_iff_le hc'm hx).1 hy.1, (hψ.mono.le_iff_le hx hem).1 hy.2⟩, rfl⟩
  have hA : Icc c' e ⊆ Icc (s - da) (s + da) :=
    Icc_subset_Icc (hac0.trans hc0c'.le) heda.le
  have hB : Icc (ψ c') (ψ e) ⊆ Icc (t - db) (t + db) := Icc_subset_Icc hc'2.le he2.le
  have heq : ∀ x ∈ Icc c' s, ψ x = φ x := by
    intro x hx
    have hxψ : x ∈ Icc c' e := ⟨hx.1, hx.2.trans he1.1.le⟩
    have hxφ : x ∈ Icc c0 s := ⟨hc0c'.le.trans hx.1, hx.2⟩
    have h1 : φ x ∈ Icc (t - db) (t + db) := by
      have := hφ.maps hc0s.le hxφ
      exact ⟨hbw0.trans this.1, this.2.trans (by linarith)⟩
    refine hnb.inj (hB (hcorr.maps hce.le hxψ)) h1 ?_
    rw [← hcorr.pos x hxψ, hφ.pos x hxφ]
  obtain ⟨m, hm1, hm2⟩ := exists_between hc'1.2
  have hall : ∀ p q, (p, q) ∈ secantDomain (Icc c' e) →
      a.offset + chi k * a.arg p q = b.offset + chi k * b.arg (ψ p) (ψ q) := by
    intro p q hpq
    have hc'c : c' ∈ Icc c' s := left_mem_Icc.2 hc'1.2.le
    have hmc : m ∈ Icc c' s := ⟨hm1.le, hm2.le⟩
    have h0 : a.offset + chi k * a.arg c' m = b.offset + chi k * b.arg (ψ c') (ψ m) := by
      rw [heq c' hc'c, heq m hmc]
      exact hh c' m ⟨⟨hc0c'.le, hc'1.2.le⟩, ⟨hc0c'.le.trans hm1.le, hm2.le⟩, hm1⟩
    exact heights_eq hcorr hce hna.lift hnb.lift hA hB
      (p₀ := c') (q₀ := m) ⟨left_mem_Icc.2 hce.le, ⟨hm1.le, (hm2.trans he1.1).le⟩, hm1⟩ h0 hpq
  have hsub2 : Icc s e ⊆ Icc c' e := Icc_subset_Icc_left hc'1.2.le
  have hsc : s ∈ Icc c' e := ⟨hc'1.2.le, he1.1.le⟩
  have hfin : Corr a b s e t (ψ e) ψ := by
    refine ⟨hmono.mono hsub2, hcorr.cont.mono hsub2, hψs, rfl, fun y hy => ?_,
      fun x hx => hcorr.pos x (hsub2 hx)⟩
    have hy' : y ∈ Icc (ψ c') (ψ e) :=
      ⟨(hψs ▸ (hmono.monotoneOn (left_mem_Icc.2 hce.le) hsc hc'1.2.le)).trans hy.1, hy.2⟩
    obtain ⟨x, hx, rfl⟩ := hcorr.onto hy'
    refine ⟨x, ⟨(hmono.le_iff_le hsc hx).1 (hψs.symm ▸ hy.1), hx.2⟩, rfl⟩
  have hgood : Good a b k s e ψ s := by
    refine Eventually.of_forall fun z h1 h2 h3 => ?_
    exact hall _ _ ⟨hsub2 h1, hsub2 h2, h3⟩
  have heI : e ∈ a.I := hna.sub (hA (right_mem_Icc.2 hce.le))
  have hψeI : ψ e ∈ b.I := hnb.sub (hB (right_mem_Icc.2 (hcorr.mono
    (left_mem_Icc.2 hce.le) (right_mem_Icc.2 hce.le) hce).le))
  refine ⟨e, heI, ψ e, hψeI, he1.1, hψe, ?_⟩
  refine agreesOn_of_corr he1.1 hψe hfin (hna.cont.mono (hsub2.trans hA))
    (hna.inj.mono (hsub2.trans hA)) (hnb.cont.mono ?_) (fun y hy => ha.loc y (ha.down e heI hy.2))
    (fun y hy => hb.loc y (hb.down _ hψeI hy.2)) (left_mem_Icc.2 he1.1.le) hgood
  exact (Icc_subset_Icc_left (hψs ▸ (hmono.monotoneOn (left_mem_Icc.2 hce.le) hsc
    hc'1.2.le))).trans hB

end IGBlueprint.Lib.N27_3
