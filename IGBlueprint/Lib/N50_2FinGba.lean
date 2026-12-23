import IGBlueprint.Lib.N57_2FinUnc
import IGBlueprint.Lib.N47_2FinLawPal
import IGBlueprint.Lib.N47_2FinLawEsc

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the two sides of a cell have the same turn

`two_br`: the argument along two walks from zero to a common point is the same, on a connected set off both walks which goes to infinity.
`Gst.two`: hence the two walks of a cell have the same argument at the beginning of the cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H)

/-- The argument along two walks to a common point. -/
theorem two_br {V W : ℝ → ℂ} (hV : Path01 V) (hW : Path01 W) (hV0 : V 0 = 0) (hW0 : W 0 = 0) {a b : ℝ} (ha : a ∈ Ico (0:ℝ) 1)
    (hb : b ∈ Ico (0:ℝ) 1) (e : V a = W b) {Q : Set ℂ} (hQ : IsPreconnected Q) (hQc : ∀ q ∈ Q, 0 ≤ q.im)
    (h1 : ∀ q ∈ Q, ∀ r ∈ Icc 0 a, V r ≠ q) (h2 : ∀ q ∈ Q, ∀ r ∈ Icc 0 b, W r ≠ q) (hinf : ∃ᶠ q in cobounded ℂ, q ∈ Q) :
    ∀ q ∈ Q, br V a q = br W b q := by
  have cV := hV.seg ha.2
  have cW := hW.seg hb.2
  have hc : ContinuousOn (fun q => br V a q - br W b q) Q := fun q hq =>
    ((N47_2FinLaw.br_cont ha.1 cV hV.zero (hQc q hq) (h1 q hq)).sub
      (N47_2FinLaw.br_cont hb.1 cW hW.zero (hQc q hq) (h2 q hq))).continuousWithinAt
  have hj : ∀ q ∈ Q, ∃ j : ℤ, br V a q - br W b q = j * fullTurn := fun q hq => by
    have k1 := N47_2FinLaw.br_argOf ha.1 cV (h1 q hq)
    have k2 := N47_2FinLaw.br_argOf hb.1 cW (h2 q hq)
    rw [e] at k1
    exact N27_1Fin.argOf_diff k1 k2
  obtain ⟨p, ⟨hp, k1⟩, k2⟩ := ((hinf.and_eventually (N47_2FinLaw.br_far ha.1 cV one_pos)).and_eventually
    (N47_2FinLaw.br_far hb.1 cW one_pos)).exists
  have k3 : br V a p - br W b p = 0 := by
    obtain ⟨j, hj⟩ := hj p hp
    rw [hV0] at k1
    rw [hW0] at k2
    have k4 : |(j : ℝ) * (2 * π)| < 2 := by
      have : (j : ℝ) * (2 * π) = br V a p - br W b p := hj.symm
      rw [this]
      rw [abs_lt] at k1 k2 ⊢
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    have hpi := Real.pi_gt_three
    have k5 : j = 0 := by
      rw [abs_lt] at k4
      have k6 : (-1 : ℝ) < j := by by_contra h; nlinarith [not_lt.1 h]
      have k7 : (j : ℝ) < 1 := by by_contra h; nlinarith [not_lt.1 h]
      have k8 : -1 < j := by exact_mod_cast k6
      have k9 : j < 1 := by exact_mod_cast k7
      omega
    rw [hj, k5, Int.cast_zero, zero_mul]
  intro q hq
  have := N29_1.connected_turn_constant hQ hc hj hq hp
  exact sub_eq_zero.1 (this.trans k3)

/-- A walk of a band in the plane. -/
abbrev wk (Z : BankPair) (s : Side) : ℝ → ℂ := fun t => value ((Z s).run t)

/-- A cell of a band in the half-plane whose walks go from zero to infinity. -/
structure Gst (Z : BankPair) (X : Curve) (T : Chamber) (f : SphereMap) : Prop where
  ord : Z.ordered X
  arc : ∀ s, Arc0 (Z s)
  fin : ∀ s, (Z s).run 1 = pole
  dsk : T ∈ Z.disks
  sub : T.U ⊆ half
  fit : Z.fits T f

variable {Z : BankPair} {X : Curve} {T : Chamber} {f : SphereMap}

section
variable (h : Gst Z X T f)
include h

theorem Gst.chord (s : Side) : halfChord (Z s) := ⟨(h.arc s).zero, h.fin s, (h.arc s).half⟩

theorem Gst.path (s : Side) : Path01 (wk Z s) ∧ wk Z s 0 = 0 ∧ Tendsto (wk Z s) (𝓝[<] (1 : ℝ)) (cobounded ℂ) := by
  obtain ⟨h1, h2, h3, -⟩ := N47_2FinLaw.path01_of (h.arc s).simple (h.chord s)
  exact ⟨h1, h2, h3⟩

theorem Gst.pt_wk (s : Side) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : pt (wk Z s t) = (Z s).run t := ((h.arc s).val ht).1

/-- The times of the edge. -/
theorem Gst.times (s : Side) : ∃ l e : ℝ, 0 ≤ l ∧ l < e ∧ e ≤ 1 ∧ (Z s).run l = T.leave ∧ (Z s).run e = T.enter ∧
    f (pt 0) = (Z s).run l ∧ f '' (realPt '' s.ray) = (Z s).run '' Ioo l e := by
  obtain ⟨l, hl, e, he, hlt, h1, h2, h3⟩ := edge_times (h.arc s).simple h.dsk
  refine ⟨l, e, hl.1, hlt, he.2, h1, h2, h.fit.1.1.2.1.trans h1.symm, ?_⟩
  rw [← h3, ← h.fit.2 s]; rfl

theorem Gst.val {z : ℂ} (hz : z ∈ closure H) : pt (localCoord f z) = f (pt z) := by
  refine N57_2Fin.pt_value fun e => ?_
  rcases (cl_iff.1 hz).lt_or_eq with h1 | h1
  · have h2 : f (pt z) ∈ T.U := h.fit.1.1.1.1.2.2.1.mapsTo ⟨z, h1, rfl⟩
    rw [show f (pt z) = pole from e] at h2
    exact N17_2Comp.pole_not_mem_half (h.sub h2)
  · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h1.symm
    rw [h2] at e
    rcases eq_or_ne z.re 0 with h3 | h3
    · obtain ⟨l, m, h0, hlt, hm, -, -, h4, -⟩ := h.times .left
      rw [h3, Complex.ofReal_zero] at e
      exact (h.arc .left).fin l ⟨h0, hlt.trans_le hm⟩ (h4.symm.trans e)
    · obtain ⟨s, hs⟩ : ∃ s : Side, z.re ∈ s.ray := by
        rcases lt_or_gt_of_ne h3 with h4 | h4
        · exact ⟨.left, show (0:ℝ) < -1 * z.re by linarith⟩
        · exact ⟨.right, show (0:ℝ) < 1 * z.re by linarith⟩
      obtain ⟨l, m, h0, hlt, hm, -, -, -, h5⟩ := h.times s
      have h6 : f (realPt z.re) ∈ (Z s).run '' Ioo l m := by rw [← h5]; exact ⟨_, ⟨_, hs, rfl⟩, rfl⟩
      obtain ⟨t, ht, h7⟩ := h6
      exact (h.arc s).fin t ⟨h0.trans ht.1.le, ht.2.trans_le hm⟩ (h7.trans e)

theorem Gst.cont : ContinuousOn (localCoord f) (closure H) := fun z hz => by
  have h1 : ContinuousAt value (f (pt z)) := by rw [← h.val hz]; exact N59_2Fin.continuousAt_value
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt) h1
    ((h.fit.1.1.1.2 (pt z) (clH_half hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => clH_half hw)

theorem Gst.inj : InjOn (localCoord f) (closure H) := fun z hz w hw e => by
  have h1 := h.val hz
  rw [e, h.val hw] at h1
  exact OnePoint.coe_injective (h.fit.1.2 (clH_half hz) (clH_half hw) h1.symm)

theorem Gst.memU {z : ℂ} (hz : z ∈ H) : f (pt z) ∈ T.U := h.fit.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩

theorem Gst.mapsH {z : ℂ} (hz : z ∈ H) : localCoord f z ∈ H := by
  obtain ⟨w, hw, e⟩ := h.sub (h.memU hz)
  show value (f (pt z)) ∈ H
  rw [← e]; exact hw

theorem Gst.maps {z : ℂ} (hz : z ∈ closure H) : localCoord f z ∈ closure H :=
  ((h.cont z hz).mono subset_closure).mem_closure hz fun _ hw => h.mapsH hw

theorem Gst.diff : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
  (h.fit.1.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => N17_2Comp.pole_not_mem_half (h.sub (e ▸ h.memU hz))).differentiableWithinAt

/-- The inside of the cell is off the walks. -/
theorem Gst.off (s : Side) {z : ℂ} (hz : z ∈ H) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : wk Z s t ≠ localCoord f z := fun e => by
  have h1 : (Z s).run t = f (pt z) := by rw [← h.pt_wk s ht, e, h.val (subset_closure hz)]
  exact disjoint_left.1 (disk_rim h.ord h.dsk) (h.memU hz) (rim_of (s := s) (h1 ▸ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩))

/-- **The clock of an edge.** -/
theorem Gst.clock (s : Side) : ∃ φ : ℝ → ℝ, ∃ l e : ℝ, 0 ≤ l ∧ l < e ∧ e ≤ 1 ∧ φ 0 = l ∧ (Z s).run l = T.leave ∧ ContinuousOn φ (Ici 0) ∧
    StrictMonoOn φ (Ici 0) ∧ (∀ u ∈ Ici (0:ℝ), φ u ∈ Ico l e) ∧ ∀ u ∈ Ici (0:ℝ), wk Z s (φ u) = localCoord f ((s.sign * u : ℝ) : ℂ) := by
  obtain ⟨l, e, h0, hlt, he, h1, h2, h3, h4⟩ := h.times s
  have hP := (h.path s).1
  have hex : ∀ u : ℝ, ∃ t, u ∈ Ici (0:ℝ) → t ∈ Ico l e ∧ wk Z s t = localCoord f ((s.sign * u : ℝ) : ℂ) ∧ (0 < u → l < t) := fun u => by
    by_cases hu : u ∈ Ici (0:ℝ)
    · rcases (show (0:ℝ) ≤ u from hu).lt_or_eq with h5 | h5
      · have h6 : f (realPt (s.sign * u)) ∈ (Z s).run '' Ioo l e := by
          rw [← h4]; refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
          show 0 < s.sign * (s.sign * u)
          cases s
          · show (0:ℝ) < -1 * (-1 * u); linarith
          · show (0:ℝ) < 1 * (1 * u); linarith
        obtain ⟨t, ht, h7⟩ := h6
        exact ⟨t, fun _ => ⟨⟨ht.1.le, ht.2⟩, congrArg value h7, fun _ => ht.1⟩⟩
      · refine ⟨l, fun _ => ⟨⟨le_rfl, hlt⟩, ?_, fun h => absurd h5.symm h.ne'⟩⟩
        rw [← h5, mul_zero, Complex.ofReal_zero]; exact (congrArg value h3).symm
    · exact ⟨0, fun h => absurd h hu⟩
  choose φ hφ using hex
  have hsub : ∀ u ∈ Ici (0:ℝ), φ u ∈ Ico (0:ℝ) 1 := fun u hu => ⟨h0.trans (hφ u hu).1.1, (hφ u hu).1.2.trans_le he⟩
  have h00 : φ 0 = l := by
    refine hP.inj (hsub 0 self_mem_Ici) ⟨h0, hlt.trans_le he⟩ ((hφ 0 self_mem_Ici).2.1.trans ?_)
    rw [mul_zero, Complex.ofReal_zero]; exact congrArg value h3
  have hreal : ∀ u : ℝ, ((s.sign * u : ℝ) : ℂ) ∈ closure H := fun u => cl_iff.2 (by simp)
  have hgc : ContinuousOn (fun u : ℝ => localCoord f ((s.sign * u : ℝ) : ℂ)) univ :=
    h.cont.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn fun u _ => hreal u
  have hcont : ContinuousOn φ (Ici 0) := fun u hu => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h5 := hP.inv (φ u) (hsub u hu) ε hε
    rw [(hφ u hu).2.1] at h5
    have h6 := ((hgc u (mem_univ u)).mono (subset_univ (Ici 0))).eventually h5
    filter_upwards [h6, self_mem_nhdsWithin] with v hv hv0
    exact hv (φ v) (hsub v hv0) (hφ v hv0).2.1
  have hinj : InjOn φ (Ici 0) := fun u hu v hv e => by
    have h5 := (hφ u hu).2.1
    rw [e, (hφ v hv).2.1] at h5
    have h6 := Complex.ofReal_injective (h.inj (hreal v) (hreal u) h5)
    cases s
    · have : -1 * v = -1 * u := h6; linarith
    · have : 1 * v = 1 * u := h6; linarith
  refine ⟨φ, l, e, h0, hlt, he, h00, h1, hcont, fun u hu v hv huv => ?_, fun u hu => (hφ u hu).1, fun u hu => (hφ u hu).2.1⟩
  have hv0 : 0 < v := lt_of_le_of_lt hu huv
  rcases (hcont.mono (fun w (hw : w ∈ Icc 0 v) => (hw.1 : w ∈ Ici (0:ℝ)))).strictMonoOn_of_injOn_Icc' hv0.le (hinj.mono fun w (hw : w ∈ Icc 0 v) => (hw.1 : w ∈ Ici (0:ℝ))) with h5 | h5
  · exact h5 ⟨hu, huv.le⟩ ⟨hv0.le, le_rfl⟩ huv
  · exfalso
    have h6 := h5 ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0
    have h7 := (hφ v hv).2.2 hv0
    rw [h00] at h6
    exact lt_asymm h6 h7

/-- **At the beginning of the cell the two walks have the same argument.** -/
theorem Gst.two {a b : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) (ea : (Z .left).run a = T.leave) (eb : (Z .right).run b = T.leave)
    {z : ℂ} (hz : z ∈ H) : br (wk Z .left) a (localCoord f z) = br (wk Z .right) b (localCoord f z) := by
  obtain ⟨φ, l, e, h0, hlt, he, h1, h2, -, h3, h4, h5⟩ := h.clock .left
  obtain ⟨pL, zL, iL⟩ := h.path .left
  obtain ⟨pR, zR, -⟩ := h.path .right
  have hal : a = l := (h.arc .left).simple ⟨ha.1, ha.2.le⟩ ⟨h0, (hlt.trans_le he).le⟩ (ea.trans h2.symm)
  have k1 : φ 1 ∈ Ioo a 1 := ⟨by rw [hal, ← h1]; exact h3 (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one, (h4 1 (mem_Ici.2 zero_le_one)).2.trans_le he⟩
  have hr : ((Side.left.sign * 1 : ℝ) : ℂ) ∈ closure H := cl_iff.2 (by simp)
  set p : ℂ := ((Side.left.sign * 1 : ℝ) : ℂ) with hp
  have hS : insert p H ⊆ closure H := insert_subset hr subset_closure
  let Q : Set ℂ := localCoord f '' insert p H ∪ wk Z .left '' Ioo a 1
  have hpQ : localCoord f p ∈ wk Z .left '' Ioo a 1 := ⟨_, k1, h5 1 (mem_Ici.2 zero_le_one)⟩
  have hQ : ∀ q ∈ Q, (∃ z ∈ H, localCoord f z = q) ∨ ∃ t ∈ Ioo a 1, wk Z .left t = q := by
    rintro q (⟨w, rfl | hw, rfl⟩ | hq)
    · exact Or.inr hpQ
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr hq
  refine two_br pL pR zL zR ha hb ?_ (Q := Q) ?_ ?_ ?_ ?_ ?_ _ (Or.inl ⟨z, Or.inr hz, rfl⟩)
  · exact congrArg value (ea.trans eb.symm)
  · refine IsPreconnected.union (localCoord f p) ⟨p, Or.inl rfl, rfl⟩ hpQ ?_ ?_
    · exact (convex_H.isPreconnected.subset_closure (subset_insert _ _) hS).image _ (h.cont.mono hS)
    · exact isPreconnected_Ioo.image _ (pL.cont.mono fun t ht => ⟨ha.1.trans ht.1.le, ht.2⟩)
  · intro q hq
    rcases hQ q hq with ⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩
    · exact (show (0:ℝ) < _ from h.mapsH hw).le
    · exact pL.up t ⟨ha.1.trans ht.1.le, ht.2⟩
  · intro q hq r hr
    rcases hQ q hq with ⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩
    · exact h.off .left hw ⟨hr.1, hr.2.trans_lt ha.2⟩
    · exact fun e => (hr.2.trans_lt ht.1).ne (pL.inj ⟨hr.1, hr.2.trans_lt ha.2⟩ ⟨ha.1.trans ht.1.le, ht.2⟩ e)
  · intro q hq r hr
    rcases hQ q hq with ⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩
    · exact h.off .right hw ⟨hr.1, hr.2.trans_lt hb.2⟩
    · intro e
      have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ha.1.trans ht.1.le, ht.2⟩
      have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.1, hr.2.trans_lt hb.2⟩
      have e1 : (Z .right).run r = (Z .left).run t := by rw [← h.pt_wk .right hr', ← h.pt_wk .left ht']; exact congrArg pt e
      have m1 : (Z .left).run t ∈ Z.contacts := ⟨⟨t, ⟨ht'.1, ht'.2.le⟩, rfl⟩, e1 ▸ ⟨r, ⟨hr'.1, hr'.2.le⟩, rfl⟩⟩
      have o1 : (Z .left).precedes T.leave ((Z .left).run t) := by
        refine ⟨h.dsk.2.1.1, m1.1, ?_⟩
        rw [← ea, N15_8Fin.firstTime_run (h.arc .left).simple ⟨ha.1, ha.2.le⟩, N15_8Fin.firstTime_run (h.arc .left).simple ⟨ht'.1, ht'.2.le⟩]
        exact ht.1.le
      have o2 := ((h.ord.2.1 _ h.dsk.2.1 _ m1).1 o1).2.2
      rw [← eb, ← e1, N15_8Fin.firstTime_run (h.arc .right).simple ⟨hb.1, hb.2.le⟩,
        N15_8Fin.firstTime_run (h.arc .right).simple ⟨hr'.1, hr'.2.le⟩] at o2
      have o3 : r = b := le_antisymm hr.2 o2
      rw [o3, eb, ← ea] at e1
      exact ht.1.ne ((h.arc .left).simple ⟨ha.1, ha.2.le⟩ ⟨ht'.1, ht'.2.le⟩ e1)
  · have h6 : ∀ᶠ t in 𝓝[<] (1:ℝ), wk Z .left t ∈ Q := by
      filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht using Or.inr ⟨t, ht, rfl⟩
    exact iL.frequently h6.frequently

end

end IGBlueprint.Lib.N50_2Fin
