import MoT.S15A4J
import MoT.S15A4Def
import MoT.S11TA
import MoT.S12E1E
import MoT.SrfOpen

/-!
# 15.A42, part K: the test succeeds

If the banks of the pieces near the root can be read, the size of a bead at the stub is the length of its interval, and the gaps of the stub
cover the real line up to the contact `-y`, except for the contacts of the chord, which have length zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.Sk15 MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)
open QuantumZipper (IsVagueLimitOnR)

variable {c : Curve} {q : Pocket} {p : Piece} {γ r x y t b L : ℝ} {h : HField} {F : SphereMap} {U : Region} {v w : Sph}

theorem ray_left : Side.left.ray = Iio 0 := by
  ext t
  show 0 < -1 * t ↔ t < 0
  constructor <;> intro h <;> linarith

/-- **The length of the left bank in a chart with the base `(-y,-x)`.** -/
theorem left_len (hF : ChordChart F U v w) (hU : pole ∉ U) (hψ : Conf (localCoord F) hWin hWin)
    (hB : F '' Side.left.physicalRay = realPt '' Ioo (-y) (-x)) (hx : 0 ≤ x) (hL : LengthReadings γ h)
    (hν : ∃ ν, IsVagueLimitOnR {0}ᶜ (lenSeq γ (chg γ hWin (localCoord F) h)) ν) :
    bankTotal γ (chg γ hWin (localCoord F) h) .left = qLen γ h (Ioo (-y) (-x)) := by
  obtain ⟨ν, hν⟩ := hν
  have e1 : qLenOn γ (Iio 0) (chg γ hWin (localCoord F) h) = ν.restrict (Iio 0) :=
    S11T.qLenOn_eq isOpen_Iio (S03A2.Vg.restrict hν isOpen_Iio fun t ht => ne_of_lt ht)
  let g : ℝ → ℝ := fun t => (value (F (realPt t))).re
  have hg : ∀ t < 0, g t ∈ Ioo (-y) (-x) ∧ F (realPt t) = realPt (g t) := fun t ht => by
    have h1 : F (realPt t) ∈ realPt '' Ioo (-y) (-x) := hB ▸ mem_image_of_mem F ⟨t, by rw [ray_left]; exact ht, rfl⟩
    obtain ⟨u, hu, e⟩ := h1
    have h2 : g t = u := by show (value (F (realPt t))).re = u; rw [← e]; rfl
    exact ⟨h2 ▸ hu, by rw [h2, e]⟩
  have himg : g '' Iio 0 = Ioo (-y) (-x) := by
    refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact (hg t ht).1) fun u hu => ?_
    have h1 : realPt u ∈ F '' Side.left.physicalRay := hB ▸ mem_image_of_mem _ hu
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
    rw [ray_left] at ht
    exact ⟨t, ht, N4_5D.realPt_inj ((hg t ht).2.symm.trans e)⟩
  obtain ⟨l, -, -⟩ := chart_fin hF hU
  have h1 := hL.chart (localCoord F) hψ (Iio 0) isOpen_Iio g (fun t ht => ⟨by linarith [(hg t ht).1.2], ?_⟩) (Iio 0) Subset.rfl measurableSet_Iio
  · rw [bankTotal_eq, S10.qLen_eq hν, ray_left, ← himg, ← h1, e1, Measure.restrict_apply_self]
  · rw [OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
    have h2 : ContinuousWithinAt F (closure half) (realPt t) := hF.1.2 _ (N9_8.realPt_mem_closure_half t)
    have h3 : Tendsto (fun z : ℂ => pt z) (𝓝[points hWin] (t : ℂ)) (𝓝[closure half] (realPt t)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
    have h4 := h2.tendsto.comp h3
    rw [(hg t ht).2] at h4
    exact h4.congr' (eventually_mem_nhdsWithin.mono fun z hz => l z hz)

theorem qLen_shift (h : HField) (b : ℝ) (A : Set ℝ) : qLen γ (shift h b) A = ENNReal.ofReal (Real.exp (γ / 2 * b)) * qLen γ h A := by
  unfold qLen
  rw [S11T.qLenOn_shift isOpen_compl_singleton, Measure.smul_apply, smul_eq_mul]

/-- The same for the piece of a bead at the stub and the field `h + b`. -/
theorem piece_len (hr : 0 < r) (hq : InStub c r q x y) (hp : IsPiece half (lw c) p) (hU : p.U = onSphere q.dom)
    (hB : p.F '' Side.left.physicalRay = realPt '' Ioo (-y) (-x)) (hL : LengthReadings γ h) (hb : BanksRead γ r h c) :
    bankTotal γ (chg γ hWin (localCoord p.F) (shift h b)) .left = qLen γ (shift h b) (Ioo (-y) (-x)) := by
  have hsub : p.U ⊆ pt '' Metric.ball 0 r := by
    rw [hU]
    exact image_mono fun z hz => Metric.closedBall_subset_ball (by linarith) (hq.sub hz)
  have hpole : pole ∉ p.U := fun hx => by
    obtain ⟨z, -, e⟩ := hsub hx
    exact OnePoint.coe_ne_infty z e
  have hconf := piece_conf hp
  rw [chg_shift hconf, bankTotal_eq, qLen_shift, qLen_shift, ← bankTotal_eq,
    left_len (hp.2 .left).1 hpole hconf hB hq.nonneg hL (hb p hp hsub)]

/-! ## Dilated charts -/

theorem weld_of (c : Curve) : ∃ x : Weld, x.c = c := ⟨⟨0, c, 0, 0⟩, rfl⟩

theorem lw_dil {a : ℝ} (ha : 0 < a) (hp : IsPiece half (lw c) p) : IsPiece half (lw c) (S12E1.dil a p) := by
  obtain ⟨x, rfl⟩ := weld_of c
  exact piece_dil (x := x) (s := .left) ha hp

theorem lw_field {a : ℝ} (ha : 0 < a) (hp : IsPiece half (lw c) p) (k : HField) :
    chg γ hWin (localCoord (S12E1.dil a p).F) k = chg γ hWin (mulChart a) (chg γ hWin (localCoord p.F) k) := by
  obtain ⟨x, rfl⟩ := weld_of c
  exact field_dil (x := x) (s := .left) ha hp k

theorem dil_chart (a : ℝ) (p : Piece) : (S12E1.dil a p).F = p.F ∘ dilation a := rfl

theorem dil_ray {a : ℝ} (ha : 0 < a) : dilation a '' Side.left.physicalRay = Side.left.physicalRay := by
  show dilation a '' (realPt '' Side.left.ray) = realPt '' Side.left.ray
  rw [ray_left]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨a * t, mul_neg_of_pos_of_neg ha ht, (dil_real a t).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨_, ⟨a⁻¹ * t, mul_neg_of_pos_of_neg (inv_pos.2 ha) ht, rfl⟩, ?_⟩
    rw [dil_real, mul_inv_cancel_left₀ ha.ne']

theorem base_img (hq : InStub c r q x y) : q.chart '' Side.left.physicalRay = realPt '' Ioo (-y) (-x) := by
  have h1 : bank q.chart q.side = realPt '' Ioo (-y) (-x) := hq.bank
  rwa [hq.side] at h1

/-- The size in the chart of a piece whose left bank is the interval. -/
theorem piece_size (hr : 0 < r) (hq : InStub c r q x y) (hp : IsPiece half (lw c) p) (hU : p.U = onSphere q.dom)
    (hB : p.F '' Side.left.physicalRay = realPt '' Ioo (-y) (-x)) (hL : LengthReadings γ h) (hb : BanksRead γ r h c) :
    beadLen γ .left (Bead.of γ (chg γ hWin (localCoord p.F) (shift h b))) = qLen γ (shift h b) (Ioo (-y) (-x)) := by
  have h0 := piece_len (b := b) hr hq hp hU hB hL hb
  have h1 : ∀ a : ℝ, 0 < a → bankTotal γ (chg γ hWin (mulChart a) (chg γ hWin (localCoord p.F) (shift h b))) .left =
      bankTotal γ (chg γ hWin (localCoord p.F) (shift h b)) .left := fun a ha => by
    have hB2 : (S12E1.dil a p).F '' Side.left.physicalRay = realPt '' Ioo (-y) (-x) := by
      rw [dil_chart, image_comp, dil_ray ha, hB]
    rw [← lw_field ha hp, piece_len (b := b) hr hq (lw_dil ha hp) hU hB2 hL hb, h0]
  exact (beadLen_eq h1).trans h0

/-- **The size of a bead at the stub is the length of its interval.** -/
theorem bead_size (hc : Good c) (hr : 0 < r) (hq : InStub c r q x y) (hL : LengthReadings γ h) (hb : BanksRead γ r h c) :
    beadLen γ .left (Bead.of γ (chg γ hWin (localCoord q.chart) (shift h b))) = qLen γ (shift h b) (Ioo (-y) (-x)) := by
  obtain ⟨p, hp, hU, hF, -⟩ := pocket_piece_chart hc hq.chord hq.side
  have h1 := piece_size (b := b) hr hq hp hU (by rw [hF]; exact base_img hq) hL hb
  rwa [hF] at h1

/-- **The test succeeds** if the length before the contact `-y` is at least `L + 1`. -/
theorem test_mem (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (hL : LengthReadings γ h) (h0 : qLen γ h c.realTrace = 0)
    (hb : BanksRead γ r h c) (hy : 0 < y) (hyk : realPt (-y) ∈ (c.stub r).trace)
    (hlen : ENNReal.ofReal (L + 1) ≤ qLen γ (shift h b) (Ioo (-y) 0)) : (b, near r h, c.stub r) ∈ test γ L r := by
  set D : Dat r := (b, near r h, c.stub r)
  have hk := stub_sub hc hr hr'
  have hc0 := con_zero hc hr hr'
  have hy1 : y ≤ 1 := by
    obtain ⟨T, hT, h1, h2⟩ := stub_spec hc.2.1 hr hr'
    have h3 := hyk
    rw [h1] at h3
    obtain ⟨u, hu, e⟩ := h3
    obtain ⟨z, hz, e'⟩ := h2 u hu
    have e2 : z = ((-y : ℝ) : ℂ) := OnePoint.coe_injective (e'.trans e)
    rw [e2, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hy] at hz
    linarith
  let J : ℕ → Set ℝ := fun n => if (raw γ r D n).isSome then Ioo (-(hi (c.stub r) (ts n))) (-(lo (c.stub r) (ts n))) else ∅
  have hJ : ∀ n, qLen γ (shift h b) (J n) ≤ entry (beadLen γ .left) ((raw γ r D).map (Bead.of γ)) n := fun n => by
    by_cases hn : (raw γ r D n).isSome
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨h1, rfl⟩ := raw_some hv
      obtain ⟨q, x', y', hq, -, h2, h3, -, α, hα, h4⟩ := gap_data hc hr hr' h1.1 h1.2.1
      obtain ⟨p, hp, hU, hF, -⟩ := pocket_piece_chart hc hq.chord hq.side
      have e1 : J n = Ioo (-y') (-x') := by rw [← h2, ← h3]; exact ite_eq_left hn
      have e2 : entry (beadLen γ .left) ((raw γ r D).map (Bead.of γ)) n = beadLen γ .left (Bead.of γ (kfield γ r D (ts n))) := by
        simp [entry, RawChain.map, hv]
      rw [e1, e2, kfield_bead hc hp hq.chord hq.side hU h1 hα h4, hF, bead_size hc hr hq hL hb]
    · have e1 : J n = ∅ := ite_eq_right hn
      rw [e1, measure_empty]; exact zero_le
  have hcov : Ioo (-y) 0 ⊆ c.realTrace ∪ ⋃ n, J n := fun s hs => by
    by_cases hsc : s ∈ c.realTrace
    · exact Or.inl hsc
    refine Or.inr (mem_iUnion.2 ?_)
    have ht : 0 < -s := by linarith [hs.2]
    have hg : IsGap (c.stub r) (-s) := ⟨fun h1 => hsc (by have := hk h1; rwa [neg_neg] at this), y, ⟨by linarith [hs.1], hy1⟩, hyk⟩
    obtain ⟨q, x', y', hq, hst⟩ := exists_inStub hc hr hr' ht hg
    obtain ⟨n, hn⟩ : ∃ n, ts n ∈ Ioo x' y' := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hq.lt)
    obtain ⟨-, -, -, -, -, -, -, h3, -⟩ := gap_data hc hr hr' (hq.nonneg.trans_lt hn.1) (hq.gap hr' hk hn)
    have h4 : list γ r D n = some (lo (c.stub r) (ts n), kfield γ r D (ts n)) := dite_eq_left h3
    obtain ⟨n', h5, h6⟩ := canon_exists (g := list γ r D) (n := n) (by rw [h4]; rfl)
    have h5' : (raw γ r D n').isSome := h5
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h5'
    obtain ⟨h7, rfl⟩ := raw_some hv
    obtain ⟨q2, x2, y2, hq2, -, h8, h9, -⟩ := gap_data hc hr hr' h7.1 h7.2.1
    have e1 : lo (c.stub r) (ts n') = x' := by
      rw [← hq.lo_eq hk hc0 hn]
      have e3 : lab (canon (list γ r D)) n' = lo (c.stub r) (ts n') := by
        show lab (raw γ r D) n' = _
        rw [lab, hv]; rfl
      rw [← e3, h6, lab, h4]; rfl
    obtain rfl : x2 = x' := h8.symm.trans e1
    have hlast := (S12G.same_pocket hc hq.chord hq2.chord (dom_unique hc hr hr' hq hq2)).2.2
    have e2 : y' = y2 := neg_injective (N4_5D.realPt_inj (by rw [← hq.last, ← hq2.last, hlast]))
    refine ⟨n', ?_⟩
    have e4 : J n' = Ioo (-(hi (c.stub r) (ts n'))) (-(lo (c.stub r) (ts n'))) := ite_eq_left h5'
    rw [e4, h8, h9, ← e2]
    exact ⟨by linarith [hst.2], by linarith [hst.1]⟩
  show ENNReal.ofReal L ≤ ∑' n, entry (beadLen γ .left) ((raw γ r D).map (Bead.of γ)) n
  calc ENNReal.ofReal L ≤ ENNReal.ofReal (L + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ qLen γ (shift h b) (Ioo (-y) 0) := hlen
    _ ≤ qLen γ (shift h b) (c.realTrace ∪ ⋃ n, J n) := measure_mono hcov
    _ ≤ qLen γ (shift h b) c.realTrace + qLen γ (shift h b) (⋃ n, J n) := measure_union_le _ _
    _ = qLen γ (shift h b) (⋃ n, J n) := by rw [qLen_shift _ _ c.realTrace, h0, mul_zero, zero_add]
    _ ≤ ∑' n, qLen γ (shift h b) (J n) := measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum hJ

end MoT.S15A4
