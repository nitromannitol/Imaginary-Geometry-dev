import IGBlueprint.Lib.N72_3FinRooDefs
import IGBlueprint.Lib.N56_4FinLft
import IGBlueprint.Lib.N55_1FinMss
import IGBlueprint.Lib.N53_4FinLcl
import IGBlueprint.Lib.N56_2FinDat

/-!
# Node 72.3: the lifted ray along its lenses

`clock`: the clock between the lift and a path which gives the strip curve. `Ps`: the path between the walls: it visits the walls backwards, it does not
return to a lens, it leaves the walls at once. `ps_low`: below eight, from the run through the lenses. `ps_high`: from eight on there is one lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono pk pk_injective lineArc lineArc_mid)
open IGBlueprint.Lib.N48_4Fin (Ck Chd Run strip stp stp_mid sig_mem sig_lt lt_sig exists_wal real_mem)
open IGBlueprint.Lib.N55_1Fin (Bd Wl Vw Vs packed_inj)
open IGBlueprint.Lib.N53_4Fin (Own Pst)
open IGBlueprint.Lib.N53_5Fin (Hi way)

variable {K : ℝ} {a c : Passage} {T : Set Lens} {d : InwardLift} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ}

theorem clock (hd : d.valid) {F : ℝ → Sph} {χ : ℝ → ℝ} (hX : Ck (strip d.L) F χ) :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ (∀ t, θ t ∈ Ioo (0:ℝ) 1) ∧ (∀ u ∈ Ioo (0:ℝ) 1, ∃ t, θ t = u) ∧ ∀ t, F (θ t) = packed (d.L t) := by
  obtain ⟨A, hA, hAm, hAs, hAr⟩ := N56_4Fin.exists_time hd
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : ∀ t, ∃ u ∈ Icc (0:ℝ) 1, χ u = A t := fun t => hX.surj (Ioo_subset_Icc_self (hAm t))
  choose θ hθ e using h2
  have hm : ∀ t, θ t ∈ Ioo (0:ℝ) 1 := fun t => by
    refine ⟨lt_of_le_of_ne (hθ t).1 fun h => ?_, lt_of_le_of_ne (hθ t).2 fun h => ?_⟩
    · have := e t; rw [← h, hX.zero] at this; exact absurd (hAm t).1 (this ▸ lt_irrefl _)
    · have := e t; rw [h, hX.one] at this; exact absurd (hAm t).2 (this ▸ lt_irrefl _)
  refine ⟨θ, fun s t hst => (hX.mono.lt_iff_lt (hθ s) (hθ t)).1 (by rw [e, e]; exact hA hst), hm, fun u hu => ?_, fun t => ?_⟩
  · have hu' := Ioo_subset_Icc_self hu
    have h3 : χ u ∈ Ioo (0:ℝ) 1 := ⟨by have := hX.mono h0 hu' hu.1; rwa [hX.zero] at this, by have := hX.mono hu' h1 hu.2; rwa [hX.one] at this⟩
    obtain ⟨t, ht⟩ := hAs _ h3
    exact ⟨t, hX.mono.injOn (hθ t) hu' ((e t).trans ht)⟩
  · rw [← hX.run _ (hθ t), e, hAr]

theorem strip_one (hd : d.valid) : (strip d.L).run 0 = pt 1 := by
  obtain ⟨hb, ht⟩ := N56_1Fin.re_ends hd
  have hF : ContinuousOn (fun u => pt (stp d.L u)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (N48_4Fin.stp_cont hd.2.2.2.1 hb ht)
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hF
  have := hψ.run 0 ⟨le_rfl, zero_le_one⟩
  rw [hψ.zero] at this
  exact this.trans (congrArg pt (N48_4Fin.stp_zero _))

/-- **The path between the walls.** -/
structure Ps (a c : Passage) (T : Set Lens) (d : InwardLift) : Prop where
  off : ∀ s t, s < t → ∃ q ∈ Ioo s t, d.L q ∈ upSet a.pos ∩ downSet c.pos
  bka : ∀ x y, x < y → ∀ t, d.L t = a.pos x → ∃ s < t, d.L s = a.pos y
  bkc : ∀ x y, x < y → ∀ t, d.L t = c.pos x → ∃ s < t, d.L s = c.pos y
  seg : ∀ l ∈ T, ∀ s t u, s < t → t < u → d.L s ∈ points l.dom → d.L u ∈ points l.dom → packed (d.L t) ∈ closure l.room

/-- A line which the strip curve visits backwards. -/
theorem back_line {b : Passage} (hb : N29_1.ProperLine b.pos) (hd : d.valid) (h : BackwardsOn (strip d.L) b.packedLine) {x y : ℝ} (hxy : x < y) {t : ℝ}
    (ht : d.L t = b.pos x) : ∃ s < t, d.L s = b.pos y := by
  obtain ⟨A, hA, hAm, hAs, hAr⟩ := N56_4Fin.exists_time hd
  have mx := N55_1Fin.line_on hb ⟨x, rfl⟩
  have my := N55_1Fin.line_on hb ⟨y, rfl⟩
  have h1 : b.packedLine.precedes (packed (b.pos x)) (packed (b.pos y)) := by
    have e : ∀ x, packed (b.pos x) = pt (lineArc b.pos (Real.sigmoid x)) := fun x => by rw [N48_4Fin.arc_sig]; rfl
    rw [e, e]
    exact (N29_5Fin.precedes_iff hb (Ioo_subset_Icc_self (sig_mem x)) (Ioo_subset_Icc_self (sig_mem y))).2 (Real.sigmoid_lt hxy).le
  obtain ⟨-, -, h2⟩ := (h.2 _ mx _ my).1 h1
  have hT := Ioo_subset_Icc_self (hAm t)
  have h3 : (strip d.L).firstTime {packed (b.pos x)} ≤ A t := csInf_le ⟨0, by
    rintro r (rfl | ⟨hr, -⟩)
    · exact zero_le_one
    · exact hr.1⟩ (.inr ⟨hT, by rw [hAr, ht]; rfl⟩)
  have h4 := N51_2Fin.run_ft (isClosed_singleton (x := packed (b.pos y))) (h.1 my)
  set u := (strip d.L).firstTime {packed (b.pos y)} with hu
  have hne : packed (b.pos x) ≠ packed (b.pos y) := fun e => hxy.ne (hb.inj (packed_inj e))
  have h4 : (strip d.L).run u = packed (b.pos y) := h4
  have h5 : u < A t := lt_of_le_of_ne (h2.trans h3) fun e => hne (by rw [← h4, e, hAr, ht])
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne (N4_1.firstTime_mem _ _).1 fun e => ?_
    rw [← e] at h4
    have h6 := N48_4Fin.sig_mem y
    have h7 : (strip d.L).run 0 = pt 1 := by
      show (strip d.L).start = _
      exact strip_one hd
    have h8 : pk (b.pos y) = 1 := OnePoint.coe_injective (h4.symm.trans h7)
    exact N29_5Fin.one_notMem_Diam (h8 ▸ N29_5Fin.pk_mem _)
  obtain ⟨s, hs⟩ := hAs u ⟨hu0, h5.trans (hAm t).2⟩
  exact ⟨s, hA.lt_iff_lt.1 (hs ▸ h5), packed_inj (by rw [← hAr, hs, h4])⟩

variable {l : Lens}

/-- A lens which meets the closure of another lens of the family is this lens. -/
theorem same_dom (inc : ∀ l ∈ T, l.incident a c) (one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l') {l l' : Lens} (hl : l ∈ T) (hl' : l' ∈ T)
    {z : ℂ} (h : z ∈ points l.dom) (h' : z ∈ closure (points l'.dom)) : l = l' := by
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h' _ l.dom.isOpen h
  have hw : w ∈ points l.dom := hw
  obtain ⟨x, -, e⟩ := (inc l hl).2.1
  obtain ⟨x', -, e'⟩ := (inc l' hl').2.1
  refine one l hl l' hl' ?_
  rw [e] at hw ⊢; rw [e'] at hw' ⊢
  rw [connectedComponentIn_eq hw, connectedComponentIn_eq hw']

theorem lens_gap (hi : l.incident a c) : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := by
  obtain ⟨z, -, h⟩ := hi.2.1
  rw [h]; exact connectedComponentIn_subset _ _

/-- **Below eight.** -/
theorem ps_low {S : ℝ → ℂ} (hd : d.valid) (H : Run a c T B φ S) (hO : ∀ l ∈ T, Own (B l)) (hs : strip d.L = strip S)
    (ha : BackwardsOn (strip d.L) a.packedLine) (hc : BackwardsOn (strip d.L) c.packedLine) : Ps a c T d := by
  obtain ⟨χ, hX⟩ := H.exists_ck
  rw [← hs] at hX
  obtain ⟨θ, hθ, hm, hsu, hr⟩ := clock hd hX
  have hL : ∀ t, d.L t = S (lt (θ t)) := fun t => by
    have := hr t
    beta_reduce at this
    rw [stp_mid _ (hm t)] at this
    exact (packed_inj this).symm
  have hσ : StrictMono fun t => lt (θ t) := fun s t h => lt_strictMono (hm s) (hm t) (hθ h)
  have hσs : ∀ r, ∃ t, lt (θ t) = r := fun r => by
    obtain ⟨t, ht⟩ := hsu _ (sig_mem r)
    exact ⟨t, by rw [ht, lt_sig]⟩
  refine ⟨fun s t hst => ?_, fun x y hxy t ht => back_line H.str.la hd ha hxy ht, fun x y hxy t ht => back_line H.str.lc hd hc hxy ht, ?_⟩
  · obtain ⟨r, hr, h1, -⟩ := N53_4Fin.Run'.grow H hO le_rfl (hσ hst)
    obtain ⟨q, rfl⟩ := hσs r
    exact ⟨q, ⟨hσ.lt_iff_lt.1 hr.1, hσ.lt_iff_lt.1 hr.2⟩, by rw [hL]; exact h1⟩
  · intro l hl s t u h1 h2 h3 h4
    have key : ∀ r, S r ∈ points l.dom → ∃ v ∈ Ioo (0:ℝ) 1, φ l v = r := fun r hr => by
      rcases H.cov r with ⟨l', hl', v, hv, e⟩ | h
      · have hvI := Ioo_subset_Icc_self hv
        have h5 := H.path l' hl' v hvI
        have h6 : S r ∈ closure (points l'.dom) := by
          rw [← e, h5]
          exact (N48_4Fin.lens_point (H.inc l' hl').1 (H.cpt l' hl') (N48_4Fin.exch_closure ((H.ch l' hl').sub ⟨v, hvI, rfl⟩))).2
        rw [same_dom H.inc H.one hl hl' hr h6]
        exact ⟨v, hv, e⟩
      · have := (lens_gap (H.inc l hl) hr).1
        obtain ⟨x, hx⟩ := h.1
        exact absurd this (hx ▸ (N29_5Fin.range_notMem_sides H.str.la x).1)
    rw [hL] at h3 h4
    obtain ⟨v, hv, e1⟩ := key _ h3
    obtain ⟨v', hv', e2⟩ := key _ h4
    have hvv : v < v' := ((H.mono l hl).lt_iff_lt (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hv')).1 (by rw [e1, e2]; exact hσ (h1.trans h2))
    have hsub : Icc v v' ⊆ Icc 0 1 := Icc_subset_Icc hv.1.le hv'.2.le
    obtain ⟨x, hx, e3⟩ := intermediate_value_Icc hvv.le ((H.cont l hl).mono hsub) (show lt (θ t) ∈ Icc (φ l v) (φ l v') by
      rw [e1, e2]; exact ⟨(hσ h1).le, (hσ h2).le⟩)
    have hm := N48_4Fin.exch_closure ((H.ch l hl).sub ⟨x, hsub hx, rfl⟩)
    rw [hL, ← e3, H.path l hl x (hsub hx)]
    show packed (unpack (l.chart _)) ∈ _
    rw [(N48_4Fin.lens_point (H.inc l hl).1 (H.cpt l hl) hm).1]
    exact (H.inc l hl).1.2.2.2.1.mapsTo hm

/-- **From eight on.** -/
theorem ps_high {b : Curve} (hd : d.valid) (H : Hi a c l b) (hO : Own b) (hs : strip d.L = Curve.ofFun (way l b)) : Ps a c {l} d := by
  obtain ⟨χ, hX⟩ := H.exists_ck
  rw [← hs] at hX
  obtain ⟨θ, hθ, hm, hsu, hr⟩ := clock hd hX
  have hroom : ∀ t, packed (d.L t) ∈ closure l.room := fun t => by
    rw [← hr]; exact H.inc.1.2.2.2.1.mapsTo (H.mem (Ioo_subset_Icc_self (hm t)))
  have hwal := exists_wal H.str (T := {l}) (by rintro _ rfl; exact H.inc) (fun l' h' => ⟨l, rfl, (N46_3Fin.dom_full H.conn H.inc).trans
    (N46_3Fin.dom_full H.conn h').symm⟩) (by rintro _ rfl _ rfl _; rfl)
  obtain ⟨s₀, s₁, t₀, t₁, -, W, W'⟩ := hwal
  have key : ∀ {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}, N48_4Fin.Wal a c {l} f Z u w → ∀ x y, x < y → ∀ t, d.L t = f x → ∃ s < t, d.L s = f y := by
    intro f Z u w W x y hxy t ht
    have hfree : ∀ x, Real.sigmoid x ∈ Ioo (u l) (w l) := fun x => by
      obtain ⟨l', rfl, h⟩ := W.gap (Real.sigmoid x) (Ioo_subset_Icc_self (sig_mem x)) fun hZ => by
        obtain ⟨z', h1, -⟩ := W.con _ hZ (sig_mem x)
        rw [H.apart] at h1; exact h1
      exact h
    obtain ⟨x1, x2, h1, h2, h3⟩ := W.par l rfl _ _ (hfree x).1 (Real.sigmoid_lt hxy) (hfree y).2
    have e : ∀ x, pt (lineArc f (Real.sigmoid x)) = packed (f x) := fun x => by rw [N48_4Fin.arc_sig]; rfl
    rw [e] at h2 h3
    have hx1 : x1 ≠ 0 := by rcases h1 with h | h <;> [exact h.1.ne'; exact h.2.ne]
    have hx2 : x2 ≠ 0 := by rcases h1 with h | h <;> [exact (h.1.trans h.2).ne'; exact (h.1.trans h.2).ne]
    have hin := H.inc.1.2.2.2.1.injOn
    have hback : ∀ {v x' : ℝ}, v ∈ Icc (0:ℝ) 1 → x' ≠ 0 → way l b v = l.chart (realPt x') → b.run v = realPt (-x'⁻¹) := fun {v x'} hv hx' h => by
      have h4 := hin (H.mem hv) (real_mem x') h
      rw [← N55_1Fin.exch_real' hx', ← h4, N3_2.exchange_exchange]
    have hv := Ioo_subset_Icc_self (hm t)
    have h4 := hback hv hx1 (by rw [hr, ht, h2])
    have h5 := H.chd.order (θ t) hv (-x1⁻¹) (-x2⁻¹) (by
      rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩
      · have h6 := inv_strictAnti₀ h h'
        have h7 := inv_pos.2 (h.trans h')
        exact .inr ⟨by linarith, by linarith⟩
      · have h6 := (inv_lt_inv_of_neg h' (h.trans h')).2 h
        have h7 := inv_neg''.2 (h.trans h')
        exact .inl ⟨by linarith, by linarith⟩) ⟨θ t, ⟨hv.1, le_rfl⟩, h4⟩
    obtain ⟨v, hv2, h6⟩ := h5
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv2.1, hv2.2.trans hv.2⟩
    have h7 : way l b v = packed (f y) := by
      show l.chart (exchange (b.run v)) = _
      rw [h6, ← N55_1Fin.exch_real' hx2, N3_2.exchange_exchange, h3]
    have hne : v < θ t := lt_of_le_of_ne hv2.2 fun e => by
      have h8 := h7
      rw [e, hr, ht] at h8
      exact hxy.ne (W.line.inj (packed_inj h8))
    have hv0 : 0 < v := lt_of_le_of_ne hv2.1 fun e => by
      rw [← e] at h6
      have h8 := H.chd.st.symm.trans h6
      have h9 : (0:ℝ) = -x2⁻¹ := N9_8.realPt_injective (by simpa [realPt] using h8)
      exact neg_ne_zero.2 (inv_ne_zero hx2) h9.symm
    obtain ⟨s, hs⟩ := hsu v ⟨hv0, hne.trans (hm t).2⟩
    exact ⟨s, hθ.lt_iff_lt.1 (hs ▸ hne), packed_inj (by rw [← hr, hs, h7])⟩
  refine ⟨fun s t hst => ?_, key W, key W', fun l' hl' s t u _ _ _ _ => hl' ▸ hroom t⟩
  obtain ⟨v, hv, h1, -⟩ := hO.grow (θ s) (θ t) (hm s).1.le (hθ hst) (hm t).2.le
  obtain ⟨q, rfl⟩ := hsu v ⟨(hm s).1.trans hv.1, hv.2.trans (hm t).2⟩
  refine ⟨q, ⟨hθ.lt_iff_lt.1 hv.1, hθ.lt_iff_lt.1 hv.2⟩, ?_⟩
  obtain ⟨z, hz, e⟩ := H.inc.1.2.1 (N17_2Raw.mapsTo_exchange_half h1)
  have h2 := hr q
  rw [show way l b (θ q) = packed z from e.symm] at h2
  rw [← packed_inj h2]; exact lens_gap H.inc hz

end IGBlueprint.Lib.N72_3Fin.Roo
