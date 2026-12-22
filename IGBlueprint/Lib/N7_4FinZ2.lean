import IGBlueprint.Lib.N7_4FinZ

/-!
# Node 7.4: the state after a connector

`match_conn`: crossing an inactive interval in the pocket of the first line is crossing it in the
half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Fit Side1 Stop Trav Cls realPt_mem realPt_inj sign_ne sign_opp realPt_zero shut)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk bk_congr ch arcOf actS conS sit nxt mvW)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {m : Curve} {x₀ : ℝ} {P : Curve} {g : SphereMap}

theorem translate_aff (x : ℝ) : translate (x : ℂ) = aff 1 x := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + x) = pt (((1 : ℝ) : ℂ) * z + x)
    rw [Complex.ofReal_one, one_mul]

/-- **The connector, seen from the pocket.** -/
theorem line_match (hm : Line m) (hg : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e)
    (h0 : 0 ≤ s.sign * x₀) (he : 0 ≤ s.sign * e) {x y : ℝ} (hx0 : 0 < s.sign * x) (hy0 : 0 < s.sign * y)
    (hxy : (pk s m).chart (realPt (x + x₀)) = realPt (y + e)) :
    (linePiece 0 x).map (pkc s e m) = (linePiece 0 y).map (aff 1 e) := by
  have hE := pkc_emb hm hg hx
  have hA : Emb (aff 1 e) := Emb.aff one_pos e
  obtain ⟨tx, sx, trx⟩ := N7_3Fin.trav_translate hx0
  obtain ⟨ty, sy, try'⟩ := N7_3Fin.trav_translate hy0
  obtain ⟨a1, a2, a3⟩ := N7_3Fin.map_facts tx.walk.sub hE.cont
  obtain ⟨b1, b2, b3⟩ := N7_3Fin.map_facts ty.walk.sub hA.cont
  have es : ∀ y : ℝ, s.sign * (s.sign * y) = y := fun y => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have hch : ∀ z : ℝ, 0 < s.sign * z → pkc s e m (realPt z) = realPt (s.sign * tht s e m x₀ (s.sign * z) + e) := by
    intro z hz
    rw [pkc_eq hm hg hx (realPt_mem z)]
    show (pk s m).chart (aff 1 x₀ (realPt z)) = _
    rw [aff_real]
    have := (tht_real (e := e) hm hg h0 hz).1
    rwa [es] at this
  have hc0 : pkc s e m (pt 0) = realPt e := pkc_zero hm hg hx
  have hcx : pkc s e m (realPt x) = realPt (y + e) := by
    rw [pkc_eq hm hg hx (realPt_mem x)]
    show (pk s m).chart (aff 1 x₀ (realPt x)) = _
    rw [aff_real, hxy]
  have hTx : tht s e m x₀ (s.sign * x) = s.sign * y := by
    have h1 := hch x hx0
    rw [hcx] at h1
    have h2 := realPt_inj h1
    have h3 : s.sign * tht s e m x₀ (s.sign * x) = y := by linarith
    rw [← h3, es]
  have hmono := tht_mono (e := e) hm hg h0
  refine N9_4Fin.simple_eq (simple_map' sx (hE.cont.mono tx.walk.sub) (hE.inj.mono tx.walk.sub))
    (simple_map' sy (hA.cont.mono ty.walk.sub) (hA.inj.mono ty.walk.sub)) ?_ ?_ ?_
  · rw [a3, b3, trx, try']
    ext p
    constructor
    · rintro ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
      rcases h1.lt_or_eq with h3 | h3
      · refine ⟨realPt (s.sign * tht s e m x₀ (s.sign * z)), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · rw [es]; exact (tht_pos hm hg hx h0 h3).le
        · rw [es, ← hTx]; exact hmono.monotoneOn h1 hx0.le h2
        · rw [aff_real, hch z h3]
      · have : z = 0 := (mul_eq_zero.1 h3.symm).resolve_left (sign_ne s)
        refine ⟨realPt 0, ⟨0, ⟨by rw [mul_zero], by rw [mul_zero]; exact hy0.le⟩, rfl⟩, ?_⟩
        rw [this, aff_real, zero_add, realPt_zero, hc0]
    · rintro ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
      rcases h1.lt_or_eq with h3 | h3
      · obtain ⟨r, hr, hr'⟩ := tht_surj hm hg hx h0 he h3
        refine ⟨realPt (s.sign * r), ⟨_, ⟨by rw [es]; exact hr.le, ?_⟩, rfl⟩, ?_⟩
        · rw [es]
          by_contra hcon
          have := hmono hx0.le hr.le (not_le.1 hcon)
          rw [hTx, hr'] at this
          linarith
        · rw [hch _ (by rw [es]; exact hr), es, hr', es, aff_real]
      · have : z = 0 := (mul_eq_zero.1 h3.symm).resolve_left (sign_ne s)
        refine ⟨realPt 0, ⟨0, ⟨by rw [mul_zero], by rw [mul_zero]; exact hx0.le⟩, rfl⟩, ?_⟩
        rw [this, aff_real, zero_add, realPt_zero, hc0]
  · rw [a1, b1, tx.walk.start, ty.walk.start, hc0, ← realPt_zero, aff_real, zero_add]
  · have f1 : (linePiece 0 x).finish = realPt x := by
      rw [tx.tip, translate_aff, ← realPt_zero, aff_real, zero_add]
    have f2 : (linePiece 0 y).finish = realPt y := by
      rw [ty.tip, translate_aff, ← realPt_zero, aff_real, zero_add]
    rw [a2, b2, f1, f2, hcx, aff_real]

/-- **The state after a connector.** -/
theorem match_conn (hk : ordinary k) (hg : ContinuousOn g (closure half)) (hP : P.finish = g (realPt e))
    (hm : Line m) (hgm : m ∈ Gd s) (hx : (pk s m).chart (realPt x₀) = realPt e) (h0 : 0 ≤ s.sign * x₀)
    (he : 0 ≤ s.sign * e) (hc : Cls k s (wdOf k (hin k s w m) x₀)) (hne : sit s (oword k s w e) ≠ ∅) :
    conS k s (xin k s P g e w m) = xin k s
      (P.join (((linePiece 0 (nxt s (oword k s w e))).map (aff 1 e)).map g)) g (nxt s (oword k s w e) + e) w m := by
  have hk0 := hk.1
  have hi := iw_eq (w := w) hk0 hm hgm hx
  obtain ⟨-, h2⟩ := inner_next (w := w) hk hm hgm hx h0 he
  obtain ⟨hx0, hy0, hxy⟩ := h2 hne
  set y := nxt s (oword k s w e) with hy
  set v := wdOf k (hin k s w m) x₀ with hv
  set x := nxt s v with hxd
  have hi' := iw_eq (w := w) hk0 hm hgm hxy
  have hE := pkc_emb hm hgm hx
  set κ := g ∘ pkc s e m with hκ
  have cκ : ContinuousOn κ (closure half) := hg.comp hE.cont hE.maps
  have hPκ : P.finish = κ (pt 0) := by rw [hκ, Function.comp_apply, pkc_zero hm hgm hx, hP]
  have hI := inw_st0 hc
  obtain ⟨tx, sx, -⟩ := N7_3Fin.trav_translate hx0
  obtain ⟨ty, sy, -⟩ := N7_3Fin.trav_translate hy0
  have hcs : conS k s (pre P κ (st0 v)) = pre P κ (conS k s (st0 v)) :=
    Prod.ext (arcOf_pre cκ hPκ hI tx.walk.sub tx.walk.start).2 (Prod.ext rfl (chart_pre cκ hI tx.emb))
  show conS k s (pre P κ (st0 (iw k s w e m))) = _
  rw [hi, hcs]
  have hl := line_match hm hgm hx h0 he hx0 hy0 hxy
  have c1 : ((conS k s (st0 v)).1).map κ = ((linePiece 0 y).map (aff 1 e)).map g := by
    have h3 : (conS k s (st0 v)).1 = linePiece 0 x := by
      have h4 : (linePiece 0 x).map (fillChart (st0 v).2.2) = linePiece 0 x :=
        (N17_2Chart.map_congr tx.walk.sub (ch_st0 v)).trans (map_ident _)
      show (Curve.const (pt 0)).join ((linePiece 0 x).map (fillChart (st0 v).2.2)) = linePiece 0 x
      rw [h4, ← tx.walk.start]
      exact N7_3Fin.const_join sx
    rw [h3, ← hl]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact tx.walk.sub hE.cont
      hE.maps hg).symm
  have hpk : EqOn (pkc s (y + e) m) (pkc s e m ∘ aff 1 x) (closure half) := fun p hp => by
    refine (pkc_eq hm hgm hxy hp).trans (Eq.trans ?_ (pkc_eq hm hgm hx ((Emb.aff one_pos x).maps hp)).symm)
    show (pk s m).chart (aff 1 (x + x₀) p) = (pk s m).chart (aff 1 x₀ (aff 1 x p))
    congr 1
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((1 : ℝ) : ℂ) * z + ((x + x₀ : ℝ) : ℂ)) = pt (((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z + x) + x₀)
      congr 1
      push_cast
      ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show P.join (((conS k s (st0 v)).1).map κ) = (P.join (((linePiece 0 y).map (aff 1 e)).map g)).join
      ((Curve.const (pt 0)).map (g ∘ pkc s (y + e) m))
    have hs2 := ty.walk.sub
    obtain ⟨b1, b2, b3⟩ := N7_3Fin.map_facts hs2 (Emb.aff one_pos e).cont
    have hs3 : ((linePiece 0 y).map (aff 1 e)).trace ⊆ closure half := by
      rw [b3]; rintro _ ⟨p, hp, rfl⟩; exact (Emb.aff one_pos e).maps (hs2 hp)
    obtain ⟨c2, c3, -⟩ := N7_3Fin.map_facts hs3 hg
    have h2 : (g ∘ pkc s (y + e) m) (pt 0) = (P.join (((linePiece 0 y).map (aff 1 e)).map g)).finish := by
      have h3 : P.finish = (((linePiece 0 y).map (aff 1 e)).map g).start := by
        rw [c2, b1, ty.walk.start, hP, ← realPt_zero, aff_real, zero_add]
      rw [N8_4Fin.finish_join' h3, c3, b2, Function.comp_apply, pkc_zero hm hgm hxy, ty.tip, translate_aff,
        ← realPt_zero, aff_real, aff_real, zero_add]
    rw [c1, const_map, h2, N8_4Fin.join_const]
  · show v.atNewRoot k x = iw k s w (y + e) m
    rw [hi']
    have hS : Stp (hin k s w m) := (stp_pocket (side1_pk hm hgm).chord w k).add _
    show (⟨v.heights k, v.breaks⟩ : Steps).word k x 0 = _
    rw [wdOf_eq (N7_3Fin.breaks_valid v k), ← wdOf_trans (stp_heights k v), ← wdOf_trans hS]
    have h1 := (wdOf_heights hk0 hS x₀).comp one_ne_zero x
    refine wdOf_congr ?_ ?_ ?_ k 0
    · have := (stp_heights k v).comp one_ne_zero x
      simpa only [one_mul] using this
    · have := hS.comp one_ne_zero (x + x₀)
      simpa only [one_mul] using this
    · simpa only [one_mul, add_assoc] using h1
  · refine bk_congr fun p hp => ?_
    have h1 : ch (conS k s (st0 v)) p = aff 1 x p := by
      have h2 := N8_1Fin.ch_bk (N8_1Fin.comp_cont (N8_1Fin.ch_cont (st0 v)) tx.emb)
        (arcOf (st0 v) (linePiece 0 x)) (v.atNewRoot k x) hp
      refine h2.trans ((ch_st0 v (tx.emb.maps hp)).trans ?_)
      rw [translate_aff]; rfl
    show g (pkc s e m (ch (conS k s (st0 v)) p)) = g (pkc s (y + e) m (ch (st0 _) p))
    rw [h1, ch_st0 _ hp]
    exact congrArg g (hpk hp).symm

end IGBlueprint.Lib.N7_4Fin
