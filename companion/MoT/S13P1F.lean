import MoT.S13P1D

/-!
# 13.P1, part F: one cut bead

`one_bead`: see part D.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S12G
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P1

open MoT.S13R3 (Ent tsum_ent)
open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.S15B2 (On)

variable {γ w : ℝ} {h : HField} {W : Curve} {s : Side} {p : Piece} {ws : Side → ℝ} {d : CutData}

/-- The outer length of a piece, and that it is finite on initial parts. -/
theorem piece_reads (hp : On W s p) (HL : LengthReadings γ h) (hf : ∀ t x, bankLen γ h t (Ioc 0 x) < ⊤) :
    EdgeReads γ s.ray (chg γ hWin (localCoord p.F) h) ∧
      ∀ x, qLenOn γ s.ray (chg γ hWin (localCoord p.F) h) ((fun y => s.sign * y) '' Ioc 0 x) < ⊤ := by
  obtain ⟨hC, hF⟩ := S13O.piece_fin (c := fun _ => W) hp
  obtain ⟨G, hG, mG, -, e⟩ := S13O.outer_ray (c := fun _ => W) hp
  have hE := (edgeReads_of_length HL).move isOpen_compl_singleton hC (S13O.isOpen_ray s) (G := fun v => s.sign * G (s.sign * v)) fun v hv => ⟨by
    refine S13O.ray_subset s ?_
    show 0 < s.sign * (s.sign * G (s.sign * v))
    rw [S13O.sign_mul_self]; exact hG _ hv, by
    have h2 : Tendsto (fun z => p.F (pt z)) (𝓝[H] (v : ℂ)) (𝓝 (p.F (realPt v))) :=
      Lib.N6_6.tendsto_chart (hp.2 s).1.1.2 (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
    have h3 : p.F (realPt v) = realPt (s.sign * G (s.sign * v)) := by
      have := e _ hv
      rwa [S13O.sign_mul_self] at this
    rw [h3] at h2
    refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using hF z hz⟩
  refine ⟨hE.1, fun x => ?_⟩
  have h1 := (S13O.piece_length (c := fun _ => W) HL hp).2 (Ioc 0 x) (fun y hy => hy.1) measurableSet_Ioc
  rw [h1]
  obtain ⟨T, hT, hT'⟩ := List1.outer_len (γ := γ) (h := h) (s := s) hf (R := G x) (S := outerImage p.F s (Ioc 0 x)) (by
    rintro v ⟨y, hy, e'⟩
    have hv := S13O.realPt_inj ((e y hy.1).symm.trans e')
    refine ⟨outer_ray_sub hp ⟨y, hy.1, e'⟩, ?_⟩
    rw [← hv, abs_mul, Lib.N14_1.abs_sign, one_mul, abs_of_pos (hG y hy.1)]
    exact mG.monotoneOn hy.1 (hy.1.trans_le hy.2) hy.2)
  exact (measure_mono hT).trans_lt hT'

/-- **The whole outer ray is used.** -/
theorem total_top (H : List1 γ h W s d) (hg : ChordGeom (γ ^ 2) ws W) (HL : LengthReadings γ h) (ht : bankTotal γ h s = ⊤)
    (h0 : qLen γ h W.realTrace = 0) : (∑' j, if (d.out j).isSome then qLenOn γ s.ray (fieldAt d.out j) s.ray else 0) = ⊤ := by
  have h1 := tsum_ent d.out (fun _ => True) fun j => qLenOn γ s.ray (fieldAt d.out j) s.ray
  simp only [and_true, ite_true] at h1
  rw [h1, eq_top_iff, ← ht]
  have h2 : bankTotal γ h s = qLen γ h s.ray := by
    unfold bankTotal
    have h3 : bankLen γ h s univ = bankLen γ h s (Ioi 0) := by
      unfold bankLen; rw [Measure.restrict_apply_univ, Measure.restrict_apply_self]
    rw [h3, S13O.bankLen_apply γ h s Subset.rfl measurableSet_Ioi, image_Ioi]
  rw [h2]
  calc qLen γ h s.ray ≤ qLen γ h (W.realTrace ∪ ⋃ j : Ent d.out, outerImage (d.piece j).F s (Ioi 0)) := measure_mono fun v hv => by
        by_cases hn : v ∈ W.realTrace
        · exact Or.inl hn
        · obtain ⟨p, hp, hv'⟩ := outer_cover hg hv hn
          obtain ⟨m, hm, hU⟩ := H.all p hp
          rw [← outer_same (good_of_geom hg) (H.on m hm).1 hp hU] at hv'
          exact Or.inr (mem_iUnion.2 ⟨⟨m, hm⟩, hv'⟩)
    _ ≤ qLen γ h W.realTrace + ∑' j : Ent d.out, qLen γ h (outerImage (d.piece j).F s (Ioi 0)) :=
        (measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _)
    _ = _ := by rw [h0, zero_add]; exact tsum_congr fun j => (H.len_eq HL j.2).symm

/-- For a thin weight there are infinitely many pieces, and each one ends before the end. -/
theorem thin_pieces (H : List1 γ h W s d) (hg : ChordGeom (γ ^ 2) ws W) (hw : ws s < avoid (γ ^ 2)) :
    {i | (d.out i).isSome}.Infinite ∧ ∀ i, (d.out i).isSome → (d.piece i).b s.opp < 1 := by
  have hc := good_of_geom hg
  obtain ⟨h1, h2, -, -⟩ := hg.many s hw
  constructor
  · intro hfin
    refine h1 ((hfin.image fun i => pt ⁻¹' (d.piece i).U).subset ?_)
    rintro A ⟨q, hq, rfl, rfl⟩
    obtain ⟨p, hp, hU, -, -⟩ := S13C1.pocket_piece_times hc hq
    obtain ⟨m, hm, hU'⟩ := H.all p hp
    refine ⟨m, hm, ?_⟩
    show pt ⁻¹' (d.piece m).U = points q.dom
    rw [hU', hU]; exact preimage_image_eq _ OnePoint.coe_injective
  · intro i hi
    obtain ⟨q, hq, hs, -, -, e⟩ := S13C1.piece_pocket_times hc (H.on i hi).1
    rw [← e]; exact (h2 q hq hs).2.1

/-- **The pieces of one cut bead on the side `s` form a regular chain, seen from the bank `s`.** -/
theorem one_bead {q : RawChain (Dec hWin 1)} {l : ℝ} {c : Fin 1 → Curve} (hq : q 0 = some (l, h, c)) (hq1 : ∀ i, (q i).isSome → i = 0)
    (hd : d.Of γ half (walls (sideOf s)) q) (hg : ChordGeom (γ ^ 2) ws (c 0)) (hw : ws s = w - 2) (HA : AreaReadings γ h)
    (hb : ∀ x, qArea γ h (Metric.ball 0 x) < ⊤) (HL : LengthReadings γ h) (hf : ∀ t x, bankLen γ h t (Ioc 0 x) < ⊤)
    (ht : bankTotal γ h s = ⊤) (h0 : qLen γ h (c 0).realTrace = 0) : Base γ w d.out ∧ RayReg γ w s d.out := by
  have H := list1 hq hq1 hd
  have hc := good_of_geom hg
  have hon : ∀ i l h', d.out i = some (l, h') → On (c 0) s (d.piece i) ∧ h' = chg γ hWin (localCoord (d.piece i).F) h := fun i l h' hi => by
    have h1 := H.on i (by rw [hi]; rfl)
    refine ⟨h1.1, ?_⟩
    rw [← h1.2]; simp [fieldAt, hi]
  have hpre : ∀ i, (d.out i).isSome →
      (∑' j, if (d.out j).isSome ∧ lab d.out j < lab d.out i then qArea γ (fieldAt d.out j) univ else 0) < ⊤ ∧
        (∑' j, if (d.out j).isSome ∧ lab d.out j < lab d.out i then qLenOn γ s.ray (fieldAt d.out j) s.ray else 0) < ⊤ := fun i hi => by
    have hT : (d.piece i).a s.opp < 1 := (S15B2.on_runs (H.on i hi).1 s.opp).2.1.trans_le (S15B2.on_runs (H.on i hi).1 s.opp).2.2.1
    obtain ⟨R, hR⟩ := dom_ball (s := s) hg hT
    exact H.sums hc HA hb HL hf (fun j => lab d.out j < lab d.out i) fun j hj hl => hR _ (H.on j hj).1 (H.earlier hc hj hi hl)
  have hthin : w < γ ^ 2 / 2 → ∀ i, (d.out i).isSome →
      qArea γ (fieldAt d.out i) univ < ⊤ ∧ qLenOn γ s.ray (fieldAt d.out i) s.ray < ⊤ := fun hlt i hi => by
    obtain ⟨R, hR⟩ := dom_ball (s := s) hg ((thin_pieces H hg (by rw [hw]; unfold avoid; linarith)).2 i hi)
    have h1 := H.sums hc HA hb HL hf (fun j => j = i) fun j hj hl => hR _ (H.on j hj).1 (by rw [hl])
    have h2 : ∀ f : ℕ → ℝ≥0∞, f i ≤ ∑' j, if (d.out j).isSome ∧ j = i then f j else 0 := fun f =>
      le_trans (by simp [hi]) (ENNReal.le_tsum i)
    exact ⟨(h2 fun j => qArea γ (fieldAt d.out j) univ).trans_lt (by convert h1.1), (h2 fun j => qLenOn γ s.ray (fieldAt d.out j) s.ray).trans_lt (by convert h1.2)⟩
  refine ⟨⟨H.labels hc, fun i l h' hi => ?_, fun i hi => (hpre i hi).1, fun hlt =>
      ⟨(thin_pieces H hg (by rw [hw]; unfold avoid; linarith)).1, fun i hi => (hthin hlt i hi).1⟩⟩,
    ⟨fun i l h' hi => ?_, fun i hi => (hpre i hi).2, total_top H hg HL ht h0, fun hlt i hi => (hthin hlt i hi).2⟩⟩
  · obtain ⟨h1, rfl⟩ := hon i l h' hi
    exact ball_fin hc h1 HA hb
  · obtain ⟨h1, rfl⟩ := hon i l h' hi
    exact piece_reads h1 HL hf

end MoT.S13P1
