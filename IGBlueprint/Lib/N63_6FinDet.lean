import IGBlueprint.Lib.N63_6FinPas
import IGBlueprint.Lib.N63_6FinIncl

/-!
# Node 63.6: two paths with common curves have the same exit

`Twn`: two maps of a half-disk, a region `W` inside, and two paths; for every compact connected set around the seed one curve with
an end beyond this set goes to beginnings of both paths. `Twn.exit`: the two paths, cut at the exit from the images of `W`, are images
of one curve; if the first path does not leave the image of `W`, the second one does not leave it either.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc)

theorem finish_mapK' {f : SphereMap} {c : Curve} (hf : ContinuousOn f c.trace) : (c.map f).finish = f c.finish :=
  (N7_4Fin.map_facts' hf).2.1

/-- The half-disk with its real points. -/
def Hh (R : ℝ) : Set Sph := pt '' {v : ℂ | 0 ≤ v.im ∧ ‖v‖ < R}

/-- Two maps and two paths with common curves. -/
structure Twn (R r : ℝ) (Φ Φ' : SphereMap) (W F F' : Set Sph) (v₀ : ℂ) (P P' : Curve) : Prop where
  hR : 1 < R
  hr : r < 1
  c : ContinuousOn Φ (Hh R)
  c' : ContinuousOn Φ' (Hh R)
  i : InjOn Φ (Hh R)
  h : ∀ x ∈ Hh R, Φ x ∈ half ↔ x ∈ half
  h' : ∀ x ∈ Hh R, Φ' x ∈ half ↔ x ∈ half
  hW : W ⊆ pt '' hd r
  hF : IsClosed F
  hF' : IsClosed F'
  f : ∀ x ∈ Hh R, Φ x ∈ F ↔ x ∉ W
  f' : ∀ x ∈ Hh R, Φ' x ∈ F' ↔ x ∉ W
  v0 : 0 < v₀.im
  v0W : pt v₀ ∈ W
  start : P.start = Φ (pt v₀)
  start' : P'.start ∈ half
  opn : P.openTrace ⊆ half
  opn' : P'.openTrace ⊆ half
  fin : P.finish ∉ half
  inW : ∀ y ∈ P.trace, y ∉ F → y ∈ Φ '' W
  com : ∀ K : Set ℂ, IsCompact K → IsConnected K → K ⊆ halfDisk 1 → v₀ ∈ K →
    ∃ (e : Curve) (K' : Set ℂ), IsCompact K' ∧ K' ⊆ halfDisk R ∧ e.trace ⊆ pt '' K' ∧ e.finish ∉ pt '' K ∧
      (e.map Φ).Prefix P ∧ (e.map Φ').Prefix P'

namespace Twn

variable {R r : ℝ} {Φ Φ' : SphereMap} {W F F' : Set Sph} {v₀ : ℂ} {P P' : Curve}

/-- The inverse of the first map. -/
abbrev iv (Φ : SphereMap) (R : ℝ) : SphereMap := InverseOn Φ (Hh R)

theorem iv_app (hi : InjOn Φ (Hh R)) {x : Sph} (hx : x ∈ Hh R) : iv Φ R (Φ x) = x := N6_4Fin.inverseOn_eq hi hx

theorem iv_cont (hc : ContinuousOn Φ (Hh R)) (hi : InjOn Φ (Hh R)) {K : Set Sph} (hK : IsCompact K) (hKs : K ⊆ Hh R) :
    ContinuousOn (iv Φ R) (Φ '' K) := by
  refine (N14_1.continuousOn_inverseOn hK (hc.mono hKs) (hi.mono hKs)).congr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [iv_app hi (hKs hx), N6_4Fin.inverseOn_eq (hi.mono hKs) hx]

/-- A curve in the image comes from a curve. -/
theorem pull (hc : ContinuousOn Φ (Hh R)) (hi : InjOn Φ (Hh R)) {K : Set Sph} (hK : IsCompact K) (hKs : K ⊆ Hh R) {T : Curve}
    (hT : T.trace ⊆ Φ '' K) : ContinuousOn (iv Φ R) T.trace ∧ (T.map (iv Φ R)).trace ⊆ K ∧ (T.map (iv Φ R)).map Φ = T := by
  have h1 := iv_cont hc hi hK hKs
  have h2 : MapsTo (iv Φ R) (Φ '' K) K := by
    rintro _ ⟨x, hx, rfl⟩; rw [iv_app hi (hKs hx)]; exact hx
  have h3 := hK.image_of_continuousOn (hc.mono hKs)
  refine ⟨h1.mono hT, ?_, ?_⟩
  · rw [(N7_4Fin.map_facts' (h1.mono hT)).2.2]
    rintro _ ⟨y, hy, rfl⟩; exact h2 (hT hy)
  · rw [N17_2Chart.map_map h3 hK hT h1 h2 (hc.mono hKs), N17_2Chart.map_congr (g := id) hT, N1_1.map_id]
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Φ (N6_4Fin.inverseOn_eq hi (hKs hx))

theorem hd_sub (hR : 1 < R) (hr : r < 1) : pt '' hd r ⊆ Hh R := by
  rintro _ ⟨v, hv, rfl⟩; exact ⟨v, ⟨hv.1, by linarith [hv.2]⟩, rfl⟩

theorem hd_cpt (r : ℝ) : IsCompact (pt '' hd r) := (hd_compact r).image OnePoint.continuous_coe

variable (D : Twn R r Φ Φ' W F F' v₀ P P')
include D

theorem len : 0 < Lc P := N1_1.Lc_pos_of_ne fun h => D.fin (by
  rw [← h, D.start, D.h _ (hd_sub D.hR D.hr (D.hW D.v0W))]; exact ⟨v₀, D.v0, rfl⟩)

/-- **A beginning of the first path inside the half-disk goes to a beginning of the second one.** -/
theorem step {T : Curve} (hT : T.Prefix P) (h1 : T.trace ⊆ Φ '' (pt '' hd r)) (h2 : T.trace ⊆ half) :
    ((T.map (iv Φ R)).map Φ').Prefix P' := by
  have hs := hd_sub D.hR D.hr
  obtain ⟨p1, p2, p3⟩ := pull D.c D.i (hd_cpt r) hs h1
  set S := T.map (iv Φ R)
  have hST : T.trace = Φ '' S.trace := by
    conv_lhs => rw [← p3]
    exact (N7_4Fin.map_facts' (D.c.mono (p2.trans hs))).2.2
  set K : Set ℂ := pt ⁻¹' S.trace
  have hKS : pt '' K = S.trace := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    obtain ⟨v, -, rfl⟩ := p2 hy; exact ⟨v, rfl⟩
  have hSc : IsCompact S.trace := (N9_8.isClosed_trace S).isCompact
  have hK1 : IsCompact K := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.2 (hKS ▸ hSc)
  have hKv : v₀ ∈ K := by
    have h3 : T.start = Φ (pt v₀) := (N49_3Fin.start_prefix hT).trans D.start
    have h4 : T.start ∈ Φ '' S.trace := hST ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [h3] at h4
    obtain ⟨x, hx, hxe⟩ := h4
    show pt v₀ ∈ S.trace
    rwa [← D.i (hs (p2 hx)) (hs (D.hW D.v0W)) hxe]
  have hK2 : IsConnected K := by
    refine ⟨⟨v₀, hKv⟩, OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 ?_⟩
    rw [show ((↑) : ℂ → OnePoint ℂ) '' K = S.trace from hKS]
    exact isPreconnected_Icc.image _ (N1_2.continuousOn_run S)
  have hK3 : K ⊆ halfDisk 1 := fun v hv => by
    obtain ⟨v', hv', e⟩ := p2 hv
    obtain rfl : v' = v := OnePoint.coe_injective e
    have h3 : Φ (pt v') ∈ half := h2 (hST ▸ ⟨_, hv, rfl⟩)
    obtain ⟨y, hy, e2⟩ := (D.h _ (hs ⟨v', hv', rfl⟩)).1 h3
    refine ⟨OnePoint.coe_injective e2 ▸ hy, mem_ball_zero_iff.2 (hv'.2.trans_lt D.hr)⟩
  obtain ⟨e, K', k1, k2, k3, k4, k5, k6⟩ := D.com K hK1 hK2 hK3 hKv
  have hKs : pt '' K' ⊆ Hh R := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨v, ⟨le_of_lt (k2 hv).1, mem_ball_zero_iff.1 (k2 hv).2⟩, rfl⟩
  have hKc : IsCompact (pt '' K') := k1.image OnePoint.continuous_coe
  have etr := (N7_4Fin.map_facts' (D.c.mono (k3.trans hKs))).2.2
  have h5 : T.Prefix (e.map Φ) := by
    refine (pre_total D.len hT k5).resolve_right fun h => k4 ?_
    have h6 : (e.map Φ).finish ∈ T.trace := N49_3Fin.trace_prefix h ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [finish_mapK' (D.c.mono (k3.trans hKs)), hST] at h6
    obtain ⟨x, hx, hxe⟩ := h6
    have h7 : x = e.finish := D.i (hs (p2 hx)) (hKs (k3 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)) hxe
    rw [hKS, ← h7]; exact hx
  have h7 : (e.map Φ).map (iv Φ R) = e := by
    rw [N17_2Chart.map_map hKc (hKc.image_of_continuousOn (D.c.mono hKs)) k3 (D.c.mono hKs) (mapsTo_image _ _)
      (iv_cont D.c D.i hKc hKs), N17_2Chart.map_congr (g := id) k3, N1_1.map_id]
    exact fun x hx => N6_4Fin.inverseOn_eq D.i (hKs hx)
  have h8 : S.Prefix e := by
    have h9 := N60_4Fin.prefix_map (f := iv Φ R) h5 ((iv_cont D.c D.i hKc hKs).mono (by rw [etr]; exact image_mono k3))
    rwa [h7] at h9
  exact StrongMarkov.prefix_trans (N60_4Fin.prefix_map h8 (D.c'.mono (k3.trans hKs))) k6

/-- **The two exits.** -/
theorem exit : ∃ S : Curve, S.trace ⊆ pt '' hd r ∧ S.map Φ = P.through F ∧ S.map Φ' = P'.through F' ∧
    (Disjoint P.trace F → S.trace ⊆ W ∧ S.map Φ = P ∧ S.map Φ' = P') := by
  have hs := hd_sub D.hR D.hr
  set τ := P.firstTime F with hτ
  have hτ' : τ ∈ Icc (0:ℝ) 1 := N15_3G1Cut.firstTime_mem P F
  have hbef : ∀ s ∈ Icc (0:ℝ) 1, s < τ → P.run s ∈ Φ '' W := fun s hs' hlt => D.inW _ ⟨s, hs', rfl⟩ fun h =>
    absurd (N15_3G1Cut.firstTime_le hs' h) (not_le.2 hlt)
  have himc : IsCompact (Φ '' (pt '' hd r)) := (hd_cpt r).image_of_continuousOn (D.c.mono hs)
  have h0 : P.run 0 ∈ Φ '' W := by
    have : P.run 0 = P.start := rfl
    rw [this, D.start]; exact ⟨_, D.v0W, rfl⟩
  have hin : ∀ s ∈ Icc (0:ℝ) τ, P.run s ∈ Φ '' (pt '' hd r) := fun s hs' => by
    rcases hs'.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact image_mono D.hW h0
    · have h2 : ContinuousWithinAt P.run (Iio s) s := (N17_2Window.continuous_run P).continuousWithinAt
      have h3 : s ∈ closure (Ioo 0 s) := by rw [closure_Ioo h1.ne]; exact ⟨h1.le, le_rfl⟩
      refine himc.isClosed.closure_subset ((h2.mono Ioo_subset_Iio_self).mem_closure h3 fun x hx => ?_)
      exact image_mono D.hW (hbef x ⟨hx.1.le, hx.2.le.trans (hs'.2.trans hτ'.2)⟩ (hx.2.trans_le hs'.2))
  have htr : ∀ s ∈ Icc (0:ℝ) τ, (P.part 0 s).trace ⊆ Φ '' (pt '' hd r) := fun s hs' => by
    rw [N49_3Fin.trace_part P ⟨hs'.1, hs'.2.trans hτ'.2⟩]
    rintro _ ⟨x, hx, rfl⟩; exact hin x ⟨hx.1, hx.2.trans hs'.2⟩
  have hhalf : ∀ s ∈ Ico (0:ℝ) 1, (P.part 0 s).trace ⊆ half := fun s hs' => by
    rw [N49_3Fin.trace_part P ⟨hs'.1, hs'.2.le⟩]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with h1 | h1
    · obtain ⟨y, hy, e⟩ := h0
      have h2 : P.run 0 = Φ (pt v₀) := D.start
      rw [← h1, h2, D.h _ (hs (D.hW D.v0W))]; exact ⟨v₀, D.v0, rfl⟩
    · exact D.opn ⟨x, ⟨h1, hx.2.trans_lt hs'.2⟩, rfl⟩
  have hT : (P.through F).trace ⊆ Φ '' (pt '' hd r) := htr τ ⟨hτ'.1, le_rfl⟩
  obtain ⟨p1, p2, p3⟩ := pull D.c D.i (hd_cpt r) hs hT
  set S := (P.through F).map (iv Φ R)
  have hSc : ContinuousOn Φ S.trace := D.c.mono (p2.trans hs)
  have hSc' : ContinuousOn Φ' S.trace := D.c'.mono (p2.trans hs)
  have hfi : S.finish ∈ Hh R := hs (p2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hst : S.start ∈ Hh R := hs (p2 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  -- the image of the cut path is cut at the second set
  have hcut : (S.map Φ').through F' = S.map Φ' := by
    have h1 : (S.map Φ).through F = S.map Φ := by rw [p3]; exact N11_3Fin.through_idem D.hF P
    have hWo : ∃ G : Set Sph, IsClosed G ∧ ∀ q ∈ S.trace, q ∈ G ↔ q ∉ W := by
      refine ⟨S.trace ∩ Φ ⁻¹' F, hSc.preimage_isClosed_of_isClosed (N9_8.isClosed_trace S) D.hF, fun q hq => ?_⟩
      rw [mem_inter_iff, mem_preimage, D.f q (hs (p2 hq))]
      exact and_iff_right hq
    obtain ⟨G, hG, hGW⟩ := hWo
    have h2 := map_thr (F' := F) hSc hG fun q hq => (hGW q hq).trans (D.f q (hs (p2 hq))).symm
    have h3 := map_thr (F' := F') hSc' hG fun q hq => (hGW q hq).trans (D.f' q (hs (p2 hq))).symm
    rw [h3]
    have h4 : S.through G = S := by
      have h5 : (S.through G).map Φ = S.map Φ := h2.symm.trans h1
      have h6 : (S.through G).trace ⊆ pt '' hd r := (N49_3Fin.trace_prefix ⟨_, N15_3G1Cut.firstTime_mem S G, rfl⟩).trans p2
      have h7 : ∀ {A : Curve}, A.trace ⊆ pt '' hd r → (A.map Φ).map (iv Φ R) = A := fun {A} hA => by
        rw [N17_2Chart.map_map (hd_cpt r) himc hA (D.c.mono hs) (mapsTo_image _ _) (iv_cont D.c D.i (hd_cpt r) hs),
          N17_2Chart.map_congr (g := id) hA, N1_1.map_id]
        exact fun x hx => iv_app D.i (hs hx)
      rw [← h7 h6, h5, h7 p2]
    rw [h4]
  have hmain : S.map Φ' = P'.through F' ∧ (τ = 1 → S.map Φ' = P') := by
    rcases hτ'.2.lt_or_eq with h1 | h1
    · -- an exit in the open half-plane
      refine ⟨?_, fun h => absurd h h1.ne⟩
      have h2 : (S.map Φ').Prefix P' := D.step ⟨τ, hτ', rfl⟩ hT (hhalf τ ⟨hτ'.1, h1⟩)
      have h3 : P.run τ ∈ F := by
        by_contra h
        have h4 : (P.run ⁻¹' F)ᶜ ∈ 𝓝 τ := (D.hF.preimage (N17_2Window.continuous_run P)).isOpen_compl.mem_nhds h
        obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 h4
        obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) (show P.firstTime F < min 1 (τ + ε) from lt_min h1 (by linarith))
        rcases ht with rfl | ht
        · exact absurd (hlt.trans_le (min_le_left _ _)) (lt_irrefl _)
        · refine h5 ?_ ht.2
          have h6 := N15_3G1Cut.firstTime_le ht.1 ht.2
          rw [mem_ball, Real.dist_eq, abs_lt]
          have h7 := hlt.trans_le (min_le_right _ _)
          constructor <;> linarith
      have h4 : (P.through F).finish = P.run τ := by
        have h5 := N1_1.part_run P hτ' (s := 1) ⟨zero_le_one, le_rfl⟩
        rwa [mul_one] at h5
      have h5 : S.finish ∉ W := by
        rw [← D.f _ hfi, ← finish_mapK' hSc, p3, h4]; exact h3
      have h6 : (S.map Φ').finish ∈ F' := by
        rw [finish_mapK' hSc', D.f' _ hfi]; exact h5
      rw [thr_prefix h2 D.hF' (not_disjoint_iff.2 ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, h6⟩), hcut]
    · -- no exit before the end
      have h2 : P.through F = P := by unfold Curve.through; rw [← hτ, h1]; exact N1_1.part_zero_one P
      have e1 : S = P.map (iv Φ R) := by show (P.through F).map _ = _; rw [h2]
      have p1' : ContinuousOn (iv Φ R) P.trace := by rw [h2] at p1; exact p1
      have h3 : S.finish ∉ half := by
        rw [← D.h _ hfi, ← finish_mapK' hSc, p3, h2]; exact D.fin
      have h3' : (S.map Φ').finish ∉ half := by
        rw [finish_mapK' hSc', D.h' _ hfi]; exact h3
      have h4 : (S.map Φ').start ∈ half := by
        have h5 : S.start ∈ half := by
          rw [← D.h _ hst, show Φ S.start = (S.map Φ).start from (N7_4Fin.map_facts' hSc).1.symm, p3, h2, D.start, D.h _ (hs (D.hW D.v0W))]; exact ⟨v₀, D.v0, rfl⟩
        rw [show (S.map Φ').start = Φ' S.start from (N7_4Fin.map_facts' hSc').1, D.h' _ hst]; exact h5
      have h5 : (S.map Φ').Prefix P' := by
        have hK1 : IsCompact P.trace := (N9_8.isClosed_trace P).isCompact
        have hcm : MapsTo (iv Φ R) P.trace (pt '' hd r) := fun y hy => by
          have : iv Φ R y ∈ S.trace := by rw [e1, (N7_4Fin.map_facts' p1').2.2]; exact ⟨y, hy, rfl⟩
          exact p2 this
        have e2 : ∀ {A : Curve}, A.trace ⊆ P.trace → (A.map (iv Φ R)).map Φ' = A.map (Φ' ∘ iv Φ R) := fun {A} hA =>
          N17_2Chart.map_map hK1 (hd_cpt r) hA p1' hcm (D.c'.mono hs)
        have hc2 : ContinuousOn (Φ' ∘ iv Φ R) P.trace := (D.c'.mono hs).comp p1' hcm
        have hL : 0 < Lc (P.map (Φ' ∘ iv Φ R)) := by
          rw [← e2 subset_rfl, ← e1]; exact N1_1.Lc_pos_of_ne fun h => h3' (h ▸ h4)
        rw [e1, e2 subset_rfl]
        refine pre_of_parts hc2 hL fun σ hσ => ?_
        have hσ' : σ ∈ Icc (0:ℝ) 1 := ⟨hσ.1, hσ.2.le⟩
        rw [← e2 (N49_3Fin.trace_prefix ⟨σ, hσ', rfl⟩)]
        exact D.step ⟨σ, hσ', rfl⟩ (htr σ ⟨hσ.1, by rw [h1]; exact hσ.2.le⟩) (hhalf σ hσ)
      have h6 := pre_eq h5 D.opn' D.start' h3'
      exact ⟨by rw [← h6]; exact hcut.symm, fun _ => h6⟩
  refine ⟨S, p2, p3, hmain.1, fun hd => ?_⟩
  have hthr : P.through F = P := N12_1Fin.through_eq_self hd
  have hτ1 : τ = 1 := by
    have h1 : {t ∈ unitInterval | P.run t ∈ F} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => disjoint_left.1 hd ⟨t, h.1, rfl⟩ h.2
    show sInf (insert 1 {t ∈ unitInterval | P.run t ∈ F}) = 1
    rw [h1]; simp
  refine ⟨fun q hq => ?_, p3.trans hthr, hmain.2 hτ1⟩
  by_contra hn
  have h1 : Φ q ∈ F := (D.f q (hs (p2 hq))).2 hn
  have h2 : Φ q ∈ P.trace := by
    rw [← hthr, ← p3, (N7_4Fin.map_facts' hSc).2.2]; exact ⟨q, hq, rfl⟩
  exact disjoint_left.1 hd h2 h1

end Twn

end IGBlueprint.Lib.N63_6Fin
