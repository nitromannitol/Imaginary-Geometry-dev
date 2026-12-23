import IGBlueprint.Lib.N72_4FinMrgCas
import IGBlueprint.Lib.N72_4FinAes
import IGBlueprint.Lib.N72_4FinLndLaw
import IGBlueprint.Lib.N55_1FinAsm
import IGBlueprint.Lib.N72_4FinMrgTur

/-!
# Node 72.4, the merging: the assembly

`merge_of_parts`: `Merge` from the eight parts of `N72_4FinMrgPts` and the law of the strip path (`StripLaw`, which `seenStep` and `gapUp` use).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (StripLaw)

/-- The field of the disk in a smaller window. -/
theorem restrict_dfl (p : ConeProfile) (w : ℝ) (g : DiskField) (s : Side) {x r : ℝ} (hr : r < 1/2) {V : Window} (hV : points V ⊆ points (hb x r)) :
    restrictField V (dfl p w g s (hb x r)) = dfl p w g s V := by
  have h1 : InjOn (crc w) (points (hb x r)) := (crc_inj_ball w x).mono fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans hr
  have h2 : MapsTo (crc w) (points (hb x r)) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact crc_H (mem_hb.1 hz).1
  exact N21_2.restrictField_pullAdd (f := crc w) (b := aff p w s) hV (crc_diff w).differentiableOn h1 h2 (aff_cont p w s).continuousOn (-g)

theorem joins_mono {D A : Curve} {x ε ε' t : ℝ} (h : Joins D A x ε t) (he : ε ≤ ε') : Joins D A x ε' t := by
  obtain ⟨σ, h1, v, h2, σ', h3, b, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨σ, h1, v, h2, σ', h3, b, h4, h5, h6, h7, h8, h9.trans (bl_mono he)⟩

theorem Goes.of_flat {k h : ℝ} {U : TestFamily} {C₀ : Curve} {G : HField} (hF : FlatOk k h U C₀ G) {z R : ℝ} (hR : 0 < R) (f₀ : Fld (hb z R))
    (hf : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f₀)
    {x r ε : ℝ} (f : Fld (hb x r)) (hsub : H ∩ Metric.ball (x:ℂ) ε ⊆ points (hb z R))
    (hff : ∀ V : Window, points V ⊆ points (hb x r) → points V ⊆ points (hb z R) → restrictField V f = restrictField V f₀) :
    ∃ N : Set ℝ, volume N = 0 ∧ Goes k h U f ε N (C₀.map (translate (z : ℂ))) := by
  have h1 := (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae hF.along
  refine ⟨_, ae_iff.1 h1, fun y hy V J E s₁ hV hV' hs hE hL => ?_⟩
  have h2 := not_not.1 hy z R hR f₀ hf V J E s₁
  have h3 : points V ⊆ points (hb z R) := fun w hw => hsub ⟨by have := hV hw; rw [points_hb] at this; exact this.1, hV' hw⟩
  rw [sub_add_cancel, ← hff V hV h3] at h2
  exact h2 h3 hs hE hL

theorem typ_inter {k : ℝ} {T T' : GatePair → Set HField} (h : Typical k T) (h' : Typical k T') : Typical k fun g => T g ∩ T' g :=
  fun g hg => (h g hg).and (h' g hg)

/-- The weight of the wall. -/
theorem weight {K g : ℝ} (hK : 4 < K) (h0 : 0 < g) (h1 : g < 2 * lam K) :
    g / lam (dual K) - 2 ∈ Ioo (-2 : ℝ) (dual K/2-2) ∧ dual K / 2 - 2 < 0 := by
  have hK0 : 0 < K := by linarith
  have hd : 0 < lam (dual K) := N17_1Fin.lam_pos (N15_1.dual_pos hK)
  have h2 := N55_1Fin.lam_dual hK
  have h3 : g / lam (dual K) < 2 * (4/K) := by
    rw [div_lt_iff₀ hd]; calc g < 2 * lam K := h1
      _ = _ := by rw [h2]; ring
  have h4 : dual K / 2 = 2 * (4/K) := by unfold dual; ring
  have h5 : 4 / K < 1 := by rw [div_lt_one hK0]; exact hK
  exact ⟨⟨by linarith [div_pos h0 hd], by linarith⟩, by linarith⟩

/-- **`Merge` from its parts.** -/
theorem merge_of_parts (hS : StripLaw) (h1 : FlatStep) (h2 : PrbExStep) (h3 : ChdStep) (h4 : LaterStep) (h5 : FstAStep) (h6 : FstBStep) (h7 : CarryStep)
    (h8 : TailStep) : Merge := by
  intro p hp w z T hT
  have hK : 4 < p.K := hp.1.1
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hK
  suffices H : ∀ (s : Side) (j : ℕ), 1 ≤ j → 0 < gap p s j → ∀ᵐ u ∂one p w, ∀ d, Fut p u d → ∀ t ∈ d.trueVisits s j, ∀ ε > 0, ∃ δ > 0, ∀ i,
      z i ∈ Ioo (d.reading s t) (d.reading s t + δ) → realPt (z i) ∉ (d.walls s).trace → ∃ C G,
      Probe (dual p.K) (gap p s j / lam (dual p.K) - 2) T (z i) (rad (z i)) (shift (dfl p (u.1.W 0) u.2 s _) (period (dual p.K))) C G ∧
        Joins (C.map (translate (z i))) (d.walls s) (d.reading s t) ε t by
    have H' : ∀ᵐ u ∂one p w, ∀ (s : Side) (j : ℕ) (_ : 1 ≤ j) (_ : 0 < gap p s j), ∀ d, Fut p u d → ∀ t ∈ d.trueVisits s j, ∀ ε > 0, ∃ δ > 0, ∀ i,
      z i ∈ Ioo (d.reading s t) (d.reading s t + δ) → realPt (z i) ∉ (d.walls s).trace → ∃ C G,
      Probe (dual p.K) (gap p s j / lam (dual p.K) - 2) T (z i) (rad (z i)) (shift (dfl p (u.1.W 0) u.2 s _) (period (dual p.K))) C G ∧
        Joins (C.map (translate (z i))) (d.walls s) (d.reading s t) ε t :=
      ae_all_iff.2 fun s => ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun b => H s j a b
    filter_upwards [H'] with u hu d hd s j t hj hg ht
    exact hu s j hj hg d hd t ht
  intro s j hj hg
  by_cases hg' : gap p s j < 2 * lam p.K
  swap
  · filter_upwards [gapUp hS p hp w] with u hu d hd t ht
    exact absurd (hu d hd s j hj hg ⟨t, ht⟩) hg'
  obtain ⟨hh, hk2⟩ := weight hK hg hg'
  set k := dual p.K with hkd
  set h := gap p s j / lam k - 2 with hhd
  obtain ⟨U, hU, hF⟩ := h1 k h hk ⟨hh.1, hh.2.trans hk2⟩
  obtain ⟨T₁, hT₁, hF₁⟩ := Lnd.full_one hF
  obtain ⟨U', hU', hok⟩ := h3 k h hk hh U hU
  obtain ⟨T₂, hT₂, g₂⟩ := h4 k hk U' hU'
  obtain ⟨T₃, hT₃, g₃⟩ := h5 k hk U' hU'
  obtain ⟨T₄, hT₄, g₄⟩ := h6 k hk U' hU'
  have hprb : ∀ᵐ u ∂one p w, ∀ i, z i ∈ Ioo ((j:ℝ)-1) j → ∃ C G, Probe k h (T ∩ T₁) (z i) (rad (z i)) (shift (dfl p (u.1.W 0) u.2 s _) (period (dual p.K))) C G :=
    ae_all_iff.2 fun i => by
      by_cases hi : z i ∈ Ioo ((j:ℝ)-1) j
      · filter_upwards [h2 p hp w s j (T ∩ T₁) hj ⟨hg, hg'⟩ (hT.inter hT₁) (z i) hi] with u hu _ using hu
      · exact Eventually.of_forall fun u h => absurd h hi
  filter_upwards [seenStep hS p hp w _ (typ_inter hT₂ (typ_inter hT₃ hT₄)), hprb, dfl_rd hp w] with u hs hpr hrd d hd t ht ε hε
  -- the place
  obtain ⟨-, hAs, -⟩ := hd.root.walls s
  have hAh := wall_sub hd s
  have hx := visit_real ht
  have hxj : d.reading s t ∈ Ioo ((j:ℝ)-1) ((j:ℝ)+d.foot) := by
    obtain ⟨x, hx1, hx2⟩ := ht.2
    rw [hx] at hx2
    have : x = d.reading s t := by exact_mod_cast OnePoint.coe_injective hx2
    exact this ▸ hx1
  have hfoot := hd.root.foot.2
  set A := d.walls s with hA
  set x := d.reading s t with hxd
  set m := min (x - ((j:ℝ)-1)) (j - x) with hm
  have hm0 : 0 < m := lt_min (by linarith [hxj.1]) (by linarith [hxj.2])
  have hm1 : m ≤ x - ((j:ℝ)-1) := min_le_left _ _
  have hm2 : m ≤ j - x := min_le_right _ _
  set ε₁ := min ε (m/8) with hε₁
  have he0 : 0 < ε₁ := lt_min hε (by linarith)
  have he1 : ε₁ ≤ m/8 := min_le_right _ _
  obtain ⟨g, G, r, φ, α, mu, n, ρ, τ, hr, ho, hgh, ⟨hG₂, hG₃, hG₄⟩, hM⟩ := hs d hd s j t hj hg ht ε₁ he0
  have hhg : h = g.height k / lam k - 2 := by rw [hgh]
  set f := shift (dfl p (u.1.W 0) u.2 s (hb x r)) (period k) with hf
  have hr2 : r < 1/2 := by linarith
  have hM' := Match.turn hM 1
  rw [Int.cast_one, one_mul] at hM'
  have hR := hrd s j x ⟨hxj.1, by linarith [hxj.2]⟩ r hM.pos hr2
  rw [← hgh] at hR
  have hcat : Catches k h U f A t ε₁ := by
    by_cases hfst : ∃ q ∈ (g.first k G).gateContacts (g.second k G), q.2 < n
    · obtain ⟨ta, tb, htt, hv⟩ := g₂ g G x r f A t φ _ mu n ρ τ ho (hhg ▸ hh.2) hG₂ hM' hR hAs hAh hfst ε₁ he0
      rw [← hhg] at hv
      exact case_later h7 hAs hAh ht.1 hx he0 (hok 0 (.inl rfl)) htt hv
    · push Not at hfst
      obtain ⟨ta, m', harc, hva⟩ := g₃ g G x r f A t φ _ mu n ρ τ ho (hhg ▸ hh.2) hG₃ hM' hR hAs hAh hfst ε₁ he0
      obtain ⟨tb, hvb⟩ := g₄ g G x r f A t φ _ mu n ρ τ ho (hhg ▸ hh.2) hG₄ hM' hR hAs hAh hfst ε₁ he0
      rw [← hhg] at hva hvb
      exact case_first h7 h8 hAs hAh ht.1 hx he0 hok harc hva hvb
  obtain ⟨δ, hδ, hcat⟩ := hcat
  refine ⟨min δ (m/8), lt_min hδ (by linarith), fun i hi hoff => ?_⟩
  have hi1 : z i < x + δ := hi.2.trans_le (by linarith [min_le_left δ (m/8)])
  have hi2 : z i < x + m/8 := hi.2.trans_le (by linarith [min_le_right δ (m/8)])
  obtain ⟨C, G', hP⟩ := hpr i ⟨by linarith [hi.1], by linarith⟩
  have hFl : FlatOk k h U C G' := hF₁ _ hP.mem.2
  -- the half disc of the probe contains the small disc
  have hfr : Int.fract (z i) = z i - ((j:ℝ)-1) := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith [hi.1], by linarith, (j:ℤ)-1, by push_cast; ring⟩
  have hrad : m/4 < rad (z i) := by
    unfold rad
    rw [hfr]
    have : m/2 < min (z i - ((j:ℝ)-1)) (1 - (z i - ((j:ℝ)-1))) := lt_min (by linarith [hi.1]) (by linarith)
    linarith
  have hrad' : rad (z i) < 1/2 := by
    have h1 := Int.fract_lt_one (z i)
    have h2 := min_le_left (Int.fract (z i)) (1 - Int.fract (z i))
    unfold rad; linarith
  have hsub : H ∩ Metric.ball (x:ℂ) ε₁ ⊆ points (hb (z i) (rad (z i))) := by
    rw [points_hb]
    rintro y ⟨hy, hy'⟩
    refine ⟨hy, ?_⟩
    have h3 : dist (x:ℂ) (z i) < m/8 := by
      rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hi.1])]; linarith
    rw [Metric.mem_ball] at hy' ⊢
    linarith [dist_triangle y (x:ℂ) (z i)]
  have hmle : m ≤ 1/2 := by linarith
  obtain ⟨N, hN, hgo⟩ := Goes.of_flat hFl (by linarith : 0 < rad (z i)) _ hP.field f hsub fun V hV hV' => by
    rw [hf, N29_12Fin.restrict_shift hV, N29_12Fin.restrict_shift hV', restrict_dfl p _ _ s hr2 hV, restrict_dfl p _ _ s hrad' hV']
  exact ⟨C, G', ⟨hP.ready, hP.mem.1, hP.graph, hP.field⟩, joins_mono (hcat (z i) ⟨hi.1, hi1⟩ hoff _ N (hFl.line (z i)) hN hgo) (min_le_left _ _)⟩

end IGBlueprint.Lib.N72_4Fin.Mg
