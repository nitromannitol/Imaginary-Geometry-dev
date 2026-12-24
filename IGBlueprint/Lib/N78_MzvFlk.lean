import IGBlueprint.Lib.N78_Mvr
import IGBlueprint.Lib.N62_1FinRgt
import IGBlueprint.Lib.N62_1FinLft
import IGBlueprint.Lib.N62_1FinOut

/-!
# Node 78.1, `RayFarStep`, 1: the two flanks of the hydrodynamic chart of a landed ray

`F = hf c` is the hydrodynamic chart of the ray, with the corners `l < r` over the landing point. `exists_long`: around a compact piece of `(l, r)` the chart is read in the cover of one past of
the ray, whose end is not met. `flank`: if a point `p` of `(l, r)` lies on the bank `d` in such a cover, then the corrected mean at `p` is the one at the corner of the side `d`, which is known
from 62.1 (`N62_1Fin.value_left`, `N62_1Fin.value_right`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzv

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times bk_sub)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm exists_frm maps_ext)
open IGBlueprint.Lib.N78_Mvr
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r k θ : ℝ} {m : ℂ → ℝ} {d : Side} {j : ℤ}

/-- The chart of the ray as a chart in the sense of `N78_Mvr`. -/
theorem cht_hf (h : Hyd z γ c x l r) (s t : ℝ) : Cht z γ (hf c) s t :=
  ⟨h.wlk.fine, h.near.diff, h.near.inj, h.crn.off, h.near.cont.mono (by
    rintro w (hw | ⟨y, -, rfl⟩)
    · exact le_of_lt (show 0 < w.im from hw)
    · simp)⟩

theorem maps_hf (h : Hyd z γ c x l r) : MapsTo (hf c) QH (H \ c.finiteTrace) := fun _ hy => N59_2Fin.ext_sub h.sub (h.bij.mapsTo hy)

/-- **One cover for a compact piece**: all times after some live time serve. -/
theorem exists_long (h : Hyd z γ c x l r) (hS : Sit k θ z γ (H \ c.finiteTrace) m) {a₀ b₀ : ℝ} (ha : l < a₀) (hb : b₀ < r)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Alive (around hWin z) γ) : ∃ (q : ℚ) (e : PlaneRay), (q : ℝ) ∈ Alive (around hWin z) γ ∧ s₀ < q ∧ Fine e ∧ Reads hWin z γ e q ∧
      Bnk k θ z (H \ c.finiteTrace) m e q ∧ Out z γ (hf c) q ∧ ∃ gL ζ Z, Frm (hf c) z e q a₀ b₀ gL ζ Z ∧
        ∀ y ∈ Ioo a₀ b₀, ∀ i : ℤ, Z y + 2 * π * i ≠ -e.U q := by
  have hr := h.lnd
  have hP := hr.path
  have hK : IsCompact ((fun t : ℝ => hf c t) '' Icc a₀ b₀) := isCompact_Icc.image h.crn.cont
  have hx : (x : ℂ) ∉ (fun t : ℝ => hf c t) '' Icc a₀ b₀ := by
    rintro ⟨t, ht, e⟩
    rcases (h.tip_iff t).1 e with rfl | rfl
    · exact absurd ht.1 (not_le.2 ha)
    · exact absurd ht.2 (not_le.2 hb)
  obtain ⟨s₁, hs₁, h1⟩ := (mem_late hP.ne).1 (hr.lim.eventually (hK.isClosed.isOpen_compl.mem_nhds hx))
  obtain ⟨q, hq, hq1, hq0⟩ := hr.exists_rat hs₁ hs₀
  obtain ⟨e, he, hR, hB⟩ := hS.pl q hq
  have hin : ∀ y ∈ Ioo a₀ b₀, y ∈ Ioo l r := fun y hy => ⟨ha.trans hy.1, hy.2.trans hb⟩
  obtain ⟨gL, ζ, Z, hf'⟩ := exists_frm h.near he (h.crn.off_trace hr he hR) (a := a₀) (b := b₀) fun t ht => by
    refine (hr.trace_iff he hR le_rfl).2 ?_
    rcases h.crn.onT t (hin t ht) with h2 | ⟨s, hs, h2⟩
    · exact .inl h2
    · refine .inr ⟨s, not_lt.1 fun h3 => h1 ⟨hs, hq1.trans h3⟩ ?_, h2⟩
      exact ⟨t, Ioo_subset_Icc_self ht, h2⟩
  refine ⟨q, e, hq, hq0, he, hR, hB, fun y hy => ?_, gL, ζ, Z, hf', fun y hy i h2 => ?_⟩
  · have h2 := maps_ext h.near (h.crn.off_trace hr he hR) y hy
    rw [trace_eq he hR le_rfl] at h2
    exact h2
  · have hf2 := hf'.shift i
    have h3 := hf2.value he hy (by rw [h2]; exact vis_tip he.gen he.ne q)
    simp only [h2] at h3
    rw [Psi_tip, he.exp] at h3
    exact h1 ⟨hq, hq1⟩ ⟨y, Ioo_subset_Icc_self hy, by
      show hf c y = N43_1Fin.pos hWin z γ q
      rw [hr.pos_plane he hR le_rfl, ← h3]; ring⟩

/-- **The value on the flank of the side `d`.** -/
theorem flank (h : Hyd z γ c x l r) (hS : Sit k θ z γ (H \ c.finiteTrace) m) (hj : (Passage.ray hWin z γ k θ).terminalIndex x j) {p : ℝ} (hp : p ∈ Ioo l r)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Alive (around hWin z) γ) : ∃ (q : ℚ) (e : PlaneRay) (a b : ℝ) (gL ζ : ℂ → ℂ) (Z : ℝ → ℝ), (q : ℝ) ∈ Alive (around hWin z) γ ∧
      s₀ < q ∧ Fine e ∧ Reads hWin z γ e q ∧ Out z γ (hf c) q ∧ p ∈ Ioo a b ∧ Frm (hf c) z e q a b gL ζ Z ∧
        ∀ (d : Side) (i : ℤ), Z p + 2 * π * i ∈ Bk d e q →
          Tendsto (fun y => m (hf c y) - chi k * c.hydroArg y) (𝓝[QH] (p : ℂ)) (𝓝 (vl k θ d (-j + d.select 0 1))) := by
  have hr := h.lnd
  obtain ⟨Λ, hΛ⟩ := h.near.exists_secArg
  have hMS : MapsTo (hf c) QH (H \ c.finiteTrace) := maps_hf h
  have hdiag := N43_3Fin.Rst.diag_eq hΛ h.lift.1 h.lift.2
  obtain ⟨b', hb', hvl⟩ := N62_1Fin.value_left hS.flow hr hS.pl h.crn ((h.tip_iff l).2 (.inl rfl)) hMS hΛ hj
  obtain ⟨a', ha', hvr⟩ := N62_1Fin.value_right hS.flow hr hS.pl h.crn hMS hΛ hj
  -- the values near the corners
  have near : ∀ d : Side, ∀ t ∈ d.select (Ioo a' r) (Ioo l b'),
      Tendsto (fun y => m (hf c y) - chi k * c.hydroArg y) (𝓝[QH] (t : ℂ)) (𝓝 (vl k θ d (-j + d.select 0 1))) := fun d t ht => by
    cases d
    · have h1 := (hvr t ht).sub_const (θ * chi k)
      have e1 : -lam k + j * (2 * π * chi k) - θ * chi k = vl k θ .left (-j + Side.left.select 0 1) := by
        show _ = -lam k - θ * chi k - ((-j + 0 : ℤ) : ℝ) * (2 * π * chi k)
        push_cast; ring
      rw [e1] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hdiag y hy]; ring
    · have h1 := (hvl t ht).sub_const (θ * chi k)
      have e1 : lam k - 2 * π * chi k + j * (2 * π * chi k) - θ * chi k = vl k θ .right (-j + Side.right.select 0 1) := by
        show _ = lam k - θ * chi k - ((-j + 1 : ℤ) : ℝ) * (2 * π * chi k)
        push_cast; ring
      rw [e1] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hdiag y hy]; ring
  obtain ⟨a₀, ha0, ha1⟩ := exists_between (lt_min hp.1 hb')
  obtain ⟨b₀, hb0, hb1⟩ := exists_between (max_lt hp.2 ha')
  have hpa : a₀ < p := ha1.trans_le (min_le_left _ _)
  have hpb : p < b₀ := (le_max_left _ _).trans_lt hb0
  obtain ⟨q, e, hq, hq0, he, hR, hB, hO, gL, ζ, Z, hf', htip⟩ := exists_long h hS ha0 hb1 hs₀
  refine ⟨q, e, a₀, b₀, gL, ζ, Z, hq, hq0, he, hR, hO, ⟨hpa, hpb⟩, hf', fun d i hd => ?_⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  have hf2 := hf'.shift i
  set Z' : ℝ → ℝ := fun t => Z t + 2 * π * i with hZ'
  have hZc : ContinuousOn Z' (Ioo a₀ b₀) := hf2.edge.cont
  have hZm : StrictMonoOn Z' (Ioo a₀ b₀) := hf2.edge.mono
  have hpab : p ∈ Ioo a₀ b₀ := ⟨hpa, hpb⟩
  -- an interval on the bank from `p` to the corner
  obtain ⟨u, v, huv, hsub, hbk, hmeet⟩ : ∃ u v, p ∈ Ioo u v ∧ Ioo u v ⊆ Ioo a₀ b₀ ∧ (∀ t ∈ Ioo u v, Z' t ∈ Bk d e q) ∧
      ∃ t ∈ Ioo u v, t ∈ d.select (Ioo a' r) (Ioo l b') := by
    obtain ⟨u₀, v₀, h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hZc.continuousAt (isOpen_Ioo.mem_nhds hpab)).preimage_mem_nhds
      (N27_1Fin.isOpen_Bk.mem_nhds hd))
    cases d
    · have hd' : Z' p + e.U q ∈ Ioo (-e.X q) 0 := hd
      obtain ⟨t₁, h5, h6⟩ := exists_between hb0
      refine ⟨max a₀ u₀, b₀, ⟨max_lt hpa h1.1, hpb⟩, Ioo_subset_Ioo_left (le_max_left _ _), fun t ht => ?_, t₁,
        ⟨(max_lt hpa h1.1).trans ((le_max_left _ _).trans_lt h5), h6⟩, (le_max_right _ _).trans_lt h5, h6.trans hb1⟩
      · rcases lt_or_ge t p with h3 | h3
        · exact h2 ⟨(le_max_right _ _).trans_lt ht.1, h3.trans h1.2⟩
        · have ht' : t ∈ Ioo a₀ b₀ := ⟨hpa.trans_le h3, ht.2⟩
          refine ⟨hd'.1.trans_le (by linarith [hZm.monotoneOn hpab ht' h3]), ?_⟩
          by_contra hcon
          obtain ⟨w, hw, h4⟩ := intermediate_value_Icc h3 (hZc.mono fun w hw => ⟨hpa.trans_le hw.1, hw.2.trans_lt ht.2⟩)
            (show -e.U q ∈ Icc (Z' p) (Z' t) from ⟨by linarith [hd'.2], by linarith [not_lt.1 hcon]⟩)
          exact htip w ⟨hpa.trans_le hw.1, hw.2.trans_lt ht.2⟩ i h4
    · have hd' : Z' p + e.U q ∈ Ioo 0 (2 * π - e.X q) := hd
      obtain ⟨t₁, h5, h6⟩ := exists_between ha1
      refine ⟨a₀, min b₀ v₀, ⟨hpa, lt_min hpb h1.2⟩, Ioo_subset_Ioo_right (min_le_left _ _), fun t ht => ?_, t₁,
        ⟨h5, (h6.trans_le (min_le_left _ _)).trans (lt_min hpb h1.2)⟩, ha0.trans h5, h6.trans_le (min_le_right _ _)⟩
      rcases lt_or_ge p t with h3 | h3
      · exact h2 ⟨h1.1.trans h3, ht.2.trans_le (min_le_right _ _)⟩
      · have ht' : t ∈ Ioo a₀ b₀ := ⟨ht.1, h3.trans_lt hpb⟩
        refine ⟨?_, lt_of_le_of_lt (by linarith [hZm.monotoneOn ht' hpab h3]) hd'.2⟩
        by_contra hcon
        obtain ⟨w, hw, h4⟩ := intermediate_value_Icc h3 (hZc.mono fun w hw => ⟨ht.1.trans_le hw.1, hw.2.trans_lt hpb⟩)
          (show -e.U q ∈ Icc (Z' t) (Z' p) from ⟨by linarith [not_lt.1 hcon], by linarith [hd'.1]⟩)
        exact htip w ⟨ht.1.trans_le hw.1, hw.2.trans_lt hpb⟩ i h4
  obtain ⟨t₀, ht₀, ht₁⟩ := hmeet
  have hfs := hf2.sub hsub
  refine N62_5Fin.bank_all (fun t ht => ?_) ht₀ (near d t₀ ht₁) p huv
  obtain ⟨n, δ, hδ, hs2, hdg⟩ := diag_int he hfs h.lift.1 ht
  exact ⟨δ, hδ, _, fun t' ht' => val_at (d := d) hS.flow he hR hB (cht_hf h u v) hO hMS Subset.rfl hfs hT hbk (hs2 ht') (dg_ev hdg ht')⟩

end IGBlueprint.Lib.N78_Mzv
