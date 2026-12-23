import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N16_1FinFold
import IGBlueprint.Lib.N61_1After
import IGBlueprint.Lib.N60_1FinScrMap

/-!
# Node 72.5, `TipStep`: a chord beyond its last mark

`vis_beyond`: beyond the last mark of a side every fixed point is visited, when the sum of the side is at most `crit K` (BR6). `no_mark`: a mark with a
sum above `crit K` is not visited. `ae_order`: a point which is jumped over is not visited later.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib

/-- A right end of a group carries the sum up to it. -/
theorem sum_endR {w : Word} (hw : w.ordered) (m : Fin w.right.length) (hm : ∀ i, m < i → w.xR m < w.xR i) :
    ∑ i ∈ Finset.univ.filter (· ≤ m), w.ρR i = w.cum .right (w.xR m) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  show i ≤ m ↔ |w.xR i| ≤ w.xR m
  rw [abs_of_nonneg (hw.2.2.2 i)]
  exact ⟨fun h => hw.2.2.1 h, fun h => not_lt.1 fun h1 => absurd (hm i h1) (not_lt.2 h)⟩

theorem sum_endL {w : Word} (hw : w.ordered) (m : Fin w.left.length) (hm : ∀ i, m < i → w.xL i < w.xL m) :
    ∑ i ∈ Finset.univ.filter (· ≤ m), w.ρL i = w.cum .left (-w.xL m) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  show i ≤ m ↔ |w.xL i| ≤ -w.xL m
  rw [abs_of_nonpos (hw.2.1 i), neg_le_neg_iff]
  exact ⟨fun h => hw.1 h, fun h => not_lt.1 fun h1 => absurd (hm i h1) (not_lt.2 h)⟩

/-- (BR6; the proof is that of `N15_2.visit_right`.) -/
theorem vis_core {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) (hl : 0 < w.left.length) (hr : 0 < w.right.length) {z : ℝ} (hz : 0 < z)
    (hlast : ∀ i, w.xR i < z) (hc : w.cum .right z ≤ crit K) : ∀ᵐ c ∂chordal K w, realPt z ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  have ho := hw.1
  obtain ⟨e, X, hR', -, -⟩ : IsStageLaw K w (stageLaw K w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK0 ho)
  have hch := N6_3.chordal_eq_raw hK0 ho hR'
  obtain ⟨hXm, ⟨F, B, hEv⟩, hae⟩ := hR'
  have : IsProbabilityMeasure e.law := hEv.1
  have hη : ∀ᵐ ω ∂e.law, InteractingSLE.IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η := hae.mono fun ω hω => hω.2.1
  have h1 : InteractingSLE.Theorem14.GW0.LeftGroupEndsAdmissible w.xL w.ρL := fun j hj => by
    rw [sum_endL ho j hj]
    exact hw.2 .left _ (by linarith [ho.2.1 j])
  have h2 : InteractingSLE.Theorem14.BR6.RightAdmissibleBefore w.xR w.ρR z := fun m hm _ => by
    rw [sum_endR ho m hm]
    exact hw.2 .right _ (ho.2.2.2 m)
  have h3 : InteractingSLE.Theorem14.BR6.RightLowBeyond K w.xR w.ρR z := by
    intro p _ hall
    have e1 : ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ p), w.ρR i = w.cum .right z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      show w.xR i ≤ p ↔ |w.xR i| ≤ z
      rw [abs_of_nonneg (ho.2.2.2 i)]
      exact ⟨fun _ => (hlast i).le, fun _ => (hall i).resolve_right (not_lt.2 (hlast i).le)⟩
    rw [e1]; exact hc
  have hv := InteractingSLE.Theorem14.BR6Proof.ae_visit_of_conditions
    InteractingSLE.Sec5.Aux61Cpt.theorem13Statement_of_cptCover.{0} hK hz ho hl ⟨⟨0, hr⟩, hlast _⟩ hEv.2 hη h1 h2 h3
  rw [hch]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hXm).aemeasurable (N15_3.measurableSet_mem_trace' (realPt z))).2 ?_
  filter_upwards [hv, hae] with ω hω hg
  obtain ⟨t, -, ht⟩ := hω
  exact N15_2Fill.mem_trace_of_eta hg.2 ht

/-- The same word with a mark of weight zero at the start. -/
theorem ins_zero {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) : (N15_3.insR w 0 0).legal ∧ chordal K (N15_3.insR w 0 0) = chordal K w := by
  have h0 : ∀ i : Fin w.right.length, (i : ℕ) < 0 → w.xR i ≤ 0 := fun i h => absurd h (Nat.not_lt_zero _)
  have h1 : ∀ i : Fin w.right.length, 0 ≤ (i : ℕ) → 0 ≤ w.xR i := fun i _ => hw.1.2.2.2 i
  exact ⟨⟨N15_3.ordered_insR hw.1 (Nat.zero_le _) le_rfl h0 h1, fun s r hr => by
    rw [N15_3.cum_insR w (Nat.zero_le _)]; exact hw.2 s r hr⟩, N15_3.chordal_insR hK hw.1 (Nat.zero_le _) le_rfl h0 h1⟩

theorem vis_right {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) {z : ℝ} (hz : 0 < z) (hlast : ∀ x ∈ w.sites .right, x < z)
    (hc : w.cum .right z ≤ crit K) : ∀ᵐ c ∂chordal K w, realPt z ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  -- a mark at zero on the left
  obtain ⟨a1, a2⟩ := ins_zero hK0 (N60_1Fin.legal_swap hw)
  set w₁ := (N15_3.insR w.swap 0 0).swap with hw₁
  have b1 : w₁.legal := N60_1Fin.legal_swap a1
  have b2 : chordal K w₁ = chordal K w := by
    rw [hw₁, N15_3.chordal_swap hK0 a1.1, a2, ← N15_3.chordal_swap hK0 (N60_1Fin.legal_swap hw).1, N19_1Cor.swap_swap]
  -- and one on the right
  obtain ⟨c1, c2⟩ := ins_zero hK0 b1
  rw [← b2, ← c2]
  have e1 : ∀ r, w₁.cum .right r = w.cum .right r := fun r => by
    rw [hw₁, N5_4.cum_swap, N15_3.cum_insR _ (Nat.zero_le _), N5_4.cum_swap]; rfl
  refine vis_core hK c1 ?_ ?_ hz (fun i => ?_) (by rw [N15_3.cum_insR _ (Nat.zero_le _), e1]; exact hc)
  · show 0 < ((w.swap.right.insertIdx 0 (0, 0)).map _).length
    simp
  · show 0 < (w₁.right.insertIdx 0 (0, 0)).length
    simp
  · have h1 : ((N15_3.insR w₁ 0 0).right.get i) ∈ w₁.right.insertIdx 0 (0, 0) := List.get_mem _ i
    show ((N15_3.insR w₁ 0 0).right.get i).1 < z
    generalize (N15_3.insR w₁ 0 0).right.get i = q at h1
    simp only [List.insertIdx_zero, List.mem_cons] at h1
    rcases h1 with rfl | h1
    · exact hz
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show q ∈ (w.swap.left).map (fun p => (-p.1, p.2)) from h1)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (show u ∈ w.right.map (fun p => (-p.1, p.2)) from hu)
      simp only [neg_neg]
      exact hlast _ ⟨v.2, hv⟩

/-- **Beyond the last mark every fixed point is visited**, when the sum is at most `crit K`. -/
theorem vis_beyond {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) (s : Side) {z : ℝ} (hz : 0 < s.sign * z)
    (hlast : ∀ x ∈ w.sites s, s.sign * x < s.sign * z) (hc : w.cum s |z| ≤ crit K) : ∀ᵐ c ∂chordal K w, realPt z ∈ c.trace := by
  have hK0 : 0 < K := by linarith
  cases s with
  | right =>
    simp only [Side.sign, one_mul] at hz hlast
    rw [abs_of_pos hz] at hc
    exact vis_right hK hw hz hlast hc
  | left =>
    simp only [Side.sign] at hz hlast
    have hz' : z < 0 := by linarith
    rw [abs_of_neg hz'] at hc
    have hr := vis_right hK (N60_1Fin.legal_swap hw) (z := -z) (by linarith) (fun x hx => by
      obtain ⟨b, hb⟩ := hx
      obtain ⟨v, hv, h⟩ := List.mem_map.1 (show (x, b) ∈ w.left.map (fun p => (-p.1, p.2)) from hb)
      have := hlast v.1 ⟨v.2, hv⟩
      rw [Prod.mk.injEq] at h
      linarith [h.1]) (by rw [N5_4.cum_swap]; exact hc)
    have hsw := N15_3.chordal_swap hK0 (N60_1Fin.legal_swap hw).1
    rw [N19_1Cor.swap_swap] at hsw
    show ∀ᵐ c ∂chordal K w, z ∈ c.realTrace
    rw [hsw]
    refine (ae_map_iff (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable (N15_3.measurableSet_mem_trace' (realPt z))).2 ?_
    filter_upwards [hr] with c hc
    have h1 := N15_3.realTrace_cmap (Set.singleton_subset_iff.2 (show -z ∈ c.realTrace from hc))
    exact h1 (show -z ∈ ({-z} : Set ℝ) from rfl)

/-- **A mark with a large sum is not visited.** -/
theorem no_mark {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) (s : Side) {z : ℝ} (hz : 0 < s.sign * z) (hm : z ∈ w.sites s)
    (hc : crit K < w.cum s |z|) : ∀ᵐ c ∂chordal K w, realPt z ∉ c.trace := by
  have hfin := N6_3.ae_finish_legal hK hw
  have hl : ∀ s : Side, w.nearerLegal s z := fun s r hr _ => hw.2 s r hr
  obtain ⟨b, hb⟩ := hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
  cases s with
  | right =>
    have e : w.xR i = z := congrArg Prod.fst hi
    simp only [Side.sign, one_mul] at hz
    rw [abs_of_pos hz] at hc
    filter_upwards [hfin, N15_3.novisit_right hK hw.1 i (by rw [e]; exact hz) (by rw [e]; exact hl _) (by rw [e]; exact hc)] with c h1 h2
    have := h2 h1
    rwa [e] at this
  | left =>
    have e : w.xL i = z := congrArg Prod.fst hi
    simp only [Side.sign] at hz
    filter_upwards [hfin, N15_2.novisit_left hK hw.1 i (by rw [e]; linarith) (by rw [e]; exact hl _) (by rw [e]; exact hc)] with c h1 h2
    have := h2 h1
    rwa [e] at this

/-- **The visits are in order.** -/
theorem ae_order {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal K w, ∀ (s : Side) (x z t : ℝ), 0 < s.sign * z →
    s.sign * z < s.sign * x → t ∈ unitInterval → c.run t = realPt x → realPt z ∈ c.trace → ∃ t' ∈ Ico 0 t, c.run t' = realPt z := by
  filter_upwards [N6_3.ae_finish_legal hK hw, N16_1Fin.ae_nice hK hw.1] with c h1 h2 s x z t hz hzx ht hx hv
  obtain ⟨a, ha, rfl⟩ := h2 h1
  obtain ⟨t', h3, h4, h5⟩ := ha.order (x := x) (y := z) (by
    cases s with
    | right => simp only [Side.sign, one_mul] at hz hzx; exact Or.inr ⟨hz, hzx⟩
    | left => simp only [Side.sign] at hz hzx; exact Or.inl ⟨by linarith, by linarith⟩) ht hx hv
  refine ⟨t', ⟨h3.1, lt_of_le_of_ne h4 fun h => ?_⟩, h5⟩
  rw [h, hx] at h5
  have : x = z := Complex.ofReal_injective (OnePoint.coe_injective h5)
  rw [this] at hzx; exact lt_irrefl _ hzx

end IGBlueprint.Lib.N72_5Fin
