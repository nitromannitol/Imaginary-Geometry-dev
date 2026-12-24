import IGBlueprint.Lib.N11_4SdoTxt
import IGBlueprint.Lib.N11_4SdoOpn
import IGBlueprint.Lib.N11_4RmtCor

/-! # Node 11.4, the walk side: the readings of a chord `OKV` along the line

`mark_off`: a point of the window off the path is no mark. `along_path`: where the line runs on the path from the tip on, a little beyond the point `u`, the reading at `u`
is nothing and `u` is no mark, though the path may touch the wall. `values_of_key`: `N11_4Arv.lineValues_of_key` with the clause about marks point by point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Rmt.Cutd (cum_near)

variable {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem ray_sign {s : Side} {ρ : ℝ} (h : 0 < ρ) : s.sign * ρ ∈ s.ray ∧ |s.sign * ρ| = ρ := by
  cases s <;> simp [Side.ray, Side.sign, h, abs_of_pos h]

theorem ray_eq {s : Side} {u : ℝ} (h : u ∈ s.ray) : u = s.sign * |u| ∧ 0 < |u| := by
  have h : 0 < s.sign * u := h
  cases s <;> simp only [Side.sign] at h ⊢
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith

theorem ray_unique {s t : Side} {u : ℝ} (h : u ∈ s.ray) (h' : u ∈ t.ray) : s = t := by
  have h : 0 < s.sign * u := h
  have h' : 0 < t.sign * u := h'
  cases s <;> cases t <;> simp only [Side.sign] at h h' <;> first | rfl | linarith

theorem uIcc_ray {s : Side} {u : ℝ} (h : u ∈ s.ray) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ |u|) : s.sign * ρ ∈ uIcc 0 u := by
  rw [(ray_eq h).1]
  cases s <;> simp only [Side.sign, mem_uIcc]
  · right; constructor <;> linarith
  · left; constructor <;> linarith

theorem abs_uIcc {u v : ℝ} (h : v ∈ uIcc 0 u) : |v| ≤ |u| := by
  rcases mem_uIcc.1 h with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]

theorem win_sub (hL : 0 < J.L) : Wn J ⊆ J.e.near (-(20 * J.L)) := near_sub J.e (by linarith)

theorem unzoomed (ok : OKV J κ x r N₀ B₀) : x.d.good := by
  have h := N11_4ProtectedStroke.good_zoom ok.good J.e (-(x.height J κ))
  have e := N11_4ProtectedStroke.zoomData_cancel J.e (-(x.height J κ)) x.d
  rw [neg_neg] at e
  exact e ▸ h

/-- A point of the window off the path is no mark. -/
theorem mark_off (ok : OKV J κ x r N₀ B₀) (hL : 0 < J.L) {s : Side} {u : ℝ} (hu : u ∈ s.ray) (hW : (x.zoomed J κ).f (realPt u) ∈ Wn J)
    (hP : x.d.f (realPt u) ∉ x.P.trace) : u ∉ x.d.w.marks := by
  intro hm
  have h0 : u ≠ 0 := fun h => by have := (ray_eq hu).2; rw [h, abs_zero] at this; exact lt_irrefl _ this
  obtain ⟨t, ht, hj⟩ := ok.jump u hm h0
  obtain rfl := ray_unique hu ht
  refine hj ?_
  have c1 : Continuous fun t : ℝ => (x.zoomed J κ).f (realPt t) := N11_4Rmt.line_cont ok.good.2.1
  have c2 : Continuous fun t : ℝ => x.d.f (realPt t) := N11_4Rmt.line_cont (unzoomed ok).2.1
  have h1 : ∀ᶠ v : ℝ in 𝓝 u, (x.zoomed J κ).f (realPt v) ∈ J.e.near (-(20 * J.L)) ∧ x.d.f (realPt v) ∉ x.P.trace :=
    Filter.Eventually.and (c1.continuousAt.preimage_mem_nhds ((N10_9Fin.isOpen_near _ _).mem_nhds (win_sub hL hW)))
      (c2.continuousAt.preimage_mem_nhds ((isClosed_trace _).isOpen_compl.mem_nhds hP))
  have h2 : Tendsto (fun z : ℝ => s.sign * z) (𝓝[<] |u|) (𝓝 u) := by
    have : Tendsto (fun z : ℝ => s.sign * z) (𝓝 |u|) (𝓝 (s.sign * |u|)) := (continuous_const.mul continuous_id).continuousAt
    rw [← (ray_eq hu).1] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually h1, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (ray_eq hu).2)] with z hz hz0
  have h3 := (ok.readings s _ (ray_sign hz0).1 hz.1).1 hz.2
  rw [(ray_sign hz0).2] at h3
  rw [h3, (ok.readings s u hu (win_sub hL hW)).1 hP]

/-- Where the line runs on the path from the tip to a little beyond `u`, there is no reading at `u` and no mark. -/
theorem along_path (ok : OKV J κ x r N₀ B₀) (hL : 0 < J.L) {s : Side} {u u' : ℝ} (hu : u ∈ s.ray) (hu' : u' ∈ s.ray) (h : |u| < |u'|)
    (hW : ∀ v ∈ uIcc 0 u', (x.zoomed J κ).f (realPt v) ∈ Wn J) (hP : ∀ v ∈ uIcc 0 u', x.d.f (realPt v) ∈ x.P.trace) :
    x.d.w.cum s |u| = 0 ∧ u ∉ x.d.w.marks := by
  have key : ∀ ρ, 0 ≤ ρ → ρ < |u'| → x.d.w.cum s ρ = 0 := by
    intro ρ h0 h1
    obtain ⟨η, hη, hc⟩ := cum_near x.d.w s ρ
    set m := min (ρ + η) |u'| with hm
    have hρm : ρ < m := lt_min (by linarith) h1
    have hv : ∀ v, s.sign * v ∈ Ioo ρ m → v = s.sign * (s.sign * v) ∧ 0 < s.sign * v := fun v hv =>
      ⟨by cases s <;> simp [Side.sign], h0.trans_lt hv.1⟩
    obtain ⟨v, hvI, hoff⟩ : ∃ v, s.sign * v ∈ Ioo ρ m ∧ (x.d.f (realPt v) ∉ x.P.trace ∨ x.d.f (realPt v) ∉ ⋃ t, (x.c t).trace) := by
      have hW' : ∀ v, s.sign * v ∈ Ioo ρ m → (x.zoomed J κ).f (realPt v) ∈ Wn J := fun v h2 => by
        obtain ⟨e, h3⟩ := hv v h2
        rw [e]
        exact hW _ (uIcc_ray hu' h3.le (h2.2.le.trans (min_le_right _ _)))
      cases s with
      | left =>
        obtain ⟨v, h2, h3⟩ := ok.thin (-m) (-ρ) (by linarith) fun v h2 => hW' v (by simp only [Side.sign]; exact ⟨by linarith [h2.2], by linarith [h2.1]⟩)
        exact ⟨v, by simp only [Side.sign]; exact ⟨by linarith [h2.2], by linarith [h2.1]⟩, h3⟩
      | right =>
        obtain ⟨v, h2, h3⟩ := ok.thin ρ m hρm fun v h2 => hW' v (by simp only [Side.sign, one_mul]; exact h2)
        exact ⟨v, by simp only [Side.sign, one_mul]; exact h2, h3⟩
    obtain ⟨e, h3⟩ := hv v hvI
    have hmem : v ∈ uIcc 0 u' := by
      rw [e]; exact uIcc_ray hu' h3.le (hvI.2.le.trans (min_le_right _ _))
    have h4 := (ok.readings s v h3 (win_sub hL (hW v hmem))).2 (hoff.resolve_left (not_not.2 (hP v hmem)))
    have h5 : |v| = s.sign * v := by
      have := (ray_sign (s := s) h3).2
      rwa [← e] at this
    rw [h5] at h4
    rw [← hc _ hvI.1.le (hvI.2.trans_le (min_le_left _ _)), h4]
  refine ⟨key _ (abs_nonneg _) h, fun hm => ?_⟩
  have h0 := (ray_eq hu).2
  have hmem : u ∈ uIcc 0 u' := by
    rw [(ray_eq hu).1]; exact uIcc_ray hu' h0.le h.le
  obtain ⟨t, ht, hj⟩ := ok.jump u hm (fun h => by rw [h, abs_zero] at h0; exact lt_irrefl _ h0)
  obtain rfl := ray_unique hu ht
  refine hj ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h0)] with z hz hz0
  rw [key _ (abs_nonneg _) h, key z (le_of_lt hz0) ((show z < |u| from hz).trans h)]

/-- `N11_4Arv.lineValues_of_key`, its proof, with the clause about marks at the points themselves. -/
theorem values_of_key {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap} (hQ : Partition.validW Q N B δ) (h0 : φ (pt 0) = pt 0)
    (hpole : pole ∈ closure Q.common → φ pole = pole)
    (key : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q → ∃ x ∈ s.ray, φ (realPt y) = realPt x ∧ d.w.cum s |x| = Q.d.w.cum s |y| ∧ x ∉ d.w.marks) :
    LineValues d Q φ := by
  have reading : ∀ q ∈ fitDom Q, q ∉ half → (q = pole → φ pole = pole) → d.sameReading Q.d (φ q) q := by
    intro q hq hqh hp
    rcases boundary_cases (fitDom_subset_closure hQ hq) hqh with h | h | ⟨s, y, hy, h⟩
    · exact Or.inr (Or.inl ⟨h ▸ h0, h⟩)
    · exact Or.inl ⟨h ▸ hp h, h⟩
    · rw [h] at hq ⊢
      obtain ⟨x, hx, e, hr, -⟩ := key s y hy hq
      exact Or.inr (Or.inr ⟨s, x, hx, y, hy, e, rfl, hr⟩)
  have rails : ∀ i, ∀ z ∈ withRails \ rect, Q.gate i z ∈ fitDom Q ∧ ∃ s : Side, ∃ y ∈ s.ray, Q.gate i z = realPt y := by
    intro i z hz
    obtain ⟨s, y, hy, e, -⟩ := (hQ.2.2.1 i).2.2.2.1 z hz
    exact ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz.1⟩), s, y, hy, e⟩
  refine ⟨fun i z hz => ?_, fun w hw hwh => ?_, fun i z hz => ?_⟩
  · obtain ⟨hq, s, y, hy, e⟩ := rails i z hz
    rw [e] at hq ⊢
    obtain ⟨x, hx, ex, -, hm⟩ := key s y hy hq
    exact ⟨s, x, hx, ex, hm⟩
  · exact reading w (Or.inl hw) hwh fun h => hpole (h ▸ hw)
  · obtain ⟨hq, s, y, hy, e⟩ := rails i z hz
    have hne : Q.gate i z ≠ pole := e ▸ OnePoint.coe_ne_infty _
    refine reading _ hq ?_ fun h => absurd h hne
    rw [e]
    rintro ⟨v, hv, e'⟩
    obtain rfl := OnePoint.coe_injective e'
    exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hv)

end IGBlueprint.Lib.N11_4Sdo
