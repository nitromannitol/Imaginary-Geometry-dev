import IGBlueprint.Lib.ExtMillerWuPd
import IGBlueprint.Lib.ExtMillerWuSd
import IGBlueprint.Lib.N5_3FinGap

/-!
# Miller–Wu, intersection dimension: the common points of the two curves in the pockets
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open InteractingSLE
open IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region
open IGBlueprint.Lib.ExtYu (ptInj ptCont ptOpen pt_ne ptValue mem_Hbar_iff)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {c y : Curve} {p : Pocket} {η : ℝ → ℂ} {W : ℝ → ℝ} {τ : ℝ}

/-- The negative axis is mapped to the arc. -/
theorem neg_arc (hg : Good c) (hp : p.ofChord c) (hs : p.side = .right) {x : ℝ} (hx : x < 0) :
    localCoord p.chart x ∈ c.finiteTrace := by
  have h1 : p.chart (realPt x) ∈ bank p.chart p.side.opp := by
    refine mem_image_of_mem _ ⟨x, ?_, rfl⟩
    rw [hs]; show (0:ℝ) < -1 * x; linarith
  rw [hp.2.2.2.2.2.2.2.1, Pocket.arc, N4_5B.openTrace_part hg.1 hp.1 hp.2.1 hp.2.2.1] at h1
  obtain ⟨u, -, hu⟩ := h1
  show pt _ ∈ c.trace
  rw [← chart_co hg hp (of_mem_Hbar x)]
  exact hu ▸ N9_8.run_mem_trace c _

/-- A common point at a time inside a right pocket. -/
theorem meet_at (hg : Good c) (h : Pasted c y .right) {z : ℂ} (_hz : z ∈ QuantumZipper.H) (hp : p.ofChord c) (hs : p.side = .right)
    {t : ℝ} (hI : t ∈ Ioo p.first p.last) (he : c.run t = pt z) (h2 : z ∈ y.finiteTrace) :
    ∃ x : ℝ, x < 0 ∧ localCoord p.chart x = z ∧ x ∈ (p.branch y).realTrace := by
  have harc : pt z ∈ bank p.chart p.side.opp := by
    rw [hp.2.2.2.2.2.2.2.1, Pocket.arc, N4_5B.openTrace_part hg.1 hp.1 hp.2.1 hp.2.2.1]
    have hd := sub_pos.2 hp.2.1
    refine ⟨(t - p.first) / (p.last - p.first), ⟨div_pos (sub_pos.2 hI.1) hd, (div_lt_one hd).2 (by linarith [hI.2])⟩, ?_⟩
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, he]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := harc
  have hx0 : x < 0 := by
    rw [hs] at hx
    have : (0:ℝ) < -1 * x := hx
    linarith
  refine ⟨x, hx0, ?_, ?_⟩
  · have h3 := chart_co hg hp (of_mem_Hbar x)
    exact ptInj (h3.symm.trans hxe)
  · by_contra hnb
    exact avoid_closed hg h hp hs (N9_8.realPt_mem_closure_half x) hnb (by rw [hxe]; exact h2)

/-- **The common points in `ℍ`.** -/
theorem meet_iff (hg : Good c) (h : Pasted c y .right) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    z ∈ c.finiteTrace ∩ y.finiteTrace ↔ ∃ p : Pocket, p.ofChord c ∧ p.side = .right ∧
      ∃ x : ℝ, x < 0 ∧ localCoord p.chart x = z ∧ x ∈ (p.branch y).realTrace := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, he⟩ : pt z ∈ c.run '' unitInterval := h1
    have hn : t ∉ contacts .right c := fun hc => shore_not_H hc.2 hz he
    obtain ⟨p, hp, hs, hI⟩ := interval_exists hg ht hn
    exact ⟨p, hp, hs, meet_at hg h hz hp hs hI he h2⟩
  · rintro ⟨p, hp, hs, x, hx, he, hb⟩
    refine ⟨he ▸ neg_arc hg hp hs hx, ?_⟩
    have h1 : p.chart (realPt x) ∈ y.run '' Icc (clk y p.entry) (clk y p.exit) := by
      rw [← branch_run h hp hs]; exact mem_image_of_mem _ hb
    obtain ⟨u, -, hu⟩ := h1
    show pt z ∈ y.trace
    have h3 := chart_co hg hp (of_mem_Hbar x)
    rw [← he, ← h3]
    exact hu ▸ N9_8.run_mem_trace y u

/-- Nonnegative points of a right pocket are mapped to the real line. -/
theorem nonneg_real (hg : Good c) (hp : p.ofChord c) (hs : p.side = .right) {x : ℝ} (hx : 0 ≤ x) :
    (localCoord p.chart x).im = 0 := by
  rcases hx.eq_or_lt with h | h
  · have h1 : p.chart (pt 0) ∈ shore .right := by
      rw [chart_zero hp]; exact (left_contacts hp hs).1.2
    have h2 := chart_co hg hp (of_mem_Hbar x)
    rw [← h, Complex.ofReal_zero] at h2 ⊢
    by_contra hn
    have h3 : (localCoord p.chart 0) ∈ Hbar := by
      have h4 : p.chart (pt 0) ∈ closure half := (chart_zero hp) ▸ hg.2.2.2 (N9_8.run_mem_trace c _)
      rw [h2] at h4
      exact mem_Hbar_iff.1 h4
    exact shore_not_H h1 (z := localCoord p.chart 0) (lt_of_le_of_ne h3 (Ne.symm hn)) h2
  · rw [(coord_base hp (hs ▸ (show (0:ℝ) < 1 * x by linarith) : x ∈ p.side.ray)).2.1]
    exact Complex.ofReal_im _

/-- **A component on the right of the tip is a right pocket.** -/
theorem right_of_disc (hg : Good c) (hp : p.ofChord c) (htr : c.finiteTrace = η '' Ici 0) (S : Smp W η) (hτ : 0 ≤ τ)
    (hfree : ∀ z ∈ points p.dom, z ∉ fwdHull W τ) {x δ : ℝ} (hx : 0 < x) (hxF : 0 < (Fb W τ x).im) (hδ : 0 < δ)
    (hxD : ∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) δ, fwdMapInv W τ z ∈ points p.dom) : p.side = .right := by
  by_contra hs
  have hs : p.side = .left := by
    rcases h : p.side with _ | _
    · rfl
    · exact absurd h hs
  have K := pk_of_pocket hg hp htr
  have hu : (-1 : ℝ) ∈ p.side.ray := by rw [hs]; show (0:ℝ) < -1 * -1; norm_num
  have h := coord_base hp hu
  set b := p.atReal (-1) with hb
  have hb0 : b < 0 := by
    have h2 := h.2.2
    rw [hs] at h2
    have : (0:ℝ) < -1 * b := h2
    linarith
  have hbη : (b : ℂ) ∉ η '' Ici 0 := by
    rw [← htr]
    intro hm
    have h3 : p.chart (realPt (-1)) ∈ p.base := mem_image_of_mem _ ⟨_, hu, rfl⟩
    exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 h3 (h.1 ▸ hm)
  have hcl : IsClosed (η '' Ici 0) := by
    rw [← htr]
    exact (N19_2.isCompact_trace c).isClosed.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hbε⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hbη
  have hbcl : (b : ℂ) ∈ closure (points p.dom) := by rw [← h.2.1]; exact K.F_cl (of_mem_Hbar _)
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 hbcl _ isOpen_ball (mem_ball_self hε)
  have hsub := K.sub_of_meet (HalfPlaneSep.isPreconnected_ball_inter_H (b : ℂ) ε)
    (fun z hz => ⟨hz.2, hbε hz.1⟩) ⟨hw, (K.sub hwD).1⟩ hwD
  have hDc : IsPreconnected (points p.dom) := by
    obtain ⟨z₀, -, h⟩ := K.comp; rw [h]; exact isPreconnected_connectedComponentIn
  exact S.not_both hτ hDc K.sub hfree hx hxF hδ hxD hb0 hε hbη (by rwa [inter_comm])

end IGBlueprint.Lib.ExtMillerWu
