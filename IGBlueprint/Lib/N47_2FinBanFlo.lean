import IGBlueprint.Lib.N47_2FinEdg
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.ExtMillerSheffieldIG1Between
import InteractingSLE.Spec.Supplement.PocketMirrorAssembly

/-!
# Node 47.2: the two walks of a band as flows

A simple chord of the half-plane from zero to infinity is a proper flow (`flow`). In the frontier order the right walk does not enter the
left side of the left walk and conversely (`Walls`): a point of a walk off the contacts is on the closure of a gap, and a gap is on
neither side. So the pocket shape of 15.1 applies to the two walks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14

local notation "I" => unitInterval
local notation "QH" => QuantumZipper.H

/-- The half line as a half-open interval. -/
def tau (t : ℝ≥0) : ℝ := (t : ℝ) / (1 + t)

theorem tau_mem (t : ℝ≥0) : tau t ∈ I ∧ tau t < 1 := by
  have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
  have h2 : tau t < 1 := (div_lt_one h1).2 (by linarith)
  exact ⟨⟨div_nonneg t.2 h1.le, h2.le⟩, h2⟩

theorem tau_mono : StrictMono tau := fun a b hab => by
  have hab' : (a : ℝ) < b := hab
  show (a : ℝ) / (1 + a) < b / (1 + b)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem tau_surj {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) : ∃ r : ℝ≥0, tau r = w := by
  have h1 : 0 < 1 - w := by linarith
  refine ⟨⟨w / (1 - w), div_nonneg hw0 h1.le⟩, ?_⟩
  show w / (1 - w) / (1 + w / (1 - w)) = w
  field_simp
  ring

theorem tau_cont : Continuous tau := by
  unfold tau
  exact Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity

theorem tau_lim : Tendsto tau atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ≥0 => 1 - (1 + (t : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)))
  rw [sub_zero] at h1
  refine h1.congr fun t => ?_
  have h2 : 1 + (t : ℝ) ≠ 0 := by positivity
  unfold tau; field_simp; ring

/-- A simple chord of the half-plane, as a flow. -/
def flow (c : Curve) (t : ℝ≥0) : ℂ := value (c.run (tau t))

variable {c L R : Curve}

theorem run_one (hh : halfChord c) : c.run 1 = pole := hh.2.1
theorem run_zero (hh : halfChord c) : c.run 0 = pt 0 := hh.1

theorem flow_ne (hc : c.Simple) (hh : halfChord c) (t : ℝ≥0) : c.run (tau t) ≠ pole := fun h =>
  (tau_mem t).2.ne (hc (tau_mem t).1 mem1 (h.trans (run_one hh).symm))

theorem flow_pt (hc : c.Simple) (hh : halfChord c) (t : ℝ≥0) : pt (flow c t) = c.run (tau t) := pt_value (flow_ne hc hh t)

theorem flow_mem (hc : c.Simple) (hh : halfChord c) (t : ℝ≥0) : pt (flow c t) ∈ c.trace := by
  rw [flow_pt hc hh]; exact run_mem c (tau_mem t).1

theorem flow_range (hc : c.Simple) (hh : halfChord c) : range (flow c) = c.finiteTrace := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact flow_mem hc hh t
  · rintro ⟨t, ht, e⟩
    have h1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
      rw [h, run_one hh] at e; exact OnePoint.coe_ne_infty z e.symm
    obtain ⟨r, rfl⟩ := tau_surj ht.1 h1
    exact ⟨r, OnePoint.coe_injective ((flow_pt hc hh r).trans e)⟩

theorem flow_simple (hc : c.Simple) (hh : halfChord c) : GB11.IsCompleteSimpleFlow (flow c) := by
  have hcont : Continuous fun t => c.run (tau t) := (N17_2Window.continuous_run c).comp tau_cont
  refine ⟨continuous_iff_continuousAt.2 fun t => ?_, fun s t h => ?_, ?_, fun t => ?_, ?_⟩
  · exact ContinuousAt.comp (g := value) (N8_2Fin.continuousAt_value_WS (flow_ne hc hh t)) hcont.continuousAt
  · refine tau_mono.injective (hc (tau_mem s).1 (tau_mem t).1 ?_)
    rw [← flow_pt hc hh, ← flow_pt hc hh, h]
  · refine OnePoint.coe_injective ((flow_pt hc hh 0).trans ?_)
    rw [show tau 0 = 0 by simp [tau], run_zero hh]; rfl
  · exact mem_chalf.1 (hh.2.2 (flow_mem hc hh t))
  · have h1 : Tendsto (fun t => (flow c t : Sph)) atTop (𝓝 (OnePoint.infty : Sph)) := by
      have h2 := ((N17_2Window.continuous_run c).tendsto 1).comp tau_lim
      rw [run_one hh] at h2
      exact h2.congr fun t => (flow_pt hc hh t).symm
    have h4 : comap (OnePoint.some : ℂ → Sph) (𝓝 OnePoint.infty) = cocompact ℂ := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.comap_coe_nhds_infty
    have h3 : Tendsto (flow c) atTop (cocompact ℂ) := h4 ▸ tendsto_comap_iff.2 h1
    exact (tendsto_norm_cocompact_atTop (E := ℂ)).comp h3

theorem flow_prec (hc : c.Simple) (hh : halfChord c) (s t : ℝ≥0) : c.precedes (pt (flow c s)) (pt (flow c t)) ↔ s ≤ t := by
  rw [flow_pt hc hh, flow_pt hc hh, prec_iff hc (tau_mem s).1 (tau_mem t).1, tau_mono.le_iff_le]

/-! ### The sides -/

theorem mem_closure_pt {V : Set ℂ} {z : ℂ} : pt z ∈ closure (pt '' V) ↔ z ∈ closure V := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image V]; rfl

theorem comp_right {A : Set ℂ} {z w : ℂ} (hz : z ∈ rightSideOf A) (hw : w ∈ connectedComponentIn (QH \ A) z) : w ∈ rightSideOf A := by
  obtain ⟨-, x, h1, h2, h3⟩ := hz
  exact ⟨connectedComponentIn_subset _ _ hw, x, h1, h2, connectedComponentIn_eq hw ▸ h3⟩

theorem comp_left {A : Set ℂ} {z w : ℂ} (hz : z ∈ leftSideOf A) (hw : w ∈ connectedComponentIn (QH \ A) z) : w ∈ leftSideOf A := by
  obtain ⟨-, x, h1, h2, h3⟩ := hz
  exact ⟨connectedComponentIn_subset _ _ hw, x, h1, h2, connectedComponentIn_eq hw ▸ h3⟩

theorem closed_fin (c : Curve) : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe

/-- The sides of two walks. -/
structure Walls (L R : Curve) : Prop where
  right : Disjoint L.finiteTrace (rightSideOf R.finiteTrace)
  left : Disjoint R.finiteTrace (leftSideOf L.finiteTrace)
  neg : ∀ x : ℝ, x < 0 → (x : ℂ) ∉ L.finiteTrace → (x : ℂ) ∉ R.finiteTrace
  pos : ∀ x : ℝ, 0 < x → (x : ℂ) ∉ R.finiteTrace → (x : ℂ) ∉ L.finiteTrace

theorem walls (h : frontierOrder L R c) : Walls L R := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hbL, -⟩, ⟨hbR, -⟩, -, -, hin⟩ := h
  have near : ∀ z : ℂ, (z ∈ L.finiteTrace ∨ z ∈ R.finiteTrace) → ¬ (z ∈ L.finiteTrace ∧ z ∈ R.finiteTrace) →
      ∃ V ∈ betweenComponents R.finiteTrace L.finiteTrace, z ∈ closure V := fun z hz hn => by
    obtain ⟨C, ⟨hC, h1, -⟩, -⟩ := hin (pt z) ⟨hz.elim (fun h => hbL h) fun h => hbR h, hn⟩
    obtain ⟨-, ⟨V, hV, hU⟩, -⟩ := hC
    exact ⟨V, hV, mem_closure_pt.1 (hU ▸ h1)⟩
  have dR : ∀ {V}, V ∈ betweenComponents R.finiteTrace L.finiteTrace → Disjoint V (rightSideOf R.finiteTrace) :=
    fun hV => ExtMillerSheffieldIG1.disjoint_right_of_mem_between hV
  have dL : ∀ {V}, V ∈ betweenComponents R.finiteTrace L.finiteTrace → Disjoint V (leftSideOf L.finiteTrace) :=
    fun hV => ExtMillerSheffieldIG1.disjoint_left_of_mem_between hV
  have sub : ∀ {V}, V ∈ betweenComponents R.finiteTrace L.finiteTrace → V ⊆ QH := fun hV =>
    ExtMillerSheffieldIG1.subset_H_of_mem_between hV
  have op : ∀ (c : Curve) z, IsOpen (connectedComponentIn (QH \ c.finiteTrace) z) := fun c z =>
    (QuantumZipper.isOpen_H.sdiff (closed_fin c)).connectedComponentIn
  have ball : ∀ (c : Curve) (x : ℝ), (x : ℂ) ∉ c.finiteTrace → ∃ δ > 0, ball (x : ℂ) δ ∩ c.finiteTrace = ∅ := fun c x hx => by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (closed_fin c).isOpen_compl _ hx
    exact ⟨δ, hδ, by rw [← disjoint_iff_inter_eq_empty]; exact disjoint_left.2 hb⟩
  refine ⟨disjoint_left.2 fun z hz hr => ?_, disjoint_left.2 fun z hz hr => ?_, fun x hx hn hR => ?_, fun x hx hn hL => ?_⟩
  · obtain ⟨V, hV, hc⟩ := near z (Or.inl hz) fun h1 => hr.1.2 h1.2
    obtain ⟨w, h1, h2⟩ := _root_.mem_closure_iff.1 hc _ (op R z) (mem_connectedComponentIn hr.1)
    exact disjoint_left.1 (dR hV) h2 (comp_right hr h1)
  · obtain ⟨V, hV, hc⟩ := near z (Or.inr hz) fun h1 => hr.1.2 h1.1
    obtain ⟨w, h1, h2⟩ := _root_.mem_closure_iff.1 hc _ (op L z) (mem_connectedComponentIn hr.1)
    exact disjoint_left.1 (dL hV) h2 (comp_left hr h1)
  · obtain ⟨V, hV, hc⟩ := near x (Or.inr hR) fun h1 => hn h1.1
    obtain ⟨δ, hδ, hb⟩ := ball L x hn
    obtain ⟨w, h1, h2⟩ := _root_.mem_closure_iff.1 hc _ isOpen_ball (mem_ball_self hδ)
    exact disjoint_left.1 (dL hV) h2 (GW4BarrierSelf.mem_leftSideOf_of_near hx hn hb ⟨h1, sub hV h2⟩)
  · obtain ⟨V, hV, hc⟩ := near x (Or.inl hL) fun h1 => hn h1.2
    obtain ⟨δ, hδ, hb⟩ := ball R x hn
    obtain ⟨w, h1, h2⟩ := _root_.mem_closure_iff.1 hc _ isOpen_ball (mem_ball_self hδ)
    exact disjoint_left.1 (dR hV) h2 (GW4BarrierSelf.mem_rightSideOf_of_near hx hn hb ⟨h1, sub hV h2⟩)

/-- **The pockets of the two walks.** -/
theorem pockets (h : frontierOrder L R c) : GW4Reg.WalkPocketShape (flow R) (flow L) ∧
    ∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace, GW3.HasOrientedUniformizer R.finiteTrace L.finiteTrace V := by
  have hw := walls h
  obtain ⟨hL, hR, hhL, hhR, ho, ht, -⟩ := h
  have fL := flow_simple hL hhL
  have fR := flow_simple hR hhR
  have rL := flow_range hL hhL
  have rR := flow_range hR hhR
  have hU : ∀ V ∈ betweenComponents (range (flow R)) (range (flow L)),
      GW3.HasOrientedUniformizer (range (flow R)) (range (flow L)) V := fun V hV => by
    refine GW3SidedProof.hasOrientedUniformizer_of_touching ⟨fR.1, fR.2.1, fun t => fR.2.2.2.1 t, fR.2.2.2.2⟩ fR.2.2.1
      ⟨fL.1, fL.2.1, fun t => fL.2.2.2.1 t, fL.2.2.2.2⟩ fL.2.2.1 (by rw [rL, rR]; exact hw.left) (fun x hx h1 => ?_) hV
    rw [rR] at h1
    rw [rL]
    by_contra h2
    exact hw.neg x hx h2 h1
  refine ⟨PocketMirror.pocketShapeDetStatement (flow R) (flow L) fR fL (fun s s' t t' e e' => ?_) (fun a b hab hsub => ?_)
    (by rw [rL, rR]; exact hw.right) (by rw [rL, rR]; exact hw.left) fun V hV => Or.inr (hU V hV), rR ▸ rL ▸ hU⟩
  · have h1 : ∀ {s t}, flow R s = flow L t → pt (flow R s) ∈ L.trace ∩ R.trace := fun {s t} e =>
      ⟨by rw [e]; exact flow_mem hL hhL t, flow_mem hR hhR s⟩
    have h2 := ho _ (h1 e') _ (h1 e)
    rw [flow_prec hR hhR, e, e', flow_prec hL hhL] at h2
    rw [← not_le, ← not_le, h2]
  · refine ht _ (part_arc hR (tau_mem a).1 (tau_mem b).1 (tau_mono hab)).simple ?_
    rw [N15_1.trace_part R (tau_mem a).1.1 (tau_mono hab).le (tau_mem b).1.2]
    rintro _ ⟨t, htI, rfl⟩
    obtain ⟨r, rfl⟩ := tau_surj ((tau_mem a).1.1.trans htI.1) (htI.2.trans_lt (tau_mem b).2)
    obtain ⟨q, hq⟩ := hsub ⟨r, ⟨tau_mono.le_iff_le.1 htI.1, tau_mono.le_iff_le.1 htI.2⟩, rfl⟩
    refine ⟨?_, run_mem R (tau_mem r).1⟩
    rw [← flow_pt hR hhR, ← hq]; exact flow_mem hL hhL q

end IGBlueprint.Lib.N47_2Fin
