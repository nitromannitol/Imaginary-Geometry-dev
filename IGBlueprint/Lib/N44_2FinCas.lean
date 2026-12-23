import IGBlueprint.Lib.N44_2FinWst
import IGBlueprint.Lib.N44_2FinStv
import IGBlueprint.Lib.N43_5FinTop

/-!
# Node 44.2, step `EdgeStep`: the frame of the second stage

`ArmGeo a L R`: the two arms of the input `a`. If the first arc of the left arm lands on the other side, then `Arm.frame` gives the slit
chart of the first arc in the launch frame, the lift of the second stage, and the other arm.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real NNReal

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Rst IGBlueprint.Lib.N43_5Fin
open QuantumZipper (Hbar)

/-- The second stage exists. -/
def Launched (b : ArmInput) : Prop :=
  Arc b ∧ Second b (sat ∅) ∧ ∃ t S, Reaches (b.slit.stage b) (b.slit.M b.slit.other) b.slit.q S t

/-- The two arms of an input. -/
structure ArmGeo (a : ArmInput) (L R : Curve) (p p' : ℝ) : Prop where
  reg : Reg a ∅
  rays : Rays a
  path : L = (arm flip a .left).path
  arcs : Arcs a.z L R
  footL : L.finish = realPt p
  footR : R.finish = realPt p'
  second : Wrong (launch flip a .left) → Launched (launch flip a .left)

theorem join_meet {a b : Curve} (hab : a.finish = b.start) (ha : a.start ≠ a.finish) (hb : b.start ≠ b.finish) (hs : (a.join b).Simple)
    {q : Sph} (h1 : q ∈ a.trace) (h2 : q ∈ b.trace) : q = a.finish := by
  obtain ⟨θ, hp0, hp1, e1, e2⟩ := N1_1J.join_parts hab ⟨1, ⟨zero_le_one, le_rfl⟩, ha.symm⟩ hb
  have key : ∀ y : Sph, y ∈ a.trace → y ∈ b.trace → y = (a.join b).run θ := fun y h1 h2 => by
    rw [← e1, N15_1.trace_part _ le_rfl hp0.le hp1.le] at h1
    rw [← e2, N15_1.trace_part _ hp0.le hp1.le le_rfl] at h2
    obtain ⟨s, hs', rfl⟩ := h1
    obtain ⟨t, ht, e⟩ := h2
    have h3 : t = s := hs ⟨hp0.le.trans ht.1, ht.2⟩ ⟨hs'.1, hs'.2.trans hp1.le⟩ e
    rw [show s = θ from le_antisymm hs'.2 (h3 ▸ ht.1)]
  rw [key q h1 h2]
  exact (key a.finish ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ (hab ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)).symm

section Arcs

variable {z : ℂ} {L R : Curve}

theorem ray_pt {s : Side} {q : Sph} (h : q ∈ s.physicalRay) : q ∈ closure half ∧ q ≠ pole ∧ q ≠ pt 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨N9_8.realPt_mem_closure_half x, OnePoint.coe_ne_infty _, fun e => ?_⟩
  have h1 : (x : ℂ) = 0 := OnePoint.coe_injective e
  exact ne_of_ray hx (by exact_mod_cast h1)

theorem half_pt {q : Sph} (h : q ∈ half) : q ∈ closure half ∧ q ≠ pole ∧ q ≠ pt 0 := by
  refine ⟨subset_closure h, ?_, ?_⟩ <;> obtain ⟨w, hw, rfl⟩ := h
  · exact OnePoint.coe_ne_infty _
  · intro e
    have h1 : 0 < w.im := hw
    rw [show w = 0 from OnePoint.coe_injective e] at h1; simp at h1

theorem curve_pt {c : Curve} {s s' : Side} (h0 : c.start ∈ half) (h1 : c.finish ∈ s.physicalRay) (h2 : c.openTrace ⊆ half ∪ s'.physicalRay) {q : Sph}
    (h : q ∈ c.trace) : q ∈ closure half ∧ q ≠ pole ∧ q ≠ pt 0 := by
  obtain ⟨t, ht, rfl⟩ := h
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; exact half_pt h0
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h']; exact ray_pt h1
  · rcases h2 ⟨t, ⟨h, h'⟩, rfl⟩ with h3 | h3
    exacts [half_pt h3, ray_pt h3]

theorem arcs_left (h : Arcs z L R) {q : Sph} (hq : q ∈ L.trace) : q ∈ closure half ∧ q ≠ pole ∧ q ≠ pt 0 :=
  curve_pt (by rw [h.startL]; exact ⟨z, h.seed, rfl⟩) h.endL h.openL hq

theorem arcs_right (h : Arcs z L R) {q : Sph} (hq : q ∈ R.trace) : q ∈ closure half ∧ q ≠ pole ∧ q ≠ pt 0 :=
  curve_pt (by rw [h.startR]; exact ⟨z, h.seed, rfl⟩) h.endR h.openR hq

end Arcs

variable {a : ArmInput} {L R : Curve} {p p' : ℝ}

theorem symm_closure {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (h : Symm ρ r τ) {q : Sph} (hq : q ∈ closure half) : ρ q ∈ closure half :=
  map_mem_closure h.iso.continuous hq fun q => h.hmap q

/-- A moved arm avoids the pole. -/
theorem symm_trace {ρ : SphereMap} {r : ℝ → ℝ} {τ : Side → Side} (h : Symm ρ r τ) {C : Curve}
    (hC : ∀ q ∈ C.trace, q ∈ closure half ∧ q ≠ pole ∧ q ≠ pt 0) : (C.map ρ).trace ⊆ closure half \ {pole} := by
  rw [h.trace]
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hC q hq
  refine ⟨symm_closure h h1, fun e => ?_⟩
  have e1 : q = ρ pole := by rw [← h.invol q, show ρ q = pole from e]
  rcases h.atPole with h4 | h4 <;> rw [h4] at e1
  exacts [h2 e1, h3 e1]

namespace ArmGeo

variable (G : ArmGeo a L R p p')
include G

theorem pneg : p < 0 := by
  obtain ⟨x, hx, e⟩ := G.arcs.endL
  rw [G.footL] at e
  have h1 : x = p := by have := OnePoint.coe_injective e; exact_mod_cast this
  have h2 : 0 < (-1 : ℝ) * x := hx
  linarith

theorem ppos : 0 < p' := by
  obtain ⟨x, hx, e⟩ := G.arcs.endR
  rw [G.footR] at e
  have h1 : x = p' := by have := OnePoint.coe_injective e; exact_mod_cast this
  have h2 : 0 < (1 : ℝ) * x := hx
  linarith

/-- The first arc lands on its own side. -/
theorem own (h : a.x < 0) : L = a.first ∧ p = a.x := by
  have h1 : a.land .left ∈ Side.left.ray := by show 0 < (-1 : ℝ) * a.x; linarith
  have h2 : L = a.first := by rw [G.path, Reg.arm_right h1]; rfl
  refine ⟨h2, ?_⟩
  have h3 := G.footL
  rw [h2, show a.first.finish = realPt a.x from G.reg.real .left] at h3
  have := OnePoint.coe_injective h3
  exact_mod_cast this.symm

/-- **The launch frame.** -/
theorem frame (h : 0 < a.x) {ρ : SphereMap} {r : ℝ → ℝ} (hρ : restore flip a .left = ρ) (hr : ∀ y : ℝ, y ≠ 0 → ρ (realPt y) = realPt (r y)) :
    ∃ (b : ArmInput) (Φ : ℂ → ℂ) (τ : ℂ → ℝ) (op sd ot s : ℝ) (T : Set ℂ), b = launch flip a .left ∧ (∀ q, ρ (ρ q) = q) ∧
      a.first = b.first.map ρ ∧ b.first = a.first.map ρ ∧ (∀ q, q ∈ b.first.trace ↔ ρ q ∈ a.first.trace) ∧ b.x = r a.x ∧ pt b.z = ρ (pt a.z) ∧
      ArcC b.first b.z b.x ∧ PlnC b.first b.z b.x Φ τ op sd ot ∧ Other b.first b.z b.x (r p') (R.map ρ).finiteTrace ∧
      Stage2 Φ b.x (r p) s (R.map ρ).finiteTrace T ∧ (∀ v ∈ T, ρ (pt (Φ v)) ∈ L.trace ∧ (pt (Φ v) ∈ b.first.trace → Φ v = b.x)) ∧ 0 < b.x ∧ r p < 0 := by
  have hs : a.land .left ∈ Side.left.opp.ray := by show 0 < (1 : ℝ) * a.x; linarith
  obtain ⟨r', τ', hL⟩ := exists_launch (a := a) G.reg.ends.1.1 G.rays .left
  have hW := G.reg.launch_wrong hL G.rays hs
  obtain ⟨hA, hS, t, S, hRe⟩ := G.second hW
  have hpath := Reg.path_wrong hL hs hS
  rw [← G.path, hρ] at hpath
  have hx1 := G.reg.launch_finish hL
  rw [hρ] at hL
  set b := launch flip a .left with hb
  have hsym := hL.sym
  have hrr : ∀ y : ℝ, y ≠ 0 → r' y = r y := fun y hy => by
    have h1 := (hsym.real y hy).symm.trans (hr y hy)
    exact_mod_cast OnePoint.coe_injective h1
  have hf1 : a.first = b.first.map ρ := hL.first.symm
  have hf2 : b.first = a.first.map ρ := by rw [hf1, hsym.map_map]
  obtain ⟨Φ, τ, op, sd, ot, P, T, s, p₀, T1, T2, T3, T4, T5, T6, T7, T8, T9⟩ := stage_lift hA hS.valid hRe
  have hj : b.first.finish = (b.slit.tail b).start := hS.start.symm
  have hz : pt b.z = ρ (pt a.z) := by
    rw [← hA.start, hf2, hsym.start, show a.first.start = pt a.z from (G.reg.closed .left).2.2.1]
  have hxne : a.x ≠ 0 := h.ne'
  have hbx : b.x = r a.x := by
    have h1 : realPt b.x = realPt (r' (a.land .left)) := hA.finish.symm.trans hx1
    rw [← hrr _ hxne]
    exact_mod_cast OnePoint.coe_injective h1
  have hp0 : p₀ = r p := by
    have h1 : L.finish = ρ (realPt p₀) := by rw [hpath, hsym.finish, join_finish hj, T7]
    rw [G.footL] at h1
    have h2 : realPt p₀ = ρ (realPt p) := by rw [h1, hsym.invol]
    rw [hr p G.pneg.ne] at h2
    exact_mod_cast OnePoint.coe_injective h2
  have hLt : L.trace = ρ '' (b.first.trace ∪ (b.slit.tail b).trace) := by rw [hpath, hsym.trace, N7_3Fin.trace_join hj]
  have hmeet : ∀ q ∈ b.first.trace, q ∈ (b.slit.tail b).trace → q = realPt b.x := fun q h1 h2 => by
    rw [← hA.finish]
    refine join_meet hj ?_ ?_ hS.simple h1 h2
    · rw [hA.start, hA.finish]
      intro e
      have h3 : 0 < b.z.im := hA.seed
      rw [show b.z = (b.x : ℂ) from OnePoint.coe_injective e] at h3; simp at h3
    · rw [← hj, hA.finish, T7]
      intro e
      have h3 : b.x = p₀ := by exact_mod_cast OnePoint.coe_injective e
      linarith [hA.pos]
  have hbx0 : 0 < b.x := hA.pos
  -- the other arm
  have hRb : ∀ v : ℂ, v ∈ (R.map ρ).finiteTrace → ρ (pt v) ∈ R.trace := fun v hv => by
    have h1 : pt v ∈ (R.map ρ).trace := hv
    rw [hsym.trace] at h1
    obtain ⟨q, hq, e⟩ := h1
    rw [← e, hsym.invol]; exact hq
  have hone : ∀ v : ℂ, v ∈ (R.map ρ).finiteTrace → ρ (pt v) ∈ L.trace → v = b.z := fun v h1 h2 => by
    have h3 : ρ (pt v) ∈ L.trace ∩ R.trace := ⟨h2, hRb v h1⟩
    rw [G.arcs.meet] at h3
    have h4 : pt v = ρ (pt a.z) := by rw [← hsym.invol (pt v), show ρ (pt v) = pt a.z from h3]
    rw [← hz] at h4; exact OnePoint.coe_injective h4
  have hbsub : ∀ q ∈ b.first.trace, ρ q ∈ L.trace := fun q hq => by rw [hLt]; exact ⟨q, .inl hq, rfl⟩
  have htsub : ∀ q ∈ (b.slit.tail b).trace, ρ q ∈ L.trace := fun q hq => by rw [hLt]; exact ⟨q, .inr hq, rfl⟩
  have hrp' : (R.map ρ).finish = realPt (r p') := by rw [hsym.finish, G.footR, hr p' G.ppos.ne']
  have hO : Other b.first b.z b.x (r p') (R.map ρ).finiteTrace := by
    refine other_curve (symm_trace hsym fun q => arcs_right G.arcs) (by rw [hsym.start, G.arcs.startR, hz]) hrp' (fun e => ?_) fun v h1 h2 =>
      hone v h1 (hbsub _ h2)
    have h1 : (b.x : ℂ) = b.z := hone b.x (show realPt b.x ∈ _ by rw [← e, ← hrp']; exact finish_mem _)
      (hbsub _ (show realPt b.x ∈ _ by rw [← hA.finish]; exact finish_mem _))
    have h3 : 0 < b.z.im := hA.seed
    rw [← h1] at h3; simp at h3
  refine ⟨b, Φ, τ, op, sd, ot, s, T, rfl, hsym.invol, hf1, hf2, fun q => ?_, hbx, hz, arcC_of_arc hA, P, hO, ⟨T1, T2, T3, T4, T5, ?_, ?_, ?_⟩, ?_, hbx0, ?_⟩
  · rw [hf1, hsym.trace]; exact (hsym.inj.mem_set_image).symm
  · rw [T6, hp0]
  · rw [← hp0]; linarith
  · intro v hv h1
    have h2 := hone _ h1 (htsub _ (T9 v hv))
    have h3 := hmeet (pt b.z) (by rw [← hA.start]; exact run_mem _ ⟨le_rfl, zero_le_one⟩) (h2 ▸ T9 v hv)
    have h4 : 0 < b.z.im := hA.seed
    rw [show b.z = (b.x : ℂ) from OnePoint.coe_injective h3] at h4; simp at h4
  · exact fun v hv => ⟨htsub _ (T9 v hv), fun h1 => OnePoint.coe_injective (hmeet _ h1 (T9 v hv))⟩
  · rw [← hp0]; exact T8

end ArmGeo

end IGBlueprint.Lib.N44_2Fin
