import IGBlueprint.Lib.N10_9RwFin
import IGBlueprint.Lib.N13_3FinGeo

/-!
# Node 10.9, step S8: connected sets between the shields, the middle and the walls

The closed pockets of a middle path cover the closed half-plane and meet on the path. `sep_shields`, `sep_far`: a
connected set from one closed pocket to the other meets the path. `sep_wall`: the region between the shields with the
closed pocket of the other side is relatively open and closed off the shield, contains the path, and misses the wall.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N10_9Fin
open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw)
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

namespace SpF

open IGBlueprint.Lib.N9_3Fin (Shield)

/-- The closed pocket of a middle path on a side. -/
def Pk (M : Curve) (s : Side) : Set Sph := closure (onSphere (incident M s.sign).dom)

theorem trace_pk {M : Curve} (hM : Middle M) (s : Side) : M.trace ⊆ Pk M s := by
  have hS := N12_1Fin.middle_side hM s
  intro p hp
  show p ∈ closure (onSphere _)
  rw [N9_3Fin.S1.closure_dom hS]
  rcases N9_3Fin.trace_split M hp with h | h | h
  · rw [← N9_3Fin.S1.bank_opp hS] at h
    obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := h
    exact ⟨_, N7_3Fin.realPt_mem x, rfl⟩
  · exact ⟨pt 0, N17_2Chart.pt_zero_mem, by rw [(N12_1Fin.middle_reg hM s).zero, h, hM.1.1]⟩
  · exact ⟨pole, N17_2Chart.pole_mem, by rw [(N12_1Fin.middle_reg hM s).inf, h, hM.1.2.1]⟩

/-- **The closed pockets cover the closed half-plane.** -/
theorem pk_cover {M : Curve} (hM : Middle M) (s : Side) : closure half ⊆ Pk M s ∪ Pk M s.opp := by
  refine closure_minimal (fun p hp => ?_) (isClosed_closure.union isClosed_closure)
  by_cases h : p ∈ M.trace
  · exact Or.inl (trace_pk hM s h)
  · obtain ⟨σ, hσ⟩ := N13_3Fin.mid_cover hM hp h
    rw [(N12_1Fin.middle_side hM σ).image] at hσ
    rcases N12_1Fin.side_cases s σ with rfl | rfl
    · exact Or.inl (subset_closure hσ)
    · exact Or.inr (subset_closure hσ)

/-- The wall of a side misses the closed pocket of the other side. -/
theorem ray_not_pk {M : Curve} (hM : Middle M) (s : Side) {q : Sph} (hq : q ∈ s.physicalRay) : q ∉ Pk M s.opp := by
  intro hc
  have hS := N9_3Fin.middle_side1 hM s
  rcases N9_3Fin.S1.closure_cases hS hc with h | h | h
  · obtain ⟨z, hz, e⟩ := h
    obtain ⟨x, -, rfl⟩ := hq
    exact N7_3Fin.realPt_not_half x ⟨z, (hS.dom_sub hz).1, e⟩
  · exact N9_3Fin.disj_rays s hq h
  · exact N9_3Fin.ray_not_middle hM s hq h

theorem ends_mem {C : Curve} (hC : halfChord C) : pt 0 ∈ C.trace ∧ pole ∈ C.trace :=
  ⟨hC.1 ▸ N7_3Fin.start_mem C, hC.2.1 ▸ N7_3Fin.finish_mem C⟩

theorem wall_pk {M : Curve} (hM : Middle M) (s : Side) : closure s.physicalRay ⊆ Pk M s := fun q hq => by
  rw [closure_ray] at hq
  rcases hq with rfl | rfl | h
  · exact trace_pk hM s (ends_mem hM.1).1
  · exact trace_pk hM s (ends_mem hM.1).2
  · exact (pk_cover hM s (N5_2Fin.ray_closure_half s (subset_closure h))).resolve_right (ray_not_pk hM s h)

theorem gp_shield {M : Curve} {Z : Shields} (h : (M, Z) ∈ GP) (s : Side) : Shield s M (s.select Z.1 Z.2) := by
  cases s; exacts [h.1.2, h.2.2]

/-- **A connected set from one closed pocket to the other meets the path.** -/
theorem sep_pk {M : Curve} (hM : Middle M) (s : Side) {F : Set Sph} (hF : IsPreconnected F) (hFh : F ⊆ closure half)
    {p q : Sph} (hp : p ∈ F) (hq : q ∈ F) (hps : p ∈ Pk M s) (hqs : q ∈ Pk M s.opp) : (F ∩ M.trace).Nonempty := by
  obtain ⟨x, hx, h1, h2⟩ := isPreconnected_closed_iff.1 hF _ _ isClosed_closure isClosed_closure
    (hFh.trans (pk_cover hM s)) ⟨p, hp, hps⟩ ⟨q, hq, hqs⟩
  exact ⟨x, hx, N9_3Fin.pockets_meet hM s h1 h2⟩

end SpF

open SpF

theorem sep_shields {M : Curve} {Z : Shields} (h : (M, Z) ∈ GP) {F : Set Sph} (hF : IsPreconnected F)
    (hFh : F ⊆ closure half) {p q : Sph} (hp : p ∈ F) (hq : q ∈ F) (hpl : p ∈ Z.1.trace) (hqr : q ∈ Z.2.trace) :
    (F ∩ M.trace).Nonempty :=
  sep_pk h.1.1 .left hF hFh hp hq (h.1.2.sub hpl) (h.2.2.sub hqr)

theorem sep_far {M : Curve} {Z : Shields} (h : (M, Z) ∈ GP) (s : Side) {F : Set Sph} (hF : IsPreconnected F)
    (hFh : F ⊆ closure half) {p q : Sph} (hp : p ∈ F) (hq : q ∈ F) (hps : p ∈ (s.select Z.1 Z.2).trace)
    (hqw : q ∈ closure s.opp.physicalRay) : (F ∩ M.trace).Nonempty :=
  sep_pk h.1.1 s hF hFh hp hq ((gp_shield h s).sub hps) (wall_pk h.1.1 s.opp hqw)

theorem sep_wall {M : Curve} {Z : Shields} (h : (M, Z) ∈ GP) (s : Side) {F : Set Sph} (hF : IsPreconnected F)
    (hFh : F ⊆ closure half) {p q : Sph} (hp : p ∈ F) (hq : q ∈ F) (hpM : p ∈ M.trace)
    (hqw : q ∈ closure s.physicalRay) : (F ∩ (s.select Z.1 Z.2).trace).Nonempty := by
  have hM : Middle M := h.1.1
  obtain ⟨f, hf⟩ := N13_3Fin.gp_btw h
  have hs := gp_shield h s
  have ho := gp_shield h s.opp
  have hMf : M.openTrace ⊆ f '' half := N9_4Fin.mid_sub hM h.1.2 h.2.2 hf
  have hfo : IsOpen (f '' half) := hf.emb.cht.isOpen_image
  have hfc : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hf.emb.cont).isClosed
  have hrim : ∀ x ∈ f '' closure half, x ∈ f '' half ∨ x ∈ (s.select Z.1 Z.2).trace ∨ x ∈ (s.opp.select Z.1 Z.2).trace := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyh : y ∈ half
    · exact Or.inl ⟨y, hyh, rfl⟩
    · have h1 := (hf.rim h.1.2.chord h.2.2.chord).subset ⟨y, ⟨hy, hyh⟩, rfl⟩
      cases s
      · exact Or.inr h1
      · exact Or.inr h1.symm
  by_contra hn
  have hC : ∀ x ∈ F, x ∉ (s.select Z.1 Z.2).trace := fun x hx hc => hn ⟨x, hx, hc⟩
  have hmid : ∀ x ∈ F, x ∈ M.trace → x ∈ f '' half := fun x hx hm => by
    rcases N9_3Fin.trace_split M hm with h1 | h1 | h1
    · exact hMf h1
    · exact absurd (by rw [h1, hM.1.1]; exact (ends_mem hs.chord).1) (hC x hx)
    · exact absurd (by rw [h1, hM.1.2.1]; exact (ends_mem hs.chord).2) (hC x hx)
  -- the part `A` is closed, and off the shield it is the open part `O`
  set A : Set Sph := Pk M s.opp ∪ f '' closure half with hA
  set O : Set Sph := f '' half ∪ (Pk M s)ᶜ with hO
  have hAc : IsClosed A := isClosed_closure.union hfc
  have hOo : IsOpen O := hfo.union isClosed_closure.isOpen_compl
  have hAO : ∀ x ∈ F, x ∈ A → x ∈ O := fun x hx hxA => by
    have hP : x ∈ Pk M s.opp → x ∈ O := fun h1 => by
      by_cases h2 : x ∈ Pk M s
      · exact Or.inl (hmid x hx (N9_3Fin.pockets_meet hM s h2 h1))
      · exact Or.inr h2
    rcases hxA with h1 | h1
    · exact hP h1
    · rcases hrim x h1 with h2 | h2 | h2
      · exact Or.inl h2
      · exact absurd h2 (hC x hx)
      · exact hP (ho.sub h2)
  have hOA : ∀ x ∈ F, x ∈ O → x ∈ A := fun x hx hxO => by
    rcases hxO with h1 | h1
    · exact Or.inr (image_mono subset_closure h1)
    · exact Or.inl ((pk_cover hM s (hFh hx)).resolve_left h1)
  have hqA : q ∉ A := by
    have hqr : q ∈ s.physicalRay := by
      rw [closure_ray] at hqw
      rcases hqw with h1 | h1 | h1
      · exact absurd (by rw [h1]; exact (ends_mem hs.chord).1) (hC q hq)
      · exact absurd (by rw [h1]; exact (ends_mem hs.chord).2) (hC q hq)
      · exact h1
    have hqP := ray_not_pk hM s hqr
    rintro (h1 | h1)
    · exact hqP h1
    · rcases hrim q h1 with ⟨y, hy, e⟩ | h2 | h2
      · obtain ⟨x, -, rfl⟩ := hqr
        exact N7_3Fin.realPt_not_half x (e ▸ hf.emb.up hy)
      · exact hC q hq h2
      · exact hqP (ho.sub h2)
  obtain ⟨x, hx, h1, h2⟩ := hF O Aᶜ hOo hAc.isOpen_compl
    (fun x hx => (em (x ∈ A)).imp (hAO x hx) id) ⟨p, hp, Or.inl (hmid p hp hpM)⟩ ⟨q, hq, hqA⟩
  exact h2 (hOA x hx h1)

end IGBlueprint.Lib.N10_9Fin
