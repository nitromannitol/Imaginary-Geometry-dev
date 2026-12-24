import IGBlueprint.Lib.N79_1CloPts
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N77_3FinPull

/-!
# `ContactStep` of node 79.1: pieces of a simple curve under a chart

`map_part`: the clock of the image of a simple curve; the image of a piece is a piece of the image. `chase`: a curve `K` runs near a time along
`N`; if the image of `N` runs near this point along one of the curves `L i`, then so does the image of `K`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Pos (time_in subarc_eq)

theorem eq_of_trace {A B : Curve} (hA : A.Simple) (hB : B.Simple) (ht : A.trace = B.trace) (h0 : A.run 0 = B.run 0) : A = B := by
  have h := N79_1Nest.part_eq_part hA hB (s := 1) (t := 1) ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ ht h0
  rwa [N79_1Nest.part_one, N79_1Nest.part_one] at h

theorem map_part {c : Curve} (hc : c.Simple) {F : SphereMap} (hF : ContinuousOn F c.trace) (hi : InjOn F c.trace) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ φ 1 = 1 ∧ StrictMonoOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, φ s = t) ∧ (∀ s ∈ Icc (0:ℝ) 1, (c.map F).run (φ s) = F (c.run s)) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (c.part a b).map F = (c.map F).part (φ a) (φ b) := by
  have hK := N19_2.isCompact_trace c
  have hr := N1_2.continuousOn_run c
  obtain ⟨φ, h1, h2, h3, h4, h5, h7, h6⟩ := N11_1FinFin.clock_exists (F := F ∘ c.run) (hF.comp hr (mapsTo_image _ _))
  rw [← N77_3Fin.Sup.map_run hF] at h6
  have hs := (N27_4.map_simple_trace hK subset_rfl hF hi hc).1
  have hm : StrictMonoOn φ (Icc 0 1) := fun x hx y hy hxy => (h1 hx hy hxy.le).lt_of_ne fun e => by
    have h8 := h6 x hx
    rw [e, h6 y hy] at h8
    exact hxy.ne' (hc hy hx (hi ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ h8))
  refine ⟨φ, h4, h5, hm, h3, h7, h6, fun a b ha hab hb => ?_⟩
  have ma : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have mb : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  have hφ := hm ma mb hab
  have hp := N4_5B.simple_part hc ha hab hb
  have ht := N15_1.trace_part c ha hab.le hb
  have hsub : (c.part a b).trace ⊆ c.trace := by rw [ht]; exact image_mono (Icc_subset_Icc ha hb)
  obtain ⟨k1, k2⟩ := N27_4.map_simple_trace (N19_2.isCompact_trace _) subset_rfl (hF.mono hsub) (hi.mono hsub) hp
  refine eq_of_trace k1 (N4_5B.simple_part hs (h3 ma).1 hφ (h3 mb).2) ?_ ?_
  · rw [k2, ht, N15_1.trace_part _ (h3 ma).1 hφ.le (h3 mb).2]
    ext x
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have ms : s ∈ Icc (0:ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
      exact ⟨φ s, ⟨h1 ma ms hs.1, h1 ms mb hs.2⟩, h6 s ms⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, ms, rfl⟩ := h7 t ⟨(h3 ma).1.trans ht.1, ht.2.trans (h3 mb).2⟩
      exact ⟨_, ⟨s, ⟨(hm.le_iff_le ma ms).1 ht.1, (hm.le_iff_le ms mb).1 ht.2⟩, rfl⟩, (h6 s ms).symm⟩
  · have e1 := N6_4.map_simple_ends (N19_2.isCompact_trace _) subset_rfl (hF.mono hsub) (hi.mono hsub) hp
    have e2 : ((c.part a b).map F).run 0 = F ((c.part a b).run 0) := e1.2.1
    have e3 : (c.part a b).run 0 = c.run a := N1_1J.part_start c a b
    have e4 : ((c.map F).part (φ a) (φ b)).run 0 = (c.map F).run (φ a) := N1_1J.part_start _ _ _
    rw [e2, e3, e4, h6 a ma]; rfl

theorem chase {ι : Type} {Q : ι → Prop} {L : ι → Curve} {K N : Curve} {F : SphereMap} (hK : K.Simple) (hN : N.Simple) (hF : ContinuousOn F N.trace) (hi : InjOn F N.trace)
    {a τ a' : ℝ} (ha : 0 ≤ a) (h1 : a < τ) (h2 : τ < a') (ha' : a' ≤ 1) (h : (K.part a a').subarc N)
    (hL : ∀ σ ∈ Ioo (0:ℝ) 1, (N.map F).run σ = F (K.run τ) → ∃ i, Q i ∧ ∃ u v : ℝ, 0 ≤ u ∧ u < σ ∧ σ < v ∧ v ≤ 1 ∧
      ((N.map F).part u v).subarc (L i)) :
    ∃ i, Q i ∧ ∃ u v : ℝ, 0 ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ 1 ∧ ((K.part u v).map F).subarc (L i) ∧ ∀ s ∈ Icc u v, K.run s ∈ N.trace := by
  obtain ⟨φ, p0, p1, pm, pt, ps, pr, pp⟩ := map_part hN hF hi
  obtain ⟨σ, hσ, hrun, hback⟩ := time_in hK hN ha h1 h2 ha' h
  have mσ : σ ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hσ
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨i, hi', u, v, u0, u1, v1, v2, hs⟩ := hL (φ σ) ⟨p0 ▸ pm m0 mσ hσ.1, p1 ▸ pm mσ m1 hσ.2⟩ (by rw [pr σ mσ, hrun])
  obtain ⟨x, mx, rfl⟩ := ps u ⟨u0, u1.le.trans (v1.le.trans v2)⟩
  obtain ⟨y, my, rfl⟩ := ps v ⟨u0.trans (u1.trans v1).le, v2⟩
  have hx := (pm.lt_iff_lt mx mσ).1 u1
  have hy := (pm.lt_iff_lt mσ my).1 v1
  obtain ⟨c, d, c0, c1, d1, d2, hcd⟩ := hback x y mx.1 hx hy my.2
  have hcd' := c1.trans d1
  obtain ⟨P, Q, hP, hPQ, hQ, e⟩ := subarc_eq hK c0 hcd' d2 hcd
  have hxy := hx.trans hy
  have hsub : (N.part x y).trace ⊆ N.trace := by
    rw [N15_1.trace_part N mx.1 hxy.le my.2]; exact image_mono (Icc_subset_Icc mx.1 my.2)
  have hNs := N4_5B.simple_part hN mx.1 hxy my.2
  obtain ⟨ψ, -, -, qm, qt, -, -, qp⟩ := map_part hNs (hF.mono hsub) (hi.mono hsub)
  have mP : P ∈ Icc (0:ℝ) 1 := ⟨hP, hPQ.le.trans hQ⟩
  have mQ : Q ∈ Icc (0:ℝ) 1 := ⟨hP.trans hPQ.le, hQ⟩
  refine ⟨i, hi', c, d, c0, c1, d1, d2, N63_1Fin.subarc_trans ⟨ψ P, qt mP, ψ Q, ⟨(qm mP mQ hPQ).le, (qt mQ).2⟩, ?_⟩ (pp x y mx.1 hxy my.2 ▸ hs), fun s hs' => ?_⟩
  · rw [← e, qp P Q hP hPQ hQ]
  · have h3 : K.run s ∈ (K.part c d).trace := by rw [N15_1.trace_part K c0 hcd'.le d2]; exact ⟨s, hs', rfl⟩
    rw [← e, N15_1.trace_part _ hP hPQ.le hQ] at h3
    exact hsub ((image_mono (Icc_subset_Icc hP hQ)) h3)

end IGBlueprint.Lib.N79_1FedCon
