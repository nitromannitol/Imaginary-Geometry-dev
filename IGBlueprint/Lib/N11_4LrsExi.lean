import IGBlueprint.Lib.N11_4LrsCel

/-!
# Node 11.4, the room clause for the labels: what one label has

`Exits e L A P`: both faces of the box of the label `A` are joined to the levels beyond `35L` of the other end, in the half plane, off the levels beyond `7L`,
off the closed patches of the broad tube and off the central arcs `P`.  The label of a thin cell has it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4La
open IGBlueprint.Lib.N11_4Fam (Cell)
open IGBlueprint.Lib.N11_4Md (box boxPatch box_cont box_F turn_cont turn_turn tubeOf turn_half low_mono)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The points of a family of arcs. -/
def spread (P : Set Curve) : Set Sph := ⋃ x ∈ P, x.trace

/-- Both faces of the box have a way to the far levels, off the tube and the arcs of the label. -/
def Exits (e : End) (L : ℝ) (A : ArcLabel) (P : Set Curve) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ Q : Set Sph, IsPreconnected Q ∧ Q ⊆ half ∧ A.B.F (door σ) ∈ Q ∧ (∃ f ∈ Q, high (35 * L) (e.turn f)) ∧
    (∀ q ∈ Q, high (-(7 * L)) (e.turn q)) ∧ (∀ k < A.broad.n, Disjoint Q (closure (A.broad.patch k))) ∧ Disjoint Q (closure (spread P))

variable {e : End} {L r n1 n2 r' : ℝ} {μ c0 : Curve} {Λ : Set Curve}

/-- A point of an arc of the piece is near the model chord. -/
theorem piece_near (C : Cell e L r n1 n2 μ) {q : Sph} (hq : q ∈ spread (piece C Λ c0 r')) :
    ∃ m ∈ μ.trace, sdist (e.turn q) m < 3 / 4 * C.η := by
  obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 hq
  obtain ⟨y, ⟨⟨m, hm, a, -, b, -, -, rfl⟩, -⟩, rfl⟩ := hx.1
  rw [N11_4Ce.turn_image] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [turn_turn]
  have hd : dist m μ < 3 / 4 * C.η := (mem_closedBall.1 hm.2).trans_lt (by linarith [C.η0])
  exact N11_4Th.near_of_dist hd p (N46_1.part_trace_subset m a b hp)

theorem exits_of_thin (C : Cell e L r n1 n2 μ) (hT : Thin C) (hL : 0 < L) (hn : 8 ≤ n1) :
    Exits e L (cellLabel L C (piece C Λ c0 r')) (piece C Λ c0 r') := by
  intro σ hσ
  obtain ⟨r₁, h1, h2, ways⟩ := hT
  obtain ⟨Q, hQ, hd⟩ := ways σ hσ
  obtain ⟨-, tn, t0, tl, -⟩ := tube_of_cell C hL (by linarith : 1 ≤ n1) C.MK
  refine ⟨e.turn '' Q, hQ.conn.image _ (N11_4Md.turn_cont e).continuousOn, ?_, ⟨_, hQ.start, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hQ.half hq
    exact turn_half e hz
  · obtain ⟨f, hf, hh⟩ := hQ.far
    exact ⟨_, ⟨f, hf, rfl⟩, by rwa [turn_turn]⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [turn_turn]
    exact hQ.deep q hq
  · intro k hk
    change k < (broad C).n at hk
    rw [show (broad C).n = C.M + 2 from tn] at hk
    change Disjoint _ (closure ((broad C).patch k))
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [show (broad C).patch 0 = (box e C.H).F '' boxPatch from t0]
      have hsub : closure ((box e C.H).F '' boxPatch) ⊆ (box e C.H).F '' patchRect := by
        refine closure_minimal (image_mono ?_) (rect_closed.image (box_cont e C.H)).isClosed
        rintro z ⟨⟨a, b⟩, c⟩
        have c' := abs_lt.1 c
        exact ⟨⟨a.le, b.le⟩, c'.1.le, c'.2.le⟩
      refine Disjoint.mono_right hsub ?_
      rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ ⟨z, hz, e1⟩
      rw [box_F] at e1
      exact disjoint_left.1 hQ.patch hq ⟨z, hz, N11_4Md.turn_inj e e1⟩
    rcases (by omega : k ≤ C.M ∨ k = C.M + 1) with hkM | rfl
    · rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hk'
      have h3 := N11_4Ce.closure_disc (closure_mono (patch_mid C hk0.ne' hkM) hk')
      rw [N11_4Md.sdist_turn, CurveBorel.sdist_comm] at h3
      exact absurd (hd q hq _ ⟨_, C.pI _ ((Nat.sub_le _ _).trans (hkM.trans C.MK)), rfl⟩) (not_le.2 (h3.trans_lt h1))
    · have h3 : (broad C).patch (C.M + 1) = e.near (n1 * L) := by
        have h4 := tl
        rw [show (tubeOf e C.H μ C.p C.ρ L n1 C.M).n = C.M + 2 from tn] at h4
        exact h4
      rw [h3, disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hk'
      have h5 := closure_near e (show 7 * L < n1 * L by nlinarith) hk'
      rw [N11_4Md.mem_near, turn_turn] at h5
      exact high_low le_rfl (hQ.deep q hq) h5
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hk
    have hη := C.η0
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hk (N11_4D.disc (e.turn q) (C.η / 4)) (N11_4D.disc_open _ _)
      (by change sdist _ _ < _; rw [CurveBorel.sdist_self]; linarith)
    obtain ⟨m, hm, hzm⟩ := piece_near C hz2
    have h3 : sdist q (e.turn z) < C.η / 4 := by
      have h4 : sdist (e.turn q) z < C.η / 4 := hz1
      rwa [← N11_4Md.sdist_turn e (e.turn q) z, turn_turn] at h4
    have h5 := CurveBorel.sdist_triangle q (e.turn z) m
    have h6 := hd q hq m hm
    linarith

end IGBlueprint.Lib.N11_4Lrs
