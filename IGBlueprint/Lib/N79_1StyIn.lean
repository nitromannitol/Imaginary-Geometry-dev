import IGBlueprint.Lib.N79_1StyLoc
import IGBlueprint.Lib.N79_1StyFre
import IGBlueprint.Lib.N79_1TrwSml
import IGBlueprint.Lib.N79_1FedStyIn

/-!
# Second line of node 79.1: `StayInAt s` from the rays of the disk field

`stayInAt_of`: the proof of `N79_1Fed.stayInStep_of` for the lines of the angle `pathAngle p s`. `stayInAt_of_disk`: from `DiskFollowAt s`, by `N79_1Trw.follows_smallS`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Trw
open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD rot_simple)
open IGBlueprint.Lib.N79_1Pos (ApartRays subarc_eq)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn line_geom edgeLine_rot)
open IGBlueprint.Lib.N79_1Cov (line_facts)

attribute [-instance] curveTopology

variable {s : Bool} {p : PairParameters} {I : AnnularCut} {c ε y : ℝ}

/-- **Part: the path runs along rays in the collar**, near each interior time in the open strip. -/
def InnerAt (s : Bool) : Prop := InRefsAt s fun p I x h A => ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
  ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2 * (ε : ℝ) < π ∧ z ∈ ball c (δ : ℝ) ∧
    closedBall c (ε : ℝ) ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
    (A.part a b).subarc (I.localRay p s (win (ball c (δ : ℝ))) (win (ball c (η : ℝ))) (win (ball c (ε : ℝ))) z h)

/-- The line does not end in the open half disc. -/
def NoEndS (s : Bool) (p : PairParameters) (I : AnnularCut) (c ε y : ℝ) (K : Fld (halfDisc c ε)) : Prop :=
  ∀ v ∈ stripHalf c ε, ((lineIn p I s c ε y K).map rot).run 1 ≠ pt v

theorem ae_noEndS (hp : p.good) (hy : |y - c| < ε) (hW : (edgeWord p I s c ε y).ready) :
    ∀ᵐ g ∂(I.edgeSteps p c ε).law, NoEndS s p I c ε y (restrictField (halfDisc c ε) g) := by
  have hb := (edgeSteps_spec p I c ε).1
  obtain ⟨_, _, _, h1⟩ := line_facts hp.1 hb hW
  filter_upwards [h1, line_geom hp.1 hb hW, (lineIn_spec hp hy hW).2, ae_lineIn hp hy hW] with g g1 g2 g3 g4 v hv e
  obtain ⟨-, -, -, g5, -⟩ := g1
  rw [rot_last g4.simple] at e
  have e1 : (lineIn p I s c ε y (restrictField (halfDisc c ε) g)).run 1 = pt (Complex.I * v) :=
    N79_1Edge.injective_rot (by rw [e, N79_1Edge.rot_pt, turn_back])
  have hv0 : 0 < v.re := hv.1
  have hm : pt (Complex.I * v) ∈ halfD c ε := by
    refine ⟨_, ⟨by simpa using hv0.le, ?_⟩, rfl⟩
    rw [show Complex.I * v + c = Complex.I * (v - c * Complex.I) by rw [mul_sub, mul_left_comm, Complex.I_mul_I]; ring,
      norm_mul, Complex.norm_I, one_mul]
    exact hv.2
  rw [g3] at e1
  set L := (I.edgeSteps p c ε).line p.q (-y) (pathAngle p s) g with hL
  have h3 := exit_end g2.2.2 (e1 ▸ hm)
  have h4 : (L.through (halfD c ε)ᶜ).run 1 = L.run 1 :=
    (N1_1.part_run L (N37_3.firstTime_mem L (halfD c ε)ᶜ) (s := 1) ⟨zero_le_one, le_rfl⟩).trans (by rw [h3, mul_one])
  have h5 := h4.symm.trans e1
  rcases g5 with h2 | ⟨Y, h2, -⟩
  · exact absurd (h2.symm.trans h5) (OnePoint.infty_ne_coe _)
  · have h7 : (Y : ℂ) = Complex.I * v := OnePoint.coe_injective (h2.symm.trans h5)
    have h8 := congrArg Complex.im h7
    simp at h8
    linarith

/-- **In the open strip the path stays on the line**, from the rays of the path. -/
theorem stayInAt_of (s : Bool) (hJ : InnerAt s) : StayInAt s := by
  intro p I hp hI hs ht x hx L hL
  have hmid : mid I x ∈ Ioo 0 I.modulus := by unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨z, hz⟩ := N43_1Fin.exists_dense rightW ⟨1, by rw [points_right]; show (0:ℝ) < (1:ℂ).re; simp⟩
  -- the line of the edge
  have h1 : ∀ᵐ w ∂L (refWordAt p I s), ∀ c ε y : ℚ, OkAt s p I (mid I x) c ε y →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        InHalf c ε y (lineIn p I s c ε y (I.edgeField p h c ε)) ∧ LineLocS s p I c ε y z (I.edgeField p h c ε) ∧ NoEndS s p I c ε y (I.edgeField p h c ε) := by
    simp only [ae_all_iff]
    intro c ε y hO
    have hW : (edgeWord p I s c ε y).ready := hO.ready
    refine edge_transferS hp hI hs ht hx hL s hO.pos hO.small hO.lt
      (P := fun k => InHalf c ε y (lineIn p I s c ε y k) ∧ LineLocS s p I c ε y z k ∧ NoEndS s p I c ε y k) ?_
    filter_upwards [ae_lineIn hp hO.near hW, ae_lineLocS hp hO.near hW hz, ae_noEndS hp hO.near hW] with g g1 g2 g3
    exact ⟨g1, g2, g3⟩
  -- two rays do not branch
  have h2 : ∀ᵐ w ∂L (refWordAt p I s), ∀ (i : ℕ) (u v a b u' v' : ℚ) (δ η ε δ' η' ε' : ℚ),
      let c : ℂ := (u:ℂ) + (v:ℂ) * Complex.I
      let z' : ℂ := (a:ℂ) + (b:ℂ) * Complex.I
      let c' : ℂ := (u':ℂ) + (v':ℂ) * Complex.I
      z' ∈ ball c (δ:ℝ) → (δ:ℝ) < η → (η:ℝ) < ε → 2 * (ε:ℝ) < π → ball c (ε:ℝ) ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} →
      z i ∈ ball c' (δ':ℝ) → (δ':ℝ) < η' → (η':ℝ) < ε' → 2 * (ε':ℝ) < π → ball c' (ε':ℝ) ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 →
        ApartRays (I.localRay p s (win (ball c (δ:ℝ))) (win (ball c (η:ℝ))) (win (ball c (ε:ℝ))) z' h)
          (I.localRay p s (win (ball c' (δ':ℝ))) (win (ball c' (η':ℝ))) (win (ball c' (ε':ℝ))) (z i) h) := by
    simp only [ae_all_iff]
    intro i u v a b u' v' δ η ε δ' η' ε' b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    have := ae_apartS s hp hI hs ht hmid b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    exact ae_disk hp hI hs ht hL s this
  filter_upwards [hJ p I hp hI hs ht x hx L hL, h1, h2] with w h3 h1 h2 A hA h hh c ε y hO a t ha hat ht1 hK hd hsub
  obtain ⟨k1, k2, k3⟩ := h1 c ε y hO h hh
  have hE := edgeLine_rot k1
  have hEs : (I.edgeLine p s c ε y h).Simple := by rw [hE]; exact rot_simple k1.simple
  obtain ⟨v, hv, hvt⟩ := hd
  have hv0 : 0 < v.re := by
    obtain ⟨v', hv', e⟩ := hK
    rw [← OnePoint.coe_injective (e.trans hvt.symm)]; exact hv'.1
  have hvD : v ∈ stripHalf c ε := ⟨hv0, by rw [← mem_ball_iff_norm]; exact hv⟩
  -- the time on the line
  obtain ⟨p₁, q, hp₁, hpq, hq, e⟩ := subarc_eq hA.1 ha.le hat ht1.le hsub
  have hqt : (I.edgeLine p s c ε y h).run q = A.run t := by
    have h4 := congrArg Curve.finish e
    rwa [N31_6.finish_part, N31_6.finish_part] at h4
  have hq1 : q ≠ 1 := by
    rintro rfl
    rw [hE, ← hvt] at hqt
    exact k3 v hvD hqt
  have hτ : q ∈ Ioo (0:ℝ) 1 := ⟨hp₁.trans_lt hpq, lt_of_le_of_ne hq hq1⟩
  obtain ⟨i, c₁, δ, η, ε₁, a₂, b₂, ⟨u', v', rfl⟩, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := k2 q hτ v hv0 (by rw [← hE, hqt, hvt])
  have hb1 : ball ((u':ℂ) + (v':ℂ) * Complex.I) (η:ℝ) ⊆ stripHalf c ε := ((ball_subset_ball d4.le).trans ball_subset_closedBall).trans d6
  rw [rayInS_edge hI (by exact_mod_cast hO.pos) hO.small hb1, ← hE] at d11
  obtain ⟨c₂, z₂, δ₂, η₂, ε₂, a₁, b₁, ⟨u, v₁, rfl⟩, ⟨a₃, b₃, rfl⟩, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ :=
    h3 A hA h hh t ⟨ha.trans hat, ht1⟩ hK
  exact stay_of hA.1 hEs ha.le hat ht1 hsub hτ hqt g9 g10 d8 d9 g12 d11
    (h2 i u v₁ a₃ b₃ u' v' δ₂ η₂ ε₂ δ η ε₁ g6 (by exact_mod_cast g3) (by exact_mod_cast g4) g5 (ball_subset_closedBall.trans g7) d2 d3 d4 d5
      ((ball_subset_closedBall.trans d6).trans (half_collar hO.lt.le)) h hh)

/-- The rays along the line in the collar, from the rays of the disk field. -/
theorem innerAt_of (s : Bool) (hD : DiskFollowAt s) : InnerAt s := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [follows_smallS s hD p I hp hI hs ht x hx L hL] with y hy A hA h hh t htt hK
  obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ := hy A hA h hh t htt hK univ isOpen_univ (by
    obtain ⟨v, -, e⟩ := hK; exact ⟨v, mem_univ _, e⟩)
  exact ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **`StayInAt s` from `DiskFollowAt s`.** -/
theorem stayInAt_of_disk (s : Bool) (hD : DiskFollowAt s) : StayInAt s := stayInAt_of s (innerAt_of s hD)

end IGBlueprint.Lib.N79_1Sty
