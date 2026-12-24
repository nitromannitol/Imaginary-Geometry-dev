import IGBlueprint.Lib.N11_4LrwSli
import IGBlueprint.Lib.N11_4LrsExi

/-!
# Node 11.4, the short curve at a label: what one label has

`Faces e L A P free`: for one sign `τ` the face `τ s.sign` of the box of the label `A` is joined to the wall `s`, for both `s`, in the half plane, between the
levels `-4.2 L` and `7.2 L` (seen from the end), off the closed patches of the broad tube and off the central arcs `P`; if `free`, also to a point of the wall at a level
above `L/2`.  The label of a slim cell has it (`faces_of_slim`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4La
open IGBlueprint.Lib.N11_4Fam (Cell)
open IGBlueprint.Lib.N11_4Md (box boxPatch box_cont box_F turn_cont turn_turn tubeOf turn_half low_mono)
open IGBlueprint.Lib.N11_4Lrs (door patchRect rect_closed spread piece_near pt_half)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- A path from the face `σ` of the box of the label to the wall `s`, off the label. -/
structure Out (e : End) (L : ℝ) (A : ArcLabel) (P : Set Curve) (σ : ℝ) (s : Side) (g : ℝ → Sph) : Prop where
  cont : ContinuousOn g (Icc 0 1)
  start : g 0 = A.B.F (door σ)
  half : ∀ u ∈ Ico (0 : ℝ) 1, g u ∈ half
  wall : g 1 ∈ s.physicalRay
  up : ∀ u ∈ Icc (0 : ℝ) 1, high (-(21 / 5 * L)) (e.turn (g u))
  down : ∀ u ∈ Icc (0 : ℝ) 1, low (36 / 5 * L) (e.turn (g u))
  patch : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k < A.broad.n, g u ∉ closure (A.broad.patch k)
  arcs : ∀ u ∈ Icc (0 : ℝ) 1, g u ∉ closure (spread P)

/-- The faces of the box have ways to the walls, off the label. -/
def Faces (e : End) (L : ℝ) (A : ArcLabel) (P : Set Curve) (free : Prop) : Prop :=
  ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side, (∃ g, Out e L A P (τ * s.sign) s g) ∧
    (free → ∃ g, Out e L A P (τ * s.sign) s g ∧ high (L / 2) (e.turn (g 1)))

/-- The wall which the turn makes of the wall `s`. -/
def seen (e : End) (s : Side) : Side := match e with
  | .bottom => s
  | .top => s.opp

theorem turn_ray (e : End) (s : Side) {q : Sph} (h : q ∈ s.physicalRay) : e.turn q ∈ (seen e s).physicalRay := by
  cases e
  · exact h
  · obtain ⟨x, hx, rfl⟩ := h
    have hx' : 0 < s.sign * x := hx
    have x0 : x ≠ 0 := fun e => by rw [e, mul_zero] at hx'; exact lt_irrefl _ hx'
    refine ⟨-x⁻¹, ?_, ?_⟩
    · have h1 : 0 < s.sign * x * (x⁻¹ * x⁻¹) := mul_pos hx' (mul_self_pos.2 (inv_ne_zero x0))
      have h2 : s.opp.sign * -x⁻¹ = s.sign * x * (x⁻¹ * x⁻¹) := by
        have h3 : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
        rw [h3]; field_simp
      change 0 < s.opp.sign * -x⁻¹
      rw [h2]; exact h1
    · have h1 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 x0
      have h2 : End.top.turn (realPt x) = pt (-(x : ℂ)⁻¹) := N11_4F.exchange_pt h1
      rw [h2]
      change pt ((-x⁻¹ : ℝ) : ℂ) = _
      push_cast; rfl

theorem seen_seen (e : End) (s : Side) : seen e (seen e s) = s := by cases e <;> cases s <;> rfl

/-- The sign of the turn. -/
def flip (e : End) : ℝ := match e with
  | .bottom => 1
  | .top => -1

theorem flip_seen (e : End) (s : Side) : (seen e s).sign = flip e * s.sign := by
  cases e <;> cases s <;> simp [seen, flip, Side.sign, Side.opp]

variable {e : End} {L r n1 n2 r' : ℝ} {μ c0 : Curve} {Λ : Set Curve}

theorem out_of_way (C : Cell e L r n1 n2 μ) (hL : 0 < L) (hn : 8 ≤ n1) {r₁ σ y : ℝ} (h1 : C.ρ < r₁) (h2 : C.η ≤ r₁) {s : Side} {p : ℝ → Sph}
    (hp : ToWall μ C.H (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) σ (seen e s) y p)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ m ∈ μ.trace, r₁ ≤ sdist (p u) m) :
    Out e L (cellLabel L C (piece C Λ c0 r')) (piece C Λ c0 r') σ s fun u => e.turn (p u) := by
  obtain ⟨-, tn, t0, tl, -⟩ := tube_of_cell C hL (by linarith : 1 ≤ n1) C.MK
  have lev : ∀ u ∈ Icc (0 : ℝ) 1, high (-(21 / 5 * L)) (p u) ∧ low (36 / 5 * L) (p u) := fun u hu => by
    obtain ⟨z, hz, e1⟩ := hp.ring u hu
    rw [← e1]
    exact ⟨high_pt.2 hz.1, low_pt.2 hz.2.1⟩
  refine ⟨(N11_4Md.turn_cont e).comp_continuousOn hp.cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp.start]; rfl
  · intro u hu
    obtain ⟨z, hz, e1⟩ := hp.half u hu
    rw [← e1]; exact turn_half e hz
  · have h3 : p 1 ∈ (seen e s).physicalRay := by
      rw [hp.fin]
      refine ⟨_, ?_, rfl⟩
      change 0 < (seen e s).sign * ((seen e s).sign * y)
      rw [← mul_assoc]; exact mul_pos (by rw [sgn_sq]; exact one_pos) hp.pos
    have h4 := turn_ray e _ h3
    rwa [seen_seen] at h4
  · intro u hu; rw [turn_turn]; exact (lev u hu).1
  · intro u hu; rw [turn_turn]; exact (lev u hu).2
  · intro u hu k hk
    change k < (broad C).n at hk
    rw [show (broad C).n = C.M + 2 from tn] at hk
    change e.turn (p u) ∉ closure ((broad C).patch k)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [show (broad C).patch 0 = (box e C.H).F '' boxPatch from t0]
      have hsub : closure ((box e C.H).F '' boxPatch) ⊆ (box e C.H).F '' patchRect := by
        refine closure_minimal (image_mono ?_) (rect_closed.image (box_cont e C.H)).isClosed
        rintro z ⟨⟨a, b⟩, c⟩
        have c' := abs_lt.1 c
        exact ⟨⟨a.le, b.le⟩, c'.1.le, c'.2.le⟩
      intro h
      obtain ⟨z, hz, e1⟩ := hsub h
      rw [box_F] at e1
      exact hp.patch u hu ⟨z, hz, N11_4Md.turn_inj e e1⟩
    rcases (by omega : k ≤ C.M ∨ k = C.M + 1) with hkM | rfl
    · intro hk'
      have h3 := N11_4Ce.closure_disc (closure_mono (patch_mid C hk0.ne' hkM) hk')
      rw [N11_4Md.sdist_turn, CurveBorel.sdist_comm] at h3
      exact absurd (hd u hu _ ⟨_, C.pI _ ((Nat.sub_le _ _).trans (hkM.trans C.MK)), rfl⟩) (not_le.2 (h3.trans_lt h1))
    · have h3 : (broad C).patch (C.M + 1) = e.near (n1 * L) := by
        have h4 := tl
        rw [show (tubeOf e C.H μ C.p C.ρ L n1 C.M).n = C.M + 2 from tn] at h4
        exact h4
      rw [h3]
      intro hk'
      have h5 := closure_near e (show 7 * L < n1 * L by nlinarith) hk'
      rw [N11_4Md.mem_near, turn_turn] at h5
      exact high_low (by linarith) (lev u hu).1 h5
  · intro u hu hk
    have hη := C.η0
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hk (N11_4D.disc (e.turn (p u)) (C.η / 4)) (N11_4D.disc_open _ _)
      (by change sdist _ _ < _; rw [CurveBorel.sdist_self]; linarith)
    obtain ⟨m, hm, hzm⟩ := piece_near C hz2
    have h3 : sdist (p u) (e.turn z) < C.η / 4 := by
      have h4 : sdist (e.turn (p u)) z < C.η / 4 := hz1
      rwa [← N11_4Md.sdist_turn e (e.turn (p u)) z, turn_turn] at h4
    have h5 := CurveBorel.sdist_triangle (p u) (e.turn z) m
    have h6 := hd u hu m hm
    linarith

theorem faces_of_slim (C : Cell e L r n1 n2 μ) (hT : Slim C) (hL : 0 < L) (hn : 8 ≤ n1) {free : Prop} (hf : free → μ.trace ⊆ half) :
    Faces e L (cellLabel L C (piece C Λ c0 r')) (piece C Λ c0 r') free := by
  obtain ⟨r₁, h1, h2, τ, hτ, ways⟩ := hT
  have key : ∀ s, τ * (seen e s).sign = τ * flip e * s.sign := fun s => by rw [flip_seen]; ring
  refine ⟨τ * flip e, ?_, fun s => ?_⟩
  · rcases hτ with rfl | rfl <;> cases e <;> simp [flip]
  obtain ⟨⟨x, p, hp, hd⟩, h3⟩ := ways (seen e s)
  rw [key s] at hp h3
  refine ⟨⟨_, out_of_way C hL hn h1 h2 hp hd⟩, fun h => ?_⟩
  obtain ⟨p, hp, hd⟩ := h3 (by
    rw [disjoint_left]
    rintro _ hq ⟨x, -, rfl⟩
    exact N7_3Fin.realPt_not_half x (hf h hq))
  refine ⟨_, out_of_way C hL hn h1 h2 hp hd, ?_⟩
  rw [turn_turn, hp.fin]
  refine high_pt.2 ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos L)]
  have : |(seen e s).sign| = 1 := by cases seen e s <;> norm_num [Side.sign]
  rw [this, one_mul]
  exact Real.exp_lt_exp.2 (by linarith)

end IGBlueprint.Lib.N11_4Lrw
