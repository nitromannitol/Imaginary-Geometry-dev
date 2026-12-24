import IGBlueprint.Lib.N11_4SscCut
import IGBlueprint.Lib.N11_4SscSep
import IGBlueprint.Lib.N11_4SscHul
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N10_7FinIo
import IGBlueprint.Lib.N9_3FinCount

/-! # Node 11.4, `SepStep`: tools

Points of the flank in the coordinates of the lane; the lane is unique; traces; the transverse and the rails of the gate `0`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sdp

/-! ### The lane -/

section lane
variable {a : End} {s : Side} {η x : Curve} {t : Side} {φ φ' : SphereMap} {V V' : Region}

theorem ray_cl (t : Side) : (alongRay t).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub t

theorem wall_img (L : Lane a s η x t φ V) : η.trace = φ '' (alongRay t).trace := by
  rw [← N12_2Fin.out_trace a η, ← L.wall, N53_2Fin.trace_map_on (L.chart.2.mono (ray_cl t))]

/-- A point of the flank is the far end of the lane or the image of a point of the ray. -/
theorem wall_pt (L : Lane a s η x t φ V) {q : Sph} (hq : q ∈ η.trace) : q = φ pole ∨ ∃ r, 0 ≤ r ∧ q = φ (realPt (t.sign * r)) := by
  rw [wall_img L, N7_3Fin.alongRay_trace] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rcases hp with rfl | ⟨y, hy, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨t.sign * y, hy, ?_⟩
    rw [show t.sign * (t.sign * y) = y by cases t <;> simp [Side.sign]]

theorem wall_cl (L : Lane a s η x t φ V) : η.trace ⊆ closure V := by
  rw [wall_img L, ← lane_image L]; exact image_mono (ray_cl t)

theorem pole_cl (L : Lane a s η x t φ V) : φ pole ∈ closure V := by
  rw [← lane_image L]
  exact mem_image_of_mem _ (ray_cl t (by rw [N7_3Fin.alongRay_trace]; exact mem_insert _ _))

theorem zero_pt (L : Lane a s η x t φ V) : φ (realPt (t.sign * 0)) = a.turn (pt 0) := by
  rw [mul_zero]; show φ (pt ((0 : ℝ) : ℂ)) = _; rw [Complex.ofReal_zero]; exact L.launch

theorem lane_eq (L : Lane a s η x t φ V) (L' : Lane a s η x t φ' V') (h : (V ∩ V').Nonempty) : V = V' := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨z₀, -, e⟩ := L.comp
  obtain ⟨z₁, -, e'⟩ := L'.comp
  rw [e] at hp ⊢
  rw [e'] at hp' ⊢
  rw [connectedComponentIn_eq hp, connectedComponentIn_eq hp']

end lane

/-! ### Traces -/

theorem trace_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N11_4.run_cont c)).isClosed

theorem trace_conn (c : Curve) : IsPreconnected c.trace := isPreconnected_Icc.image _ (N11_4.run_cont c).continuousOn

theorem trace_sub {c : Curve} {W : Set Sph} (h0 : c.start ∈ W) (h1 : c.finish ∈ W) (h : c.openTrace ⊆ W) : c.trace ⊆ W := by
  rintro _ ⟨u, hu, rfl⟩
  rcases eq_or_lt_of_le hu.1 with e | h2
  · rw [← e]; exact h0
  rcases eq_or_lt_of_le hu.2 with e | h3
  · rw [e]; exact h1
  exact h ⟨u, ⟨h2, h3⟩, rfl⟩

theorem part_closed (c : Curve) (τ : ℝ) : IsClosed (c.run '' Icc 0 τ) := (isCompact_Icc.image (N11_4.run_cont c)).isClosed

theorem part_conn (c : Curve) (τ : ℝ) : IsPreconnected (c.run '' Icc 0 τ) := isPreconnected_Icc.image _ (N11_4.run_cont c).continuousOn

/-! ### The gate -/

theorem trans_eq : transverse = (fun s : ℝ => (s : ℂ) * Complex.I) '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    refine ⟨z.im, h2, ?_⟩
    apply Complex.ext <;> simp [h3]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨by simp, by simpa using hs⟩, by simp⟩

theorem trans_comp : IsCompact transverse := trans_eq ▸ isCompact_Icc.image (by fun_prop)

theorem trans_conn : IsPreconnected transverse := trans_eq ▸ isPreconnected_Icc.image _ (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * Complex.I).continuousOn

theorem trans_sub : transverse ⊆ withRails := fun _ h => h.1

theorem zero_trans : (0 : ℂ) ∈ transverse := ⟨⟨by simp, by simp⟩, by simp⟩

theorem I_trans : Complex.I ∈ transverse := ⟨⟨by simp, by simp⟩, by simp⟩

theorem rect_conn : IsPreconnected rect := by
  have e : rect = (Complex.reCLM ⁻¹' Ioo (-4) 4) ∩ (Complex.imCLM ⁻¹' Ioo 0 1) := by
    ext z
    show |z.re| < 4 ∧ z.im ∈ Ioo 0 1 ↔ z.re ∈ Ioo (-4) 4 ∧ z.im ∈ Ioo 0 1
    rw [abs_lt]
    rfl
  rw [e]
  exact (((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected

section seat
variable {A : Scheme} {Φ : Strand A} {H : ℝ} {z : Pt} {g : ℂ → Sph}

/-- The two ends of the transverse of the gate `0`: one on the flank off the path, one on the crossing. -/
theorem rails0 (S : Seat Φ H z 0 g) (hb : Boxed Φ.i Φ.a Φ.u) :
    ∃ p₁ ∈ transverse, ∃ p₂ ∈ transverse, g p₁ ∈ wal Φ z.y \ z.P.trace ∧ g p₂ ∈ z.u.1.trace := by
  have e1 : bk₁ Φ 0 z = wal Φ z.y \ z.P.trace := by simp [bk₁]
  have e2 : bk₂ Φ 0 z = z.u.1.trace := by simp [bk₂, hb]
  rcases S.rails with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨0, zero_trans, _, I_trans, e1 ▸ h1 0 (trans_sub zero_trans) (by simp), e2 ▸ h2 _ (trans_sub I_trans) (by simp)⟩
  · exact ⟨_, I_trans, 0, zero_trans, e1 ▸ h1 _ (trans_sub I_trans) (by simp), e2 ▸ h2 0 (trans_sub zero_trans) (by simp)⟩

theorem tr_closed (S : Seat Φ H z 0 g) : IsClosed (g '' transverse) := (trans_comp.image_of_continuousOn (S.cont.mono trans_sub)).isClosed

theorem tr_conn (S : Seat Φ H z 0 g) : IsPreconnected (g '' transverse) := trans_conn.image _ (S.cont.mono trans_sub)

theorem rc_conn (S : Seat Φ H z 0 g) : IsPreconnected (g '' rect) := rect_conn.image _ (S.cont.mono rect_sub)

end seat

end IGBlueprint.Lib.N11_4Ssn
