import IGBlueprint.Lib.N78_MvcBck

/-!
# Node 78.1, `ContSidesStep`: the clauses of the continuation, without probability

From the wide values of the chord `c` in the slit (`Fr`) follow `SideValues`, `StartTie`, `LandTie`, `JoinTie` for the image of `c`, and the `JoinTie` with the
seed line at the landing point (for the latter the side values of the seed line itself are used, `RaySides`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q : ℝ} {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} {σ : Side} {c : Curve} {g g' : ℂ → ℝ} {φ φ' : ℂ → ℂ} {a a' : ℂ → ℝ} {s t u v x0 : ℝ} {τ : ℝ → ℝ}

theorem GRun.fwd (h : GRun φ c.run (Icc 0 1) τ s t) (hm : StrictMonoOn τ (Ioo s t)) : WideFwd φ c s t := ⟨τ, h, hm⟩
theorem GRun.bwd (h : GRun φ c.run (Icc 0 1) τ s t) (hm : StrictAntiOn τ (Ioo s t)) : WideBwd φ c s t := ⟨τ, h, hm⟩

theorem Bk.fwd (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (hu : s ≤ u) (hv : v ≤ t) (h : RunsFwd φ (c.map (Fy L (e σ))) u v) :
    ∃ τ, GRun φ' c.run (Icc 0 1) τ u v ∧ StrictMonoOn τ (Ioo u v) := by
  obtain ⟨ρ, h1, h2⟩ := h
  obtain ⟨τ, h3, h4, -⟩ := B.run F hu hv h1 (.inl h2)
  exact ⟨τ, h3, h4 h2⟩

theorem Bk.bwd (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (hu : s ≤ u) (hv : v ≤ t) (h : RunsBwd φ (c.map (Fy L (e σ))) u v) :
    ∃ τ, GRun φ' c.run (Icc 0 1) τ u v ∧ StrictAntiOn τ (Ioo u v) := by
  obtain ⟨ρ, h1, h2⟩ := h
  obtain ⟨τ, h3, -, h4⟩ := B.run F hu hv h1 (.inr h2)
  exact ⟨τ, h3, h4 h2⟩

theorem enter_fwd (F : Fr q L z x p e σ c g g') (hch : IsChart (TT L (e σ) c) φ a) (hφ : ContinuousOn φ (H ∪ bar s t)) (hu : s ≤ u) (huv : u < v) (hv : v ≤ t)
    (h : RunsFwd φ (c.map (Fy L (e σ))) u v) : ∃ φ' a', Bk L (e σ) c φ a s t φ' a' := by
  obtain ⟨ρ, h1, h2⟩ := h; exact enter F hch hφ hu huv hv h1 (.inl h2)

theorem enter_bwd (F : Fr q L z x p e σ c g g') (hch : IsChart (TT L (e σ) c) φ a) (hφ : ContinuousOn φ (H ∪ bar s t)) (hu : s ≤ u) (huv : u < v) (hv : v ≤ t)
    (h : RunsBwd φ (c.map (Fy L (e σ))) u v) : ∃ φ' a', Bk L (e σ) c φ a s t φ' a' := by
  obtain ⟨ρ, h1, h2⟩ := h; exact enter F hch hφ hu huv hv h1 (.inr h2)

/-- The points over the landing point. -/
theorem Bk.corner (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (h0 : x0 ∈ Ioo s t) (h : pt (φ (x0 : ℂ)) = L.finish) :
    φ' (x0 : ℂ) = 0 ∨ φ' (x0 : ℂ) = ((e σ.opp - e σ : ℝ) : ℂ) := by
  rw [F.S.finish] at h
  have h1 : φ (x0 : ℂ) = (x : ℂ) := OnePoint.coe_injective h
  have h2 := B.real F h0 (.inl (by rw [h1, Complex.ofReal_im]))
  have h3 := (B.bdry x0 h0).2
  rw [h2, h] at h3
  have h4 : L.hydroChart (realPt ((φ' (x0 : ℂ)).re + e σ)) = realPt x := by rw [F.S.f_real, ← h3]; exact (Fy_real F.S _ _).symm
  have h5 := (F.S.corner _).1 h4
  rw [h2]
  have key : (φ' (x0 : ℂ)).re = 0 ∨ (φ' (x0 : ℂ)).re = e σ.opp - e σ := by
    cases σ
    · rcases h5 with h5 | h5
      · exact .inl (by linarith)
      · exact .inr (by show _ = e .right - e .left; linarith)
    · rcases h5 with h5 | h5
      · exact .inr (by show _ = e .left - e .right; linarith)
      · exact .inl (by linarith)
  exact key.imp (fun h => by rw [h, Complex.ofReal_zero]) fun h => by rw [h]

theorem far_time (F : Fr q L z x p e σ c g g') {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (h : realPt (e σ.opp - e σ) = c.run r) : r = 1 :=
  F.inn.1 hr ⟨zero_le_one, le_rfl⟩ (h.symm.trans (F.far ⟨r, hr, h.symm⟩).symm)

/-- A run of the chord after the landing point begins at the origin. -/
theorem Bk.zero_right (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (h1 : s < x0) (h2 : x0 < v) (h3 : v ≤ t) (h : pt (φ (x0 : ℂ)) = L.finish)
    (hr : GRun φ' c.run (Icc 0 1) τ x0 v) (hm : StrictMonoOn τ (Ioo x0 v)) : φ' (x0 : ℂ) = 0 := by
  refine (B.corner F ⟨h1, h2.trans_le h3⟩ h).resolve_right fun h4 => ?_
  obtain ⟨r, r1, -, r3, r4⟩ := end_right (N62_6Fin.run_c c) h2 hr hm (real_right B.cont h1 h2 h3)
  rw [h4] at r3
  have h5 := far_time F r1 r3
  obtain ⟨y, y1, y2⟩ := exists_between h2
  exact absurd (r4 y ⟨y1, y2⟩) (not_lt.2 (h5 ▸ (hr.2 y ⟨y1, y2⟩).1.2))

theorem Bk.zero_left (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (h1 : x0 < t) (h2 : u < x0) (h3 : s ≤ u) (h : pt (φ (x0 : ℂ)) = L.finish)
    (hr : GRun φ' c.run (Icc 0 1) τ u x0) (hm : StrictAntiOn τ (Ioo u x0)) : φ' (x0 : ℂ) = 0 := by
  refine (B.corner F ⟨h3.trans_lt h2, h1⟩ h).resolve_right fun h4 => ?_
  obtain ⟨r, r1, -, r3, r4⟩ := end_left ((N62_6Fin.run_c c).comp continuous_neg) h2 hr.neg hm.neg (real_left B.cont h1 h2 h3)
  rw [h4] at r3
  have h5 := far_time F (r := -r) ⟨by linarith [r1.2], by linarith [r1.1]⟩ r3
  obtain ⟨y, y1, y2⟩ := exists_between h2
  have h6 : -τ y < r := r4 y ⟨y1, y2⟩
  linarith [(hr.2 y ⟨y1, y2⟩).1.2]

theorem start_eq (F : Fr q L z x p e σ c g g') : (c.map (Fy L (e σ))).run 0 = L.finish := Fy_start F.S σ F.inn.sub F.inn.2.1

theorem zero_run (F : Fr q L z x p e σ c g g') (h : φ' (x0 : ℂ) = 0) : pt (φ' (x0 : ℂ)) = c.run 0 := by rw [h]; exact F.inn.2.1.symm

/-- The values along the image. -/
theorem side_values (F : Fr q L z x p e σ c g g') : SideValues q (TT L (e σ) c) g (c.map (Fy L (e σ))) 0 := by
  intro z₀ hz φ h1 h2 h3 a h4 s t hst hφ ρ hρ hρc
  have hch : IsChart (TT L (e σ) c) φ a := ⟨z₀, hz, h1, h2, h3, h4⟩
  constructor
  · intro hm
    have hr : RunsFwd φ (c.map (Fy L (e σ))) s t := ⟨ρ, ⟨hρc, hρ⟩, hm⟩
    obtain ⟨φ', a', B⟩ := enter_fwd F hch hφ le_rfl hst le_rfl hr
    obtain ⟨τ, t1, t2⟩ := B.fwd F le_rfl le_rfl hr
    obtain ⟨k, hk⟩ := (F.wide.side φ' a' B.chart s t hst B.cont).1 (t1.fwd t2)
    refine ⟨-k, fun y hy => ?_⟩
    have e : -lam q - 0 * chi q + 2 * π * chi q * ((-k : ℤ) : ℝ) = -lam q - 2 * π * chi q * (k : ℝ) := by push_cast; ring
    rw [e]; exact B.val F hk y hy
  · intro hm
    have hr : RunsBwd φ (c.map (Fy L (e σ))) s t := ⟨ρ, ⟨hρc, hρ⟩, hm⟩
    obtain ⟨φ', a', B⟩ := enter_bwd F hch hφ le_rfl hst le_rfl hr
    obtain ⟨τ, t1, t2⟩ := B.bwd F le_rfl le_rfl hr
    obtain ⟨k, hk⟩ := (F.wide.side φ' a' B.chart s t hst B.cont).2 (t1.bwd t2)
    refine ⟨-k, fun y hy => ?_⟩
    have e : lam q - 0 * chi q + 2 * π * chi q * ((-k : ℤ) : ℝ) = lam q - 2 * π * chi q * (k : ℝ) := by push_cast; ring
    rw [e]; exact B.val F hk y hy

theorem start_tie (F : Fr q L z x p e σ c g g') : StartTie q (TT L (e σ) c) g (c.map (Fy L (e σ))) 0 := by
  intro φ a hch s x0 t h1 h2 hφ hx m
  rw [start_eq F] at hx
  constructor
  · intro hw hr
    obtain ⟨φ', a', B⟩ := enter_fwd F hch hφ h1.le h2 le_rfl hr
    obtain ⟨τ, t1, t2⟩ := B.fwd F h1.le le_rfl hr
    obtain ⟨u', u1, u2⟩ := B.wall_left F le_rfl h1 h2.le hw
    have h3 := (F.wide.start φ' a' B.chart u' x0 t u1.2 h2 (cont_mono B.cont u1.1.le le_rfl) (zero_run F (B.zero_right F h1 h2 le_rfl hx t1 t2)) m).1 u2 (t1.fwd t2)
    rw [show -lam q - 0 * chi q - 2 * π * chi q * (m : ℝ) = -lam q - 2 * π * chi q * (m : ℝ) by ring]
    exact B.val F h3
  · intro hr hw
    obtain ⟨φ', a', B⟩ := enter_bwd F hch hφ le_rfl h1 h2.le hr
    obtain ⟨τ, t1, t2⟩ := B.bwd F le_rfl h2.le hr
    obtain ⟨v', v1, v2⟩ := B.wall_right F h1.le h2 le_rfl hw
    have h3 := (F.wide.start φ' a' B.chart s x0 v' h1 v1.1 (cont_mono B.cont le_rfl v1.2.le) (zero_run F (B.zero_left F h2 h1 le_rfl hx t1 t2)) m).2 (t1.bwd t2) v2
    rw [show lam q - 0 * chi q - 2 * π * chi q * (m : ℝ) = lam q - 2 * π * chi q * (m : ℝ) by ring]
    exact B.val F h3

/-- A real point off the landing point, seen in the slit. -/
theorem Bk.free (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') (h0 : x0 ∈ Ioo s t) {y : ℝ} (hy : y ∉ uIcc 0 x) (h : φ (x0 : ℂ) = (y : ℂ)) :
    ∃ r : ℝ, r ≠ 0 ∧ φ' (x0 : ℂ) = (r : ℂ) ∧ (0 < r ↔ 0 < y) := by
  have h2 := B.real F h0 (.inl (by rw [h, Complex.ofReal_im]))
  have h3 := (B.bdry x0 h0).2
  set r := (φ' (x0 : ℂ)).re
  rw [h2, h] at h3
  have h4 : L.hydroChart (realPt (r + e σ)) = realPt y := by rw [F.S.f_real]; exact (Fy_real F.S _ _).symm.trans h3
  have h5 : r + e σ ∉ Icc (e .left) (e .right) := fun h5 => by
    have h6 := F.S.inner_mem h5
    rw [h4] at h6
    have h7 := F.S.trace_real h6 (Complex.ofReal_im y)
    rw [Complex.ofReal_injective h7] at hy
    exact hy right_mem_uIcc
  have h6 : (N59_2Fin.hf L ((r + e σ : ℝ) : ℂ)).re = y := by
    rw [F.S.f_real] at h4
    rw [OnePoint.coe_injective h4]; exact Complex.ofReal_re y
  obtain ⟨o1, o2⟩ := F.S.re_out (v := r + e σ)
  rw [h6] at o1 o2
  obtain ⟨m1, m2⟩ := F.S.mid
  have hpos := F.pos
  have h7 : r + e σ < e .left ∨ e .right < r + e σ := by
    by_contra! h8; exact h5 ⟨h8.1, h8.2⟩
  refine ⟨r, ?_, h2, ?_⟩
  · rintro h8
    rw [h8, zero_add] at h5
    cases σ
    · exact h5 ⟨le_rfl, (m1.trans m2).le⟩
    · exact h5 ⟨(m1.trans m2).le, le_rfl⟩
  · cases σ
    · have hx : x < 0 := by have : 0 < (-1:ℝ) * x := hpos; linarith
      rw [uIcc_of_ge hx.le] at hy
      rcases h7 with h8 | h8
      · have := o1 h8; constructor <;> intro h9 <;> linarith
      · have h9 := o2 h8
        have h10 : 0 < y := by by_contra h10; exact hy ⟨h9.le, not_lt.1 h10⟩
        exact ⟨fun _ => h10, fun _ => by linarith⟩
    · have hx : 0 < x := by have : 0 < (1:ℝ) * x := hpos; linarith
      rw [uIcc_of_le hx.le] at hy
      rcases h7 with h8 | h8
      · have h9 := o1 h8
        have h10 : ¬ 0 < y := fun h10 => hy ⟨h10.le, h9.le⟩
        exact ⟨fun h11 => by linarith, fun h11 => absurd h11 h10⟩
      · have h9 := o2 h8
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩

theorem land_tie (F : Fr q L z x p e σ c g g') {y : ℝ} (hy : y ∉ uIcc 0 x) : LandTie q (TT L (e σ) c) g (c.map (Fy L (e σ))) 0 y := by
  intro φ a hch s x0 t h1 h2 hφ hx m
  constructor
  · intro hw hr
    obtain ⟨φ', a', B⟩ := enter_bwd F hch hφ h1.le h2 le_rfl hr
    obtain ⟨τ, t1, t2⟩ := B.bwd F h1.le le_rfl hr
    obtain ⟨u', u1, u2⟩ := B.wall_left F le_rfl h1 h2.le hw
    obtain ⟨r, r1, r2, r3⟩ := B.free F ⟨h1, h2⟩ hy hx
    have h3 := (F.wide.land r r1 φ' a' B.chart u' x0 t u1.2 h2 (cont_mono B.cont u1.1.le le_rfl) r2 m).1 u2 (t1.bwd t2)
    simp only [r3] at h3
    rw [show lam q - 0 * chi q - 2 * π * chi q * ((m : ℝ) + if 0 < y then 1 else 0) = lam q - 2 * π * chi q * ((m : ℝ) + if 0 < y then 1 else 0) by ring]
    exact B.val F h3
  · intro hr hw
    obtain ⟨φ', a', B⟩ := enter_fwd F hch hφ le_rfl h1 h2.le hr
    obtain ⟨τ, t1, t2⟩ := B.fwd F le_rfl h2.le hr
    obtain ⟨v', v1, v2⟩ := B.wall_right F h1.le h2 le_rfl hw
    obtain ⟨r, r1, r2, r3⟩ := B.free F ⟨h1, h2⟩ hy hx
    have h3 := (F.wide.land r r1 φ' a' B.chart s x0 v' h1 v1.1 (cont_mono B.cont le_rfl v1.2.le) r2 m).2 (t1.fwd t2) v2
    simp only [r3] at h3
    rw [show -lam q - 0 * chi q - 2 * π * chi q * ((m : ℝ) - if 0 < y then 0 else 1) = -lam q - 2 * π * chi q * ((m : ℝ) - if 0 < y then 0 else 1) by ring]
    exact B.val F h3

theorem val_sub {w : ℝ} (h : HasVal q g φ a s t w) (hu : s ≤ u) (hv : v ≤ t) : HasVal q g φ a u v w := fun y hy => h y ⟨hu.trans_lt hy.1, hy.2.trans_le hv⟩

/-- The image goes on from each of its points as the same line. -/
theorem join_self (F : Fr q L z x p e σ c g g') (ζ : Sph) : JoinTie q (TT L (e σ) c) g (c.map (Fy L (e σ))) (c.map (Fy L (e σ))) ζ := by
  intro φ a hch s x0 t h1 h2 hφ _
  constructor
  · intro hr hr'
    obtain ⟨φ', a', B⟩ := enter_fwd F hch hφ le_rfl h1 h2.le hr
    obtain ⟨τ₁, t1, t2⟩ := B.fwd F le_rfl h2.le hr
    obtain ⟨τ₂, t3, t4⟩ := B.fwd F h1.le le_rfl hr'
    obtain ⟨τ, t5, t6⟩ := glue_run (N62_6Fin.run_c c) F.inn.1 B.cont h1 h2 t1 t2 t3 t4
    obtain ⟨k, hk⟩ := (F.wide.side φ' a' B.chart s t (h1.trans h2) B.cont).1 (t5.fwd t6)
    exact ⟨k, val_sub (B.val F hk) le_rfl h2.le, val_sub (B.val F hk) h1.le le_rfl⟩
  · intro hr hr'
    obtain ⟨φ', a', B⟩ := enter_bwd F hch hφ le_rfl h1 h2.le hr
    obtain ⟨τ₁, t1, t2⟩ := B.bwd F le_rfl h2.le hr
    obtain ⟨τ₂, t3, t4⟩ := B.bwd F h1.le le_rfl hr'
    have hi : InjOn (fun r => c.run (-r)) (Icc (-1) 0) := fun r hr r' hr' h =>
      neg_injective (F.inn.1 (show -r ∈ Icc (0:ℝ) 1 from ⟨by linarith [hr.2], by linarith [hr.1]⟩) ⟨by linarith [hr'.2], by linarith [hr'.1]⟩ h)
    obtain ⟨τ, t5, t6⟩ := glue_run ((N62_6Fin.run_c c).comp continuous_neg) hi B.cont h1 h2 t1.neg t2.neg t3.neg t4.neg
    obtain ⟨k, hk⟩ := (F.wide.side φ' a' B.chart s t (h1.trans h2) B.cont).2 (t5.neg'.bwd t6.neg)
    exact ⟨k, val_sub (B.val F hk) le_rfl h2.le, val_sub (B.val F hk) h1.le le_rfl⟩

end IGBlueprint.Lib.N78_Mvc
