import IGBlueprint.Lib.N53_1FinConSmp

/-!
# Node 53.1: a contact of an arm with a wall of its cell

`Smp.ctc`: an arm of a sample which comes to a real point `y₀` of the cell, and was not running along the wall before, has there the data `Vis`; then
it merges with the wall, or it goes on in the closed cell for a while.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc sameOut_iff sameIn_iff)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open IGBlueprint.Lib.N29_12Fin (Lab Fits Gd Fl rs)
open IGBlueprint.Lib.N29_13Fin (On)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_3Fin (Nwl Meet)
open IGBlueprint.Lib.N36_2Fin (ang)

variable {p : Seed} {d : Walls} {l : Lens} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {w u : ℂ} {S : Set Sample}
  {g : PlaneField} {c : Side → ℝ → ℂ}

/-- The unsigned field of the cell. -/
def ufd (p : Seed) (l : Lens) (g : PlaneField) : HField := shift (l.field p 0 g) (π * chi p.q)

theorem exp_near {a b z : ℂ} (h : Complex.exp a = Complex.exp b) (ha : ‖a - z‖ < 1) (hb : ‖b - z‖ < 1) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : ‖a - b‖ < 2 := by
    have : a - b = (a - z) - (b - z) := by ring
    rw [this]; exact (norm_sub_le _ _).trans_lt (by linarith)
  rw [show a - b = n * (2 * π * Complex.I) by rw [hn]; ring, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h2
  have h3 : |(n : ℝ)| < 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) Real.two_pi_pos.le
    linarith [Real.pi_gt_three]
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [hn, h4]; simp

theorem cht_lift (hL : LiftOK l) (hv : l.valid) (m : ℤ) : IGBlueprint.Lift H (localCoord (cht l)) (chg l (2 * π * m)) := by
  obtain ⟨h1, h2⟩ := chg_lift hv m
  refine ⟨h1, fun z hz => ?_⟩
  have h3 : localCoord (cht l) =ᶠ[𝓝 z] l.project := by
    filter_upwards [N29_7Fin.H_open.mem_nhds hz] with y hy using cht_coord hL (H_cl hy)
  rw [h3.deriv_eq]; exact h2 z hz

theorem aa_diff (s e : Side) (χ : ℝ) : ∃ n : ℤ, -(aa e * χ) + π * χ - (-(aa s * χ) + π * χ) = n * (π * χ) := by
  cases s <;> cases e
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp only [aa, N36_2Fin.ang, Side.select]; push_cast; ring⟩
  · exact ⟨-1, by simp only [aa, N36_2Fin.ang, Side.select]; push_cast; ring⟩
  · exact ⟨0, by simp⟩

/-- **A contact of an arm with a wall of its cell.** -/
theorem Smp.ctc (M : Smp p d l hk hG F w u S g c) {e s : Side} {t y₀ : ℝ} (ht : 0 < t) (hy : y₀ ∈ s.ray) (hc : c e t = l.liftMap (y₀ : ℝ)) {s₀ s₁ : ℝ}
    (h0 : s₀ < t) (h1 : t < s₁) (hin : ∀ r ∈ Icc s₀ t, c e r ∈ Cl l) (hns : ∀ τ, c e t = wlin p d s τ → ¬ Co (neg (c e)) (neg (wlin p d s)) (-t) (-τ)) :
    ∃ (T₀ : PlaneField) (R : Receiver) (A C : Passage) (s' t' : ℝ) (O : Window) (σ : ℝ → ℝ), R.s = s ∧ ∃ v₀ ∈ Ico s₀ t,
      (Vis p.q (ang e) S (ufd p l g) (fun r => bk l (c e r)) t v₀ t y₀ (U := ⊤) T₀ R A C s' t' O σ ∧ Mrg A C s' t' ∧
        ∃ τ, c e t = wlin p d s τ ∧ Co (c e) (wlin p d s) t τ) ∨
      ∃ v₁ ∈ Ioc t s₁, ∃ D, Vis p.q (ang e) S (ufd p l g) (fun r => bk l (c e r)) t v₀ v₁ y₀ (U := ⊤) T₀ R A C s' t' O σ ∧ (∀ r ∈ Icc t v₁, c e r ∈ Cl l) ∧
        A.signed C p.q s' t' R.s.opp D ∧ 0 < R.s.opp.sign * D ∧ ∀ τ, c e t = wlin p d s τ → ¬ Co (c e) (wlin p d s) t τ := by
  have hL := M.lok
  have hv := M.val
  have hx := ray_cl hy
  obtain ⟨L, x, hLo, -, -, hon, -⟩ := N29_13Fin.exists_lab (l.liftMap (y₀ : ℝ))
  obtain ⟨g', hg, hf⟩ := M.disk L hLo
  obtain ⟨m, η₁, hη₁, hfld⟩ := fld_near hk hL hv (cht_inj M.gd M.occ) hLo hf hx hon.1 hon.2 (π * chi p.q)
  obtain ⟨τ₀, hτ₀, hnw⟩ := cht_nwl M.gd M.occ hy
  obtain ⟨i, v, v', -, -, g1, -⟩ := (M.wal s τ₀).chart hLo (hg.gp s e).fst hf (hτ₀ ▸ hon.1) (hτ₀ ▸ hon.2) one_pos
  obtain ⟨j, z, z', -, -, g2, -⟩ := (M.arm e t ht).chart hLo (hg.gp s e).snd hf (hc ▸ hon.1) (hc ▸ hon.2) one_pos
  obtain ⟨a, b, ra, rb, hM⟩ := (hg.gp s e).meet i j
  rw [← ra.pos] at g1
  rw [← rb.pos] at g2
  obtain ⟨ρ, δ, hρ, hN⟩ := hnw g1
  obtain ⟨ε, hε, σ, hσt, hσ⟩ := id g2
  -- near the point
  obtain ⟨η₂, hη₂, hn2⟩ := Metric.continuousWithinAt_iff.1 (hL.cont _ hx) 1 one_pos
  obtain ⟨ε₂, hε₂, hn3⟩ : ∃ δ > 0, ∀ ⦃r : ℝ⦄, dist r t < δ → dist (c e r) (c e t) < 1 := Metric.continuousAt_iff.1 (M.cont e).continuousAt 1 one_pos
  have hy0 : 0 < |y₀| := abs_pos.2 fun h => hx.2 (by simp [h])
  set η := min η₁ (min η₂ |y₀|) with hη
  have hη0 : 0 < η := lt_min hη₁ (lt_min hη₂ hy0)
  have e1 : η ≤ η₁ := min_le_left _ _
  have e2 : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ |y₀| := (min_le_right _ _).trans (min_le_right _ _)
  set ε' := min ε (ε₂ / 2) with hε'
  have hε0 : 0 < ε' := lt_min hε (by linarith)
  set s₀' := max s₀ (t - ε') with hs0
  set s₁' := min s₁ (t + ε') with hs1
  have k0 : s₀' < t := max_lt h0 (by linarith)
  have k1 : t < s₁' := lt_min h1 (by linarith)
  have hI : ∀ r ∈ Icc s₀' s₁', r ∈ Icc (t - ε) (t + ε) ∧ ‖c e r - l.liftMap (y₀ : ℝ)‖ < 1 := fun r hr => by
    have a1 : t - ε' ≤ r := (le_max_right _ _).trans hr.1
    have a2 : r ≤ t + ε' := hr.2.trans (min_le_right _ _)
    have a3 : ε' ≤ ε := min_le_left _ _
    have a4 : ε' ≤ ε₂ / 2 := min_le_right _ _
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have := hn3 (show dist r t < ε₂ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [hc, dist_eq_norm] at this
  have hIs : Icc s₀' s₁' ⊆ Icc (t - ε) (t + ε) := fun r hr => (hI r hr).1
  have hexp : ∀ r ∈ Icc s₀' s₁', b.pos (σ r) = Complex.exp (c e r) := fun r hr => hσ.pos r (hI r hr).1
  have hβt : bk l (c e t) = y₀ := by rw [hc]; exact bk_lift hL hx
  have hin' : ∀ r ∈ Icc s₀' t, c e r ∈ Cl l := fun r hr => hin r ⟨(le_max_left _ _).trans hr.1, hr.2⟩
  obtain ⟨n, hn⟩ := aa_diff s e (chi p.q)
  have wt : wlin p d s τ₀ = c e t := by rw [hc, hτ₀]
  have key : ∀ τ, c e t = wlin p d s τ → τ = τ₀ := fun τ h => (M.line s).inj (h.symm.trans wt.symm)
  have hNu : Nwl (cht l) y₀ s (up (π * chi p.q) a) ρ δ := ⟨hN.pos, hN.cont, hN.mono, hN.wall, hN.off⟩
  have hup : ∀ {q : Passage}, IGBlueprint.Lib.N28_2Fin.IsPath q → IGBlueprint.Lib.N28_2Fin.IsPath (up (π * chi p.q) q) := fun h => up_path h
  have hso : (up (π * chi p.q) a).sameOut (up (π * chi p.q) b) (ρ y₀) (σ t) ↔ Co (c e) (wlin p d s) t τ₀ := by
    rw [sameOut_iff (hup ra.path) (hup rb.path) (ra.dom ▸ mem_univ _) (rb.dom ▸ mem_univ _), hρ, hσt]
    constructor
    · intro h
      have h2 : Co (fun r => Complex.exp (c e r)) (fun r => Complex.exp (wlin p d s r)) t τ₀ := (g2.co.trans (Co.symm h)).trans g1.co.symm
      exact N29_12Fin.Co.log (M.cont e).continuousAt (M.line s).cont.continuousAt wt.symm h2
    · intro h
      exact ((g1.co.symm.trans (N29_12Fin.Co.exp h).symm).trans g2.co)
  obtain ⟨R, A, C, s', t', O, σ', r1, v₀, r2, h | ⟨v₁, r3, D, h, r4, r5, r6, r7⟩⟩ := exists_vis' (F := cht l) (B := chg l (2 * π * m)) (k := p.q) (φ := ang e) (S := S)
    (h := ufd p l g) (T₀ := shift g' (π * chi p.q)) (β := fun r => bk l (c e r)) (a := up (π * chi p.q) a) (b := up (π * chi p.q) b) (c := s) (y₀ := y₀) (ρ := ρ) (δ := δ)
    (n := n) (η := η) (s₀ := s₀') (t := t) (s₁ := s₁') (σ := σ) hk (cht_cont M.gd M.occ)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [cht_pt hL (H_cl hx), cht_pt hL (H_cl hy)] at h
      exact congrArg pt (cht_inj M.gd M.occ hx hy (OnePoint.coe_injective h)))
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [cht_pt hL (H_cl hx)]
      exact ⟨_, by rw [N29_1.points_top]; trivial, rfl⟩)
    ((cht_diff hv).congr fun z hz => cht_coord hL (H_cl hz)) (cht_lift hL hv m) ra.dom (fun t => ra.loc t) hNu hy (meet_up hM _)
    (by show b.offset + _ = _; rw [rb.offset]; unfold aa; ring)
    (by show b.offset + _ - (a.offset + _) = _; rw [ra.offset, rb.offset]; exact hn) hη0
    (fun V hV => hfld V fun x hx => ⟨(hV hx).1, ball_subset_ball e1 (hV hx).2⟩) k0 k1 (hσ.cont.mono hIs) (hσ.mono.mono hIs)
    (fun r _ => rb.dom ▸ mem_univ _) hβt (bk_cont hL hv (M.cont e).continuousOn hin')
    (fun r hr => by
      have h2 := bk_mem (hin' r hr)
      refine ⟨mem_clH.1 h2.1.1, ?_⟩
      rw [cht_pt hL h2.1, h2.2]
      exact congrArg pt (hexp r ⟨hr.1, hr.2.trans k1.le⟩).symm)
    (fun r hr x hx1 hx2 hx3 => by
      have h3 : x ∈ closure H \ {0} := ⟨mem_clH.2 hx1, fun h0 => by
        have h0' : x = 0 := h0
        rw [h0', zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hx2
        linarith⟩
      rw [cht_pt hL h3] at hx3
      have h4 : Complex.exp (l.liftMap x) = Complex.exp (c e r) := (OnePoint.coe_injective hx3).trans (hexp r hr)
      have h5 := hn2 h3 (show dist x y₀ < η₂ by rw [dist_eq_norm]; linarith)
      rw [dist_eq_norm] at h5
      have h6 := exp_near h4 h5 (hI r hr).2
      show bk l (c e r) = x
      rw [← h6]; exact bk_lift hL h3)
    (fun h => by
      have h2 := (sameIn_iff (hup ra.path) (hup rb.path) (ra.dom ▸ mem_univ _) (rb.dom ▸ mem_univ _)).1 h
      rw [hρ, hσt] at h2
      have h3 : Co (neg fun r => Complex.exp (c e r)) (neg fun r => Complex.exp (wlin p d s r)) (-t) (-τ₀) := (g2.co_neg.trans (Co.symm h2)).trans g1.co_neg.symm
      refine hns τ₀ wt.symm (N29_12Fin.Co.log (x := neg (c e)) (y := neg (wlin p d s)) ?_ ?_ ?_ h3)
      · exact ((M.cont e).comp continuous_neg).continuousAt
      · exact ((M.line s).cont.comp continuous_neg).continuousAt
      · simp only [neg, neg_neg]; exact wt.symm)
  · exact ⟨_, R, A, C, s', t', O, σ', r1, v₀, ⟨(le_max_left _ _).trans r2.1, r2.2⟩, .inl ⟨h.1, h.2.1, τ₀, wt.symm, hso.1 h.2.2⟩⟩
  · refine ⟨_, R, A, C, s', t', O, σ', r1, v₀, ⟨(le_max_left _ _).trans r2.1, r2.2⟩, .inr ⟨v₁, ⟨r3.1, r3.2.trans (min_le_left _ _)⟩, D, h, fun r hr => ?_, r4, r5, fun τ hτ hco => ?_⟩⟩
    · have hr' : r ∈ Icc s₀' s₁' := ⟨k0.le.trans hr.1, hr.2.trans r3.2⟩
      obtain ⟨a1, a2, a3⟩ := r7 r hr
      have h3 : bk l (c e r) ∈ closure H \ {0} := ⟨mem_clH.2 a1, fun h0 => by
        have h0' : bk l (c e r) = 0 := h0
        rw [h0', zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at a2
        linarith⟩
      rw [cht_pt hL h3] at a3
      have h4 : Complex.exp (l.liftMap (bk l (c e r))) = Complex.exp (c e r) := (OnePoint.coe_injective a3).trans (hexp r hr')
      have h5 := hn2 h3 (show dist (bk l (c e r)) y₀ < η₂ by rw [dist_eq_norm]; linarith)
      rw [dist_eq_norm] at h5
      exact ⟨_, h3, exp_near h4 h5 (hI r hr').2⟩
    · obtain rfl := key τ hτ
      exact r6 (hso.2 hco)

end IGBlueprint.Lib.N53_1Fin
