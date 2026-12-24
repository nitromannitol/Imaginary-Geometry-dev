import IGBlueprint.Lib.N66_1FinRLne
import IGBlueprint.Lib.N66_1FinRWnd
import IGBlueprint.Lib.N65_4FinDefs

/-!
# Node 66.1, `ReadStep`: an excursion which lands has no extra turns

`land_zero`: if the bank has the heights with `n` turns just before a landing, and the chart at the landing has the height of the bank side, for the angle with
`m` turns in the lap `m`, then `n = 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N59_2Fin (LocalRead)
open IGBlueprint.Lib.N65_3Fin (Cht seg seg_base)
open IGBlueprint.Lib.N65_4Fin (turnAngle)

variable {u : ℂ} {J : Curve} {a : ℝ → ℝ → ℝ} {σ s : Side} {m : ℕ} {n : ℤ} {t₀ b v₀ y k : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {h : HField}

/-- A local reading in a half disc centred at `0`. -/
theorem read_centre {x ε χ v c q : ℝ} (hp : Plate f θ) (hqε : q ≤ ε) (hR : LocalRead f θ x ε χ (shift h c) fun _ => v) :
    boundaryValue (coordField (hCap q) (fun z => f (x + z)) (fun z => θ (x + z)) χ h) (Ioo 0 q) (v - c) := by
  have hd : ∀ z : ℂ, deriv (fun z => (x : ℂ) + z) z = 1 := fun z => by rw [deriv_const_add, deriv_id'']
  have h1 := N59_2Fin.transfer_aux hR (germ_add x (ε + 1)) (F' := fun z => f (x + z)) (L' := fun z => θ (x + z)) (ε := q) (by linarith) (by linarith)
    (fun z hz => by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      have h2 : ‖z‖ < q := by simpa using hz
      linarith) 0 (fun _ _ => rfl) (fun z _ => by rw [hd]; simp)
  obtain ⟨-, -, -, h2⟩ := h1
  have h3 := h2 .right
  have hw : win (ball ((0 : ℝ) : ℂ) q ∩ H) = hCap q := by
    unfold hCap halfDisk; rw [Complex.ofReal_zero, inter_comm]
  rw [hw] at h3
  have hI : {y : ℝ | Side.right.sign * (y - 0) ∈ Ioo 0 q} = Ioo 0 q := by ext y; simp [Side.sign]
  rw [hI] at h3
  have hs : ∀ z ∈ points (hCap q), (x : ℂ) + z ∈ QuantumZipper.H := fun z hz => by
    rw [cap_pts] at hz
    have h4 : 0 < z.im := hz.1
    show 0 < ((x : ℂ) + z).im
    simpa using h4
  have h4 : coordField (hCap q) (fun z => f (x + z)) (fun z => θ (x + z)) χ (shift h c) =
      shift (coordField (hCap q) (fun z => f (x + z)) (fun z => θ (x + z)) χ h) c :=
    N21_2.pullAdd_shift_window (hp.hol.comp (by fun_prop) hs) (fun z hz w hw e => add_left_cancel (hp.inj (hs z hz) (hs w hw) e)) (U := hWin) (fun z hz => hp.up (hs z hz))
      (continuousOn_const.mul (hp.lift.1.comp (by fun_prop) hs)) h _
  rw [h4] at h3
  have h5 := bv_shift (c := -c) h3
  have h6 : shift (shift (coordField (hCap q) (fun z => f (x + z)) (fun z => θ (x + z)) χ h) c) (-c) =
      coordField (hCap q) (fun z => f (x + z)) (fun z => θ (x + z)) χ h := by
    rw [N21_2.shift_shift_window, add_neg_cancel, N21_2.shift_zero_window]
  rw [h6] at h5
  convert h5 using 1; push_cast; ring

/-- **An excursion which lands has no extra turns.** -/
theorem land_zero (hk : flowing k) (hL : LandAt u J a σ m t₀ b v₀ y f θ) (hrid : ∀ r ∈ Ioo t₀ b, RidAt k u h J a s n r)
    (hread : ∃ δ > 0, ∀ x : ℝ, σ.sign * x < 0 → |x| < δ → 0 < (f x).im → ∃ ε > 0, LocalRead f θ x ε (chi k) (shift h (turnAngle s σ m * chi k)) fun _ => σ.opp.sign * lam k) :
    n = 0 := by
  obtain ⟨V, R, Ψ, L, α, ω, C⟩ := land_chart hL
  obtain ⟨δ, hδ, hrd⟩ := hread
  have hu := hL.hu
  have hχ := N62_8Fin.chi_pos hk
  have hR := C.cht.pos
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hL.t0.trans_lt hL.tb, hL.b1⟩
  set P := reoff (cp J a) (offs k s n) with hP
  set v : ℝ := σ.opp.sign * lam k - turnAngle s σ m * chi k with hv
  -- a smaller radius
  obtain ⟨r, hr, hrR, hrδ⟩ : ∃ r > 0, r ≤ R ∧ r ≤ δ := ⟨min R δ, lt_min hR hδ, min_le_left _ _, min_le_right _ _⟩
  have hT : Cht (win V) r Ψ L α := by
    have h1 := base_mono hrR
    have h2 : halfDisk r ⊆ halfDisk R := half_mono hrR
    exact ⟨hr, C.cht.cont.mono h1, C.cht.inj.mono h1, C.cht.diff.mono h2, N27_3Fin.pairLift_mono C.cht.pair h1, fun z hz => C.cht.diag z (h2 hz), C.cht.maps.mono_left h2⟩
  have hsg : seg σ.opp r ⊆ seg σ.opp R := fun x hx => ⟨hx.1, hx.2.trans_le hrR⟩
  have h0s : (0 : ℝ) ∈ seg σ.opp r := ⟨by simp, by simpa using hr⟩
  have hlt : ∀ x ∈ seg σ.opp r, x ≠ 0 → ω x < b := fun x hx hx0 => lt_of_le_of_ne (C.clk x (hsg hx)).1.2 fun e => hx0 (by
    refine C.cmono.injOn (hsg hx) (hsg h0s) ?_
    show σ.sign * ω x = σ.sign * ω 0
    rw [e, C.clk0])
  have hsub : Ioc t₀ b ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨hL.t0.trans hr.1.le, hr.2.trans_lt hL.b1⟩
  obtain ⟨x, hx, hxs⟩ : ∃ x : ℝ, σ.opp.sign * x ∈ Ioo 0 r ∧ x = σ.opp.sign * (r / 2) :=
    ⟨_, by rw [← mul_assoc, N59_1Fin.sign_sq, one_mul]; exact ⟨by linarith, by linarith⟩, rfl⟩
  have hxseg : x ∈ seg σ.opp r := ⟨hx.1.le, hx.2⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have key := flank_end' (h := coordField (win V) (cov u) coverArgument (chi k) h) (v := v) (P := P) (σ := σ.opp) (S := Ioc t₀ b) hk hT (C.ccont.mono hsg)
    (by rw [(show σ.opp.opp = σ by cases σ <;> rfl)]; exact C.cmono.mono hsg)
    (fun y hy => ⟨(show Ioc t₀ b ⊆ Ioo (0 : ℝ) 1 from fun r hr => ⟨hL.t0.trans_lt hr.1, hr.2.trans_lt hL.b1⟩) (C.clk y (hsg hy)).1, (C.clk y (hsg hy)).2⟩)
    ⟨hL.bnk.sec.1.1.mono fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩, fun q hq => hL.bnk.sec.1.2 q ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩⟩
    (fun y hy => (C.clk y (hsg hy)).1)
    (fun y hy => by
      have hys : y ∈ seg σ.opp r := ⟨hy.1.le, hy.2⟩
      have h1 := hrid (ω y) ⟨(C.clk y (hsg hys)).1.1, hlt y hys (by rintro rfl; simp at hy)⟩
      exact h1.self_of_nhds.1.banked hu C.opn C.sub C.diff C.inj C.maps)
    (fun y hy => by
      have hy1 : σ.sign * y < 0 := by have := hy.1; rw [opp_sign] at this; linarith
      have hya : |y| < r := by rw [← abs_side σ.opp y, abs_of_pos hy.1]; exact hy.2
      have hys : y ∈ seg σ.opp r := ⟨hy.1.le, hy.2⟩
      have hωy := (C.clk y (hsg hys)).1
      have hfy : 0 < (f y).im := by
        have h1 := hL.up (ω y) ⟨hωy.1, hlt y hys (by rintro rfl; simp at hy)⟩
        have h2 := C.fac _ (seg_base (hsg hys))
        rw [(C.clk y (hsg hys)).2, hL.bnk.cov_pos (hsub hωy)] at h2
        obtain ⟨z, hz, e⟩ := h1
        rw [← h2, ← e]; exact hz
      obtain ⟨ε, hε, h1⟩ := hrd y hy1 (hya.trans_le hrδ) hfy
      refine ⟨min ε (r - |y|), lt_min hε (by linarith), by linarith [min_le_right ε (r - |y|)], ?_⟩
      set q := min ε (r - |y|) with hq
      have h2 := read_centre (q := q) hL.plate (min_le_left _ _) h1
      obtain ⟨-, s2⟩ := N65_3Fin.half_shift (r := r) (y := y) (s := q) (by linarith [min_le_right ε (r - |y|)])
      have hcL := N59_2Fin.lift_cover hu
      have e : coordField (hCap q) (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) (coordField (win V) (cov u) coverArgument (chi k) h) =
          coordField (hCap q) (fun z => f (y + z)) (fun z => θ (y + z)) (chi k) h := by
        refine N14_1.coordField_comp_on (chi k) (by rw [win_pts C.opn]; exact C.diff) (by rw [win_pts C.opn]; exact C.inj) (by rw [win_pts C.opn]; exact C.maps)
          (by rw [win_pts C.opn]; exact hcL.1.mono C.sub) ?_ ?_ ?_ ?_ ?_ ?_ h <;> rw [cap_pts]
        · exact hT.diff.comp (by fun_prop) s2
        · exact fun z hz w hw e => add_left_cancel (hT.inj (half_base (s2 z hz)) (half_base (s2 w hw)) e)
        · exact fun z hz => hT.maps (s2 z hz)
        · exact (cht_cont hT).comp (by fun_prop) s2
        · exact fun z hz => C.fac _ (base_mono hrR (half_base (s2 z hz)))
        · intro z hz
          have := C.arg _ (half_mono hrR (s2 z hz))
          dsimp only; rw [this]; ring
      rw [e]; exact h2) hx
  -- the three terms
  rw [C.clk0, min_eq_right (hlt x hxseg hx0).le, max_eq_left (hlt x hxseg hx0).le] at key
  have hωx := (C.clk x (hsg hxseg)).1
  have h1 := hL.bnk.last_sec hb01 hL.at_ hL.lap.side (r := ω x) ⟨hL.t0.trans hωx.1.le, hlt x hxseg hx0⟩
  have hxb : (x : ℂ) ∈ base R := seg_base (hsg hxseg)
  have h2 := tip_lift (σ := σ) (m := lapInt σ m) hR C.cht.pair C.cht.diff C.lift C.cht.diag C.real (by rw [C.zero, Complex.ofReal_im]) C.lim C.im hxb
    (Complex.ofReal_ne_zero.2 hx0)
  have h3 : ((x : ℝ) : ℂ).arg = σ.opp.select π 0 := by rw [hxs]; exact N65_3Fin.side_arg σ.opp (by linarith)
  rw [h3, C.zero, (C.clk x (hsg hxseg)).2, lapInt_cast] at h2
  have h4 : P.arg (ω x) b = a (ω x) b := rfl
  rw [h4, h1] at key
  have h5 : turn k σ.opp v P.offset = -(σ.sign * (2 * π * m)) - n * (2 * π) + σ.opp.select 0 π := by
    show (v - σ.opp.sign * lam k - offs k s n) / chi k + _ = _
    rw [hv]; unfold offs turnAngle
    field_simp; ring
  rw [h5] at key
  have hpi := Real.pi_pos
  have h6 : (n : ℝ) * (2 * π) = 0 := by
    cases σ <;> simp only [Side.sign, Side.opp, Side.select, reduceCtorEq, ite_true, ite_false] at key h2 ⊢ <;> linarith
  have h7 := (mul_eq_zero.1 h6).resolve_right (by positivity)
  exact_mod_cast h7

end IGBlueprint.Lib.N66_1Fin
