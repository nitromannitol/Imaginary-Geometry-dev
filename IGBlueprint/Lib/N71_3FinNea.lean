import IGBlueprint.Lib.N71_3FinRay

/-!
# Node 71.3: `NearStep`

`opp_sht`: the two walls of a plane field, in the opposite order. `opp_ae`: near the target the bank `R` is a sheet of the wall `up` (angle `3π/2`) and the bank
`L` a sheet of the wall `lo` (angle `π/2`) of one plane field, and the ray of angle zero is the line of the angle `π`. `nearStep`: the step.
The input is `N56_9Fin.Used66_3`, a part of 66.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N71_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd pos)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N69_1Fin
open IGBlueprint.Lib.N69_4Fin (Lgc Sht lgc_of pre_trans zero_of)

variable {K : ℝ} {u : ℂ} {a c : Passage}

/-- The two lines in the opposite order. -/
theorem opp_sht (S : Sht a c) : Sht c (trn 1 a) := by
  have hi : ∀ {z w : ℂ}, deck 1 z = deck 1 w → z = w := fun h => by simpa [deck] using h
  refine ⟨S.lc, N29_2.properLine_deck S.la 1, S.h2, N40_4Fin.below_shift S.la S.lc S.h1 1, fun x₁ x₂ hx => ?_, fun x₁ x₂ hx => ?_⟩
  · obtain ⟨x, h, h1, h2⟩ := S.frc x₁ x₂ hx
    refine ⟨x, h, h2, ?_⟩
    rintro ⟨r, hr⟩
    refine h1 ⟨r, ?_⟩
    rw [← hr]; show _ = deck (-1) (deck 1 (a.pos r)); rw [dkk, neg_add_cancel, dk0]
  · obtain ⟨x, h, h1, h2⟩ := S.fra x₁ x₂ hx
    refine ⟨x, h, ?_, ?_⟩
    · rintro ⟨r, hr⟩
      refine h2 ⟨r, ?_⟩
      show deck (-1) (c.pos r) = _
      rw [hr]; show deck (-1) (deck 1 (a.pos x)) = _; rw [dkk, neg_add_cancel, dk0]
    · rintro ⟨r, hr⟩
      exact h1 ⟨r, hi hr⟩

theorem trn_add (m n : ℤ) : trn m (trn n a) = trn (m + n) a := by
  unfold trn; congr 1; exact funext fun _ => dkk _ _ _

/-- What is used of a plane field `x` with the walls `lo` and `up`. -/
structure Pl (K : ℝ) (x : WPField (sd (dual K)).r) : Prop where
  mid : Mid (lo K x) (up K x) (md K π x)
  sht : Sht (lo K x) (up K x)
  elo : ∀ r, Complex.exp ((lo K x).pos r) = (ryO K (π/2) x).η r
  eup : ∀ r, Complex.exp ((up K x).pos r) = (ryO K (3*π/2) x).η r
  emd : ∀ r, Complex.exp (md K π x r) = (ryO K π x).η r
  cpt : ∀ U, IsComp ((lo K x).gapRegion (up K x)) U → IsCompact (closure U)
  con : ∀ B : ℝ, ∃ z ∈ range (lo K x).pos ∩ range (up K x).pos, z.re < B

theorem pl_ae (hK : narrow K) : ∀ᵐ x ∂wpField (sd (dual K)).r, Pl K x := by
  have hπ := Real.pi_pos
  have hθ : π ∈ strictAngles := ⟨by linarith, by linarith⟩
  obtain ⟨Gc, hGc, hl⟩ := held_law hK.1 hθ
  filter_upwards [plane_ae (u := Complex.I) (Tq := univ) hK hθ (Eventually.of_forall fun _ => mem_univ _) hGc (hl.mono fun g a => ⟨a.1, a.2.1⟩),
    N40_4Fin.shapeStep K _ (N69_4Fin.seed_sector hK)] with x P a4
  refine ⟨P.pg.mid, P.sht, P.elo, P.eup, P.emd, fun U hU => ?_, (a4.2.2.2.2.2.2 hK.2).1.1⟩
  obtain ⟨j, -, -, -, h⟩ := P.pg.lens U hU
  exact h

/-- **The banks near the target in the opposite order.** -/
theorem opp_ae (h66 : Used66_3) {w : Word} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∃ (x : WPField (sd (dual K)).r) (n : ℤ) (b T T' : ℝ) (κ : Side → ℝ → ℝ), Pl K x ∧
      Grm u (geometricBanks K w u g) (fullLift K w u g) (trn n (up K x)) (trn n (trn 1 (lo K x))) 0 b T T' κ ∧
      Goes (dual K) π (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (ryO K π x) := by
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  have hF := N40_2Rep.planeVersion_spec (N28_4Fin.good hk) hk.2
  have hA := near2 hk (N47_2Fin.outerSteps_valid K w) (ctr_mem hu) (pl_ae hK) hF (A := {-π/2, π/2, π}) (by simp) 0
  have hrσ : (sd (dual K)).r = 2 * π * (sd (dual K)).σ := N29_11Fin.sd_r hk
  filter_upwards [N65_4Fin.out_ae w hA, (h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2] with g hg h1 h2
  obtain ⟨x, hx, -, hr⟩ := hg
  obtain ⟨-, hX, -, -, hO⟩ := h1.1
  have g1 : Goes (dual K) (-π/2) (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (ryO K (3*π/2) x) := by
    have h := hr (-π/2) (by simp)
    have e : shift x.rep (-π/2 * (sd (dual K)).σ + 0) = shift (shift x.rep (3*π/2 * (sd (dual K)).σ)) (((-1 : ℤ) : ℝ) * (sd (dual K)).r) := by
      rw [N25_2Pin.shift_shift]; congr 1; push_cast; linear_combination hrσ
    rw [e, N28_4Fin.reduce_shift_int] at h
    exact h
  have g2 : Goes (dual K) (π/2) (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (ryO K (π/2) x) := by
    have h := hr (π/2) (by simp); rwa [add_zero] at h
  have g3 : Goes (dual K) π (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (ryO K π x) := by
    have h := hr π (by simp); rwa [add_zero] at h
  set Z := geometricBanks K w u g with hZ
  have key : ∀ (s : Side) (L : ℝ → ℂ) (e : PlaneRay), ProperLine L → (∀ r, Complex.exp (L r) = e.η r) →
      Goes (dual K) s.θ (w.outerSteps K) (ctr u) (centeredOut (dual K) g) e → ∃ E₀ m T κ, Lgc u (Z s) L E₀ m T κ := fun s L e hL he hg => by
    obtain ⟨E₀, y, y1, y2⟩ := hg
    have hsub : (Z s).trace ⊆ Z.closed := fun z hz => N66_1Fin.rim_closed Z (by cases s; exacts [Or.inl hz, Or.inr hz])
    have hst := h2 s
    unfold outwardArrival Arrival.stem at hst
    simp only [add_sub_cancel_right] at hst
    have hp : (halfPath (dual K) s.θ (w.outerSteps K) (ctr u) (centeredOut (dual K) g)).Prefix ((Z s).map (coverOut u)) :=
      ⟨_, N4_1.firstTime_mem _ _, hst⟩
    have hpr := prj_eq (v := ctr u) he
    rw [hpr] at y1
    obtain ⟨y', hy'⟩ : ∃ y' : Trk (fun r => ctr u + Complex.exp (L r)) (ctr u) E₀, y'.crv = y.crv := by
      clear y2; revert y; rw [hpr]; exact fun y => ⟨y, rfl⟩
    obtain ⟨m, T, κ, h1, -⟩ := lgc_of hu (hO.1.1.1 s).1 (((hO.1.1.1 s).2.1).trans hX) (hsub.trans hO.1.2.2.1)
      ((N66_1Fin.out_cont hu).comp_continuousOn (hO.2.1.mono hsub)) y' (fun _ => rfl) hL.cont hL.inj y1 (pre_trans (hy' ▸ y2) hp)
    exact ⟨E₀, m, T, κ, h1⟩
  have t1 : Side.right.θ = -π/2 := by simp [Side.θ, Side.sign]
  have t2 : Side.left.θ = π/2 := by simp [Side.θ, Side.sign]
  have S0 := opp_sht hx.sht
  obtain ⟨E₁, n, T₁, κ₁, k1⟩ := key .right _ _ S0.la hx.eup (t1 ▸ g1)
  obtain ⟨E₂, m, T₂, κ₂, k2⟩ := key .left (trn 1 (lo K x)).pos _ S0.lc (fun r => (N29_5Fin.exp_deck 1 _).trans (hx.elo r)) (t2 ▸ g2)
  have j1 : Lgc u (Z .right) (trn n (up K x)).pos E₁ 0 T₁ κ₁ := { k1 with eq := fun t ht => (k1.eq t ht).trans (dk0 _).symm }
  have j2 : Lgc u (Z .left) (trn n (trn 1 (lo K x))).pos E₂ (m - n) T₂ κ₂ :=
    { k2 with eq := fun t ht => (k2.eq t ht).trans (by show _ = deck (m - n) (deck n _); rw [dkk, sub_add_cancel]) }
  have S := S0.turn n
  have hm : m - n = 0 := zero_of (E := fun s => s.select E₂ E₁) (T := fun s => s.select T₂ T₁) (κ := fun s => s.select κ₂ κ₁) hu hO hX S j1 j2
  rw [hm] at j2
  obtain ⟨b, T, T', -, G⟩ := grm_of (E := fun s => s.select E₂ E₁) (T := fun s => s.select T₂ T₁) (κ := fun s => s.select κ₂ κ₁) hu hO S j1 j2 0
  exact ⟨x, n, b, T, T', _, hx, G, g3⟩

theorem deck_homeo (n : ℤ) (S : Set ℂ) : deck n '' S = Homeomorph.addRight (fullTurn * n * Complex.I) '' S := rfl

/-- **The picture near the target.** -/
theorem nearStep : NearStep := by
  intro h66 u hu
  have hK : narrow 6 := ⟨by norm_num, by norm_num⟩
  have hw : Word.bare.branching 6 := N36_2Fin.bare_branching hK.1
  filter_upwards [opp_ae h66 hK hw hu, ray_ae hu, (h66 6 .bare u hK hw hu).1.2.2] with g ⟨x, n, b, T, T', κ, hx, G, hg⟩ h2 h3
  obtain ⟨hlift, hX, -, -, hO⟩ := h3.1
  have ec : trn n (trn 1 (lo 6 x)) = trn (n + 1) (lo 6 x) := trn_add _ _
  have ea : trn 1 (trn n (up 6 x)) = trn (n + 1) (up 6 x) := by rw [trn_add, add_comm]
  have hla := hx.sht.la
  have hlc := hx.sht.lc
  refine ⟨_, _, deck (n + 1) ∘ md 6 π x, b, T, T', κ, G, hX, ?_, ?_, fun U hU => ?_, fun B => ?_, ?_⟩
  · have e1 : (fullLift 6 .bare u g).map (coverDisk u) = radialPath 6 .bare u g := hlift.2.2.2.2.2
    rw [← e1, N54_1Fin.trace_map_on hlift.2.2.2.2.1, hO.1.2.1]
    exact image_mono (N66_3Fin.fill_sup _)
  · rw [ec, ea]; exact hx.mid.trn hla hlc (n + 1)
  · rw [ec, ea] at hU
    have h := comp_trn (N29_2.properLine_deck hla (n+1)) (N29_2.properLine_deck hlc (n+1)) (-(n+1)) hU
    have e0 : ∀ a : Passage, trn (-(n+1)) (trn (n+1) a) = a := fun a => by
      rw [trn_add, neg_add_cancel]; unfold trn; congr 1; exact funext fun _ => dk0 _
    rw [e0, e0] at h
    have h4 := hx.cpt _ h
    rw [deck_homeo, ← Homeomorph.image_closure, Homeomorph.isCompact_image] at h4
    exact h4
  · obtain ⟨z, ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩, hB⟩ := hx.con B
    rw [ec, ea]
    exact ⟨deck (n+1) z, ⟨⟨r, congrArg (deck (n+1)) hr⟩, ⟨r', congrArg (deck (n+1)) hr'⟩⟩, by rwa [N69_4Fin.deck_re]⟩
  · exact h2 _ _ hg fun r => (N29_5Fin.exp_deck (n+1) _).trans (hx.emd r)

end IGBlueprint.Lib.N71_3Fin
