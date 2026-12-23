import IGBlueprint.Lib.N72_8FinTlgRun
import IGBlueprint.Lib.N72_8FinTlgGrm
import IGBlueprint.Lib.N72_8FinTlgBnk
import IGBlueprint.Lib.N72_8FinRidMrk
import IGBlueprint.Lib.N72_8FinRidUni
import IGBlueprint.Lib.N62_8FinDetFld
import IGBlueprint.Lib.N62_8FinStBnk

/-!
# Node 72.8, `Tsn.LocalGo`: the two restarts at a common landing

`Tip`: the strand of `X` lands on the line at the time `r` near a point of `J`, and the strand of `Y` at the time `r'` at the image. `Tip.germ`: the map between the two
restarted half-planes is a real conformal germ. `Tip.field`: in it the restarted fields agree up to a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_plate zip_bd zip_lift zip_eq)
open IGBlueprint.Lib.N62_8Fin (cap_pts)
open IGBlueprint.Lib.N72_8Fin.Tsn (Match)
open QuantumZipper (Hbar)

/-- **The two strands at a common landing.** -/
structure Tip (Φ : ℂ → ℂ) (W : Set ℂ) (J : Set ℝ) (w v : Word) (X Y : Stage) (s : Side) (r r' : ℝ≥0) (κ : ℝ) : Prop where
  rX : Reg w X
  rY : Reg v Y
  oX : w.ordered
  oY : v.ordered
  landX : ∃ m, X.landingEnd w s m r
  landY : ∃ m, Y.landingEnd v s m r'
  pos : 0 < κ
  cap : ∀ z ∈ Hbar, ‖z‖ ≤ 2 * κ → zipMap X r z ∈ W ∪ Complex.ofReal '' J ∧ (0 < (zipMap X r z).im → zipMap X r z ∈ W) ∧
    ((zipMap X r z).im = 0 → (zipMap X r z).re ∈ J ∧ (zipMap X r z).re ∈ s.ray)
  tip : Φ (X.η r) = Y.η r'
  back : ∀ u ≤ r, ∀ z ∈ Hbar, ‖z‖ ≤ 2 * κ → zipMap X r z = X.η u → ∃ u' ≤ r', Φ (X.η u) = Y.η u'
  off : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ 2 * κ → ∀ u' ≤ r', Φ (zipMap X r z) ≠ Y.η u'

/-- The cap in the plane of `X`. -/
def capX (X : Stage) (r : ℝ≥0) (κ : ℝ) (z : ℂ) : ℂ := zipMap X r ((κ : ℂ) * z)

variable {Φ : ℂ → ℂ} {W : Set ℂ} {J : Set ℝ} {w v : Word} {X Y : Stage} {s : Side} {r r' : ℝ≥0} {κ k : ℝ} {g h : HField} {α : ℂ → ℝ}

theorem scale_mem (hκ : 0 < κ) {z : ℂ} (hz : z ∈ closure (halfDisk 2)) : (κ : ℂ) * z ∈ Hbar ∧ ‖(κ : ℂ) * z‖ ≤ 2 * κ := by
  have h3 : z ∈ closedBall (0 : ℂ) 2 := closure_minimal (fun z hz => ball_subset_closedBall hz.2) isClosed_closedBall hz
  have h4 : 0 ≤ z.im := closure_minimal (fun z hz => (show (0 : ℝ) < z.im from hz.1).le) (isClosed_le continuous_const Complex.continuous_im) hz
  rw [mem_closedBall_zero_iff] at h3
  refine ⟨?_, ?_⟩
  · show 0 ≤ ((κ : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hκ.le h4
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, mul_comm 2]; exact mul_le_mul_of_nonneg_left h3 hκ.le

theorem scale_up (hκ : 0 < κ) {z : ℂ} (hz : z ∈ halfDisk 2) : (κ : ℂ) * z ∈ H := by
  show 0 < ((κ : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hκ hz.1

namespace Tip

variable (P : Tip Φ W J w v X Y s r r' κ)
include P

theorem posX : 0 < r := by obtain ⟨m, hm⟩ := P.landX; exact land_pos P.rX hm
theorem ltX : (r : ℝ≥0∞) < X.life := by obtain ⟨m, hm⟩ := P.landX; exact hm.1
theorem posY : 0 < r' := by obtain ⟨m, hm⟩ := P.landY; exact land_pos P.rY hm
theorem ltY : (r' : ℝ≥0∞) < Y.life := by obtain ⟨m, hm⟩ := P.landY; exact hm.1

theorem capX_up {z : ℂ} (hz : z ∈ halfDisk 2) : capX X r κ z ∈ H ∧ capX X r κ z ∈ W := by
  have h1 : 0 < (capX X r κ z).im := (zip_plate P.rX P.posX P.ltX.le).up (scale_up P.pos hz)
  obtain ⟨h2, h3⟩ := scale_mem P.pos (subset_closure hz)
  exact ⟨h1, (P.cap _ h2 h3).2.1 h1⟩

theorem capX_cont : ContinuousOn (capX X r κ) (closure (halfDisk 2)) :=
  (zip_plate P.rX P.posX P.ltX.le).cont.comp (by fun_prop) fun _ hz => (scale_mem P.pos hz).1

theorem capX_diff : DifferentiableOn ℂ (capX X r κ) (halfDisk 2) :=
  (zip_plate P.rX P.posX P.ltX.le).hol.comp (by fun_prop) fun _ hz => scale_up P.pos hz

theorem capX_inj : InjOn (capX X r κ) (halfDisk 2) := fun _ hz _ hz' e =>
  mul_left_cancel₀ (by exact_mod_cast P.pos.ne') ((zip_plate P.rX P.posX P.ltX.le).inj (scale_up P.pos hz) (scale_up P.pos hz') e)

/-- **The germ between the restarted half-planes.** -/
theorem germ (M : Match k w v g h Φ α W J) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 2) ∧ InjOn G (ball 0 2) ∧ G 0 = 0 ∧ MapsTo G (halfDisk 2) H ∧
      (∀ x : ℝ, |x| < 2 → (G x).im = 0 ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re) ∧ ∀ z ∈ N62_8Fin.base 2, zipMap Y r' (G z) = Φ (capX X r κ z) := by
  obtain ⟨m, hm⟩ := P.landX
  obtain ⟨m', hm'⟩ := P.landY
  have hP := zip_plate P.rX P.posX P.ltX.le
  have hzero : capX X r κ 0 = X.η r := by unfold capX; rw [mul_zero]; exact N62_8Fin.zip_zero P.rX P.posX P.ltX
  have hcapim : ∀ z ∈ closure (halfDisk 2), 0 ≤ (capX X r κ z).im := fun z hz => hP.maps (scale_mem P.pos hz).1
  have hmem : ∀ z ∈ closure (halfDisk 2), capX X r κ z ∈ W ∪ Complex.ofReal '' J ∧ (0 < (capX X r κ z).im → capX X r κ z ∈ W) ∧
      ((capX X r κ z).im = 0 → (capX X r κ z).re ∈ J ∧ (capX X r κ z).re ∈ s.ray) := fun z hz => P.cap _ (scale_mem P.pos hz).1 (scale_mem P.pos hz).2
  have hre : ∀ {z : ℂ}, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun h => Complex.ext (by simp) (by simp [h])
  have hray : ∀ x : ℝ, x ∈ s.ray → |x| = s.sign * x := fun x hx => by
    have h2 : 0 < s.sign * x := hx
    cases s <;> simp only [Side.sign, one_mul, neg_mul, neg_pos] at h2 ⊢
    · exact abs_of_neg h2
    · exact abs_of_pos h2
  obtain ⟨G, g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := exists_germ (a := Y) (w := v) (s := s) (T := fun z => Φ (capX X r κ z)) P.oY P.rY.gen P.rY.fr.1 P.rY.zero P.rY.tr hm'
    (M.cont.comp P.capX_cont fun z hz => (hmem z hz).1)
    (fun z hz z' hz' e => P.capX_inj hz hz' (M.inj (Or.inl (P.capX_up hz).2) (Or.inl (P.capX_up hz').2) e))
    (M.diff.comp P.capX_diff fun z hz => (P.capX_up hz).2) (fun z hz => M.maps (P.capX_up hz).2)
    (by show Φ (capX X r κ 0) = _; rw [hzero, P.tip])
    (fun x hx h2 => by
      obtain ⟨y, -, e⟩ := bank_beyond P.rX P.oX hm (x := κ * (s.sign * x)) (mul_pos P.pos hx)
      have e1 : capX X r κ x = y := by
        rw [← e]; unfold capX
        congr 1
        rw [← Complex.ofReal_mul]; congr 1
        rw [mul_left_comm, ← mul_assoc s.sign, sign_sq, one_mul]
      have h3 := (hmem x (N36_1Fin.real_mem_cap (abs_le.1 h2))).2.2 (by rw [e1, Complex.ofReal_im])
      rw [e1, Complex.ofReal_re] at h3
      show (Φ (capX X r κ x)).im = 0
      rw [e1]; exact (M.real y h3.1).1)
    (fun x hx h2 => by
      have hz := N36_1Fin.real_mem_cap (abs_le.1 h2)
      have hx' : κ * x ∈ s.opp.ray := by
        show 0 < s.opp.sign * (κ * x)
        rw [mul_left_comm]; exact mul_pos P.pos hx
      have e0 : capX X r κ x = zipMap X r ((κ * x : ℝ) : ℂ) := by unfold capX; rw [Complex.ofReal_mul]
      rcases zip_bd P.rX P.posX P.ltX.le s.opp hx' with ⟨u, hu, h3⟩ | ⟨y, hy, h3⟩
      · obtain ⟨u', hu', e⟩ := P.back u hu.2 _ (scale_mem P.pos hz).1 (scale_mem P.pos hz).2 (by rw [← Complex.ofReal_mul]; exact h3.symm)
        exact ⟨u', hu', by rw [← e]; show Φ (X.η u) = Φ (capX X r κ x); rw [e0, h3]⟩
      · exfalso
        have h4 := ((hmem x hz).2.2 (by rw [e0, h3, Complex.ofReal_im])).2
        rw [e0, h3, Complex.ofReal_re] at h4
        have h5 : 0 < s.sign * y := h4
        have h6 : 0 < s.opp.sign * y := hy
        rw [opp_sign] at h6; linarith)
    (fun z hz u hu e => P.off _ (scale_up P.pos hz) (scale_mem P.pos (subset_closure hz)).2 u hu e)
    (fun z hz h0 => by
      have h1 : (capX X r κ z).im = 0 := by
        rcases (hcapim z hz).lt_or_eq with h1 | h1
        · exact absurd h0 (show 0 < (Φ _).im from M.maps ((hmem z hz).2.1 h1)).ne'
        · exact h1.symm
      obtain ⟨h2, h3⟩ := (hmem z hz).2.2 h1
      have h3' : 0 < s.sign * (capX X r κ z).re := h3
      have hne : (capX X r κ z).re ≠ 0 := fun h => by rw [h, mul_zero] at h3'; exact lt_irrefl _ h3'
      have h4 := M.marks _ h2 hne
      have h5 := M.real _ h2
      rw [hre h1] at h4 h5
      refine ⟨h4.2, ?_⟩
      show 0 < s.sign * (Φ (capX X r κ z)).re
      cases s <;> simp only [Side.sign, one_mul, neg_mul, Left.neg_pos_iff] at h3' ⊢
      · exact h5.2.2.2.1 h3'
      · exact h5.2.2.1.1 h3')
  refine ⟨G, g1, g2, g3, g4, g5, fun z hz => ?_⟩
  unfold zipMap
  rw [g6 z hz]; rfl

/-- **The restarted fields** agree in the germ up to a constant. -/
theorem field (M : Match k w v g h Φ α W J) {A B : Stage} (RA : N43_1Fin.Rst X A r) (RB : N43_1Fin.Rst Y B r') {G ϑ : ℂ → ℂ} (g1 : DifferentiableOn ℂ G (ball 0 2)) (g2 : InjOn G (ball 0 2))
    (g4 : MapsTo G (halfDisk 2) H) (g6 : ∀ z ∈ N62_8Fin.base 2, zipMap Y r' (G z) = Φ (capX X r κ z)) (t1 : ContinuousOn ϑ (halfDisk 2)) (t2 : ∀ z ∈ halfDisk 2, Complex.exp (ϑ z) = deriv G z) :
    ∃ c : ℝ, coordField (hCap 2) (fun z => (κ : ℂ) * z) (fun _ => ((Real.log κ : ℝ) : ℂ).im) (chi k) (X.active k g r) =
      coordField (hCap 2) G (fun z => (ϑ z).im) (chi k) (shift (Y.active k h r') c) := by
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have hho : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hb : ∀ z ∈ halfDisk 2, z ∈ N62_8Fin.base 2 := fun z hz => ⟨(show (0 : ℝ) < z.im from hz.1).le, mem_ball_zero_iff.1 hz.2⟩
  have hpW : points (win W) = W := M.opn.interior_eq
  -- the cap of `X`
  obtain ⟨p1, p2⟩ := zip_lift P.rX P.ltX.le
  set ψ : ℂ → ℝ := fun z => zipArg X r ((κ : ℂ) * z) with hψ
  have c1 : ContinuousOn ψ (halfDisk 2) := p1.comp (by fun_prop) fun z hz => scale_up P.pos hz
  have ds : ∀ z : ℂ, HasDerivAt (fun z => (κ : ℂ) * z) κ z := fun z => by simpa using (hasDerivAt_id z).const_mul (κ : ℂ)
  have hdz : ∀ z ∈ halfDisk 2, HasDerivAt (zipMap X r) (deriv (zipMap X r) ((κ : ℂ) * z)) ((κ : ℂ) * z) := fun z hz =>
    ((zip_plate P.rX P.posX P.ltX.le).hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (scale_up P.pos hz))).hasDerivAt
  have ea : ArgOf 0 (κ : ℂ) := by
    have h1 : ArgOf 0 ((κ : ℂ) * cis 0) := N49_1Fin.argOf_pos P.pos
    rwa [show cis 0 = 1 by simp [cis], mul_one] at h1
  have c2 : ∀ z ∈ halfDisk 2, ArgOf (ψ z) (deriv (capX X r κ) z) := fun z hz => by
    have h1 : deriv (capX X r κ) z = deriv (zipMap X r) ((κ : ℂ) * z) * κ := ((hdz z hz).comp z (ds z)).deriv
    rw [h1]
    have := N27_3Fin.argOf_mul (p2 _ (scale_up P.pos hz)) ea
    rwa [add_zero] at this
  obtain ⟨n, hn⟩ := N62_8Fin.cap_active (T := capX X r κ) (G := fun z => (κ : ℂ) * z) (ϑ := fun _ => ((Real.log κ : ℝ) : ℂ)) (ψ := ψ) (k := k) RA g (by fun_prop)
    (fun z _ z' _ e => mul_left_cancel₀ hκ0 e) (fun z hz => scale_up P.pos hz) continuousOn_const
    (fun z _ => by rw [(ds z).deriv, ← Complex.ofReal_exp, Real.exp_log P.pos]) (fun z hz => zip_eq P.rX P.ltX.le (scale_up P.pos hz)) c1 c2
  -- the cap of `Y`
  have cW : ∀ z ∈ halfDisk 2, capX X r κ z ∈ W := fun z hz => (P.capX_up hz).2
  have c3 : ContinuousOn (fun z => ψ z + α (capX X r κ z)) (halfDisk 2) := c1.add (M.lift.1.comp P.capX_diff.continuousOn cW)
  have c4 : ∀ z ∈ halfDisk 2, ArgOf (ψ z + α (capX X r κ z)) (deriv (fun z => Φ (capX X r κ z)) z) := fun z hz => by
    have h1 : HasDerivAt Φ (deriv Φ (capX X r κ z)) (capX X r κ z) := (M.diff.differentiableAt (M.opn.mem_nhds (cW z hz))).hasDerivAt
    have h2 : HasDerivAt (capX X r κ) (deriv (capX X r κ) z) z := (P.capX_diff.differentiableAt (hho.mem_nhds hz)).hasDerivAt
    have h3 : deriv (fun z => Φ (capX X r κ z)) z = deriv Φ (capX X r κ z) * deriv (capX X r κ) z := (h1.comp z h2).deriv
    rw [h3, add_comm]; exact N27_3Fin.argOf_mul (M.lift.2 _ (cW z hz)) (c2 z hz)
  obtain ⟨n', hn'⟩ := N62_8Fin.cap_active (T := fun z => Φ (capX X r κ z)) (G := G) (ϑ := ϑ) (ψ := fun z => ψ z + α (capX X r κ z)) (k := k) RB h (g1.mono fun z hz => hz.2)
    (g2.mono fun z hz => hz.2) g4 t1 t2 (fun z hz => by rw [← g6 z (hb z hz)]; exact zip_eq P.rY P.ltY.le (g4 hz)) c3 c4
  -- the two fields in the plane
  have hp : points (hCap 2) = halfDisk 2 := cap_pts 2
  have e1 : coordField (hCap 2) (capX X r κ) ψ (chi k) g = coordField (hCap 2) (fun z => Φ (capX X r κ z)) (fun z => ψ z + α (capX X r κ z)) (chi k) h := by
    have hWH : win W ≤ hWin := by show points _ ⊆ points hWin; rw [hpW]; exact M.up
    rw [← N14_1.coordField_restrict_ambient hWH (chi k) (by rw [hp]; exact P.capX_diff) (by rw [hp]; exact P.capX_inj) (by rw [hp, hpW]; exact cW) (by rw [hp]; exact c1) g, M.fld]
    exact N14_1.coordField_comp_on (chi k) (by rw [hpW]; exact M.diff) (by rw [hpW]; exact M.inj.mono subset_union_left) (by rw [hpW]; exact fun z hz => M.maps hz)
      (by rw [hpW]; exact M.lift.1) (by rw [hp]; exact P.capX_diff) (by rw [hp]; exact P.capX_inj) (by rw [hp, hpW]; exact cW) (by rw [hp]; exact c1) (fun _ _ => rfl) (fun _ _ => add_comm _ _) h
  rw [hn, hn'] at e1
  -- the turns are constants
  have k1 : ∀ {F : ℂ → ℂ} {β : ℂ → ℝ} {f : HField} (q : ℝ), DifferentiableOn ℂ F (halfDisk 2) → InjOn F (halfDisk 2) → MapsTo F (halfDisk 2) H → ContinuousOn β (halfDisk 2) →
      coordField (hCap 2) F (fun z => β z + q) (chi k) f = shift (coordField (hCap 2) F β (chi k) f) (-chi k * q) := fun {F β f} q a1 a2 a3 a4 => by
    unfold coordField
    rw [← N28_2P3.pullAdd_const (by rw [hp]; exact a1) (by rw [hp]; exact a2) (by rw [hp]; exact a3) (by rw [hp]; exact continuousOn_const.mul a4)]
    congr 1; funext z; ring
  rw [k1 _ (by fun_prop) (fun z _ z' _ e => mul_left_cancel₀ hκ0 e) (fun z hz => scale_up P.pos hz) continuousOn_const,
    k1 (β := fun z => (ϑ z).im) _ (g1.mono fun z hz => hz.2) (g2.mono fun z hz => hz.2) g4 (Complex.continuous_im.comp_continuousOn t1)] at e1
  refine ⟨-chi k * (n' * fullTurn) - -chi k * (n * fullTurn), ?_⟩
  have e2 := congrArg (fun F => shift F (-(-chi k * (n * fullTurn)))) e1
  simp only [N21_2Fin.shift_shift] at e2
  rw [add_neg_cancel, N21_2Fin.shift_zero] at e2
  rw [e2]
  unfold coordField
  rw [N21_2.pullAdd_shift_window (by rw [hp]; exact g1.mono fun z hz => hz.2) (by rw [hp]; exact g2.mono fun z hz => hz.2) (by rw [hp]; exact g4)
    (by rw [hp]; exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn t1))]
  rfl

end Tip

end IGBlueprint.Lib.N72_8Fin.Tlg
