import IGBlueprint.Lib.N65_1FinArmWin
import IGBlueprint.Lib.N64_4FinSpt

/-!
# Node 65.1: the step `ArmStep`

`rdy_ae`: almost every fusion is good for both banks. `armStep : ArmStep`: at a contact of the bank with a real image, the line of the gap from a first point close
by contains the bank on both sides of the contact. It uses 35.3, 57.2 and 63.7; the antecedent 64.4 is not used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_4Fin (arr Spots orient_eq lapAt_lap lap_pos lap_sign toRight_real run_toRight)
open IGBlueprint.Side (orient)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd nlyr Str)
open IGBlueprint.Lib.N65_3Fin (to_signed)

variable {K : ℝ} {w : Word} {u : ℂ} {U : Set (Word × (Curve × HField))}

/-- **Almost every fusion is good.** -/
theorem rdy_ae (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hU : MarkSet (dual K) U) (t : Side) :
    ∀ᵐ g ∂w.field K, Rdy U (fusedAt K w g u) t := by
  obtain ⟨S, hS, -⟩ := N62_8Fin.rigidStep (N56_9Fin.flowing_dual hK.1)
  have h1 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => N64_4Fin.Known K s t (arr K s t (rootSigned K 0 h)) (N57_2Fin.rootBanks K s Complex.I h t) ∧
      ∀ j ≤ (arr K s t (rootSigned K 0 h)).turns, ∃ X, Str (dual K) S (nwrd (arr K s t (rootSigned K 0 h)) j) (nlyr (arr K s t (rootSigned K 0 h)) j)
        (nrun (arr K s t (rootSigned K 0 h)) j) X) fun s => by
    filter_upwards [to_signed hK s (N64_4Fin.known_ae h35 (N64_4Fin.rootLift_of h57) h63 hK s t), to_signed hK s (N65_3Fin.root_str h63 hK hS s t)] with h a1 a2
    refine ⟨?_, a2.2⟩
    show N64_4Fin.Known K s t _ (N56_9Fin.geometricBanks K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h) t)
    rw [N64_4Fin.seedI]; exact a1
  have h2 : ∀ᵐ g ∂w.field K, ∀ (σ : Side) (n j : ℕ) (x₁ q p₀ p p' r : ℚ) (m : ℚ × ℚ × ℚ) (α β : ℚ), |hn K σ n| < lam (dual K) → (0:ℝ) ≤ p₀ → (p₀:ℝ) ≤ p → (p:ℝ) < p' → (p':ℝ) < 1 →
      Evt K U (Fusion.side (fusedAt K w g u)) t j (hn K σ n) x₁ r q p₀ p p' (entry (fusedAt K w g u) m α β) (rootSigned K 0 (Fusion.unsigned (fusedAt K w g u))) := by
    refine ae_all_iff.2 fun σ => ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun x₁ => ae_all_iff.2 fun q => ae_all_iff.2 fun p₀ => ae_all_iff.2 fun p =>
      ae_all_iff.2 fun p' => ae_all_iff.2 fun r => ae_all_iff.2 fun m => ae_all_iff.2 fun α => ae_all_iff.2 fun β => ?_
    by_cases hc : |hn K σ n| < lam (dual K) ∧ (0:ℝ) ≤ p₀ ∧ (p₀:ℝ) ≤ p ∧ (p:ℝ) < p' ∧ (p':ℝ) < 1
    · filter_upwards [fus_evt h35 h63 hK hw hu hU hc.1 t j x₁ q p₀ p p' r hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 m α β] with g hg _ _ _ _ _ using hg
    · exact Eventually.of_forall fun g b1 b2 b3 b4 b5 => absurd ⟨b1, b2, b3, b4, b5⟩ hc
  have h3 : ∀ {ξ : SphereMap → ℝ}, AEMeasurable (fun g => ξ (outChart (fusedAt K w g u))) (w.field K) → ∀ᵐ g ∂w.field K, ∀ (j : ℕ) (x₁ r M a b : ℚ),
      (0:ℝ) < r → (0:ℝ) < a → (a:ℝ) ≤ b → (b:ℝ) < 1 →
      Mis (nmap (farr (fusedAt K w g u) t) j) (N65_3Fin.yr (farr (fusedAt K w g u) t) j) (ξ (outChart (fusedAt K w g u))) x₁ r M a b := fun {ξ} hξ => by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun x₁ => ae_all_iff.2 fun r => ae_all_iff.2 fun M => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hc : (0:ℝ) < r ∧ (0:ℝ) < a ∧ (a:ℝ) ≤ b ∧ (b:ℝ) < 1
    · filter_upwards [fus_mis h35 h63 hK hw hu t j hξ x₁ hc.1 M hc.2.1 hc.2.2.1 hc.2.2.2] with g hg _ _ _ _ using hg
    · exact Eventually.of_forall fun g b1 b2 b3 b4 => absurd ⟨b1, b2, b3, b4⟩ hc
  have h4 : ∀ᵐ g ∂w.field K, ∀ (σ : Side) (M' : ℕ) (α β : ℚ) (j : ℕ) (x₁ r M a b : ℚ), (0:ℝ) < r → (0:ℝ) < a → (a:ℝ) ≤ b → (b:ℝ) < 1 →
      Mis (nmap (farr (fusedAt K w g u) t) j) (N65_3Fin.yr (farr (fusedAt K w g u) t) j) (ge (outChart (fusedAt K w g u)) σ M' α β) x₁ r M a b :=
    ae_all_iff.2 fun σ => ae_all_iff.2 fun M' => ae_all_iff.2 fun α => ae_all_iff.2 fun β => h3 (ξ := fun f => ge f σ M' α β) (ge_aem h35 hK hw hu σ M' α β)
  have h5 : ∀ᵐ g ∂w.field K, ∀ (j : ℕ) (q : Side) (y : ℚ), (0:ℝ) < y → ∀ y' ∈ Shr (fusedAt K w g u),
      Fst (nmap (farr (fusedAt K w g u) t) j) (N65_3Fin.yr (farr (fusedAt K w g u) t) j) q y ≠ realPt y' := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun q => ae_all_iff.2 fun y => ?_
    by_cases hc : (0:ℝ) < y
    · filter_upwards [fus_fst h35 h63 hK hw hu t j q hc] with g hg _ using hg
    · exact Eventually.of_forall fun g b => absurd b hc
  filter_upwards [h1, h2, h3 (ξ := fun _ => 0) aemeasurable_const, h4, h5, fus_tip h35 h63 hK hw hu t] with g a1 a2 a3 a4 a5 a6
  exact ⟨a1.1, ⟨S, a1.2⟩, a2, a3, fun j σ M' α β => a4 σ M' α β j, a5, a6⟩

/-- The image of a genuine point of the bank is real. -/
theorem Rdy.img {d : Fusion} {t : Side} (H : Rdy U d t) {T v : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hv : (intrinsic d t).run T = realPt v) (hv0 : v ≠ 0) :
    ∃ y₀ : ℝ, coverOut Complex.I (realPt v) = realPt y₀ := by
  have h := H.known
  rw [← hv, ← seed_cov d t]
  by_cases hx : coverOut (-(farr d t).z⁻¹) ((intrinsic d t).run T) = realPt (farr d t).x
  · exact ⟨_, hx⟩
  obtain ⟨T', hT'⟩ := h.lift
  obtain ⟨Λ, g1, g2, g3, g4, g5, g6⟩ := N64_4Fin.exists_angle h.slit hT'
  have A : N64_4Fin.Ang (farr d t) Λ := ⟨g1, g2, g3, g4, g5, g6⟩
  obtain ⟨Θ, κ, TT⟩ := exists_theta h A H.rep
  obtain ⟨j, τ, x₀, y₁, C, e⟩ := exists_cnt h A H.rep TT hT hv hv0 hx
  exact ⟨y₁, e⟩

/-- **A contact before the foot has a positive number.** -/
theorem lap_before {d : Fusion} {e : Side} (hS : ∀ t, Spots d.K (Fusion.side d) t (intrinsic d t)) {T v : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hTb : T < beforeFoot d e)
    (hv : (intrinsic d (orient (Fusion.side d) e)).run T = realPt v) (hv0 : v ≠ 0) : 0 < (Fusion.side d).sign * coverLap v := by
  set s := Fusion.side d
  have hTI := Ioo_subset_Icc_self hT
  have hs0 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have hmem : realPt v ∈ (intrinsic d (orient s e)).trace := ⟨T, hTI, hv⟩
  rw [← lap_sign]
  refine lap_pos (lt_of_le_of_ne (not_lt.1 fun hp => ?_) (mul_ne_zero hs0 hv0))
  cases e with
  | left => exact (hS _).opp ((orient_eq s .left).2.2 rfl) v hp hmem
  | right =>
    have h1 := (hS _).own ((orient_eq s .right).1.2 rfl) v hp hmem
    have h2 : (rootedArm d .right).run T = realPt (s.sign * v) := by
      show ((intrinsic d (orient s .right)).map s.toRight).run T = _
      rw [run_toRight, hv, toRight_real]
    have h3 : (rootedArm d .right).run T ∈ lapAt '' Icc (-1) 0 := by
      rw [h2]
      exact ⟨coverLap (s.sign * v), by rw [lap_sign]; exact Ioo_subset_Icc_self h1, lapAt_lap (mul_ne_zero hs0 hv0)⟩
    exact absurd (N64_4Fin.firstTime_le hTI h3) (not_le.2 hTb)

/-- A piece of the arm in the half-plane of the cell. -/
theorem arm_piece {d : Fusion} {e : Side} (hc : ContinuousOn (fun x => coverOut Complex.I ((intrinsic d (orient (Fusion.side d) e)).run x)) (Icc 0 1)) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) :
    ((rootedArm d e).part p q).map (seen d) = ((intrinsic d (orient (Fusion.side d) e)).part p q).map (coverOut Complex.I) := by
  set Z := intrinsic d (orient (Fusion.side d) e)
  have hin : ∀ s ∈ Icc (0:ℝ) 1, p + (q - p) * s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hc2 : ContinuousOn (fun s : ℝ => coverOut Complex.I (Z.run (p + (q - p) * s))) (Icc 0 1) := hc.comp (by fun_prop) hin
  have hpt : ∀ x, seen d ((rootedArm d e).run x) = coverOut Complex.I (Z.run x) := fun x => by
    show coverOut Complex.I ((Fusion.side d).toRight ((Z.map (Fusion.side d).toRight).run x)) = _
    rw [run_toRight, N1_1.toRight_invol]
  have e1 : ((rootedArm d e).part p q).map (seen d) = Curve.ofFun fun s => seen d ((rootedArm d e).run (p + (q - p) * s)) :=
    N62_7Fin.map_ofFun (F := fun s => (rootedArm d e).run (p + (q - p) * s)) ((N17_2Window.continuous_run _).comp_continuousOn (by fun_prop))
      (hc2.congr fun s _ => hpt _)
  have e2 : (Z.part p q).map (coverOut Complex.I) = Curve.ofFun fun s => coverOut Complex.I (Z.run (p + (q - p) * s)) :=
    N62_7Fin.map_ofFun (F := fun s => Z.run (p + (q - p) * s)) ((N17_2Window.continuous_run _).comp_continuousOn (by fun_prop)) hc2
  rw [e1, e2]
  exact N1_2.ofFun_congr fun s _ => hpt _

end ArmS

open ArmS in
/-- **The contacts of the banks.** -/
theorem armStep : ArmStep := by
  intro h35 h57 h63 _ K w u hK hw hu U hU
  have h1 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => ∀ e, N64_4Fin.Spots K s e (N57_2Fin.rootBanks K s Complex.I h e))
    fun s => N64_4Fin.spotStep h35 (N64_4Fin.rootLift_of h57) h63 K s hK
  filter_upwards [h1, ae_all_iff.2 fun t => rdy_ae h35 h57 h63 hK hw hu hU t] with g hS hR
  intro d e
  have hS : ∀ t, N64_4Fin.Spots d.K (Fusion.side d) t (intrinsic d t) := hS
  have harm : N64_4Fin.Arm (rootedArm d e) := ((hS (N64_4Fin.orient (Fusion.side d) e)).mirrored).toArm
  refine ⟨harm, fun T hT hreal => ?_⟩
  set s := Fusion.side d with hs
  set t := N64_4Fin.orient s e with ht
  have H : Rdy U d t := hR t
  have hKd : narrow d.K := hK
  obtain ⟨x, hx0, hx, -, hnum⟩ := harm.contact hT.1
  have hs0 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have hss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  -- the contact of the bank
  have hv : (intrinsic d t).run T = realPt (s.sign * x) := by
    have h2 : (rootedArm d e).run T = s.toRight ((intrinsic d t).run T) := N64_4Fin.run_toRight _ _ _
    rw [hx] at h2
    rw [← N1_1.toRight_invol s ((intrinsic d t).run T), ← h2, N64_4Fin.toRight_real]
  have hv0 : s.sign * x ≠ 0 := mul_ne_zero hs0 hx0
  have hl := lap_before hS hT.1.1 hT.2 hv hv0
  have hnum' : s.sign * coverLap (s.sign * x) = (rootedArm d e).number T := by
    rw [N64_4Fin.lap_sign, ← mul_assoc, hss, one_mul]; exact hnum.symm
  have hseen : seen d ((rootedArm d e).run T) = coverOut Complex.I (realPt (s.sign * x)) := by
    show coverOut Complex.I (s.toRight ((rootedArm d e).run T)) = _
    rw [hx, N64_4Fin.toRight_real]
  -- its image is a real point
  obtain ⟨y₀, hy⟩ : ∃ y₀ : ℝ, coverOut Complex.I (realPt (s.sign * x)) = realPt y₀ := H.img hT.1.1 hv hv0
  have hyS : y₀ ∈ Shr d := by show outChart d (realPt y₀) ∈ range realPt; rw [← hy, ← hseen]; exact hreal
  obtain ⟨Λ, Θ, κ, j, τ, x₀, R, ψ, P⟩ := H.spot hT.1.1 hv hv0 hl hy hyS
  obtain ⟨S₀, hstr⟩ := H.str
  obtain ⟨X, hX⟩ := hstr j P.cnt.hj
  obtain ⟨b0, b2, R₁, hR₁, hF⟩ := P.cnt.flat hKd H.known hl P.ne hX
  have hb : forwardGap d e ((rootedArm d e).number T) = gp d.K s t ⌊s.sign * coverLap (s.sign * x)⌋ := by
    rw [hnum']
    unfold forwardGap gp N64_4Fin.mt
    cases e with
    | left =>
      have : t ≠ s := fun h' => by have := ((N64_4Fin.orient_eq s .left).1).1 h'; exact absurd this (by decide)
      rw [ite_eq_right this]; show (_ - (1/2) : ℝ) * _ = _; congr 1; ring
    | right =>
      have : t = s := by rw [ht]; exact ((N64_4Fin.orient_eq s .right).1).2 rfl
      rw [ite_eq_left this]; show (_ - (0:ℝ)) * _ = _; congr 1; ring
  obtain ⟨n, hn1, hn2⟩ := gap_hn hKd s t (Int.floor_nonneg.2 hl.le) b0 b2
  intro b
  have hbb : b = gp d.K s t ⌊s.sign * coverLap (s.sign * x)⌋ := hb
  rw [hbb]
  refine ⟨b0, b2, y₀, hseen.trans hy, fun ε hε => H.acc P hyS hε, fun ε hε => ?_⟩
  obtain ⟨α, β, hαβ, hsub, hξ⟩ := H.window hKd P hv hy hyS hn1 hn2 hR₁ hF hT.2 hε
  refine ⟨α, β, hαβ, hsub, fun ξ hξ' => ?_⟩
  obtain ⟨ρ, hρ, D, h2, h3, p, hp, q, hq, h4⟩ := hξ ξ hξ'
  refine ⟨ρ, hρ, D, h2, h3, p, hp, q, hq, ?_⟩
  have hc := H.known.proj
  rw [seed_cov] at hc
  have hq1 : beforeFoot d e ≤ 1 := by
    cases e with
    | left => exact le_rfl
    | right => exact (N64_4Fin.firstTime_mem _ _).2
  rw [arm_piece hc hp.1.le (hp.2.le.trans hq.1.le) (hq.2.trans hq1)]
  exact h4

end IGBlueprint.Lib.N65_1Fin
