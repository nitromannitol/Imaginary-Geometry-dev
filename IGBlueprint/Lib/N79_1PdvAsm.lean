import IGBlueprint.Lib.N79_1PdvStp
import IGBlueprint.Lib.N79_1StyCpl
import IGBlueprint.Lib.N79_1FedSndWin
import IGBlueprint.Lib.N79_1FedPtcTop

/-!
# Second line of node 79.1: `LateDoorAt true κ` from its seven pieces

`lateDoorAt_of_parts`: the proof of `N79_1FedPtcTop.lateDoorS_of_parts` for the word with three marks. New here: `door_sideT`, `side_agreeT` (the side of the wall from the arc `OnPast k`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pdv

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPtc
open IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedSnf IGBlueprint.Lib.N79_1Sty
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Edge (rot injective_rot)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.Lib.N24_2Fin (pc pd pd_pc cod Rm Rm_eq Gp)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

attribute [local instance] N22_1Fin.fldStd

open IGBlueprint.Lib.N79_1Fed.Taf (line_time)

variable {p : PairParameters} {I : AnnularCut} {x κ : ℝ} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {c ε : ℚ} {b : ℚ≥0} {f : ℂ → ℂ} {a : ℂ → ℝ} {val : ℝ}

/-! ### Small lemmas for the second word -/

section
variable {r r' : Radial} {A : Curve} {s : ℝ≥0} {d : Door} {k : ℤ} {o ρ t : ℝ}

theorem tip_injT (hr : Rs p I r) : Function.Injective (radialCoverTip (r.rest s).W) := fun u v h => by
  have h1 := hr.inj ((tip_step hr.gen (s := s) u).trans ((congrArg _ h).trans (tip_step hr.gen (s := s) v).symm))
  exact add_left_cancel h1

theorem marks_same (h : Same r r' s) : r.V 0 s = r'.V 0 s ∧ r.V 2 s = r'.V 2 s := by
  have h1 := h.cut ⟨0, [(0, 0, 0), (0, 0, 0), (0, 0, 0)]⟩
  have h2 : [(r.V 0 s, (0:ℝ), (0:ℤ)), (r.V 1 s, 0, 0), (r.V 2 s, 0, 0)] = [(r'.V 0 s, (0:ℝ), (0:ℤ)), (r'.V 1 s, 0, 0), (r'.V 2 s, 0, 0)] := congrArg CircleWord.data h1
  simp only [List.cons.injEq, Prod.mk.injEq] at h2
  exact ⟨h2.1.1, h2.2.2.1.1⟩

theorem late_rideT (hon : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hA : RefLineAt I x r true A) (ht : t ∈ Ioo (0:ℝ) 1) (hnew : A.run t ∉ Past I x r s)
    (hat : d.At rot A t) : ∃ τ Pt θ ξ η D, N79_1FedPtd.Near I x r A s d t τ Pt θ ξ η D := by
  obtain ⟨τ, Pt, hP⟩ := IGBlueprint.Lib.N79_1FedSnd.RefLineAt.path hA
  obtain ⟨θ, h1, h2, h3, -, h5⟩ := line_time hP
  obtain ⟨⟨ξ, hξ, e⟩, hev⟩ := hat
  have hs : s < θ t := by
    by_contra hn
    exact hnew ⟨A, τ, Pt, hP, θ t, not_lt.1 hn, h3 t, h5 t ⟨ht.1.le, ht.2.le⟩⟩
  obtain ⟨η, D, hR⟩ := exists_ride hon h1 ht hs hξ e hev
  exact ⟨τ, Pt, θ, ξ, η, D, hP, h1, h2, h3, h5, hξ, hR⟩

theorem chartT (h1 : DoorChartT) (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W)
    (hε : 2 * (ε : ℝ) < min π I.modulus) (hball : |o + c| + ρ < ε)
    (hon : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hfree : Free I x r s d) {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ} {θ : ℝ → ℝ≥0} {ξ η : ℝ} {D : ℝ → ℂ}
    (H : N79_1FedPtd.Near I x r A s d t τ Pt θ ξ η D) : s ≤ τ ∧ ∃ f a, After I r s d f a := by
  have htm : t ∈ Icc (t - η) (t + η) := ⟨by linarith [H.ride.pos], by linarith [H.ride.pos]⟩
  have hsτ : s ≤ τ := (H.ride.late t htm).le.trans (H.le t)
  exact ⟨hsτ, h1 I hI ht x r hA A τ Pt H.path s hsτ c ε hε k o ρ hball d hon hfree (ride_start hA H.path hon H.cont H.mono H.le H.run H.ride)⟩

/-- **The side of the wall**: the flat side is on one side of the tip in the cover, with the sign of `k`. -/
theorem door_sideT {w v₀ v₂ c ε : ℝ} (hord : v₂ ≤ w ∧ w ≤ v₀ ∧ v₀ ≤ v₂ + 2 * π) (hk : k ≠ 0) (ho : OnPast k c ε w v₀ v₂ f) {ξ : ℝ} (h : |ξ + c| < 2 * ε) :
    0 < (k : ℝ) * ((f ξ).re - w) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := ho ξ h
  have h3 := Real.two_pi_pos
  obtain ⟨a1, a2, a3⟩ := hord
  rcases lt_or_gt_of_ne hk with h0 | h0
  · have h4 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast h0
    exact mul_pos_of_neg_of_neg (by exact_mod_cast h0) (by nlinarith)
  · have h4 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    exact mul_pos (by exact_mod_cast h0) (by nlinarith)

/-- **The two roots are on the same side of the contact.** -/
theorem side_agreeT {w v₀ v₂ : ℝ} (hord : v₂ ≤ w ∧ w ≤ v₀ ∧ v₀ ≤ v₂ + 2 * π) (ho : OnPast k d.c d.ε w v₀ v₂ f) (hd : 0 < d.ε) {ξ y' : ℝ} {y : ℚ}
    (hS : d.Side rot A t k y) (h : |ξ + d.c| < d.ε) (e : A.run t = rot (pt (d.Θ ξ))) (hy : 0 < ((f ξ).re - w) * (ξ + y')) : 0 < (ξ + y) * (ξ + y') := by
  have h1 : 0 < (k : ℝ) * (ξ + y) := hS ξ h e
  have hk : k ≠ 0 := by rintro rfl; simp at h1
  have hε : (0 : ℝ) < d.ε := by exact_mod_cast hd
  have h2 := door_sideT hord hk ho (show |ξ + d.c| < 2 * (d.ε : ℝ) by linarith)
  have h3 : 0 < ((k : ℝ) * ((f ξ).re - w)) ^ 2 * ((ξ + y) * (ξ + y')) := by
    have h4 := mul_pos (mul_pos h1 h2) hy
    have h5 := mul_pos h4 h2
    have e' : (k : ℝ) * (ξ + y) * (k * ((f ξ).re - w)) * (((f ξ).re - w) * (ξ + y')) * (k * ((f ξ).re - w)) =
      k * (((f ξ).re - w)) * ((k * ((f ξ).re - w)) ^ 2 * ((ξ + y) * (ξ + y'))) := by ring
    rw [e'] at h5
    exact pos_of_mul_pos_right h5 h2.le
  exact pos_of_mul_pos_right h3 (sq_nonneg _)

end

/-- What holds for almost every pair after the past, for the door with the chart `f`. -/
structure FibOkT (p : PairParameters) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (κ : ℝ) (b : ℚ≥0) (c ε : ℚ) (f : ℂ → ℂ) (a : ℂ → ℝ) (val w : ℝ)
    (z : DiskPair) : Prop where
  run : Short κ 0 b z.1 → ∀ v₀ : ℝ≥0, 0 < v₀ → v₀ ≤ (b : ℝ≥0) → ∀ ξ : ℝ, |ξ + c| < ε → radialCoverTip z.1.W v₀ = f ξ →
    RunsAtS p.q val c ε f (readT p c ε f a z.2) (radialCoverTip z.1.W) v₀ w ξ
  value : ∀ n : ℤ, V c ε (shift (readT p c ε f a z.2) (-(n * (2 * π * chi p.q)))) = val - n * (2 * π * chi p.q)
  stay : ∀ (n : ℤ) (y c' ε' y' : ℚ), 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
    ((N79_1FedPsd.flat (val - n * (2 * π * chi p.q))).word p.q (-(y : ℝ)) 0).ready → ((N79_1FedPsd.flat val).word p.q (-(y' : ℝ)) 0).ready →
      ∀ x : ℝ, 0 < (x + y) * (x + y') → GoesOnAt (flatLine p.q val c' ε' y' (restrictField (halfDisc c' ε') (readT p c ε f a z.2)))
        (flatLine p.q (val - n * (2 * π * chi p.q)) c ε y (shift (readT p c ε f a z.2) (-(n * (2 * π * chi p.q))))).trace x

/-- **The almost sure properties after the past.** -/
theorem fib_aeT (h5 : DoorRunT κ) (hp : p.good) (hV : Reader V) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 (refC p) L)
    {w v₀ v₁ v₂ : ℝ} (hl : (cutW p w v₀ v₁ v₂).legal) (h0 : 0 < ε) (hf : Into c ε f a) {k : ℤ} (ho : OnPast k c ε w v₀ v₂ f)
    (hB : Below (L (cutW p w v₀ v₁ v₂)) val c ε (fun z => readT p c ε f a z.2)) (hb : (2 * b : ℝ) ≤ κ^2) :
    ∀ᵐ z ∂L (cutW p w v₀ v₁ v₂), FibOkT p V κ b c ε f a val w z := by
  have a1 := h5 p hp L hL w v₀ v₁ v₂ hl k c ε f a hf ho val hB b hb
  have a2 : ∀ᵐ z ∂L (cutW p w v₀ v₁ v₂), ∀ n : ℤ, V c ε (shift (readT p c ε f a z.2)
      (-(n * (2 * π * chi p.q)))) = val - n * (2 * π * chi p.q) := ae_all_iff.2 fun n =>
    hB (fun g => V c ε (shift g (-(n * (2 * π * chi p.q)))) = val - n * (2 * π * chi p.q)) ((reader_shift hV h0 val _).mono fun h hh => by rw [hh]; ring)
  have a3 : ∀ᵐ z ∂L (cutW p w v₀ v₁ v₂), ∀ (n : ℤ) (y c' ε' y' : ℚ), 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
    ((N79_1FedPsd.flat (val - n * (2 * π * chi p.q))).word p.q (-(y : ℝ)) 0).ready → ((N79_1FedPsd.flat val).word p.q (-(y' : ℝ)) 0).ready →
      ∀ x : ℝ, 0 < (x + y) * (x + y') → GoesOnAt (flatLine p.q val c' ε' y' (restrictField (halfDisc c' ε') (readT p c ε f a z.2)))
        (flatLine p.q (val - n * (2 * π * chi p.q)) c ε y (shift (readT p c ε f a z.2)
          (-(n * (2 * π * chi p.q))))).trace x := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun y => ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ae_all_iff.2 fun y' => ?_
    by_cases hc : 0 < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε ∧ |(y : ℝ) - c| < ε ∧ |(y' : ℝ) - c'| < ε' ∧
      ((N79_1FedPsd.flat (val - n * (2 * π * chi p.q))).word p.q (-(y : ℝ)) 0).ready ∧ ((N79_1FedPsd.flat val).word p.q (-(y' : ℝ)) 0).ready
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
      refine (hB (fun g => ∀ x : ℝ, 0 < (x + y) * (x + y') → GoesOnAt (flatLine p.q val c' ε' y' (restrictField (halfDisc c' ε') g))
        (flatLine p.q (val - n * (2 * π * chi p.q)) c ε y (shift g (-(n * (2 * π * chi p.q))))).trace x)
        (rule_of_side hp.1 val n c ε y c' ε' y' h0 c1 c2 c3 c4 c5 c6)).mono fun z hz _ _ _ _ _ _ => hz
    · exact .of_forall fun z d1 d2 d3 d4 d5 d6 => absurd ⟨d1, d2, d3, d4, d5, d6⟩ hc
  filter_upwards [a1, a2, a3] with z z1 z2 z3 using ⟨z1, z2, z3⟩

variable {r : Radial} {A : Curve} {s : ℝ≥0} {d : Door} {k : ℤ} {o ρ t : ℝ}

/-- **The path goes on in the door**, for a good pair after the past. -/
theorem late_plusT {s : ℚ≥0} (hI : I.marked) (ht : TipRead I) (hr : Rs p I r) (hon : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ)
    (hshort : Short κ s b r) (htt : t ∈ Ioo (0:ℝ) 1) (hsoon : A.run t ∈ Past I x r ((s : ℝ≥0) + (b : ℝ≥0)))
    {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ} {θ : ℝ → ℝ≥0} {ξ η : ℝ} {D : ℝ → ℂ} (H : N79_1FedPtd.Near I x r A s d t τ Pt θ ξ η D) (hf : After I r s d f a) {φ : DiskField}
    (hT : ∃ n : ℤ, shift (d.read (chi p.q) (readAt true p I c ε φ)) (n * (2 * π * chi p.q)) = readT p d.c d.ε f a (r.rechart (stT p) (chi p.q) 0 s φ))
    (hval : val ∈ Vals p.q p.ρ) (hord : r.V 2 s ≤ r.W s ∧ r.W s ≤ r.V 0 s ∧ r.V 0 s ≤ r.V 2 s + 2 * π) (ho : OnPast k d.c d.ε (r.W s) (r.V 0 s) (r.V 2 s) f)
    (hF : FibOkT p V κ b d.c d.ε f a val (r.W s) (r.rest s, r.rechart (stT p) (chi p.q) 0 s φ)) :
    let g := d.read (chi p.q) (readAt true p I c ε φ)
    V d.c d.ε g ∈ TurnVals p.q p.ρ ∧ ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y → d.Side rot A t k y →
      (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
        ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g := by
  intro g
  obtain ⟨n, hn⟩ := hT
  have hA := hr.gen
  set G := readT p d.c d.ε f a (r.rechart (stT p) (chi p.q) 0 s φ) with hG
  have hg : g = shift G (-(n * (2 * π * chi p.q))) := by rw [← hn, shift_back]
  have hVg : V d.c d.ε g = val - n * (2 * π * chi p.q) := by rw [hg]; exact hF.value n
  rw [hVg]
  refine ⟨⟨val, hval, n, rfl⟩, fun y hy hside hbef => ?_⟩
  have hread := ride_read hA H.path hon H.cont H.mono H.le H.run H.ride hf
  have htm : t ∈ Icc (t - η) (t + η) := ⟨by linarith [H.ride.pos], by linarith [H.ride.pos]⟩
  have hlate := H.ride.late t htm
  -- the time of the contact
  have hθb : θ t ≤ (s : ℝ≥0) + (b : ℝ≥0) := by
    rw [H.run t ⟨htt.1.le, htt.2.le⟩] at hsoon
    exact (mem_past hI ht hA H.path (H.le t)).1 hsoon
  have hsh : Short κ 0 b (r.rest s) := fun u hu => by
    show |r.W ((s : ℝ≥0) + (((0 : ℚ≥0) : ℝ≥0) + u)) - r.W ((s : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0))| ≤ κ
    rw [show ((0 : ℚ≥0) : ℝ≥0) = 0 by norm_num, zero_add, add_zero]
    exact hshort u hu
  have hrun : RunsAtS p.q val d.c d.ε f G (radialCoverTip (r.rest s).W) (θ t - s) (r.W s) ξ :=
    hF.run hsh (θ t - s) (tsub_pos_of_lt hlate) (tsub_le_iff_left.2 hθb) ξ H.root (by rw [← H.ride.root]; exact hread t htm)
  set Z := (flatLine p.q (val - n * (2 * π * chi p.q)) d.c d.ε y g).trace with hZ
  have hlow : ∀ v ∈ Icc (t - η) (t + η), D v ∈ d.low := fun v hv => core_low hon.pos (H.ride.mem v hv)
  obtain ⟨u, -, hut, hu⟩ := hbef
  obtain ⟨w, w1, w2, w3⟩ := stay_doorS (Z := Z) H.cont H.mono H.ride hon.pos hf.into.good.cht.inj (tip_injT hr) hread hrun
    (fun c' ε' y' e1 e2 e3 e4 e5 => by
      have := hF.stay n y c' ε' y' e1 e2 hy.1 e3 hy.2 e4 ξ
        (side_agreeT hord ho hon.pos hside H.root (by rw [← H.ride.root]; exact H.ride.eq t htm) e5)
      rw [hZ, hg]; exact this) hut fun v hv hv' => by
      obtain ⟨_, ⟨ζ, z1, z2, rfl⟩, z3⟩ := hu v hv
      rw [H.ride.eq v hv'] at z3
      rw [← hon.inj z1 (hlow v hv') (OnePoint.coe_injective (injective_rot z3))]; exact z2
  exact ⟨w, w1, w2, fun v hv => ⟨_, ⟨D v, hlow v (w3 v hv).1, (w3 v hv).2, rfl⟩, (H.ride.eq v (w3 v hv).1).symm⟩⟩

/-- **`LateDoorAt true κ` from its seven pieces.** -/
theorem lateDoorAt_of_parts (h1 : DoorChartT) (h2 : DoorMarksT) (h3 : DoorTurnT) (h4 : DoorLawT) (h5 : DoorRunT κ) (h7 : LateMeasT) (h8 : WallCodeT) :
    LateDoorAt true κ := by
  intro p I hp hI hs ht x hx L hLb V hV c ε h0 hε hm s b hb k o ρ hρ hball D hfin
  have : IsFiniteMeasure ((L (foreWord p I)).map pc) := hfin
  show Wallwise ((L (foreWord p I)).map pc) _ _
  have hL : DiskKernels p.q 0 (refC p) L := hLb
  have hord := (fore_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (foreWord p I)) := hL.1.2 _ hord
  obtain ⟨K₀, hK₀, hK⟩ := N21_2Fin.exists_fibre hL.1
  have hN := ae_rs hp hI hs ht hL
  have hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset := fun a ha => by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha
  obtain ⟨S, hS, hST⟩ := h7 p I hp hI hs ht x hx L hLb V hV c ε h0 hε hm κ s b k o ρ hρ hball
  obtain ⟨g, hg, hgc⟩ := h8 p I hp hI hs ht x hx L hLb s k o ρ
  have key := wallwise_of_fibre (a := foreWord p I) (W := fun y => code (N79_1FedPsd.pastWall I x y.1 s k o ρ)) (S := fun w z => z ∈ S (D w))
    (T := fun w z => LatePlusT p I x V c ε κ s b k o ρ (D w) z) hL hord hK (hN.mono fun y hy => hy.gp) hc s hg hgc
    (measurableSet_eq_fun measurable_fst measurable_snd) (fun w μ _ => hS (D w) μ) (hST.mono fun z hz w => hz (D w))
    (hN.and (h2 p I hp hI hs ht x hx L hLb)) fun r₀ hr₀ w => ?_
  · refine key.congr (Eventually.of_forall fun z => rfl) (.of_forall fun z w hz a1 a2 a3 A hA t htt a4 a5 a6 y hy hsd hb' => ?_)
    exact (hz a1 a2 a3 A hA t htt a4 a5 a6).2 y hy hsd hb'
  set d := D w with hd
  have hst : (foreWord p I).strength p.q = stT p := cutW_strength p _ _ _ _
  rw [hst]
  by_cases E : ∃ y₀ : Radial, Rs p I y₀ ∧ cod s y₀ = cod s r₀ ∧ ∃ f a, After I y₀ s d f a ∧ OnPast k d.c d.ε (y₀.W s) (y₀.V 0 s) (y₀.V 2 s) f
  swap
  · refine .of_forall fun z y hgp hQ hcod hR => ?_
    unfold LatePlusT
    rw [pd_pc hgp.cset]
    intro a1 a2 a3 A hA t htt a4 a5 a6
    obtain ⟨τ, Pt, θ, ξ, η, D', H⟩ := late_rideT a1 hA htt a4 a6
    obtain ⟨hsτ, f, a, hf⟩ := chartT h1 hI ht hQ.1.gen hε hball a1 a2 H
    exact absurd ⟨y.1, hQ.1, hcod, f, a, hf, hQ.2 s A τ Pt H.path hsτ k o ρ d f a a1 hf⟩ E
  obtain ⟨y₀, hy₀, he, f, a, hf, ho⟩ := E
  have hcut : r₀.atCut (foreWord p I) s = cutW p (y₀.W s) (y₀.V 0 s) (y₀.V 1 s) (y₀.V 2 s) := ((same_of_cod hy₀.gp hr₀ he).cut _).symm
  have hlg : (cutW p (y₀.W s) (y₀.V 0 s) (y₀.V 1 s) (y₀.V 2 s)).legal := hy₀.leg s
  obtain ⟨m1, m2, m3, m4⟩ := cutW_order hlg.1
  obtain ⟨val, hval, hB⟩ := h4 p hp L hL _ _ _ _ hlg k d.c d.ε f a hf.into ho
  rw [hcut]
  by_cases hε0 : 0 < d.ε
  swap
  · exact .of_forall fun z y hgp hQ hcod hR a1 => absurd a1.pos hε0
  filter_upwards [fib_aeT (V := V) h5 hp hV hL hlg hε0 hf.into ho hB hb] with z hz y hgp hQ hcod hR
  have hR' : (y.1.rest s, y.1.rechart (stT p) (chi p.q) 0 s y.2) = z := by rw [← hR]; exact (Rm_eq _ _ _ _ hgp.cset).symm
  unfold LatePlusT
  rw [pd_pc hgp.cset]
  intro a1 a2 a3 A hA t htt a4 a5 a6
  obtain ⟨τ, Pt, θ, ξ, η, D', H⟩ := late_rideT a1 hA htt a4 a6
  have hfy : After I y.1 s d f a := hf.same (same_of_cod hy₀.gp hgp (he.trans hcod.symm))
  obtain ⟨n, hn⟩ := h3 p I hp hI hs ht y.1 hQ.1.gen s c ε hε _ o ρ hball d f a a1 hfy
  have hS := same_of_cod hy₀.gp hgp (he.trans hcod.symm)
  have hW : y₀.W s = y.1.W s := hS.W s le_rfl
  obtain ⟨hV0, hV2⟩ := marks_same hS
  rw [hW, hV0, hV2] at ho
  rw [hW, hV0] at m2
  rw [hW, hV2] at m1
  rw [hV0] at m3
  rw [hV2] at m4
  rw [hW, ← hR'] at hz
  exact late_plusT hI ht hQ.1 a1 a3 htt a5 H hfy ⟨n, hn y.2⟩ hval ⟨m1, m2, m3.trans m4⟩ ho hz

end IGBlueprint.Lib.N79_1Pdv
