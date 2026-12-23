import IGBlueprint.Lib.N79_1FedPtdRot
import IGBlueprint.Lib.N79_1FedPtdLin
import IGBlueprint.Lib.N79_1FedPtdFib
import IGBlueprint.Lib.N79_1FedStg
import IGBlueprint.Lib.N63_3FinCov
import IGBlueprint.Lib.N79_1FedTafFib

/-!
# Node 79.1: `LateDoor` from its parts

`FibOk`: what holds for almost every pair after the past, when the chart `f` of the door is given. `late_ride`: the path near its contact, and the chart. `late_plus`: then the path goes on
along the line of the door. `lateDoor_of_edge`: `LateDoor κ` from the parts of `N79_1FedPtdStp`, with `StayEdge` in place of `StayRule`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot injective_rot)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.Lib.N79_1Fed.Taf (line_time)
open IGBlueprint.Lib.N24_2Fin (pc pd pd_pc cod Rm Rm_eq Gp)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)

attribute [local instance] N22_1Fin.fldStd

variable {p : PairParameters} {I : AnnularCut} {x κ : ℝ} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {c ε : ℚ} {b : ℚ≥0} {f : ℂ → ℂ} {a : ℂ → ℝ} {val st : ℝ}

/-- What holds for almost every pair after the past, for the door with the chart `f`. -/
structure FibOk (p : PairParameters) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (κ : ℝ) (b : ℚ≥0) (st : ℝ) (c ε : ℚ) (f : ℂ → ℂ) (a : ℂ → ℝ) (val : ℝ)
    (z : DiskPair) : Prop where
  run : Short κ 0 b z.1 → ∀ v₀ : ℝ≥0, 0 < v₀ → v₀ ≤ (b : ℝ≥0) → ∀ ξ : ℝ, |ξ + c| < ε → radialCoverTip z.1.W v₀ = f ξ →
    RunsAt p.q val c ε f (discRead p.q st c ε f a z.2) (radialCoverTip z.1.W) v₀
  value : ∀ n : ℤ, V c ε (shift (discRead p.q st c ε f a z.2) (-(n * (2 * π * chi p.q)))) = val - n * (2 * π * chi p.q)
  stay : ∀ (n : ℤ) (y c' ε' y' : ℚ), 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
    ((N79_1FedPsd.flat (val - n * (2 * π * chi p.q))).word p.q (-(y : ℝ)) 0).ready → ((N79_1FedPsd.flat val).word p.q (-(y' : ℝ)) 0).ready →
      GoesOn (flatLine p.q val c' ε' y' (restrictField (halfDisc c' ε') (discRead p.q st c ε f a z.2)))
        (flatLine p.q (val - n * (2 * π * chi p.q)) c ε y (shift (discRead p.q st c ε f a z.2) (-(n * (2 * π * chi p.q))))).trace

theorem reader_shift (hV : Reader V) (hε : 0 < ε) (v e : ℝ) :
    ∀ᵐ h ∂(N79_1FedPsd.flat v).law, V c ε (shift (restrictField (halfDisc c ε) h) e) = v + e := by
  have h1 : (N79_1FedPsd.flat v).law.map (fun g => shift g e) = (N79_1FedPsd.flat (v + e)).law := N63_3Fin.law_shift Taf.flat_valid e
  have h2 := (hV c ε hε).2 (v + e)
  rw [← h1] at h2
  filter_upwards [ae_of_ae_map (show Measurable fun g : HField => shift g e from N25_2.measurable_add_fld _).aemeasurable h2] with h h3
  rwa [N29_12Fin.restrict_shift (disc_le c ε)] at h3

/-- **The almost sure properties after the past.** -/
theorem fib_ae (h5 : DoorRun κ) (h6 : StayEdge) (hp : p.good) (hV : Reader V) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 (refC p) L)
    {w v : ℝ} (hl : (CircleWord.reciprocal w v p.ρ).legal) (hg : v + 2 * π - w ∈ Icc 0 (2 * π)) (h0 : 0 < ε) (hf : Into c ε f a) (ho : OffMarks c ε w v f)
    (hst : (CircleWord.reciprocal w v p.ρ).strength p.q = st)
    (hB : Below (L (CircleWord.reciprocal w v p.ρ)) val c ε (fun z => discRead p.q st c ε f a z.2)) (hb : (2 * b : ℝ) ≤ κ^2) :
    ∀ᵐ z ∂L (CircleWord.reciprocal w v p.ρ), FibOk p V κ b st c ε f a val z := by
  subst hst
  have a1 := h5 p hp L hL w v hl hg c ε f a hf ho val hB b hb
  have a2 : ∀ᵐ z ∂L (CircleWord.reciprocal w v p.ρ), ∀ n : ℤ, V c ε (shift (discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a z.2)
      (-(n * (2 * π * chi p.q)))) = val - n * (2 * π * chi p.q) := ae_all_iff.2 fun n =>
    hB (fun g => V c ε (shift g (-(n * (2 * π * chi p.q)))) = val - n * (2 * π * chi p.q)) ((reader_shift hV h0 val _).mono fun h hh => by rw [hh]; ring)
  have a3 : ∀ᵐ z ∂L (CircleWord.reciprocal w v p.ρ), ∀ (n : ℤ) (y c' ε' y' : ℚ), 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
    ((N79_1FedPsd.flat (val - n * (2 * π * chi p.q))).word p.q (-(y : ℝ)) 0).ready → ((N79_1FedPsd.flat val).word p.q (-(y' : ℝ)) 0).ready →
      GoesOn (flatLine p.q val c' ε' y' (restrictField (halfDisc c' ε') (discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a z.2)))
        (flatLine p.q (val - n * (2 * π * chi p.q)) c ε y (shift (discRead p.q ((CircleWord.reciprocal w v p.ρ).strength p.q) c ε f a z.2)
          (-(n * (2 * π * chi p.q))))).trace := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun y => ae_all_iff.2 fun c' => ae_all_iff.2 fun ε' => ae_all_iff.2 fun y' => ?_
    by_cases hc : 0 < ε' ∧ |(c' : ℝ) - c| + ε' ≤ ε ∧ |(y : ℝ) - c| < ε ∧ |(y' : ℝ) - c'| < ε' ∧
      ((N79_1FedPsd.flat (val - n * (2 * π * chi p.q))).word p.q (-(y : ℝ)) 0).ready ∧ ((N79_1FedPsd.flat val).word p.q (-(y' : ℝ)) 0).ready
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
      refine (hB (fun g => GoesOn (flatLine p.q val c' ε' y' (restrictField (halfDisc c' ε') g))
        (flatLine p.q (val - n * (2 * π * chi p.q)) c ε y (shift g (-(n * (2 * π * chi p.q))))).trace)
        (h6 p.q hp.1 val n c ε y c' ε' y' h0 c1 c2 c3 c4 c5 c6)).mono fun z hz _ _ _ _ _ _ => hz
    · exact .of_forall fun z d1 d2 d3 d4 d5 d6 => absurd ⟨d1, d2, d3, d4, d5, d6⟩ hc
  filter_upwards [a1, a2, a3] with z z1 z2 z3 using ⟨z1, z2, z3⟩

theorem After.same {r r' : Radial} {s : ℝ≥0} {d : Door} (h : Same r r' s) (H : After I r s d f a) : After I r' s d f a :=
  ⟨H.into, fun ζ hζ => by rw [← h.inv, ← h.cover]; exact H.eq ζ hζ⟩

variable {r : Radial} {A : Curve} {s : ℝ≥0} {d : Door} {k : ℤ} {o ρ t : ℝ}

/-- The path near its contact in the door. -/
structure Near (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) (s : ℝ≥0) (d : Door) (t : ℝ) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ) (θ : ℝ → ℝ≥0) (ξ η : ℝ) (D : ℝ → ℂ) : Prop where
  path : Rp I x r A τ Pt
  cont : Continuous θ
  mono : StrictMonoOn θ (Icc 0 1)
  le : ∀ v, θ v ≤ τ
  run : ∀ v ∈ Icc (0:ℝ) 1, A.run v = pt (Pt (θ v))
  root : |ξ + d.c| < d.ε
  ride : Ride s d A θ t ξ η D

theorem late_ride (hon : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hA : RefLine I x r A) (ht : t ∈ Ioo (0:ℝ) 1) (hnew : A.run t ∉ Past I x r s)
    (hat : d.At rot A t) : ∃ τ Pt θ ξ η D, Near I x r A s d t τ Pt θ ξ η D := by
  obtain ⟨τ, Pt, hP⟩ := RefLine.path hA
  obtain ⟨θ, h1, h2, h3, -, h5⟩ := line_time hP
  obtain ⟨⟨ξ, hξ, e⟩, hev⟩ := hat
  have hs : s < θ t := by
    by_contra hn
    exact hnew ⟨A, τ, Pt, hP, θ t, not_lt.1 hn, h3 t, h5 t ⟨ht.1.le, ht.2.le⟩⟩
  obtain ⟨η, D, hR⟩ := exists_ride hon h1 ht hs hξ e hev
  exact ⟨τ, Pt, θ, ξ, η, D, hP, h1, h2, h3, h5, hξ, hR⟩

theorem Near.chart (h1 : DoorChart) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus) (hr : Rn p I r)
    (hε : 2 * (ε : ℝ) < min π I.modulus) (hm : (ε : ℝ) < mid I x) (hball : |o + c| + ρ < ε)
    (hon : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hfree : Free I x r s d) {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ} {θ : ℝ → ℝ≥0} {ξ η : ℝ} {D : ℝ → ℂ}
    (H : Near I x r A s d t τ Pt θ ξ η D) : s ≤ τ ∧ ∃ f a, After I r s d f a := by
  have htm : t ∈ Icc (t - η) (t + η) := ⟨by linarith [H.ride.pos], by linarith [H.ride.pos]⟩
  have hsτ : s ≤ τ := (H.ride.late t htm).le.trans (H.le t)
  exact ⟨hsτ, h1 p I hp hI hs ht x hx r hr A τ Pt H.path s hsτ c ε hε hm k o ρ hball d hon hfree
    (ride_start hr.run.gen H.path hon H.cont H.mono H.le H.run H.ride)⟩

theorem tip_inj (hr : Rn p I r) : Function.Injective (radialCoverTip (r.rest s).W) := fun u v h => by
  have h1 := hr.inj ((tip_step hr.run.gen (s := s) u).trans ((congrArg _ h).trans (tip_step hr.run.gen (s := s) v).symm))
  exact add_left_cancel h1

theorem shift_back {U : Window} (g : Fld U) (e : ℝ) : shift (shift g e) (-e) = g :=
  N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

/-- **The path goes on in the door**, for a good pair after the past. -/
theorem late_plus {s : ℚ≥0} (hI : I.marked) (ht : TipRead I) (hr : Rn p I r) (hon : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ)
    (hshort : Short κ s b r) (htt : t ∈ Ioo (0:ℝ) 1) (hsoon : A.run t ∈ Past I x r ((s : ℝ≥0) + (b : ℝ≥0)))
    {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ} {θ : ℝ → ℝ≥0} {ξ η : ℝ} {D : ℝ → ℂ} (H : Near I x r A s d t τ Pt θ ξ η D) (hf : After I r s d f a) {φ : DiskField}
    (hT : ∃ n : ℤ, shift (d.read (chi p.q) (readHalf p I c ε φ)) (n * (2 * π * chi p.q)) = discRead p.q st d.c d.ε f a (r.rechart st (chi p.q) 0 s φ))
    (hval : val ∈ Vals p.q p.ρ) (hF : FibOk p V κ b st d.c d.ε f a val (r.rest s, r.rechart st (chi p.q) 0 s φ)) :
    let g := d.read (chi p.q) (readHalf p I c ε φ)
    V d.c d.ε g ∈ TurnVals p.q p.ρ ∧ ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y →
      (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
        ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g := by
  intro g
  obtain ⟨n, hn⟩ := hT
  have hA := hr.run.gen
  set G := discRead p.q st d.c d.ε f a (r.rechart st (chi p.q) 0 s φ) with hG
  have hg : g = shift G (-(n * (2 * π * chi p.q))) := by rw [← hn, shift_back]
  have hVg : V d.c d.ε g = val - n * (2 * π * chi p.q) := by rw [hg]; exact hF.value n
  rw [hVg]
  refine ⟨⟨val, hval, n, rfl⟩, fun y hy hbef => ?_⟩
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
  have hrun : RunsAt p.q val d.c d.ε f G (radialCoverTip (r.rest s).W) (θ t - s) :=
    hF.run hsh (θ t - s) (tsub_pos_of_lt hlate) (tsub_le_iff_left.2 hθb) ξ H.root (by rw [← H.ride.root]; exact hread t htm)
  set Z := (flatLine p.q (val - n * (2 * π * chi p.q)) d.c d.ε y g).trace with hZ
  have hlow : ∀ v ∈ Icc (t - η) (t + η), D v ∈ d.low := fun v hv => core_low hon.pos (H.ride.mem v hv)
  obtain ⟨u, -, hut, hu⟩ := hbef
  obtain ⟨w, w1, w2, w3⟩ := stay_door (Z := Z) H.cont H.mono H.ride hon.pos hf.into.good.cht.inj (tip_inj hr) hread hrun
    (fun c' ε' y' e1 e2 e3 e4 => by
      have := hF.stay n y c' ε' y' e1 e2 hy.1 e3 hy.2 e4
      rw [hZ, hg]; exact this) hut fun v hv hv' => by
      obtain ⟨_, ⟨ζ, z1, z2, rfl⟩, z3⟩ := hu v hv
      rw [H.ride.eq v hv'] at z3
      rw [← hon.inj z1 (hlow v hv') (OnePoint.coe_injective (injective_rot z3))]; exact z2
  exact ⟨w, w1, w2, fun v hv => ⟨_, ⟨D v, hlow v (w3 v hv).1, (w3 v hv).2, rfl⟩, (H.ride.eq v (w3 v hv).1).symm⟩⟩

/-- **`LateDoor` from its parts**, with the rule for two lines only at a real point. -/
theorem lateDoor_of_edge (h1 : DoorChart) (h2 : DoorMarks) (h3 : DoorTurn) (h4 : DoorLaw) (h5 : DoorRun κ) (h6 : StayEdge) (h7 : LateMeas) (h8 : WallCode) : LateDoor κ := by
  intro p I hp hI hs ht x hx L hLb V hV c ε h0 hε hm s b hb k o ρ hρ hball D _
  have hL : DiskKernels p.q 0 (refC p) L := hLb
  have hord := (ref_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ hord
  obtain ⟨K₀, hK₀, hK⟩ := N21_2Fin.exists_fibre hL.1
  have hN := ae_rn hp hI hs ht hL
  have hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset := fun a ha => by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha
  obtain ⟨S, hS, hST⟩ := h7 p I hp hI hs ht x hx L hLb V hV c ε h0 hε hm κ s b k o ρ hρ hball
  obtain ⟨g, hg, hgc⟩ := h8 p I hp hI hs ht x hx L hLb s k o ρ
  have key := wallwise_of_fibre (a := refWord p I) (W := fun y => code (N79_1FedPsd.pastWall I x y.1 s k o ρ)) (S := fun w z => z ∈ S (D w))
    (T := fun w z => LatePlus p I x V c ε κ s b k o ρ (D w) z) hL hord hK (hN.mono fun y hy => hy.gp) hc s hg hgc
    (measurableSet_eq_fun measurable_fst measurable_snd) (fun w μ _ => hS (D w) μ) (hST.mono fun z hz w => hz (D w))
    (hN.and (h2 p I hp hI hs ht x hx L hLb)) fun r₀ hr₀ w => ?_
  · refine key.congr (Eventually.of_forall fun z => rfl) (.of_forall fun z w hz a1 a2 a3 A hA t htt a4 a5 a6 y hy hb' => ?_)
    exact (hz a1 a2 a3 A hA t htt a4 a5 a6).2 y hy hb'
  set d := D w with hd
  set st := (refWord p I).strength p.q with hst
  by_cases E : ∃ y₀ : Radial, Rn p I y₀ ∧ cod s y₀ = cod s r₀ ∧ ∃ f a, After I y₀ s d f a ∧ OffMarks d.c d.ε (y₀.W s) (y₀.V 0 s) f
  swap
  · refine .of_forall fun z y hgp hQ hcod hR => ?_
    unfold LatePlus
    rw [pd_pc hgp.cset]
    intro a1 a2 a3 A hA t htt a4 a5 a6
    obtain ⟨τ, Pt, θ, ξ, η, D', H⟩ := late_ride a1 hA htt a4 a6
    obtain ⟨hsτ, f, a, hf⟩ := H.chart h1 hp hI hs ht hx hQ.1 hε hm hball a1 a2
    exact absurd ⟨y.1, hQ.1, hcod, f, a, hf, hQ.2 s A τ Pt H.path hsτ k o ρ d f a a1 hf⟩ E
  obtain ⟨y₀, hy₀, he, f, a, hf, ho⟩ := E
  have hcut : r₀.atCut (refWord p I) s = CircleWord.reciprocal (y₀.W s) (y₀.V 0 s) p.ρ := ((same_of_cod hy₀.gp hr₀ he).cut _).symm
  have hlg : (CircleWord.reciprocal (y₀.W s) (y₀.V 0 s) p.ρ).legal := hy₀.leg s
  have hgap := hy₀.run.force.mem s
  obtain ⟨val, hval, hB⟩ := h4 p hp L hL _ _ hlg hgap d.c d.ε f a hf.into ho
  rw [hcut]
  by_cases hε0 : 0 < d.ε
  swap
  · exact .of_forall fun z y hgp hQ hcod hR a1 => absurd a1.pos hε0
  filter_upwards [fib_ae (V := V) (st := st) h5 h6 hp hV hL hlg hgap hε0 hf.into ho rfl hB hb] with z hz y hgp hQ hcod hR
  have hR' : (y.1.rest s, y.1.rechart st (chi p.q) 0 s y.2) = z := by rw [← hR]; exact (Rm_eq _ _ _ _ hgp.cset).symm
  unfold LatePlus
  rw [pd_pc hgp.cset]
  intro a1 a2 a3 A hA t htt a4 a5 a6
  obtain ⟨τ, Pt, θ, ξ, η, D', H⟩ := late_ride a1 hA htt a4 a6
  have hfy : After I y.1 s d f a := hf.same (same_of_cod hy₀.gp hgp (he.trans hcod.symm))
  obtain ⟨n, hn⟩ := h3 p I hp hI hs ht y.1 hQ.1 s c ε hε _ o ρ hball d f a a1 hfy
  exact late_plus hI ht hQ.1 a1 a3 htt a5 H hfy ⟨n, hn y.2⟩ hval (hR' ▸ hz)

/-- `LateDoor` from its parts, with the full rule. -/
theorem lateDoor_of_parts (h1 : DoorChart) (h2 : DoorMarks) (h3 : DoorTurn) (h4 : DoorLaw) (h5 : DoorRun κ) (h6 : StayRule) (h7 : LateMeas) (h8 : WallCode) : LateDoor κ :=
  lateDoor_of_edge h1 h2 h3 h4 h5 (stayEdge_of_rule h6) h7 h8

end IGBlueprint.Lib.N79_1FedPtd
