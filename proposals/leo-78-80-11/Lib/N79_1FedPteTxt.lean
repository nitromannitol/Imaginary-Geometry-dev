import IGBlueprint.Lib.N79_1FedPtdAsm
import IGBlueprint.Lib.N79_1FedPtdStp

/-!
# Node 79.1: the texts of the law of the path given its past, with the side of the root

`N79_1FedPtd.LateDoor κ` asks the rule "the path goes on along the line of the door" for every door and every fine root. A door fixes the branch of the argument only
up to whole turns; with a wrong branch the line of the door and the line of the path have angles which differ by `2πn`, and for `q > 2` two such lines can run together
up to a point of the flat side and separate there. This happens exactly when the contact is between their roots.

Repair: the rule is asked only when the root of the door line is on the *old* side of the contact, the side on which the wall is older. For the wall which is the past
lowered by `k` turns this is the right side of the contact for `k < 0` and the left side for `k > 0`: `Door.Side`. The path closes its pocket on this side too, so the
contact is on one side of both roots, and this is the condition of `N79_1FedPds.stay_good`. No statement about the branch is needed.

* `LateGoodS`, `LateDoorS`, `LatePlusS`: the path side. One new premise `d.Side rot A t k y`.
* `TurnGoodS`, `RawForS`, `RawFlatS`: the line side supplies the premise: the root of the line `L` in the door is on the side of the root of the wall `M`.
* `RootLateS`: the index of `RootLate` has the same turn for the wall and for the past (`i.m = i.k`). Then the two sides agree.
* `BadLate`, `MeetsLate`, `LateEvent` are NOT changed.

`stayHold_of_lateS : LateDoorS κ → RawFlatS → RootLateS κ → DoorList → ValueRead → LateEvent κ → StayRepeatHold`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPte

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd
open IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.Lib.N79_1RulBas (lowAngle)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot)
open IGBlueprint.Lib.N79_1FedTsd
open IGBlueprint.Lib.N79_1PosSta (jumps height_const edgeSteps_spec)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd pd_pc)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-! ### The texts -/

/-- **The side of the root.** The curve `C` (its plane read by `f`) is at the time `t` at the point `ξ` of the flat side of the door, and the root `-y` is on the right
of `ξ` if `σ < 0` and on the left if `σ > 0`. -/
def _root_.IGBlueprint.Lib.N79_1FedPsd.Door.Side (d : Door) (f : Sph → Sph) (C : Curve) (t σ : ℝ) (y : ℚ) : Prop :=
  ∀ ξ : ℝ, |ξ + d.c| < d.ε → C.run t = f (pt (d.Θ ξ)) → 0 < σ * (ξ + y)

/-- `LateGood`, asked only for the roots on the old side of the contact. -/
def LateGoodS (p : PairParameters) (I : AnnularCut) (x : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ) (d : Door)
    (z : Cod) : Prop :=
  d.On (N79_1FedPsd.pastWall I x (pd z).1 s k o ρ) o ρ → Free I x (pd z).1 s d → Short κ s b (pd z).1 → ∀ A : Curve, RefLine I x (pd z).1 A → ∀ t ∈ Ioo (0:ℝ) 1,
    A.run t ∉ Past I x (pd z).1 s → A.run t ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) → d.At rot A t →
      let g := d.read (chi p.q) (readHalf p I c ε (pd z).2)
      ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y → d.Side rot A t k y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

/-- **Part (law of the path given its past), with the side of the root.** -/
def LateDoorS (κ : ℝ) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ V, Reader V → ∀ c ε : ℚ, 0 < ε →
    2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ (s b : ℚ≥0), (2 * b : ℝ) ≤ κ^2 → ∀ (k : ℤ) (o ρ : ℚ), 0 < ρ → |(o : ℝ) + c| + ρ < ε →
      ∀ D : (ℕ → ℝ) → Door, ∀ [IsFiniteMeasure ((L (refWord p I)).map pc)],
        Wallwise ((L (refWord p I)).map pc) (fun z => code (N79_1FedPsd.pastWall I x (pd z).1 s k o ρ)) fun w z => LateGoodS p I x V c ε κ s b k o ρ (D w) z

/-- `LatePlus` with the side of the root: the text for the measurability part of `LateDoorS`. -/
def LatePlusS (p : PairParameters) (I : AnnularCut) (x : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ) (d : Door)
    (z : Cod) : Prop :=
  d.On (N79_1FedPsd.pastWall I x (pd z).1 s k o ρ) o ρ → Free I x (pd z).1 s d → Short κ s b (pd z).1 → ∀ A : Curve, RefLine I x (pd z).1 A → ∀ t ∈ Ioo (0:ℝ) 1,
    A.run t ∉ Past I x (pd z).1 s → A.run t ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) → d.At rot A t →
      let g := d.read (chi p.q) (readHalf p I c ε (pd z).2)
      V d.c d.ε g ∈ TurnVals p.q p.ρ ∧ ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y → d.Side rot A t k y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

/-- `TurnGood`, and the root of the line in the door is on the side of the root of the wall: on the right of the contact if the wall has the larger angle. -/
def TurnGoodS (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (b : Steps) (x θ o ρ : ℝ) (d : Door) (h : HField) : Prop :=
  d.On (wallOf (b.line q x θ h) o ρ) o ρ → ∀ τ ∈ Ioo (0:ℝ) 1, d.At id (b.line q x 0 h) τ →
    ∃ n : ℤ, let g := (turn n d).read (chi q) h
      ∃ y : ℚ, d.Fine q (V d.c d.ε g) y ∧ d.Side id (b.line q x 0 h) τ (-θ) y ∧
        ∃ O ∈ 𝓝 ((b.line q x 0 h).run τ), ∀ w ∈ O, w ∈ (b.line q x 0 h).trace ↔ w ∈ (turn n d).trail q (V d.c d.ε g) y g

/-- The law of the line of angle 0 given the line of angle `θ`, with the side of the root. -/
def RawForS (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (b : Steps) : Prop :=
  ∀ x θ : ℝ, θ ≠ 0 → (b.word q x 0).ready → (b.word q x θ).ready → ∀ (o ρ : ℚ), 0 < ρ → ∀ D : (ℕ → ℝ) → Door, ∀ [IsFiniteMeasure b.law],
    Wallwise b.law (fun h => code (wallOf (b.line q x θ h) o ρ)) fun κ h => TurnGoodS q V b x θ o ρ (D κ) h

/-- **Part (chordal): the line `L` given the wall `M`, for steps with one constant, with the side of the root.** -/
def RawFlatS : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ b : Steps, b.valid → Const b → RawForS q V b

/-- **`RootLate`, and the wall and the past have the same turn.** -/
def RootLateS (κ : ℝ) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), Coupled p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLine I x (pd ω.1).1 A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → τ < 1 ∧ ∃ i : Idx, i.Ok p I c ε ∧ i.m = i.k ∧ ∃ (b : ℚ≥0) (d : Door) (τ' : ℝ), (2 * b : ℝ) ≤ κ^2 ∧
        MeetsLate p I x c ε κ i b ω A d t τ' ∧ ∃ O ∈ 𝓝 (A.run t), rot '' (i.lin p I c ε ω.2).trace ∩ O ⊆ (I.edgeLine p false c ε y h).trace

/-! ### The new texts and the old ones -/

/-- The new text of the path side is weaker than the old one. -/
theorem lateDoorS_of {κ : ℝ} (h : LateDoor κ) : LateDoorS κ := by
  intro p I hp hI hs ht x hx L hL V hV c ε h0 hε hm s b hb k o ρ hρ hball D _
  obtain ⟨h1, h2⟩ := h p I hp hI hs ht x hx L hL V hV c ε h0 hε hm s b hb k o ρ hρ hball D
  exact ⟨h1, h2.mono fun w hw => hw.mono fun z hz a1 a2 a3 A hA t htt a4 a5 a6 y hy _ => hz a1 a2 a3 A hA t htt a4 a5 a6 y hy⟩

theorem TurnGoodS.turnGood {q x θ o ρ : ℝ} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {b : Steps} {d : Door} {h : HField}
    (H : TurnGoodS q V b x θ o ρ d h) : TurnGood q V b x θ o ρ d h := fun h1 τ hτ h2 => by
  obtain ⟨n, y, h3, -, h4⟩ := H h1 τ hτ h2
  exact ⟨n, y, h3, h4⟩

/-- The new text of the line side is stronger than the old one. -/
theorem rawFlat_of_S (h : RawFlatS) : RawFlat := by
  intro q hq V hV b hb hc x θ hθ h1 h2 o ρ hρ D _
  obtain ⟨k1, k2⟩ := h q hq V hV b hb hc x θ hθ h1 h2 o ρ hρ D
  exact ⟨k1, k2.mono fun w hw => hw.mono fun g hg => hg.turnGood⟩

theorem rootLate_of_S {κ : ℝ} (h : RootLateS κ) : RootLate κ := by
  intro p I hp hI hs ht x hx L hL c ε P hP
  filter_upwards [h p I hp hI hs ht x hx L hL c ε P hP] with ω k A hA h hh y a t τ hR
  obtain ⟨hτ, i, hi, -, r⟩ := k A hA h hh y a t τ hR
  exact ⟨hτ, i, hi, r⟩

/-- **The two sides agree.** If the root is on the side of the root of the wall `M` of the turn `k`, it is on the old side for the past lowered by `k` turns. -/
theorem side_path {p : PairParameters} (hp : p.good) {d : Door} {A C : Curve} {t τ : ℝ} {k : ℤ} {y : ℚ} (hs : A.run t = rot (C.run τ))
    (h : d.Side id C τ (-(lowAngle p false k)) y) : d.Side rot A t k y := by
  intro ξ hξ e
  have e' : C.run τ = pt (d.Θ ξ) := injective_rot (hs.symm.trans e)
  have h1 := h ξ hξ e'
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hχ : 0 < chi p.q := N43_1Fin.chi_pos hp.1
  have h2 : -(lowAngle p false k) = p.r / chi p.q * k := by
    unfold lowAngle
    show -((0:ℝ) + -(k * p.r) / chi p.q) = p.r / chi p.q * k
    field_simp
    ring
  rw [h2, mul_assoc] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 (div_pos hr0 hχ)

/-! ### The assembly -/

section
variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {c ε : ℚ} {L : CircleWord → Measure DiskPair}

/-- **Off the bad set, with the turn of the door which the line chooses.** The proof of `N79_1FedPtd.not_bad_late`; the line side gives the side of the root. -/
theorem not_bad_lateS {i : Idx} {κ₀ : ℝ} {b : ℚ≥0} (hpg : p.good) (hi : i.Ok p I c ε) (hmk : i.m = i.k) {D : (ℕ → ℝ) → ℕ → Door}
    (hD : ∀ K : Set ℂ, IsClosed K → K.Nonempty → Linked K i.o i.ρ → Enough K i.o i.ρ (D (code K)))
    {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {ω : Cod × HField} (hs : restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2) {κ : ℕ → ℝ}
    (hl : Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ) (hκ : code (wallOf (i.wal p I c ε ω.2) i.o i.ρ) = κ)
    (h1 : ∀ (n : ℕ) (m : ℤ), LateGoodS p I x V c ε κ₀ i.s b i.k i.o i.ρ (turn m (D κ n)) ω.1)
    (h2 : ∀ n, TurnGoodS p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2) : ω ∉ BadLate p I x c ε κ₀ i b := by
  rintro ⟨A, d, t, τ, M, hn⟩
  refine hn ?_
  set C := i.lin p I c ε ω.2 with hC
  set K := wallOf (i.wal p I c ε ω.2) i.o i.ρ with hK
  obtain ⟨⟨x₁, hx₁, e₁⟩, ev₁⟩ := M.at_path
  obtain ⟨⟨x₂, hx₂, e₂⟩, ev₂⟩ := M.at_line
  have e₃ : d.Θ x₂ = d.Θ x₁ := by
    have h3 := M.same
    rw [e₁, e₂] at h3
    exact (emb_rot.injective h3).symm
  obtain ⟨n, hon, hsub, x', hx', e₄, hnb⟩ := hD K (wall_closed _ _ _) M.on.nonempty hl d M.on x₁ hx₁
  rw [hκ] at hon hsub hx' e₄ hnb
  set d' := D κ n with hd'
  have a1 : d'.At rot A t := Door.At.small emb_rot e₁ ev₁ hx' e₄ hnb
  have a2 : d'.At id C τ := Door.At.small emb_id e₂ ev₂ hx' (e₄.trans e₃.symm) (e₃ ▸ hnb)
  obtain ⟨m, y, hy, hsd, O, hO, hOy⟩ := h2 n hon τ M.time' a2
  have hon' := on_turn hon m
  have hg : (turn m d').read (chi p.q) (readHalf p I c ε (pd ω.1).2) = (turn m d').read (chi p.q) ω.2 := by rw [← hs]; exact read_restrict hon' hi.ball _ _
  -- the side of the root, for the path
  have hsA : (turn m d').Side rot A t i.k y := side_path hpg M.same (by rw [← hmk]; exact hsd)
  have hp := (h1 n m (M.wall ▸ hon') (Free.small (d' := turn m (D κ n)) M.free M.on hon' hsub) M.short A M.line t M.time M.new M.soon a1) y
  rw [hg] at hp
  have hp := hp hy hsA
  -- near the time `t` the path is near the contact
  have e₅ : A.run t = rot (pt (d.Θ x₂)) := by rw [e₃]; exact e₁
  have hW : (pt ⁻¹' O : Set ℂ) ∈ 𝓝 (d.Θ x₂) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (by
    have e₆ : C.run τ = pt (d.Θ x₂) := e₂
    have h7 : O ∈ 𝓝 (C.run τ) := hO
    rw [e₆] at h7; exact h7)
  have hnear : ∀ᶠ u in 𝓝 t, ∀ w, A.run u = rot w → w ∈ O := by
    filter_upwards [near_of emb_rot e₅ hW, ev₁] with u h3 h6 w hw
    obtain ⟨ζ, -, h4⟩ := h6
    have h5 : w = pt (d.Θ ζ) := injective_rot (hw.symm.trans h4.symm)
    rw [h5]; exact h3 _ h4.symm
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  have hnear : ∀ u, |u - t| < δ → ∀ w, A.run u = rot w → w ∈ O := fun u hu => hnear (by rwa [Real.dist_eq])
  obtain ⟨u, hu0, hut, hu⟩ := M.before
  obtain ⟨w, hw, hw1, hw'⟩ := hp ⟨max u (t - δ/2), hu0.trans (le_max_left _ _), max_lt hut (by linarith), fun v hv => by
    obtain ⟨z, hz, e⟩ := hu v ⟨(le_max_left _ _).trans hv.1, hv.2⟩
    have h3 := (le_max_right u (t - δ/2)).trans hv.1
    exact ⟨z, (hOy z (hnear v (by rw [abs_lt]; constructor <;> linarith [hv.2]) z e.symm)).1 hz, e⟩⟩
  refine ⟨min w (t + δ/2), lt_min hw (by linarith), (min_le_left _ _).trans_lt hw1, fun v hv => ?_⟩
  obtain ⟨z, hz, e⟩ := hw' v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩
  have h3 := hv.2.trans (min_le_right w (t + δ/2))
  exact ⟨z, (hOy z (hnear v (by rw [abs_lt]; constructor <;> linarith [hv.1]) z e.symm)).2 hz, e⟩

/-- **For one choice of the rational data the path does not leave the line `L`.** The proof of `N79_1FedPtd.not_bad_late_ae`. -/
theorem not_bad_late_aeS {κ₀ : ℝ} (g1 : LateDoorS κ₀) (g4 : DoorList) (g6 : LateEvent κ₀) {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} (hV : Reader V)
    (g2 : RawForS p.q V (I.edgeSteps p c ε))
    (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (h0 : 0 < ε) (hε : 2 * (ε : ℝ) < min π I.modulus) (hm : (ε : ℝ) < mid I x)
    {P : Measure (Cod × HField)} [IsFiniteMeasure P] (hP : Coupled p I L c ε P) {i : Idx} (hi : i.Ok p I c ε) (hmk : i.m = i.k) {b : ℚ≥0}
    (hb0 : (2 * b : ℝ) ≤ κ₀^2) : ∀ᵐ ω ∂P, ω ∉ BadLate p I x c ε κ₀ i b := by
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨hp1, -⟩ := kernel_snd hp hI hs ht hL
  have hb := (N79_1PosSta.edgeSteps_spec p I (c : ℝ) ε).1
  have := HalfDiscLine.prob_steps hb
  have hf : IsFiniteMeasure ((L (refWord p I)).map pc) := inferInstance
  obtain ⟨D, hD⟩ := exists_list g4 (i.o : ℝ) i.ρ
  have hX : MeasurableSet {z : (ℕ → ℝ) × (ℕ → ℝ) | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have k1 : ∀ n : ℕ × ℤ, Wallwise P (fun ω => code (N79_1FedPsd.pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ)) fun κ ω => LateGoodS p I x V c ε κ₀ i.s b i.k i.o i.ρ (turn n.2 (D κ n.1)) ω.1 :=
    fun n => (g1 p I hp hI hs ht x hx L hL V hV c ε h0 hε hm i.s b hb0 i.k i.o i.ρ hi.pos hi.ball fun κ => turn n.2 (D κ n.1)).pull measurable_fst
      (by rw [hP.fst])
  have k2 : ∀ n, Wallwise P (fun ω => code (wallOf (i.wal p I c ε ω.2) i.o i.ρ)) fun κ ω =>
      TurnGoodS p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2 :=
    fun n => (g2 (-(i.y : ℝ)) _ hi.turn hi.ready hi.ready' i.o i.ρ hi.pos fun κ => D κ n).pull measurable_snd hP.snd
  have k1' : Wallwise P (fun ω => code (N79_1FedPsd.pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ)) fun κ ω => ∀ n : ℕ × ℤ, LateGoodS p I x V c ε κ₀ i.s b i.k i.o i.ρ (turn n.2 (D κ n.1)) ω.1 := by
    refine ⟨(k1 0).1, ?_⟩
    filter_upwards [ae_all_iff.2 fun n => (k1 n).2] with κ h
    exact ae_all_iff.2 h
  have k2' : Wallwise P (fun ω => code (wallOf (i.wal p I c ε ω.2) i.o i.ρ)) fun κ ω =>
      ∀ n, TurnGoodS p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2 := by
    refine ⟨(k2 0).1, ?_⟩
    filter_upwards [ae_all_iff.2 fun n => (k2 n).2] with κ h
    exact ae_all_iff.2 h
  -- the wall is linked
  have hl : ∀ᵐ ω ∂P, Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hP.snd.ae_le (N79_1Clo.line_geom hp.1 hb hi.ready'))] with ω h
    exact wall_linked h.2.1 _ (by exact_mod_cast hi.pos)
  set N : Set (Cod × HField) := (BadLate p I x c ε κ₀ i b)ᶜ ∪ {ω | ¬ (restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2 ∧
    Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ)} with hN
  have hN0 : NullMeasurableSet N P := (g6 p I hp hI hs ht x hx L hL c ε P hP i hi b).compl.union (NullMeasurableSet.of_null (ae_iff.1 (hP.same.and hl)))
  have key := both_walls k1' k2' hX hN0 fun κ ω _ e2 h1 h2 => by
    by_cases hsm : restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2 ∧ Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ
    · exact Or.inl (not_bad_lateS hp hi hmk hD hsm.1 hsm.2 e2 (fun n m => h1 (n, m)) h2)
    · exact Or.inr hsm
  filter_upwards [key, hP.same.and hl] with ω h1 h2 h3
  obtain ⟨A, d, t, τ, M, hn⟩ := h3
  rcases h1 (congrArg code M.wall) with h4 | h4
  · exact h4 ⟨A, d, t, τ, M, hn⟩
  · exact h4 h2

/-- **At a repeated contact the path stays on the line of the edge.** The proof of `N79_1FedPtd.stays_late`. -/
theorem stays_lateS {κ₀ : ℝ} (g1 : LateDoorS κ₀) (g3 : RootLateS κ₀) (g4 : DoorList) {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} (hV : Reader V) (g6 : LateEvent κ₀)
    (g2 : RawForS p.q V (I.edgeSteps p c ε))
    (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ w ∂L (refWord p I), ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
        Stays p I h A c ε y t τ := by
  by_cases hO : 0 < ε ∧ 2 * (ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < mid I x
  swap
  · exact .of_forall fun w A _ h _ y a t τ hR => absurd ⟨hR.ok.pos, hR.ok.small, hR.ok.lt⟩ hO
  obtain ⟨P, hPf, hP⟩ := N79_1FedPsd.coupled (c := c) hp hI hs ht hL hO.1 hO.2.1
  refine of_code (Q := fun w => ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ →
        Stays p I h A c ε y t τ) hp hI hs ht hL hP ?_
  have h1 : ∀ᵐ ω ∂P, ∀ (i : Idx) (b : ℚ≥0), i.Ok p I c ε ∧ i.m = i.k ∧ (2 * b : ℝ) ≤ κ₀^2 → ω ∉ BadLate p I x c ε κ₀ i b := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun b => ?_
    by_cases hi : i.Ok p I c ε ∧ i.m = i.k ∧ (2 * b : ℝ) ≤ κ₀^2
    · exact (not_bad_late_aeS g1 g4 g6 hV g2 hp hI hs ht hx hL hO.1 hO.2.1 hO.2.2 hP hi.1 hi.2.1 hi.2.2).mono fun ω h _ => h
    · exact .of_forall fun ω h => absurd h hi
  filter_upwards [h1, g3 p I hp hI hs ht x hx L hL c ε P hP] with ω k1 k2 A hA h hh y a t τ hR
  obtain ⟨hτ, i, hi, hmk, b, d, τ', hb, M, O, hO', hsub⟩ := k2 A hA h hh y a t τ hR
  refine ⟨hτ, ?_⟩
  obtain ⟨w, hw, hw1, hon⟩ : ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace := by
    by_contra hn
    exact k1 i b ⟨hi, hmk, hb⟩ ⟨A, d, t, τ', M, hn⟩
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run A).continuousAt.eventually_mem hO')
  refine ⟨min w (t + δ/2), lt_min hw (by linarith), (min_le_left _ _).trans_lt hw1, fun v hv => ?_⟩
  have h3 := hv.2.trans (min_le_right w (t + δ/2))
  exact hsub ⟨hon v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩, hnear (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1])⟩

end

/-- **The path stays on the line**, from the new texts. The proof of `N79_1FedPtd.stayAll_of_late`. -/
theorem stayAll_of_lateS {κ₀ : ℝ} (g1 : LateDoorS κ₀) (g2 : RawFlatS) (g3 : RootLateS κ₀) (g4 : DoorList) (g5 : ValueRead) (g6 : LateEvent κ₀) : StayAll := by
  intro p I hp hI hs ht x hx L hL
  obtain ⟨V, hV⟩ := g5
  have k0 : ∀ᵐ w ∂L (refWord p I), ∀ c ε : ℚ, Const (I.edgeSteps p c ε) → ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → Stays p I h A c ε y t τ := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
    by_cases hc : Const (I.edgeSteps p c ε)
    · filter_upwards [stays_lateS (c := c) (ε := ε) g1 g3 g4 hV g6 (g2 p.q hp.1 V hV _ (edgeSteps_spec p I (c : ℝ) ε).1 hc) hp hI hs ht hx hL] with w k _ using k
    · exact .of_forall fun w h => absurd h hc
  filter_upwards [k0, ae_all_iff.2 fun c : ℚ => ae_all_iff.2 fun ε : ℚ => no_end (rootDoor_of_late (rootLate_of_S g3)) hp hI hs ht hx hL c ε, edge_simple hp hI hs ht hx hL,
    refs_lines ⟨hp, hI, hs, ht, hx, hL⟩, N79_1FedMis.missStep p I hp hI hs ht x hx L hL] with w k1 k2 k3 k4 k5 A hA h hh c ε y a t τ hR
  have hτ := k2 c ε A hA h hh y a t τ hR
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have hj := (k5 A hA h hh).1 t ⟨ht0, hR.lt1⟩ hR.base
  have hy : A.run t = pt ((hgtA A t : ℂ) * Complex.I) := by
    have h1 := line_pt hA ⟨ht0.le, hR.lt1.le⟩
    obtain ⟨z, hz, e⟩ := hR.base
    rw [← e]
    refine congrArg pt (Complex.ext ?_ ?_)
    · rw [show z.re = 0 from hz]; simp
    · simp [hgtA, ← e]
  obtain ⟨c', ε', y', a', τ', h1, h2, O, hO, hsub⟩ := flat_win (k4 h hh) (fun c ε y hO => k3 c ε y hO h hh) hA.1 hR hτ hy hj
  obtain ⟨-, w', hw, hw1, hon⟩ := k1 c' ε' h1 A hA h hh y' a' t τ' h2
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run A).continuousAt.eventually_mem hO)
  refine ⟨hτ, min w' (t + δ/2), lt_min hw (by linarith), (min_le_left _ _).trans_lt hw1, fun v hv => ?_⟩
  have h3 := hv.2.trans (min_le_right w' (t + δ/2))
  exact hsub ⟨hon v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩, hnear (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1])⟩

/-- **`StayRepeatHold` from the new texts.** `LateEvent`, `DoorList` and `ValueRead` are the old ones (all three are proved). -/
theorem stayHold_of_lateS {κ₀ : ℝ} (g1 : LateDoorS κ₀) (g2 : RawFlatS) (g3 : RootLateS κ₀) (g4 : DoorList) (g5 : ValueRead) (g6 : LateEvent κ₀) : StayRepeatHold :=
  stayHold_of_all (stayAll_of_lateS g1 g2 g3 g4 g5 g6)

end IGBlueprint.Lib.N79_1FedPte
