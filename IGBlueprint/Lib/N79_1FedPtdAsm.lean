import IGBlueprint.Lib.N79_1FedPtdPts
import IGBlueprint.Lib.N79_1FedRwdSml

/-!
# Node 79.1: the assembly of the repeated contact with the late texts

`stayHold_of_late : LateDoor κ → RawFlat → RootLate κ → DoorList → ValueRead → LateEvent κ → StayRepeatHold`, for one `κ`. The proof is the one of
`N79_1FedRwdAsm` and `N79_1FedRwdSml`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd
open IGBlueprint.Lib.N79_1RulBas (lowAngle)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot)
open IGBlueprint.Lib.N79_1FedTsd
open IGBlueprint.Lib.N79_1PosSta (jumps height_const edgeSteps_spec)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd pd_pc)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

section
variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {c ε : ℚ} {L : CircleWord → Measure DiskPair}

/-- **Off the bad set, with some turn of the door.** -/
theorem not_bad_late {i : Idx} {κ₀ : ℝ} {b : ℚ≥0} (hi : i.Ok p I c ε) {D : (ℕ → ℝ) → ℕ → Door} (hD : ∀ K : Set ℂ, IsClosed K → K.Nonempty → Linked K i.o i.ρ → Enough K i.o i.ρ (D (code K)))
    {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {ω : Cod × HField} (hs : restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2) {κ : ℕ → ℝ}
    (hl : Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ) (hκ : code (wallOf (i.wal p I c ε ω.2) i.o i.ρ) = κ) (h1 : ∀ (n : ℕ) (m : ℤ), LateGood p I x V c ε κ₀ i.s b i.k i.o i.ρ (turn m (D κ n)) ω.1)
    (h2 : ∀ n, TurnGood p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2) : ω ∉ BadLate p I x c ε κ₀ i b := by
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
  obtain ⟨m, y, hy, O, hO, hOy⟩ := h2 n hon τ M.time' a2
  have hon' := on_turn hon m
  have hg : (turn m d').read (chi p.q) (readHalf p I c ε (pd ω.1).2) = (turn m d').read (chi p.q) ω.2 := by rw [← hs]; exact read_restrict hon' hi.ball _ _
  have hp := (h1 n m (M.wall ▸ hon') (Free.small (d' := turn m (D κ n)) M.free M.on hon' hsub) M.short A M.line t M.time M.new M.soon a1) y
  rw [hg] at hp
  have hp := hp hy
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

/-- **For one choice of the rational data the path does not leave the line `L`.** -/
theorem not_bad_late_ae {κ₀ : ℝ} (g1 : LateDoor κ₀) (g4 : DoorList) (g6 : LateEvent κ₀) {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} (hV : Reader V) (g2 : RawFor p.q V (I.edgeSteps p c ε))
    (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (h0 : 0 < ε) (hε : 2 * (ε : ℝ) < min π I.modulus) (hm : (ε : ℝ) < mid I x)
    {P : Measure (Cod × HField)} [IsFiniteMeasure P] (hP : Coupled p I L c ε P) {i : Idx} (hi : i.Ok p I c ε) {b : ℚ≥0} (hb0 : (2 * b : ℝ) ≤ κ₀^2) : ∀ᵐ ω ∂P, ω ∉ BadLate p I x c ε κ₀ i b := by
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨hp1, -⟩ := kernel_snd hp hI hs ht hL
  have hb := (N79_1PosSta.edgeSteps_spec p I (c : ℝ) ε).1
  have := HalfDiscLine.prob_steps hb
  have hf : IsFiniteMeasure ((L (refWord p I)).map pc) := inferInstance
  obtain ⟨D, hD⟩ := exists_list g4 (i.o : ℝ) i.ρ
  have hX : MeasurableSet {z : (ℕ → ℝ) × (ℕ → ℝ) | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have k1 : ∀ n : ℕ × ℤ, Wallwise P (fun ω => code (pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ)) fun κ ω => LateGood p I x V c ε κ₀ i.s b i.k i.o i.ρ (turn n.2 (D κ n.1)) ω.1 :=
    fun n => (g1 p I hp hI hs ht x hx L hL V hV c ε h0 hε hm i.s b hb0 i.k i.o i.ρ hi.pos hi.ball fun κ => turn n.2 (D κ n.1)).pull measurable_fst
      (by rw [hP.fst])
  have k2 : ∀ n, Wallwise P (fun ω => code (wallOf (i.wal p I c ε ω.2) i.o i.ρ)) fun κ ω =>
      TurnGood p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2 :=
    fun n => (g2 (-(i.y : ℝ)) _ hi.turn hi.ready hi.ready' i.o i.ρ hi.pos fun κ => D κ n).pull measurable_snd hP.snd
  have k1' : Wallwise P (fun ω => code (pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ)) fun κ ω => ∀ n : ℕ × ℤ, LateGood p I x V c ε κ₀ i.s b i.k i.o i.ρ (turn n.2 (D κ n.1)) ω.1 := by
    refine ⟨(k1 0).1, ?_⟩
    filter_upwards [ae_all_iff.2 fun n => (k1 n).2] with κ h
    exact ae_all_iff.2 h
  have k2' : Wallwise P (fun ω => code (wallOf (i.wal p I c ε ω.2) i.o i.ρ)) fun κ ω =>
      ∀ n, TurnGood p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2 := by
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
    · exact Or.inl (not_bad_late hi hD hsm.1 hsm.2 e2 (fun n m => h1 (n, m)) h2)
    · exact Or.inr hsm
  filter_upwards [key, hP.same.and hl] with ω h1 h2 h3
  obtain ⟨A, d, t, τ, M, hn⟩ := h3
  rcases h1 (congrArg code M.wall) with h4 | h4
  · exact h4 ⟨A, d, t, τ, M, hn⟩
  · exact h4 h2

/-- **At a repeated contact the path stays on the line of the edge.** -/
theorem stays_late {κ₀ : ℝ} (g1 : LateDoor κ₀) (g3 : RootLate κ₀) (g4 : DoorList) {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} (hV : Reader V) (g6 : LateEvent κ₀) (g2 : RawFor p.q V (I.edgeSteps p c ε))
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
  have h1 : ∀ᵐ ω ∂P, ∀ (i : Idx) (b : ℚ≥0), i.Ok p I c ε ∧ (2 * b : ℝ) ≤ κ₀^2 → ω ∉ BadLate p I x c ε κ₀ i b := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun b => ?_
    by_cases hi : i.Ok p I c ε ∧ (2 * b : ℝ) ≤ κ₀^2
    · exact (not_bad_late_ae g1 g4 g6 hV g2 hp hI hs ht hx hL hO.1 hO.2.1 hO.2.2 hP hi.1 hi.2).mono fun ω h _ => h
    · exact .of_forall fun ω h => absurd h hi
  filter_upwards [h1, g3 p I hp hI hs ht x hx L hL c ε P hP] with ω k1 k2 A hA h hh y a t τ hR
  obtain ⟨hτ, i, hi, b, d, τ', hb, M, O, hO', hsub⟩ := k2 A hA h hh y a t τ hR
  refine ⟨hτ, ?_⟩
  obtain ⟨w, hw, hw1, hon⟩ : ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace := by
    by_contra hn
    exact k1 i b ⟨hi, hb⟩ ⟨A, d, t, τ', M, hn⟩
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run A).continuousAt.eventually_mem hO')
  refine ⟨min w (t + δ/2), lt_min hw (by linarith), (min_le_left _ _).trans_lt hw1, fun v hv => ?_⟩
  have h3 := hv.2.trans (min_le_right w (t + δ/2))
  exact hsub ⟨hon v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩, hnear (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1])⟩

end

/-- **The path stays on the line**, from the repaired part for steps with one constant. -/
theorem stayAll_of_late {κ₀ : ℝ} (g1 : LateDoor κ₀) (g2 : RawFlat) (g3 : RootLate κ₀) (g4 : DoorList) (g5 : ValueRead) (g6 : LateEvent κ₀) : StayAll := by
  intro p I hp hI hs ht x hx L hL
  obtain ⟨V, hV⟩ := g5
  have k0 : ∀ᵐ w ∂L (refWord p I), ∀ c ε : ℚ, Const (I.edgeSteps p c ε) → ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → Stays p I h A c ε y t τ := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
    by_cases hc : Const (I.edgeSteps p c ε)
    · filter_upwards [stays_late (c := c) (ε := ε) g1 g3 g4 hV g6 (g2 p.q hp.1 V hV _ (edgeSteps_spec p I (c : ℝ) ε).1 hc) hp hI hs ht hx hL] with w k _ using k
    · exact .of_forall fun w h => absurd h hc
  filter_upwards [k0, ae_all_iff.2 fun c : ℚ => ae_all_iff.2 fun ε : ℚ => no_end (rootDoor_of_late g3) hp hI hs ht hx hL c ε, edge_simple hp hI hs ht hx hL,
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

/-- **`StayRepeatHold` from the repaired part for steps with one constant and the five other parts.** -/
theorem stayHold_of_late {κ₀ : ℝ} (g1 : LateDoor κ₀) (g2 : RawFlat) (g3 : RootLate κ₀) (g4 : DoorList) (g5 : ValueRead) (g6 : LateEvent κ₀) : StayRepeatHold :=
  stayHold_of_all (stayAll_of_late g1 g2 g3 g4 g5 g6)

end IGBlueprint.Lib.N79_1FedPtd
