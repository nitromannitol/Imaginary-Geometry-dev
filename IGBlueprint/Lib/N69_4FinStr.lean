import IGBlueprint.Lib.N69_3FinDefs

/-!
# Node 69.4: the strong form, on the explicit journey of 69.2

`Strong`: 69.4 of the shared main, with one more clause: the paths of the two extreme programs are the two banks (used by 70.1). `realize`: the assembly for one field
and one journey (deterministic). `strong_of`: the strong form from 69.1, the strong form of 69.2 (`N69_3Fin.Strong69_2`), the part of 69.3 after the seam on the
explicit journey (`N69_3Fin.TailC`), `SideStep`, a part of 66.3 and 35.3. `of_strong`: the text of the shared main.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont Bk ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)

local notation "I" => unitInterval

/-- **69.4 with the banks**: the same `J` and `W` have the two banks as the paths of the extreme programs. -/
def Strong : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H) (_hD : D.forProfile w u),
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), realized J D K w u g W ∧ ∀ s, W (.extreme s) = geometricBanks K w u g s

theorem of_strong (h : Strong) : Statement := fun D K w u hK hw hu hD =>
  (h D K w u hK hw hu hD).mono fun _ h1 h2 => (h1 h2).imp fun _ h3 => h3.imp fun _ h4 => h4.1

/-- **The assembly for one field and one journey.** -/
theorem realize {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hu : u ∈ H) (hJ : J.ofAccess K w u g)
    (hs : properShape K w u g (geometricBanks K w u g))
    (g4 : ∀ s : Side, ((geometricBanks K w u g s).map (coverOut u)).through (frontier half) = (outwardArrival K w u (s.θ + π) g).stem)
    {W₁ : HitProgram → Curve} (k1 : N69_1Fin.reachCommon D K w u g W₁)
    (k2 : ∀ x ∈ commonInterior (geometricBanks K w u g), precedingRead D K w u g W₁ x)
    (y1 : J.fst.source ∈ (geometricBanks K w u g).contacts)
    (y2 : J.fst.source = pt 0 ∨ J.fst.source ∈ half ∧ beforeGenuine (geometricBanks K w u g .right) J.fst.source)
    (g6 : ∀ y ∈ (geometricBanks K w u g).contacts ∩ half, y ∈ (stem K w u g).trace ∩ ((stem K w u g).map (coverShift 1)).trace →
      beforeGenuine (geometricBanks K w u g .left) y)
    (hB : ∀ s, BankOk J D K w u g s)
    (hT' : ∀ q ∈ N69_1Fin.Pool, (∀ i l, q.tests = i::l → coverDisk u (seam J) ∉ pt '' D.tests i.2) → ∃ T, TailOk J D K w u g q T) :
    ∃ W : HitProgram → Curve, realized J D K w u g W ∧ ∀ s, W (.extreme s) = geometricBanks K w u g s := by
  have hO := hs.2.2.2.2.1.1
  have hbk := N69_1Fin.ord_bk hO
  have hc : seam J = pt 0 ∨ seam J ∈ commonInterior (geometricBanks K w u g) := y2.imp_right fun h => by
    refine ⟨⟨y1, h.1⟩, fun s => ?_⟩
    cases s
    · have hst : J.stem = stem K w u g := hJ.2.2.1
      have hm := hJ.2.2.2.2.2.2.2.1.2.2.2.2.2.1
      rw [hst] at hm
      exact g6 _ ⟨y1, h.1⟩ hm
    · exact h.2
  obtain ⟨W₀, m1, m2, m3⟩ := dict_paths hs k1 k2 y1 hc hT'
  choose! V hV using m1
  set W : HitProgram → Curve := fun p => if p ∈ HitProgram.dictionary D then V p else
    if p = .extreme .right then geometricBanks K w u g .right else geometricBanks K w u g .left with hW
  have w1 : ∀ p ∈ HitProgram.dictionary D, W p = V p := fun p hp => ite_eq_left hp
  have w2 : ∀ s, W (.extreme s) = geometricBanks K w u g s := fun s => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (extreme_not s)]
    cases s
    · exact ite_eq_right fun h => by
        have h5 : (some (Side.left.θ + π) : Option ℝ) = some (Side.right.θ + π) := congrArg HitProgram.last h
        have h6 := Option.some.inj h5
        simp only [Side.θ, Side.sign] at h6
        linarith [Real.pi_pos]
    · exact ite_eq_left rfl
  have hD' : ∀ p ∈ HitProgram.dictionary D, Pth J D K w u g p (W p) ∧ (W p).through {seam J} = (W₀ p).through {seam J} := fun p hp => by
    rw [w1 p hp]; exact hV p hp
  have hE : ∀ s, Pth J D K w u g (.extreme s) (W (.extreme s)) := fun s => by rw [w2 s]; exact pth_bank (hB s) hs hu (g4 s)
  have hr := m2 W hD'
  have hne := fst_ne hJ
  refine ⟨W, ⟨gates_of hJ hs.1.2.2.1 hs.1.2.2.2.2.1 (fun p hp => ?_) (w2 .right) (hB .right), y1, hc, hr, fun p hp => ?_, ?_⟩, w2⟩
  · rcases hp with hp | ⟨s, rfl⟩
    exacts [(hD' p hp).1, hE s]
  · rcases hp with hp | hp
    · refine seam_of (hD' p hp).1 hs hne fun B hB hx => ?_
      obtain ⟨d, -, -, h3⟩ := hr.2 B hB hx
      exact (h3 p hp).1
    · obtain rfl : p = .extreme .left := hp
      refine seam_of (hE .left) hs hne fun B hB hx => ?_
      rw [w2 .left]
      have p1 := hB.2.2.1 Side.left
      have p2 : (geometricBanks K w u g .left).precedes B.enter J.fst.source := (hbk.prec hB.1.1 y1.1).2 hx
      set L := geometricBanks K w u g .left with hL
      have hc : L.firstTime {J.fst.source} ∈ I := N4_1.firstTime_mem _ _
      have htr : (L.through {J.fst.source}).trace = L.run '' Icc 0 (L.firstTime {J.fst.source}) := N15_1.trace_part L le_rfl hc.1 hc.2
      have q1 : B.leave ∈ (L.through {J.fst.source}).trace := by
        rw [htr]; exact ⟨_, ⟨(N4_1.firstTime_mem L _).1, p1.2.2.trans p2.2.2⟩, first_run p1.1⟩
      have q2 : B.enter ∈ (L.through {J.fst.source}).trace := by
        rw [htr]; exact ⟨_, ⟨(N4_1.firstTime_mem L _).1, p2.2.2⟩, first_run p2.1⟩
      refine ⟨q1, q2, ?_⟩
      have r1 := (N47_2Fin.prefix_first hc q1).2
      have r2 := (N47_2Fin.prefix_first hc q2).2
      have hlt : L.firstTime {B.leave} < L.firstTime {B.enter} := p1.2.2.lt_of_ne fun e => N47_2Fin.disk_ne hB (by
        rw [← first_run p1.1, ← first_run p1.2.1, e])
      by_contra h
      have h' := not_le.1 h
      have := mul_le_mul_of_nonneg_left h'.le hc.1
      change L.firstTime {B.leave} = _ * (L.through {J.fst.source}).firstTime {B.leave} at r1
      change L.firstTime {B.enter} = _ * (L.through {J.fst.source}).firstTime {B.enter} at r2
      linarith
  · change closure (⋃ p ∈ HitProgram.dictionary D, ((W p).through {seam J}).trace) =
      ((fullLift K w u g).after ((fullLift K w u g).through {seam J})).trace
    rw [← m3]
    congr 1
    exact iUnion₂_congr fun p hp => by rw [(hD' p hp).2]

/-- **The strong form of 69.4 from its inputs.** -/
theorem strong_of (h1 : N69_1Fin.Statement) (h2 : N69_3Fin.Strong69_2) (h3 : N69_3Fin.TailC rationalAngles) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3)
    (hS : SideStep) : Strong := by
  intro D K w u hK hw hu hD
  filter_upwards [h1 D K w u hK hw hu hD, h2 K w u hK hw hu, (h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2, contact_ae h66 h35 hK hw hu,
    hS K w u hK hw hu, h3 D K w u hK hw hu hD] with g g1 g2 g3 g4 g5 g6 g7 hl
  obtain ⟨l, Ψ, α, hc⟩ := g2 hl
  obtain ⟨W₁, k1, k2⟩ := g1
  obtain ⟨hB, hT⟩ := g7 l Ψ α hc
  obtain ⟨y1, y2⟩ := g5 _ hc.acc
  exact ⟨_, realize hu hc.acc g3.1 g4 k1 k2 y1 y2 g6 hB fun q hq hx => (hT q hq hx).imp fun _ h => h.1⟩

end IGBlueprint.Lib.N69_4Fin
