import IGBlueprint.Lib.N69_3FinBan

/-!
# Node 69.3: the assembly

`realized_of`: on the explicit journey of 69.2, one family `W` of paths has all clauses of 69.3 and of 69.4, and its two extreme members are the two banks
(the proof is the one of `N69_4Fin.of_steps`, with the strong form of 69.2). `n69_3_of_steps`: 69.3 in the wording of the shared main. `n69_4_of_steps`: 69.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont Bk ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)
open IGBlueprint.Lib.N69_1Fin (commonInterior)
open IGBlueprint.Lib.N69_4Fin (SideStep Pth dict_paths contact_ae extreme_not fst_ne pth_bank gates_of seam_of realized gates stem)

local notation "I" => unitInterval

/-- **69.3 and 69.4 on the explicit journey, with the banks as the extreme paths.** -/
def Realized : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∃ l Ψ α, ∃ W : HitProgram → Curve, Can K w u g l Ψ α ∧
    realized (jny K (low K w u g) (stm K w u g) l Ψ α) D K w u g W ∧ ∀ s, W (.extreme s) = geometricBanks K w u g s

theorem realized_of (h1 : N69_1Fin.Statement) (h2 : Strong69_2) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3)
    (hS : SideStep) (hT : TailC rationalAngles) : Realized := by
  intro D K w u hK hw hu hD
  filter_upwards [h1 D K w u hK hw hu hD, h2 K w u hK hw hu, (h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2, contact_ae h66 h35 hK hw hu,
    hS K w u hK hw hu, hT D K w u hK hw hu hD] with g g1 g2 g3 g4 g5 g6 g7 hl
  obtain ⟨l, Ψ, α, h⟩ := g2 hl
  suffices key : ∀ J : SlitJourney, J.ofAccess K w u g → ((∀ s, BankOk J D K w u g s) ∧
      ∀ q ∈ PoolA rationalAngles, (∀ i l, q.tests = i::l → coverDisk u (seam J) ∉ pt '' D.tests i.2) → ∃ T, TailOk J D K w u g q T ∧
        (seam J = pt 0 → q.avoids D (pt 0) → (T.map (coverDisk u)).initialAgreement (origin q K w u g))) →
      ∃ W : HitProgram → Curve, realized J D K w u g W ∧ ∀ s, W (.extreme s) = geometricBanks K w u g s by
    obtain ⟨W, hW⟩ := key _ h.acc (g7 l Ψ α h)
    exact ⟨l, Ψ, α, W, h, hW⟩
  intro J hJ g7'
  obtain ⟨W₁, k1, k2⟩ := g1
  obtain ⟨hB, hT1⟩ := g7'
  have hT' : ∀ q ∈ Pool, (∀ i l, q.tests = i::l → coverDisk u (seam J) ∉ pt '' D.tests i.2) → ∃ T, TailOk J D K w u g q T := fun q hq hc =>
    (hT1 q hq hc).imp fun _ h => h.1
  obtain ⟨y1, y2⟩ := g5 J hJ
  have hs := g3.1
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
  · show closure (⋃ p ∈ HitProgram.dictionary D, ((W p).through {seam J}).trace) = ((fullLift K w u g).after ((fullLift K w u g).through {seam J})).trace
    rw [← m3]
    congr 1
    exact iUnion₂_congr fun p hp => by rw [(hD' p hp).2]

/-- **69.3 in the wording of the shared main.** -/
theorem n69_3_of_steps (h1 : N69_1Fin.Statement) (h2 : Strong69_2) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3) (hS : SideStep)
    (c1 : CopyStep rationalAngles) (c2 : JunctStep rationalAngles) (c3 : BankStep) (c4 : SeedStep rationalAngles) (c5 : SepStep) : Statement := by
  intro D K w u hK hw hu hD
  filter_upwards [realized_of h1 h2 h66 h35 hS (tailC_of alphabet_rational h66 c1 c2 c3 c4 c5) D K w u hK hw hu hD] with g hg hl
  obtain ⟨l, Ψ, α, W, -, h, -⟩ := hg hl
  exact ⟨_, W, h.1⟩

/-- **69.4 with the banks as the extreme paths**, in the wording of the shared main with one more clause. -/
theorem n69_4_of_realized (h : Realized) : ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∃ (J : SlitJourney) (W : HitProgram → Curve), realized J D K w u g W ∧
      ∀ s, W (.extreme s) = geometricBanks K w u g s := by
  intro D K w u hK hw hu hD
  filter_upwards [h D K w u hK hw hu hD] with g hg hl
  obtain ⟨l, Ψ, α, W, -, h, hb⟩ := hg hl
  exact ⟨_, W, h, hb⟩

theorem n69_4_text (h : Realized) : N69_4Fin.Statement := by
  intro D K w u hK hw hu hD
  filter_upwards [n69_4_of_realized h D K w u hK hw hu hD] with g hg hl
  obtain ⟨J, W, h, -⟩ := hg hl
  exact ⟨J, W, h⟩

end IGBlueprint.Lib.N69_3Fin
