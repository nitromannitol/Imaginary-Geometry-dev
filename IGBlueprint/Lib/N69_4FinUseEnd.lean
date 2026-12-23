import IGBlueprint.Lib.N69_4FinUseDns
import IGBlueprint.Lib.N69_4FinAsm

/-!
# The full range of the lower programs, gap by gap

`lowRead`, `lowProgramRange`: the text of the shared main (`S69CopiesData`, `S70RangeData`). **`low_range`**: `lowProgramRange` for every hit book, from 66.3 and
42.2 alone. This is the statement of node 70.2; the slit copies, the first genuine landing and the mirrored alphabet are not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (programLift lowList)
export IGBlueprint.HitProgram (pending)
export IGBlueprint.HitProgram (origin)
export IGBlueprint.HitBook (reached ranges)
export IGBlueprint.RoundCell (tracesGap)

/-- `lowRead` of the shared main. -/
def lowRead (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ s, W (.extreme s) = Z s) ∧
  (∀ p ∈ lowList D,
    let B := W p
    let A := B.map (coverDisk u)
    B.Simple ∧ programLift u A B ∧ A.initialAgreement (origin p K w u g) ∧ B.trace ⊆ Z.closed ∧
      ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y → B.precedes x y) ∧
  ∀ C ∈ Z.disks, ∃ d : RoundCell, d.coverValid K w u Z C ∧ tracesGap d K u C X g ∧
    ∀ p ∈ HitProgram.dictionary D,
      let B := W p
      let q := pending p D u (B.through {C.leave})
      let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
      let v := q.result D (coverDisk u ∘ d.f) k c
      v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map d.f

/-- `lowProgramRange` of the shared main: the statement of 70.2. -/
def lowProgramRange (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) :=
  ∀ᵐ g ∂w.field K,
    ∃ B, lowRead D K w u g B ∧
    let W := fun p => (B p).map (coverDisk u)
    let X := radialPath K w u g
    X.trace = ranges D W ∧
    (fullLift K w u g).trace = closure (⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D (W p) p.tests), (B p).trace)

/-- The lift property and the containment of a simple path on the lift. -/
theorem lift_facts {K : ℝ} {w : Word} {u : ℂ} {g : HField} {p : HitProgram} {B : Curve} (hs : properShape K w u g (geometricBanks K w u g))
    (h1 : B.Simple) (h2 : B.start = pt 0) (h3 : B.finish = pole) (h4 : B.trace ⊆ (fullLift K w u g).trace)
    (h5 : (B.map (coverDisk u)).initialAgreement (origin p K w u g)) :
    B.Simple ∧ programLift u (B.map (coverDisk u)) B ∧ (B.map (coverDisk u)).initialAgreement (origin p K w u g) ∧
      B.trace ⊆ (geometricBanks K w u g).closed ∧ ∀ x ∈ (geometricBanks K w u g).contacts, ∀ y ∈ (geometricBanks K w u g).contacts,
        (geometricBanks K w u g .left).precedes x y → B.precedes x y := by
  refine ⟨h1, ⟨h2, h3, ?_, h4.trans hs.1.2.2.1, hs.1.2.2.2.2.1.mono h4, rfl⟩, h5, N69_4Fin.low_order hs h4 h2 h3⟩
  rintro ⟨t, ht, e⟩
  exact ht.1.ne' (h1 ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h2.symm))

/-- **The range at one field.** -/
theorem Sit.range {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {d : Chamber → RoundCell} (S : Sit D K w u g d) (hu : u ∈ H) {Q : HField → Prop}
    (H0 : N69_1Rch.Site rationalAngles D K w u Q g d)
    (hth : ∀ θ ∈ rationalAngles, ∃ x ∈ N69_1Fin.commonInterior (geometricBanks K w u g), ∃ B, N69_1Rch.Threads rationalAngles D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (N69_1Fin.rayD K w u θ g).part 0 t)
    (hst : ∀ s : Side, ((geometricBanks K w u g s).map (coverOut u)).through (frontier half) = (outwardArrival K w u (s.θ + π) g).stem) :
    ∃ B, lowRead D K w u g B ∧ (radialPath K w u g).trace = ranges D (fun p => (B p).map (coverDisk u)) ∧
      (fullLift K w u g).trace = closure (⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D ((B p).map (coverDisk u)) p.tests), (B p).trace) := by
  have hs := S.shape
  have hb := N69_1Fin.ord_bk S.ord
  have h0 : ∀ p : HitProgram, ∃ c : Curve, p ∈ HitProgram.dictionary D → ∃ a, S.Sol p a ∧ c = Curve.ofFun (S.pth a) := fun p => by
    by_cases hp : p ∈ HitProgram.dictionary D
    · obtain ⟨a, ha⟩ := S.exists_sol (dict_pool hp); exact ⟨_, fun _ => ⟨a, ha, rfl⟩⟩
    · exact ⟨default, fun h => absurd h hp⟩
  choose V hV using h0
  set W : HitProgram → Curve := fun p => if p ∈ HitProgram.dictionary D then V p else
    if p = .extreme .right then geometricBanks K w u g .right else geometricBanks K w u g .left with hW
  have w1 : ∀ p ∈ HitProgram.dictionary D, W p = V p := fun p hp => ite_eq_left hp
  have w2 : ∀ s, W (.extreme s) = geometricBanks K w u g s := fun s => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (N69_4Fin.extreme_not s)]
    cases s
    · exact ite_eq_right fun h => by
        have h5 : (some (Side.left.θ + π) : Option ℝ) = some (Side.right.θ + π) := congrArg HitProgram.last h
        have h6 := Option.some.inj h5
        simp only [Side.θ, Side.sign] at h6
        linarith [Real.pi_pos]
    · exact ite_eq_left rfl
  have hW' : ∀ p ∈ HitProgram.dictionary D, ∃ a, S.Sol p a ∧ W p = Curve.ofFun (S.pth a) := fun p hp => by rw [w1 p hp]; exact hV p hp
  have hd := S.dense W hW'
  refine ⟨W, ⟨w2, fun p hp => ?_, fun C hC => ?_⟩, ?_, hd⟩
  · rcases hp with hp | ⟨s, rfl⟩
    · obtain ⟨a, ha, e⟩ := hW' p hp
      obtain ⟨e1, e2, e3, -, e5, -⟩ := S.whole ha.pool
      rw [e]
      exact lift_facts hs e1 e2 e3 e5 (S.initial H0 hp ha hth)
    · rw [w2 s]
      have b0 : (geometricBanks K w u g s).start = pt 0 := (S.ord.1 s).2.1.trans hs.2.1
      have bt : (geometricBanks K w u g s).trace ⊆ (fullLift K w u g).trace := fun z hz => hb.sub hz
      refine lift_facts hs (hb.simple s) b0 ((S.ord.1 s).2.2.trans hs.1.2.1) bt ?_
      exact N69_4Fin.bank_origin hu b0 (bt.trans hs.1.2.2.1) (hb.simple s) (hs.1.2.2.2.2.1.mono bt) (hst s)
  · refine ⟨d C, (S.cell C hC).valid, (S.cell C hC).draws, fun p hp => ?_⟩
    obtain ⟨a, ha, e⟩ := hW' p hp
    rw [e]
    exact S.reads ha hC
  · have hsub : (⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D ((W p).map (coverDisk u)) p.tests), (W p).trace) ⊆ (fullLift K w u g).trace := by
      rw [hd]; exact subset_closure
    have e1 : (radialPath K w u g).trace = coverDisk u '' (fullLift K w u g).trace := by
      rw [← hs.1.2.2.2.2.2]; exact N69_1Fin.tr_map S.cov_lift
    have e2 : (⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D ((W p).map (coverDisk u)) p.tests), ((W p).map (coverDisk u)).trace) =
        coverDisk u '' ⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D ((W p).map (coverDisk u)) p.tests), (W p).trace := by
      simp only [image_iUnion]
      refine iUnion₂_congr fun p hp => iUnion_congr fun hr => N69_1Fin.tr_map (S.cov_lift.mono fun z hz => hsub ?_)
      exact mem_iUnion₂.2 ⟨p, hp, mem_iUnion.2 ⟨hr, hz⟩⟩
    show _ = closure _
    rw [e1, e2]
    refine Subset.antisymm ?_ (closure_minimal (image_mono hsub) ((N4_1.isCompact_trace _).image_of_continuousOn S.cov_lift).isClosed)
    have hc : ContinuousOn (coverDisk u) (closure (⋃ p ∈ HitProgram.dictionary D, ⋃ (_ : reached D ((W p).map (coverDisk u)) p.tests), (W p).trace)) := by
      rw [← hd]; exact S.cov_lift
    calc _ = coverDisk u '' closure _ := by rw [← hd]
      _ ⊆ _ := hc.image_closure

/-- **70.2 from 66.3 and 42.2.** -/
theorem low_range (h66 : N50_1Fin.Open66_3) (h42 : N47_2Fin.Open42_2) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K) (hw : w.branching K)
    (hu : u ∈ H) (hD : D.forProfile w u) : lowProgramRange D K w u := by
  have hU := N69_1Fin.stem_used h66
  obtain ⟨Q, hQ, hθ⟩ := N69_1Rch.germ_of (A := rationalAngles) hU hK
  have h1 := N69_1Rch.cell_ae (A := rationalAngles) h66 h42 D hK hw hu hQ
  have h2 : ∀ᵐ g ∂w.field K, ∀ θ ∈ rationalAngles, ∃ x ∈ N69_1Fin.commonInterior (geometricBanks K w u g), ∃ B,
      N69_1Rch.Threads rationalAngles D K w u Q θ g x B ∧ ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (N69_1Fin.rayD K w u θ g).part 0 t :=
    (ae_ball_iff (N69_1Rch.Alph.count (A := rationalAngles))).2 fun θ h => hθ D w u hD.1 hw hu θ h
  filter_upwards [h1, h2, cel_ae h66 h42 D hK hw hu, (h66 K w u hK hw hu).1.2.2, (hU K w u hK hw hu).2] with g g1 g2 g3 g4 g5
  have h3 : ∀ C, ∃ d, (C ∈ N69_1Fin.Gaps (geometricBanks K w u g) → N69_1Rch.Cell rationalAngles D K w u Q g C d) ∧
      (C ∈ (geometricBanks K w u g).disks → Cel D K w u g C d) := fun C => by
    by_cases h : C ∈ N69_1Fin.Gaps (geometricBanks K w u g)
    · obtain ⟨x, hx, hB⟩ := id h
      obtain ⟨d, hd⟩ := g1 x hx C hB
      exact ⟨d, fun _ => hd, fun _ => cel_old hd⟩
    · by_cases h' : C ∈ (geometricBanks K w u g).disks
      · obtain ⟨d, hd⟩ := g3 C h'
        exact ⟨d, fun h'' => absurd h'' h, fun _ => hd⟩
      · exact ⟨⟨id, fun _ _ => 0, N69_1Fin.wallB K⟩, fun h'' => absurd h'' h, fun h'' => absurd h'' h'⟩
  choose d hd using h3
  exact Sit.range ⟨g4.1, fun C => (hd C).2⟩ hu ⟨g4.1, fun C => (hd C).1⟩ g2 g5

end IGBlueprint.Lib.N69_4Use
