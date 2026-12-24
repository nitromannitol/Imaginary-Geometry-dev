import IGBlueprint.Lib.N78_MokGlu
import IGBlueprint.Lib.N78_MokCnt
import IGBlueprint.Lib.N78_2Measure

/-!
# Node 78.1: the pieces fix the path up to the last chamber

`past_same`: two ordered partners of a held path with the same pieces in the complete chambers agree up to the entrance of the last chamber (the third
clause of `N78_Mok.GlueStep`). The proof is that of `Root782.past_determined`, without the laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Root782
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N77_4 (extPath uc)
open IGBlueprint.Lib.N78_LastChamber (Path)

attribute [-instance] IGBlueprint.curveTopology

/-- The two arcs of the held path, found from one partner, are around every partner. -/
theorem between_arcs {I : AnnularCut} (hI : I.marked) (hs : I.separated) {A : Curve} {s : Bool} {b c : ℝ → ℂ} {h h' : ℝ}
    (Pb : Path I.modulus (if s then I.force else I.driver) h b) (Pc : Path I.modulus (if s then I.force else I.driver) h' c)
    (tB : (I.pieces A s).1.trace = pt '' (b '' Icc 0 1)) (tC : (I.pieces A s).2.trace = pt '' (c '' Icc 0 1))
    (B : Curve) (hBo : I.ordered (if s then (A, B) else (B, A))) :
    N78_Determine.Between I.modulus (if s then I.force else I.driver) b c B := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨b', c', k, k', Pb', Pc', hB', low', high', tB', tC', -⟩ := past_legs I hI hs A s B hBo
  have inj : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
  have eb := N78_Determine.range_eq Pb Pb' ((image_injective.2 inj) (tB.symm.trans tB'))
  have ec := N78_Determine.range_eq Pc Pc' ((image_injective.2 inj) (tC.symm.trans tC'))
  have Lx := (hB'.cross hm).properLine hm
  refine ⟨hB', N29_5Fin.below_of_down (Pb.toCross.properLine hm) Lx ?_, N29_5Fin.below_of_up Lx (Pc.toCross.properLine hm) ?_⟩
  · rw [eb]; exact low'
  · rw [ec]; exact high'

theorem past_same (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool) (B0 B1 : Curve)
    (hB0 : I.ordered (if s then (A, B0) else (B0, A))) (hB1 : I.ordered (if s then (A, B1) else (B1, A)))
    (D : Chamber) (hD : D ∈ I.disks A s) (e : (closure D.U ∩ I.oneEdge).Nonempty)
    (same : ∀ E ∈ full I A s, E.piece B0 = E.piece B1) : B0.through {D.enter} = B1.through {D.enter} := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨b, c, h, h', Pb, Pc, hB, lowB, highB, tB, tC, Bs, Bst, a0, a1, eg, ga0, ga1⟩ := past_legs I hI hs A s B0 hB0
  have pass := passes I hI hs A B0 s hB0 D hD e
  have ent : D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace := hD.2.2.2.1
  obtain ⟨_, ⟨sb, hsb, rfl⟩, esb⟩ : D.enter ∈ pt '' (b '' Icc 0 1) := tB ▸ ent.1
  obtain ⟨_, ⟨rc, hrc, rfl⟩, erc⟩ : D.enter ∈ pt '' (c '' Icc 0 1) := tC ▸ ent.2
  have eβ : extPath b sb = extPath c rc := by
    rw [N77_4.extPath_mid _ hsb, N77_4.extPath_mid _ hrc]
    exact OnePoint.coe_injective (esb.trans erc.symm)
  have Denter : D.enter = pt (extPath b sb) := by rw [N77_4.extPath_mid _ hsb, esb]
  have short : (extPath b sb).re < I.modulus := by
    rw [N77_4.extPath_mid _ hsb]
    refine lt_of_le_of_ne (Pb.re sb hsb).2 fun d => pass.2 ?_
    exact esb ▸ mem_image_of_mem pt (show b sb ∈ {z : ℂ | z.re = I.modulus} from d)
  rw [Denter]
  refine N78_Determine.through_eq hm Pb Pc (between_arcs hI hs Pb Pc tB tC B0 hB0) (between_arcs hI hs Pb Pc tB tC B1 hB1) hsb eβ
    fun q1 q2 r1 r2 pk => ?_
  -- the pocket is a complete chamber
  have F := N78_Determine.facts hm Pb Pc hsb short pk
  have comp := F.comp
  obtain ⟨p0, ps, L⟩ := pk
  have i1 : q1 ∈ Icc (0 : ℝ) 1 := ⟨p0, L.lt.le.trans (ps.trans hsb.2)⟩
  have i2 : q2 ∈ Icc (0 : ℝ) 1 := ⟨p0.trans L.lt.le, ps.trans hsb.2⟩
  rw [← tB, ← tC] at comp
  have order := N78_DetCurves.first_mono Bs Pb.cont Pb.inj tB (Bst.trans (by rw [Pb.zero]; try (cases s <;> rfl))) i1 i2 L.lt
  rw [← N77_4.extPath_mid b i1, ← N77_4.extPath_mid b i2] at order
  refine same (N78_Determine.chamber b c q1 q2 r1 r2) ⟨⟨comp, F.chart, ?_, ?_, Or.inr ⟨?_, order⟩⟩, F.far⟩
  · refine image_mono ?_
    rw [eg]
    exact subset_inter (F.above.trans ga0.2) (F.below.trans ga1.1)
  · show _ ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace
    rw [tB, tC]; exact F.enter
  · show _ ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace
    rw [tB, tC]; exact F.leave

end IGBlueprint.Lib.N78_Muf
