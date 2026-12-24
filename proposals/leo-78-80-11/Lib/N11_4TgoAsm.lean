import IGBlueprint.Lib.N11_4Tgo
import IGBlueprint.Lib.N11_4TgaEnd

/-! # Node 11.4, `TrimGateStmt` with the clause `first`

The assembly of `N11_4TgaAsm` once more; its last step now gives the clause `first` too. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tga
open IGBlueprint.Lib.N11_4Sqg (Pair Arc RefGate RefStep WindowStep lft rgt)

/-- `TrimGateStmt` with the clause `first` for each chord. -/
def TrimGateFirst (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ →
  ∃ (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ∀ i, ContinuousOn (W z i) withRails) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimGateAt J₀ J₁ κ phys W x ∧
      ∀ i, phys (x.key J₀ J₁ κ) i ⟨-2, 1/2⟩ ∈ firstPart J₀ J₁ κ phys x

/-- It says more than `TrimGateStmt`. -/
theorem TrimGateFirst.stmt {κ : Shape} (h : TrimGateFirst κ) : TrimGateStmt κ := by
  intro J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ L₁
  obtain ⟨phys, W, h1, h2, h3, h4, h5⟩ := h J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ L₁
  exact ⟨phys, W, h1, h2, h3, h4, fun x ok hs => (h5 x ok hs).1⟩

/-- **The gates with the clause `first`**, from the parts. -/
theorem trimGateFirst_of' (hR : RefStep) (hW : WindowStep) (hF : FaceStep) (hS : ShutStep) (h0 : FitsStep .redraw) (h1 : HullStep .redraw) (h2 : ArcStep .redraw)
    (h3 : SiteStep .redraw) (h4 : OrderStep .redraw) (h5 : ExitStep .redraw) (h6 : ReadStep .redraw) : TrimGateFirst .redraw := by
  intro J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ _
  obtain ⟨n, N, C, KA, KB, ix, mx, S, hH⟩ := h1 J₀ hE.ok₀ L₀
  obtain ⟨m1, m2, m3, m4, hA⟩ := h2 J₀ J₁ hE a₀ a₁
  obtain ⟨M, E, δ, R, g, T⟩ := table_of hR hW (KB := fun s => KB (departSide J₀.e s)) fun i s => S i _
  have main : ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (N (ix (slim J₀ .redraw (x.key J₀ J₁ .redraw).2.1))) (C (ix (slim J₀ .redraw (x.key J₀ J₁ .redraw).2.1))) KA KB ∧
      Seats x.d (flk J₀ x) x.P.trace (scl J₀ x) (backN J₀ .redraw) (M (ix (slim J₀ .redraw (x.key J₀ J₁ .redraw).2.1))) (E (ix (slim J₀ .redraw (x.key J₀ J₁ .redraw).2.1)))
        (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (fun s => arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)) ∧
      ∀ s, RefGate (M (ix (slim J₀ .redraw (x.key J₀ J₁ .redraw).2.1)) s) (E (ix (slim J₀ .redraw (x.key J₀ J₁ .redraw).2.1)) s)
        (lft (ori s) (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)))
        (rgt (ori s) (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s))) δ
        (g (ix (slim J₀ .redraw (x.key J₀ J₁ .redraw).2.1)) s (lft (ori s) (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)),
          rgt (ori s) (arcA J₀ .redraw (x.key J₀ J₁ .redraw).2.1) (arcB J₀ .redraw (x.key J₀ J₁ .redraw).2.1 (departSide J₀.e s)))) := by
    intro x ok hs
    have hf := h0 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hs
    have H := hH _ hf
    have Q := seats_of h3 h4 h5 hE a₀ a₁ hr₀ hr₁ hρ L₀ ok hs hf (S _) H (hA r₀ r₁ ρ N₀ B₀ x ok hs).2 (T.pair _) (T.subN _) (T.subC _) (T.apart _)
    exact ⟨H, Q, fun s => T.gate _ s _ _ H.iniA (H.iniB _) (hF _ _ _ _ _ _ _ _ _ _ (Q.seat s))⟩
  refine ⟨fun k i => pic J₀ .redraw ix g k.1.1 k.2.1 i, fun z i => pic J₀ .redraw ix g z.1.1 (trimKey J₀ z) i, pic_meas mx T.meas m1 m2 m3 m4,
    ⟨univ, MeasurableSet.univ, fun _ _ _ => mem_univ _, fun z _ i => pic_cont T _ _ i⟩, ⟨δ, T.pos, T.one, ?_⟩, ⟨R, ?_⟩, fun x ok hs => ?_⟩
  · rintro _ ⟨x, ok, hs, rfl⟩ i
    have G := (main x ok hs).2.2 (sd i)
    have hi := fun p hp => (gate_in G (p := p) hp).1
    obtain ⟨_, _, _, _, _, G⟩ := G
    obtain ⟨e, he, k1, k2⟩ := G.conf
    rw [min_eq_left T.one] at he
    exact ⟨e, he, conf_dil ⟨T.pos.trans_le he.1, he.2⟩ hi _ k1 k2⟩
  · rintro _ ⟨x, ok, hs, rfl⟩ i
    have rc : rCenter ∈ N11_4Scw.inner := ⟨⟨by simp [rCenter], by simp [rCenter]; norm_num⟩, by simp [rCenter]; norm_num⟩
    obtain ⟨k1, k2, -⟩ := gate_in ((main x ok hs).2.2 (sd i)) rc
    left
    have h := T.lies _ (sd i) _ (subset_closure k1) k2
    have e := dil_level (J₀.e.sign * x.D₀) k1
    show |level (dilation (Real.exp (J₀.e.sign * x.D₀)) _) - J₀.e.sign * x.D₀| ≤ R
    rw [e, add_sub_cancel_right]
    exact h
  · obtain ⟨H, Q, G⟩ := main x ok hs
    obtain ⟨e1, e2⟩ := hA r₀ r₁ ρ N₀ B₀ x ok hs
    have hf := h0 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x ok hs
    have a := (h3 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ x ok hs hf _ _ KA KB (S _ .left).pair H .left).2.2.1
    have R := h6 J₀ J₁ hE a₀ a₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ L₀ x ok hs _ _ KA KB (S _ .left).pair H _ (fun k i => pic J₀ .redraw ix g k.1.1 k.2.1 i)
      (fun z i => pic J₀ .redraw ix g z.1.1 (trimKey J₀ z) i) (T.subC _) a e2 (fun i p _ => congrFun (pic_slim ix g x.D₀ e1 i) p) (hS _ _ _ _ _ _ _ _ _ _ _ Q T.pos G)
    exact ⟨R, first_of hE a₀ ok a (seenStep Q G) R⟩

/-- **The gates of the trimmed record at the redrawn chord, with the clause `first`**, from L1. -/
theorem trimGateFirst_of_hull (h1 : HullStep .redraw) : TrimGateFirst .redraw :=
  trimGateFirst_of' (N11_4Sqg.refStep_of N11_4Sqi.chartStep N11_4Sqj.coverStep N11_4Sqk.roomStep N11_4Sql.pickStep) N11_4Sqp.windowStep faceStep shutStep
    (N11_4Tgf.fitsStep _) h1 N11_4Tgf.arcStep siteStep N11_4Tgh.orderStep exitStep N11_4Tgj.readStep

end IGBlueprint.Lib.N11_4Tgo
