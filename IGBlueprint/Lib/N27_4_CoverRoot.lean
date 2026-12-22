import IGBlueprint.Lib.N27_4_SelectedReading
import IGBlueprint.Lib.N27_4_PacketLanding
import IGBlueprint.Lib.N27_4_CoverPacket
import IGBlueprint.Lib.N27_4_Captured
import IGBlueprint.Lib.N27_4_UncoveredNull
import IGBlueprint.Lib.N27_4_CoverMeas
import IGBlueprint.Lib.N27_4_VTApply

/-! Almost surely every captured contact is covered by a valid reading (Node 27.4, card 267). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut IGBlueprint.N27_4LandingBank
open QuantumZipper (Hbar)

theorem clear_at_cut {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo t₀ 1)
    (he : value ((Ψ w).1.run s) = value ((Ψ w).2.run t))
    (ho : value ((Ψ w).1.run s) ∈ points p.obsWin) (hd : DifferentiableOn ℂ P IGBlueprint.H)
    (hm : ∀ y ∈ IGBlueprint.H, ∀ u : ℝ≥0, P y ≠ A.η u) :
    ∃ i : LocalRecSpec p, w ∈ localRec_Bobs Ψ e i ∧ CapClear f A (localRec_F Ψ i w) ∧
      CapSide Ψ i w ∧ (localRec_Robs Ψ i w).covers
        (boundaryPassage k g.α (Ψ w).1) (boundaryPassage k g.β (Ψ w).2) s t := by
  obtain ⟨j, s₀, t₁, l, K', U, ε, h, d, hsr, htr, hss, htt, hq, hw, hl, hin, hn, hsm, hsep, hgap, hout⟩ :=
    selected_disk_reading hsx hsy hsam hc hs ht he ho hd
  obtain ⟨_, hax, hmx, _, hvx⟩ := hsam.read_x hsx
  obtain ⟨hsy', hby, hmy, _, hvy⟩ := hsam.read_y hsy
  obtain ⟨i, hp, him⟩ := packet_landing d hd rfl rfl hsr htr hss htt he
    (hc.im_eq_zero hs ht he) hq hw hl hvx.cont hin hn hsm hsep hgap hout
  have fin : ∀ {c : Curve} {x : ℝ}, c.start = realPt x → MapsTo c.run (Ioc 0 1) half →
      ∀ v ∈ Icc (0 : ℝ) 1, c.run v ≠ pole := by
    intro c x h0 hmem v hv
    rcases hv.1.eq_or_lt with h0v | h0v
    · rw [← h0v, show c.run 0 = realPt x from h0]
      exact OnePoint.coe_ne_infty _
    obtain ⟨z, _, hz⟩ := hmem ⟨h0v, hv.2⟩
    rw [← hz]
    exact OnePoint.coe_ne_infty _
  have hz : (value ((Ψ w).2.run 0)).im = 0 := by
    rw [show (Ψ w).2.run 0 = realPt g.y from hby]
    rfl
  obtain ⟨n, ho', hs', hc'⟩ := cover_packet k hp hvx.cont hvy.cont
    (fun v hv => ⟨fin hax hmx v hv, fin hby hmy v hv⟩) hz hsy'
    (fun _ hv => hvy.mem ⟨hv.1,hv.2.le⟩) he
  refine ⟨addCalibration i n, ho', ?_, hs', hc'⟩
  change CapClear f A (localRec_F Ψ i w)
  intro z hz u
  obtain ⟨y, hy, hyz⟩ := him hz
  exact fun heq => hm y hy u (hyz.trans heq)

theorem cover_of_valid {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    (hxy : 0 < refTimeX e t_L t_R ∧ 0 < refTimeY e t_L t_R)
    (hv : ClearValid k e g p Ψ E f₀ a₀) :
    ClearCover k e g p Ψ E f₀ a₀ := by
  have ha := uncovered_null hk hg hc (uncovered_meas hk hg hc hv)
    (fun _ _ hsam _ _ _ _ _ _ hcut _ hs _ ht he ho hd hm => by
      obtain ⟨j,hb,hc',hs',hcov⟩ := clear_at_cut hxy.1 hxy.2 hsam hcut hs ht he ho hd hm
      exact ⟨j, ⟨hb, hc', hs'⟩, hcov⟩)
  refine (ae_restrict_iff' hc.hE).2 (ha.mono ?_)
  intro h hn hE w a b q hq hcap
  by_contra hbad
  exact hn ⟨hE, q.1, ⟨hq.1.1,hq.1.2.1⟩, q.2, ⟨hq.2.1.1,hq.2.1.2.1⟩, hq.2.2,
    captured_mem hq hcap, hbad⟩

/-- **Card 267.** -/
theorem card_clearCover {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of) :
    ClearCover k e g p Ψ E f₀ a₀ := by
  exact cover_of_valid hk hg hc (refTimes_pos hc) (clearValid_of_inputs hk hg hc)

end IGBlueprint.Lib.N27_4
