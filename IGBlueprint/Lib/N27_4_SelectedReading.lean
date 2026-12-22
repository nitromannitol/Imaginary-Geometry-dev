import IGBlueprint.Lib.N27_4_BankContact
import IGBlueprint.Lib.N27_4_DiskBase
import IGBlueprint.Lib.N27_4_LateRecord
import IGBlueprint.Lib.N27_4_PullLanding
import IGBlueprint.Lib.N27_4_EscapePatch
import IGBlueprint.Lib.N27_4_ClearPole
import IGBlueprint.Lib.N27_4_LivePatch
import IGBlueprint.Lib.N27_4_BankPatch
import IGBlueprint.Lib.N27_4_FullBase
import IGBlueprint.Lib.N27_4_CoverDefs
import IGBlueprint.Lib.N27_4_RefSample

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut IGBlueprint.N27_4LandingBank
open QuantumZipper (fwdHull fwdMapInv Hbar)
open QuantumZipper.RS (shiftDrive)

set_option maxHeartbeats 2200000 in
theorem selected_disk_reading {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo t₀ 1)
    (he : value ((Ψ w).1.run s) = value ((Ψ w).2.run t))
    (ho : value ((Ψ w).1.run s) ∈ points p.obsWin) (hd : DifferentiableOn ℂ P H) :
    let a := fun v => value ((Ψ w).1.run v)
    let b := fun v => value ((Ψ w).2.run v)
    ∃ (j : LocalRecSpec p) (s₀ t₁ l : ℝ) (K' : Set ℂ) (U : ℂ → ℂ) (ε : ℝ)
      (h : HeldCut e.opp.sign Q P f j.D.cball Set.univ a b X φ s₀ t₀ t₁),
      DiskReading Ψ j w h K' U ε ∧ localRec_sRec Ψ j w = s₀ ∧ localRec_tRec Ψ j w = t₁ ∧
      s₀ ≤ s ∧ t ∈ Ico t₁ 1 ∧ (j.q_inc : ℝ) < t₁ ∧
      (∀ u ∈ Icc (0 : ℝ) ((φ t : ℝ) - (φ t₁ : ℝ)),
        ‖loewnerTip (shiftDrive Q.toDrive.realDriver (φ t₁)) u‖ < capRatio*ε) ∧
      l ∈ Ioo s 1 ∧ MapsTo a (Icc s₀ l) j.D.ball ∧
      dist (b t₁) j.D.center < (j.D.rad : ℝ)*3/4 ∧
      K' ⊆ ball j.D.center ((j.D.rad : ℝ)*7/8) ∧
      (∃ ρ > 0, K' ⊆ ball (a s) ρ ∧
        ∀ (i : LocalRecSpec p) (F : ℂ → ℂ), MapsTo F (halfDisk 4) (ball (a s) ρ) →
          l ≤ localRec_uEx Ψ i w → ∃ m : ℕ, ∀ n : ℕ, denseHPt n ∈ halfDisk 4 → ∀ r : ℚ,
            localRec_uEx Ψ i w ≤ (r : ℝ) → (r : ℝ) ≤ 1 →
            1 / ((m : ℝ) + 1) < dist (F (denseHPt n)) (a r)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, (j.D.δ : ℝ) < dist (a v) (rotPole j.D (pythUnit j.u)) ∧
        (v ≤ t → (j.D.δ : ℝ) < dist (b v) (rotPole j.D (pythUnit j.u)))) ∧
      ((j.D.rad : ℝ) < dist (a 1) j.D.center ∧ (j.D.rad : ℝ) < dist (b 1) j.D.center ∧
        (j.D.rad : ℝ) < dist (b 0) j.D.center) := by
  obtain ⟨r,hr,hbank⟩ := bank_near_contact hsx hsy hsam hc hs ht he ho
  obtain ⟨D,m,l,K',d,hv,hobs,ha0,hold,hbk,hm,hl,ha,hK,hsm,hhalf,hd',hP,hsep,hout⟩ :=
    choose_disk_base hsx hsy hsam hc hs ht he ho hr hbank
  obtain ⟨j,s₀,t₁,ε,h,heD,hsr,htr,hss,ht₁,htt,hq,hin,hε,hmap,hw⟩ :=
    choose_late_record hsx hsy hsam hc hs ht he ho hv hobs hold hm hl ha hd' hP
  subst D
  obtain ⟨U,hU,hcU,hdU,heU,hU0,hlate⟩ :=
    pull_landing (j := j) hsx hsy hsam hc h hd hε hsm hmap htt hw
  obtain ⟨V,hV,hsub,hinto,hmiss,y,hy,hry,hclear⟩ :=
    escape_patch (j := j) hsx hsy hsam hc h hε hsm hmap htt ht₁ htr hU heU hlate
  obtain ⟨_,hax,hmx,_,hvx⟩ := hsam.read_x hsx
  obtain ⟨_,hby,hmy,_,hvy⟩ := hsam.read_y hsy
  obtain ⟨u,q,hval,W,hVW,hW,hwD,hpole,hoff,hgap⟩ :=
    choose_clear_pole (Ψ := Ψ) (w := w) j (hc.t_mem.1.trans ht₁.1.le) htt hvx.cont hvy.cont
      hV hsub hmiss hy hry hclear
  let i := repole j u q hval
  have hti : localRec_tRec Ψ i w = t₁ := htr
  have hg1 : ∀ v ∈ Icc (0 : ℝ) 1,
      (i.D.δ : ℝ) ≤ dist (value ((Ψ w).1.run v)) (rotPole i.D (pythUnit i.u)) :=
    fun v hv => (hgap v hv).1.le
  have hg2 : ∀ v ∈ Icc (0 : ℝ) (localRec_tRec Ψ i w),
      (i.D.δ : ℝ) ≤ dist (value ((Ψ w).2.run v)) (rotPole i.D (pythUnit i.u)) := by
    rw [hti]
    intro v hv
    have hvt := hv.2.trans htt.1
    exact ((hgap v ⟨hv.1,hvt.trans htt.2.le⟩).2 hvt).le
  have hfin : ∀ {c : Curve} {x : ℝ}, c.start = realPt x → MapsTo c.run (Ioc 0 1) half →
      ∀ v ∈ Icc (0 : ℝ) 1, c.run v ≠ pole := by
    intro c x h0 hmem v hv
    rcases hv.1.eq_or_lt with h0v | h0v
    · rw [← h0v, show c.run 0 = realPt x from h0]
      exact OnePoint.coe_ne_infty _
    obtain ⟨z, _, hz⟩ := hmem ⟨h0v, hv.2⟩
    rw [← hz]
    exact OnePoint.coe_ne_infty _
  have hpre := isPreconnected_localRec_Kpre_union_lowerHalf Ψ i w
    (hfin hax hmx) (fun v hv => hfin hby hmy v ⟨hv.1,hv.2.trans (hti.le.trans ht₁.2.le)⟩)
    ha0 (fun hz => (not_le_of_gt hout.2.2) (Metric.mem_closedBall.mp hz)) hg1 hg2
  have hlive := live_of_patch (Ψ := Ψ) (w := w) i hW hwD hpole (by rw [hti]; exact hoff)
  have hb := bank_of_patch (j := i) hsx hsy hsam hc h hti hbk hg1 hg2
  have hrad := j.hDv.1
  refine ⟨i,s₀,t₁,l,K',U,ε,h,⟨hpre,hε,hK,hsm,hU,hcU,hdU,heU,?_,?_,hb⟩,
    hsr,hti,hss,htt,hq,hw,hl,hin,?_,?_,hsep,hgap,hout⟩
  · rw [hti]
    exact hU0
  · exact fun _ hz => hlive (hVW (hinto hz))
  · have hn := Metric.mem_ball.mp (hhalf (hlate (left_mem_Icc.mpr htt.1)))
    change dist (value ((Ψ w).2.run t₁)) j.D.center < (j.D.rad : ℝ)*3/4
    linarith
  · intro z hz
    change dist z j.D.center < (j.D.rad : ℝ)*7/8
    linarith [Metric.mem_ball.mp (hhalf hz)]

end IGBlueprint.Lib.N27_4
