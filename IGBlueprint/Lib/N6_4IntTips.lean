import IGBlueprint.Lib.N6_4IntNext
import IGBlueprint.Lib.N4_6ReceiverCharts

/-! Node 6.4, interior tips. Almost surely under a coupling whose fields
agree through a matched chart, every read prefix agreement whose tip lies
inside a fitting cap extends past the tip. The interior charts, the
reference graphs at the integer-turn launches and the first visits of the
images of closed rational disks are fixed once for the cap. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6ClosedHit IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts IGBlueprint.Lib.N4_6ReceiverSample

/-- Closed rational disks inside a cap. -/
abbrev IntStopIndex (C : Cap) :=
  {j : (ℚ × ℚ) × ℚ // 0 < j.2 ∧ closedBall (WangWu.ratPt j.1.1 j.1.2) (j.2 : ℝ) ⊆ points C.inside}

/-- The first visit of a bank image of a closed rational disk inside the cap. -/
def intStop (C : Cap) (A : BankView) (j : IntStopIndex C) : PrefixStop :=
  closedHit (A.f '' (pt '' closedBall (WangWu.ratPt j.1.1.1 j.1.1.2) (j.1.2 : ℝ)))

theorem intStop_valid {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    (j : IntStopIndex C) : (intStop C A j).Valid := by
  apply closedHit_valid
  have hsub : (fun z : ℂ => pt z) '' closedBall (WangWu.ratPt j.1.1.1 j.1.1.2) (j.1.2 : ℝ) ⊆
      closure (onSphere C.inside) := by
    rintro _ ⟨z,hz,rfl⟩
    exact subset_closure ⟨z,j.2.2 hz,rfl⟩
  exact (((isCompact_closedBall _ _).image OnePoint.continuous_coe).image_of_continuousOn
    (hA.2.1.mono hsub)).isClosed

/-- **Interior tips, almost surely.** -/
theorem ae_int_tips {k : ℝ} (hk : ordinary k) (h41 : N4_6.Launch41 k) {v w : Word} (hv : v.ordered)
    (hvr : v.ready) (hw : w.ready) (M : MatchChart v w) (hI : Ioi 0 ⊆ M.I)
    {J : Measure ((Curve × HField) × (Curve × HField))}
    (h1 : J.map Prod.fst ≪ paired k w) (h2 : J.map Prod.snd ≪ paired k v)
    (hrel : ∀ᵐ p ∂J, restrictField M.W p.2.2 = coordField M.W M.f M.a (chi k) p.1.2)
    {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ} (hfit : CapFitsOn M s C x ρ) :
    ∀ᵐ p ∂J, ∀ K : Set Sph, IsCompact K → p.2.1.trace ⊆ K → ContinuousOn M.Φ K →
      InjOn M.Φ K → p.2.1.Simple → p.1.1.Simple →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1,
        (p.2.1.part 0 t).map M.Φ = p.1.1.part 0 s' →
      p.2.1.run '' Icc 0 t ⊆ (fun z : ℂ => pt z) '' (points M.W ∪ Complex.ofReal '' M.I) →
      ∀ q ∈ points C.inside, p.2.1.run t = (bankA v x ρ).f (pt q) →
        ∃ d e, t < d ∧ d ≤ 1 ∧ s' < e ∧ e ≤ 1 ∧ (p.2.1.part 0 d).map M.Φ = p.1.1.part 0 e := by
  have hA := bankA_good_on hvr hC hfit.pos hfit.ray hfit.free
  have hB := bankB_good_on hv hw hC hfit
  let D (i : IntDiskIndex C) := Classical.choice (exists_int_disk_charts hC hA i)
  let D' (i : IntDiskIndex C) := Classical.choice (exists_int_disk_charts hC hB i)
  let R (i : IntChartIndex C) :=
    Classical.choice (exists_int_receiver_charts hC hA (bankA v x ρ).w i (D i.1))
  let S (i : IntChartIndex C) :=
    Classical.choice (exists_int_receiver_charts hC hB (bankB M x ρ).w i (D' i.1))
  obtain ⟨G,hGm,hG⟩ := exists_receiver_graphs hk.1 (by norm_num : (-2 : ℝ) < 0) h41 s
  let Sa := intStop C (bankA v x ρ)
  let Sb := intStop C (bankB M x ρ)
  have hSab : ∀ c : ℚ × ℚ, ∀ r : ℚ, 0 < r →
      closedBall (WangWu.ratPt c.1 c.2) (r : ℝ) ⊆ points C.inside →
      ∃ j, Sa j = closedHit ((bankA v x ρ).f '' (pt '' closedBall (WangWu.ratPt c.1 c.2) (r : ℝ))) ∧
        Sb j = closedHit ((bankB M x ρ).f '' (pt '' closedBall (WangWu.ratPt c.1 c.2) (r : ℝ))) :=
    fun c r hr hsub => ⟨⟨(c,r),hr,hsub⟩,rfl,rfl⟩
  have hsa := ae_of_ae_map measurable_snd.aemeasurable
    (h2.ae_le (ae_int_sample Sa (intStop_valid hA) hk hA R G hGm hG))
  have hsb := ae_of_ae_map measurable_fst.aemeasurable
    (h1.ae_le (ae_int_sample Sb (intStop_valid hB) hk hB S G hGm hG))
  filter_upwards [hsa,hsb,hrel] with p hp hp' hr
  obtain ⟨a,ha,hsa⟩ := hp
  obtain ⟨b,hb,hsb⟩ := hp'
  rw [← ha,← hb]
  intro K hK hXK hΦ hΦi hX hY t ht s' hs hpre hXP q hq hrun
  exact int_tip_next hv hvr hw hI hC hfit D D' R S G Sa Sb hSab hsa hsb (bank_read_on hC hfit hr).symm
    hK hXK hΦ hΦi hX hY ht hs hpre hXP hq hrun

end IGBlueprint.Lib.N6_4
