import IGBlueprint.Lib.N15_1Once

/-! The failure event for the diagonal argument only needs two time parameters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N15_1
open IGBlueprint InteractingSLE InteractingSLE.Theorem14

def RepeatedCommon (R L : Set ℂ) (γ : ℝ≥0 → ℂ) : Prop :=
  ∃ p : ℝ≥0 × ℝ≥0, p.1 < p.2 ∧ γ p.1 ≠ 0 ∧ γ p.2 ≠ 0 ∧
    -(γ p.1)⁻¹ = -(γ p.2)⁻¹ ∧ -(γ p.1)⁻¹ ∈ R ∧ -(γ p.1)⁻¹ ∈ L

variable {γR γL γ : ℝ≥0 → ℂ} {W : ℝ≥0 → ℝ}

theorem no_repeated_common (hW : Continuous W) (h0 : W 0 = 0)
    (hγ : IsGeneratingTrace W ⊤ γ) (hno : GB10.NoSimpleArcInterval γ ⊤)
    (hB : GB11.IsGB11Barrier γR γL γ) (hshape : GW4Reg.WalkPocketShape γR γL)
    (hE : EntryOnce γR γL γ) : ¬ RepeatedCommon (range γR) (range γL) γ := by
  rintro ⟨⟨s,t⟩,hst,hs,ht,he,⟨a,ha⟩,⟨b,hb⟩⟩
  change γR a = -(γ s)⁻¹ at ha
  have ha0 : 0 < a := by
    by_contra! hn
    have he0 : γR a = 0 := by rw [nonpos_iff_eq_zero.mp hn, hB.1.2.2.1]
    exact neg_ne_zero.mpr (inv_ne_zero hs) (ha.symm.trans he0)
  have hγc := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  obtain ⟨r,hr,-,her⟩ := GW4Reg.exists_eq_firstVisit hγc (hB.firstVisit_lt_top_R ha0)
  have hrs : r ≤ s := by
    have h := GB11.firstVisit_le (γ := γ) hs
    rw [← ha, ← hr] at h
    exact ENNReal.coe_le_coe.mp h
  exact contact_once hW h0 hγ hno hB hshape hE ha0 (ha.trans hb.symm) hr her ht
    (he.symm.trans ha.symm) (hrs.trans_lt hst)

theorem entryOnce_of_no_repeated (hγ : IsGeneratingTrace W ⊤ γ)
    (hB : GB11.IsGB11Barrier γR γL γ)
    (hn : ¬ RepeatedCommon (range γR) (range γL) γ) : EntryOnce γR γL γ := by
  intro V _ s t u v hs r hr _ hr0 he
  have hu : u ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toNNReal_top, hB.1.2.2.1] at he
    exact neg_ne_zero.mpr (inv_ne_zero hr0) he
  obtain ⟨-,hτ,hτe⟩ := GW4Reg.entryTime_spec (GW4Reg.continuous_of_isGeneratingTrace_top hγ) hB hs hu
  exact hn ⟨⟨_,r⟩,hr,hτ,hr0,hτe.trans he.symm,⟨_,hτe.symm⟩,
    ⟨_,(hs.entry hu).1.symm.trans hτe.symm⟩⟩

end IGBlueprint.Lib.N15_1
