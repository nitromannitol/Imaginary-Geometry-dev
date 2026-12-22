import IGBlueprint.Lib.N24_1Assembly
import InteractingSLE.Spec.Coupling.WFSLeafClockCHit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Restart
  InteractingSLE.Restart.FlowStopIdentG InteractingSLE.Restart.StoppedExtendWF
  InteractingSLE.LawUnique

/-- The actual compact inner edge has a positive initial distance.
Its closed distance neighborhoods announce the first edge hit. -/
def edgeRule {nL nR : ℕ} (E : Set ℂ) : LawUnique.HistorySpace nL nR→ℝ≥0∞ :=
  hitRule (histTrace 0) E

def edgeAnnSet (E : Set ℂ) (k : ℕ) : Set ℂ :=
  {z | infDist z E ≤ infDist (0:ℂ) E / ((k:ℝ)+2)}

def edgeAnnRule {nL nR : ℕ} (E : Set ℂ) (k : ℕ) : LawUnique.HistorySpace nL nR→ℝ≥0∞ :=
  edgeRule (edgeAnnSet E k)

theorem measurable_edgeRule {nL nR : ℕ} (E : Set ℂ) :
    Measurable (edgeRule (nL:=nL) (nR:=nR) E) :=
  measurable_hitRule (fun p=>measurable_histTrace 0 (dyadicTime p)) _

theorem histGalmarino_edgeRule {nL nR : ℕ} (E : Set ℂ) :
    IsHistGalmarino (edgeRule (nL:=nL) (nR:=nR) E) :=
  (isStrongGalmarino_hitRule (isNonAnticipating_histTrace 0) _).isHistGalmarino

/-- The literal first edge hit and announcing rules are read on a
continuous killed driving history. Only actual valid histories are
needed for the pathwise approach property. -/
theorem edgeRule_approach {nL nR : ℕ} {E : Set ℂ} (hE : IsClosed E) (hEn : E.Nonempty)
    (h0E : (0:ℂ)∉E) {γ : LawUnique.HistorySpace nL nR} (hγ : IsKilledContHist γ)
    {g : ℝ≥0→ℂ} {T : ℝ≥0} (hT : 0<T) (hγT : γ.1=T)
    (hg : ContinuousOn g (Iic T)) (hg0 : g 0=0) (hOff : ∀ t<T,g t∉E) (hHit : g T∈E)
    (hread : ∀ p : ℕ×ℕ,(dyadicTime p:ℝ≥0∞)<T→histTrace 0 γ (dyadicTime p)=g (dyadicTime p)) :
    edgeRule E γ=T∧(∀ k,edgeAnnRule E k γ<T)∧
      Tendsto (fun k=>edgeAnnRule E k γ) atTop (𝓝 (T:ℝ≥0∞)) := by
  have hstart : 0 < infDist (0:ℂ) E := (hE.notMem_iff_infDist_pos hEn).1 h0E
  have hEnd : infDist (g T) E=0 := infDist_zero_of_mem hHit
  have hd : ContinuousOn (fun t=>infDist (g t) E) (Iic T) :=
    (continuous_infDist_pt E).comp_continuousOn hg
  let a (k : ℕ) := infDist (0:ℂ) E/((k:ℝ)+2)
  have haPos (k : ℕ) : 0<a k := div_pos hstart (by positivity)
  have haLt (k : ℕ) : a k < infDist (0:ℂ) E := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hfirst : ∀ k : ℕ,∃ t : ℝ≥0,0<t∧t<T∧infDist (g t) E≤a k∧
      (∀ u<t,a k < infDist (g u) E)∧edgeAnnRule E k γ=t := by
    intro k
    have hev : ∀ᶠ t in 𝓝[Iic T] T,infDist (g t) E<a k :=
      (hd T self_mem_Iic).tendsto.eventually (Iio_mem_nhds (hEnd ▸ haPos k))
    haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hT⟩
    have hsub : 𝓝[<] T≤𝓝[Iic T] T := nhdsWithin_mono _ Iio_subset_Iic_self
    obtain ⟨t,ht,hdt⟩ := ((show ∀ᶠ t in 𝓝[<] T,t<T from self_mem_nhdsWithin).and (hev.filter_mono hsub)).exists
    obtain ⟨s,hs0,hst,hsD,hprev⟩ := InteractingSLE.WFS.exists_first_level_contact
      (hd.neg.mono (Iic_subset_Iic.2 ht.le))
      (by rw [hg0];linarith [haLt k] : -infDist (g 0) E< -a k)
      (by linarith : -a k≤ -infDist (g t) E)
    have hsT : s<T := hst.trans_lt ht
    have hcl : IsClosed (edgeAnnSet E k) := isClosed_le (continuous_infDist_pt E) continuous_const
    have hrule : edgeAnnRule E k γ=s :=
      InteractingSLE.WFS.hitRule_eq_of_hit_before (isNonAnticipating_histTrace 0)
        hcl hγ hs0 (by rw [hγT];exact ENNReal.coe_le_coe.2 hsT.le)
        (hg.mono (Iic_subset_Iic.2 hsT.le))
        (fun u hu=>not_le.2 (by have h' : -infDist (g u) E< -a k := hprev u hu; change a k < infDist (g u) E; linarith))
        (by have h' : -a k≤ -infDist (g s) E := hsD; change infDist (g s) E≤a k; linarith)
        (fun p hp=>hread p (hp.trans (ENNReal.coe_lt_coe.2 hsT)))
    exact ⟨s,hs0,hsT,by have h' : -a k≤ -infDist (g s) E := hsD; linarith,fun u hu=>by have h:=hprev u hu; simp only [Pi.neg_apply] at h; linarith,hrule⟩
  choose t ht0 htT htD htOff htRule using hfirst
  have haLim : Tendsto a atTop (𝓝 0) := by
    dsimp [a]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨hitRule_eq_of_hit hE hT hγT hg hOff hHit hread,
    fun k=>by rw [htRule];exact ENNReal.coe_lt_coe.2 (htT k),?_⟩
  apply tendsto_order.2
  constructor
  · intro x hx
    have hxfin : x≠⊤ := ne_top_of_lt hx
    have hxT : x.toNNReal<T := by rw [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hxfin];exact hx
    obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc (0:ℝ≥0) x.toNNReal).Nonempty from ⟨0,by simp⟩)
      (hd.mono fun u hu=>hu.2.trans hxT.le)
    have hpos : 0 < infDist (g s) E := (hE.notMem_iff_infDist_pos hEn).1 (hOff s (hs.2.trans_lt hxT))
    filter_upwards [haLim (Iio_mem_nhds hpos)] with k hk
    rw [htRule,←ENNReal.coe_toNNReal hxfin,ENNReal.coe_lt_coe]
    by_contra! hle
    exact (not_le_of_gt hk) ((isMinOn_iff.1 hmin (t k) ⟨bot_le,hle⟩).trans (htD k))
  · intro x hx
    exact Filter.Eventually.of_forall fun k=>by
      rw [htRule]
      exact (ENNReal.coe_lt_coe.2 (htT k)).trans hx

end IGBlueprint.Lib.N25_6
