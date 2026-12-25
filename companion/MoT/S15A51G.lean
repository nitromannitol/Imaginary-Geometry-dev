import MoT.S15A52F

/-!
# 15.A51, part G: the banks of a dilated wedge can be read

15.A42 needs `S15A4.BanksRead` for the success of its test. A dilation of the wedge of weight `k + 2 = w + (k + 2 - w)` is the same surface, so 13.3 holds
for it, and its clause `diffuse` says that the lengths on both banks of every piece exist as limits. (Same proof as `S15A52.ae_allRead`, there for the
last-zero chart; the deterministic lemmas `of_swap`, `exists_lim` are from there.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A51

variable {γ w a : ℝ}

theorem bead_dil (ha : 0 < a) (h : HField) : Bead.of γ (chg γ hWin (mulChart (a : ℂ)) h) = Bead.of γ h := by
  have := S04L4.bead_chart γ (Real.log a) h
  rwa [Real.exp_log ha] at this

/-- A field which is the wedge of weight `k + 2` as a surface represents it. -/
theorem wedge_represents (hγ : γ ∈ Ioo 0 2) {Z : HField → HField} (hZ : AEMeasurable Z (thickField γ (γ ^ 2 + 2)))
    (e : ∀ᵐ h ∂thickField γ (γ ^ 2 + 2), Bead.of γ (Z h) = Bead.of γ h) :
    Represents γ (γ ^ 2 + 2) (((thickField γ (γ ^ 2 + 2)).map Z).map RawChain.single) := by
  have hW : γ ^ 2 / 2 ≤ γ ^ 2 + 2 := by nlinarith [sq_nonneg γ]
  have hS := RawChain.measurable_single (X := HField)
  have hP := measurable_plainBeads γ
  refine ⟨hP.aemeasurable, ?_⟩
  have h1 : (((thickField γ (γ ^ 2 + 2)).map Z).map RawChain.single).map (plainBeads γ) =
      ((thickField γ (γ ^ 2 + 2)).map RawChain.single).map (plainBeads γ) := by
    rw [AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hZ, AEMeasurable.map_map_of_aemeasurable hP.aemeasurable (hS.comp_aemeasurable hZ),
      Measure.map_map hP hS]
    exact Measure.map_congr (e.mono fun h hh => S15A52.single_beads hh)
  rw [h1, (MoT.Sk13.text_13_1 hγ).1 _ hW]
  unfold wedge rawWedge
  rw [ite_eq_left hW]

/-- **13.3 for one bead of weight `k + 2`**: the lengths on both banks of all pieces exist as limits. -/
theorem ae_allRead (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (κ : Measure HField) [IsProbabilityMeasure κ]
    (hκ : Represents γ (γ ^ 2 + 2) (κ.map RawChain.single)) : ∀ᵐ q ∂κ.prod (arm γ w), S15A52.AllRead γ q.1 q.2 := by
  have := prob_arm hγ w
  have hr : Represents γ (w + (γ ^ 2 + 2 - w)) (κ.map RawChain.single) := by
    rw [show w + (γ ^ 2 + 2 - w) = γ ^ 2 + 2 by ring]; exact hκ
  have h1 := (MoT.Sk13.text_13_3 hγ hw (b := γ ^ 2 + 2 - w) (by nlinarith [sq_nonneg γ]) hr).2.1
  have e : cutAux γ w (γ ^ 2 + 2 - w) (κ.map RawChain.single) = (κ.prod (arm γ w)).map fun q => one q.1 q.2 := by
    unfold cutAux
    rw [show γ ^ 2 + 2 - w - 2 = γ ^ 2 - w by ring, one_law]
  unfold CutMatches at h1
  rw [e] at h1
  filter_upwards [ae_of_ae_map measurable_one.aemeasurable h1, Measure.quasiMeasurePreserving_snd.ae (ae_arm hγ hw hw')] with q hq hc p hp
  obtain ⟨⟨d, hd⟩, hM⟩ := hq
  have hg := S13C0.goodWalls_chord (c := fun _ => q.2) hc.1.simple hc.1.order 0
  obtain ⟨d', m, l, hd', hm⟩ := S15A52.of_swap hg (hd .left) hp
  have h2 := hM (fun s => match s with | .left => d' | .right => d .right) (fun s => by cases s; exacts [hd', hd .right])
  exact S15A52.exists_lim (h2.diffuse .left m l _ hm .left)

/-- **The banks of a dilated wedge can be read.** -/
theorem banks_wedge (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {Z : HField → HField}
    (hZ : AEMeasurable Z (thickField γ (γ ^ 2 + 2))) (e : ∀ᵐ h ∂thickField γ (γ ^ 2 + 2), Bead.of γ (Z h) = Bead.of γ h) :
    ∀ᵐ h ∂thickField γ (γ ^ 2 + 2), ∀ᵐ c ∂arm γ w, S15A4.BanksRead γ 1 (Z h) c := by
  have := prob_arm hγ w
  have h1 := Measure.ae_ae_of_ae_prod (ae_allRead hγ hw hw' ((thickField γ (γ ^ 2 + 2)).map Z) (wedge_represents hγ hZ e))
  exact (ae_of_ae_map hZ h1).mono fun h hh => hh.mono fun c hc p hp _ => hc p hp

end MoT.S15A51
