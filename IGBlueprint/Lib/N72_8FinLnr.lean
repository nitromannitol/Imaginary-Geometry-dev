import IGBlueprint.Lib.N72_8FinLnrOn
import IGBlueprint.Lib.N62_8FinRig
import IGBlueprint.Lib.N72_4FinUsePrf
import IGBlueprint.Lib.N72_4FinMrgAsm
import IGBlueprint.Lib.N72_4FinViz
import IGBlueprint.Lib.N72_4FinFla
import IGBlueprint.Lib.N72_4FinCarTai
import IGBlueprint.Lib.N72_4FinCay
import IGBlueprint.Lib.N72_4FinChwAll
import IGBlueprint.Lib.N72_4FinFst
import IGBlueprint.Lib.N72_4FinVieLat
import IGBlueprint.Lib.N72_4FinPex

/-!
# Node 72.8: `LandRun`

At each landing before the seam, with the exception of the copy of the lap at the critical weight, the bank follows a walk, up to a constant, and the landing is a limit of times over the open
disk. `landRun_of`: from `N72_4Fin.Merge`. `merge_of`: `Merge` from the ground inputs of 72.4. `landRun`: from the ground inputs.

The proof: near the landing a probe of `Merge` from a rational point `q` joins the wall. Its field near `q`, in the chart of a half disc of a rational radius `r`, has a law which is absolutely
continuous with respect to the field of a walk with one turn of the side; so there is a walk with this field (`walk_ae`). Both are samples of one word, so the walk is the probe in this
chart (`N62_8Fin.Rigid`, `lead`), and it follows the wall through the landing (`ride`). The chart of the walk is `embed` of the half disc (`mp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T real_cl)
open IGBlueprint.Lib.N72_4Fin (Merge TestFamily)
open Lst (bank_clock merge_cur)

/-- The tests on the samples of the flat words. -/
theorem tst_ex {p : ConeProfile} (hp : Fit p) {S : WalkTests} (hS : N72_5Fin.Full (dual p.K) S) :
    ∃ Q, N62_8Fin.Rigid (dual p.K) Q ∧ ∃ (c : ℝ) (𝒯 : Side → ℕ → TestFamily), (∀ s j, N72_4Fin.Full (dual p.K) (𝒯 s j)) ∧ Tst Q S p c 𝒯 := by
  have hk := N72_4Fin.flow hp
  obtain ⟨Q, hQ, hQr, -⟩ := N62_8Fin.rigidStep hk
  obtain ⟨c, -, hfine⟩ := N72_4Fin.rst
  have key : ∀ s j, ∃ 𝒯 : TestFamily, N72_4Fin.Full (dual p.K) 𝒯 ∧ ∀ v : Curve × HField, (wd (wg p s j)).ready → (wd (wg p s j), v) ∈ 𝒯 →
      N72_4Fin.Prb.Good (dual p.K) (wg p s j) univ c v.1 v.2 ∧ (wd (wg p s j), v) ∈ Q ∧ -2 < wg p s j ∧ wg p s j < 0 ∧
      ∀ r : ℚ, 0 < (r : ℝ) → ∃ G ∈ S (dt (dual p.K) (wg p s j) s) (pl s), (wk (dual p.K) (wg p s j) s G).Simple ∧ halfChord (wk (dual p.K) (wg p s j) s G) ∧
        (wd (wg p s j), (wk (dual p.K) (wg p s j) s G, shift G (s.θ * chi (dual p.K)))) ∈ Q ∧
        restrictField (hCap (1/4)) (shift G (s.θ * chi (dual p.K))) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi (dual p.K)) v.2 := fun s j => by
    set h := wg p s j with hh
    by_cases hr : (wd h).ready
    · have h1 : -2 < h := by have := (N42_1Fin.ready_iff.1 hr).2 .left; unfold wd at this; rwa [N5_3Fin.cum_adjacent _ _ _ le_rfl] at this
      have h2 : -2 < -2 - h := by have := (N42_1Fin.ready_iff.1 hr).2 .right; unfold wd at this; rwa [N5_3Fin.cum_adjacent _ _ _ le_rfl] at this
      have h3 : h < 0 := by linarith
      have hA := hS _ _ (dt_valid (k := dual p.K) (h := h) (s := s)) pl_valid (dt_permits hk h1 h3)
      have a1 := N72_4Fin.Prb.ae_good hk hr (hfine _ h univ hk hr ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩)
      have a3 : ∀ᵐ u ∂paired (dual p.K) (wd h), ∀ r : ℚ, 0 < (r : ℝ) → ∃ G ∈ S (dt (dual p.K) h s) (pl s), (wk (dual p.K) h s G).Simple ∧ halfChord (wk (dual p.K) h s G) ∧
          (wd h, (wk (dual p.K) h s G, shift G (s.θ * chi (dual p.K)))) ∈ Q ∧
          restrictField (hCap (1/4)) (shift G (s.θ * chi (dual p.K))) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi (dual p.K)) u.2 := by
        refine ae_all_iff.2 fun r => ?_
        by_cases h4 : 0 < (r : ℝ)
        · filter_upwards [walk_ae hk h1 h3 hQ hA h4] with u hu _ using hu
        · exact ae_of_all _ fun _ h5 => absurd h5 h4
      obtain ⟨𝒯, t1, t2⟩ := N72_4Fin.Lnd.full_one ((a1.and (hQ.2.2 _ hr)).and a3)
      exact ⟨𝒯, t1, fun v _ hv => ⟨(t2 v hv).1.1, (t2 v hv).1.2, h1, h3, (t2 v hv).2⟩⟩
    · exact ⟨univ, ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩, fun _ h1 => absurd h1 hr⟩
  choose 𝒯 h1 h2 using key
  exact ⟨Q, hQr, c, 𝒯, h1, h2⟩

/-- **`LandRun` from `Merge`.** -/
theorem landRun_of (hM : Merge) : Inn.LandRun := by
  intro p hp S hS
  obtain ⟨Q, hQ, c', 𝒯, h1, hT⟩ := tst_ex hp hS
  filter_upwards [merge_cur hM hp h1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x a1 a2 hf hs d hd s c hc e t ht y hy hne
  have hg := a2 hf
  have hP := a1 hf d hd.rcd hd.root
  obtain ⟨φ, φc, φm, φmap, φrun⟩ := bank_clock hg hp hs hd hc e
  have hτ := φmap ht
  have eτ : (d.walls s).run (φ t) = realPt y := N72_6Fin.emb_inj hg hd.rcd ((hd.root.walls s).2.2.1.trans hd.root.sub ⟨φ t, Ioo_subset_Icc_self hτ, rfl⟩) (real_cl y)
    ((φrun t (Ioo_subset_Icc_self ht)).trans hy)
  obtain ⟨j, hj, hgap, hvis, hrd⟩ := cell_at hp hd hτ eτ hne
  have hF : N72_4Fin.Fut p (N72_4Fin.fut p x) d := N72_4Fin.fut_of_record hd.rcd hd.root rfl rfl rfl
  have hlim := fun ε (hε : (0 : ℝ) < ε) => land_lim hF hj hgap ht φc φm φrun hvis (not_run' hT hF hP hj hgap hvis) hε
  exact ⟨hlim, fun N hN htN => land_on hg hp hs hd hQ hT hP hj hgap hc.2 ht φc φm φrun hvis hrd hlim hN htN⟩

/-- **`Merge` from the ground inputs of 72.4.** -/
theorem merge_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : Merge :=
  N72_4Fin.Mg.merge_of_parts (N72_3Fin.Roo.stripLaw_of (N72_3Fin.Roo.highLaw_of hs h2 h25 h35 h42 h46) (N72_3Fin.Roo.lowLaw_of hs h2 h3 h4 h35))
    N72_4Fin.Mg.flatStep N72_4Fin.Pex.prbExStep N72_4Fin.Mg.chdStep N72_4Fin.Mg.laterStep N72_4Fin.Mg.fstAStep N72_4Fin.Mg.fstBStep N72_4Fin.Mg.carryStep N72_4Fin.Mg.tailStep

/-- **`LandRun`** from the ground inputs of 72.4. -/
theorem landRun (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : Inn.LandRun :=
  landRun_of (merge_of hs h2 h3 h4 h25 h35 h42 h46)

end IGBlueprint.Lib.N72_8Fin.Lnr
