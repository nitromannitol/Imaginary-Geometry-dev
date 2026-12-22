import IGBlueprint.Lib.N30_4FinOwRb
import IGBlueprint.Lib.N30_2FinB1One
import IGBlueprint.Lib.N24_3FinBlum
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N27_1Q14

/-!
# Node 30.4, `OwnRight`, in a proper window

`level_case`: before the exit from one stage an event known at every later time is a tail event of the stopped ray, so 24.3
applies. After the exits from all stages the history does not change.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinOwR
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N27_1Q14 IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin (leftSet leftSet_meas left_known)
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N27_3K1 (Dom)
open IGBlueprint.Lib.N30_2FinB1 (laws stage_law)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {U : Window} {m : ℂ → ℝ} {z : ℂ} {θ : ℝ}
  {h : Ω → Fld U} {γ : Ω → Ray} {A : Set Ω} {t : ℝ}

/-- Times decreasing to `t`. -/
def sq (t : ℝ) (n : ℕ) : ℝ := t + 1 / ((n : ℝ) + 1)

theorem sq_gt (t : ℝ) (n : ℕ) : t < sq t n := by
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  unfold sq; linarith

theorem sq_lt {s : ℝ} (hs : t < s) : ∀ᶠ n in atTop, sq t n < s := by
  have h1 : Tendsto (sq t) atTop (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  exact h1.eventually (gt_mem_nhds hs)

/-- The stopped rays which are inside the stage `k` at the time `s` and whose history is in `D`. -/
def Ev (U : Window) (z : ℂ) (k : ℕ) (s : ℝ) (D : Set Ray) : Set PlaneRay :=
  {a | a ∈ Good ∧ onGood (fun e => e.absolute s) a ∉ leftSet (exhauster (around U z) k) ∧
    histOf U z k (0, onGood (fun e => e.absolute s) a) ∈ D}

theorem measurable_Ev (k : ℕ) (s : ℝ) {D : Set Ray} (hD : MeasurableSet D) : MeasurableSet (Ev U z k s D) := by
  have h1 : Measurable (onGood fun e : PlaneRay => e.absolute s) := measurable_onGood (measurable_absolute s)
  exact measurableSet_good.inter ((h1 (leftSet_meas _)).compl.inter (((meas_histOf k).comp (measurable_const.prodMk h1)) hD))

theorem ev_iff {g : Ray} (hV : around U z ≠ ⊤) (hg : Rg p (around U z) g) (k : ℕ) (s : ℝ) (D : Set Ray) :
    g k ∈ Ev U z k s D ↔ s < Ray.endTime (around U z) g k ∧ Ray.history (around U z) g s ∈ D := by
  have hG := (hg.adm k).good
  unfold Ev
  rw [mem_ofPred_eq, onGood_eq hG, left_iff hg, not_le]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [read_hist hV hg ((mem_stay hg k s).2 h1)]
    show histOf U z k (0, (rcdAt (cap U z k s) (g k)).2) ∈ D
    rwa [rec_snd hg]
  · rintro ⟨h1, h2⟩
    refine ⟨hG, h1, ?_⟩
    rw [read_hist hV hg ((mem_stay hg k s).2 h1)] at h2
    change histOf U z k (0, (rcdAt (cap U z k s) (g k)).2) ∈ D at h2
    rwa [rec_snd hg] at h2

theorem level_case (hp : p.good) (hD : Dom U m) (hs : RaySample (.proper U m) p P z θ h γ)
    (hr : ∀ᵐ x ∂P, Rg p (around U z) (γ x)) {D : ℕ → Set Ray} (hDm : ∀ n, MeasurableSet (D n))
    (hDe : ∀ n, ∀ᵐ x ∂P, x ∈ A ↔ Ray.history (around U z) (γ x) (sq t n) ∈ D n) (k : ℕ) :
    ∃ C, MeasurableSet C ∧ ∀ᵐ x ∂P, (x ∈ A ∧ t < Ray.endTime (around U z) (γ x) k) ↔ (γ x k).absolute t ∈ C := by
  have hV : around U z ≠ ⊤ := N27_1Q14.around_proper hD.2.2.1 z
  have hE := laws hp hD hs.1 (θ * p.σ)
  have hW : exitWindow (exhauster (around U z) k) (around U z) := (hE.ex.1 k).1
  have h1 := stage_law hp hD hs k
  let B : Set PlaneRay := limsup (fun n => Ev U z k (sq t n) (D n)) atTop
  have hB : MeasurableSet B := MeasurableSet.measurableSet_limsup fun n => measurable_Ev k _ (hDm n)
  have hBm : ∀ a, a ∈ B ↔ ∃ᶠ n in atTop, a ∈ Ev U z k (sq t n) (D n) := fun a => mem_limsup_iff_frequently_mem
  have hAB : ∀ᵐ x ∂P, (x ∈ A ∧ t < Ray.endTime (around U z) (γ x) k) ↔ γ x k ∈ B := by
    filter_upwards [hr, ae_all_iff.2 hDe] with x hg hx
    rw [hBm]
    constructor
    · rintro ⟨h2, h3⟩
      refine Eventually.frequently ((sq_lt h3).mono fun n hn => ?_)
      exact (ev_iff hV hg k _ _).2 ⟨hn, (hx n).1 h2⟩
    · intro h2
      obtain ⟨n, hn⟩ := h2.exists
      obtain ⟨h3, h4⟩ := (ev_iff hV hg k _ _).1 hn
      exact ⟨(hx n).2 h4, (sq_gt t n).trans h3⟩
  obtain ⟨C, hC, hCe⟩ := N24_3Fin.right_cont (hE.pres _ hW)
    (fun J' hJ' => ((n22_1_of p _ _ hp hE.data).1 _ hW).1.unique hJ' (hE.pres _ hW)) hW hE.data
    (A := Prod.fst ⁻¹' B) (t := t) (measurable_fst hB) fun s hts => ⟨B, hB, by
      filter_upwards [(hE.pres _ hW).2.1] with y hy
      have hG : y.1 ∈ Good := (show Adm p _ y.1 from hy).good
      have hG' : y.1.absolute s ∈ Good := good_absolute hG s
      show y.1 ∈ B ↔ _
      rw [hBm, hBm]
      refine frequently_congr ((sq_lt hts).mono fun n hn => ?_)
      unfold Ev
      rw [mem_ofPred_eq, mem_ofPred_eq, onGood_eq hG, onGood_eq hG', absolute_absolute _ hn.le]
      exact and_congr_left fun _ => iff_of_true hG hG'⟩
  refine ⟨C, hC, ?_⟩
  rw [← h1.2] at hCe
  filter_upwards [hAB, ae_of_ae_map h1.1 hCe] with x h2 h3
  rw [h2]; exact h3

/-- **The history of a sample in a proper window is continuous from the right.** -/
theorem proper_case (hp : p.good) (hD : Dom U m) (hs : RaySample (.proper U m) p P z θ h γ)
    (hr : ∀ᵐ x ∂P, Rg p (around U z) (γ x))
    (hA : ∀ s > t, Known P (observed fun x => Ray.history (around U z) (γ x) s) A) :
    Known P (observed fun x => Ray.history (around U z) (γ x) t) A := by
  have hV : around U z ≠ ⊤ := N27_1Q14.around_proper hD.2.2.1 z
  choose D hDm hDe using fun n => N21_2FinK.known_iff.1 (hA (sq t n) (sq_gt t n))
  choose C hC hCe using level_case hp hD hs hr hDm hDe
  let L : Set Ray := {y | ∀ k, y k ∈ leftSet (exhauster (around U z) k)}
  have hL : MeasurableSet L := by
    have : L = ⋂ k, (fun y : Ray => y k) ⁻¹' leftSet (exhauster (around U z) k) := by ext; simp [L]
    rw [this]; exact MeasurableSet.iInter fun k => (measurable_pi_apply k) (leftSet_meas _)
  refine N21_2FinK.known_iff.2 ⟨(⋃ k, (fun y : Ray => y k) ⁻¹' C k) ∪ (L ∩ D 0),
    (MeasurableSet.iUnion fun k => (measurable_pi_apply k) (hC k)).union (hL.inter (hDm 0)), ?_⟩
  filter_upwards [hr, hDe 0, ae_all_iff.2 hCe] with x hg h0 h1
  have h2 : ∀ k, Ray.history (around U z) (γ x) t k = (γ x k).absolute t := hist_proper hV t
  have h3 : Ray.history (around U z) (γ x) t ∈ L ↔ ∀ k, Ray.endTime (around U z) (γ x) k ≤ t :=
    forall_congr' fun k => by rw [h2]; exact left_iff hg k t
  have h4 : (∀ k, Ray.endTime (around U z) (γ x) k ≤ t) →
      Ray.history (around U z) (γ x) t = Ray.history (around U z) (γ x) (sq t 0) := fun h => funext fun k => by
    rw [h2, hist_proper hV, frozen_abs hg k (h k), frozen_abs hg k ((h k).trans (sq_gt t 0).le)]
  constructor
  · intro hx
    by_cases h5 : ∀ k, Ray.endTime (around U z) (γ x) k ≤ t
    · exact Or.inr ⟨h3.2 h5, by rw [h4 h5]; exact h0.1 hx⟩
    · push Not at h5
      obtain ⟨k, hk⟩ := h5
      exact Or.inl (mem_iUnion.2 ⟨k, by rw [mem_preimage, h2]; exact (h1 k).1 ⟨hx, hk⟩⟩)
  · rintro (h5 | ⟨h5, h6⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h5
      rw [mem_preimage, h2] at hk
      exact ((h1 k).2 hk).1
    · rw [h4 (h3.1 h5)] at h6
      exact h0.2 h6

end IGBlueprint.Lib.N30_4FinOwR
