import IGBlueprint.Lib.N37_2FinRun
import IGBlueprint.Lib.N30_5Fin
import IGBlueprint.Lib.N37_1Fin

/-!
# Node 37.2: the run of the two rays is legal, and its kernel

`legal_rn`, `escapes_rn` (node 37.1), `kernel_rn` (node 30.5), `ae_compl`: the complement of the run is the open remaining domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_4FinCur

section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}

/-- The end of a ray before a time is read from its geometry up to this time. -/
theorem known_live_geo [NeZero n] (hs : d.samples P h γ) (i : Fin n) (t : ℝ) :
    Known P (observed fun x => Request.report d.b.U d.z (γ x) [⟨i, .cut t, false⟩] .geometric)
      {x | ¬ Ray.live (around d.b.U (d.z i)) (γ x i) t} := by
  have h1 : ∀ k, Known P (observed fun x => Request.report d.b.U d.z (γ x) [⟨i, .cut t, false⟩] .geometric)
      {x | En d γ i k x ≤ t} := fun k => by
    obtain ⟨C, hC, hCe⟩ := rd_en (i := i) (k := k) (r := run0 h γ) hs t
    exact N22_1Fin.known_iff.2 ⟨C, hC, hCe⟩
  obtain ⟨C, hC, hCe⟩ := N22_1Fin.known_iff.1 (N21_2Fin.known_iInter h1)
  refine N22_1Fin.known_iff.2 ⟨C, hC, ?_⟩
  filter_upwards [hCe, ae_rays' hs] with x hx hg
  rw [← hx]
  simp only [mem_ofPred_eq, mem_iInter, Ray.live, not_exists, not_le]
  exact ⟨fun h k => (h k).le, fun h k => (N30_4FinCut.endTime_lt (hg i) k).trans_le (h (k + 1))⟩

end

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω} {S : Ω → RayCut}

theorem held_rn (hd : d.valid P m) (hs : d.stop P S) : (rn d m S).held P := by
  have hU : (sv d m).b.U ≠ ⊤ := ne_top hd
  refine ⟨adapted_rn hd hs, fun j t => ?_⟩
  fin_cases j
  · have h1 : {x | RayCut.full.byTime (around (sv d m).b.U ((sv d m).z 0)) (d.γ x 0) t} =
        {x | ¬ Ray.live (around (sv d m).b.U ((sv d m).z 0)) (d.γ x 0) t} := rfl
    show Known P _ {x | RayCut.full.byTime (around (sv d m).b.U ((sv d m).z 0)) (d.γ x 0) t}
    rw [h1]
    exact known_of measurable_snd (fun x => rfl) (known_live_geo (samples_sv hd) 0 t)
  · have h1 : {x | (S x).byTime (around (sv d m).b.U ((sv d m).z 1)) (d.γ x 1) t} = {x | (S x).byTime U (d.second x) t} := by
      rw [around_z]; rfl
    show Known P _ {x | (S x).byTime (around (sv d m).b.U ((sv d m).z 1)) (d.γ x 1) t}
    rw [h1]
    have h0 : ∀ j, Measurable fun L : Reports 2 => (entry L j).2.2.2 := fun j =>
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry j)))
    refine known_of (f := fun q : Reports 2 × Reports 2 => ((entry q.1 0).2.2.2, (entry q.2 0).2.2.2))
      (((h0 0).comp measurable_fst).prodMk ((h0 0).comp measurable_snd)) (fun x => ?_) (hs.2.2.2 t)
    show d.past x (.cut t) = ((entry (Request.report (sv d m).b.U (sv d m).z ((rn d m S).γ x)
      ((List.ofFn ((rn d m S).s x)).take 1) .all) 0).2.2.2,
        (entry (Request.report (sv d m).b.U (sv d m).z ((rn d m S).γ x) [⟨1, .cut t, false⟩] .geometric) 0).2.2.2)
    rw [report_all hU, report_geo]
    show _ = (d.first x, if RayCut.cut t = .seed then default else
      ((RayCut.cut t).sample (d.γ x 1)).addIndex (-(RayCut.cut t).index (around (sv d m).b.U ((sv d m).z 1)) (d.γ x 1)))
    rw [ite_eq_right (by simp), around_z]
    rfl

theorem legal_rn (hd : d.valid P m) (hs : d.stop P S) : (rn d m S).legal P := ⟨samples_sv hd, Or.inr (held_rn hd hs)⟩

/-- Both rays leave every compact set. -/
theorem ae_escapes (hd : d.valid P m) : ∀ᵐ x ∂P, ∀ i, Ray.escapes U 0 (d.γ x i) := by
  obtain ⟨hp, hk, hu, -, -, -, -, -, -, hs, -⟩ := id hd
  have hU := ne_top hd
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨hz, -, hs⟩ := hs i
  have hs' : HasLawOn P (fun x => (d.γ x i, moveField (around U 0) 0 (d.θ i * p.σ) (d.h x)))
      (maximal p (around U 0) fun w => m (w + 0) + d.θ i * p.σ) := Eq.mp (ite_eq_right (c := U = ⊤) hU) hs
  have hu' := N30_2Around.properData_around (d.θ i * p.σ) hu.1 hU hu.2.1 hu.2.2.2.2 hz
  have h2 := N37_1Fin.n37_1 p (around U 0) _ hk hp hu'
  rw [← hs'.2] at h2
  refine (ae_of_ae_map hs'.1 h2).mono fun x hx => ?_
  have hx' : Ray.escapes (around U 0) 0 (d.γ x i) := hx
  rwa [N25_6Fin.around_zero] at hx'

theorem escapes_rn (hd : d.valid P m) : (rn d m S).escapes P := by
  refine Or.inr ?_
  filter_upwards [ae_escapes hd] with x hx j _
  exact hx _

/-- **The kernel of the run.** -/
theorem kernel_rn (hd : d.valid P m) (hs : d.stop P S) : ∃ M, (rn d m S).marked P M := by
  obtain ⟨⟨M, h, -⟩, -⟩ := N30_5Fin.n30_5 (r := rn d m S) (P := P) (legal_rn hd hs) (escapes_rn hd)
  exact ⟨M, h⟩

theorem obs_rn (hd : d.valid P m) (hs : d.stop P S) : N30_5Fin.Obs P (rn d m S) :=
  ⟨samples_sv hd, adapted_rn hd hs, escapes_rn hd⟩

/-- **The complement of the run is the open remaining domain**, and the seen parts are closed in the window. -/
theorem ae_compl (hd : d.valid P m) (hs : d.stop P S) : ∀ᵐ x ∂P, N30_5Fin.Rel (rn d m S) x ∧
    (rn d m S).complement x = d.remains S x ∧
    points (d.remains S x) = points U \ (Ray.rangeAt U 0 (d.first x) ∪ (S x).pointsSeen U 0 (d.second x)) := by
  filter_upwards [N30_5Fin.ae_rel (N30_5Fin.closedFull _ _) (obs_rn hd hs)] with x H
  have h1 : (⋃ j, ((rn d m S).s x j).seen (sv d m).b.U (sv d m).z ((rn d m S).γ x)) =
      Ray.rangeAt U 0 (d.first x) ∪ (S x).pointsSeen U 0 (d.second x) := by
    ext w; simp only [mem_iUnion, Fin.exists_fin_two]; rfl
  have h2 := H.compl
  rw [h1] at h2
  have h3 : points (d.remains S x) = points U \ (Ray.rangeAt U 0 (d.first x) ∪ (S x).pointsSeen U 0 (d.second x)) := by
    have ho : IsOpen (points ((rn d m S).complement x)) := ((rn d m S).complement x).isOpen
    rw [h2] at ho
    exact ho.interior_eq
  exact ⟨H, SetLike.coe_injective (h2.trans h3.symm), h3⟩

end IGBlueprint.Lib.N37_2Fin
