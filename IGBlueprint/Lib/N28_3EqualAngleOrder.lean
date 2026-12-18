import IGBlueprint.Lib.N28_3TailEquality
import IGBlueprint.Lib.N29_1ContactReduction

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- For two equal-angle selected proper log lines, the actual local contact
rules imply one of the far-right upper-side inclusions or a common physical
forward tail. This uses the zero raised angle in the selected lifts,
including at accumulation contacts. -/
theorem equal_angle_rank_comparison {p : Seed} {θ : ℝ} {γ δ : Ray} {e f : PlaneRay}
    (he : e.generated) (hf : f.generated)
    (hte : Tendsto e.η atTop (Bornology.cobounded ℂ)) (htf : Tendsto f.η atTop (Bornology.cobounded ℂ))
    (hline : ∀ i j : ℤ, IsLine (Passage.logLine ⊤ γ p θ i) ∧ IsLine (Passage.logLine ⊤ δ p θ j))
    (hExpA : ∀ i t, Complex.exp ((Passage.logLine ⊤ γ p θ i).pos t) = e.η t)
    (hExpB : ∀ j t, Complex.exp ((Passage.logLine ⊤ δ p θ j).pos t) = f.η t)
    (hRule : ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ γ p θ i).pos s = (Passage.logLine ⊤ δ p θ j).pos t →
      ∃ (O : Window) (H : Fld O), LocalRule p.q (fun _ => univ) H
        ((Passage.logLine ⊤ γ p θ i).project 0) ((Passage.logLine ⊤ δ p θ j).project 0) s t) :
    let a := (Passage.logLine ⊤ γ p θ 0).pos
    let b := (Passage.logLine ⊤ δ p θ 0).pos
    tailUpperIncluded a b ∨ tailUpperIncluded b a ∨ e.path.sameTail f.path := by
  intro a b
  let A := Passage.logLine ⊤ γ p θ 0
  let B := Passage.logLine ⊤ δ p θ 0
  have hA := properLine_of_isLine (hline 0 0).1
  have hB := properLine_of_isLine (hline 0 0).2
  by_cases hshared : (A.project 0).sharedAny (B.project 0)
  · exact Or.inr (Or.inr (common_tail_of_projected_shared he hf hte htf hline hExpA hExpB hRule hshared))
  have hIa : A.I = univ := (hline 0 0).1.1
  have hIb : B.I = univ := (hline 0 0).2.1
  have hraise : (A.project 0).raises (B.project 0) p.q 0 := by
    refine ⟨0,?_⟩
    have hEq : (B.project 0).offset = (A.project 0).offset := rfl
    rw [hEq]
    simp
  have hloc (s t : ℝ) (hst : A.pos s = B.pos t) :
      ∃ side : Side, (A.project 0).onSide (B.project 0) s t side := by
    obtain ⟨O,H,hR⟩ := hRule 0 0 s t hst
    rcases hR.2.2.1 hraise with hm | hside
    · obtain ⟨u,hu,v,hv,hsu,htv,hagree⟩ := hm
      exact False.elim (hshared ⟨s,by simp [Passage.project,hIa],u,hu,t,by simp [Passage.project,hIb],v,hv,
        hsu,htv.ne,hagree.1⟩)
    · exact hside
  have harc : ∀ s t : ℝ, s < t → ¬ B.pos '' Icc s t ⊆ range A.pos := fun s t hst =>
    no_runAlong_reverse_of_no_sharedAny hA hB hIa hIb hshared hst
  have hside := oneSided hA hB.cont (fun s t hst =>
    let ⟨_,h⟩ := hloc s t hst; locallyOneSided_of_project h) harc
  rcases tailUpperIncluded_total_of_oneSided hA hB hside with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end IGBlueprint.Lib.N28_3
