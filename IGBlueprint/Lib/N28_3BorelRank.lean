import IGBlueprint.Lib.N28_3SideRank
import IGBlueprint.Lib.N28_3Rank

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- The countable far-right comparison has a Borel version on the entire
sampling space, correct at every pair of proper lines. -/
theorem exists_measurableSet_tailUpperIncluded {Ω : Type} [MeasurableSpace Ω]
    {f g : Ω → ℝ → ℂ} (hf : ∀ q : ℚ, Measurable (fun ω => f ω q))
    (hg : ∀ q : ℚ, Measurable (fun ω => g ω q)) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, ProperLine (f ω) → ProperLine (g ω) →
      (ω ∈ E ↔ tailUpperIncluded (f ω) (g ω)) := by
  choose U hU heU using fun b : ℚ × ℚ × ℚ => exists_measurableSet_mem_upSet' hf
    (measurable_const (a := IGBlueprint.Lib.N14_1.ctr b))
  choose D hD heD using fun b : ℚ × ℚ × ℚ => exists_measurableSet_mem_downSet hg
    (measurable_const (a := IGBlueprint.Lib.N14_1.ctr b))
  let E := ⋃ n : ℕ, ⋂ b : {b : ℚ × ℚ × ℚ // (n : ℝ) < (IGBlueprint.Lib.N14_1.ctr b).re}, (U b ∩ D b)ᶜ
  refine ⟨E,MeasurableSet.iUnion fun n => MeasurableSet.iInter fun b => ((hU b).inter (hD b)).compl,?_⟩
  intro ω hfp hgp
  rw [tailUpperIncluded_iff_probes hfp hgp]
  simp only [E,mem_iUnion,mem_iInter,mem_compl_iff,mem_inter_iff,heU _ _ hfp,heD _ _ hgp,Subtype.forall]

/-- One Borel rank on the literal entrance field and both actual capacity
rays. The strict order is obtained by excluding a simultaneous reverse
upper-side inclusion, so asymmetry holds even outside the proper support. -/
theorem exists_borel_tailOrder (p : Seed) (L : WPField p.r → PlaneRay → ℝ → ℂ)
    (hL : ∀ q : ℚ, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 q)) :
    ∃ lt : TailOrder p, MeasurableSet {z : WPField p.r × PlaneRay × PlaneRay | lt z.1 z.2.1 z.2.2} ∧
      (∀ h e f, ¬ (lt h e f ∧ lt h f e)) ∧
      ∀ h e f, ProperLine (L h e) → ProperLine (L h f) →
        (lt h e f ↔ tailUpperIncluded (L h e) (L h f) ∧ ¬ tailUpperIncluded (L h f) (L h e)) := by
  let Ω := WPField p.r × PlaneRay × PlaneRay
  let f := fun z : Ω => L z.1 z.2.1
  let g := fun z : Ω => L z.1 z.2.2
  have hf (q : ℚ) : Measurable (fun z => f z q) :=
    (hL q).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hg (q : ℚ) : Measurable (fun z => g z q) :=
    (hL q).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  obtain ⟨E,hE,he⟩ := exists_measurableSet_tailUpperIncluded hf hg
  let S := fun z : Ω => (z.1,z.2.2,z.2.1)
  have hS : Measurable S := measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
    (measurable_fst.comp measurable_snd))
  let lt : TailOrder p := fun h e f => (h,e,f) ∈ E ∧ (h,f,e) ∉ E
  refine ⟨lt,?_,?_,?_⟩
  · exact hE.inter (hE.preimage hS).compl
  · intro h e f he
    exact he.1.2 he.2.1
  · intro h e f hfe hff
    have hef := he (h,e,f) hfe hff
    have hfe' := he (h,f,e) hff hfe
    change ((h,e,f) ∈ E ∧ (h,f,e) ∉ E) ↔ _
    exact and_congr hef (not_congr hfe')

/-- The measurable rank verifies all three ordering clauses of the frozen
Ranks definition from the respective genuine proper-line comparisons,
common deck translations and common physical tails in the equality case. -/
theorem ranks_of_tailUpperIncluded_or_sameTail (p : Seed) (Q : WPField p.r → Measure PlaneRay)
    (hQ : Given (entrance p) Prod.snd Prod.fst Q) (L : WPField p.r → PlaneRay → ℝ → ℂ)
    (hL : ∀ q : ℚ, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 q))
    (hpair : ∀ᵐ h ∂wpField p.r, ∀ᵐ z ∂(Q h).prod (Q h),
      ProperLine (L h z.1) ∧ ProperLine (L h z.2) ∧
      (tailUpperIncluded (L h z.1) (L h z.2) ∨ tailUpperIncluded (L h z.2) (L h z.1) ∨
        z.1.path.sameTail z.2.path) ∧
      (tailUpperIncluded (L h z.1) (L h z.2) → tailUpperIncluded (L h z.2) (L h z.1) →
        z.1.path.sameTail z.2.path) ∧
      ProperLine (L (dyadicField p h) (dyadicRay z.1)) ∧ ProperLine (L (dyadicField p h) (dyadicRay z.2)) ∧
      ∃ w : ℂ, range (L (dyadicField p h) (dyadicRay z.1)) = (fun x => x+w) '' range (L h z.1) ∧
        range (L (dyadicField p h) (dyadicRay z.2)) = (fun x => x+w) '' range (L h z.2))
    (htriple : ∀ᵐ h ∂wpField p.r, ∀ᵐ z ∂(Q h).prod ((Q h).prod (Q h)),
      ProperLine (L h z.1) ∧ ProperLine (L h z.2.1) ∧ ProperLine (L h z.2.2)) :
    ∃ lt, Ranks p lt := by
  obtain ⟨lt,hlt,hasym,he⟩ := exists_borel_tailOrder p L hL
  refine ⟨lt,hlt,Q,hQ,?_⟩
  filter_upwards [hpair,htriple] with h hp ht
  refine ⟨?_,?_⟩
  · filter_upwards [hp] with z hz
    obtain ⟨h₁,h₂,hcomp,htail,h₁',h₂',w,hw₁,hw₂⟩ := hz
    have hl := he h z.1 z.2 h₁ h₂
    have hr := he h z.2 z.1 h₂ h₁
    have hdy := he (dyadicField p h) (dyadicRay z.1) (dyadicRay z.2) h₁' h₂'
    refine ⟨hasym h z.1 z.2,?_,?_⟩
    · intro hnot hnot'
      rcases hcomp with hc | hc | hs
      · exact htail hc (not_not.1 (fun hn => hnot (hl.2 ⟨hc,hn⟩)))
      · exact htail (not_not.1 (fun hn => hnot' (hr.2 ⟨hc,hn⟩))) hc
      · exact hs
    · rw [hl,hdy,tailUpperIncluded_translate_iff h₁ h₂ h₁' h₂' hw₁ hw₂,
        tailUpperIncluded_translate_iff h₂ h₁ h₂' h₁' hw₂ hw₁]
  · filter_upwards [ht] with z hz
    obtain ⟨h₁,h₂,h₃⟩ := hz
    rintro h12 h23
    obtain ⟨h12,h21⟩ := (he h z.1 z.2.1 h₁ h₂).1 h12
    obtain ⟨h23,h32⟩ := (he h z.2.1 z.2.2 h₂ h₃).1 h23
    exact (he h z.1 z.2.2 h₁ h₃).2 ⟨tailUpperIncluded_trans h12 h23,
      fun h31 => h32 (tailUpperIncluded_trans h31 h12)⟩

/-- The measurable rank verifies all three ordering clauses of the frozen
Ranks definition from the respective genuine proper-line comparisons,
common deck translations and common physical tails in the equality case. -/
theorem ranks_of_tailUpperIncluded (p : Seed) (Q : WPField p.r → Measure PlaneRay)
    (hQ : Given (entrance p) Prod.snd Prod.fst Q) (L : WPField p.r → PlaneRay → ℝ → ℂ)
    (hL : ∀ q : ℚ, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 q))
    (hpair : ∀ᵐ h ∂wpField p.r, ∀ᵐ z ∂(Q h).prod (Q h),
      ProperLine (L h z.1) ∧ ProperLine (L h z.2) ∧
      (tailUpperIncluded (L h z.1) (L h z.2) ∨ tailUpperIncluded (L h z.2) (L h z.1)) ∧
      (tailUpperIncluded (L h z.1) (L h z.2) → tailUpperIncluded (L h z.2) (L h z.1) →
        z.1.path.sameTail z.2.path) ∧
      ProperLine (L (dyadicField p h) (dyadicRay z.1)) ∧ ProperLine (L (dyadicField p h) (dyadicRay z.2)) ∧
      ∃ w : ℂ, range (L (dyadicField p h) (dyadicRay z.1)) = (fun x => x+w) '' range (L h z.1) ∧
        range (L (dyadicField p h) (dyadicRay z.2)) = (fun x => x+w) '' range (L h z.2))
    (htriple : ∀ᵐ h ∂wpField p.r, ∀ᵐ z ∂(Q h).prod ((Q h).prod (Q h)),
      ProperLine (L h z.1) ∧ ProperLine (L h z.2.1) ∧ ProperLine (L h z.2.2)) :
    ∃ lt, Ranks p lt := by
  refine ranks_of_tailUpperIncluded_or_sameTail p Q hQ L hL ?_ htriple
  filter_upwards [hpair] with h hh
  filter_upwards [hh] with z hz
  obtain ⟨h₁,h₂,hcomp,htail,h₁',h₂',w,hw₁,hw₂⟩ := hz
  exact ⟨h₁,h₂,hcomp.elim Or.inl (fun hc => Or.inr (Or.inl hc)),htail,h₁',h₂',w,hw₁,hw₂⟩

end IGBlueprint.Lib.N28_3
