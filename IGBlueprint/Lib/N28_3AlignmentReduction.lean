import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N28_3EqualAngleOrder
import IGBlueprint.Lib.N28_3RankAssembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- In the genuine entrance replica law the local contact theorem, applied
to both selected aligned sequences, supplies the missing comparison of
conditional rays. The only extra alignment input is the simultaneous
real bank reading in the frozen RaySample definition. -/
theorem exists_ranks_of_entrance_alignment {p : Seed} (hp : p.good) (hk : p.q < 4)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hAlign : ∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep) :
    ∃ lt, Ranks p lt := by
  obtain ⟨Q,hQm,hQ⟩ := exists_entrance_ray_kernel hp
  letI := hQm
  obtain ⟨S,hS,hseq,hfamily⟩ := exists_replica_family hp Q hQ hAlign
  obtain ⟨L,hL,hgood⟩ := exists_covariant_entrance_line_aligned hp hk hInv
  refine ranks_of_covariant_line_comparison hp Q hQ L hL ?_ ?_
  · filter_upwards [hgood] with x hx
    exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1⟩
  refine ae_conditional_pair_of_replica hp Q (R := fun h e f =>
    tailUpperIncluded (L h e) (L h f) ∨ tailUpperIncluded (L h f) (L h e) ∨ e.path.sameTail f.path) ?_
  let P := replicaLaw p Q
  let γ := replicaSequences S
  have hreg : ∀ᵐ x ∂entrance p, x.1.generated ∧ LogProps x.1 ∧ Continuous x.1.tipLog := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => e.generated ∧ LogProps e ∧ Continuous e.tipLog)
      measurable_fst.aemeasurable ?_
    rw [N24_5.map_fst_entrance hp]
    exact ((N24_5.planeLaw_rayLaw hp).2.1.mono fun e he => he.1).and
      ((ae_logProps hp hk).and (ae_continuous_tipLog hp hk))
  let R := fun x : PlanePair p => x.1.generated ∧ LogProps x.1 ∧ Continuous x.1.tipLog ∧
    ∃ j : ℤ, S x = (x.1.addIndex j).sequence ∧ L x.2 x.1 = deck j ∘ x.1.tipLog
  have hR : ∀ᵐ x ∂entrance p, R x := by
    filter_upwards [hreg,hseq,hgood] with x ⟨he,hlog,hcont⟩ ⟨j,hj,hS⟩ hgood
    exact ⟨he,hlog,hcont,j,hS,hgood.2.2.2.2.2 j hj⟩
  obtain ⟨hpair₁,hpair₂⟩ := replicaLaw_pair hp Q hQ
  have h₁ : ∀ᵐ z ∂P, R (z.2.1,z.1) := by
    refine ae_of_ae_map (p := R) ((measurable_fst.comp measurable_snd).prodMk measurable_fst).aemeasurable ?_
    change ∀ᵐ x ∂(replicaLaw p Q).map (fun z => (z.2.1,z.1)), R x
    rwa [hpair₁]
  have h₂ : ∀ᵐ z ∂P, R (z.2.2,z.1) := by
    refine ae_of_ae_map (p := R) ((measurable_snd.comp measurable_snd).prodMk measurable_fst).aemeasurable ?_
    change ∀ᵐ x ∂(replicaLaw p Q).map (fun z => (z.2.2,z.1)), R x
    rwa [hpair₂]
  have hRule := ae_localRule_all_contacts hp hk hfamily
  filter_upwards [h₁,h₂,hRule] with z h₁ h₂ hRule
  obtain ⟨he,hlog₁,hcont₁,i,hi,hL₁⟩ := h₁
  obtain ⟨hf,hlog₂,hcont₂,j,hj,hL₂⟩ := h₂
  have hγ₁ : γ z 0 = (z.2.1.addIndex i).sequence := hi
  have hγ₂ : γ z 1 = (z.2.2.addIndex j).sequence := hj
  have hline (a b : ℤ) : IsLine (Passage.logLine ⊤ (γ z 0) p 0 a) ∧ IsLine (Passage.logLine ⊤ (γ z 1) p 0 b) := by
    rw [hγ₁,hγ₂]
    exact ⟨isLine_logLine hlog₁ hcont₁ i a p 0,isLine_logLine hlog₂ hcont₂ j b p 0⟩
  have hExp₁ (a : ℤ) (t : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ z 0) p 0 a).pos t) = z.2.1.η t := by
    rw [hγ₁,logLine_pos hlog₁.toTipProps i a ⊤ rfl p 0,Function.comp_apply,exp_deck,
      exp_tipLog (hlog₁.tip t) (hlog₁.ne t)]
  have hExp₂ (b : ℤ) (t : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ z 1) p 0 b).pos t) = z.2.2.η t := by
    rw [hγ₂,logLine_pos hlog₂.toTipProps j b ⊤ rfl p 0,Function.comp_apply,exp_deck,
      exp_tipLog (hlog₂.tip t) (hlog₂.ne t)]
  have hc := equal_angle_rank_comparison he hf hlog₁.toTipProps.infty hlog₂.toTipProps.infty hline hExp₁ hExp₂ hRule
  change tailUpperIncluded (Passage.logLine ⊤ (γ z 0) p 0 0).pos (Passage.logLine ⊤ (γ z 1) p 0 0).pos ∨
    tailUpperIncluded (Passage.logLine ⊤ (γ z 1) p 0 0).pos (Passage.logLine ⊤ (γ z 0) p 0 0).pos ∨
    z.2.1.path.sameTail z.2.2.path at hc
  rw [hγ₁,hγ₂,logLine_pos hlog₁.toTipProps i 0 ⊤ rfl p 0,logLine_pos hlog₂.toTipProps j 0 ⊤ rfl p 0,
    add_zero,add_zero,← hL₁,← hL₂] at hc
  exact hc

/-- All clauses of the frozen 28.3 statement follow from simultaneous
alignment of the genuine entrance pair, using the earlier numbered nodes
for the contact rule, dyadic mixing and proper-window transfer. -/
theorem n28_3_of_entrance_alignment (k α β : ℝ) (hk : flowing k) (ha : -chi k < α)
    (hAlign : ∀ᵐ x ∂entrance (Seed.flow k α β), ∃ j : ℤ,
      (x.1.addIndex j).aligned (Seed.flow k α β) x.2.rep) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U := by
  intro p
  have hp : p.good := flow_good k α β hk ha
  have hq : p.q < 4 := hk.2
  have hrank := exists_ranks_of_entrance_alignment hp hq (n24_4 p hp).1 hAlign
  obtain ⟨hp,hr,hgraph,hrec,hproper⟩ := n28_3_of_ranks k α β hk ha hrank
  exact ⟨hp,hr,hgraph,hrec.2,hproper⟩

end IGBlueprint.Lib.N28_3
