import IGBlueprint.Lib.Stm28_3
import IGBlueprint.Lib.N28_4FinRkD
import IGBlueprint.S22
import IGBlueprint.S24Order
import IGBlueprint.S24Order

/-!
# Node 28.4: the ranked order of an entrance pair, with proved inputs

See `N28_4FinRkA`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N28_4Fin.Rk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-! From `N28_3ReplicaFamily`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open IGBlueprint IGBlueprint.Lib.N29_1

/-- Given simultaneous real bank alignment on the actual entrance law,
the literal pair of conditional replicas produces the equal-angle
RayFamily needed for the local contact theorem. -/
theorem exists_replica_family {p : Seed} (hp : p.good)
    (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _))
    (hAlign : ∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep) :
    ∃ S : PlanePair p → Ray, Measurable S ∧
      (∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep ∧ S x = (x.1.addIndex j).sequence) ∧
      RayFamily (.plane p.r) p (replicaLaw p Q) (fun _ : Fin 2 => 0) (fun _ => 0)
        (fun z => z.1.rep) (replicaSequences S) := by
  haveI := N24_5.Closed.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.Closed.map_snd_entrance hp]; infer_instance
  haveI : IsProbabilityMeasure (replicaLaw p Q) := inferInstanceAs (IsProbabilityMeasure (wpField p.r ⊗ₘ (Q ×ₖ Q)))
  have hr := N21_2.seed_r_pos hp
  have hreg : ∀ᵐ x ∂entrance p, x.1.generated ∧ Continuous x.1.X := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => e.generated ∧ Continuous e.X) measurable_fst.aemeasurable ?_
    rw [N24_5.Closed.map_fst_entrance hp]
    exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun e he => ⟨he.1,he.2.1⟩
  have hH : Measurable (fun x : PlanePair p => x.2.rep) := (N21_2.measurable_rep hr).comp measurable_snd
  obtain ⟨S,hS,hsel⟩ := IGBlueprint.Lib.N29_2.exists_measurable_alignedSequence hp Prod.fst
    (fun x : PlanePair p => x.2.rep) measurable_fst hH hreg
  have hs : ∀ᵐ x ∂entrance p, ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep ∧ S x = (x.1.addIndex j).sequence := by
    filter_upwards [hsel,hAlign] with x hx ⟨j,hj⟩
    exact ⟨j,hj,hx j hj⟩
  refine ⟨S,hS,hs,?_⟩
  let P := replicaLaw p Q
  let h := fun z : ReplicaSpace p => z.1.rep
  let γ := replicaSequences S
  have hh : Measurable h := (N21_2.measurable_rep hr).comp measurable_fst
  have hγ : Measurable γ := measurable_replicaSequences hS
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl,rfl,hr⟩,?_,fun _ => rfl⟩
    change IsConnected (points (⊤ : Window))
    rw [points_top]
    exact isConnected_univ
  have hlaw : HasLawOn P h (Background.plane p.r).law := by
    refine ⟨hh.aemeasurable,?_⟩
    rw [plane_background_law hp]
    change P.map (ModField.rep ∘ Prod.fst) = _
    rw [← Measure.map_map (N21_2.measurable_rep hr) measurable_fst,replicaLaw_field hp Q]
  refine ⟨hfits,inferInstance,hlaw,?_,independentOver_replicaSequences hp Q S hS⟩
  obtain ⟨hl,hR⟩ := replicaLaw_pair hp Q hQ
  have hSample (i : Fin 2) (E : ReplicaSpace p → PlaneRay) (hE : Measurable E)
      (hPair : P.map (fun z => (E z,z.1)) = entrance p)
      (hEq : ∀ z, γ z i = S (E z,z.1)) :
      RaySample (.plane p.r) p P 0 0 h (fun z => γ z i) := by
    refine ⟨by change (0 : ℂ) ∈ points (⊤ : Window); rw [points_top]; exact mem_univ _,
      ((measurable_pi_apply i).comp hγ).aemeasurable,?_⟩
    simp only [show (Background.plane p.r).U = ⊤ from rfl,ite_true,zero_mul]
    change ∃ e : ReplicaSpace p → PlaneRay,
      HasLawOn P (fun z => (e z,reduceField p.r (moveField (U := ⊤) ⊤ 0 0 (h z)))) (entrance p) ∧
      ∀ᵐ z ∂P, ∃ j : ℤ, ((e z).addIndex j).aligned p (moveField (U := ⊤) ⊤ 0 0 (h z)) ∧
        γ z i = ((e z).addIndex j).sequence
    simp only [moveField_plane_zero,N25_2Pin.shift_zero]
    have hreduce (z : ReplicaSpace p) : reduceField p.r (h z) = z.1 := N21_2.reduce_rep hr _
    simp_rw [hreduce]
    have hae : ∀ᵐ z ∂P, ∃ j : ℤ, ((E z).addIndex j).aligned p (h z) ∧ S (E z,z.1) = ((E z).addIndex j).sequence := by
      refine ae_of_ae_map (f := fun z => (E z,z.1)) (p := fun x : PlanePair p =>
        ∃ j : ℤ, (x.1.addIndex j).aligned p x.2.rep ∧ S x = (x.1.addIndex j).sequence)
          (hE.prodMk measurable_fst).aemeasurable ?_
      rwa [hPair]
    refine ⟨E,⟨(hE.prodMk measurable_fst).aemeasurable,hPair⟩,?_⟩
    filter_upwards [hae] with z ⟨j,hj,he⟩
    exact ⟨j,hj,(hEq z).trans he⟩
  intro i
  fin_cases i
  · exact hSample 0 (fun z => z.2.1) (measurable_fst.comp measurable_snd) hl (fun _ => rfl)
  · exact hSample 1 (fun z => z.2.2) (measurable_snd.comp measurable_snd) hR (fun _ => rfl)

end

/-! From `N28_3RankAssembly`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open IGBlueprint IGBlueprint.Lib.N29_1

/-- The actual pair covariance provides both the tie and translation clauses
of the rank. Only the local-rule comparison of two conditional replicas
remains as a separate input. -/
theorem ranks_of_covariant_line_comparison {p : Seed} (hp : p.good)
    (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _))
    (L : WPField p.r → PlaneRay → ℝ → ℂ)
    (hL : ∀ t, Measurable (fun z : WPField p.r × PlaneRay => L z.1 z.2 t))
    (hgood : ∀ᵐ x ∂entrance p, x.1.generated ∧ ProperLine (L x.2 x.1) ∧
      (∀ t, Complex.exp (L x.2 x.1 t) = x.1.η t) ∧
      ProperLine (L (dyadicField p x.2) (dyadicRay x.1)) ∧
      range (L (dyadicField p x.2) (dyadicRay x.1)) =
        (fun z => z+(-(Real.log 2 : ℂ)-((scaledOffset p x.2 : ℤ) : ℂ)*fullTurn*Complex.I)) '' range (L x.2 x.1))
    (hcomp : ∀ᵐ h ∂wpField p.r, ∀ᵐ z ∂(Q h).prod (Q h),
      tailUpperIncluded (L h z.1) (L h z.2) ∨ tailUpperIncluded (L h z.2) (L h z.1) ∨ z.1.path.sameTail z.2.path) :
    ∃ lt, Ranks p lt := by
  have hfiber := ae_conditional_ray_of_entrance hp hQ
    (R := fun h e => e.generated ∧ ProperLine (L h e) ∧
      (∀ t, Complex.exp (L h e t) = e.η t) ∧
      ProperLine (L (dyadicField p h) (dyadicRay e)) ∧
      range (L (dyadicField p h) (dyadicRay e)) =
        (fun z => z+(-(Real.log 2 : ℂ)-((scaledOffset p h : ℤ) : ℂ)*fullTurn*Complex.I)) '' range (L h e)) hgood
  apply ranks_of_tailUpperIncluded_or_sameTail p Q hQ L (fun q => hL q)
  · filter_upwards [hfiber,hcomp] with h hh hc
    filter_upwards [N24_5.ae_fst_of hh,N24_5.ae_snd_of hh,hc] with z h₁ h₂ hcomp
    obtain ⟨he,hp₁,hExp₁,hp₁',hc₁⟩ := h₁
    obtain ⟨hd,hp₂,hExp₂,hp₂',hc₂⟩ := h₂
    exact ⟨hp₁,hp₂,hcomp,sameTail_of_equal_upper_rank he hd hp₁ hp₂ hExp₁ hExp₂,hp₁',hp₂',_,hc₁,hc₂⟩
  · filter_upwards [hfiber] with h hh
    have hproper := hh.mono fun e he => he.2.1
    let ν := Q h
    haveI : IsProbabilityMeasure ν := inferInstance
    haveI : IsProbabilityMeasure (ν.prod ν) := inferInstance
    have htail : ∀ᵐ z ∂ν.prod ν, ProperLine (L h z.1) ∧ ProperLine (L h z.2) :=
      (N24_5.ae_fst_of hproper).and (N24_5.ae_snd_of hproper)
    have hfirst : ∀ᵐ z ∂ν.prod (ν.prod ν), ProperLine (L h z.1) := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun e : PlaneRay => ProperLine (L h e)) measurable_fst.aemeasurable ?_
      simpa only [Measure.map_fst_prod,measure_univ,one_smul] using hproper
    have hlast : ∀ᵐ z ∂ν.prod (ν.prod ν), ProperLine (L h z.2.1) ∧ ProperLine (L h z.2.2) := by
      refine ae_of_ae_map (f := Prod.snd) (p := fun z : PlaneRay × PlaneRay => ProperLine (L h z.1) ∧ ProperLine (L h z.2)) measurable_snd.aemeasurable ?_
      simpa only [Measure.map_snd_prod,measure_univ,one_smul] using htail
    exact hfirst.and hlast

end

/-! From `N28_3EntranceRanks`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open IGBlueprint IGBlueprint.Lib.N29_1

/-- In the genuine entrance replica law the local contact theorem, applied
to both selected aligned sequences, supplies the missing comparison of
conditional rays. The only extra alignment input is the simultaneous
real bank reading in the frozen RaySample definition. -/
theorem exists_ranks_of_entrance_alignment (h27 : Frozen27_5) (h28 : Frozen28_2) {p : Seed} (hp : p.good) (hk : p.q < 4)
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
    rw [N24_5.Closed.map_fst_entrance hp]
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
  have hRule := ae_localRule_all_contacts h27 h28 hp hk hfamily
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

end

end IGBlueprint.Lib.N28_4Fin.Rk

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint IGBlueprint.Lib

/-- The frozen 28.3, from the frozen 27.5 and 28.2. All other inputs are proved. -/
theorem n28_3_of (h27 : Frozen27_5) (h28 : Frozen28_2) : IGBlueprint.Lib.Stm.n28_3 := by
  intro k α β hk ha p
  have hp : p.good := Lib.N28_3.flow_good k α β hk ha
  obtain ⟨lt, hlt⟩ := Rk.exists_ranks_of_entrance_alignment h27 h28 hp hk.2
    (IGBlueprint.n24_4 p hp).1 (ae_entrance_aligned hp)
  obtain ⟨hG, hrec⟩ := IGBlueprint.n24_5 p hp lt hlt
  refine ⟨hp, Lib.N28_3.flow_r k α β hk.1, hG, hrec.2, fun U m hU => ?_⟩
  have h22 := IGBlueprint.n22_1 p U m hp hU
  exact ⟨h22.2.2.2 hG, fun V O hV hO hVO => ((h22.1 V hV).2.2 O hO hVO).2 hG⟩

end IGBlueprint.Lib.N28_4Fin
