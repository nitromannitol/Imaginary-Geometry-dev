import IGBlueprint.Lib.N21_3IndependentSup
import IGBlueprint.Lib.N21_3FourierStep

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {r : ℝ} [Fact (0<r)]

def circleIncrement (C : ℝ→Ω→AddCircle r) (s t : ℝ) : Ω→AddCircle r :=
  fun x=>C t x-C s x

def finiteInnovation (G : Filtration ℝ mΩ) (C : ℝ→Ω→AddCircle r) (s : ℝ) (S : Finset ℝ) :=
  G s ⊔ S.sup (fun u=>observed (circleIncrement C s u))

theorem finiteInnovation_le (G : Filtration ℝ mΩ) (C : ℝ→Ω→AddCircle r)
    (hc : ∀ s t,s ≤ t→Measurable[G t] (circleIncrement C s t))
    {s v : ℝ} (hsv : s ≤ v) (S : Finset ℝ) (hS : ∀ u∈S,u∈Icc s v) :
    finiteInnovation G C s S ≤ G v := by
  apply sup_le (G.mono hsv)
  exact Finset.sup_le fun u hu=>((hc s u (hS u hu).1).mono (G.mono (hS u hu).2) le_rfl).comap_le

theorem finiteInnovation_insert (G : Filtration ℝ mΩ) (C : ℝ→Ω→AddCircle r)
    (s v a : ℝ) (S : Finset ℝ) (hv : v=s ∨ v∈S) :
    finiteInnovation G C s (insert a S)=finiteInnovation G C s S⊔observed (circleIncrement C v a) := by
  have hvM : Measurable[finiteInnovation G C s S] (circleIncrement C s v) := by
    rcases hv with hvs|hv
    · subst v
      have h : circleIncrement C s s=fun _=>0 := by funext x; simp [circleIncrement]
      rw [h];exact measurable_const
    · exact Measurable.of_comap_le ((Finset.le_sup (f:=fun u=>observed (circleIncrement C s u)) hv).trans le_sup_right)
  have hEq : finiteInnovation G C s (insert a S)=finiteInnovation G C s S⊔observed (circleIncrement C s a) := by
    simp only [finiteInnovation,Finset.sup_insert]
    ac_rfl
  rw [hEq]
  have h1 : circleIncrement C s a=fun x=>circleIncrement C v a x+circleIncrement C s v x := by
    funext x;unfold circleIncrement;abel
  have h2 : circleIncrement C v a=fun x=>circleIncrement C s a x-circleIncrement C s v x := by
    funext x;unfold circleIncrement;abel
  apply le_antisymm
  · apply sup_le le_sup_left
    exact (show Measurable[finiteInnovation G C s S⊔observed (circleIncrement C v a)] (circleIncrement C s a) from by
      rw [h1]
      exact (Measurable.of_comap_le le_sup_right).add (hvM.mono le_sup_left le_rfl)).comap_le
  · apply sup_le le_sup_left
    exact (show Measurable[finiteInnovation G C s S⊔observed (circleIncrement C s a)] (circleIncrement C v a) from by
      rw [h2]
      exact (Measurable.of_comap_le le_sup_right).sub (hvM.mono le_sup_left le_rfl)).comap_le

theorem finiteInnovation_condExp [IsProbabilityMeasure P]
    (G : Filtration ℝ mΩ) (C : ℝ→Ω→AddCircle r) (D : ℝ→Ω→ℝ)
    (hc : ∀ s t,s ≤ t→Measurable[G t] (circleIncrement C s t))
    (hd : ∀ u,StronglyMeasurable[G u] (D u)) (hi : ∀ u,Integrable (D u) P)
    (hind : ∀ s t,s ≤ t→Indep (observed (circleIncrement C s t)) (G s) P)
    (hstep : ∀ s t,s ≤ t→condExp (G s⊔observed (circleIncrement C s t)) P (D t)=ᵐ[P] D s)
    (s : ℝ) (S : Finset ℝ) :
    ∀ t,s ≤ t→(∀ u∈S,u∈Icc s t)→ condExp (finiteInnovation G C s S) P (D t)=ᵐ[P] D s := by
  have hmart (a b : ℝ) (hab : a ≤ b) : condExp (G a) P (D b)=ᵐ[P] D a := by
    have hle : G a⊔observed (circleIncrement C a b) ≤ mΩ :=
      sup_le (G.le _) (((hc a b hab).mono (G.le _) le_rfl).comap_le)
    exact (condExp_condExp_of_le le_sup_left hle).symm.trans
      ((condExp_congr_ae (m:=G a) (hstep a b hab)).trans
        (ae_of_all _ fun x=>by rw [condExp_of_stronglyMeasurable (G.le _) (hd a) (hi a)]))
  induction S using Finset.induction_on_max with
  | empty =>
    intro t hst _
    simpa [finiteInnovation] using hmart s t hst
  | insert a S ha ih =>
    intro t hst hS
    have hsa := (hS a (Finset.mem_insert_self _ _)).1
    have hat := (hS a (Finset.mem_insert_self _ _)).2
    obtain ⟨v,hv,hsv,hva,hSv⟩ : ∃ v,(v=s∨v∈S)∧s ≤ v∧v ≤ a∧∀ u∈S,u∈Icc s v := by
      by_cases hS0 : S.Nonempty
      · let v := S.max' hS0
        have hv := S.max'_mem hS0
        exact ⟨v,Or.inr hv,(hS v (Finset.mem_insert_of_mem hv)).1,(ha v hv).le,
          fun u hu=>⟨(hS u (Finset.mem_insert_of_mem hu)).1,S.le_max' u hu⟩⟩
      · have hSe : S=∅ := Finset.not_nonempty_iff_eq_empty.1 hS0
        exact ⟨s,Or.inl rfl,le_rfl,hsa,by simp [hSe]⟩
    have hH : (finiteInnovation G C s S) ≤ G v := finiteInnovation_le G C hc hsv S hSv
    have hK : (observed (circleIncrement C v a)) ≤ mΩ := ((hc v a hva).mono (G.le _) le_rfl).comap_le
    have hm : StronglyMeasurable[(finiteInnovation G C s S)] (D s) := (hd s).mono le_sup_left
    have h1 : condExp ((finiteInnovation G C s S)⊔(observed (circleIncrement C v a))) P (D v)=ᵐ[P] D s :=
      condExp_sup_indep hH (G.le _) hK (hind v a hva) (hi v) (hi s) (hd v) hm (ih v hsv hSv)
    have h2 : condExp ((finiteInnovation G C s S)⊔(observed (circleIncrement C v a))) P (D a)=ᵐ[P] D s := by
      exact (condExp_condExp_of_le (sup_le_sup_right hH _) (sup_le (G.le _) hK)).symm.trans
        ((condExp_congr_ae (m:=(finiteInnovation G C s S)⊔(observed (circleIncrement C v a))) (hstep v a hva)).trans h1)
    rw [finiteInnovation_insert G C s v a S hv]
    have h3 : (finiteInnovation G C s S)⊔(observed (circleIncrement C v a)) ≤ G a := sup_le (hH.trans (G.mono hva)) (hc v a hva).comap_le
    exact (condExp_condExp_of_le h3 (G.le _)).symm.trans
      ((condExp_congr_ae (m:=(finiteInnovation G C s S)⊔(observed (circleIncrement C v a))) (hmart a t hat)).trans h2)


def allInnovation (G : Filtration ℝ mΩ) (C : ℝ→Ω→AddCircle r) (s t : ℝ) :=
  G s ⊔ ⨆ u : Icc s t, observed (circleIncrement C s u)

theorem allInnovation_finsets (G : Filtration ℝ mΩ) (C : ℝ→Ω→AddCircle r) (s t : ℝ) :
    allInnovation G C s t=⨆ S : Finset (Icc s t),
      finiteInnovation G C s (S.image Subtype.val) := by
  apply le_antisymm
  · apply sup_le
    · exact (show G s ≤ finiteInnovation G C s ((∅ : Finset (Icc s t)).image Subtype.val) from le_sup_left).trans
        (le_iSup (fun S : Finset (Icc s t)=>finiteInnovation G C s (S.image Subtype.val)) ∅)
    · apply iSup_le
      intro u
      exact ((Finset.le_sup (f:=fun v=>observed (circleIncrement C s v))
        (show u.1∈({u}:Finset (Icc s t)).image Subtype.val from Finset.mem_image.2 ⟨u,by simp,rfl⟩)).trans le_sup_right).trans
        (le_iSup (fun S : Finset (Icc s t)=>finiteInnovation G C s (S.image Subtype.val)) {u})
  · apply iSup_le
    intro S
    apply sup_le le_sup_left
    refine Finset.sup_le fun u hu=>?_
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hu
    exact (le_iSup (fun v : Icc s t=>observed (circleIncrement C s v)) v).trans le_sup_right

theorem allInnovation_condExp [IsProbabilityMeasure P]
    (G : Filtration ℝ mΩ) (C : ℝ→Ω→AddCircle r) (D : ℝ→Ω→ℝ)
    (hc : ∀ s t,s ≤ t→Measurable[G t] (circleIncrement C s t))
    (hd : ∀ u,StronglyMeasurable[G u] (D u)) (hi : ∀ u,Integrable (D u) P)
    (hind : ∀ s t,s ≤ t→Indep (observed (circleIncrement C s t)) (G s) P)
    (hstep : ∀ s t,s ≤ t→condExp (G s⊔observed (circleIncrement C s t)) P (D t)=ᵐ[P] D s)
    {s t : ℝ} (hst : s ≤ t) :
    condExp (allInnovation G C s t) P (D t)=ᵐ[P] D s := by
  let H (S : Finset (Icc s t)) := finiteInnovation G C s (S.image Subtype.val)
  have hHmono : Monotone H := fun A B hAB=>sup_le_sup_left (Finset.sup_mono (Finset.image_subset_image hAB)) _
  have hHle (S) : H S ≤ G t := finiteInnovation_le G C hc hst _ (fun _ hu=>by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hu;exact v.2)
  have hgen : allInnovation G C s t=MeasurableSpace.generateFrom (⋃ S, {A | MeasurableSet[H S] A}) := by
    rw [allInnovation_finsets]
    exact (MeasurableSpace.generateFrom_iUnion_measurableSet H).symm
  have hpi : IsPiSystem (⋃ S, {A | MeasurableSet[H S] A}) :=
    isPiSystem_iUnion_of_monotone _ (fun S=>@MeasurableSpace.isPiSystem_measurableSet Ω (H S)) (fun _ _ h=>hHmono h)
  have hAll : allInnovation G C s t ≤ mΩ := by
    rw [allInnovation_finsets]
    exact iSup_le fun S=>(hHle S).trans (G.le _)
  have hD : StronglyMeasurable[allInnovation G C s t] (D s) := (hd s).mono le_sup_left
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hAll (hi t)
    (fun _ _ _=>(hi s).integrableOn) (fun A hA _=>?_) hD.aestronglyMeasurable
  have hz : ∫ x in A,(D t x-D s x) ∂P=0 := by
    apply integral_zero_of_piSystem ((hi t).sub (hi s)) hAll hgen hpi (mem_iUnion.2 ⟨∅,show MeasurableSet[H ∅] univ from MeasurableSet.univ⟩) _ hA
    intro B hB
    obtain ⟨S,hS⟩ := mem_iUnion.1 hB
    have hce := finiteInnovation_condExp G C D hc hd hi hind hstep s (S.image Subtype.val) t hst
      (fun _ hu=>by obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hu;exact v.2)
    change (∫ x in B,D t x-D s x ∂P)=0
    rw [integral_sub (hi t).integrableOn (hi s).integrableOn,
      ← setIntegral_condExp ((hHle S).trans (G.le _)) (hi t) hS,
      integral_congr_ae (ae_restrict_of_ae hce),sub_self]
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn,sub_eq_zero] at hz
  exact hz.symm

end IGBlueprint.Lib.N21_3
