import IGBlueprint.Lib.N21_3IndependentSup
import IGBlueprint.Lib.N21_3FourierStep


set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

def realIncrement (C : ℝ≥0→Ω→ℝ) (s t : ℝ≥0) : Ω→ℝ :=
  fun x=>C t x-C s x

def finiteRealInnovation (G : Filtration ℝ≥0 mΩ) (C : ℝ≥0→Ω→ℝ) (s : ℝ≥0) (S : Finset ℝ≥0) :=
  G s ⊔ S.sup (fun u=>observed (realIncrement C s u))

theorem finiteRealInnovation_le (G : Filtration ℝ≥0 mΩ) (C : ℝ≥0→Ω→ℝ)
    (hc : ∀ s t,s ≤ t→Measurable[G t] (realIncrement C s t))
    {s v : ℝ≥0} (hsv : s ≤ v) (S : Finset ℝ≥0) (hS : ∀ u∈S,u∈Icc s v) :
    finiteRealInnovation G C s S ≤ G v := by
  apply sup_le (G.mono hsv)
  exact Finset.sup_le fun u hu=>((hc s u (hS u hu).1).mono (G.mono (hS u hu).2) le_rfl).comap_le

theorem finiteRealInnovation_insert (G : Filtration ℝ≥0 mΩ) (C : ℝ≥0→Ω→ℝ)
    (s v a : ℝ≥0) (S : Finset ℝ≥0) (hv : v=s ∨ v∈S) :
    finiteRealInnovation G C s (insert a S)=finiteRealInnovation G C s S⊔observed (realIncrement C v a) := by
  have hvM : Measurable[finiteRealInnovation G C s S] (realIncrement C s v) := by
    rcases hv with hvs|hv
    · subst v
      have h : realIncrement C s s=fun _=>0 := by funext x; simp [realIncrement]
      rw [h];exact measurable_const
    · exact Measurable.of_comap_le ((Finset.le_sup (f:=fun u=>observed (realIncrement C s u)) hv).trans le_sup_right)
  have hEq : finiteRealInnovation G C s (insert a S)=finiteRealInnovation G C s S⊔observed (realIncrement C s a) := by
    simp only [finiteRealInnovation,Finset.sup_insert]
    ac_rfl
  rw [hEq]
  have h1 : realIncrement C s a=fun x=>realIncrement C v a x+realIncrement C s v x := by
    funext x;unfold realIncrement;abel
  have h2 : realIncrement C v a=fun x=>realIncrement C s a x-realIncrement C s v x := by
    funext x;unfold realIncrement;abel
  apply le_antisymm
  · apply sup_le le_sup_left
    exact (show Measurable[finiteRealInnovation G C s S⊔observed (realIncrement C v a)] (realIncrement C s a) from by
      rw [h1]
      exact (Measurable.of_comap_le le_sup_right).add (hvM.mono le_sup_left le_rfl)).comap_le
  · apply sup_le le_sup_left
    exact (show Measurable[finiteRealInnovation G C s S⊔observed (realIncrement C s a)] (realIncrement C v a) from by
      rw [h2]
      exact (Measurable.of_comap_le le_sup_right).sub (hvM.mono le_sup_left le_rfl)).comap_le

theorem finiteRealInnovation_condExp [IsProbabilityMeasure P]
    (G : Filtration ℝ≥0 mΩ) (C : ℝ≥0→Ω→ℝ) (D : ℝ≥0→Ω→ℝ)
    (hc : ∀ s t,s ≤ t→Measurable[G t] (realIncrement C s t))
    (hd : ∀ u,StronglyMeasurable[G u] (D u)) (hi : ∀ u,Integrable (D u) P)
    (hind : ∀ s t,s ≤ t→Indep (observed (realIncrement C s t)) (G s) P)
    (hstep : ∀ s t,s ≤ t→condExp (G s⊔observed (realIncrement C s t)) P (D t)=ᵐ[P] D s)
    (s : ℝ≥0) (S : Finset ℝ≥0) :
    ∀ t,s ≤ t→(∀ u∈S,u∈Icc s t)→ condExp (finiteRealInnovation G C s S) P (D t)=ᵐ[P] D s := by
  have hmart (a b : ℝ≥0) (hab : a ≤ b) : condExp (G a) P (D b)=ᵐ[P] D a := by
    have hle : G a⊔observed (realIncrement C a b) ≤ mΩ :=
      sup_le (G.le _) (((hc a b hab).mono (G.le _) le_rfl).comap_le)
    exact (condExp_condExp_of_le le_sup_left hle).symm.trans
      ((condExp_congr_ae (m:=G a) (hstep a b hab)).trans
        (ae_of_all _ fun x=>by rw [condExp_of_stronglyMeasurable (G.le _) (hd a) (hi a)]))
  induction S using Finset.induction_on_max with
  | empty =>
    intro t hst _
    simpa [finiteRealInnovation] using hmart s t hst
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
    have hH : (finiteRealInnovation G C s S) ≤ G v := finiteRealInnovation_le G C hc hsv S hSv
    have hK : (observed (realIncrement C v a)) ≤ mΩ := ((hc v a hva).mono (G.le _) le_rfl).comap_le
    have hm : StronglyMeasurable[(finiteRealInnovation G C s S)] (D s) := (hd s).mono le_sup_left
    have h1 : condExp ((finiteRealInnovation G C s S)⊔(observed (realIncrement C v a))) P (D v)=ᵐ[P] D s :=
      condExp_sup_indep hH (G.le _) hK (hind v a hva) (hi v) (hi s) (hd v) hm (ih v hsv hSv)
    have h2 : condExp ((finiteRealInnovation G C s S)⊔(observed (realIncrement C v a))) P (D a)=ᵐ[P] D s := by
      exact (condExp_condExp_of_le (sup_le_sup_right hH _) (sup_le (G.le _) hK)).symm.trans
        ((condExp_congr_ae (m:=(finiteRealInnovation G C s S)⊔(observed (realIncrement C v a))) (hstep v a hva)).trans h1)
    rw [finiteRealInnovation_insert G C s v a S hv]
    have h3 : (finiteRealInnovation G C s S)⊔(observed (realIncrement C v a)) ≤ G a := sup_le (hH.trans (G.mono hva)) (hc v a hva).comap_le
    exact (condExp_condExp_of_le h3 (G.le _)).symm.trans
      ((condExp_congr_ae (m:=(finiteRealInnovation G C s S)⊔(observed (realIncrement C v a))) (hmart a t hat)).trans h2)


def allRealInnovation (G : Filtration ℝ≥0 mΩ) (C : ℝ≥0→Ω→ℝ) (s t : ℝ≥0) :=
  G s ⊔ ⨆ u : Icc s t, observed (realIncrement C s u)

theorem allRealInnovation_finsets (G : Filtration ℝ≥0 mΩ) (C : ℝ≥0→Ω→ℝ) (s t : ℝ≥0) :
    allRealInnovation G C s t=⨆ S : Finset (Icc s t),
      finiteRealInnovation G C s (S.image Subtype.val) := by
  apply le_antisymm
  · apply sup_le
    · exact (show G s ≤ finiteRealInnovation G C s ((∅ : Finset (Icc s t)).image Subtype.val) from le_sup_left).trans
        (le_iSup (fun S : Finset (Icc s t)=>finiteRealInnovation G C s (S.image Subtype.val)) ∅)
    · apply iSup_le
      intro u
      exact ((Finset.le_sup (f:=fun v=>observed (realIncrement C s v))
        (show u.1∈({u}:Finset (Icc s t)).image Subtype.val from Finset.mem_image.2 ⟨u,by simp,rfl⟩)).trans le_sup_right).trans
        (le_iSup (fun S : Finset (Icc s t)=>finiteRealInnovation G C s (S.image Subtype.val)) {u})
  · apply iSup_le
    intro S
    apply sup_le le_sup_left
    refine Finset.sup_le fun u hu=>?_
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hu
    exact (le_iSup (fun v : Icc s t=>observed (realIncrement C s v)) v).trans le_sup_right

theorem allRealInnovation_condExp [IsProbabilityMeasure P]
    (G : Filtration ℝ≥0 mΩ) (C : ℝ≥0→Ω→ℝ) (D : ℝ≥0→Ω→ℝ)
    (hc : ∀ s t,s ≤ t→Measurable[G t] (realIncrement C s t))
    (hd : ∀ u,StronglyMeasurable[G u] (D u)) (hi : ∀ u,Integrable (D u) P)
    (hind : ∀ s t,s ≤ t→Indep (observed (realIncrement C s t)) (G s) P)
    (hstep : ∀ s t,s ≤ t→condExp (G s⊔observed (realIncrement C s t)) P (D t)=ᵐ[P] D s)
    {s t : ℝ≥0} (hst : s ≤ t) :
    condExp (allRealInnovation G C s t) P (D t)=ᵐ[P] D s := by
  let H (S : Finset (Icc s t)) := finiteRealInnovation G C s (S.image Subtype.val)
  have hHmono : Monotone H := fun A B hAB=>sup_le_sup_left (Finset.sup_mono (Finset.image_subset_image hAB)) _
  have hHle (S) : H S ≤ G t := finiteRealInnovation_le G C hc hst _ (fun _ hu=>by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hu;exact v.2)
  have hgen : allRealInnovation G C s t=MeasurableSpace.generateFrom (⋃ S, {A | MeasurableSet[H S] A}) := by
    rw [allRealInnovation_finsets]
    exact (MeasurableSpace.generateFrom_iUnion_measurableSet H).symm
  have hpi : IsPiSystem (⋃ S, {A | MeasurableSet[H S] A}) :=
    isPiSystem_iUnion_of_monotone _ (fun S=>@MeasurableSpace.isPiSystem_measurableSet Ω (H S)) (fun _ _ h=>hHmono h)
  have hAll : allRealInnovation G C s t ≤ mΩ := by
    rw [allRealInnovation_finsets]
    exact iSup_le fun S=>(hHle S).trans (G.le _)
  have hD : StronglyMeasurable[allRealInnovation G C s t] (D s) := (hd s).mono le_sup_left
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hAll (hi t)
    (fun _ _ _=>(hi s).integrableOn) (fun A hA _=>?_) hD.aestronglyMeasurable
  have hz : ∫ x in A,(D t x-D s x) ∂P=0 := by
    apply integral_zero_of_piSystem ((hi t).sub (hi s)) hAll hgen hpi (mem_iUnion.2 ⟨∅,show MeasurableSet[H ∅] univ from MeasurableSet.univ⟩) _ hA
    intro B hB
    obtain ⟨S,hS⟩ := mem_iUnion.1 hB
    have hce := finiteRealInnovation_condExp G C D hc hd hi hind hstep s (S.image Subtype.val) t hst
      (fun _ hu=>by obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hu;exact v.2)
    change (∫ x in B,D t x-D s x ∂P)=0
    rw [integral_sub (hi t).integrableOn (hi s).integrableOn,
      ← setIntegral_condExp ((hHle S).trans (G.le _)) (hi t) hS,
      integral_congr_ae (ae_restrict_of_ae hce),sub_self]
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn,sub_eq_zero] at hz
  exact hz.symm

end IGBlueprint.Lib.N22_1
