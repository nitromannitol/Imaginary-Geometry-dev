import IGBlueprint.Lib.N28_2EnergyCode
import IGBlueprint.Lib.N28_2ProductIndependence
import IGBlueprint.Lib.N28_2TailCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric MarkovZB MarkovHarm

/-- On the actual Dirichlet field with independent auxiliary coins,
trials confined to shrinking bank caps succeed infinitely often
almost surely if their probabilities stay bounded below. Caps
may overlap. Independence is used only from each fixed finite
family of compact energy coordinates and already used coins. -/
theorem bank_trial_tail {W : Window} (hW : ZBAdmissible W) (hne : (points W).Nonempty)
    (P : Measure (Fld W)) [IsProbabilityMeasure P] (hP : IsZeroBoundaryGFF W id P)
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (V : ℕ→Window) (hV : ∀ n,V n≤W)
    (hShrink : ∀ K : Set ℂ,IsCompact K → K⊆points W → ∀ᶠ n in atTop,Disjoint K (points (V n)))
    (B : (n : ℕ)→Set (Fld (V n)×T)) (hB : ∀ n,MeasurableSet (B n))
    {ε : ℝ≥0∞} (hε : 0<ε)
    (hProb : ∀ᶠ n in atTop,ε≤(P.prod (Measure.infinitePi (fun _ : ℕ=>ν)))
      {x | (restrictDist (V n) x.1,x.2 n)∈B n}) :
    ∀ᵐ x∂P.prod (Measure.infinitePi (fun _ : ℕ=>ν)),∀ N : ℕ,∃ n≥N,
      (restrictDist (V n) x.1,x.2 n)∈B n := by
  let Q := Measure.infinitePi (fun _ : ℕ=>ν)
  let μ := P.prod Q
  let A (n : ℕ) := {x : Fld W×(ℕ→T) | (restrictDist (V n) x.1,x.2 n)∈B n}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (((measurable_restrictDist (V n)).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)) (hB n)
  let E := ⋂ N : ℕ,⋃ n≥N,A n
  have hE : MeasurableSet E := MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>hA n
  let tail (N : ℕ) := ⋃ n≥N,A n
  have htail (N : ℕ) : MeasurableSet (tail N) := MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>hA n
  have hanti : Antitone tail := fun i j hij=>iUnion₂_mono' fun k hk=>⟨k,hij.trans hk,subset_rfl⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hProb
  have hMass : ε≤μ E := by
    change ε≤μ (⋂ N,tail N)
    rw [hanti.measure_iInter (fun n=>(htail n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    apply le_iInf
    intro n
    exact (hN₀ (max n N₀) (le_max_right _ _)).trans (measure_mono (subset_iUnion₂ (max n N₀) (le_max_left _ _)))
  obtain ⟨f,hRec⟩ := energy_field_code hW hP
  let I := (ℕ×ℕ)×ℕ
  let J := I⊕ℕ
  let Y : J→Type _ := Sum.elim (fun _=>ℝ) (fun _=>T)
  letI (j : J) : MeasurableSpace (Y j) := by cases j <;> infer_instance
  let F (x : Fld W×(ℕ→T)) (j : J) : Y j := match j with
    | Sum.inl i=>x.1 (cmTestOn (f i))
    | Sum.inr n=>x.2 n
  have hF : Measurable F := measurable_pi_iff.2 fun j=>by
    cases j with
    | inl i => exact (measurable_distOn_apply _).comp measurable_fst
    | inr n => exact (measurable_pi_apply _).comp measurable_snd
  obtain ⟨_,G,hG,hGF⟩ := hRec
  let D (y : (j : J)→Y j) : Fld W×(ℕ→T) := (G (fun i=>y (Sum.inl i)),fun n=>y (Sum.inr n))
  have hD : Measurable D := (hG.comp (measurable_pi_iff.2 fun i=>measurable_pi_apply _)).prodMk
    (measurable_pi_iff.2 fun n=>measurable_pi_apply _)
  have hRecover : Recovers μ F id := by
    refine ⟨hF.aemeasurable,D,hD,?_⟩
    have he : ∀ᵐ x∂μ,G (fun i=>x.1 (cmTestOn (f i)))=x.1 := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      simpa only [μ,Measure.map_fst_prod,measure_univ,one_smul] using hGF
    exact he.mono fun x hx=>Prod.ext hx rfl
  have hInd : ∀ S∈measurableCylinders Y,μ (E∩F ⁻¹' S)=μ E*μ (F ⁻¹' S) := by
    intro S hS
    obtain ⟨s,Z,hZ,rfl⟩ := (mem_measurableCylinders S).1 hS
    let Is := {i : I // Sum.inl i∈s}
    letI : Finite Is := Finite.of_injective (fun i : Is=> (⟨Sum.inl i.1,i.2⟩ : s))
      (fun _ _ he=>Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)))
    have hEvery : ∀ᶠ n in atTop,∀ i : Is,Disjoint (tsupport (f i.1).1) (points (V n)) :=
      eventually_all.2 fun i=>hShrink _ (f i.1).2.2.1 (f i.1).2.2.2
    obtain ⟨n₁,hn₁⟩ := eventually_atTop.1 hEvery
    let N := max n₁ (s.sup (Sum.elim (fun _=>0) (fun n=>n+1)))
    let J₀ := {n : ℕ // n<N}
    let J₁ := {n : ℕ // ¬n<N}
    have hDC (i : Is) (j : J₁) : Disjoint (tsupport (f i.1).1) (points (V j.1)) :=
      hn₁ j.1 ((le_max_left _ _).trans (le_of_not_gt j.2)) i
    let early (x : Fld W×(ℕ→T)) := ((fun i : Is=>x.1 (cmTestOn (f i.1))),fun j : J₀=>x.2 j.1)
    let late (x : Fld W×(ℕ→T)) := ((fun j : J₁=>restrictDist (V j.1) x.1),fun j : J₁=>x.2 j.1)
    have hEnergy := bank_energy_indep_windows hW hne hP (fun i : Is=>f i.1) (fun j : J₁=>V j.1) (fun j=>hV j.1) hDC
    have hCoin := independent_coin_cut ν N
    have hIndObs : IndepFun early late μ := indep_product_observations
      (measurable_pi_iff.2 fun i=>measurable_distOn_apply _)
      (measurable_pi_iff.2 fun j=>measurable_pi_apply j.1)
      (measurable_pi_iff.2 fun j=>measurable_restrictDist _)
      (measurable_pi_iff.2 fun j=>measurable_pi_apply j.1) hEnergy hCoin
    let readEarly (u : (Is→ℝ)×(J₀→T)) (i : s) : Y i.1 :=
      match h : i.1 with
      | Sum.inl a=>u.1 ⟨a,h ▸ i.2⟩
      | Sum.inr n=>u.2 ⟨n,by
          have hle := Finset.le_sup (f:=Sum.elim (fun _=>0) (fun n=>n+1)) (h ▸ i.2)
          have hle' : n+1≤N := hle.trans (le_max_right _ _)
          omega⟩
    have hRead : Measurable readEarly := measurable_pi_iff.2 fun i=>by
      dsimp [readEarly]
      split <;> fun_prop
    let lateSet : Set ((∀ j : J₁,Fld (V j.1))×(J₁→T)) :=
      ⋂ k : ℕ,⋃ j : J₁,⋃ _ : k≤j.1,{w | (w.1 j,w.2 j)∈B j.1}
    have hLate : MeasurableSet lateSet := MeasurableSet.iInter fun k=>MeasurableSet.iUnion fun j=>
      MeasurableSet.iUnion fun _=>(((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)) (hB j.1)
    have hEeq : E=late ⁻¹' lateSet := by
      ext x
      constructor
      · intro hx
        have hx' (k : ℕ) : ∃ j≥k,x∈A j := by simpa only [mem_iUnion] using (mem_iInter.1 hx k)
        apply mem_iInter.2
        intro k
        obtain ⟨j,hj,hjA⟩ := hx' (max k N)
        exact mem_iUnion₂.2 ⟨⟨j,not_lt_of_ge ((le_max_right _ _).trans hj)⟩,(le_max_left _ _).trans hj,hjA⟩
      · intro hx
        apply mem_iInter.2
        intro k
        obtain ⟨j,hj,hmem⟩ := mem_iUnion₂.1 (mem_iInter.1 hx k)
        exact mem_iUnion₂.2 ⟨j.1,hj,hmem⟩
    have hCyl : F ⁻¹' cylinder s Z=early ⁻¹' (readEarly ⁻¹' Z) := by
      ext x
      have he : s.restrict (F x)=readEarly (early x) := by
        funext i
        dsimp [readEarly,F,early,Finset.restrict]
        split <;> rfl
      change s.restrict (F x)∈Z ↔ readEarly (early x)∈Z
      rw [he]
    rw [hEeq,hCyl,inter_comm,mul_comm]
    exact hIndObs.measure_inter_preimage_eq_mul _ _ (hRead hZ) hLate
  have h := tail_code_zero_one μ hE (hε.trans_le hMass) F hF hRecover hInd
  simpa only [μ,E,A,mem_iInter,mem_iUnion] using h

end IGBlueprint.Lib.N28_2
