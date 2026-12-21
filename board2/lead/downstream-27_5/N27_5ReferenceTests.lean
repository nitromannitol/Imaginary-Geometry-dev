import IGBlueprint.Lib.N27_5FamilyRestrict
import IGBlueprint.S27Arrival

/-! Impose the actual ordinary first-contact and persistence tests
and all fixed dense-sublist ShortHelpers tests on one countable
reference experiment, before any contacts or gate neighborhoods
are chosen. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5ReferenceTests
open N27_5FamilyRestrict

/-- The two-label clause of the frozen 27.3 theorem gives every
distinct ordered pair test on the single reference array. -/
theorem ae_all_ordinary_pairs {k : ℝ}
    (hPair : ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2→ℂ) (θ : Fin 2→ℝ) (h : Ω→Fld b.U) (γ : Ω→Fin 2→Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x∂P,let a := fun i=>Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t,(a 0).firstAt (a 1) T s t→(a 0).rule (a 1) k s t) ∧
        ∀ s t,(a 0).freshAt (a 1) s t→(a 0).matchedIn (a 1) k s t→(a 0).matchedOut (a 1) k s t)
    {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {z : ℕ→ℂ} {θ : ℕ→ℝ} {h : Ω→Fld b.U} {γ : Ω→ℕ→Ray}
    (hF : OrdinaryFamily b k P z θ h γ) :
    ∀ᵐ ω∂P,let a := fun i=>Passage.ray b.U (z i) (γ ω i) k (θ i);
      ∀ i j,i≠j→
        (∀ T s t,(a i).firstAt (a j) T s t→(a i).rule (a j) k s t) ∧
        ∀ s t,(a i).freshAt (a j) s t→(a i).matchedIn (a j) k s t→(a i).matchedOut (a j) k s t := by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  by_cases hij : i=j
  · exact ae_of_all _ fun _ hne=>(hne hij).elim
  · let e : Fin 2→ℕ := ![i,j]
    have he : Function.Injective e := by
      intro r s hrs
      fin_cases r <;> fin_cases s <;> simp_all [e]
    have h := hPair b P (z∘e) (θ∘e) h (fun ω l=>γ ω (e l))
      (ordinaryFamily_reindex hF e he)
    exact h.mono fun ω hw _=>by simpa [e,Function.comp_def] using hw

/-- For each receiver and a fixed distinct dense sublist with that
receiver's angle, the same array carries all confined new-helper
witnesses from the exact ShortHelpers clause. -/
theorem ae_all_short_helpers_in_sublist {k : ℝ} (hShort : ShortHelpers k)
    {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {z : ℕ→ℂ} {θ : ℕ→ℝ} {h : Ω→Fld b.U} {γ : Ω→ℕ→Ray}
    (hF : OrdinaryFamily b k P z θ h γ)
    (e : ℕ→ℕ→ℕ) (he : ∀ i,Function.Injective (e i))
    (hFirst : ∀ i,e i 0=i) (hAngle : ∀ i n,θ (e i n)=θ i)
    (hDense : ∀ i,denseList b.U (fun n=>z (e i (n+1)))) :
    ∀ᵐ ω∂P,let a := fun i=>Passage.ray b.U (z i) (γ ω i) k (θ i);
      ∀ i r u v,r<u→u<v→(a i).freshInterval r v→
        ∀ O∈𝓝 ((a i).pos r),∃ n,(a i).confinedHelper (a (e i (n+1))) k r u v O := by
  apply ae_all_iff.2
  intro i
  have hSub := ordinaryFamily_reindex hF (e i) (he i)
  have hSub' : OrdinaryFamily b k P (z∘e i) (fun _=>θ i) h (fun ω n=>γ ω (e i n)) := by
    have heq : θ∘e i=fun _=>θ i := funext (hAngle i)
    rwa [heq] at hSub
  have h := hShort b P (z∘e i) (θ i) h (fun ω n=>γ ω (e i n)) hSub' (hDense i)
  filter_upwards [h] with ω hw
  intro r u v hru huv hFresh O hO
  have hFresh' : (Passage.ray b.U (z (e i 0)) (γ ω (e i 0)) k (θ i)).freshInterval r v := by
    simpa [hFirst] using hFresh
  have hO' : O∈𝓝 ((Passage.ray b.U (z (e i 0)) (γ ω (e i 0)) k (θ i)).pos r) := by
    simpa [hFirst] using hO
  obtain ⟨n,hn,hMatch⟩ := hw r u v hru huv hFresh' O hO'
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    refine ⟨n,?_⟩
    simpa [Function.comp_def,hFirst,hAngle] using hMatch

/-- The original carrier follows by forgetting the sublist label. -/
theorem ae_all_short_helpers {k : ℝ} (hShort : ShortHelpers k)
    {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {z : ℕ→ℂ} {θ : ℕ→ℝ} {h : Ω→Fld b.U} {γ : Ω→ℕ→Ray}
    (hF : OrdinaryFamily b k P z θ h γ)
    (e : ℕ→ℕ→ℕ) (he : ∀ i,Function.Injective (e i))
    (hFirst : ∀ i,e i 0=i) (hAngle : ∀ i n,θ (e i n)=θ i)
    (hDense : ∀ i,denseList b.U (fun n=>z (e i (n+1)))) :
    ∀ᵐ ω∂P,let a := fun i=>Passage.ray b.U (z i) (γ ω i) k (θ i);
      ∀ i r u v,r<u→u<v→(a i).freshInterval r v→
        ∀ O∈𝓝 ((a i).pos r),∃ n,n≠i∧(a i).confinedHelper (a n) k r u v O := by
  filter_upwards [ae_all_short_helpers_in_sublist hShort hF e he hFirst hAngle hDense] with ω hw
  intro i r u v hru huv hFresh O hO
  obtain ⟨n,hn⟩ := hw i r u v hru huv hFresh O hO
  exact ⟨e i (n+1),fun heq=>Nat.succ_ne_zero n (he i (heq.trans (hFirst i).symm)),hn⟩

end IGBlueprint.Lib.N27_5ReferenceTests

#print axioms IGBlueprint.Lib.N27_5ReferenceTests.ae_all_ordinary_pairs
#print axioms IGBlueprint.Lib.N27_5ReferenceTests.ae_all_short_helpers

#print axioms IGBlueprint.Lib.N27_5ReferenceTests.ae_all_short_helpers_in_sublist
