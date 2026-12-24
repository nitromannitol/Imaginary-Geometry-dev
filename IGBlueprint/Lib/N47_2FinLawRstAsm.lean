import IGBlueprint.Lib.N47_2FinLawRstFam

/-!
# Node 47.2, step `LawStep`: `RestStep`

`restStep`: **if the relation of the codes is Borel, the good laws form a null measurable set.** The three conditions of `GoodAt` are
treated one by one: `ex` is a projection of a Borel set; `law` and `ind` say that a Borel condition holds for all codes (for all
sequences of codes) of a Borel relation, so their complements are projections of Borel sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N29_8Plane (Hs meas_ex)

/-- The codes whose map takes a given value. -/
theorem meas_hit (w : ℂ) : MeasurableSet {c : Cod | ∃ z ∈ H, c.f z = w} := by
  have hc : Continuous fun q : C(Ch, ℂ) × Hs => q.1 (⟨q.2.1, subset_closure q.2.2⟩ : Ch) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have h := (measurableSet_setOfPred.2 (meas_ex (S := {q : C(Ch, ℂ) × Hs | q.1 (⟨q.2.1, subset_closure q.2.2⟩ : Ch) = w})
    (isClosed_eq hc continuous_const))).preimage (measurable_id (α := Cod)).fst.snd
  convert h using 1
  ext c
  have e : ∀ z (hz : z ∈ H), c.f z = c.1.2 (⟨z, subset_closure hz⟩ : Ch) := fun z hz => dite_eq_left (subset_closure hz)
  constructor
  · rintro ⟨z, hz, h1⟩; exact ⟨⟨z, hz⟩, (e z hz).symm.trans h1⟩
  · rintro ⟨⟨z, hz⟩, h1⟩; exact ⟨z, hz, (e z hz).trans h1⟩

/-- **The good laws, if the relation of the codes is Borel.** -/
theorem restStep : RestStep := by
  intro hrel K hK X _ _ p L R hp hL hR κ hκ μ hμ
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hE : ∀ n, MeasurableSet {q : X × Cod | Rel K (p q.1) (L q.1) (R q.1) n q.2} := fun n =>
    (hrel K hK n).preimage (((hp.comp measurable_fst).prodMk ((hL.comp measurable_fst).prodMk (hR.comp measurable_fst))).prodMk measurable_snd)
  have h1 : UM {x | Into (L x) (R x) → ∀ n, Btw (L x) (R x) n → ∃ i ≤ n, ∃ c, Rel K (p x) (L x) (R x) i c ∧ ∃ z ∈ H, c.f z = planeList n} :=
    UM.imp (um_into hL hR) (UM.forall fun n => UM.imp (um_btw hL hR n) (UM.exists fun i => UM.and (UM.prop (i ≤ n))
      (UM.ex (S := {q : X × Cod | Rel K (p q.1) (L q.1) (R q.1) i q.2 ∧ ∃ z ∈ H, q.2.f z = planeList n})
        ((hE i).inter ((meas_hit _).preimage measurable_snd)))))
  have h2 : UM {x | ∀ n, Btw (L x) (R x) n → ∀ c, Rel K (p x) (L x) (R x) n c →
      HasLawOn (κ x) (c.act K) (c.v.field K) ∧ ∀ᵐ h ∂κ x, Drn K (p x) c h} := by
    refine UM.forall fun n => UM.imp (um_btw hL hR n) (um_forall (hE n)
      (Q := fun q => HasLawOn (κ q.1) (q.2.act K) (q.2.v.field K) ∧ ∀ᵐ h ∂κ q.1, Drn K (p q.1) q.2 h) ?_)
    have hv : Measurable fun q : {q : X × Cod | Rel K (p q.1) (L q.1) (R q.1) n q.2} => q.1.1 := measurable_fst.comp measurable_subtype_coe
    exact meas_good hK (hp.comp hv) (measurable_snd.comp measurable_subtype_coe) (fun q => q.2) (κ.comap _ hv)
  have h3 : UM {x | ∀ S : Finset ℕ, (∀ n ∈ S, Btw (L x) (R x) n) → ∀ c : ℕ → Cod, (∀ n ∈ S, Rel K (p x) (L x) (R x) n (c n)) →
      iIndepFun (fun (n : S) => (c n).act K) (κ x)} := by
    refine UM.forall fun S => UM.imp (UM.forall fun n => UM.imp (UM.prop (n ∈ S)) (um_btw hL hR n)) ?_
    have hES : MeasurableSet {q : X × (ℕ → Cod) | ∀ n ∈ S, Rel K (p q.1) (L q.1) (R q.1) n (q.2 n)} := by
      have e : {q : X × (ℕ → Cod) | ∀ n ∈ S, Rel K (p q.1) (L q.1) (R q.1) n (q.2 n)} =
          ⋂ n ∈ S, (fun q : X × (ℕ → Cod) => (q.1, q.2 n)) ⁻¹' {q : X × Cod | Rel K (p q.1) (L q.1) (R q.1) n q.2} := by
        ext q; simp
      rw [e]
      exact Finset.measurableSet_biInter _ fun n _ => (hE n).preimage (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
    refine um_forall hES (Q := fun q => iIndepFun (fun (n : S) => (q.2 n).act K) (κ q.1)) ?_
    have hv : Measurable fun q : {q : X × (ℕ → Cod) | ∀ n ∈ S, Rel K (p q.1) (L q.1) (R q.1) n (q.2 n)} => q.1.1 :=
      measurable_fst.comp measurable_subtype_coe
    exact meas_ind (κ.comap _ hv) (A := fun (n : S) q g => (q.1.2 n).act K g) fun n =>
      meas_actF (c := fun q : {q : X × (ℕ → Cod) | ∀ n ∈ S, Rel K (p q.1) (L q.1) (R q.1) n (q.2 n)} => q.1.2 n)
        ((measurable_pi_apply _).comp (measurable_snd.comp measurable_subtype_coe)) (fun q => q.2 n n.2)
  have e : {x | GoodAt K (p x) (L x) (R x) (κ x)} = _ ∩ (_ ∩ _) := Set.ext fun x =>
    ⟨fun h => ⟨h.ex, h.law, h.ind⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  exact e ▸ (h1.inter (h2.inter h3)) μ hμ

end IGBlueprint.Lib.N47_2FinLaw
