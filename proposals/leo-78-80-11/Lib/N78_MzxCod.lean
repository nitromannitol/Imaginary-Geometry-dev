import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N78_MxwCod

/-!
# Node 78.1, `FactF`: countably many readings of a ray

`exists_reading`: for regular rays the live times, the path and the lifted secants of the passage are determined by countably many measurable bits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Nice Fam exists_fam)

/-- Three readings in one. -/
theorem join_three {X : Type} [MeasurableSpace X] {f g k : X → ℕ → Bool} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    ∃ φ : X → ℕ → Bool, Measurable φ ∧ ∀ x y, φ x = φ y → f x = f y ∧ g x = g y ∧ k x = k y := by
  let F : ℕ → X → ℕ → Bool := fun i => if i = 0 then f else if i = 1 then g else k
  have hF : ∀ i, Measurable (F i) := fun i => by
    show Measurable (if i = 0 then f else if i = 1 then g else k)
    split_ifs <;> assumption
  refine ⟨fun x n => F (Nat.unpair n).1 x (Nat.unpair n).2, measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp (hF _), fun x y h => ?_⟩
  have h3 : ∀ i, F i x = F i y := fun i => funext fun m => by
    have := congrFun h (Nat.pair i m)
    simpa using this
  exact ⟨h3 0, h3 1, h3 2⟩

/-- The passages are equal at their live times. -/
structure Agree (a b : Passage) : Prop where
  I : a.I = b.I
  pos : ∀ t ∈ a.I, a.pos t = b.pos t
  arg : ∀ t ∈ a.I, ∀ s ∈ a.I, s < t → a.arg s t = b.arg s t
  off : a.offset = b.offset

/-- **A regular ray is read by countably many bits.** -/
theorem exists_reading (U : Window) (z : ℂ) (k θ : ℝ) : ∃ φ : Ray → ℕ → Bool, Measurable φ ∧ ∀ γ γ' : Ray, Nice (around U z) γ → Nice (around U z) γ' →
    φ γ = φ γ' → Agree (Passage.ray U z γ k θ) (Passage.ray U z γ' k θ) := by
  obtain ⟨L, p, A, h⟩ := exists_fam U z k θ
  have m2 : MeasurableSet {x : Ray × (ℝ × ℂ) | p (x.1, x.2.1) = x.2.2} :=
    measurableSet_eq_fun (h.mp.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd.snd
  have m3 : MeasurableSet {x : Ray × ((ℝ × ℝ) × ℝ) | A (x.1, x.2.1) = x.2.2} :=
    measurableSet_eq_fun (h.mA.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd.snd
  obtain ⟨φ₁, a1, b1⟩ := N78_Mxw.exists_code h.mL
  obtain ⟨φ₂, a2, b2⟩ := N78_Mxw.exists_code m2
  obtain ⟨φ₃, a3, b3⟩ := N78_Mxw.exists_code m3
  obtain ⟨φ, hφ, hc⟩ := join_three a1 a2 a3
  refine ⟨φ, hφ, fun γ γ' hγ hγ' e => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hc _ _ e
  have hI : ∀ t, t ∈ (Passage.ray U z γ k θ).I ↔ t ∈ (Passage.ray U z γ' k θ).I := fun t =>
    (h.eL γ hγ t).symm.trans ((b1 _ _ e1 t).trans (h.eL γ' hγ' t))
  refine ⟨Set.ext hI, fun t ht => ?_, fun t ht s _ hst => ?_, rfl⟩
  · have h1 : p (γ', t) = p (γ, t) := (b2 _ _ e2 (t, p (γ, t))).1 rfl
    exact (h.ep γ hγ t ht).symm.trans (h1.symm.trans (h.ep γ' hγ' t ((hI t).1 ht)))
  · have h1 : A (γ', s, t) = A (γ, s, t) := (b3 _ _ e3 ((s, t), A (γ, s, t))).1 rfl
    exact (h.eA γ hγ t ht s hst).symm.trans (h1.symm.trans (h.eA γ' hγ' t ((hI t).1 ht) s hst))

end IGBlueprint.Lib.N78_Mzx
