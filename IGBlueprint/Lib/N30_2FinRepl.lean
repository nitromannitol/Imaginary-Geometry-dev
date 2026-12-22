import IGBlueprint.Lib.N25_1FinDisc
import IGBlueprint.Lib.N30_2FinDefs

/-!
# Node 30.2: two samples with the same record

If the records of two schedules agree, then the observed sets agree request by request, and the record of a
request which cuts a ray earlier, with its integer relative to the reference integer, is the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin N30_2Rec

variable {n m : ℕ} {U : Window} {z : Fin n → ℂ} {p : Seed} {γ₁ γ₂ : Fin n → Ray} {o₁ o₂ : ℤ}

/-- The entries of the requests agree. -/
theorem rep_eq {s₁ s₂ : Schedule n m} (h : Schedule.record U z γ₁ s₁ .all = Schedule.record U z γ₂ s₂ .all)
    (j : Fin m) : rep1 U z γ₁ .all (Request.origin U z γ₁ (List.ofFn s₁)) (s₁ j) =
      rep1 U z γ₂ .all (Request.origin U z γ₂ (List.ofFn s₂)) (s₂ j) := by
  rw [record_eq, record_eq] at h
  exact congrFun (List.ofFn_injective h) j

theorem label_eq {r₁ r₂ : Request n} (h : rep1 U z γ₁ .all o₁ r₁ = rep1 U z γ₂ .all o₂ r₂) :
    r₁.label = r₂.label := congrArg Prod.fst h

theorem atCut_eq {r₁ r₂ : Request n} (h : rep1 U z γ₁ .all o₁ r₁ = rep1 U z γ₂ .all o₂ r₂) :
    r₁.atCut = r₂.atCut := congrArg (fun e => e.2.1) h

/-- The geometric entry from the full one. -/
theorem geo_eq {r₁ r₂ : Request n} (hN₁ : ∀ i, Rg p (around U (z i)) (γ₁ i))
    (hN₂ : ∀ i, Rg p (around U (z i)) (γ₂ i)) (h : rep1 U z γ₁ .all o₁ r₁ = rep1 U z γ₂ .all o₂ r₂) (k₁ k₂ : ℤ) :
    rep1 U z γ₁ .geometric k₁ r₁ = rep1 U z γ₂ .geometric k₂ r₂ := by
  have h1 := geo_rep1 hN₁ o₁ r₁ .geometric
  have h2 := geo_rep1 hN₂ o₂ r₂ .geometric
  have h3 : rep1 U z γ₁ .geometric k₁ r₁ = rep1 U z γ₁ .geometric o₁ r₁ := rfl
  have h4 : rep1 U z γ₂ .geometric k₂ r₂ = rep1 U z γ₂ .geometric o₂ r₂ := rfl
  rw [h3, h4, h1, h2, h]
  rfl

/-- The observed sets of the two requests agree. -/
theorem seen_eq {r₁ r₂ : Request n} (hN₁ : ∀ i, Rg p (around U (z i)) (γ₁ i))
    (hN₂ : ∀ i, Rg p (around U (z i)) (γ₂ i)) (hv₁ : r₁.atCut.valid (around U (z r₁.label)) (γ₁ r₁.label))
    (hv₂ : r₂.atCut.valid (around U (z r₂.label)) (γ₂ r₂.label))
    (h : rep1 U z γ₁ .all o₁ r₁ = rep1 U z γ₂ .all o₂ r₂) :
    closure (r₁.seen U z γ₁) = closure (r₂.seen U z γ₂) := by
  have e₁ := closure_readSet' (U := U) (z := z) (s := fun _ : Fin 1 => r₁) .geometric (fun _ => hv₁) hN₁
  have e₂ := closure_readSet' (U := U) (z := z) (s := fun _ : Fin 1 => r₂) .geometric (fun _ => hv₂) hN₂
  rw [iUnion_const] at e₁ e₂
  rw [← e₁, ← e₂]
  have h1 : Schedule.record U z γ₁ (fun _ : Fin 1 => r₁) .geometric =
      Schedule.record U z γ₂ (fun _ : Fin 1 => r₂) .geometric := by
    rw [record_eq, record_eq]
    exact congrArg _ (funext fun _ => geo_eq hN₁ hN₂ h _ _)
  rw [h1]

/-- The entries of an earlier cut agree. -/
theorem cut_eq {r₁ r₂ : Request n} {t q : ℝ} (hqt : q ≤ t) (hc : r₁.atCut = .cut t)
    (h : rep1 U z γ₁ .all o₁ r₁ = rep1 U z γ₂ .all o₂ r₂) (b : Bool) :
    rep1 U z γ₁ .all o₁ ⟨r₁.label, .cut q, b⟩ = rep1 U z γ₂ .all o₂ ⟨r₂.label, .cut q, b⟩ := by
  have hc₂ : r₂.atCut = .cut t := (atCut_eq h).symm.trans hc
  have h1 : Ray.addIndex ((RayCut.cut t).sample (γ₁ r₁.label)) (-o₁) =
      Ray.addIndex ((RayCut.cut t).sample (γ₂ r₂.label)) (-o₂) := by
    have := congrArg (fun e => e.2.2.2) h
    simpa [rep1, hc, hc₂, Request.shows] using this
  have key : ∀ (g : Ray) (o : ℤ), Ray.addIndex ((RayCut.cut q).sample g) o =
      (RayCut.cut q).sample (Ray.addIndex ((RayCut.cut t).sample g) o) := by
    intro g o
    funext k
    have e : ∀ x, min t (min q x) = min q x := fun x => min_eq_right ((min_le_left _ _).trans hqt)
    simp only [Ray.addIndex, RayCut.sample, PlaneRay.addIndex, PlaneRay.absolute, Function.comp_def, e]
  have h2 := key (γ₁ r₁.label) (-o₁)
  rw [h1, ← key] at h2
  simp only [rep1, Request.shows, ite_true, reduceCtorEq, ite_false, Prod.mk.injEq, true_and]
  exact ⟨label_eq h, h2⟩

/-- **The record and the relative integer of an earlier cut.** -/
theorem one_eq {i : Fin n} {W : Window} {k : ℕ} {q t : ℝ} {r₁ r₂ : Request n}
    (hN₁ : ∀ i, Rg p (around U (z i)) (γ₁ i)) (hN₂ : ∀ i, Rg p (around U (z i)) (γ₂ i)) (hi : r₁.label = i)
    (hqt : q ≤ t) (hc : r₁.atCut = .cut t) (h : rep1 U z γ₁ .all o₁ r₁ = rep1 U z γ₂ .all o₂ r₂)
    (hq₁ : q ≤ (γ₁ i k).exitTime W) (hq₂ : q ≤ (γ₂ i k).exitTime W) :
    Schedule.record U z γ₁ (oneCut i (some q) W k γ₁) .geometric =
        Schedule.record U z γ₂ (oneCut i (some q) W k γ₂) .geometric ∧
      (oneCut i (some q) W k γ₁ 0).index U z γ₁ - o₁ = (oneCut i (some q) W k γ₂ 0).index U z γ₂ - o₂ := by
  subst hi
  have h1 := cut_eq hqt hc h true
  have e₁ : oneCut r₁.label (some q) W k γ₁ = fun _ => ⟨r₁.label, .cut q, true⟩ := by
    funext _; simp only [oneCut, stp, min_eq_left hq₁]
  have e₂ : oneCut r₁.label (some q) W k γ₂ = fun _ => ⟨r₂.label, .cut q, true⟩ := by
    funext _; simp only [oneCut, stp, min_eq_left hq₂]; rw [label_eq h]
  rw [e₁, e₂]
  refine ⟨?_, ?_⟩
  · rw [record_eq, record_eq]
    exact congrArg _ (funext fun _ => geo_eq hN₁ hN₂ h1 _ _)
  · rw [← ixE_rep1 hN₁ o₁ _ (by simp), ← ixE_rep1 hN₂ o₂ _ (by simp), h1]

end IGBlueprint.Lib.N30_2Fin
