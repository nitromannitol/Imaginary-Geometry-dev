import IGBlueprint.Lib.N40_4FinPre
import IGBlueprint.Lib.N40_4FinQNic

/-!
# Node 40.4: the entry history is known from the past of the ray after the entry

`marks_det`: two runs with the same rays up to the time `q` have the same words up to `q`. `gap_known`: if the entry comes before the time
`q`, and at most `N` changes come before the entry, then the ray of the first `N` changes up to `q` determines the entry history.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.HeldRay (change)
open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N42_4Fin (snc snc_valid snc_cases plan_ind stg Crs before_some)

variable {p : Seed} {u : StrictPlan} {h h' : PlaneField} {P : PlaneStop} {θ : ℝ} {q : ℝ} {K : ℝ} {d d' : Walls} {l : Lens}

/-- The words of the runs of all first parts of the plan. -/
structure Mf (u : StrictPlan) (p : Seed) (h : PlaneField) : Prop where
  mks : ∀ n, (run (cut u n) p h).stages ≠ [] → ∀ a, (∀ i ∈ (run (cut u n) p h).stages, i.2 ≤ a) →
    Mks (run (cut u n) p h).e a (run (cut u n) p h).marks
  trn : ∀ n T θ, u.changes[n]? = some (T, θ) → (run (cut u n) p h).done = false → ∀ s,
    T (run (cut u n) p h).stages (run (cut u n) p h).e = some s → (run (snc (cut u n) T θ) p h).marks s =
      ((run (cut u n) p h).marks s).turn ((θ - (run (cut u n) p h).angle) * p.σ / lam p.q)

theorem mf_ae (hp : p.sector K) (hu : u.valid) : ∀ᵐ x ∂wpField p.r, Mf u p (sectorField p x) := by
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ n, _ := ae_all_iff.2 fun n => run_mks hp (cut_valid hu n)
  have h2 : ∀ᵐ x ∂wpField p.r, ∀ n T θ, u.changes[n]? = some (T, θ) → (run (cut u n) p (sectorField p x)).done = false → ∀ s,
      T (run (cut u n) p (sectorField p x)).stages (run (cut u n) p (sectorField p x)).e = some s →
        (run (snc (cut u n) T θ) p (sectorField p x)).marks s = ((run (cut u n) p (sectorField p x)).marks s).turn
          ((θ - (run (cut u n) p (sectorField p x)).angle) * p.σ / lam p.q) := by
    refine ae_all_iff.2 fun n => ?_
    rcases hc : u.changes[n]? with _ | ⟨T₀, θ₀⟩
    · exact ae_of_all _ fun x T θ h => absurd h (by simp)
    · have hv : (snc (cut u n) T₀ θ₀).valid := cut_succ hc ▸ cut_valid hu (n + 1)
      filter_upwards [run_trn hp hv] with x hx T θ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact hx
  filter_upwards [h1, h2] with x a1 a2
  exact ⟨a1, a2⟩

theorem Mf.cut (H : Mf u p h) (N : ℕ) : Mf (cut u N) p h := by
  refine ⟨fun n => by rw [cut_cut]; exact H.mks _, fun n T θ hn => ?_⟩
  have h1 : n < N ∧ u.changes[n]? = some (T, θ) := by
    unfold N40_4Fin.cut at hn; simp only [List.getElem?_take] at hn
    split_ifs at hn with h
    exact ⟨h, hn⟩
  rw [cut_cut, min_eq_left h1.1.le]
  exact H.trn n T θ h1.2

theorem Mf.prev (H : Mf (snc u P θ) p h) : Mf u p h := by
  have := H.cut u.changes.length
  rwa [cut_snc_le le_rfl, cut_full _ le_rfl] at this

theorem agr_le {e e' : PlaneRay} (hg : e ∈ Good) (hg' : e' ∈ Good) {t : ℝ} (H : ∀ r < t, Agr e e' r) : Agr e e' t := by
  have key : ∀ {β : Type} [TopologicalSpace β] [T2Space β] {f g : ℝ → β}, Continuous f → Continuous g → (∀ x < t, f x = g x) →
      ∀ x ≤ t, f x = g x := fun {β} _ _ {f g} hf hg h x hx => by
    have h1 : EqOn f g (closure (Iio t)) := (show EqOn f g (Iio t) from fun x hx => h x hx).closure hf hg
    rw [closure_Iio] at h1
    exact h1 hx
  exact fun x hx => ⟨key hg.1 hg'.1 (fun y hy => (H y hy y le_rfl).1) x hx, key hg.2.2 hg'.2.2 (fun y hy => (H y hy y le_rfl).2.1) x hx,
    key hg.2.1 hg'.2.1 (fun y hy => (H y hy y le_rfl).2.2) x hx⟩

/-- **The words up to a time are known from the ray.** -/
theorem marks_det (u : StrictPlan) : u.valid → (∀ n, (run (cut u n) p h).e ∈ Good) → (∀ n, (run (cut u n) p h').e ∈ Good) →
    Mf u p h → Mf u p h' → ∀ T : ℝ, Agr (run u p h).e (run u p h').e T → ∀ r ≤ T, (run u p h).marks r = (run u p h').marks r := by
  refine plan_ind (P := fun u => u.valid → (∀ n, (run (cut u n) p h).e ∈ Good) → (∀ n, (run (cut u n) p h').e ∈ Good) →
    Mf u p h → Mf u p h' → ∀ T : ℝ, Agr (run u p h).e (run u p h').e T → ∀ r ≤ T, (run u p h).marks r = (run u p h').marks r) ?_ ?_ u
  · intro θ _ _ _ _ _ T hT r hr
    obtain ⟨h1, h2, -⟩ := hT r hr
    show PlaneRay.lifted (run ⟨θ, []⟩ p h).e p.ρ r = PlaneRay.lifted (run ⟨θ, []⟩ p h').e p.ρ r
    unfold PlaneRay.lifted PlaneRay.V; rw [h1, h2]
  intro u P θ ih hv hG hG' M M' T hT
  obtain ⟨hu, hP, -⟩ := snc_valid.1 hv
  have ih' := ih hu (snc_goods hG).1 (snc_goods hG').1 M.prev M'.prev
  have hpre := pre_det u hu (snc_goods hG).1 (snc_goods hG').1
  have hpast : ∀ t ≤ T, (run (snc u P θ) p h).e.past t = (run (snc u P θ) p h').e.past t := fun t ht => hT.past ht
  have key : ∀ t ≤ T, (run u p h).done = false → (run u p h').done = false → P (run u p h).stages (run u p h).e = some t →
      P (run u p h').stages (run u p h').e = some t → ∀ r ≤ T, (run (snc u P θ) p h).marks r = (run (snc u P θ) p h').marks r := by
    intro t ht a1 b1 a2 b2 r hr
    have a3 : run (snc u P θ) p h = change (run u p h) p h t θ := by
      rw [N42_4Fin.run_snc]; exact N40_3Fin.step_some a1 a2
    have b3 : run (snc u P θ) p h' = change (run u p h') p h' t θ := by
      rw [N42_4Fin.run_snc]; exact N40_3Fin.step_some b1 b2
    have hag : Agr (run u p h).e (run u p h').e t := agr_le (snc_goods hG).2.1 (snc_goods hG').2.1 fun r hr' => by
      have h1 := hT.mono (hr'.le.trans ht)
      rw [a3, b3] at h1
      exact (agr_change hr').symm.trans (h1.trans (agr_change hr'))
    have hm := ih' t hag
    have hst := (snc_det hv hG hG' hpre hpast ht a1 a2).2.2
    have hang : (run u p h).angle = (run u p h').angle := by
      rw [((stg (p := p) (h := h) u hu).live a1).2, ((stg (p := p) (h := h') u hu).live b1).2]
    have hl : (snc u P θ).changes[u.changes.length]? = some (P, θ) := List.getElem?_concat_length
    have hcu : cut (snc u P θ) u.changes.length = u := by rw [cut_snc_le le_rfl, cut_full _ le_rfl]
    have hcf : cut (snc u P θ) (snc u P θ).changes.length = snc u P θ := cut_full _ le_rfl
    have e1 := M.trn _ P θ hl
    have e2 := M'.trn _ P θ hl
    rw [hcu] at e1 e2
    have e3 : (run (snc u P θ) p h).marks t = (run (snc u P θ) p h').marks t := by
      rw [e1 a1 t a2, e2 b1 t b2, hm t le_rfl, hang]
    rcases lt_or_ge r t with h1 | h1
    · rw [a3, b3]
      show (if r < t then _ else _) = (if r < t then _ else _)
      rw [ite_eq_left h1, ite_eq_left h1]; exact hm r h1.le
    · have m1 := M.mks (snc u P θ).changes.length
      have m2 := M'.mks (snc u P θ).changes.length
      rw [hcf] at m1 m2
      have s1 : (run (snc u P θ) p h).stages = (run u p h).stages ++ [((run u p h).angle, t)] := by rw [a3]; rfl
      have s2 : (run (snc u P θ) p h').stages = (run u p h).stages ++ [((run u p h).angle, t)] := by rw [b3, hst, hang]; rfl
      have hle : ∀ i ∈ (run u p h).stages ++ [((run u p h).angle, t)], i.2 ≤ t := fun i hi => by
        rcases List.mem_append.1 hi with h2 | h2
        · exact (hP.2.1 _ _ _ a2 i h2).le
        · rw [List.mem_singleton.1 h2]
      exact mks_det (m1 (by rw [s1]; simp) t (by rw [s1]; exact hle)) (m2 (by rw [s2]; simp) t (by rw [s2]; exact hle))
        (fun r hr => (hT r hr).1) e3 h1 hr
  rcases snc_low (p := p) (h := h) (u := u) (θ := θ) hP T with ⟨t, ht, a1, a2, -⟩ | ⟨a1, -, a3⟩
  · obtain ⟨b1, b2, -⟩ := snc_det hv hG hG' hpre hpast ht a1 a2
    exact key t ht a1 b1 a2 b2
  rcases snc_low (p := p) (h := h') (u := u) (θ := θ) hP T with ⟨t, ht, b1, b2, -⟩ | ⟨b1, -, b3⟩
  · obtain ⟨c1, c2, -⟩ := snc_det hv hG' hG (fun T h => (hpre T fun t ht => (h t ht).symm).symm) (fun t ht => (hpast t ht).symm) ht b1 b2
    exact key t ht c1 b1 c2 b2
  intro r hr
  rw [a3 r hr, b3 r hr]
  exact ih' T (a1.symm.trans (hT.trans b1)) r hr

/-- **The observed data at a time are known from the ray.** -/
theorem obs_det (hu : u.valid) (hG : ∀ n, (run (cut u n) p h).e ∈ Good) (hG' : ∀ n, (run (cut u n) p h').e ∈ Good) (M : Mf u p h) (M' : Mf u p h')
    (hT : Agr (run u p h).e (run u p h').e q) {s : ℝ} (hs : s ≤ q) :
    (run u p h).e.index s = (run u p h').e.index s ∧ (run u p h).observedTo s = (run u p h').observedTo s := by
  have hU := (hT s hs).1
  have hi : (run u p h).e.index s = (run u p h').e.index s := by unfold PlaneRay.index; rw [hU]
  refine ⟨hi, ?_⟩
  have hn : (run u p h).e.noLift s = (run u p h').e.noLift s := by
    unfold PlaneRay.noLift
    have h1 : ∀ r, (run u p h).e.U (min r s) = (run u p h').e.U (min r s) := fun r => (hT _ ((min_le_right _ _).trans hs)).1
    have h2 : (run u p h).e.X ∘ min s = (run u p h').e.X ∘ min s := funext fun r => (hT _ ((min_le_left _ _).trans hs)).2.1
    have h3 : (run u p h).e.η ∘ min s = (run u p h').e.η ∘ min s := funext fun r => (hT _ ((min_le_left _ _).trans hs)).2.2
    simp only [h1, h2, h3, hU]
  have hst := pre_det u hu hG hG' q (fun t ht => hT.past ht) s hs
  have hm := marks_det u hu hG hG' M M' q hT
  unfold HeldRay.observedTo
  simp only [hi, hn, hst]
  have h1 : ∀ t, (run u p h).marks (min t s) = (run u p h').marks (min t s) := fun t => hm _ ((min_le_right _ _).trans hs)
  simp only [h1]

end IGBlueprint.Lib.N40_4Fin
