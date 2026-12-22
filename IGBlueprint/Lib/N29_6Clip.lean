import IGBlueprint.Lib.N29_6Defs
import IGBlueprint.Lib.N22_1RayLift
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N1_2Mark

/-!
The clipping piece of node 29.6: up to its exit time the exit ray of an absolute lift has the same
path, traces, gap and banks as the original ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N29_6
open N22_1

/-- Banks and freshness at time `t` depend only on the ray up to time `t`, and not on the choice
of the driver lift. -/
theorem banksAt_congr {a b : PlaneRay} {t : ℝ} (hη : ∀ s ≤ t, b.η s = a.η s)
    (hX : b.X t = a.X t) (hw : b.w t = a.w t) (hf : b.freshTip t)
    (hall : a.freshTip t → a.banksAt t) : b.banksAt t := by
  have himg : ∀ r ≤ t, b.η '' Iio r = a.η '' Iio r := fun r hr =>
    image_congr fun s hs => hη s (le_trans (le_of_lt hs) hr)
  have htr : b.trace t = a.trace t := by
    unfold PlaneRay.trace
    rw [image_congr fun s (hs : s ∈ Iic t) => hη s hs]
  have hfa : a.freshTip t := by
    unfold PlaneRay.freshTip at hf ⊢
    rwa [hη t le_rfl, himg t le_rfl] at hf
  obtain ⟨hgap, hbank⟩ := hall hfa
  have hR : {v | v < t ∧ ∃ u < v, b.η u = b.η v} = {v | v < t ∧ ∃ u < v, a.η u = a.η v} := by
    ext v
    refine and_congr_right fun hv => exists_congr fun u => and_congr_right fun hu => ?_
    rw [hη u (hu.trans hv).le, hη v hv.le]
  have hinv : b.inv t = a.inv t := by
    unfold PlaneRay.inv
    rw [htr]
  have hv : b.v t = a.v t := by
    unfold PlaneRay.v
    rw [hX, hw]
  have hbank' : ∀ s, b.outerArc t s = a.outerArc t s := fun s => by
    unfold PlaneRay.outerArc
    rw [hinv, hv, hX]
  have hpre : b.prefixTo t = a.prefixTo t := by
    refine N1_2.ofFun_congr fun u hu => ?_
    split
    · rfl
    · exact congrArg pt (hη _ (by
        have := Real.log_nonpos hu.1 hu.2
        linarith))
  have hpor : ∀ u ≤ t, b.portion u t = a.portion u t := by
    intro u hu
    refine N1_2.ofFun_congr fun x hx => congrArg pt (hη _ ?_)
    nlinarith [hx.2]
  unfold PlaneRay.banksAt
  refine ⟨hX ▸ hgap, ?_⟩
  change ({v | v < t ∧ ∃ u < v, b.η u = b.η v} = ∅ ∧ _) ∨ _
  rw [hR]
  rcases hbank with ⟨he, harc⟩ | ⟨v, u, s, hv1, hu1, hinvv, h1, h2⟩
  · exact Or.inl ⟨he, fun s => by rw [hbank', hpre]; exact harc s⟩
  have hvt : v < t := hv1.1.1
  have huv : u < v := hu1.1.1
  have hutv : u < t := huv.trans hvt
  have hset : {r | r < v ∧ b.η r = b.η v} = {r | r < v ∧ a.η r = a.η v} := by
    ext r
    refine and_congr_right fun hr => ?_
    rw [hη r (hr.trans hvt).le, hη v hvt.le]
  refine Or.inr ⟨v, u, s, hv1, hset ▸ hu1, ?_, ?_, ?_⟩
  · rw [hinv, hv, hη u hutv.le]
    exact hinvv
  · rw [hbank', hpor u hutv.le]
    exact h1
  · rw [hbank', hpor v hvt.le]
    exact h2

theorem clip {e : PlaneRay} (hg : e.generated) (hall : ∀ t, e.freshTip t → e.banksAt t)
    {V U : Window} (hv : exitWindow V U) (i : ℤ) :
    let b := (liftRay e i).exitRay V
    ∀ t ≤ b.exitTime V, b.freshTip t → b.banksAt t := by
  intro b t ht hf
  have hc := (N20_0.continuous_of_generated hg).2
  have hhit := generated_has_exit hg hv.1 (hv.2.2.1.isBounded.subset subset_closure)
  have htime : b.exitTime V = e.exitTime V :=
    (exitRay_stopped_of_hit (e := liftRay e i) hv.1 hc (hg 0).1 hhit).1
  rw [htime] at ht
  have hmin : ∀ s ≤ t, min ((liftRay e i).exitTime V) s = s := fun s hs =>
    min_eq_right (hs.trans ht)
  refine banksAt_congr (a := e) (fun s hs => ?_) ?_ ?_ hf (hall t)
  · exact congrArg e.η (hmin s hs)
  · exact congrArg e.X (hmin t le_rfl)
  · have hbU : b.U t = (liftRay e i).U t := congrArg (liftRay e i).U (hmin t le_rfl)
    unfold PlaneRay.w
    rw [hbU, liftRay_frac]

end IGBlueprint.Lib.N29_6
