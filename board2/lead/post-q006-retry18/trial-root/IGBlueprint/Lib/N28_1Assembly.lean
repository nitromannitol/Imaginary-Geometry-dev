import IGBlueprint.Lib.N28_1IntervalRule
import IGBlueprint.Lib.N28_1CleanSchedule
import IGBlueprint.Lib.N28_1StationaryEarly
import IGBlueprint.Lib.N28_1ShiftClean
import IGBlueprint.Lib.N28_1CoverCap

/-! The exact root of 28.1: clean closures arbitrarily early, the
actual successor rule at every finite closing stop, and the known
collision event in every later completed past. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1Assembly
open N28_1NextPhysical N28_1IntervalRule N28_1CleanSchedule N28_1StationaryEarly
open N28_1ShiftClean N28_1CoverCap N28_1StopKnown

def CleanAt (a : PlaneRay) (t : ℝ) : Prop :=
  ∃ s u,s<u ∧ ClosesAt a u t ∧ Disjoint (a.η '' Icc u t) (a.trace s) ∧
    InjOn a.η (Icc s u) ∧ Disjoint (a.η '' Ioo u t) (a.trace u)

def CoversAt (a : PlaneRay) (s : ℝ) : Prop :=
  ∀ T>s,∃ (n : ℕ) (c : ℕ→ℝ),c 0=s ∧ c n≤T ∧
    (∀ i<n,NextAt a (c i) (c (i+1))) ∧ (∀ i≤n,RuleAt a (c i)) ∧ InjOn a.η (Icc (c n) T)

theorem clean_shift {a : PlaneRay} {d t : ℝ} (h : CleanAt (a.viewedAt d) t) : CleanAt a (t+d) := by
  obtain ⟨s,u,hsu,⟨hut,he,hI,hzero,hencl,hdom⟩,hD,hStem,hD'⟩ := h
  obtain ⟨hsu',hut',he',hI',hzero',hencl',hdom',hD₁,hStem',hD₂⟩ :=
    clean_geometry_of_viewedAt (a:=a) (d:=d) (s:=s) (u:=u) (t:=t) hsu hut he hI hzero hencl hdom hD hStem hD'
  exact ⟨s+d,u+d,hsu',⟨hut',he',hI',hzero',hencl',hdom'⟩,hD₁,hStem',hD₂⟩

theorem n28_1_strict (p : Seed) (hp : p.good) (hk : p.q<4) (hc : p.ρ<avoid p.q) :
    (∃ Z : ℕ→PlaneRay→ℝ,(∀ n,RecordStop p.rayLaw PlaneRay.past (Z n)) ∧
      ∀ᵐ a∂p.rayLaw,(∀ n,CleanAt a (Z n a)) ∧ Tendsto (fun n=>Z n a) atTop atBot) ∧
    ∀ τ,RecordStop p.rayLaw PlaneRay.past τ→
      (∀ᵐ a∂p.rayLaw,(∃ u,ClosesAt a u (τ a))→CoversAt a (τ a)) ∧
      ∀ t,Known p.rayLaw (observed (fun a : PlaneRay=>a.past t))
        {a | τ a≤t ∧ ¬InjOn a.η (Icc (τ a) t)} := by
  have hτ0 : RecordStop p.rayLaw PlaneRay.past (fun _=>0) :=
    ⟨aemeasurable_const,fun t=>⟨{a | 0≤t},MeasurableSet.const _,ae_of_all _ fun _=>Iff.rfl⟩⟩
  obtain ⟨Z,hZ,hClean⟩ := exists_clean_record hp hk hc (fun _=>0) hτ0
  have hGood : ∀ᵐ a∂p.rayLaw,CleanAt a (Z a) := by
    filter_upwards [hClean] with a ⟨s,u,hsu,hut,he,hI,hzero,hencl,hdom,hD,hStem,hD'⟩
    exact ⟨s,u,hsu,⟨hut,he,hI,hzero,hencl,hdom⟩,hD,hStem,hD'⟩
  refine ⟨early_of_stationary_stop hp CleanAt (fun a d t=>clean_shift (a:=a) (d:=d) (t:=t)) Z hZ hGood,?_⟩
  intro τ hτ
  have hLocal : ∀ σ,RecordStop p.rayLaw PlaneRay.past σ→
      ∀ᵐ a∂p.rayLaw,(∃ u,ClosesAt a u (σ a))→RuleAt a (σ a) ∧
        ((∃ t,∃ u∈Ico (σ a) t,a.η u=a.η t)→∃ t,NextAt a (σ a) t) := by
    intro σ hσ
    filter_upwards [ae_interval_rule hp hk hσ] with a ha hC
    exact ⟨ha hC,(ha hC).2.2⟩
  have hRead : ∀ a s t,NextAt a s t→InjOn a.η (Ico s t) ∧
      (∃ u∈Ioo s t,a.η u=a.η t) ∧ (∃ u,ClosesAt a u t) := by
    intro a s t h
    obtain ⟨hI,u,hu,hC⟩ := h
    exact ⟨hI,⟨u,hu,hC.2.1⟩,⟨u,hC⟩⟩
  refine ⟨covers_all_caps hp hk (fun a t=>∃ u,ClosesAt a u t) RuleAt NextAt hLocal hRead τ hτ,?_⟩
  have hP : ∀ᵐ a∂p.rayLaw,a∈N20_0.planeCont := by
    filter_upwards [(N21_3.rayLaw_planeLaw p hp).2.1] with a ha
    exact ⟨⟨N21_3.continuous_of_generated ha.1,N24_5.continuous_η_of_generated ha.1⟩,ha.2.1⟩
  exact fun t=>known_noninjective_since_stop hP hτ t

end IGBlueprint.Lib.N28_1Assembly

#print axioms IGBlueprint.Lib.N28_1Assembly.CleanAt
#print axioms IGBlueprint.Lib.N28_1Assembly.CoversAt
#print axioms IGBlueprint.Lib.N28_1Assembly.clean_shift
#print axioms IGBlueprint.Lib.N28_1Assembly.n28_1_strict
