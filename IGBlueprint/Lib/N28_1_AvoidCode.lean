import IGBlueprint.Lib.N28_1VariableCap
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Q011 A. Countably sampled positive separation from the actual
compact cut trace. Positive-time subintervals exclude the launch,
which belongs to the old trace. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1AvoidCode

open N21_3

def low (s r : ℝ) (n : ℕ) : ℝ := s+(r-s)/((n:ℝ)+1)
def radius (m : ℕ) : ℝ≥0∞ := ((1/((m:ℝ≥0)+1):ℝ≥0):ℝ≥0∞)

theorem radius_pos (m : ℕ) : 0<radius m := by unfold radius;positivity

def avoidCode (η : ℝ→ℂ) (s r : ℝ) : Prop :=
  ∀ n : ℕ,∃ m : ℕ,∀ q : ℚ,
    let z := η (max (low s r n) (min r (q:ℝ)))
    radius m≤edist z 0 ∧ ∀ v : ℚ,radius m≤edist z (η (min s (v:ℝ)))

/-- Positive compact distance from the earlier trace is equivalent to
the countably sampled tests. This uses continuity and the actual
limit at the original seed, including the point zero. -/
theorem avoidCode_iff {a : PlaneRay} {s r : ℝ} (hsr : s<r)
    (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0)) :
    avoidCode a.η s r ↔ Disjoint (a.η '' Ioc s r) (a.trace s) := by
  have hlow (n : ℕ) : low s r n∈Ioc s r := by
    have hp : 0<(r-s)/((n:ℝ)+1) := div_pos (sub_pos.2 hsr) (by positivity)
    have hle : (r-s)/((n:ℝ)+1)≤r-s := div_le_self (sub_nonneg.2 hsr.le) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact ⟨by dsimp [low];linarith,by dsimp [low];linarith⟩
  constructor
  · intro h
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u,hu,rfl⟩ hOld
    obtain ⟨n,hn⟩ := exists_nat_gt ((r-s)/(u-s))
    have hlu : low s r n≤u := by
      have hd := (div_lt_iff₀ (sub_pos.2 hu.1)).1 hn
      have hd' : (r-s)/((n:ℝ)+1)≤u-s := (div_le_iff₀ (by positivity)).2 (by nlinarith)
      dsimp [low];linarith
    obtain ⟨m,hm⟩ := h n
    let z (v : ℝ) := a.η (max (low s r n) (min r v))
    have hz : Continuous z := hc.comp (continuous_const.max (continuous_const.min continuous_id))
    have huZ : z u=a.η u := by simp [z,min_eq_right hu.2,max_eq_right hlu]
    have hAll : ∀ v : ℝ,radius m≤edist (z v) 0 ∧
        ∀ p : ℚ,radius m≤edist (z v) (a.η (min s (p:ℝ))) := by
      let E := {v : ℝ | radius m≤edist (z v) 0 ∧
        ∀ p : ℚ,radius m≤edist (z v) (a.η (min s (p:ℝ)))}
      have hE : IsClosed E := by
        have he : E={v : ℝ | radius m≤edist (z v) 0} ∩
            ⋂ p : ℚ,{v : ℝ | radius m≤edist (z v) (a.η (min s (p:ℝ)))} := by ext v; simp [E]
        rw [he]
        exact (isClosed_le continuous_const (hz.edist continuous_const)).inter
          (isClosed_iInter fun p : ℚ=>isClosed_le continuous_const (hz.edist continuous_const))
      have hQ : range (fun q : ℚ=>(q:ℝ))⊆E := by rintro _ ⟨q,rfl⟩;exact hm q
      have hcl := closure_minimal hQ hE
      rw [Rat.denseRange_cast.closure_range] at hcl
      exact fun v=>hcl (mem_univ v)
    have hUold : ∀ v : ℝ,radius m≤edist (a.η u) (a.η (min s v)) := by
      let E := {v : ℝ | radius m≤edist (a.η u) (a.η (min s v))}
      have hE : IsClosed E := isClosed_le continuous_const
        (continuous_const.edist (hc.comp (continuous_const.min continuous_id)))
      have hQ : range (fun q : ℚ=>(q:ℝ))⊆E := by
        rintro _ ⟨q,rfl⟩
        have hh := (hAll u).2 q
        rwa [huZ] at hh
      have hcl := closure_minimal hQ hE
      rw [Rat.denseRange_cast.closure_range] at hcl
      exact fun v=>hcl (mem_univ v)
    rcases hOld with hzero|⟨v,hv,heq⟩
    · have hh := (hAll u).1
      rw [huZ,hzero,edist_self] at hh
      exact (radius_pos m).not_ge hh
    · have hh := hUold v
      rw [min_eq_right hv,heq,edist_self] at hh
      exact (radius_pos m).not_ge hh
  · intro h n
    let K := a.η '' Icc (low s r n) r
    have hK : IsCompact K := isCompact_Icc.image hc
    have hKsub : K⊆a.η '' Ioc s r := image_mono fun u hu=>⟨(hlow n).1.trans_le hu.1,hu.2⟩
    obtain ⟨δ,hδ,hsep⟩ := Metric.exists_pos_forall_lt_edist hK
      (isClosed_trace a s h0 hc.continuousOn) (h.mono_left hKsub)
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show (0:ℝ)<δ by exact_mod_cast hδ)
    have hm' : radius m≤(δ:ℝ≥0∞) := by
      unfold radius
      exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by simpa using hm.le))
    refine ⟨m,fun q=>?_⟩
    let v := max (low s r n) (min r (q:ℝ))
    have hv : v∈Icc (low s r n) r := ⟨le_max_left _ _,max_le (hlow n).2 (min_le_left _ _)⟩
    have hz : a.η v∈K := ⟨v,hv,rfl⟩
    exact ⟨hm'.trans (hsep _ hz 0 (mem_insert _ _)).le,fun u=>
      hm'.trans (hsep _ hz (a.η (min s (u:ℝ))) (Or.inr ⟨_,show min s (u:ℝ)∈Iic s from mem_Iic.2 (min_le_left _ _),rfl⟩)).le⟩

end IGBlueprint.Lib.N28_1AvoidCode

#print axioms IGBlueprint.Lib.N28_1AvoidCode.low
#print axioms IGBlueprint.Lib.N28_1AvoidCode.radius
#print axioms IGBlueprint.Lib.N28_1AvoidCode.radius_pos
#print axioms IGBlueprint.Lib.N28_1AvoidCode.avoidCode
#print axioms IGBlueprint.Lib.N28_1AvoidCode.avoidCode_iff
