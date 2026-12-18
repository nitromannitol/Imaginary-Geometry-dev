import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.SphereRiemann
import Mathlib.Topology.Order.ProjIcc

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- Every continuous compact interval image in a Hausdorff space is
locally connected, by the coinducing map onto the actual image. -/
theorem locallyConnected_range_interval {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {f : unitInterval → Y} (hf : Continuous f) : LocallyConnectedSpace (range f) := by
  letI : LocallyConnectedSpace ℝ := locallyConnectedSpace_iff_connected_subsets.2 fun x U hU => by
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ball x ε,ball_mem_nhds x hε,(convex_ball x ε).isPreconnected,hb⟩
  letI : LocallyConnectedSpace unitInterval :=
    (isQuotientMap_projIcc (h := zero_le_one (α := ℝ))).isCoinducing.locallyConnectedSpace
  let F : unitInterval → range f := fun x => ⟨f x,mem_range_self _⟩
  have hF : Continuous F := hf.subtype_mk _
  have hsurj : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  exact (IsQuotientMap.of_surjective_continuous hsurj hF).isCoinducing.locallyConnectedSpace

/-- The raw compact parametrization of a generated prefix in the
actual capacity times, including the seed at zero. -/
theorem prefix_raw_values {e : PlaneRay} (hg : e.generated) (T : ℝ) :
    ∃ p : RawCurve, e.prefixTo T = Curve.ofRaw p ∧
      ∀ u : unitInterval, p u = pt (N24_5Ray.arcFun e T u) := by
  let f := fun τ : ℝ => pt (N24_5Ray.arcFun e T τ)
  have hf : ContinuousOn f unitInterval := OnePoint.continuous_coe.continuousOn.comp
    (N24_5Ray.continuousOn_arcFun hg T) (fun _ _ => mem_univ _)
  let p := N1_1.rawOf hf
  have hp : e.prefixTo T = Curve.ofRaw p := by
    unfold PlaneRay.prefixTo
    have he : (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) = f := by
      funext t
      dsimp only [f,N24_5Ray.arcFun]
      split_ifs <;> rfl
    rw [he]
    exact N1_1.ofFun_eq_rawOf hf
  exact ⟨p,hp,fun _ => rfl⟩

/-- The continuous compact parametrization of every generated prefix
has exactly the prescribed physical trace, without any simplicity
assumption. -/
theorem prefix_trace_raw {e : PlaneRay} (hg : e.generated) (T : ℝ) :
    ∃ f : RawCurve, e.prefixTo T = Curve.ofRaw f ∧ range f = pt '' e.trace T := by
  obtain ⟨p,hp,hval⟩ := prefix_raw_values hg T
  refine ⟨p,hp,?_⟩
  rw [← N24_5Ray.image_arcFun e T]
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨N24_5Ray.arcFun e T u,⟨u,u.2,rfl⟩,(hval u).symm⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨⟨u,hu⟩,hval ⟨u,hu⟩⟩

theorem prefix_trace_eq {e : PlaneRay} (hg : e.generated) (T : ℝ) :
    (e.prefixTo T).trace = pt '' e.trace T := by
  obtain ⟨p,hp,hr⟩ := prefix_trace_raw hg T
  rw [hp,N4_7Dim.trace_ofRaw,hr]

/-- Every generated nonseed prefix is a nontrivial compact locally
connected continuum in the sphere. -/
theorem prefix_continuum {e : PlaneRay} (hg : e.generated) (T : ℝ)
    (hn : e.η T ≠ 0) :
    IsCompact (pt '' e.trace T) ∧ IsConnected (pt '' e.trace T) ∧
      (pt '' e.trace T).Nontrivial ∧ LocallyConnectedSpace (pt '' e.trace T) := by
  obtain ⟨f,hf,hr⟩ := prefix_trace_raw hg T
  rw [← hr]
  refine ⟨isCompact_range f.continuous,isConnected_range f.continuous,?_,
    locallyConnected_range_interval f.continuous⟩
  rw [hr]
  exact ⟨pt 0,mem_image_of_mem pt (mem_insert _ _),pt (e.η T),
    mem_image_of_mem pt (mem_insert_of_mem _ ⟨T,mem_Iic.2 le_rfl,rfl⟩),
    fun he => hn (OnePoint.coe_injective he).symm⟩

/-- Every complementary component of a generated nonseed prefix admits
an actual extended disk uniformization. -/
theorem exists_prefix_chart {e : PlaneRay} (hg : e.generated) (T : ℝ)
    (hn : e.η T ≠ 0) {V : Region} (hV : IsComp (pt '' e.trace T)ᶜ V) :
    ∃ f, Extended f disc V := by
  obtain ⟨hC,hconn,hnt,hLC⟩ := prefix_continuum hg T hn
  exact SphereRiemann.exists_extended hC hconn hnt hLC hV

end IGBlueprint.Lib.N23_1
