import IGBlueprint.Lib.N4_1ItoDensity
import IGBlueprint.Lib.N4_1ItoTaylor
import IGBlueprint.Lib.N4_1TransportAC
import IGBlueprint.Lib.N4_1TransportClock
import IGBlueprint.Lib.N4_1TransportNull
import IGBlueprint.Lib.N4_1TransportSlope
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A collection of local open chart regions around the graph
combines into a single open region. All derivative identities
are local and the continuous functions agree on overlaps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

structure RealChartRegion (T : ℝ≥0) (f d h j : ℝ≥0 → ℝ → ℝ) (V : ℝ≥0 × ℝ → ℝ)
    (O : Set (ℝ≥0 × ℝ)) : Prop where
  opened : IsOpen O
  value : ContinuousOn (fun p => f p.1 p.2) O
  velocity : ContinuousOn V O
  first : ContinuousOn (fun p => d p.1 p.2) O
  second : ContinuousOn (fun p => h p.1 p.2) O
  third : ContinuousOn (fun p => j p.1 p.2) O
  spatial : ∀ p∈O, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
    HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2
  temporal : ∀ r : ℝ, 0<r → r<T → ∀ x, (r.toNNReal,x)∈O →
    HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r

theorem exists_open_chart_region {T : ℝ≥0} {X : ℝ≥0 → ℝ}
    {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    (hlocal : ∀ t∈Icc 0 T, ∃ O, (t,X t)∈O ∧ RealChartRegion T f d h j V O) :
    ∃ O, RealChartRegion T f d h j V O ∧ ∀ t∈Icc 0 T, (t,X t)∈O := by
  classical
  let J := Icc (0:ℝ≥0) T
  let A (t : J) := Classical.choose (hlocal t t.2)
  have hA (t : J) := Classical.choose_spec (hlocal t t.2)
  let O := ⋃ t : J, A t
  have ho (t : J) : RealChartRegion T f d h j V (A t) := (hA t).2
  have hopen (t : J) := (ho t).opened
  refine ⟨O,⟨isOpen_iUnion hopen,
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).value),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).velocity),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).first),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).second),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).third),?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨t,ht⟩ := mem_iUnion.1 hp
    exact (ho t).spatial p ht
  · intro r hr hrT x hx
    obtain ⟨t,ht⟩ := mem_iUnion.1 hx
    exact (ho t).temporal r hr hrT x ht
  · intro t ht
    exact mem_iUnion.2 ⟨⟨t,ht⟩,(hA ⟨t,ht⟩).1⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_open_chart_region

/-! A compact neighborhood of the moving driver graph controls all
short time-space cells. A single fixed real interval for the whole
stopped path is unnecessary. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {T : ℝ≥0} {X : ℝ≥0 → ℝ}

theorem exists_compact_chart_tube {O : Set (ℝ≥0 × ℝ)} (hO : IsOpen O)
    (hX : ContinuousOn X (Icc 0 T)) (hgraph : ∀ t ∈ Icc 0 T, (t,X t)∈O) :
    ∃ P : Set (ℝ≥0 × ℝ), IsCompact P ∧ P ⊆ O ∧
      (∀ t ∈ Icc 0 T, (t,X t)∈P) ∧
      ∃ δ > 0, ∀ u v : ℝ≥0, u≤v → v≤T → (v : ℝ)-u≤δ →
        ∀ t ∈ Icc u v, ∀ x ∈ uIcc (X u) (X v), (t,x)∈P := by
  let G := (fun t : ℝ≥0 => (t,X t)) '' Icc 0 T
  have hGc : IsCompact G := isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hX)
  have hGO : G ⊆ O := by rintro _ ⟨t,ht,rfl⟩; exact hgraph t ht
  obtain ⟨a,ha,hac⟩ := hGc.exists_isCompact_cthickening
  obtain ⟨b,hb,hbo⟩ := hGc.exists_cthickening_subset_open hO hGO
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  let P := cthickening r G
  have hPc : IsCompact P := hac.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) G)
  have hPO : P ⊆ O := (cthickening_mono (min_le_right _ _) G).trans hbo
  have hGP : G ⊆ P := self_subset_cthickening _
  have huX := IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hX
  obtain ⟨d,hd,hdu⟩ := Metric.uniformContinuousOn_iff.1 huX r hr
  refine ⟨P,hPc,hPO,fun t ht => hGP ⟨t,ht,rfl⟩,d/2,half_pos hd,?_⟩
  intro u v huv hvT hsmall t ht x hx
  have hu : u∈Icc 0 T := ⟨bot_le,huv.trans hvT⟩
  have hv : v∈Icc 0 T := ⟨bot_le,hvT⟩
  have htT : t∈Icc 0 T := ⟨bot_le,ht.2.trans hvT⟩
  have h1 : dist u t < d := by
    rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1))]
    exact ((sub_le_sub_right (NNReal.coe_le_coe.2 ht.2) _).trans hsmall).trans_lt (half_lt_self hd)
  have h2 : dist v t < d := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.2))]
    exact ((sub_le_sub_left (NNReal.coe_le_coe.2 ht.1) _).trans hsmall).trans_lt (half_lt_self hd)
  have hXu : X u∈Icc (X t-r) (X t+r) := by
    have h := hdu u hu t htT h1
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hXv : X v∈Icc (X t-r) (X t+r) := by
    have h := hdu v hv t htT h2
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hx' := uIcc_subset_Icc hXu hXv hx
  apply mem_cthickening_of_dist_le (t,x) (t,X t) r G ⟨t,htT,rfl⟩
  rw [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
  exact ⟨hr.le,abs_le.2 ⟨by linarith [hx'.1],by linarith [hx'.2]⟩⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_compact_chart_tube

/-! Taylor expansion and the temporal fundamental theorem on an
individual short cell inside the protected space-time region. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem tube_spatial_step {X : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hP : IsCompact P)
    (hj : ContinuousOn (fun p => j p.1 p.2) P)
    (hder : ∀ p ∈ P, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
      HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2) :
    ∃ C ≥ 0, ∀ u v : ℝ≥0, (∀ x ∈ uIcc (X u) (X v), (u,x)∈P) →
      |f u (X v)-f u (X u)-d u (X u)*(X v-X u)-h u (X u)*(X v-X u)^2| ≤
        C*|X v-X u|^3 := by
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn hj
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨2*K,by positivity,fun u v hs => ?_⟩
  exact spatial_remainder (fun z hz => (hder _ (hs z hz)).1)
    (fun z hz => (hder _ (hs z hz)).2.1) (fun z hz => (hder _ (hs z hz)).2.2)
    (fun z hz => (by simpa [Real.norm_eq_abs,K] using (hC _ (hs z hz)).trans (le_max_left C 0))) hK

theorem tube_temporal_step {f : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hf : ContinuousOn (fun p => f p.1 p.2) P)
    (hV : ContinuousOn V P) {u v : ℝ≥0} (huv : u≤v) {x : ℝ}
    (hP : ∀ t ∈ Icc u v, (t,x)∈P)
    (hder : ∀ r ∈ Ioo (u:ℝ) v, HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r) :
    IntervalIntegrable (fun r : ℝ => V (r.toNNReal,x)) volume u v ∧
    f v x-f u x = ∫ r in (u:ℝ)..v, V (r.toNNReal,x) := by
  have hsub : MapsTo (fun r : ℝ => (r.toNNReal,x)) (Icc (u:ℝ) v) P := by
    intro r hr
    apply hP
    have hco : 0 ≤ r := u.coe_nonneg.trans hr.1
    rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal r hco]
    exact hr
  have hfc := hf.comp (continuous_real_toNNReal.prodMk continuous_const).continuousOn hsub
  have hVc := hV.comp (continuous_real_toNNReal.prodMk continuous_const).continuousOn hsub
  have hi := hVc.intervalIntegrable_of_Icc (μ := volume) (NNReal.coe_le_coe.2 huv)
  refine ⟨hi,?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (NNReal.coe_le_coe.2 huv) hfc hder hi
  simpa only [Function.comp_apply,Real.toNNReal_coe] using h.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tube_spatial_step
#print axioms IGBlueprint.Lib.N4_1.tube_temporal_step

/-! Short time-space cells suffice to transport absolute
continuity through a moving chart on a compact path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 600000 in
theorem short_cell_dist_bound {T : ℝ} (hT : 0≤T) {x F : ℝ → ℝ}
    {K B δ : ℝ}
    (hK : 0≤K) (hB : 0≤B) (hδ : 0<δ) (hb : ∀ t∈Icc 0 T, |F t|≤B)
    (hshort : ∀ u v : ℝ, u∈Icc 0 T → v∈Icc 0 T → u≤v → v-u≤δ →
      |F v-F u|≤K*((v-u)+|x v-x u|)) :
    ∀ u v : ℝ, u∈Icc 0 T → v∈Icc 0 T → u≤v →
      dist (F v) (F u) ≤ max (2*K) (2*B/δ)*dist (v,x v) (u,x u) := by
  let L := max (2*K) (2*B/δ)
  have hL : 0≤L := (by positivity : 0≤2*K).trans (le_max_left _ _)
  intro u v hu hv huv
  change dist (F v) (F u) ≤ L*dist (v,x v) (u,x u)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 huv)]
  let m := max (v-u) |x v-x u|
  change |F v-F u|≤L*m
  by_cases h : v-u≤δ
  · have h₁ := hshort u v hu hv huv h
    have h₂ : K*((v-u)+|x v-x u|)≤2*K*m := by
      have ht : v-u≤m := le_max_left _ _
      have hx' : |x v-x u|≤m := le_max_right _ _
      exact (mul_le_mul_of_nonneg_left (add_le_add ht hx') hK).trans_eq (by ring)
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ((abs_nonneg _).trans (le_max_right _ _))))
  · have h₁ : |F v-F u|≤2*B := (abs_sub _ _).trans ((add_le_add (hb v hv) (hb u hu)).trans_eq (two_mul B).symm)
    have h₂ : δ≤m := (le_of_lt (lt_of_not_ge h)).trans (le_max_left _ _)
    have h₃ : 2*B≤L*δ := (div_le_iff₀ hδ).1 (le_max_right _ _)
    exact h₁.trans (h₃.trans (mul_le_mul_of_nonneg_left h₂ hL))

set_option maxHeartbeats 2000000 in
theorem ac_of_short_cell_bound {T : ℝ} (hT : 0≤T) {x F : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 T) {K B δ : ℝ}
    (hK : 0≤K) (hB : 0≤B) (hδ : 0<δ) (hb : ∀ t∈Icc 0 T, |F t|≤B)
    (hshort : ∀ u v : ℝ, u∈Icc 0 T → v∈Icc 0 T → u≤v → v-u≤δ →
      |F v-F u|≤K*((v-u)+|x v-x u|)) :
    AbsolutelyContinuousOnInterval F 0 T := by
  let L := max (2*K) (2*B/δ)
  have hL : 0≤L := (by positivity : 0≤2*K).trans (le_max_left _ _)
  let G : Set (ℝ × ℝ) := (fun t => (t,x t)) '' Icc 0 T
  have hbound := short_cell_dist_bound (x := x) (F := F) hT hK hB hδ hb hshort
  have hl : LipschitzOnWith L.toNNReal (fun p : ℝ × ℝ => F p.1) G := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro p hp q hq
    change p ∈ (fun t => (t,x t)) '' Icc 0 T at hp
    change q ∈ (fun t => (t,x t)) '' Icc 0 T at hq
    rcases hp with ⟨u,hu,rfl⟩
    rcases hq with ⟨v,hv,rfl⟩
    change dist (F u) (F v) ≤ (L.toNNReal:ℝ)*dist (u,x u) (v,x v)
    rw [Real.coe_toNNReal _ hL]
    rcases le_total u v with h|h
    · rw [dist_comm (F u),dist_comm (u,x u)]
      exact hbound u v hu hv h
    · exact hbound v u hv hu h
  have hm : MapsTo (fun t => (t,x t)) (uIcc 0 T) G := by
    rw [uIcc_of_le hT]
    exact fun t ht => ⟨t,ht,rfl⟩
  have hAc := LipschitzOnWith.comp_absolutelyContinuousOnInterval (f := fun p : ℝ × ℝ => F p.1)
    (g := fun t : ℝ => (t,x t)) hl hm (ac_time_path hx)
  exact hAc

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ac_of_short_cell_bound

/-! Transport an absolutely continuous moving real point along the
actual protected chart region. A common compact neighborhood of
its graph yields the uniform short-cell estimates. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 500000 in
theorem chart_curve_ac {T : ℝ≥0} {x : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval x 0 T)
    {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)}
    (hO : RealChartRegion T f d h j V O)
    (hgraph : ∀ t∈Icc 0 T, (t,x t)∈O) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => f t.toNNReal (x t)) 0 T := by
  have hxc : ContinuousOn x (Icc 0 (T:ℝ)) := by
    simpa only [uIcc_of_le T.coe_nonneg] using hx.continuousOn
  have hX : ContinuousOn (fun t : ℝ≥0 => x t) (Icc 0 T) :=
    hxc.comp NNReal.continuous_coe.continuousOn (fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩)
  obtain ⟨P,hP,hPO,hPgraph,δ,hδ,hcell⟩ := exists_compact_chart_tube hO.opened hX hgraph
  have hFc := hO.value.mono hPO
  have hDc := hO.first.mono hPO
  have hVc := hO.velocity.mono hPO
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn hFc
  obtain ⟨D,hD⟩ := hP.exists_bound_of_continuousOn hDc
  obtain ⟨R,hR⟩ := hP.exists_bound_of_continuousOn hVc
  let K := max 0 (max D R)
  have hK : 0≤K := le_max_left _ _
  have hDK : D≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hRK : R≤K := (le_max_right _ _).trans (le_max_right _ _)
  refine ac_of_short_cell_bound (K := K) (B := max B 0) T.coe_nonneg hx hK (le_max_right _ _) hδ ?_ ?_
  · intro t ht
    have ht' : t.toNNReal∈Icc 0 T := ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
    have hp := hPgraph t.toNNReal ht'
    rw [Real.coe_toNNReal _ ht.1] at hp
    exact (by simpa only [Real.norm_eq_abs] using (hB _ hp).trans (le_max_left _ _))
  · intro u v hu hv huv hδ'
    let a := u.toNNReal
    let b := v.toNNReal
    have ha : (a:ℝ)=u := Real.coe_toNNReal _ hu.1
    have hb : (b:ℝ)=v := Real.coe_toNNReal _ hv.1
    have hab : a≤b := Real.toNNReal_le_toNNReal huv
    have hbT : b≤T := Real.toNNReal_le_iff_le_coe.2 hv.2
    have hδ'' : (b:ℝ)-a≤δ := by rwa [ha,hb]
    have hcell' := hcell a b hab hbT hδ''
    have hsp : |f a (x v)-f a (x u)|≤K*|x v-x u| := by
      apply abs_diff_slope (d := d a)
      · intro z hz
        exact (hO.spatial _ (hPO (hcell' a ⟨le_rfl,hab⟩ z (by simpa only [ha,hb] using hz)))).1
      · intro z hz
        exact (by simpa only [Real.norm_eq_abs] using (hD _ (hcell' a ⟨le_rfl,hab⟩ z (by simpa only [ha,hb] using hz))).trans hDK)
    have hcellV (t : ℝ≥0) (ht : t∈Icc a b) : (t,x v)∈P :=
      hcell' t ht _ (by rw [hb];exact right_mem_uIcc)
    obtain ⟨hi,he⟩ := tube_temporal_step hFc hVc hab hcellV (fun r hr => hO.temporal r
      ((NNReal.coe_nonneg a).trans_lt hr.1) (hr.2.trans_le (NNReal.coe_le_coe.2 hbT)) _
      (hPO (hcellV r.toNNReal (by
        rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ ((NNReal.coe_nonneg a).trans hr.1.le)]
        exact ⟨hr.1.le,hr.2.le⟩))))
    have htime : |f b (x v)-f a (x v)|≤K*(v-u) := by
      rw [he,← Real.norm_eq_abs,← hb,← ha,← abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hab))]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hab)] at hr
      have ht : r.toNNReal∈Icc a b := by
        rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ ((NNReal.coe_nonneg a).trans hr.1.le)]
        exact ⟨hr.1.le,hr.2⟩
      rw [hb]
      exact (hR _ (hcellV _ ht)).trans hRK
    have heq : f b (x v)-f a (x u)=(f b (x v)-f a (x v))+(f a (x v)-f a (x u)) := by ring
    rw [← show a=u.toNNReal from rfl,← show b=v.toNNReal from rfl,heq,mul_add]
    exact (abs_add_le _ _).trans (add_le_add htime hsp)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_curve_ac

/-! A moving real mark can be differentiated in a local open
space-time region using the continuous first spatial derivative. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem chart_region_mark_deriv {T : ℝ≥0} {x : ℝ → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)} (hO : RealChartRegion T f d h j V O)
    {t u : ℝ} (ht : t∈Ioo 0 (T:ℝ)) (hx : HasDerivAt x u t)
    (hgraph : (t.toNNReal,x t)∈O) :
    HasDerivAt (fun r : ℝ => f r.toNNReal (x r))
      (V (t.toNNReal,x t)+d t.toNNReal (x t)*u) t := by
  let A := fun r : ℝ => dslope (f r.toNNReal) (x t) (x r)
  let d₀ := d t.toNNReal (x t)
  refine moving_real_deriv (f := fun r => f r.toNNReal) (hO.temporal t ht.1 ht.2 _ hgraph) hx A ?_ ?_
  · apply Metric.tendsto_nhds.2
    intro ε hε
    let ψ := fun p : ℝ × ℝ => (p.1.toNNReal,p.2)
    have hψ : Continuous ψ := (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd
    let O' := ψ ⁻¹' O
    have hO' : IsOpen O' := hO.opened.preimage hψ
    have hp : (t,x t)∈O' := hgraph
    have hd : ContinuousOn (fun p : ℝ × ℝ => d p.1.toNNReal p.2) O' :=
      hO.first.comp hψ.continuousOn (fun _ h => h)
    have hdn := (hd.continuousAt (hO'.mem_nhds hp)) (ball_mem_nhds d₀ (half_pos hε))
    have ho : O'∩{p : ℝ × ℝ | d p.1.toNNReal p.2∈ball d₀ (ε/2)} ∈𝓝 (t,x t) :=
      inter_mem (hO'.mem_nhds hp) hdn
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.1 ho
    filter_upwards [ball_mem_nhds t hδ,hx.continuousAt (ball_mem_nhds (x t) hδ)] with r hr hxr
    have hsub (z : ℝ) (hz : z∈uIcc (x t) (x r)) :
        (r.toNNReal,z)∈O ∧ |d r.toNNReal z-d₀|<ε/2 := by
      have h : (r,z)∈ball (t,x t) δ := by
        rw [mem_ball,Prod.dist_eq,max_lt_iff]
        refine ⟨hr,?_⟩
        rw [Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hz).trans_lt hxr
      obtain ⟨h₁,h₂⟩ := hδ' h
      exact ⟨h₁,by simpa only [mem_setOf_eq,mem_ball,Real.dist_eq] using h₂⟩
    rw [Real.dist_eq]
    by_cases he : x r=x t
    · rw [show A r = d r.toNNReal (x t) by
        rw [show A r=dslope (f r.toNNReal) (x t) (x r) from rfl,he,dslope_same]
        exact (hO.spatial _ (hsub (x t) left_mem_uIcc).1).1.deriv]
      exact (hsub _ left_mem_uIcc).2.trans (half_lt_self hε)
    · let g := fun z => f r.toNNReal z-d₀*z
      have hh (z : ℝ) (hz : z∈uIcc (x t) (x r)) :
          HasDerivAt g (d r.toNNReal z-d₀) z := by
        have hh : HasDerivAt (fun y : ℝ => d₀*y) d₀ z := by simpa using (hasDerivAt_id' z).const_mul d₀
        exact (hO.spatial _ (hsub z hz).1).1.sub hh
      have hb := abs_diff_slope hh (fun z hz => (hsub z hz).2.le)
      have heq : A r-d₀=(g (x r)-g (x t))/(x r-x t) := by
        rw [show A r=dslope (f r.toNNReal) (x t) (x r) from rfl,dslope_of_ne _ he,slope_def_field]
        dsimp only [g]
        field_simp [sub_ne_zero.2 he]
        ring
      rw [heq,abs_div]
      exact ((div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 he))).2 hb).trans_lt (half_lt_self hε)
  · intro r
    simpa only [smul_eq_mul] using (sub_smul_dslope (f r.toNNReal) (x t) (x r)).symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_region_mark_deriv

/-! The actual image-force primitive follows from the protected
space-time region of that force, including the original
closed-horizon collision times. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem transport_force_region {T : ℝ≥0} {s a w v W V : ℝ → ℝ} {f : ℝ → ℂ → ℂ}
    (hs : ContinuousOn s (Icc 0 (T:ℝ))) (hz : s 0=0)
    (hd : ∀ t∈Ioo 0 (T:ℝ), HasDerivAt s (a t^2) t)
    (ha : ∀ t∈Icc 0 (T:ℝ), deriv (f t) (w t)=a t)
    (hW : ∀ t∈Icc 0 (T:ℝ), f t (w t)=W (s t))
    (hV : ∀ t∈Icc 0 (T:ℝ), f t (v t)=V (s t))
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (he : ∀ᵐ t : ℝ, t∈Ioo 0 (T:ℝ) → w t≠v t ∧ HasDerivAt v (2/(v t-w t)) t)
    (hne : ∀ t∈Icc 0 (T:ℝ), w t≠v t → f t (w t)≠f t (v t))
    {O : Set (ℝ≥0 × ℝ)}
    (hO : RealChartRegion T
      (fun t x => (f (min t T:ℝ≥0) (x:ℂ)).re)
      (fun t x => (deriv (f (min t T:ℝ≥0)) (x:ℂ)).re)
      (fun t x => (deriv (deriv (f (min t T:ℝ≥0))) (x:ℂ)).re/2)
      (fun t x => (deriv (deriv (deriv (f (min t T:ℝ≥0)))) (x:ℂ)).re/2)
      (fun p => (chartVelocity (f (min p.1 T:ℝ≥0)) (w (min p.1 T:ℝ≥0)) (p.2:ℂ)).re) O)
    (hgraph : ∀ t∈Icc 0 T, (t,v t)∈O) :
    IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 (s T) ∧
      (∀ r∈Icc 0 (s T), V r=V 0+∫ u in (0:ℝ)..r,2/(V u-W u)) ∧
      ∀ᵐ r : ℝ, r∈Icc 0 (s T) → W r≠V r := by
  have hT := T.coe_nonneg
  have hτ (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : ((min t.toNNReal T:ℝ≥0):ℝ)=t := by
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2),Real.coe_toNNReal _ ht.1]
  have hA := chart_curve_ac hv hO hgraph
  have hA' : AbsolutelyContinuousOnInterval (fun t => (f t (v t)).re) 0 T := by
    refine hA.congr ?_
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [hτ t ht]
  have ha' : ∀ᵐ t : ℝ, t∈Ioo 0 (T:ℝ) →
      HasDerivAt (fun u => (f u (v u)).re) (a t^2*(2/(V (s t)-W (s t)))) t := by
    filter_upwards [he] with t ht ht'
    obtain ⟨hn,hd'⟩ := ht ht'
    have hi := Ioo_subset_Icc_self ht'
    have htv := hgraph t.toNNReal ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht'.2.le⟩
    rw [Real.coe_toNNReal _ ht'.1.le] at htv
    have h := chart_region_mark_deriv hO ht' hd' htv
    simp only [hτ t hi] at h
    have h' : HasDerivAt (fun u => (f u (v u)).re)
        ((chartVelocity (f t) (w t) (v t)).re+(deriv (f t) (v t)).re*(2/(v t-w t))) t := by
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
      simp only [hτ u (Ioo_subset_Icc_self hu)]
    exact h'.congr_deriv (force_speed_real hn (hW t hi) (hV t hi) (hne t hi hn) (ha t hi))
  obtain ⟨hI,hEq⟩ := transfer_velocity (g := fun u => 2/(V u-W u)) hT hs hz hd hA' ha'
  refine ⟨hI,?_,?_⟩
  · intro r hr
    have hr' : r∈Icc (s 0) (s T) := by rwa [hz]
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hT hs hr'
    simpa only [hV t ht,hV 0 (left_mem_Icc.mpr hT),hz,Complex.ofReal_re] using hEq t ht
  · apply clock_ae_transfer hT hs hz (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    filter_upwards [he] with t ht hu
    have h := Ioo_subset_Icc_self hu
    intro e
    exact hne t h (ht hu).1 (by rw [hW t h,hV t h,e])

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.transport_force_region
