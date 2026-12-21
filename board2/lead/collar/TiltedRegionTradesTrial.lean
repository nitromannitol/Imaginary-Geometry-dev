import IGBlueprint.Lib.N4_1ItoDensity
import IGBlueprint.Lib.N4_1ItoOscillation
import IGBlueprint.Lib.N4_1ItoPath
import IGBlueprint.Lib.N4_1ItoTaylor
import IGBlueprint.Lib.N4_1ItoWindow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.NNReal.Lemmas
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

/-! Local reflected neighborhoods suffice for the moving-chart estimates.
On a stopped path, long time cells can be bounded using the stopped clock;
only sufficiently short cells require a common spatial chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 200000 in
theorem controlled_of_short_cells {T : ℝ≥0} {L : ℝ≥0 → ℝ} {C K E : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hL : ∀ u v, u ≤ v → 0 ≤ L v-L u ∧ L v-L u ≤ K)
    (hfL : ∀ u, L (min u T) = L u)
    (hfM : ∀ u, M (min u T) ω = M u ω) (hfQ : ∀ u, Q (min u T) ω = Q u ω)
    (hfD : ∀ u, D (min u T) ω = D u ω) (hfH : ∀ u, H (min u T) ω = H u ω)
    (hfG : ∀ u, G (min u T) ω = G u ω)
    (hb : ∀ u v, u ≤ v → |tradeError M Q D H G ω u v| ≤ E)
    (hs : ∀ e : ℝ, 0 < e → ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      |tradeError M Q D H G ω u v| ≤ C*|M v ω-M u ω|^3+e*(L v-L u)) :
    ∃ B : ℝ, 0 ≤ B ∧ ControlledTrades M Q D H G C B ω := by
  obtain ⟨δ,hδ,hd⟩ := hs 1 zero_lt_one
  let A := fun u => L u + ((min u T : ℝ≥0) : ℝ)
  let B := max (K+(T : ℝ)) (max 1 (E/δ))
  have hB : 0 ≤ B := zero_le_one.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBA : ∀ u v, u ≤ v → L v-L u ≤ A v-A u := by
    intro u v huv
    have hm : (min u T : ℝ≥0) ≤ min v T := min_le_min_right _ huv
    dsimp [A]; linarith [show ((min u T : ℝ≥0) : ℝ) ≤ min v T from hm]
  have hB1 : 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBE : E/δ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hB,⟨A,?_,?_,?_⟩⟩
  · intro u v huv
    have h := hL u v huv
    have hm : (min u T : ℝ≥0) ≤ min v T := min_le_min_right _ huv
    constructor
    · exact h.1.trans (hBA u v huv)
    · have hle : A v-A u ≤ K+T := by
        dsimp [A]
        linarith [show ((min v T : ℝ≥0) : ℝ) ≤ T from NNReal.coe_le_coe.2 (min_le_right _ _),
          (min u T).coe_nonneg,h.2]
      exact hle.trans (le_max_left _ _)
  · intro u v huv
    let a := min u T
    let b := min v T
    have hab : a ≤ b := min_le_min_right _ huv
    have hEq : tradeError M Q D H G ω a b = tradeError M Q D H G ω u v := by
      simp only [a,b,tradeError,hfM,hfQ,hfG,hfD,hfH]
    by_cases h : (b : ℝ)-a ≤ δ
    · have h' := hd a b hab h
      rw [hEq,show M b ω = M v ω from hfM v,show M a ω = M u ω from hfM u,
        show L b = L v from hfL v,show L a = L u from hfL u,one_mul] at h'
      exact h'.trans (add_le_add le_rfl ((hBA u v huv).trans (by
        simpa using mul_le_mul_of_nonneg_right hB1 ((hL u v huv).1.trans (hBA u v huv)))))
    · have hle : E ≤ B*(A v-A u) := by
        have hclock : δ ≤ A v-A u := by dsimp [A,a,b] at h ⊢; linarith [(hL u v huv).1]
        exact (div_le_iff₀ hδ).1 hBE |>.trans (mul_le_mul_of_nonneg_left hclock hB)
      exact (hb u v huv).trans (hle.trans (le_add_of_nonneg_left (mul_nonneg hC (pow_nonneg (abs_nonneg _) _))))
  · intro e he
    obtain ⟨ε,hε,h⟩ := hs e he
    exact ⟨ε,hε,fun u v huv hd => (h u v huv hd).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hBA u v huv) he.le))⟩

set_option maxHeartbeats 300000 in
theorem chart_short_cells {X B A J L : ℝ≥0 → ℝ} {Z : ℝ≥0 → ℝ≥0 → ℝ} {K C : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hx : ∀ u, X u = M u ω+B u) (hq : ∀ u, Q u ω=M u ω^2-A u)
    (hg : ∀ u, G u ω=Z u u-J u) (hh : ∀ u, |H u ω| ≤ K)
    (hl : ∀ u v, u ≤ v → |B v-B u| ≤ L v-L u)
    {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hR : ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ₀ → |Z u v-Z u u-D u ω*(X v-X u)-
      H u ω*(X v-X u)^2| ≤ C*|X v-X u|^3)
    (he : ∀ e : ℝ, 0 < e → ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      VariationEstimate X (M · ω) B A (D · ω) (H · ω) J L Z e u v) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v| ≤
        4*C*|M v ω-M u ω|^3+ε*(L v-L u) := by
  let f := fun e : ℝ => 4*C*e^2 + K*(e+e)+e
  intro ε hε
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hfc : Continuous f := by unfold f;fun_prop
    simpa [f] using (hfc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he',heε⟩ := (hp.and (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨δ,hδ',hδ''⟩ := he e he'
  refine ⟨min δ₀ δ,lt_min hδ hδ',?_⟩
  intro u v hu hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hδ'' u v hu (hd.trans (min_le_right _ _))
  have h₅ : X v-X u=M v ω-M u ω+(B v-B u) := by rw [hx v,hx u];ring
  have h₆ := moving_step_bound (M := M u ω) (y := Z v v-Z u u)
    (a := A v-A u) (j := J v-J u) (p := Z v v-Z u v)
    hc h₅ (hh u) h₁ h₂ h₃ (hl u v hu)
    (by rw [sub_sub_sub_cancel_left]; exact hR u v hu (hd.trans (min_le_left _ _))) h₄
  have heq : |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v| ≤
      4*C*|M v ω-M u ω|^3+f e*(L v-L u) := by
    unfold tradeError
    rw [hg v,hg u,hq v,hq u]
    refine le_trans (le_of_eq ?_) h₆
    congr 1
    ring
  exact heq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right heε.le ((abs_nonneg _).trans (hl u v hu))))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.controlled_of_short_cells
#print axioms IGBlueprint.Lib.N4_1.chart_short_cells

/-! The temporal derivative is sampled only on the protected part
of a moving chart. Uniform continuity on a compact space-time
neighborhood gives the required short-cell oscillations. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem cell_bounds_of_compact_tube {T : ℝ≥0} {X M B D H : ℝ≥0 → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {P : Set (ℝ≥0 × ℝ)} (hp : IsCompact P)
    (hv : ContinuousOn V P) (hx : UniformContinuous X) (hm : UniformContinuous M)
    (hb : UniformContinuous B) (hd : UniformContinuous D) (hh : UniformContinuous H)
    {a : ℝ} (ha : 0 < a)
    (hP : ∀ u v : ℝ≥0, u≤v → v≤T → (v:ℝ)-u≤a → ∀ t ∈ Icc u v, ∀ x ∈ uIcc (X u) (X v), (t,x)∈P)
    (hgraph : ∀ t ≤ T, (t,X t)∈P) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ u v : ℝ≥0, u≤v → v≤T → (v:ℝ)-u≤δ →
      CellBounds X M B D H (fun p => V (p.1,X p.2)) e u v := by
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.1 (hp.uniformContinuousOn_of_continuous hv) e he
  obtain ⟨d,hd',hd''⟩ := Metric.uniformContinuous_iff.1 hx r hr
  obtain ⟨b, hb',hb''⟩ := cell_bounds_of_uniform hx hm hb hd hh
    (uniformContinuous_const : UniformContinuous (fun _ : ℝ≥0 × ℝ≥0 => (0:ℝ))) e he
  let δ := min a (min b (d/2))
  refine ⟨δ,lt_min ha (lt_min hb' (half_pos hd')),?_⟩
  intro u v huv hvT hδ
  have ha' := hδ.trans (min_le_left _ _)
  have hb₀ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₀ := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hX,hM,hB,hother⟩ := hb'' u v huv hb₀
  refine ⟨hX,hM,hB,?_⟩
  intro t ht
  obtain ⟨_,hD,hH⟩ := hother t ht
  have h1 : dist v t < d := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.2))]
    exact ((sub_le_sub_left (NNReal.coe_le_coe.2 ht.1) _).trans hd₀).trans_lt (half_lt_self hd')
  have h2 : dist (t,X v) (t,X t) < r := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hr,hd'' h1⟩
  exact ⟨(by rw [← Real.dist_eq]; exact (hr' _ (hP u v huv hvT ha' t ht (X v) right_mem_uIcc)
    _ (hgraph t (ht.2.trans hvT)) h2).le),hD,hH⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.cell_bounds_of_compact_tube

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

/-! Integrable compensators and variation on a compact stopped
sample. The temporal velocity is only read at the driver graph. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem tube_compensator_integrable {T : ℝ≥0} {X D H : ℝ≥0 → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hV : ContinuousOn V P)
    (hX : Continuous X) (hD : Continuous D) (hH : Continuous H)
    (hP : ∀ t ≤ T, (t,X t)∈P) {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T) :
    IntervalIntegrable (fun r : ℝ => V (r.toNNReal,X r.toNNReal)+D r.toNNReal*b r+H r.toNNReal) volume 0 T := by
  have hgraph : MapsTo (fun r : ℝ => (r.toNNReal,X r.toNNReal)) (Icc 0 (T:ℝ)) P :=
    fun r hr => hP _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hv := hV.comp (continuous_real_toNNReal.prodMk (hX.comp continuous_real_toNNReal)).continuousOn hgraph
  have h₁ := hv.intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  have h₂ := hb.continuousOn_mul (hD.comp continuous_real_toNNReal).continuousOn
  have h₃ := (hH.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 T
  exact (h₁.add h₂).add h₃

theorem tube_integral_increment {T u v : ℝ≥0} (hu : u≤v) (hv : v≤T)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) :
    (∫ r in (0:ℝ)..v, f r)-(∫ r in (0:ℝ)..u, f r)=∫ r in (u:ℝ)..v, f r := by
  have h (t : ℝ≥0) (ht : t≤T) : IntervalIntegrable f volume 0 t :=
    hf.mono_set (by rw [uIcc_of_le t.coe_nonneg,uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
  exact intervalIntegral.integral_interval_sub_left (h v hv) (h u (hu.trans hv))

theorem stopped_variation_nonneg {T : ℝ≥0} {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 T) :
    let L := fun t : ℝ≥0 => ∫ u in (0:ℝ)..(min t T:ℝ≥0), 2+|b u|
    ∀ u v : ℝ≥0, u≤v → 0 ≤ L v-L u ∧ L v-L u ≤ ∫ r in (0:ℝ)..T, 2+|b r| := by
  intro L u v huv
  have hi := (intervalIntegrable_const (c := (2:ℝ))).add hb.abs
  have hm : min u T ≤ min v T := min_le_min_right _ huv
  rw [show L v-L u = ∫ r in ((min u T:ℝ≥0):ℝ)..(min v T:ℝ≥0), 2+|b r| from
    tube_integral_increment hm (min_le_right _ _) hi]
  constructor
  · exact intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hm) fun r _ => by positivity
  · have h₀ : IntervalIntegrable (fun r => 2+|b r|) volume (min u T:ℝ≥0) (min v T:ℝ≥0) :=
      hi.mono_set (by rw [uIcc_of_le (NNReal.coe_le_coe.2 hm),uIcc_of_le T.coe_nonneg]
                      exact fun r hr => ⟨(min u T).coe_nonneg.trans hr.1,hr.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩)
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hm),intervalIntegral.integral_of_le T.coe_nonneg]
    exact setIntegral_mono_set hi.1 (ae_of_all _ fun r => by positivity) (ae_of_all _ fun r hr =>
      ⟨(min u T).coe_nonneg.trans_lt hr.1,hr.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tube_compensator_integrable
#print axioms IGBlueprint.Lib.N4_1.stopped_variation_nonneg

/-! On a short live cell the three compensator densities are
integrated only over that cell. The singular original drift
remains integrable and the temporal velocity is read locally. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem variation_of_live_cell {X M B J L D H : ℝ≥0 → ℝ}
    {f : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ} {b : ℝ → ℝ}
    {u v : ℝ≥0} (huv : u≤v) {e : ℝ}
    (hb : IntervalIntegrable b volume u v)
    (hV : IntervalIntegrable (fun r : ℝ => V (r.toNNReal,X v)) volume u v)
    (hJ : IntervalIntegrable (fun r : ℝ => V (r.toNNReal,X r.toNNReal)+D r.toNNReal*b r+H r.toNNReal) volume u v)
    (eB : B v-B u=∫ r in (u:ℝ)..v, b r)
    (eZ : f v (X v)-f u (X v)=∫ r in (u:ℝ)..v, V (r.toNNReal,X v))
    (eJ : J v-J u=∫ r in (u:ℝ)..v, V (r.toNNReal,X r.toNNReal)+D r.toNNReal*b r+H r.toNNReal)
    (eL : L v-L u=∫ r in (u:ℝ)..v, 2+|b r|)
    (hc : CellBounds X M B D H (fun p => V (p.1,X p.2)) e u v) :
    VariationEstimate X M B (fun t => t) D H J L (fun u v => f u (X v)) e u v := by
  refine ⟨hc.1,hc.2.1,hc.2.2.1,?_⟩
  rw [eB,eZ,eJ,eL]
  have hA : (v:ℝ)-u=∫ r in (u:ℝ)..v, (1:ℝ) := by simp
  rw [hA]
  have ht := temporal_remainder (ρ := fun _ => 1) (a := fun _ => 1)
    (NNReal.coe_le_coe.2 huv) intervalIntegrable_const hb intervalIntegrable_const hV hJ
    (e := e) (d := D u) (h := H u) ?_
  · convert ht using 2
    · simp only [abs_one]
      congr 1
      funext r
      ring
  · intro r hr
    have hm : r.toNNReal ∈ Icc u v := by
      rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,
        Real.coe_toNNReal _ (u.coe_nonneg.trans hr.1)]
      exact hr
    obtain ⟨h₁,h₂,h₃⟩ := hc.2.2.2 _ hm
    have hh := abs_weighted_three (a := 1) (b := b r) (c := 1) h₁ h₂ h₃
    refine le_trans (le_of_eq ?_) hh
    congr 1
    ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.variation_of_live_cell

/-! Local chart geometry on a compact tube, together with the live
integral equations, gives the pathwise stopped Taylor estimates.
The path may move beyond any single common real chart interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem tube_path_trades {T : ℝ≥0} {X B J : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hP : IsCompact P)
    (hV : ContinuousOn V P) (hf : ContinuousOn (fun p => f p.1 p.2) P)
    (hj : ContinuousOn (fun p => j p.1 p.2) P)
    (hder : ∀ p ∈ P, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
      HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2)
    (hgraph : ∀ t ≤ T, (t,X t)∈P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcell : ∀ u v : ℝ≥0, u≤v → v≤T → (v:ℝ)-u≤δ₀ → ∀ t∈Icc u v, ∀ x∈uIcc (X u) (X v), (t,x)∈P)
    (hderV : ∀ r : ℝ, 0<r → r<T → ∀ x, (r.toNNReal,x)∈P →
      HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r)
    (hx : Continuous X) (hm : Continuous (M · ω)) (hB : Continuous B)
    (hd : Continuous (D · ω)) (hh : Continuous (H · ω))
    (hX : ∀ t, X t = M t ω+B t) (hQ : ∀ t, Q t ω=M t ω^2-↑(min t T))
    (hG : ∀ t, G t ω=f t (X t)-J t)
    (hD : ∀ t, D t ω=d t (X t)) (hH : ∀ t, H t ω=h t (X t))
    (hfX : ∀ t, X (min t T)=X t) (hfB : ∀ t, B (min t T)=B t)
    (hfJ : ∀ t, J (min t T)=J t)
    (hfM : ∀ t, M (min t T) ω=M t ω) (hfD : ∀ t, D (min t T) ω=D t ω)
    (hfH : ∀ t, H (min t T) ω=H t ω) (hff : ∀ t, f (min t T)=f t)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (eB : ∀ t≤T, B t-B 0=∫ r in (0:ℝ)..t, b r)
    (eJ : ∀ t≤T, J t-J 0=∫ r in (0:ℝ)..t, V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*b r+H r.toNNReal ω)
    {K E : ℝ} (hK : 0≤K) (hE : 0≤E) (hhK : ∀ t, |H t ω|≤K)
    (hbound : ∀ u v, u≤v → |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v|≤E) :
    ∃ C B, 0≤C ∧ 0≤B ∧ ControlledTrades M Q (fun t x => D t x-2*H t x*M t x) H G C B ω := by
  let A := fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)
  let L := fun t : ℝ≥0 => ∫ r in (0:ℝ)..(min t T:ℝ≥0), 2+|b r|
  let Z := fun u v => f u (X v)
  let L₀ := ∫ r in (0:ℝ)..T, 2+|b r|
  have hL₀ : 0 ≤ L₀ := intervalIntegral.integral_nonneg T.coe_nonneg fun r _ => by positivity
  have hL := stopped_variation_nonneg hb
  have hfL (t) : L (min t T)=L t := by simp [L,min_assoc]
  have hfQ (t) : Q (min t T) ω=Q t ω := by rw [hQ,hQ t,hfM];simp [min_assoc]
  have hfG (t) : G (min t T) ω=G t ω := by rw [hG,hG t,hff,hfX,hfJ]
  have hfZ (u v) : Z (min u T) (min v T)=Z u v := by simp only [Z,hff,hfX]
  have hA (t) : A (min t T)=A t := by simp [A,min_assoc]
  have hLlive (t : ℝ≥0) (ht : t≤T) : L t=∫ r in (0:ℝ)..t, 2+|b r| := by
    dsimp only [L]
    rw [min_eq_left ht]
  have hLinc (u v) (huv : u≤v) (hv : v≤T) : L v-L u=∫ r in (u:ℝ)..v, 2+|b r| := by
    rw [hLlive v hv,hLlive u (huv.trans hv)]
    exact tube_integral_increment huv hv ((intervalIntegrable_const (c := (2:ℝ))).add hb.abs)
  have hBinc (u v) (huv : u≤v) (hv : v≤T) : B v-B u=∫ r in (u:ℝ)..v,b r := by
    rw [← sub_sub_sub_cancel_right (B v) (B u) (B 0),eB v hv,eB u (huv.trans hv)]
    exact tube_integral_increment huv hv hb
  have hiJ := tube_compensator_integrable hV hx hd hh hgraph hb
  have hJinc (u v) (huv : u≤v) (hv : v≤T) :
      J v-J u=∫ r in (u:ℝ)..v,V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*b r+H r.toNNReal ω := by
    rw [← sub_sub_sub_cancel_right (J v) (J u) (J 0),eJ v hv,eJ u (huv.trans hv)]
    exact tube_integral_increment huv hv hiJ
  have hsub (u v : ℝ≥0) (huv : u≤v) (hv : v≤T) : uIcc (u:ℝ) v ⊆ uIcc (0:ℝ) T := by
    rw [uIcc_of_le (NNReal.coe_le_coe.2 huv),uIcc_of_le T.coe_nonneg]
    exact fun r hr => ⟨u.coe_nonneg.trans hr.1,hr.2.trans (NNReal.coe_le_coe.2 hv)⟩
  have hdrift (u v : ℝ≥0) (huv : u≤v) : |B v-B u|≤L v-L u := by
    let p := min u T
    let r := min v T
    have hpr : p≤r := min_le_min_right _ huv
    have hrT : r≤T := min_le_right _ _
    have hB' := hBinc p r hpr hrT
    have hL' := hLinc p r hpr hrT
    rw [show B p=B u from hfB u,show B r=B v from hfB v] at hB'
    rw [show L p=L u from hfL u,show L r=L v from hfL v] at hL'
    rw [hB',hL']
    have h := drift_control (ρ := fun _ => 1) (a := fun _ => 1) (NNReal.coe_le_coe.2 hpr)
      intervalIntegrable_const (hb.mono_set (hsub p r hpr hrT)) intervalIntegrable_const
    convert h using 2
    simp only [abs_one]
    congr 1
    funext r
    ring
  have hcut (u v : ℝ≥0) (huv : u≤v) : ((min v T:ℝ≥0):ℝ)-(min u T:ℝ≥0)≤(v:ℝ)-u := by
    rw [NNReal.coe_min,NNReal.coe_min]
    by_cases h : v≤T
    · rw [min_eq_left (NNReal.coe_le_coe.2 h),min_eq_left (NNReal.coe_le_coe.2 (huv.trans h))]
    · rw [min_eq_right (NNReal.coe_le_coe.2 (le_of_not_ge h))]
      rcases le_total u T with he|he
      · rw [min_eq_left (NNReal.coe_le_coe.2 he)]
        linarith [NNReal.coe_le_coe.2 (le_of_not_ge h)]
      · rw [min_eq_right (NNReal.coe_le_coe.2 he),sub_self]
        exact sub_nonneg.2 (NNReal.coe_le_coe.2 huv)
  obtain ⟨C,hC,hsp⟩ := tube_spatial_step hP hj hder (X := X)
  have hR (u v : ℝ≥0) (huv : u≤v) (hδ : (v:ℝ)-u≤δ₀) :
      |Z u v-Z u u-D u ω*(X v-X u)-H u ω*(X v-X u)^2|≤C*|X v-X u|^3 := by
    let p := min u T
    let r := min v T
    have hpr : p≤r := min_le_min_right _ huv
    have hrT : r≤T := min_le_right _ _
    have hh := hsp p r (fun x hx => hcell p r hpr hrT ((hcut u v huv).trans hδ) p ⟨le_rfl,hpr⟩ x hx)
    rw [← hD,← hH,hff,hfX,hfX,hfD,hfH] at hh
    exact hh
  have he : ∀ e : ℝ, 0<e → ∃ δ>0, ∀ u v : ℝ≥0, u≤v → (v:ℝ)-u≤δ →
      VariationEstimate X (M · ω) B A (D · ω) (H · ω) J L Z e u v := by
    intro e he
    obtain ⟨δ,hδ,he'⟩ := cell_bounds_of_compact_tube hP hV
      (uniform_of_frozen hx hfX) (uniform_of_frozen hm hfM) (uniform_of_frozen hB hfB)
      (uniform_of_frozen hd hfD) (uniform_of_frozen hh hfH) hδ₀ hcell hgraph he
    refine ⟨min δ δ₀,lt_min hδ hδ₀,?_⟩
    intro u v huv hδ'
    let p := min u T
    let r := min v T
    have hpr : p≤r := min_le_min_right _ huv
    have hrT : r≤T := min_le_right _ _
    have hsmall := hcut u v huv |>.trans hδ'
    have hP' (t : ℝ≥0) (ht : t∈Icc p r) : (t,X r)∈P :=
      hcell p r hpr hrT (hsmall.trans (min_le_right _ _)) t ht _ right_mem_uIcc
    obtain ⟨hiZ,eZ⟩ := tube_temporal_step hf hV hpr hP' (fun x hx => hderV x
      (p.coe_nonneg.trans_lt hx.1) (hx.2.trans_le (NNReal.coe_le_coe.2 hrT)) _ (hP' _
        (by rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ (p.coe_nonneg.trans hx.1.le)]
            exact ⟨hx.1.le,hx.2.le⟩)))
    have ht := variation_of_live_cell hpr (hb.mono_set (hsub p r hpr hrT)) hiZ
      (hiJ.mono_set (hsub p r hpr hrT)) (hBinc p r hpr hrT) eZ (hJinc p r hpr hrT)
      (hLinc p r hpr hrT) (he' p r hpr hrT (hsmall.trans (min_le_left _ _)))
    unfold VariationEstimate at ht ⊢
    change |X r-X p|≤e ∧ |M r ω-M p ω|≤e ∧ |B r-B p|≤e ∧
      |Z r r-Z p r+D p ω*(B r-B p)+H p ω*((r:ℝ)-p)-(J r-J p)|≤e*(L r-L p) at ht
    simpa only [p,r,hfX,hfM,hfB,hfD,hfH,hfJ,hfZ,hfL,A] using ht
  have hs : ∀ e : ℝ, 0<e → ∃ δ>0, ∀ u v : ℝ≥0, u≤v → (v:ℝ)-u≤δ →
      |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v|≤
      4*C*|M v ω-M u ω|^3+e*(L v-L u) := by
    exact chart_short_cells (M := M) (Q := Q) (D := D) (H := H) (G := G) (ω := ω) (X := X) (B := B) (A := A) (J := J) (L := L) (Z := Z)
      hK hC hX hQ hG hhK hdrift hδ₀ hR he
  obtain ⟨B',hB',ht⟩ := controlled_of_short_cells (M := M) (Q := Q) (D := fun t x => D t x-2*H t x*M t x) (H := H) (G := G) (ω := ω) (T := T) (L := L) (C := 4*C)
    (by positivity) hL₀ hE hL hfL hfM hfQ (fun t => by simp only [hfD,hfH,hfM])
    hfH hfG hbound hs
  exact ⟨4*C,B',by positivity,hB',ht⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tube_path_trades

/-! A protected open region along the stopped driving graph suffices
for the local chart Taylor criterion. The compact neighborhood is
chosen separately on each sample. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

theorem region_path_trades {T : ℝ≥0} {X B J : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)} (hO : RealChartRegion T f d h j V O)
    (hgraph : ∀ t∈Icc 0 T, (t,X t)∈O)
    (hx : Continuous X) (hm : Continuous (M · ω)) (hB : Continuous B)
    (hd : Continuous (D · ω)) (hh : Continuous (H · ω))
    (hX : ∀ t, X t=M t ω+B t) (hQ : ∀ t, Q t ω=M t ω^2-↑(min t T))
    (hG : ∀ t, G t ω=f t (X t)-J t)
    (hD : ∀ t, D t ω=d t (X t)) (hH : ∀ t, H t ω=h t (X t))
    (hfX : ∀ t, X (min t T)=X t) (hfB : ∀ t, B (min t T)=B t)
    (hfJ : ∀ t, J (min t T)=J t)
    (hfM : ∀ t, M (min t T) ω=M t ω) (hfD : ∀ t, D (min t T) ω=D t ω)
    (hfH : ∀ t, H (min t T) ω=H t ω) (hff : ∀ t, f (min t T)=f t)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (eB : ∀ t≤T, B t-B 0=∫ r in (0:ℝ)..t, b r)
    (eJ : ∀ t≤T, J t-J 0=∫ r in (0:ℝ)..t,V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*b r+H r.toNNReal ω)
    {K : ℝ} (hK : 0≤K)
    (hmK : ∀ t, |M t ω|≤K) (hdK : ∀ t, |D t ω|≤K) (hhK : ∀ t, |H t ω|≤K)
    (hgK : ∀ t, |G t ω|≤K) :
    ∃ C B, 0≤C ∧ 0≤B ∧ ControlledTrades M Q (fun t x => D t x-2*H t x*M t x) H G C B ω := by
  obtain ⟨P,hP,hPO,hp,δ,hδ,hcell⟩ := exists_compact_chart_tube hO.opened hx.continuousOn hgraph
  let E := 2*K+((K+2*K*K)*(2*K)+K*(2*(K^2+T)))
  have hE : 0≤E := by dsimp [E]; positivity
  have hqK (t) : |Q t ω|≤K^2+T := by
    rw [hQ]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmK _) _
    · rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact NNReal.coe_le_coe.2 (min_le_right _ _)
  have hfK (t) : |D t ω-2*H t ω*M t ω|≤K+2*K*K := by
    refine (abs_sub _ _).trans (add_le_add (hdK t) ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hhK t) (by norm_num)) (hmK t) (abs_nonneg _) (by positivity)
  have hbound (u v : ℝ≥0) : |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v|≤E := by
    unfold tradeError
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ((add_le_add (hgK v) (hgK u)).trans_eq (two_mul K).symm))
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]
      exact mul_le_mul (hfK u) ((abs_sub _ _).trans ((add_le_add (hmK v) (hmK u)).trans_eq (two_mul K).symm)) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul (hhK u) ((abs_sub _ _).trans ((add_le_add (hqK v) (hqK u)).trans_eq (two_mul (K^2+T)).symm)) (abs_nonneg _) hK
  exact tube_path_trades hP (hO.velocity.mono hPO) (hO.value.mono hPO) (hO.third.mono hPO)
    (fun p hp => hO.spatial p (hPO hp)) (fun t ht => hp t ⟨bot_le,ht⟩) hδ hcell
    (fun r hr hrT x hx => hO.temporal r hr hrT x (hPO hx)) hx hm hB hd hh hX hQ hG hD hH hfX hfB hfJ
    hfM hfD hfH hff hb eB eJ hK hE hhK (fun u v _ => hbound u v)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.region_path_trades


/-! The original driver's absolutely continuous finite variation
part is adjusted by the bounded Girsanov correction. The local
Taylor trades then use the tilted stopped Brownian path. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

theorem tilted_region_trades {T : ℝ≥0} {X J : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)} (hO : RealChartRegion T f d h j V O)
    (hgraph : ∀ t∈Icc 0 T, (t,X t)∈O)
    (hx : Continuous X) (hm : Continuous (M · ω))
    (hd : Continuous (D · ω)) (hh : Continuous (H · ω))
    {β C : ℝ≥0 → ℝ} (hC : Continuous C)
    {b₀ : ℝ → ℝ} (hb₀ : IntervalIntegrable b₀ volume 0 T)
    (hX : ∀ t≤T, X t=β t+∫ r in (0:ℝ)..t,b₀ r)
    (hM : ∀ t≤T, M t ω=β t+∫ r in (0:ℝ)..t,C r.toNNReal)
    (hQ : ∀ t, Q t ω=M t ω^2-↑(min t T))
    (hG : ∀ t, G t ω=f t (X t)-J t)
    (hD : ∀ t, D t ω=d t (X t)) (hH : ∀ t, H t ω=h t (X t))
    (hfX : ∀ t, X (min t T)=X t) (hfJ : ∀ t, J (min t T)=J t)
    (hfM : ∀ t, M (min t T) ω=M t ω) (hfD : ∀ t, D (min t T) ω=D t ω)
    (hfH : ∀ t, H (min t T) ω=H t ω) (hff : ∀ t, f (min t T)=f t)
    (eJ : ∀ t≤T, J t-J 0=∫ r in (0:ℝ)..t,
      V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*(b₀ r-C r.toNNReal)+H r.toNNReal ω)
    {K : ℝ} (hK : 0≤K) (hmK : ∀ t, |M t ω|≤K) (hdK : ∀ t, |D t ω|≤K)
    (hhK : ∀ t, |H t ω|≤K) (hgK : ∀ t, |G t ω|≤K) :
    ∃ A B, 0≤A ∧ 0≤B ∧ ControlledTrades M Q (fun t x => D t x-2*H t x*M t x) H G A B ω := by
  let B := fun t => X t-M t ω
  let b := fun r : ℝ => b₀ r-C r.toNNReal
  have hbC : IntervalIntegrable (fun r : ℝ => C r.toNNReal) volume 0 T :=
    (hC.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hb : IntervalIntegrable b volume 0 T := hb₀.sub hbC
  have hB0 : B 0=0 := by
    simp only [B,hX 0 bot_le,hM 0 bot_le,NNReal.coe_zero,intervalIntegral.integral_same,add_zero,sub_self]
  have hB (t : ℝ≥0) (ht : t≤T) : B t-B 0=∫ r in (0:ℝ)..t,b r := by
    have hsub : uIcc (0:ℝ) t⊆uIcc 0 (T:ℝ) := by
      rw [uIcc_of_le t.coe_nonneg,uIcc_of_le T.coe_nonneg]
      exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
    rw [hB0,sub_zero]
    unfold B b
    rw [hX t ht,hM t ht,intervalIntegral.integral_sub (hb₀.mono_set hsub) (hbC.mono_set hsub)]
    ring
  have hfB (t : ℝ≥0) : B (min t T)=B t := by simp only [B,hfX,hfM]
  exact region_path_trades hO hgraph hx hm (hx.sub hm) hd hh (fun t => by dsimp [B]; ring)
    hQ hG hD hH hfX hfB hfJ hfM hfD hfH hff hb hB eJ hK hmK hdK hhK hgK

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tilted_region_trades
