import IGBlueprint.Lib.N25_6FrontRead
import IGBlueprint.Lib.N25_6MaxOrdinary
import IGBlueprint.Lib.N25_6LocalLift
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.CurveBorel

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib CurveBorel
attribute [local instance] sphMetric

/-- The spherical landing condition in the literal statement implies
arbitrary Euclidean tail neighborhoods of the specified finite point. -/
theorem eventual_in_ball_of_landing {U : Window} {z x : ℂ} {γ : Ray}
    (hLand : ∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around U z) γ t→
      Ray.endTime (around U z) γ i<t→sdist (pt (Ray.atPoint U z γ t)) (pt x)<ε)
    {r : ℝ} (hr : 0<r) :
    ∃ i,∀ t,Ray.live (around U z) γ t→Ray.endTime (around U z) γ i<t→
      Ray.atPoint U z γ t∈ball x r := by
  have hOpen : IsOpen (pt '' ball x r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.1 hOpen (pt x) ⟨x,mem_ball_self hr,rfl⟩
  obtain ⟨i,hi⟩ := hLand ε hε
  refine ⟨i,fun t ht hiT=>?_⟩
  obtain ⟨y,hy,he⟩ := hsub ((dist_le_sdist _ _).trans_lt (hi t ht hiT))
  exact OnePoint.coe_injective he ▸ hy

/-- A simple logarithmic lift has a simple projected tail once the
physical path remains in one ball avoiding the seed. Choosing a later
cut also excludes the entire earlier compact prefix. -/
theorem exists_fresh_tail {U : Window} {z x : ℂ} {γ : Ray}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n))
    (hOrd : ∀ n,(γ n).ordinaryTo (Ray.endTime (around U z) γ n))
    (hzx : z≠x) (hNoX : ∀ t,Ray.live (around U z) γ t→Ray.atPoint U z γ t≠x)
    (hLand : ∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around U z) γ t→
      Ray.endTime (around U z) γ i<t→sdist (pt (Ray.atPoint U z γ t)) (pt x)<ε) :
    ∃ s,Ray.live (around U z) γ s ∧
      InjOn (Ray.atPoint U z γ) {t | s≤t ∧ Ray.live (around U z) γ t} ∧
      ∀ t∈{t | s≤t ∧ Ray.live (around U z) γ t},s<t→
        Ray.atPoint U z γ t∉(Ray.front U z γ s).finiteTrace := by
  let V := around U z
  let E := Ray.endTime V γ
  let P := Ray.atPoint U z γ
  let r := ‖x-z‖/2
  have hr : 0<r := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hzx.symm))
  have hr' : r≤‖x-z‖ := by dsimp [r]; linarith [norm_nonneg (x-z)]
  obtain ⟨i,hi⟩ := eventual_in_ball_of_landing hLand hr
  let a := E (i+1)
  have ha : Ray.live V γ a := ⟨i+1,le_rfl⟩
  have hia : E i<a := (adjacent_strict_record hEx hC hAd i).1
  have hTail (t : ℝ) (ht : a≤t) (hl : Ray.live V γ t) : P t∈ball x r :=
    hi t hl (hia.trans_le ht)
  have hInj : InjOn P {t | a≤t ∧ Ray.live V γ t} := by
    intro u hu v hv huv
    let T := max u v
    have hT : Ray.live V γ T := by
      rcases le_total u v with h|h
      · simpa [T,max_eq_right h] using hv.2
      · simpa [T,max_eq_left h] using hu.2
    have hLive (t : ℝ) (ht : t≤T) : Ray.live V γ t := by
      obtain ⟨n,hn⟩ := hT
      exact ⟨n,ht.trans hn⟩
    let e := Ray.atClock V γ T
    have hGeo : e.geometricTo T := atClock_geometric hAd hT
    obtain ⟨L,hLc,hLi,hExp⟩ := atClock_ordinary_lift hT hOrd
    have hRead := atPoint_past_eq hEx hC hAd hT
    have hD : MapsTo e.η (Icc a T) (ball (x-z) r) := by
      intro t ht
      have hp := hTail t ht.1 (hLive t ht.2)
      change dist (e.η t) (x-z)<r
      have he : e.η t+z=P t := hRead ht.2
      rw [dist_eq_norm,show e.η t-(x-z)=P t-x by rw [←he];ring]
      simpa only [Metric.mem_ball,dist_eq_norm] using hp
    have hI := injOn_of_lift_ball (S:=Icc a T) isPreconnected_Icc
      (hLc.mono Icc_subset_Iic_self) (hLi.mono Icc_subset_Iic_self)
      (fun t ht=>hExp t ht.2) (hGeo.2.2.1.mono Icc_subset_Iic_self) hr hr' hD
    apply hI ⟨hu.1,le_max_left _ _⟩ ⟨hv.1,le_max_right _ _⟩
    have huw : e.η u+z=e.η v+z := (hRead (show u∈Iic T from le_max_left u v)).trans
      (huv.trans (hRead (show v∈Iic T from le_max_right u v)).symm)
    exact add_right_cancel huw
  let K := (Ray.front U z γ a).finiteTrace
  have hKc : IsClosed K := (N4_1.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
  have hKx : x∉K := by
    intro hx
    change x∈(Ray.front U z γ a).finiteTrace at hx
    rw [front_finiteTrace hEx hC hAd ha] at hx
    rcases hx with hx|⟨t,ht,he⟩
    · exact hzx hx.symm
    · exact hNoX t (by obtain ⟨n,hn⟩ := ha; exact ⟨n,ht.trans hn⟩) he
  obtain ⟨δ,hδ,hδK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl x hKx
  obtain ⟨j,hj⟩ := eventual_in_ball_of_landing hLand hδ
  let n := max (i+1) (j+1)
  let s := E n
  have hs : Ray.live V γ s := ⟨n,le_rfl⟩
  have has : a≤ s := (ordered_absolute_record hEx hC hAd (le_max_left (i+1) (j+1))).1
  have hjs : E j<s := ((adjacent_strict_record hEx hC hAd j).1).trans_le
    (ordered_absolute_record hEx hC hAd (le_max_right (i+1) (j+1))).1
  refine ⟨s,hs,hInj.mono (fun t ht=>show a≤ t∧Ray.live V γ t from ⟨has.trans ht.1,ht.2⟩),?_⟩
  intro t ht hst hhit
  have htNot : P t∉K := hδK (hj t ht.2 (hjs.trans hst))
  rw [front_finiteTrace hEx hC hAd hs] at hhit
  rcases hhit with he|⟨u,hu,he⟩
  · apply htNot
    change P t∈(Ray.front U z γ a).finiteTrace
    rw [front_finiteTrace hEx hC hAd ha]
    exact Or.inl he
  · by_cases hua : u≤a
    · apply htNot
      change P t∈(Ray.front U z γ a).finiteTrace
      rw [front_finiteTrace hEx hC hAd ha]
      exact Or.inr ⟨u,hua,he⟩
    · have huLive : Ray.live V γ u := ⟨n,hu⟩
      have heq := hInj ⟨(not_le.1 hua).le,huLive⟩
        ⟨has.trans ht.1,ht.2⟩ he
      exact hst.not_ge (heq ▸ hu)

end IGBlueprint.Lib.N25_6
