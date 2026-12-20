import IGBlueprint.Lib.N5_2PocketInverse
import IGBlueprint.Lib.N5_2PocketBoundaryRead

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_3

/-- The negative pocket inverse argument tends to zero at a genuine
interior point of the common physical base. -/
theorem inverse_arg_tendsto {p : Pocket} {c : Curve} (hp : p.ofChord c)
    {D : Window} {y t r : ℝ} (hr : r∈p.side.ray)
    (h0 : p.chart (realPt r)=realPt (t+y))
    (hU : ∀ z∈points D,z+y∈points p.dom) :
    Tendsto (fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y)))
      (𝓝[points D] (t:ℂ)) (𝓝 0) := by
  let f := InverseOn p.chart (closure half)
  have hinv : f (realPt (t+y))=realPt r := by
    rw [←h0]
    exact N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half r)
  have hbase : realPt (t+y)∈closure (onSphere p.dom) :=
    N6_6Region.base_closure hp ⟨realPt r,⟨r,hr,rfl⟩,h0⟩
  have ht : Tendsto (fun z : ℂ=>pt (z+y)) (𝓝[points D] (t:ℂ))
      (𝓝[closure (onSphere p.dom)] (realPt (t+y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hc : Continuous (fun z : ℂ=>pt (z+y)) := OnePoint.continuous_coe.comp (continuous_id.add continuous_const)
      have ht := (hc.continuousAt (x := (t:ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := points D))
      simpa only [realPt,Complex.ofReal_add] using ht
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact subset_closure ⟨z+y,hU z hz,rfl⟩
  have hft : Tendsto (fun z : ℂ=>f (pt (z+y))) (𝓝[points D] (t:ℂ)) (𝓝 (realPt r)) := by
    rw [←hinv]
    exact ((N6_6Branch.inverse_continuous hp) _ hbase).tendsto.comp ht
  have hvt : Tendsto (fun z : ℂ=>localCoord f (z+y)) (𝓝[points D] (t:ℂ)) (𝓝[H] (r:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty (r:ℂ))).tendsto.comp hft
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (pocket_inverse_facts hp).1 (hU z hz)
  have h := (hp.2.2.2.2.2.2.2.2.2.2 r hr).comp hvt
  simpa only [neg_zero,Function.comp_def,f] using h.neg

/-- The actual pocket launch and the ambient identity launch match
throughout a physical comparison flat inside the genuine pocket base. -/
theorem pocket_launch_matches {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {N : Nest} {x : ℝ}
    (hx : x∈p.side.ray) (h0 : p.chart (realPt x)=realPt (v-u))
    (hU : ∀ z∈points N.outer.inside,z+(v-u)∈points p.dom)
    (hbase : ∀ t∈N.outer.flat,realPt (t+v-u)∈p.base) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let A : Launch := ⟨b.word k v θ,id,fun _=>0⟩
    let B : Launch := ⟨d.word k x 0,embedAt (InverseOn p.chart (closure half)) (v-u) x,
      fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+(v-u)))⟩
    A.matchesOn N k B := by
  intro d A B t ht
  have htflat : t∈N.outer.flat := Ioo_subset_Icc_self ht
  have htb : realPt (t+(v-u))∈p.base := by
    rw [show t+(v-u)=t+v-u by ring]
    exact hbase t htflat
  let r := p.realInv (t+(v-u))
  obtain ⟨hreal,hm,hread⟩ := pocket_inverse_base hp
  have hr := (hread _ htb).1
  have hr' := (hread _ htb).2
  have hx0 : p.atReal x=v-u := by rw [Pocket.atReal,h0]; rfl
  have hchart : p.chart (realPt r)=realPt (t+(v-u)) := (N4_5ZE.base_pt hp hr).1.trans (congrArg realPt hr')
  have hwall : B.wall t=r-x := wall_embedAt hreal htb _ _
  have hA : A.wall t=t := rfl
  have hread' := pocket_word_base_read (θ := θ) hk hb hp hr hx hx0
  have he : p.atReal r-(v-u)=t := by rw [hr']; ring
  rw [he] at hread'
  refine ⟨?_,?_,?_⟩
  · rw [hA,hwall]
    exact hread'.1.symm
  · refine ⟨0,?_ ,?_⟩
    · change Tendsto (fun _ : ℂ=> (0:ℝ)) (𝓝[points N.outer.inside] (t:ℂ)) (𝓝 0)
      exact tendsto_const_nhds
    · change Tendsto (fun z : ℂ=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+(v-u))))
        (𝓝[points N.outer.inside] (t:ℂ)) (𝓝 0)
      have hU' : ∀ z∈points N.outer.inside,z+((v-u:ℝ):ℂ)∈points p.dom := by
        intro z hz
        push_cast
        exact hU z hz
      have hh := inverse_arg_tendsto (D := N.outer.inside) (y := v-u) (t := t) (r := r) hp hr hchart hU'
      simpa only [Complex.ofReal_sub] using hh
  · intro htM
    rw [hA] at htM
    rw [hA,hwall]
    exact (hread'.2 htM).symm

end IGBlueprint.Lib.N5_2
