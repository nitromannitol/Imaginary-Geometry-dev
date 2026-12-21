import IGBlueprint.Arrivals
import IGBlueprint.Lib.RationalBallCover

/-! Freshness gives deterministic compact-history clearance at every
strictly earlier cut, before choosing countably many rational disks.
The local arcs and positive buffers are obtained from the actual
freshness predicate rather than a global simplicity assumption. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5FreshDisks
open N14_1

/-- Freshness excludes the whole closed prefix at every earlier time. -/
theorem notMem_earlier {a : Passage} {s u : ℝ} (hs : a.fresh s) (hu : u<s) :
    a.pos s∉a.earlier u := by
  have hN : Ioi u∈𝓝 s := Ioi_mem_nhds hu
  have hClear := hs.2.2 (Ioi u) hN
  apply fun h=>hClear (closure_mono (image_mono ?_) h)
  intro t ht
  exact ⟨⟨ht.1,ht.2.trans hu.le⟩,not_lt_of_ge ht.2⟩

/-- A rational disk about a common fresh visit lies in the physical
window, misses both older closed histories, and avoids both prescribed
seeds. All its geometric choices range over one countable set. -/
theorem common_fresh_disk {O : Window} {a b : Passage} {s t u v : ℝ}
    (hf : a.freshAt b s t) (hO : a.pos s∈points O) (hu : u<s) (hv : v<t)
    {z₀ z₁ : ℂ} (h₀ : a.pos s≠z₀) (h₁ : a.pos s≠z₁) :
    ∃ d : ℚ×ℚ×ℚ,0<(d.2.2:ℝ) ∧ a.pos s∈ball (ctr d) d.2.2 ∧
      closedBall (ctr d) d.2.2⊆points O ∧
      Disjoint (closedBall (ctr d) d.2.2) (a.earlier u) ∧
      Disjoint (closedBall (ctr d) d.2.2) (b.earlier v) ∧
      z₀∉closedBall (ctr d) d.2.2 ∧ z₁∉closedBall (ctr d) d.2.2 := by
  let D := points O∩(a.earlier u)ᶜ∩(b.earlier v)ᶜ∩({z₀,z₁}:Set ℂ)ᶜ
  have hD : IsOpen D := ((O.isOpen.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl).inter
    ((isClosed_singleton.insert z₀).isOpen_compl)
  have hpa := notMem_earlier hf.1 hu
  have hpb := notMem_earlier hf.2.1 hv
  have hpt : a.pos s∈D := by
    refine ⟨⟨⟨hO,hpa⟩,?_⟩,?_⟩
    · rw [hf.2.2];exact hpb
    · simp [h₀,h₁]
  obtain ⟨d,hd,hcl,hm⟩ := exists_rat_ball hD hpt
  refine ⟨d,hd,hm,fun x hx=>(hcl hx).1.1.1,?_,?_,?_,?_⟩
  · exact Set.disjoint_left.2 (fun x hx ha=>(hcl hx).1.1.2 ha)
  · exact Set.disjoint_left.2 (fun x hx hb=>(hcl hx).1.2 hb)
  · exact fun hx=>(hcl hx).2 (by simp)
  · exact fun hx=>(hcl hx).2 (by simp)

/-- Every open neighborhood of the actual center on a local arc
contains a compact simple time interval with rational endpoints on
both sides of the visit. -/
theorem rational_local_segment {a : Passage} {s : ℝ} (ha : a.localArc s) {B : Set ℂ} (hB : IsOpen B)
    (hs : a.pos s∈B) : ∃ p q : ℚ,(p:ℝ)<s ∧ s<(q:ℝ) ∧ Icc (p:ℝ) q⊆a.I ∧
      ContinuousOn a.pos (Icc (p:ℝ) q) ∧ InjOn a.pos (Icc (p:ℝ) q) ∧
      a.pos '' Icc (p:ℝ) q⊆B ∧ liftedSecants (Icc (p:ℝ) q) a.pos a.arg := by
  obtain ⟨δ,hδ,hI,hc,hi,hl⟩ := ha
  have hN : Icc (s-δ) (s+δ)∈𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hcont : ContinuousAt a.pos s := (hc s ⟨by linarith,by linarith⟩).continuousAt hN
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.1 (hcont (hB.mem_nhds hs))
  let ρ := min δ ε/2
  have hρ : 0<ρ := half_pos (lt_min hδ hε)
  obtain ⟨p,hp₁,hp₂⟩ := exists_rat_btwn (show s-ρ<s by linarith)
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show s<s+ρ by linarith)
  have hδρ : ρ<δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hερ : ρ<ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  have hSub : Icc (p:ℝ) q⊆Icc (s-δ) (s+δ) := by
    intro r hr
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  refine ⟨p,q,hp₂,hq₁,hSub.trans hI,hc.mono hSub,hi.mono hSub,?_,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    apply hεB
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  · have hD : secantDomain (Icc (p:ℝ) q)⊆secantDomain (Icc (s-δ) (s+δ)) :=
      fun z hz=>⟨hSub hz.1,hSub hz.2.1,hz.2.2⟩
    exact ⟨hl.1.mono hD,fun z hz=>hl.2 z (hD hz)⟩

end IGBlueprint.Lib.N27_5FreshDisks

#print axioms IGBlueprint.Lib.N27_5FreshDisks.notMem_earlier
#print axioms IGBlueprint.Lib.N27_5FreshDisks.common_fresh_disk
#print axioms IGBlueprint.Lib.N27_5FreshDisks.rational_local_segment
