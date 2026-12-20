import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N4_6PrefixStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4

open IGBlueprint N4_6PrefixGeom N4_6ClockAlive N4_6LandingDensity
open StrongMarkov N4_6ClosedHit N4_6PrefixStop

/-- Once a closed target has been reached within an alive capacity prefix,
the first-target stopping time is attained at or before that capacity.
It reads exactly the directed first-target cut in the canonical stage. -/
theorem target_stop_of_live_hit {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0=0) (hs : N2_8.SimpleStage a) {K : Set Sph} (hK : IsClosed K)
    {t N : ℝ≥0} (ht : (t:ℝ≥0∞)<a.life) (htN : t≤N) (hmem : pt (a.η t)∈K) :
    let T := aliveHitN (closedHit K) N a
    T≤t ∧ (T:ℝ≥0∞)<a.life ∧ pt (a.η T)∈K ∧
      a.segment T = a.path.through K := by
  have hl : 0<a.life := lt_of_le_of_lt bot_le ht
  have hL := clock_raw_pos_alive hg hW h0 hl
  have htcl := cl_lt_one hg hs hL ht
  have hhit : a.path.run (cl a t)∈K := by rw [run_cl_eq hg hL]; exact hmem
  have hfirst : a.path.firstTime K ≤ cl a t :=
    csInf_le (N6_1C.bdd_first a.path K) (mem_insert_of_mem _ ⟨cl_mem a t,hhit⟩)
  have hp : ¬ Disjoint a.path.trace K := not_disjoint_iff.2 ⟨_,N9_8.run_mem_trace a.path _,hhit⟩
  have hf := first_hits hK hp
  have hfI : a.path.firstTime K∈Ico 0 1 := ⟨N6_1C.firstTime_nonneg a.path K,hfirst.trans_lt htcl⟩
  obtain ⟨u,hu,hcu,hηu⟩ := exists_alive_time_of_run hg hW h0 hl hfI
  have hut : u≤t := by
    by_contra! hn
    have h := cl_strict hg hs hL ht hu hn
    rw [hcu] at h
    exact h.not_ge hfirst
  have hcut : a.segment u = a.path.through K := by
    rw [segment_eq_part_alive hg hL,hcu]
    rfl
  have he := aliveHitN_eq_of_cut (closedHit_valid hK) hg hW h0 hu hp hcut (hut.trans htN)
  intro T
  change T=u at he
  rw [he]
  exact ⟨hut,hu,by rw [←hηu]; exact hf,hcut⟩

end IGBlueprint.Lib.N15_4
