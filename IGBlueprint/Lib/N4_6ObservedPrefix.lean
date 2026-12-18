import IGBlueprint.Lib.N4_6LaunchPrefix
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N4_6FutureMap
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6CommonPrefix

/-! An observed compact continuation lying strictly before the selected
receiving edge guarantees that the physical first-edge graph extends past
the prescribed proper original-clock point. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ObservedPrefix

open IGBlueprint IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N4_6LaunchPrefix IGBlueprint.Lib.N4_6Lifted
open IGBlueprint.Lib.N4_6FutureMap IGBlueprint.Lib.N4_6ClockAlive
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6CommonPrefix
open IGBlueprint.Lib.N4_5ZF (par par_lt tm tm_par tm_strictMonoOn raw_par)
open IGBlueprint.Lib.N4_5B IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N17_2Chart IGBlueprint.Lib.StrongMarkov

theorem observed_prefix {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {N : Nest} (hN : N.valid) {L : Launch} (hL : L.valid N)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) (hsa : IGBlueprint.Lib.N2_8.SimpleStage a)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    (hbl : b.life = a.life-t)
    (hshift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = a.W (t+u)-a.W t)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < b.life)
    {P : SphereMap}
    (hPc : ContinuousOn P (closure (onSphere N.outer.inside)))
    (hPm : MapsTo P (closure (onSphere N.outer.inside)) (closure (onSphere C.inside)))
    (hEq : EqOn (a.zipChart t ∘ L.embed) (A.f ∘ P) (closure (onSphere N.outer.inside)))
    (havoid : ∀ u ∈ Icc 0 T, pt (b.η u) ∉ L.embed '' N.inner.edge.trace) :
    ∃ e ∈ Icc (cl a (t+T)) 1, a.path.run '' Icc (cl a t) e ⊆ A.neighborhood C ∧
      (L.segment N b.path).map P = A.piece C a.path (cl a t) e := by
  have hZ := IGBlueprint.Lib.N4_6PostPhys.zipChart_geom ha hWa ha0 ht0 ht
  have hla : 0 < a.life := zero_le.trans_lt ht
  have hLa := clock_raw_pos_alive ha hWa ha0 hla
  have hts : ((t+T : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [ENNReal.coe_add,add_comm]
    exact lt_tsub_iff_right.1 (hbl ▸ hT)
  have hcl := cl_strict ha hsa hLa ht hts (lt_add_of_pos_right t hT0)
  have hclT := cl_lt_one ha hsa hLa hts
  have hc := injOn_run_before_end ha hWa ha0 hla hsa
  have hci := cl_mem a t
  have hct := cl_mem a (t+T)
  have hfuture : a.future t = a.path.part (cl a t) 1 := by
    have hh : 0 < N1_1.Lc a.path := by rw [path_eq_raw (good_of_generated ha)]; exact Lc_ofRaw_pos hLa
    change a.path.after (a.segment t) = _
    rw [segment_eq_part_alive ha hLa]
    exact after_part hh hci
  have hraw : Curve.ofRaw (raw b) = b.path := (path_eq_raw (good_of_generated hb)).symm
  have hp (u : unitInterval) : raw b u ∈ closure half := N3_2.trace_raw hb
    (by rw [N4_7Dim.trace_ofRaw]; exact mem_range_self u)
  have hmap : (Curve.ofRaw (raw b)).map (a.zipChart t) = a.path.part (cl a t) 1 := by
    rw [hraw,← future_eq_map ha hb hWa hWb ha0 hb0 ht0 ht hbl hshift,hfuture]
  let D := a.path.part (cl a t) 1
  have hnon : ¬ D.trace.Subsingleton := by
    rw [N15_1.trace_part a.path hci.1 hci.2 le_rfl]
    intro hn
    have ht' : cl a t ∈ Icc (cl a t) 1 := ⟨le_rfl,hci.2⟩
    have hT' : cl a (t+T) ∈ Icc (cl a t) 1 := ⟨hcl.le,hct.2⟩
    have ee := hn (mem_image_of_mem _ ht') (mem_image_of_mem _ hT')
    exact hcl.ne (hc ⟨hci.1,hcl.trans hclT⟩ ⟨hct.1,hclT⟩ ee)
  have hLz : 0 < Curve.clock (comp (a.zipChart t) (raw b) hZ.1 hp) 1 := by
    apply clock_pos_of_nonsingleton
    rw [← map_ofRaw isClosed_closure.isCompact hp hZ.1,hmap]
    exact hnon
  have hLc : 0 < Curve.clock (partP a.path (cl a t) 1) 1 := by
    apply clock_pos_of_nonsingleton
    rw [← part_eq]
    exact hnon
  have hstart : (Curve.ofRaw (raw b)).start = pt 0 := by rw [hraw]; exact N4_3Start.path_start hb
  obtain ⟨α,hα,hαend,e,he,hInside,hPiece,hMem⟩ :=
    launch_segment_prefix hA hN hL hPc hPm hZ.1 hEq hp hstart hci hmap hLz hLc
  have hsafe (u : unitInterval) (hu : u ≤ par T) : raw b u ∉ L.embed '' N.inner.edge.trace := by
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu (par_lt T)
    have htime : tm u ≤ T := by
      rw [← tm_par T]
      exact tm_strictMonoOn.monotoneOn ⟨u.2.1,hu1⟩ ⟨(par T).2.1,par_lt T⟩ hu
    have hpar : par (tm u) = u := by
      apply Subtype.ext
      exact tm_strictMonoOn.injOn ⟨(par (tm u)).2.1,par_lt _⟩ ⟨u.2.1,hu1⟩ (tm_par _)
    rw [← hpar,raw_par hb]
    exact havoid (tm u) ⟨bot_le,htime⟩
  have hcut : par T ≤ α := by
    by_contra! hn
    rcases hαend with h | h
    · exact hsafe α hn.le h
    · rw [h] at hn
      exact hn.not_ge (par T).2.2
  have hVisit := hMem (par T) hcut
  rw [raw_par hb,IGBlueprint.Lib.N4_6PathTip.tip_eq_before ha hb hWa hWb ha0 hb0 ht0 hbl hshift hT,
    ← run_cl_eq ha hLa] at hVisit
  obtain ⟨z,hz,hze⟩ := hVisit
  have hTe : cl a (t+T) ≤ e := by
    by_contra! hn
    have hze' := hc ⟨hci.1.trans hz.1,hz.2.trans_lt (hn.trans hclT)⟩ ⟨hct.1,hclT⟩ hze
    exact hn.not_ge (hze'.symm ▸ hz.2)
  exact ⟨e,⟨hTe,he.2⟩,hInside,by rw [← hraw]; exact hPiece⟩

end IGBlueprint.Lib.N4_6ObservedPrefix
