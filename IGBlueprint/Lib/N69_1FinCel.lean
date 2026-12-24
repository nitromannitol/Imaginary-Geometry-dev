import IGBlueprint.Lib.N69_1FinPas
import IGBlueprint.Lib.N69_1FinGeo
import IGBlueprint.Lib.N69_1FinDns
import IGBlueprint.Lib.N50_1Fin
import IGBlueprint.Lib.N50_2FinNvb
import IGBlueprint.Lib.N64_6FinDsk

/-!
# Node 69.1: step `CellStep`

`cellStep_of`: for almost every field, all gaps before the boundary have at once a cell with good programs. Input: 42.2 (in the step itself: 66.3).
A gap before a common interior contact has no point of the line on its sides, so its cell can be taken with the data `wallB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (planOf hitTurn logG mv)
open IGBlueprint.Lib.N57_2Fin (Jc Gc Gd crit_field good_of)
open IGBlueprint.Lib.N47_2Fin (edge_times across_sub open_sub disk_ne)

variable {D : HitBook} {K : ℝ} {u : ℂ} {w : Word} {Z : BankPair} {X : Curve} {C : Chamber} {d : RoundCell} {x : Sph} {F F' : SphereMap}

/-! ### The data `wallB` -/

theorem wall_inh (hK : narrow K) {c : RoundCell} (hb : c.b = wallB K) (hg : c.genuine u = ∅) : c.inherits K w u := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  have hv : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ c.b.changes → c.b.value x = -s.sign * lam K := fun s x hx hn => by
    rw [hb] at hn ⊢; exact N50_1Fin.outerStep K hK.1 s x hx hn
  refine N47_4Fin.inh_mk hK0 (hb ▸ N42_3Fin.outer_valid) (by rw [hg]; simp) (fun x hx => absurd (hg ▸ hx) (notMem_empty x)) (fun s x hx hn _ => hv s x hx hn)
    fun s x hx hn => ?_
  rw [hv s x hx hn]
  have h1 : s.sign * (-s.sign * lam K) = -lam K := by cases s <;> simp [Side.sign]
  rw [h1]
  refine ⟨?_, le_rfl⟩
  unfold crit
  nlinarith [hK.1]

/-- The graph of the word of `wallB` is the critical one. -/
theorem wall_graph (hK : narrow K) : ∀ᵐ h ∂Jc K, jointGraph ((K, (wallB K).innerWord K), h) = Gc K h := by
  have hI : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
  let c : RoundCell := ⟨fun _ => pt 0, fun _ _ => 0, wallB K⟩
  have h0 : (pt 0 : Sph) ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  have hg : c.genuine Complex.I = ∅ := by
    have e : {x : ℝ | c.chart Complex.I (realPt x) ∈ frontier half} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      disjoint_left.1 (disjoint_frontier_iff_isOpen.2 N1_1.isOpen_half) hx (N64_6Fin.out_half hI h0)
    unfold RoundCell.genuine; rw [e, interior_empty]
  exact (crit_field hK (wall_inh (w := Word.bare) hK rfl hg) hg).2

/-! ### The same programs for maps which agree on the half-plane -/

theorem plan_congr (e : EqOn F F' half) (q : HitProgram) : planOf q D F = planOf q D F' := by
  have h : ∀ l, logG F l = logG F' l := fun l => funext fun z => e ⟨_, (mv l z).2, rfl⟩
  have h2 : ∀ A θ, hitTurn F A θ = hitTurn F' A θ := fun A θ => by unfold hitTurn; simp only [h]
  unfold planOf; simp only [h2]

theorem chart_congr (hF : Chart F) (e : EqOn F F' (closure half)) : Chart F' := by
  have e' := e.mono subset_closure
  refine ⟨hF.cont.congr e.symm, hF.inj.congr e', hF.maps.congr e', e'.image_eq ▸ hF.opn, fun x hx => ?_⟩
  rw [← e hx.1, ← e'.image_eq]; exact hF.off x hx

theorem good_congr (hK : narrow K) (hF : Chart F) (e : EqOn F F' (closure half)) {Q : HField → Prop} {h : HField} (hf : Fine D K Q F h) : GapGood D K F' h := by
  have hF' := chart_congr hF e
  have e' := e.mono subset_closure
  have hP : ∀ q ∈ Pool, Prg K (planOf q D F') (centeredOut (dual K) h) := fun q hq => plan_congr (D := D) e' q ▸ hf.2.1 q hq
  have hr : ∀ q ∈ Pool, runG D K F' q h = runG D K F q h := fun q hq => by
    obtain ⟨N, a1, a2, a3⟩ := run_at hK.1 hF (hf.2.1 q hq)
    obtain ⟨M, b1, b2, b3⟩ := run_at hK.1 hF' (hP q hq)
    rw [← plan_congr (D := D) e' q] at b1 b2 b3
    have hE : N = M := le_antisymm (not_lt.1 fun h' => a3 M h' b2) (not_lt.1 fun h' => b3 N h' a2)
    rw [a1, b1, hE]
  have hw : ∀ q ∈ Pool, wayG D K F' q h = wayG D K F q h := fun q hq => by unfold wayG; rw [hr q hq]
  have hf1 := hf.1
  refine ⟨fun q hq => hr q hq ▸ hf1.done q hq, fun q hq => hw q hq ▸ hf1.simple q hq, fun q hq => hw q hq ▸ hf1.start q hq, fun q hq => hw q hq ▸ hf1.finish q hq,
    fun q hq => hw q hq ▸ hf1.chord q hq, hf1.half, fun q hq θ i l ht hd => same_prg hK.1 hF' hq hP ht hd, hf1.dense.trans (closure_mono ?_)⟩
  refine iUnion₂_subset fun q hq => ?_
  have h1 : q ∈ Fresh D F' := by unfold Fresh at hq ⊢; rw [← e'.image_eq]; exact hq
  have h2 : q ∈ Pool := ⟨hq.1.1, hq.1.2.1⟩
  rw [← hw q h2]
  exact subset_iUnion₂ (s := fun q (_ : q ∈ Fresh D F') => (wayG D K F' q h).trace) q h1

/-! ### Gaps before the boundary -/

/-- The sides of a gap before a common interior contact are in the half-plane. -/
theorem side_half (h : Z.encloses X) (hx : x ∈ commonInterior Z) (hC : Before Z C x) (hf : Z.fits C d.f) {r : ℝ} (hr : r ≠ 0) : d.f (realPt r) ∈ half := by
  obtain ⟨s, hs⟩ : ∃ s : Side, r ∈ s.ray := N9_3Fin.sign_pos_or hr
  have hb := ord_bk h.1
  have h1 : d.f (realPt r) ∈ (Z.across C s).openTrace := by rw [← hf.2 s]; exact ⟨_, ⟨r, hs, rfl⟩, rfl⟩
  have h2 := across_sub hC.1 (open_sub _ h1)
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hb.simple s) hC.1
  rw [e3] at h1
  obtain ⟨t, ht, e4⟩ := h1
  have htI : t ∈ unitInterval := ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩
  have hC' := (before_iff h.1 hx.1.1).1 hC
  refine bank_half h hx h2 ?_ fun h0 => ?_
  · refine hC'.2.trans ((hb.prec (s := s) h2 (by rw [← e2]; exact ⟨e, he, rfl⟩)).1 ?_)
    rw [← e4, ← e2]
    exact (N47_2Fin.prec_iff (hb.simple s) htI he).2 ht.2.le
  · have := hb.simple s htI ⟨le_rfl, zero_le_one⟩ (e4.trans h0)
    rw [this] at ht; exact absurd ht.1 (not_lt.2 hl.1)

theorem gen_empty (hu : u ∈ H) (h : Z.encloses X) (hx : x ∈ commonInterior Z) (hC : Before Z C x) (hf : Z.fits C d.f) : (d.projected u).genuine u = ∅ := by
  have h1 : {r : ℝ | (d.projected u).chart u (realPt r) ∈ frontier half} ⊆ {0} := fun r hr => by
    by_contra hn
    exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 N1_1.isOpen_half) hr (N64_6Fin.out_half hu (N57_2Fin.cov_disc u (side_half h hx hC hf hn)))
  exact subset_eq_empty (interior_mono h1) (interior_singleton 0)

/-- The map of a code is the map of the cell into the disk. -/
theorem Gp.same_cov {n : ℕ} {y : Cx} (h : Gp u Z X C n d) (hy : Crl u (Z .left) (Z .right) n y) : EqOn (Fy y) (coverDisk u ∘ d.f) (closure half) := by
  have h1 : EqOn (Fy y) (coverDisk u ∘ d.f) half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hy.Fy_pt hz, Function.comp_apply, h.val (subset_closure hz), h.coord hy hz]
  exact h1.of_subset_closure hy.chart.cont (h.cont.comp h.fit.1.1.1.2 fun p hp => h.cl_img ▸ ⟨p, hp, rfl⟩) subset_closure subset_rfl

theorem isComp_sub {A B : Set Sph} (h : IsComp A B) : B ⊆ A := by
  obtain ⟨x, -, rfl⟩ := h; exact connectedComponentIn_subset _ _

/-- **All gaps at once have good cells.** -/
theorem cellStep_of (h42 : Open42_2) : CellStep := by
  intro h66 _ D K w u Q _ hK hw hu hQ
  have hprob : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  obtain ⟨⟨l1, l2, l3⟩, ⟨κ, hG, hκ⟩, -⟩ := h66 K w u hK hw hu
  have T := ae_all_iff.2 fun n => typ_step (D := D) h42 hK hu l1 l2 hG (Q := fun h => Q h ∧ jointGraph ((K, (wallB K).innerWord K), h) = Gc K h) (hQ.and (wall_graph hK)) n
  filter_upwards [T, l3, ae_of_ae_map l1 hκ] with g t ⟨sh, _⟩ ⟨e, he⟩ x hx C hC
  obtain ⟨hv, hl⟩ := he.1.1 C hC.1
  have ho := sh.2.2.2.2
  have hg := gen_empty hu ho.1 hx hC hv.1
  have hgood := good_of hK hv.2.2.2.1 hg hl (he.2.2.1.mono fun g h => h C hC.1)
  have gp : Gp u (geometricBanks K w u g) (fullLift K w u g) C (sInf {i | pt (planeList i) ∈ C.U}) (e C) :=
    ⟨ho.1.1, sh.1.2.1, ho.1.2.2.2 C hC.1, hC.1, ho.2.1.mono (N47_2Fin.disk_closed hC.1), ho.2.2.1.mono (subset_biUnion_of_mem (u := fun C : Chamber => C.U) hC.1),
      fun x hx hn => (isComp_sub (ho.2.2.2.1 C hC.1) hn).2 ⟨x, N47_2Fin.front_rim hC.1 hx, rfl⟩, rfl, hv.1, hv.2.1, hv.2.2.1.1⟩
  obtain ⟨y, hy, hf, hp⟩ := t _ C (e C) ⟨gp, hv.2.2.2.2.1, hgood⟩
  refine ⟨⟨(e C).f, (e C).turn, wallB K⟩, ⟨hv.1, hv.2.1, hv.2.2.1, wall_inh hK rfl hg, hv.2.2.2.2⟩, ?_, rfl, good_congr hK hy.chart (gp.same_cov hy) hf, hf.2.2.1.1⟩
  exact hp.trans (congrArg (fun c : Curve => c.map ((e C).f ∘ exchange)) hf.2.2.1.2.symm)

end IGBlueprint.Lib.N69_1Fin
