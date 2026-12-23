import IGBlueprint.Lib.N64_6FinFot
import IGBlueprint.Lib.N64_6FinNea

/-!
# Node 64.6: the older birth is off the opposite side

If `rMinus` lay on the opposite old side, it would be a contact of the old band. So the end of the past would cut the past at each late time `t`. Given the path
up to `t` these cuts are seen from a null set of the circle (`Pcc`, `pcc_null`), and by 61.2 the last chart does not end in a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N51_1Fin.Tre (KK Ck)
open IGBlueprint.Lib.N61_2Fin (Near ang ang_pos pos hd_real KK_real ang_diff kern null_fib ae_fib Lst)
open IGBlueprint.Fusion (closingSegment)

variable {d : Fusion} {K : ℝ} {w : Word} {u : ℂ} {r r' : Radial}

/-- **The older birth on the opposite side is a contact of the old band.** -/
theorem birth_contact (h : glue d) (hG : N60_4Fin.Good d) (hf : (Fusion.past d).finish ∈ half) (hz : rMinus d ∈ (Z d).trace) :
    rMinus d ∈ (oldBanks d).contacts ∧ rMinus d ≠ rPlus d ∧ rMinus d ≠ pole ∧ coverIn d.u (rMinus d) = (Fusion.past d).finish := by
  obtain ⟨-, -, ⟨-, -, -, l4, l5, -, -, l8, -⟩, -⟩ := h
  have hcov : coverIn d.u (rMinus d) = (Fusion.past d).finish := hG.turn.2.2.1.1.2
  have hside : rMinus d ∈ (oldBanks d (Fusion.side d)).trace := by
    rw [l8, N7_3Fin.trace_join (l4.trans l5.symm)]
    exact Or.inl (l4 ▸ N47_2Fin.run_mem _ N47_2Fin.mem1)
  exact ⟨N47_2Fin.contact_of hside hz (by cases Fusion.side d <;> decide), hG.turn.2.2.2.2.2.2.1,
    fun e => pole_out hG (by rw [← e, hcov]; exact hf), hcov⟩

/-- The accesses at the time `t` over the cuts of the path. -/
def Pcc (u : ℂ) (r : Radial) (t : ℝ≥0) : Set Sph := {z | ∃ θ : ℝ, z = cpt θ ∧ toH u (r.inv t (cis θ)) ∈ half ∧
  Piv ((r.arc t).map (diskToHalf u)) (toH u (r.inv t (cis θ)))}

theorem pcc_congr {t : ℝ≥0} (h : ∀ s ≤ t, r.W s = r'.W s) : Pcc u r t = Pcc u r' t := by
  have h1 : r.inv t = r'.inv t := N23_1.radialInv_eq_of_prefix fun s hs => h s hs
  have h2 : r.arc t = r'.arc t := N61_2Fin.arcW_congr h
  unfold Pcc
  rw [h1, h2]

/-- **These accesses are null** when the cuts have null preimage on the line. -/
theorem pcc_null (t : ℝ≥0) (hS : volume {x : ℝ | KK u r.W t (realPt x) ∈ half ∧ Piv ((r.arc t).map (diskToHalf u)) (KK u r.W t (realPt x))} = 0) :
    circleNull (Pcc u r t) := by
  set S := {x : ℝ | KK u r.W t (realPt x) ∈ half ∧ Piv ((r.arc t).map (diskToHalf u)) (KK u r.W t (realPt x))} with hSd
  have hsub : {θ : ℝ | cpt θ ∈ Pcc u r t} ⊆ ⋃ n : ℤ, ({r.W t + n * (2 * π)} ∪ (fun x => r.W t + ang Complex.I x + n * (2 * π)) '' S) := by
    rintro θ ⟨θ', he, hA⟩
    rw [← OnePoint.coe_injective he] at hA
    set φ := toIcoMod Real.two_pi_pos 0 (θ - r.W t) with hφ
    set n := toIcoDiv Real.two_pi_pos 0 (θ - r.W t) with hn
    have hm : φ ∈ Ico 0 (2 * π) := by have := toIcoMod_mem_Ico Real.two_pi_pos 0 (θ - r.W t); rwa [zero_add] at this
    have hθ : θ = r.W t + φ + n * (2 * π) := by
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (θ - r.W t)
      rw [← hφ, ← hn, zsmul_eq_mul] at this; linarith
    refine mem_iUnion.2 ⟨n, ?_⟩
    rcases hm.1.eq_or_lt with h0 | h0
    · left; rw [mem_singleton_iff, hθ, ← h0, add_zero]
    · right
      have hφm : φ ∈ Ioo 0 (2 * π) := ⟨h0, hm.2⟩
      refine ⟨pos Complex.I φ, ?_, by show r.W t + ang _ _ + _ = θ; rw [ang_pos N51_1Fin.Tre.I_mem hφm, hθ]⟩
      have hcis : cis (r.W t + φ) = cis θ := by
        rw [hθ]; unfold cis
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-n, by push_cast; ring⟩
      show KK u r.W t (realPt _) ∈ half ∧ Piv _ (KK u r.W t (realPt _))
      rw [KK_real, ang_pos N51_1Fin.Tre.I_mem hφm, hcis]
      exact hA
  refine measure_mono_null hsub (measure_iUnion_null fun n => measure_union_null (measure_singleton _) ?_)
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ hS
  exact (((ang_diff N51_1Fin.Tre.I_mem).const_add _).add_const _).differentiableOn

/-- **The end of the past as an access at an earlier time.** -/
theorem end_access (hW : Whole r) (hA : N23_1Fin.AllGen r.W) {t T : ℝ≥0} (ht : t < T) (hf : ((r.rest t).arc (T - t)).finish ∈ unitCircle)
    (h1 : toH u (r.tip T) ∈ half) (h2 : Piv ((r.arc t).map (diskToHalf u)) (toH u (r.tip T))) : ((r.rest t).arc (T - t)).finish ∈ Pcc u r t := by
  have hW' : Whole (r.rest t) := N61_2Fin.whole_rest hW hA t
  rw [hW'.arc_finish] at hf ⊢
  obtain ⟨z, hz, he⟩ := hf
  obtain ⟨θ, rfl⟩ := N49_3Fin.exists_cis (mem_sphere_zero_iff_norm.1 hz)
  have h3 : r.tip T = r.inv t ((r.rest t).tip (T - t)) := by
    have h2 := RadSew.radialTip_add hA.cont (s := t) (r := T - t) (hW.gen t).1 (hW'.gen (T - t)).1
    rw [add_tsub_cancel_of_le ht.le] at h2
    exact h2
  rw [← OnePoint.coe_injective he] at h3
  rw [h3] at h1 h2
  exact ⟨θ, he.symm, h1, h2⟩

theorem past_finish (hW : Whole (Fusion.r d)) (hu : d.u ∈ H) : (Fusion.past d).finish = toH d.u ((Fusion.r d).tip (Fusion.time d)) := by
  show (((Fusion.r d).arc _).map (diskToHalf d.u)).finish = _
  rw [show (((Fusion.r d).arc (Fusion.time d)).map (diskToHalf d.u)).finish = diskToHalf d.u ((Fusion.r d).arc _).finish from
    N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf d.u hu) _, hW.arc_finish]; rfl

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The older birth is off the opposite side.** -/
theorem birth_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h645 : Open64_5) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, rMinus (fusedAt K w g u) ∉ (Z (fusedAt K w g u)).trace := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨ε, hε, hgood⟩ := N61_2Fin.good_ae h35 hK hw hu
  have hlen : (w.circular K u).data ≠ [] := by simp [Word.circular]
  have hoff := N51_1Fin.circ_off w K u
  have hL := late_ae h35 h47 hK hw hu
  have key : ∀ q : ℚ, ∀ᵐ g ∂w.field K, ¬ (Near (w.circular K u) (N33_1Rep.radialTarget K w u g) (q : ℝ).toNNReal ∧
      (Fusion.past (fusedAt K w g u)).finish ∈ half ∧ Piv (cutAt (fusedAt K w g u) (q : ℝ).toNNReal) (Fusion.past (fusedAt K w g u)).finish) := fun q => by
    set t := (q : ℝ).toNNReal with ht
    obtain ⟨κ, hκ, hx⟩ := kern (N61_2Fin.landStep N61_2Fin.wordStep N61_2Fin.jumpStep N61_2Fin.moveStep) N61_2Fin.markovStep h35 hK hw hu t
    have hpast : AEMeasurable (fun g => Fusion.past (fusedAt K w g u)) (w.field K) := (N51_1Fin.Tre.pth_of h35 hK hw hu).arc hu
    have hy := N1_1.measurable_finish.comp_aemeasurable hpast
    refine null_fib hκ ((near_meas h35 hK hw hu t).inter ((hy.nullMeasurableSet_preimage N64_3Fin.half_meas).inter
      (um_piv.pre ((cutAt_meas h35 hK hw hu t).prodMk hy)))) ?_
    filter_upwards [hx, ae_fib hκ hgood, ae_fib hκ hL] with x ⟨h1, W₀, h2⟩ h3 h4
    set r₀ : Radial := ⟨W₀, fun _ => W₀, ⊤⟩
    have h5 := h1 (if circleNull (Pcc u r₀ t) then Pcc u r₀ t else ∅) (by split_ifs with h; exacts [h, by simp [circleNull]])
    filter_upwards [h2, h3, h4, h5] with g g2 ⟨hR, hV, hC, hG⟩ g4 g5 ⟨hN, hH, hP⟩
    have hLs : Lst K w u g t := ⟨hN.2.2.1, N61_2Fin.nearStep _ _ q hlen hoff (fun t => ((N21_1Pair.ordered_cut_iff _ _ _).1 (hG.cut t).ord).1) hR hC hN⟩
    have e : Pcc u (N33_1Rep.radialTarget K w u g) t = Pcc u r₀ t := pcc_congr g2
    have hck : Ck u (N33_1Rep.radialTarget K w u g).W t := ⟨hu, hR.whole.cont, hR.whole.gen t⟩
    have h6 : circleNull (Pcc u (N33_1Rep.radialTarget K w u g) t) :=
      pcc_null t (cut_null g4 hN.2.1 hck.extended (dom_off hR.whole hR.gen hu le_rfl))
    rw [e] at h6
    refine g5 hLs ?_
    rw [ite_eq_left h6, ← e]
    obtain ⟨-, -, g', hLd⟩ := hLs
    obtain ⟨ψ, hψ, -⟩ := hLd.jump
    have hfin := past_finish (d := fusedAt K w g u) hR.whole hu
    rw [hfin] at hH hP
    exact end_access hR.whole hR.gen hN.2.1 (by
      show (closingSegment (fusedAt K w g u) _).finish ∈ unitCircle
      rw [hψ]; exact N61_2Fin.cpt_mem _) hH hP
  filter_upwards [hgood, hL, h645 K w u hK hw hu, (N61_2Fin.n61_2_of h35 K w u hK hw hu).1, ae_all_iff.2 key] with g ⟨hR, _, _, _⟩ hG hg ⟨hf, _⟩ hk hz
  obtain ⟨h1, h2, h3, h4⟩ := birth_contact hg hG.good hf hz
  obtain ⟨t₀, ht₀, h5⟩ := piv_of_contact hG.good hg.2.2.1.1 h1 h2 h3
  obtain ⟨s, hs, hs1, hs2⟩ := N61_2Fin.tendStep _ _ hR
  obtain ⟨q, hq1, hq2, hq3⟩ := hs2 _ (max_lt hs ht₀)
  refine hk q ⟨hs1 _ ((le_max_left _ _).trans_lt hq1) hq2 hq3, hf, ?_⟩
  rw [← h4]; exact h5 _ ⟨(le_max_right _ _).trans_lt hq1, hq2⟩

end IGBlueprint.Lib.N64_6Fin
