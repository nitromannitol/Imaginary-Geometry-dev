import IGBlueprint.Lib.N65_4FinSte
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N65_3FinRid

/-!
# Node 65.4: `StemStep` from `RideStep`

`Early X f ρ`: the start of the curve `X` is the function `f` on `[0,ρ]`, up to a change of the clock. The start of the bank and the start of the closed ray from
`-1/u` are the same function (64.3). `stemStep_of`: `StemStep` from `RideStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_3Fin (rest fits before_mem root_arm)
open IGBlueprint.Lib.N64_3Fin (outChart rootArr)

local notation "I" => unitInterval

/-! ### Starts of curves -/

/-- The start of the curve `X` is the function `f` on `[0,ρ]`, up to a change of the clock. -/
def Early (X : Curve) (f : ℝ → Sph) (ρ : ℝ) : Prop := ∃ α : ℝ → ℝ, ContinuousOn α (Icc 0 ρ) ∧ MonotoneOn α (Icc 0 ρ) ∧ α 0 = 0 ∧
  MapsTo α (Icc 0 ρ) I ∧ ∀ r ∈ Icc 0 ρ, X.run (α r) = f r

namespace Early

variable {X Y : Curve} {f : ℝ → Sph} {ρ ρ' T : ℝ}

theorem self (X : Curve) : Early X X.run 1 := ⟨id, continuousOn_id, monotoneOn_id, rfl, fun _ h => h, fun _ _ => rfl⟩

theorem mono (h : Early X f ρ) (hρ : ρ' ≤ ρ) : Early X f ρ' := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := h
  have hs : Icc 0 ρ' ⊆ Icc 0 ρ := Icc_subset_Icc_right hρ
  exact ⟨α, h1.mono hs, h2.mono hs, h3, h4.mono_left hs, fun r hr => h5 r (hs hr)⟩

theorem congr (h : Early X f ρ) {f' : ℝ → Sph} (e : ∀ r ∈ Icc 0 ρ, f r = f' r) : Early X f' ρ := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := h
  exact ⟨α, h1, h2, h3, h4, fun r hr => (h5 r hr).trans (e r hr)⟩

theorem map (h : Early X f ρ) {F : SphereMap} (hF : ContinuousOn F X.trace) : Early (X.map F) (F ∘ f) ρ := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := h
  have hc : ContinuousOn (F ∘ X.run) I := hF.comp (run_c X).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hc
  have hr : ∀ u ∈ I, (X.map F).run (φ u) = F (X.run u) := hφ.run
  exact ⟨φ ∘ α, hφ.cont.comp h1 h4, hφ.mono.comp h2 h4, by rw [Function.comp_apply, h3, hφ.zero], hφ.maps.comp h4, fun r hr' => by
    rw [Function.comp_apply, hr _ (h4 hr'), h5 r hr']; rfl⟩

theorem head (hT : T ∈ I) (h : Early (X.part 0 T) f ρ) : Early X f ρ := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun r => T * α r, continuousOn_const.mul h1, fun a ha b hb hab => mul_le_mul_of_nonneg_left (h2 ha hb hab) hT.1, by simp [h3],
    fun r hr => unitInterval.mul_mem hT (h4 hr), fun r hr => by rw [← N48_3Fin.part_run X hT (h4 hr), h5 r hr]⟩

theorem cut (hT : T ∈ Ioc (0 : ℝ) 1) (hρ : 0 < ρ) (h : Early X f ρ) : ∃ ρ' ∈ Ioc 0 ρ, Early (X.part 0 T) f ρ' := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := h
  have h6 := h1 0 ⟨le_rfl, hρ.le⟩
  obtain ⟨δ, hδ, h7⟩ := Metric.continuousWithinAt_iff.1 h6 T hT.1
  refine ⟨min ρ (δ / 2), ⟨lt_min hρ (by linarith), min_le_left _ _⟩, fun r => α r / T, ?_⟩
  have hs : Icc 0 (min ρ (δ / 2)) ⊆ Icc 0 ρ := Icc_subset_Icc_right (min_le_left _ _)
  have h8 : ∀ r ∈ Icc 0 (min ρ (δ / 2)), α r / T ∈ I := fun r hr => by
    have := h7 (hs hr) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right ρ (δ / 2)])
    rw [h3, Real.dist_eq, abs_lt] at this
    exact ⟨div_nonneg (h4 (hs hr)).1 hT.1.le, (div_le_one hT.1).2 (by linarith [this.2])⟩
  refine ⟨(h1.mono hs).div_const T, fun a ha b hb hab => div_le_div_of_nonneg_right (h2 (hs ha) (hs hb) hab) hT.1.le, by simp [h3], h8, fun r hr => ?_⟩
  rw [N48_3Fin.part_run X (Ioc_subset_Icc_self hT) (h8 r hr), mul_div_cancel₀ _ hT.1.ne', h5 r (hs hr)]

theorem eq (hρ : 0 ≤ ρ) (h : Early X f ρ) (h' : Early Y f ρ) : ∃ t ∈ I, ∃ t' ∈ I, X.part 0 t = Y.part 0 t' ∧ X.run t = f ρ ∧ X.run 0 = f 0 := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨β, k1, k2, k3, k4, k5⟩ := h'
  have hρ' : ρ ∈ Icc 0 ρ := ⟨hρ, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 ρ := ⟨le_rfl, hρ⟩
  refine ⟨α ρ, h4 hρ', β ρ, k4 hρ', ?_, h5 ρ hρ', by rw [← h5 0 h0, h3]⟩
  have e1 := N47_2Fin.part_of hρ h1 h2 h5
  have e2 := N47_2Fin.part_of hρ k1 k2 k5
  rw [h3] at e1; rw [k3] at e2
  exact e1.trans e2.symm

end Early

/-! ### The start of the bank -/

variable {d : Fusion}

theorem arm_join (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (s : Side) :
    parentArm d s = ((newPart d ((Fusion.side d).orient s)).map (coverOut d.u)).join (oldOut d s) ∧
      ((newPart d ((Fusion.side d).orient s)).map (coverOut d.u)).finish = (oldOut d s).start := by
  have hf := fits hu h hR ((Fusion.side d).orient s)
  have hab := hf.fin.trans hf.start.symm
  have hc := out_joined hu h hR s
  rw [joined_eq, N7_3Fin.trace_join hab] at hc
  refine ⟨?_, ?_⟩
  · show (joined d s).map (coverOut d.u) = _
    rw [joined_eq]
    exact N63_6Fin.map_joinK ((N37_3.isCompact_trace _).union (N37_3.isCompact_trace _)) hab subset_union_left subset_union_right hc
  · exact (N7_4Fin.map_facts' (hc.mono subset_union_left)).2.1.trans ((congrArg _ hab).trans (N7_4Fin.map_facts' (hc.mono subset_union_right)).1.symm)

/-- The start of the bank, in terms of the bank at the root. -/
theorem bank_early (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (s : Side) :
    ∃ ρ > 0, Early (parentArm d s) (fun r => outChart d (coverOut Complex.I ((intrinsic d s).run r))) ρ := by
  obtain ⟨e1, e2, -⟩ := new_out hu h hR s
  obtain ⟨j1, j2⟩ := arm_join hu h hR s
  obtain ⟨θ, hθ, j3, -⟩ := N60_4Fin.join_split j2
  have hb := before_mem h ((Fusion.side d).orient s)
  have h1 : Early (rootedArm d ((Fusion.side d).orient s)) ((Fusion.side d).toRight ∘ (intrinsic d s).run) 1 := by
    have := (Early.self (intrinsic d s)).map (F := (Fusion.side d).toRight) (N1_1.iso_toRight _).continuous.continuousOn
    rwa [show (intrinsic d s) = intrinsic d ((Fusion.side d).orient ((Fusion.side d).orient s)) by rw [N65_3Fin.orient_orient]] at this ⊢
  obtain ⟨ρ, hρ, h2⟩ := h1.cut ⟨hb.1, hb.2⟩ one_pos
  refine ⟨ρ, hρ.1, ?_⟩
  have h3 := Early.map (X := newArm d.K s (Fusion.side d) (Fusion.unsigned d)) h2 e2
  rw [← e1, ← j3, ← j1] at h3
  refine (h3.head hθ).congr fun r _ => ?_
  show exchange (Fusion.chart d (coverOut Complex.I ((Fusion.side d).toRight ((Fusion.side d).toRight ((intrinsic d s).run r))))) = _
  rw [N1_1.toRight_invol]; rfl

/-- **The bank and the closed ray have a common start.** -/
theorem common_start {s : Side} (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (hcov : ContinuousOn (coverOut Complex.I) (intrinsic d s).trace)
    (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) {a : Curve} {Y : Curve}
    (ha : ((intrinsic d s).map (coverOut Complex.I)).through (frontier half) = a) (hcl : a.trace ⊆ closure half) (hY : (a.map (outChart d)).Prefix Y) :
    ∃ t ∈ I, ∃ t' ∈ I, (parentArm d s).part 0 t = Y.part 0 t' ∧ (parentArm d s).run t ≠ (parentArm d s).run 0 := by
  obtain ⟨-, -, -, c4, c5, -⟩ := N64_3Fin.chartStep d hC
  obtain ⟨r1, r2, r3, r4⟩ := hR s
  obtain ⟨ρ₁, hρ₁, E1⟩ := bank_early hu h hR s
  have hF : IsClosed (frontier half : Set Sph) := isClosed_frontier
  -- the image of the root bank
  have hne : ∀ r ∈ Ioc (0 : ℝ) 1, (intrinsic d s).run r ≠ pt 0 := fun r hr e =>
    hr.1.ne' (r1 ⟨hr.1.le, hr.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans r2.symm))
  have hst : ((intrinsic d s).map (coverOut Complex.I)).run 0 = pt Complex.I := by
    refine (N7_4Fin.map_facts' hcov).1.trans ?_
    rw [show (intrinsic d s).run 0 = pt 0 from r2]; exact N65_2Fin.out_zero
  have hI : pt Complex.I ∈ half := ⟨_, N65_2Fin.I_mem, rfl⟩
  set A := (intrinsic d s).map (coverOut Complex.I) with hA
  have hT : A.firstTime (frontier half) ∈ Ioc (0 : ℝ) 1 := by
    have h1 : A.run 1 ∈ frontier half := by
      have : A.run 1 = coverOut Complex.I ((intrinsic d s).run 1) := (N7_4Fin.map_facts' hcov).2.1
      rw [this, show (intrinsic d s).run 1 = pole from r3, out_pole N65_2Fin.I_mem]; exact N17_2Far.pole_mem_frontier
    have h2 := N64_4Fin.firstTime_mem A (frontier half)
    refine ⟨lt_of_le_of_ne h2.1 fun e => ?_, h2.2⟩
    have h3 := N64_4Fin.firstTime_run hF ⟨zero_le_one, le_rfl⟩ h1
    rw [← e, hst] at h3
    exact half_not_front h3 hI
  obtain ⟨ρ₂, hρ₂, h2⟩ := ((Early.self (intrinsic d s)).map hcov).cut hT one_pos
  rw [show A.part 0 (A.firstTime (frontier half)) = a from ha] at h2
  obtain ⟨y, hy, hy'⟩ := hY
  have E2 := ((hy'.symm ▸ h2.map (c4.mono hcl) : Early (Y.part 0 y) _ ρ₂)).head hy
  -- a small time at which the image has left its start
  have hsm : ∃ ρ₃ > 0, ∀ r ∈ Icc 0 ρ₃, coverOut Complex.I ((intrinsic d s).run r) ∈ half := by
    have hc : ContinuousOn (fun r => coverOut Complex.I ((intrinsic d s).run r)) I := hcov.comp (run_c _).continuousOn fun t ht => ⟨t, ht, rfl⟩
    have h0 : coverOut Complex.I ((intrinsic d s).run 0) ∈ half := by
      rw [show (intrinsic d s).run 0 = pt 0 from r2, N65_2Fin.out_zero]; exact hI
    obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 (hc 0 ⟨le_rfl, zero_le_one⟩ (N17_2Far.isOpen_half.mem_nhds h0))
    refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun r hr => h4 ⟨?_, hr.1, hr.2.trans (min_le_right _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_left (δ / 2) 1]
  obtain ⟨ρ₃, hρ₃, h3⟩ := hsm
  set ρ := min (min ρ₁ ρ₂) (min ρ₃ 1) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ₁ hρ₂.1) (lt_min hρ₃ one_pos)
  have hρI : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ0, (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨t, ht, t', ht', p1, p2, p3⟩ := Early.eq hρ0.le (E1.mono ((min_le_left _ _).trans (min_le_left _ _))) (E2.mono ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨t, ht, t', ht', p1, ?_⟩
  rw [p2, p3]
  intro e
  have hρ3 : ρ ∈ Icc 0 ρ₃ := ⟨hρ0.le, (min_le_right _ _).trans (min_le_left _ _)⟩
  have e1 := c5.2.2.1.injOn (h3 ρ hρ3) (h3 0 ⟨le_rfl, hρ₃.le⟩) e
  have e2 : coverDisk Complex.I ((intrinsic d s).run ρ) = coverDisk Complex.I ((intrinsic d s).run 0) := N64_6Fin.out_injective N65_2Fin.I_mem e1
  rw [show (intrinsic d s).run 0 = pt 0 from r2, show coverDisk Complex.I (pt 0) = pt 0 from ite_eq_left rfl] at e2
  exact N57_2Fin.cov_ne _ (hne ρ hρI) e2

/-! ### The step -/

theorem list_with {u : ℂ} (hu : u ∈ H) : ∃ z : ℕ → ℂ, denseList hWin z ∧ z 0 = -u⁻¹ := by
  have hiu : -u⁻¹ ∈ points hWin := N57_2Fin.neg_inv_mem hu
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z := N43_1Fin.exists_dense hWin ⟨_, hiu⟩
  refine ⟨fun n => Nat.casesOn n (-u⁻¹) z, ⟨?_, hz.2.trans (closure_mono ?_)⟩, rfl⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hiu
    | succ n => exact hz.1 ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩

/-- The root banks are continuous below the cover. -/
theorem root_cover (h35 : N47_2Fin.Open35_3) (h57 : N57_2Fin.Statement) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ e, ContinuousOn (coverOut Complex.I) (intrinsic (fusedAt K w g u) e).trace := by
  refine N65_3Fin.root_law h35 hK hw hu (p := fun s h => ∀ e, ContinuousOn (coverOut Complex.I) (N57_2Fin.rootBanks K s Complex.I h e).trace) fun s => ?_
  obtain ⟨hE, hL, -⟩ := ((h57 K hK).1 s Complex.I N65_2Fin.I_mem).1
  have h5 : ∀ᵐ g ∂(s.rootLaw K).map (rootSigned K 0),
      N57_2Fin.properShape K (s.rootWord K) (-Complex.I⁻¹) g (N57_2Fin.geometricBanks K (s.rootWord K) (-Complex.I⁻¹) g) := by
    rw [hL.2]; exact hE.1.2.2.mono fun g hg => hg.1
  filter_upwards [ae_of_ae_map hL.1 h5] with h hh e
  have h6 := N63_7Fin.out_cont (v := -Complex.I⁻¹) (by rw [Complex.inv_I, neg_neg]; exact N65_2Fin.I_mem) hh.2.2.2.2.2.1 e
  have e0 : -Complex.I⁻¹ = Complex.I := by rw [Complex.inv_I, neg_neg]
  show ContinuousOn (coverOut Complex.I) (N57_2Fin.geometricBanks K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h) e).trace
  rw [e0] at h6 ⊢; exact h6

/-- **`StemStep` from `RideStep`.** -/
theorem stemStep_of (hi : N66_3Fin.Inp) (hR : RideStep) : StemStep := by
  intro K w u hK hw hu
  obtain ⟨z, hz, hz0⟩ := list_with hu
  have h60 : N60_1Fin.Statement := N60_1Fin.n60_1_of hi.h35 hi.h47
  have hst := fun t : Side => N57_2Fin.avg_ae hi.h35 hK hw hu (R := fun s h => (N64_4Fin.arr K s t (rootSigned K 0 h)).stem = (rootArr K s (t.θ + π) h).stem ∧
    ((N57_2Fin.rootBanks K s Complex.I h t).map (coverOut Complex.I)).through (frontier half) = (rootArr K s (t.θ + π) h).stem) fun s =>
      (N65_3Fin.stem_eq hi.h57 hK s t).and (N64_3Fin.stemStep (N64_3Fin.rootStem_of hi.h57) K s t hK)
  filter_upwards [hR K w u hK hw hu z hz, rayStep K w hK hw z hz, hi.h645 K w u hK hw hu, N65_3Fin.rootStep hi.h35 hi.h57 K w u hK hw hu,
    ae_all_iff.2 hst, ae_all_iff.2 fun t : Side => N65_3Fin.stem_rides hi.h35 hi.h57 h60 hi.h63 hK hw hu t, N51_1Fin.Krn.tgt_ae hi.h35 hK hw hu,
    root_cover hi.h35 hi.h57 hK hw hu] with g h1 h2 h3 h4 h5 h6 h7 h8 s
  obtain ⟨a1, -, i, a3, -⟩ := h6 s
  have hG := h2.good 0 s
  rw [hz0] at hG
  obtain ⟨t, ht, t', ht', b1, b2⟩ := common_start (d := fusedAt K w g u) hu h3 h4 (h8 s) h7.ck ((h5 s).2.trans (h5 s).1.symm) a1
    (StrongMarkov.prefix_trans a3 ((stem_clock hG).2.2.2 i))
  have hE := endStep (fusedAt K w g u) hu h3 h4 s
  have hfin : (parentArm (fusedAt K w g u) s).run 1 ∉ half := by
    rw [show (parentArm (fusedAt K w g u) s).run 1 = pole from hE.2.1]; exact half_not_front N17_2Far.pole_mem_frontier
  have key := stem_from (i := 0) (z := z) (s := s) (hz.1 ⟨0, rfl⟩) h2 (h1 s) hfin ht ht' (by rw [hz0]; exact b1) b2
  rw [key, hz0]
  show _ = halfPath (dual K) (s.θ + π - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)
  rw [add_sub_cancel_right]

end IGBlueprint.Lib.N65_4Fin
