import IGBlueprint.Lib.N65_4FinISpl

/-!
# Node 65.4, `RideStep`: a change of list, and the joint

`relist`: near each time a ray from a fixed point runs along a ray of any dense list (`rayStep` for the list with this point in front). `jointStep_of`: `JointStep` from 65.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N65_3Fin (rest spotOf col fits)
open IGBlueprint.Lib.N67_1Fin (Pic)

/-- The list `z` with the point `v` in front. -/
def front (v : ℂ) (z : ℕ → ℂ) : ℕ → ℂ := fun n => Nat.casesOn n v z

theorem front_dense {v : ℂ} (hv : v ∈ H) {z : ℕ → ℂ} (hz : denseList hWin z) : denseList hWin (front v z) := by
  refine ⟨?_, hz.2.trans (closure_mono ?_)⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact N7_3Fin.points_hWin ▸ hv
    | succ n => exact hz.1 (mem_range_self n)
  · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩

/-- Rays of the outward field are fine. -/
theorem ray_fine {K : ℝ} {w : Word} (hK : narrow K) (_hw : w.branching K) {v : ℂ} (θ : ℝ) :
    ∀ᵐ g ∂w.field K, v ∈ H → N28_2Fin.Fine (around hWin v) (halfRay (dual K) θ (w.outerSteps K) v (centeredOut (dual K) g)) := by
  by_cases hv : v ∈ H
  · refine (ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable (f := centeredOut (dual K))
      (p := fun h => N28_2Fin.Fine (around hWin v) (halfRay (dual K) θ (w.outerSteps K) v h)) ?_).mono fun g h _ => h
    rw [N56_9Fin.out_law]
    exact N43_2Fin.ae_fine_half (N47_2Fin.dual_flowing hK.1) (N47_2Fin.outerSteps_valid K w) hv
  · exact ae_of_all _ fun g h => absurd h hv

/-- **A change of list.** -/
theorem relist {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) {v : ℂ} (hv : v ∈ H) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) v (centeredOut (dual K) g),
      ∃ i, ∃ τ' ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
        Germ (Xr (dual K) s.θ (w.outerSteps K) v (centeredOut (dual K) g)) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) τ τ' := by
  have hf := ae_all_iff.2 fun s : Side => ray_fine (v := v) hK hw s.θ
  filter_upwards [rayStep K w hK hw (front v z) (front_dense hv hz), hf] with g h1 h2' s τ hτ
  have h2 := fun s => h2' s hv
  have hne : Xr (dual K) s.θ (w.outerSteps K) v (centeredOut (dual K) g) τ ≠ v := by
    rw [show Xr (dual K) s.θ (w.outerSteps K) v (centeredOut (dual K) g) τ = _ from (N43_1Fin.ray_pos_eq (k := dual K) (θ := s.θ) (h2 s) hτ).symm]
    exact N28_2Fin.Fine.ray_ne (h2 s) hτ (dual K) s.θ
  obtain ⟨j, hj, τ', hτ', -, hg⟩ := h1.short 0 s τ hτ {v}ᶜ (isOpen_compl_singleton.mem_nhds hne)
  cases j with
  | zero => exact absurd rfl hj
  | succ i => exact ⟨i, τ', hτ', hg⟩

/-- **Whole turns of the angle do not change the ray.** -/
theorem half_turned {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (θ : ℝ) (m : ℤ) {v : ℂ} (hv : v ∈ H) :
    ∀ᵐ h ∂b.law, ∀ τ ∈ Lv k (θ + m * fullTurn) b v h, τ ∈ Lv k θ b v h ∧ Germ (Xr k (θ + m * fullTurn) b v h) (Xr k θ b v h) τ τ := by
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion (N28_4Fin.sd k) F := (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  have h1 := N43_2Fin.copy_plane (ι := Bool) hk hF hb (fun _ => v) (fun i => if i then θ + m * fullTurn else θ) (fun _ => hv) (Q := univ)
    (ae_of_all _ fun _ => mem_univ _)
  filter_upwards [h1, N43_2Fin.ae_fine_half (θ := θ + m * fullTurn) hk hb hv] with h h2 h3 τ hτ
  obtain ⟨n, hn⟩ := N43_2Fin.before_exit hv h3 hτ
  obtain ⟨g, -, -, h5⟩ := h2 n
  obtain ⟨w1, a1⟩ := hn n le_rfl
  obtain ⟨T, hT, b1, b2, b3⟩ := h5 true w1
  obtain ⟨T', hT', c1, c2, c3⟩ := h5 false w1
  simp only [ite_true] at hT b1 b2 b3
  simp only [Bool.false_eq_true, ite_false] at hT' c1 c2 c3
  have e : N28_4Fin.ln F (θ + m * fullTurn) v g = N28_4Fin.ln F θ v g := by
    show N28_4Fin.ln F _ v g = N28_4Fin.ln F _ v g
    unfold N28_4Fin.ln
    rw [show fullTurn = 2 * π from rfl, N29_11Fin.ray_turn hk]
  have e' : ∀ t, N28_4Fin.ln F (θ + m * fullTurn) v g t = N28_4Fin.ln F θ v g t := fun t => congrFun e t
  have hTT : T = T' := by
    rcases lt_trichotomy T T' with h6 | h6 | h6
    · exact absurd (by rw [b3 T le_rfl, e', ← c3 T h6.le]; exact c1 T h6) b2
    · exact h6
    · exact absurd (by rw [c3 T' le_rfl, ← e', ← b3 T' h6.le]; exact b1 T' h6) c2
  subst hTT
  have hlt := a1 T b2
  refine ⟨?_, N43_2Fin.germ_of_eq ((gt_mem_nhds hlt).mono fun r hr => ?_)⟩
  · obtain ⟨n', hn'⟩ := hT'
    exact ⟨n', hlt.le.trans hn'⟩
  · rw [b3 r (le_of_lt hr), e', c3 r (le_of_lt hr)]

/-! ### Curves -/

theorem val_cts {X : Curve} {a c : ℝ} (h : ∀ r ∈ Icc a c, X.run r ≠ pole) : ContinuousOn (fun r => value (X.run r)) (Icc a c) := fun r hr =>
  ((N4_5.continuousAt_value (h r hr)).comp (run_cts X).continuousAt).continuousWithinAt

/-- **Near an inner time in the half-plane the image of the bank is an arc.** -/
theorem Facts.loc {d : Fusion} (h : Facts d) (s : Side) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (hin : (parentArm d s).run T ∈ half) :
    LocArc (fun r => value ((parentArm d s).run r)) T := by
  obtain ⟨φ, hφ, hφs⟩ := h.clock s
  have hk := pic_trk hφ hφs le_rfl one_pos le_rfl
  rw [hφ.zero, hφ.one] at hk
  obtain ⟨t, ht, rfl⟩ := hk.surjO hT
  set J := joined d s
  have hJ := (joined_bank h.pos h.glue h.rooted s).1
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj h.pos (bank_ne h.pos h.glue h.rooted s t ⟨ht.1, ht.2.le⟩)
  obtain ⟨δ, hδ, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem ((run_cts J).continuousAt.preimage_mem_nhds hO) (Ioo_mem_nhds ht.1 ht.2))
  rw [Real.closedBall_eq_Icc] at h1
  have hsub : Icc (t - δ) (t + δ) ⊆ Icc 0 1 := fun r hr => Ioo_subset_Icc_self (h1 hr).2
  have m1 : t - δ ∈ Icc (t - δ) (t + δ) := ⟨le_rfl, by linarith⟩
  have m2 : t + δ ∈ Icc (t - δ) (t + δ) := ⟨by linarith, le_rfl⟩
  have hk' := hk.sub (hsub m1) (hsub m2) (by linarith)
  have hN : Ioo (φ (t - δ)) (φ (t + δ)) ∈ 𝓝 (φ t) :=
    Ioo_mem_nhds (hφs (hsub m1) (Ioo_subset_Icc_self ht) (by linarith)) (hφs (Ioo_subset_Icc_self ht) (hsub m2) (by linarith))
  obtain ⟨η, hη, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hN ((run_cts (parentArm d s)).continuousAt.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hin)))
  rw [Real.closedBall_eq_Icc] at h2
  refine ⟨η, hη, val_cts fun r hr => N59_1Fin.half_ne (h2 hr).2, fun x hx y hy e => ?_⟩
  have e1 : (parentArm d s).run x = (parentArm d s).run y := by
    rw [← (val_half (h2 hx).2).1, ← (val_half (h2 hy).2).1]; exact congrArg pt e
  obtain ⟨a, ha, rfl⟩ := hk'.surj (Ioo_subset_Icc_self (h2 hx).1)
  obtain ⟨b, hb, rfl⟩ := hk'.surj (Ioo_subset_Icc_self (h2 hy).1)
  rw [show (parentArm d s).run (φ a) = _ from hφ.run a (hsub ha), show (parentArm d s).run (φ b) = _ from hφ.run b (hsub hb)] at e1
  rw [hJ (hsub ha) (hsub hb) (hi (h1 ha).1 (h1 hb).1 e1)]

/-- The points of an arc are finite. -/
theorem arc_fin {α : ℝ → ℂ} {a c : ℝ} (hac : a ≤ c) (hα : ContinuousOn α (Icc a c)) : ∀ p ∈ (N28_2Fin.arc α a c).trace, p ≠ pole := by
  intro p hp
  have hF : ContinuousOn (fun r : ℝ => pt (α (a + (c - a) * r))) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn
    (hα.comp (by fun_prop) fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩)
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hF
  rw [show (N28_2Fin.arc α a c).trace = _ from hκ.trace] at hp
  obtain ⟨r, -, rfl⟩ := hp
  exact OnePoint.coe_ne_infty _

/-- **A common arc on both sides of a time**, from equal pieces. -/
theorem germ_of_pieces {X : Curve} {y : ℝ → ℂ} {a t c α β γ : ℝ} (ha : 0 ≤ a) (hat : a < t) (htc : t < c) (hc : c ≤ 1) (hαβ : α < β) (hβγ : β < γ)
    (hy : ContinuousOn y (Icc α γ)) (hyi : InjOn y (Icc α γ)) (hX : LocArc (fun r => value (X.run r)) t)
    (e1 : X.part a t = N28_2Fin.arc y α β) (e2 : X.part t c = N28_2Fin.arc y β γ) : Germ (fun r => value (X.run r)) y t β := by
  have c1 := hy.mono (Icc_subset_Icc le_rfl hβγ.le)
  have c2 := hy.mono (Icc_subset_Icc hαβ.le le_rfl)
  have f1 : ∀ r ∈ Icc a t, X.run r ≠ pole := fun r hr => arc_fin hαβ.le c1 _ (by
    rw [← e1, N15_1.trace_part X ha hat.le (htc.le.trans hc)]; exact ⟨r, hr, rfl⟩)
  have f2 : ∀ r ∈ Icc t c, X.run r ≠ pole := fun r hr => arc_fin hβγ.le c2 _ (by
    rw [← e2, N15_1.trace_part X (ha.trans hat.le) htc.le hc]; exact ⟨r, hr, rfl⟩)
  rw [part_arc hat.le f1] at e1
  rw [part_arc htc.le f2] at e2
  have hyl : LocArc y β := ⟨min (β - α) (γ - β), lt_min (by linarith) (by linarith),
    hy.mono (Icc_subset_Icc (by linarith [min_le_left (β - α) (γ - β)]) (by linarith [min_le_right (β - α) (γ - β)])),
    hyi.mono (Icc_subset_Icc (by linarith [min_le_left (β - α) (γ - β)]) (by linarith [min_le_right (β - α) (γ - β)]))⟩
  exact germ_of_co (.of_arc hX hyl htc hβγ (val_cts f2) c2 e2) (.of_arc hX.neg hyl.neg (neg_lt_neg hat) (neg_lt_neg hαβ)
    (N28_2Fin.contOn_neg (val_cts f1)) (N28_2Fin.contOn_neg c1) (N28_2Fin.arc_neg hat.le hαβ.le (val_cts f1) c1 e1))

/-- **`JointStep`** from 65.3. -/
theorem jointStep_of (hi : N66_3Fin.Inp) (h65 : N65_3Fin.Statement) : JointStep := by
  intro K w u hK hw hu z hz
  have hk := N47_2Fin.dual_flowing hK.1
  have hbv := N47_2Fin.outerSteps_valid K w
  have hre : ∀ᵐ g ∂w.field K, ∀ i, planeList i ∈ H → ∀ s : Side, ∀ m : ℤ, ∀ τ ∈ Lv (dual K) (s.θ + m * fullTurn) (w.outerSteps K) (planeList i) (centeredOut (dual K) g),
      ∃ j, ∃ τ' ∈ Lv (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g),
        Germ (Xr (dual K) (s.θ + m * fullTurn) (w.outerSteps K) (planeList i) (centeredOut (dual K) g))
          (Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) τ τ' := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hv : planeList i ∈ H
    · have h1 : ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ m : ℤ, ∀ τ ∈ Lv (dual K) (s.θ + m * fullTurn) (w.outerSteps K) (planeList i) (centeredOut (dual K) g),
          τ ∈ Lv (dual K) s.θ (w.outerSteps K) (planeList i) (centeredOut (dual K) g) ∧
          Germ (Xr (dual K) (s.θ + m * fullTurn) (w.outerSteps K) (planeList i) (centeredOut (dual K) g))
            (Xr (dual K) s.θ (w.outerSteps K) (planeList i) (centeredOut (dual K) g)) τ τ := by
        refine ae_all_iff.2 fun s => ae_all_iff.2 fun m => ?_
        have h2 := half_turned hk hbv s.θ m hv
        rw [← N56_9Fin.out_law] at h2
        exact ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h2
      filter_upwards [relist hK hw hv hz, h1] with g g1 g2 _ s m τ hτ
      obtain ⟨g3, g4⟩ := g2 s m τ hτ
      obtain ⟨j, τ', hτ', g5⟩ := g1 s τ g3
      exact ⟨j, τ', hτ', g4.trans g5⟩
    · exact ae_of_all _ fun g h => absurd h hv
  filter_upwards [facts_ae hi hK hw hu, h65 K w u hK hw hu, hre, ae_all_iff.2 fun i => ae_all_iff.2 fun s : Side => ae_all_iff.2 fun m : ℤ =>
    ray_fine (v := planeList i) hK hw (s.θ + m * fullTurn)] with g ⟨h, _⟩ h1 h2 h4
  intro d s p q χ κ ψ hS
  obtain ⟨φ, t, hφ, hφs, ht, rfl, hrt⟩ := hS.mark
  obtain ⟨hin, i, j, t', hz', -, e1, ht', α, β, γ, hαβ, hβγ, hI, hcts, hinj, -, -, e2, p₁, hp₁, q₁, hq₁, e3, e4, -⟩ := h1 ((Fusion.side d).orient s)
  have es : (Fusion.side d).orient ((Fusion.side d).orient s) = s := N65_3Fin.orient_orient _ _
  rw [es] at e1 e3 e4 hI hcts hinj e2
  have hJ := (joined_bank h.pos h.glue h.rooted s).1
  obtain rfl : t' = t := hJ (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self ht) (e1.trans hrt.symm)
  have hf := h4 i s j hz'
  have hpos : ∀ r ∈ Icc α γ, (Passage.ray hWin (planeList i) (halfRay (dual K) (s.θ + j * fullTurn) (w.outerSteps K) (planeList i) (centeredOut (dual K) g))
      (dual K) (s.θ + j * fullTurn)).pos r = Xr (dual K) (s.θ + j * fullTurn) (w.outerSteps K) (planeList i) (centeredOut (dual K) g) r := fun r hr =>
    N43_1Fin.ray_pos_eq hf (hI hr)
  have hT : φ t' ∈ Ioo (0 : ℝ) 1 := hS.mem
  have hXin : (parentArm d s).run (φ t') ∈ half := by
    rw [show (parentArm d s).run (φ t') = _ from hφ.run t' (Ioo_subset_Icc_self ht), e1]; exact hin
  have hg := germ_of_pieces (X := parentArm d s) (a := φ p₁) (c := φ q₁) (hφ.mem ⟨hp₁.1.le, hp₁.2.le.trans ht.2.le⟩).1
    (hφs ⟨hp₁.1.le, hp₁.2.le.trans ht.2.le⟩ (Ioo_subset_Icc_self ht) hp₁.2) (hφs (Ioo_subset_Icc_self ht) ⟨ht.1.le.trans hq₁.1.le, hq₁.2.le⟩ hq₁.1)
    (hφ.mem ⟨ht.1.le.trans hq₁.1.le, hq₁.2.le⟩).2 hαβ hβγ hcts hinj (h.loc s hT hXin) ((hφ.part _ _ hp₁.1.le hp₁.2.le ht.2.le).trans e3)
    ((hφ.part _ _ ht.1.le hq₁.1.le hq₁.2.le).trans e4)
  have hβ : β ∈ Icc α γ := ⟨hαβ.le, hβγ.le⟩
  obtain ⟨j', τ', hτ', hg'⟩ := h2 i hz' s j β (hI hβ)
  refine ⟨j', τ', hτ', (hg.trans (N43_2Fin.germ_of_eq ?_)).trans hg'⟩
  filter_upwards [Icc_mem_nhds hαβ hβγ] with r hr using hpos r hr

end IGBlueprint.Lib.N65_4Fin
