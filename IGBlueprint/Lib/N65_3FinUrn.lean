import IGBlueprint.Lib.N65_3FinUcl
import IGBlueprint.Lib.N65_3FinUct

/-!
# Node 65.3: `RunStep`

`run_germ` (deterministic): the bank of the next level is behind its own joint at the times just before the joint of `d`. There it is ridden at the times in the open half-plane
(`OldStep` at the root words, pushed forward by `PushStep`), and at its contacts common arcs go on (`meet_ae`). So a listed ray follows the opposite bank of `d` up to the joint
(`ride_on`), and through it if common arcs go on there (`KeepJoint`). `runStep_of`: `RunStep` from the inputs of 65.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N65_4Fin (Split Two KeepsAt RayGood Rides val_half lowField germ_symm germ_map run_cts)
open IGBlueprint.Fusion (parentArm)

/-- What is used about one field, for the bank of the colour `s`. -/
structure RunData (z : ℕ → ℂ) (d : Fusion) (s : Side) : Prop where
  two : Two d
  ray : RayGood d.K d.w z d.g
  fine : ∀ i, N28_2Fin.Fine (around hWin (z i)) (halfRay (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g))
  esc : ∀ i, ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g),
    ∀ t ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g), a < t →
      Xr (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g) t ∉ L
  split : ∃ p q χ κ ψ, Split (N65_4Fin.low d) s p q χ κ ψ
  push : ∀ (j : ℕ), ∀ τ ∈ Lv (dual d.K) s.θ (((Fusion.side d).rootWord d.K).outerSteps d.K) (z j) (centeredOut (dual d.K) (lowField d)),
    ∃ i, ∃ τ' ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g),
      Germ (fun r => localCoord (N64_3Fin.outChart d) (Xr (dual d.K) s.θ (((Fusion.side d).rootWord d.K).outerSteps d.K) (z j) (centeredOut (dual d.K) (lowField d)) r))
        (Xr (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g)) τ τ'
  old : ∀ (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split (N65_4Fin.low d) s p q χ κ ψ → ∀ T ∈ Ioo p 1, (parentArm (N65_4Fin.low d) s).run T ∈ half →
    Rides d.K ((Fusion.side d).rootWord d.K) z s (lowField d) (parentArm (N65_4Fin.low d) s) T
  meet : ∀ (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → ∀ (p₁ q₁ : ℝ) (χ₁ κ₁ ψ₁ : ℝ → ℝ), Split (N65_4Fin.low d) s p₁ q₁ χ₁ κ₁ ψ₁ →
    ∀ t ∈ Ioo 0 q, p₁ < t → (parentArm (N65_4Fin.low d) s).run t ∉ half → (parentArm d s).run (χ t) ∈ half → KeepsAt d.K d.w z s d.g (parentArm d s) (χ t)
  leave : ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 → ∃ T ∈ Ioo a b, (parentArm (N65_4Fin.low d) s).run T ∈ half
  loc : ∀ T ∈ Ioo (0 : ℝ) 1, (parentArm d s).run T ∈ half → LocArc (fun r => value ((parentArm d s).run r)) T

variable {z : ℕ → ℂ} {d : Fusion} {s : Side} {p q : ℝ} {χ κ ψ : ℝ → ℝ}

/-- **A listed ray follows the opposite bank up to the joint and through it** (deterministic). -/
theorem run_germ (h : RunData z d s) (he : (Fusion.side d).orient s = .left) (hS : Split d s p q χ κ ψ) (hin : (parentArm d s).run p ∈ half)
    (hJ : KeepsAt d.K d.w z s d.g (parentArm d s) p) : Rides d.K d.w z s d.g (parentArm d s) p := by
  obtain rfl := last_time hS h.two he
  obtain ⟨p₁, q₁, χ₁, κ₁, ψ₁, hS₁⟩ := h.split
  have hN := hS.new
  set X := parentArm d s with hX
  have hcX := (run_cts X).continuousAt (x := p)
  -- a time in the open half-plane, behind the joint of the next level and close to the joint
  obtain ⟨c₀, hc₀, h0⟩ : ∃ c₀ < p, ∀ r ∈ Ioc c₀ p, X.run r ∈ half := by
    obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 (hcX.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hin))
    exact ⟨p - δ, by linarith, fun r hr => h1 (by rw [Real.ball_eq_Ioo]; exact ⟨hr.1, by linarith [hr.2]⟩)⟩
  obtain ⟨c₁, hc₁, h1⟩ : ∃ c₁ ∈ Ico (0 : ℝ) 1, ∀ r ∈ Ioo c₁ 1, c₀ < χ r := by
    obtain ⟨r, h2, h3⟩ := exists_between (show max 0 c₀ < p from max_lt hN.lt' hc₀)
    obtain ⟨c₁, h4, rfl⟩ := hN.surjO (r := r) ⟨(le_max_left _ _).trans_lt h2, h3⟩
    refine ⟨c₁, ⟨h4.1.le, h4.2⟩, fun r hr => ((le_max_right _ _).trans_lt h2).trans ?_⟩
    exact (hN.lt_iff (Ioo_subset_Icc_self h4) ⟨h4.1.le.trans hr.1.le, hr.2.le⟩).2 hr.1
  obtain ⟨t₀, h2, h3⟩ := h.leave (max p₁ c₁) 1 (hS₁.mem.1.le.trans (le_max_left _ _)) (max_lt hS₁.mem.2 hc₁.2) le_rfl
  have a1 : p₁ < t₀ := (le_max_left _ _).trans_lt h2.1
  have a2 : c₁ < t₀ := (le_max_right _ _).trans_lt h2.1
  have a3 : 0 < t₀ := hS₁.mem.1.trans a1
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨a3, h2.2⟩
  have hsub : ∀ r ∈ Ico t₀ 1, r ∈ Ioo (0 : ℝ) 1 := fun r hr => ⟨a3.trans_le hr.1, hr.2⟩
  have hpos : 0 < χ t₀ := (hN.mapsO ht₀).1
  have hlt : χ t₀ < p := (hN.mapsO ht₀).2
  have hXin : ∀ a ∈ Icc (χ t₀) p, X.run a ∈ half := fun a ha => h0 a ⟨(h1 t₀ ⟨a2, h2.2⟩).trans_le ha.1, ha.2⟩
  have hXc : ContinuousOn (fun r => value (X.run r)) (Icc (χ t₀) p) := fun a ha =>
    ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := value) (by
      rw [← (val_half (hXin a ha)).1]; exact SphereRiemann.continuousAt_value _) (run_cts X).continuousAt)
  -- behind the joint of the next level the bank is ridden at the times in the open half-plane
  have hup : ∀ t ∈ Ico t₀ 1, (parentArm (N65_4Fin.low d) s).run t ∈ half → Rides d.K d.w z s d.g X (χ t) := fun t ht hh => by
    obtain ⟨j, τ, hτ, hg⟩ := h.old p₁ q₁ χ₁ κ₁ ψ₁ hS₁ t ⟨a1.trans_le ht.1, ht.2⟩ hh
    obtain ⟨i, τ', hτ', hg'⟩ := h.push j τ hτ
    exact ⟨i, τ', hτ', (germ_symm (hS.up (hsub t ht) hh)).trans ((germ_map hg (localCoord (N64_3Fin.outChart d))).trans hg')⟩
  refine N65_4Fin.ride_on (x := fun r => value (X.run r)) (y := fun i => Xr (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g))
    (B := fun i => Lv (dual d.K) s.θ (d.w.outerSteps d.K) (z i) (centeredOut (dual d.K) d.g)) (c := χ t₀) (U := p)
    (fun i b hb a ha => by obtain ⟨n, hn⟩ := hb; exact ⟨n, ha.trans hn⟩) (fun i => (N43_2Fin.path_of_fine (h.fine i)).op)
    (fun i => N43_2Fin.locArc_of_fine (h.fine i))
    (fun i V hV => h.esc i _ (by
      rintro _ ⟨r, hr, rfl⟩; exact (val_half (hXin r ⟨hr.1, hr.2.trans hV⟩)).2) (isCompact_Icc.image_of_continuousOn (hXc.mono (Icc_subset_Icc le_rfl hV))))
    (fun a ha => h.loc a ⟨hpos.trans_le ha.1, ha.2.trans_lt hS.mem.2⟩ (hXin a ha))
    (fun i j a ha b hb e hc => h.ray.keep i j s a ha b hb e hc) (hup t₀ ⟨le_rfl, h2.2⟩ h3) (fun a ha => ?_) hlt.le
  rcases ha.2.eq_or_lt with rfl | hap
  · exact Or.inr hJ
  obtain ⟨r, hr, rfl⟩ := hN.surjO (r := a) ⟨hpos.trans ha.1, hap⟩
  have hr0 : t₀ < r := (hN.lt_iff (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hr)).1 ha.1
  by_cases hr' : (parentArm (N65_4Fin.low d) s).run r ∈ half
  · exact Or.inl (hup r ⟨hr0.le, hr.2⟩ hr')
  · exact Or.inr (h.meet _ _ χ κ ψ hS p₁ q₁ χ₁ κ₁ ψ₁ hS₁ r hr (a1.trans hr0) hr' (hXin _ ⟨ha.1.le, ha.2⟩))

/-- **The facts about one field**, almost surely. -/
theorem runData_ae (hi : N66_3Fin.Inp) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hz : denseList hWin z) :
    ∀ᵐ g ∂w.field K, ∀ s, RunData z (fusedAt K w g u) s := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have hL := N65_4Fin.lowStep hi.h35
  have hrays : ∀ᵐ g ∂w.field K, ∀ i, ∀ s : Side, N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) ∧
      ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
        ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), a < t → Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) t ∉ L := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    refine ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable (f := centeredOut (dual K))
      (p := fun h => N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.outerSteps K) (z i) h) ∧
        ∀ L ⊆ H, IsCompact L → ∃ a ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) h, a < t →
          Xr (dual K) s.θ (w.outerSteps K) (z i) h t ∉ L) ?_
    rw [N56_9Fin.out_law]
    exact (N43_2Fin.ae_fine_half (θ := s.θ) hk hb (hzH i)).and (N43_2Fin.ae_escape (θ := s.θ) N31_2Fin.n31_2 hk hb (hzH i))
  have hwr : ∀ s : Side, (s.rootWord K).branching K := fun s => (N49_2Fin.word_ok hK).1
  have hleave := hL K w u hK hw hu (fun s' g => ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
    ∃ T ∈ Ioo a b, (parentArm (fusedAt K (s'.rootWord K) g Complex.I) s).run T ∈ half) (N65_4Fin.leaveStep hi K hK)
  have hsplit := hL K w u hK hw hu (fun s' g => ∀ s, ∃ p q χ κ ψ, Split (fusedAt K (s'.rootWord K) g Complex.I) s p q χ κ ψ)
    fun s' => N65_4Fin.splitStep_of hi hL K _ _ hK (hwr s') N65_4Fin.I_up
  have hold := hL K w u hK hw hu (fun s' g => ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split (fusedAt K (s'.rootWord K) g Complex.I) s p q χ κ ψ →
    ∀ T ∈ Ioo p 1, (parentArm (fusedAt K (s'.rootWord K) g Complex.I) s).run T ∈ half →
      Rides K (s'.rootWord K) z s g (parentArm (fusedAt K (s'.rootWord K) g Complex.I) s) T)
    fun s' => N65_4Fin.oldStep_of hi K _ _ hK (hwr s') N65_4Fin.I_up z hz
  filter_upwards [N65_4Fin.two_ae hi hL hK hw hu, N65_4Fin.rayStep K w hK hw z hz, hrays, hsplit, N65_4Fin.pushStep_of hi.h35 K w u hK hw hu z hz, hold,
    meet_ae hi hK hw hu hz, hleave, N65_4Fin.pathStep_of hi K w u hK hw hu] with g h1 h2 h3 h4 h5 h6 h7 h8 h9 s
  exact ⟨h1, h2, fun i => (h3 i s).1, fun i => (h3 i s).2, h4 s, h5 s, h6 s, h7 s, h8 s, h9.loc s⟩

/-- **`RunStep`**, from the inputs of 65.3 (35.3, 47.2, the first clause of 50.2, 63.7). -/
theorem runStep_of (hi : N66_3Fin.Inp) : RunStep := by
  intro hKJ K w u hK hw hu
  obtain ⟨n, hn, -⟩ := exists_list
  filter_upwards [runData_ae hi hK hw hu hn, N65_4Fin.splitStep_of hi (N65_4Fin.lowStep hi.h35) K w u hK hw hu, hKJ K w u hK hw hu _ hn] with g h1 h2 h3
  intro d hg hF hin
  have he : (Fusion.side d).orient (opc d) = .left := by
    show (Fusion.side d).orient (Fusion.side d).opp = _
    cases Fusion.side d <;> rfl
  have hc : col d .left = opc d := by rw [← he]; exact orient_orient _ _
  obtain ⟨p, q, χ, κ, ψ, hS⟩ := h2 (opc d)
  have hR := h1 (opc d)
  have hfa := hR.two.base
  obtain ⟨χ₁, k1⟩ := new_clock hfa hS
  have k2 := hS.old
  rw [he] at k1 k2
  have hpin : (parentArm d (opc d)).run p ∈ half := by
    rw [k1.runR]
    have h4 : (newPart d .left).run 1 = spotOf d .left := (hF .left).fin
    rw [h4]; exact hin .left
  obtain ⟨i, τ, hτ, hG⟩ := run_germ hR he hS hpin (h3 p q χ κ ψ hS hpin)
  have hi' : planeList (n i) ∈ H := N7_3Fin.points_hWin ▸ hn.1 (mem_range_self i)
  have hf := hR.fine i
  rw [← hc] at k1 k2 hpin hτ hG hf
  exact crosses_germ hu (hF .left) k1 k2 hpin hi' hf hτ hG

end IGBlueprint.Lib.N65_3Fin
