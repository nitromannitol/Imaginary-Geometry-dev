import IGBlueprint.Lib.N79_1FedPckDefs
import IGBlueprint.Lib.N79_1FedPckLoc
import IGBlueprint.Lib.N79_1FedPckIso
import IGBlueprint.Lib.N79_1FedPckSgn
import IGBlueprint.Lib.N79_1CovHlf

/-!
# Node 79.1: the pocket theorem

`pocketGates : PocketGates`. At a contact `Y` where the data have no jump they are a constant between the critical heights near `Y`. By `cover_times` the line has near `Y` a
common arc with a line from a rational point near `Y`. The latter, up to its exit from a small half disc, has the gates of a line for constant data (`ae_loc`); they
pass to the first line (`gates_transfer`); the side of the foot is `foot_side`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (limL limR)
open IGBlueprint.Lib.N62_6Fin (chd)
open IGBlueprint.Lib.N62_7Fin (Clk)

local notation "I" => unitInterval

theorem disc_out (x r : ℝ) : N79_1Cov.discOut x r = outD (-x) r := by
  unfold N79_1Cov.discOut outD
  congr 3
  ext ζ
  rw [Complex.ofReal_neg, ← sub_eq_add_neg]

theorem time_in {χ : ℝ → ℝ} (hχ : Clk χ) {u τ : ℝ} (huI : u ∈ Icc (0:ℝ) 1) (hu : χ u = τ) (hτ : τ ∈ Ioo (0:ℝ) 1) : u ∈ Ioo (0:ℝ) 1 := by
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨lt_of_le_of_ne huI.1 fun e => ?_, lt_of_le_of_ne huI.2 fun e => ?_⟩
  · obtain ⟨w, hw, h⟩ := hχ.surj h0I
    have h1 : χ 0 ≤ 0 := (hχ.mono h0I hw hw.1).trans h.le
    have h2 : χ 0 = τ := (congrArg χ e).trans hu
    linarith [hτ.1]
  · obtain ⟨w, hw, h⟩ := hχ.surj h1I
    have h1 : 1 ≤ χ 1 := h.symm.le.trans (hχ.mono hw h1I hw.2)
    have h2 : χ 1 = τ := (congrArg χ e.symm).trans hu
    linarith [hτ.2]

/-- From a gate without a side to a gate of the pocket theorem. -/
theorem gate_make {C c : Curve} {N : Set ℝ} {x Y ρ : ℝ} (hCc : C = c.map (translate (x:ℂ))) (hc : c.Simple) (hc0 : c.run 0 = pt 0) (hcd : N5_2.CompletionData c)
    {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (hY : C.run τ = realPt Y) (hρ : 0 < ρ) :
    ∃ ρ' > 0, ∀ L : Curve, L.trace ⊆ closure half → ∀ f : ℝ, f ∉ N → ∀ S : Set ℝ, S ⊆ I → HasGate C.trace (C.run '' S) L.run Y ρ' f →
      ∃ a t s, Gate C L N Y ρ a t s f ∧ s ∈ S ∧ (τ < s → 0 < (f - Y) * (Y - x)) ∧ (s < τ → (f - Y) * (Y - x) < 0) := by
  obtain ⟨χ, hχ, hχr⟩ := N62_7Fin.map_clock hc (F := translate (x : ℂ)) (N5_2.continuous_translate _).continuousOn
  rw [← hCc] at hχr
  have hχs := clk_strict (D := fun u => translate (x:ℂ) (c.run u)) hχ hχr fun a ha b hb e => hc ha hb (trn_inj x e)
  have hct : C.trace = translate (x:ℂ) '' c.trace := by rw [hCc]; exact N62_6Fin.trace_map' (N5_2.continuous_translate _).continuousOn
  obtain ⟨u, huI, hu⟩ := hχ.surj (Ioo_subset_Icc_self hτ)
  have hcu : c.run u = realPt (Y - x) := by
    refine trn_inj x ?_
    rw [← hχr u huI, hu, hY, trn_real, sub_add_cancel]
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hu0 := time_in hχ huI hu hτ
  have hy0 : Y - x ≠ 0 := fun e => by
    have h1 : c.run u = c.run 0 := by rw [hcu, e, hc0]; simp [realPt]
    exact hu0.1.ne' (hc huI h0I h1)
  obtain ⟨δ, hδ, H⟩ := foot_side hcd hu0 hy0 hcu
  refine ⟨min ρ δ, lt_min hρ hδ, fun L hLh f hf S hS g => ?_⟩
  obtain ⟨a, t, g0, g1, g2, g3, g4, g5, ⟨s, hs, g6⟩, g7, g8⟩ := g
  obtain ⟨r, hrI, hr⟩ := hχ.surj (hS hs)
  have hb : ∀ {q}, q ∈ pt '' ball (Y:ℂ) (min ρ δ) → q ∈ pt '' ball (Y:ℂ) ρ := fun h => image_mono (ball_subset_ball (min_le_left _ _)) h
  have hfd : |f - Y| < δ := by
    obtain ⟨ζ, hζ, h⟩ := g8 a ⟨g0, g1.le⟩
    rw [g3] at h
    have : ζ = (f:ℂ) := OnePoint.coe_injective h
    rw [this, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hζ
    exact hζ.trans_le (min_le_right _ _)
  -- back to the root
  have hback : ∀ q : Sph, translate (x:ℂ) (translate ((-x:ℝ):ℂ) q) = q := fun q => by
    rw [trn_comp, neg_add_cancel]
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => show pt (w + ((0:ℝ):ℂ)) = pt w; simp
  have hoff : ∀ q, q ∉ C.trace → translate ((-x:ℝ):ℂ) q ∉ c.trace := fun q hq h => hq (by rw [hct]; exact ⟨_, h, hback q⟩)
  obtain ⟨k1, k2⟩ := H (fun w => translate ((-x:ℝ):ℂ) (L.run w)) a t (f - x) r ((N5_2.continuous_translate _).comp (N62_6Fin.run_c L)).continuousOn
    (fun w hw => N5_2L.translate_closure (Complex.ofReal_im (-x)) (hLh ⟨w, hw, rfl⟩)) g0 g1 g2.le
    (by show translate ((-x:ℝ):ℂ) (L.run a) = _; rw [g3, trn_real, sub_eq_add_neg]) (by rw [sub_sub_sub_cancel_right]; exact hfd) (hoff _ g4)
    (fun w hw => ⟨trn_half _ (g5 w hw).1, hoff _ (g5 w hw).2⟩) hrI
    (by refine trn_inj x ?_; show translate (x:ℂ) (translate ((-x:ℝ):ℂ) (L.run t)) = _; rw [hback, ← hχr r hrI, hr]; exact g6.symm) (trn_half _ g7)
  rw [sub_sub_sub_cancel_right] at k1 k2
  refine ⟨a, t, s, ⟨g0, g1, g2, g3, hf, fun w hw => g5 w hw, g6.symm, fun w hw => hb (g8 w hw)⟩, hs, fun h => k1 ?_, fun h => k2 ?_⟩
  · exact (hχs.lt_iff_lt huI hrI).1 (by rw [hu, hr]; exact h)
  · exact (hχs.lt_iff_lt hrI huI).1 (by rw [hu, hr]; exact h)

/-- **The pocket theorem.** -/
theorem pocketGates : PocketGates := by
  intro k hk b hb x θ hw N D hN hDc hDd hDN
  have : Countable D := hDc.to_subtype
  have he : DenseRange (Subtype.val : D → ℝ) := hDd.denseRange_val
  have heN : ∀ i : D, (i:ℝ) ∉ N := fun i => disjoint_left.1 hDN i.2
  -- the gates near all rational points
  have h1 : ∀ᵐ h ∂b.law, ∀ v r : ℚ, 0 < (r:ℝ) → |limR b.value v + θ * chi k| < lam k →
      (∀ y : ℝ, |y - v| < 2 * r → y ∉ b.changes → b.value y = limR b.value v) →
      Loc ((b.line k v θ h).through (outD (-v) r)) (fun i : {i : D // |(i:ℝ) + -(v:ℝ)| < r} => (b.line k (i.1:ℝ) θ h).through (outD (-v) r)) N := by
    refine ae_all_iff.2 fun v => ae_all_iff.2 fun r => ?_
    by_cases hc : 0 < (r:ℝ) ∧ |limR b.value v + θ * chi k| < lam k ∧ ∀ y : ℝ, |y - v| < 2 * r → y ∉ b.changes → b.value y = limR b.value v
    · filter_upwards [ae_loc he hk hb hc.2.1 hc.1 (by linarith [hc.1] : (r:ℝ) < 2 * r) hc.2.2 hN heN] with h h1 _ _ _
      exact h1
    · exact Eventually.of_forall fun h a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [h1, N79_1Cov.ae_full hk hb hw, N79_1Cov.cover_times hk hb hw, ae_all_iff.2 fun i : D => N79Edges.ae_start_trace hk.1 hb i θ] with h H1 H2 H3 H4
  obtain ⟨hCs, hcs, hc0, hcd, -, hcon, -, -⟩ := H2
  intro τ hτ Y hY hLR ρ hρ
  set c := chd b k x θ h with hc
  have hCc : b.line k x θ h = c.map (translate (x:ℂ)) := N62_6Fin.line_chd b k x θ h
  -- the data are good at `Y`
  have hG : N79_1Cov.Good b k θ Y := by
    obtain ⟨χ, hχ, hχr⟩ := N62_7Fin.map_clock hcs (F := translate (x : ℂ)) (N5_2.continuous_translate _).continuousOn
    rw [← hCc] at hχr
    obtain ⟨u, huI, hu⟩ := hχ.surj (Ioo_subset_Icc_self hτ)
    have hcu : c.run u = realPt (Y - x) := by
      refine trn_inj x ?_
      rw [← hχr u huI, hu, hY, trn_real, sub_add_cancel]
    have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hu0 := time_in hχ huI hu hτ
    have hy0 : Y - x ≠ 0 := fun e => by
      have h1 : c.run u = c.run 0 := by rw [hcu, e, hc0]; simp [realPt]
      exact hu0.1.ne' (hcs huI h0I h1)
    obtain ⟨σ, hσ⟩ : ∃ s : Side, 0 < s.sign * (Y - x) := by
      rcases lt_or_gt_of_ne hy0 with h | h
      · exact ⟨.left, by simp only [Side.sign]; linarith⟩
      · exact ⟨.right, by simp only [Side.sign]; linarith⟩
    have := (hcon σ (Y - x) hσ u hu0 hcu (by rw [sub_add_cancel]; exact hLR)).1
    rwa [sub_add_cancel] at this
  obtain ⟨C₁, hC₁, hnear⟩ := hG
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0:ℝ) < δ / 3 by linarith)
  obtain ⟨-, H3⟩ := H3
  obtain ⟨v, hv, -, hLs, α, α', β, β', a0, a1, a2, a3, -, b0, b1, b2, hpart⟩ := H3 τ hτ Y hY hLR r hr0 1 hτ.2
  -- the data near `v`
  have hval : ∀ y : ℝ, |y - v| < 2 * r → y ∉ b.changes → b.value y = C₁ := fun y hy hyc => by
    by_cases e : y = Y
    · have h3 := (N5_2Fin.lim_eq_of_notMem hb hyc).2
      rw [← h3, e]
      exact N5_2Fin.limR_eq (nhdsWithin_mono _ (fun z hz => ne_of_gt hz) hnear)
    · refine hball ?_ e
      rw [Real.dist_eq]
      have := abs_sub_le y v Y
      linarith
  have hlim : limR b.value v = C₁ := N5_2Fin.limR_eq (nhdsWithin_mono _ (fun z hz => ne_of_gt hz)
    (lims_const (v := (v:ℝ)) (ρ := 2 * r) hval (by rw [sub_self, abs_zero]; linarith)))
  have hloc := H1 v r hr0 (by rw [hlim]; exact hC₁) (by rw [hlim]; exact hval)
  rw [disc_out] at b2
  have hready : ∀ i : {i : D // |(i:ℝ) + -(v:ℝ)| < r}, (b.word k i.1 θ).ready := fun i =>
    ready_near hk.1 hb hC₁ (lims_const (v := (v:ℝ)) (ρ := 2 * r) hval (by rw [sub_eq_add_neg]; linarith [i.2]))
  obtain ⟨ρ', hρ', key⟩ := gate_make (N := N) hCc hcs hc0 hcd hτ hY hρ
  obtain ⟨g1, g2⟩ := gates_transfer hCs hLs hloc a0 a3 b0 b1 b2 hpart ⟨a1, a2⟩ hY hρ'
  refine ⟨fun τ₂ hτ₂ hexc => ?_, fun τ₁ hτ₁ hexc => ?_⟩
  · obtain ⟨i, f, hf, g⟩ := g1 τ₂ hτ₂ hexc
    obtain ⟨a, t, s, g3, hs, g4, -⟩ := key _ (H4 i.1).2 f hf _ (fun s hs => ⟨hτ.1.le.trans hs.1.le, hs.2.le.trans hτ₂.2⟩) g
    exact ⟨i.1, i.1.2, hready i, a, t, s, f, g3, hs, g4 hs.1⟩
  · obtain ⟨i, f, hf, g⟩ := g2 τ₁ hτ₁ hexc
    obtain ⟨a, t, s, g3, hs, -, g4⟩ := key _ (H4 i.1).2 f hf _ (fun s hs => ⟨hτ₁.1.trans hs.1.le, hs.2.le.trans hτ.2.le⟩) g
    exact ⟨i.1, i.1.2, hready i, a, t, s, f, g3, hs, g4 hs.2⟩

end IGBlueprint.Lib.N79_1Fed
