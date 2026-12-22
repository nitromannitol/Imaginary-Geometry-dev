import IGBlueprint.Lib.N27_1FinBkF
import IGBlueprint.Lib.N27_1Q14

/-!
# Node 27.1: the receiver is a plane ray up to a live time

`Reads U z γ e q`: the ray `γ` from `z` in `U` has the past of the plane ray `e` at the live time `q`. Then
the positions, the past set, an isolated visit and an approach to it are read from `e`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (absolute_absolute)

variable {U : Window} {z : ℂ} {k θ : ℝ} {γ γ₁ : Ray} {e : PlaneRay} {q s : ℝ} {p : Seed}

theorem eta_bot (he : N29_7Fin.Fine e) : Tendsto e.η atBot (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine (Real.tendsto_exp_atBot.comp he.line.lo).congr fun t => ?_
  rw [Function.comp_apply, ← he.exp t, Complex.norm_exp]
  rfl

/-- The receiver up to the time `q` is the plane ray `e`. -/
structure Reads (U : Window) (z : ℂ) (γ : Ray) (e : PlaneRay) (q : ℝ) : Prop where
  fine : N28_2Fin.Fine (around U z) γ
  live : Ray.live (around U z) γ q
  log : ∀ t ≤ q, Ray.logPath (around U z) γ t = e.tipLog t

theorem logPath_level {V : Window} (h : N25_1Fin.Rg p V γ) {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime V γ n) :
    Ray.logPath V γ t = (γ n).tipLog t := by
  have hl : Ray.live V γ t := ⟨n, ht⟩
  have h3 := N30_1SelectedCut.selected_level_live hl
  have h4 : sInf {n | t ≤ Ray.endTime V γ n} ≤ n := Nat.sInf_le ht
  show (Ray.atClock V γ t).tipLog t = _
  have h5 : Ray.atClock V γ t = (γ n).absolute t := h.level_absolute h4 h3
  rw [h5, N29_1.tipLog_absolute le_rfl]

theorem reads_of_clock (h : N25_1Fin.Rg p (around U z) γ) (hF : N28_2Fin.Fine (around U z) γ)
    (hq : Ray.live (around U z) γ q) (hc : Ray.atClock (around U z) γ q = e.absolute q) : Reads U z γ e q := by
  refine ⟨hF, hq, fun t ht => ?_⟩
  have h3 := N30_1SelectedCut.selected_level_live hq
  set n := sInf {n | q ≤ Ray.endTime (around U z) γ n} with hn
  have h5 : (γ n).absolute q = e.absolute q := hc
  rw [logPath_level h (ht.trans h3), ← N29_1.tipLog_absolute ht, h5, N29_1.tipLog_absolute ht]

theorem reads_of_history (hV : around U z ≠ ⊤) (h : N25_1Fin.Rg p (around U z) γ) (h₁ : N25_1Fin.Rg p (around U z) γ₁)
    (hF : N28_2Fin.Fine (around U z) γ₁)
    (he : Ray.history (around U z) γ₁ q = Ray.history (around U z) γ q) (hR : Reads U z γ e q) :
    Reads U z γ₁ e q := by
  obtain ⟨n, hn⟩ := hR.fine.walks.level hR.live
  have h2 : (γ₁ n).absolute q = (γ n).absolute q := by
    have := congrFun he n
    rwa [N27_1Q14.hist_proper hV, N27_1Q14.hist_proper hV] at this
  have h3 : q < Ray.endTime (around U z) γ₁ n := by
    refine not_le.1 fun hh => absurd ((N27_1Q14.left_iff h n q).1 ?_) (not_le.2 hn)
    rw [← h2]
    exact (N27_1Q14.left_iff h₁ n q).2 hh
  refine ⟨hF, ⟨n, h3.le⟩, fun t ht => ?_⟩
  rw [← hR.log t ht, logPath_level h₁ (ht.trans h3.le), logPath_level h (ht.trans hn.le),
    ← N29_1.tipLog_absolute ht, h2, N29_1.tipLog_absolute ht]

section

variable (hR : Reads U z γ e q) (he : N29_7Fin.Fine e)
include hR

theorem Reads.low {t : ℝ} (ht : t ≤ q) : t ∈ (Passage.ray U z γ k θ).I :=
  N28_2Fin.low_alive (γ := γ) (V := around U z) hR.live ht

theorem Reads.inter {t : ℝ} (ht : t ≤ q) : (Passage.ray U z γ k θ).I ∩ Iic t = Iic t :=
  inter_eq_right.2 fun _ hs => hR.low (hs.trans ht)

include he

theorem Reads.pos {t : ℝ} (ht : t ≤ q) : (Passage.ray U z γ k θ).pos t = e.η t + z := by
  show Complex.exp (deck 0 (Ray.logPath (around U z) γ t)) + z = _
  rw [N29_1.exp_deck, hR.log t ht, he.exp]

theorem Reads.earlier {t : ℝ} (ht : t ≤ q) :
    (Passage.ray U z γ k θ).earlier t = insert z ((fun s => e.η s + z) '' Iic t) := by
  have him : (Passage.ray U z γ k θ).pos '' Iic t = (fun s => e.η s + z) '' Iic t :=
    image_congr fun s hs => hR.pos he (le_trans hs ht)
  refine subset_antisymm ?_ (insert_subset ?_ ?_)
  · rw [← him]
    exact hR.fine.earlier_subset (hR.low (k := k) (θ := θ) ht)
  · have h1 : Tendsto (fun s => e.η s + z) atBot (𝓝 z) := by
      simpa using (eta_bot he).add_const z
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Iic_mem_atBot t] with s hs
    rw [hR.inter ht, him]
    exact ⟨s, hs, rfl⟩
  · unfold Passage.earlier
    rw [hR.inter ht, him]
    exact subset_closure

theorem Reads.isolated (hsq : s ≤ q)
    (hs : (Passage.ray U z γ k θ).isolatedIn ((Passage.ray U z γ k θ).I ∩ Iic q) s) :
    ∀ M ∈ 𝓝 s, e.η s ∉ closure (e.η '' (Iic q \ M)) := by
  intro M hM hc
  refine hs.2.2 M hM ?_
  rw [hR.inter le_rfl, hR.pos he hsq]
  have h1 : (Passage.ray U z γ k θ).pos '' (Iic q \ M) = (fun w => w + z) '' (e.η '' (Iic q \ M)) := by
    rw [image_image]
    exact image_congr fun t ht => hR.pos he ht.1
  rw [h1]
  exact map_mem_closure (f := fun w : ℂ => w + z) (by fun_prop) hc fun w hw => mem_image_of_mem _ hw

/-- The straightening of the receiver is a straightening of the plane ray. -/
theorem Reads.str (hsq : s < q)
    (hs : (Passage.ray U z γ k θ).isolatedIn ((Passage.ray U z γ k θ).I ∩ Iic q) s) {f : Flattening}
    (hf : f.straight (Passage.ray U z γ k θ) s) :
    ∃ δ ε, Str e q s ((Homeomorph.addRight z).trans f.F) (fun a b => f.L (a + z) (b + z)) δ ε := by
  obtain ⟨hl, h0, N, hN, hm, hi⟩ := hf
  have hF : ∀ t ≤ q, ((Homeomorph.addRight z).trans f.F) (e.η t) = f.F ((Passage.ray U z γ k θ).pos t) :=
    fun t ht => by rw [hR.pos he ht]; rfl
  refine exists_str (N := N ∩ Iic q) he hsq ⟨?_, fun a _ b _ hab => ?_⟩ ((hF s hsq.le).trans h0)
    (inter_mem hN (Iic_mem_nhds hsq)) ?_ (fun t ht => ?_) (hR.isolated he hsq.le hs)
  · refine hl.1.comp (f := fun p : ℂ × ℂ => (p.1 + z, p.2 + z)) (by fun_prop) fun p hp => ?_
    exact ⟨trivial, trivial, fun h => hp.2.2 (add_right_cancel h)⟩
  · have h1 := hl.2 (a + z) trivial (b + z) trivial fun h => hab (add_right_cancel h)
    rw [add_sub_add_right_eq_sub] at h1
    exact h1
  · intro a ha b hb hab
    show (((Homeomorph.addRight z).trans f.F) (e.η a)).re < (((Homeomorph.addRight z).trans f.F) (e.η b)).re
    rw [hF a ha.2, hF b hb.2]
    exact hm ha.1 hb.1 hab
  · rw [hF t ht.2]; exact hi t ht.1

end

end IGBlueprint.Lib.N27_1Fin
