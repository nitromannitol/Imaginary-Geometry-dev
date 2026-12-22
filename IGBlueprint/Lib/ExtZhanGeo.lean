import IGBlueprint.Lib.ExtZhanKer
import IGBlueprint.Lib.ExtZhanChart
import IGBlueprint.Lib.N4_5ZA
import IGBlueprint.Lib.N9_2Path

/-! # The chart of the right side of a generated chord as a limit of the flow -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal
open QuantumZipper (IsForwardSol fwdMap fwdHull)
open IGBlueprint.Lib.N3_2

namespace IGBlueprint.Lib.ExtZhan

variable {a : Stage} {p : Pocket}

theorem track_trace (hg : a.generated) (hl : a.life = ⊤) (t : ℝ≥0) :
    a.η t ∈ a.path.finiteTrace := by
  show pt (a.η t) ∈ a.path.trace
  rw [N9_2Path.trace_path hg]
  have h1 : (0 : ℝ) < 1 + t := by positivity
  refine ⟨t / (1 + t), ⟨by positivity, (div_le_one h1).2 (by linarith)⟩, ?_⟩
  have h2 : (t : ℝ) / (1 + t) < 1 := (div_lt_one h1).2 (by linarith)
  rw [Stage.fromTime, if_pos h2]
  congr 2
  have : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
  rw [this, Real.toNNReal_coe]

theorem trace_track (hg : a.generated) (hl : a.life = ⊤) {w : ℂ} (hw : w ∈ a.path.finiteTrace) :
    ∃ t : ℝ≥0, a.η t = w := by
  have h : pt w ∈ a.path.trace := hw
  rw [N9_2Path.trace_path hg] at h
  obtain ⟨u, -, he⟩ := h
  rw [Stage.fromTime] at he
  split_ifs at he with h1
  · exact ⟨_, OnePoint.coe_injective he⟩
  · rw [Stage.endPoint, if_pos hl] at he
    exact absurd he.symm (OnePoint.coe_ne_infty w)

theorem hull_fill (hg : a.generated) (hl : a.life = ⊤) (t : ℝ≥0) :
    InteractingSLE.IsFilling (fwdHull a.toDrive.realDriver t) (a.η '' Icc 0 t) :=
  hg.1.2.2 t (by rw [hl]; exact ENNReal.coe_lt_top)

theorem dom_alive (hg : a.generated) (hl : a.life = ⊤) (hη : Continuous a.η) (hc : Free a.path)
    (hp : N9_8.ispec a.path 1 p) (t : ℝ≥0) :
    points p.dom ⊆ QuantumZipper.H \ fwdHull a.toDrive.realDriver t := by
  set Q : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Ici 1 with hQ
  have hQc : Convex ℝ Q := (convex_Ici (1 : ℝ)).linear_image Complex.ofRealCLM.toLinearMap
  have hQcl : IsClosed Q := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have hQu : ¬ Bornology.IsBounded Q := fun hb => by
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have h1 := hR (mem_image_of_mem _ (mem_Ici.2 (le_max_left 1 (R + 1))))
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))] at h1
    linarith [le_max_right 1 (R + 1)]
  have hd : Disjoint (a.η '' Icc 0 t) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, -, rfl⟩ ⟨x, hx, he⟩
    have h1 := track_trace hg hl s
    rw [← he] at h1
    exact Set.disjoint_left.1 hc.2.2 (show x ∈ a.path.realTrace from h1)
      (real_mem.2 (lt_of_lt_of_le one_pos hx))
  obtain ⟨δ, hδ, hb⟩ := N4_5ZA.notMem_closure_filling (isCompact_Icc.image hη) (hull_fill hg hl t)
    (fun z hz => hz.1) hQc hQcl hQu (by rintro _ ⟨x, -, rfl⟩; simp) hd
    (mem_image_of_mem _ (mem_Ici.2 (le_refl (1 : ℝ))))
  refine N4_5ZA.pocket_off_hull (hull_fill hg hl t) (dom_conn hp) (fun z hz => (dom_sub hp hz).1) ?_
    hδ hb (one_closure hp)
  rw [Set.disjoint_left]
  rintro z hz ⟨s, -, rfl⟩
  exact (dom_sub hp hz).2 (track_trace hg hl s)

variable {U : ℕ → ℝ}

/-- **The chart of the right side is the limit of the normalised flow.** -/
theorem chart_limit (hg : a.generated) (hl : a.life = ⊤) (hη : Continuous a.η)
    (hW : Alive a.toDrive.realDriver) (hU : ∀ n : ℕ, Tip a.toDrive.realDriver (U n) (n + 1))
    (hc : Free a.path) (hp : N9_8.ispec a.path 1 p) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (X a.toDrive.realDriver (phr p s) (n + 1) - U n) /
      (X a.toDrive.realDriver 1 (n + 1) - U n)) atTop (𝓝 s) := by
  set W := a.toDrive.realDriver
  have hT : ∀ n : ℕ, (0 : ℝ) ≤ n + 1 := fun n => by positivity
  have hcast : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ≥0) : ℝ) = n + 1 := fun n => by push_cast; rfl
  have hup : ∀ (n : ℕ) (w : ℂ), 0 < w.im → w ∈ Om p → ∃ u, IsForwardSol W w (n + 1) u :=
    fun n w hw h => by
      have h1 := dom_alive hg hl hη hc hp ((n + 1 : ℕ) : ℝ≥0) ((dom_eq hp hw).1 h)
      rw [hcast] at h1
      exact (alive_iff hW (hT n) hw).2 h1
  have hdead : ∀ w : ℂ, 0 < w.im → w ∈ a.path.finiteTrace →
      ∃ N : ℕ, ∀ n ≥ N, ¬ ∃ u, IsForwardSol W w ((n : ℝ) + 1) u := fun w hw h => by
    obtain ⟨t, rfl⟩ := trace_track hg hl h
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine ⟨N, fun n hn hs => ?_⟩
    have h1 := (alive_iff hW (hT n) hw).1 hs
    obtain ⟨⟨z, hz, hC⟩, -⟩ := hull_fill hg hl ((n + 1 : ℕ) : ℝ≥0)
    rw [hcast] at hC
    have h2 := connectedComponentIn_subset _ _ (hC ▸ h1)
    refine h2.2 ⟨t, ⟨bot_le, hN.trans ?_⟩, rfl⟩
    exact_mod_cast hn.trans (Nat.le_succ n)
  have hslit := Om_slit hp
  refine slit_limit hW hU (phi_diff hp) (phi_inj hp) (reflect_one hp) ?_ (fun n w hw => ?_)
    (fun w hw => ?_) (F := phr p) (fun s hs => ⟨(phr_pos hp hs).1, (phr_pos hp hs).2.2⟩)
    (phr_mono hp) hs
  · have := phi_deriv hp one_pos
    rw [Complex.ofReal_one] at this
    exact Complex.pos_iff.2 ⟨this.1, this.2.symm⟩
  · refine ⟨?_, hslit hw⟩
    rcases slit_split (hslit hw) with h1 | ⟨x, hx, rfl⟩ | h1
    · exact hup n w h1 hw
    · exact ⟨_, hW.isSol hx (hT n)⟩
    · have h2 := hup n (conj w) (by simpa using h1) ((Om_conj h1.ne hp).2 hw)
      have h3 := (fwd_conj hW (hT n) h2).1
      rwa [Complex.conj_conj] at h3
  · rcases frontier_cases hc hp hw with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, fun n _ h => h1 h.2⟩
    · obtain ⟨N, hN⟩ := hdead w h1 h2
      exact ⟨N, fun n hn h => hN n hn h.1⟩
    · obtain ⟨N, hN⟩ := hdead _ h1 h2
      exact ⟨N, fun n hn h => hN n hn (fwd_conj hW (hT n) h.1).1⟩

end IGBlueprint.Lib.ExtZhan
