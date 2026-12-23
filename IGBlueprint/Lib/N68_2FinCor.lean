import IGBlueprint.Lib.N68_2FinRay
import IGBlueprint.Lib.N65_4FinRay

/-!
# Node 68.2, `ArcStep`: the rule for the rays of the outward field

`RayRule`: rays of the outward field have simple arcs, two rays of different colours have no common arc, and two rays never run along one arc in
opposite directions. `ray_rule`: this holds almost surely for all rays of a list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (Fol Co neg LocArc arc arc_of_fol arc_back)

variable {k θ φ : ℝ} {b : Steps} {z w : ℂ} {h : HField}

/-- Common arcs in one direction. -/
theorem co_arc {x y : ℝ → ℂ} {A B : Set ℝ} (oA : IsOpen A) (oB : IsOpen B) (lx : ∀ t ∈ A, LocArc x t) {a c : ℝ} (ha : a ∈ A) (hc : c ∈ B)
    (h : Co x y a c) : ∃ u > a, ∃ σ, Fol x y a u σ ∧ Icc a u ⊆ A ∧ InjOn x (Icc a u) ∧ ∀ r ∈ Icc a u, σ r ∈ B := by
  obtain ⟨u, hu, σ, h0, hF⟩ := h
  have h1 : ∀ᶠ r in 𝓝[≥] a, r ∈ A := mem_nhdsWithin_of_mem_nhds (oA.mem_nhds ha)
  have h2 : ∀ᶠ r in 𝓝[≥] a, σ r ∈ B := by
    have hct : Tendsto σ (𝓝[Icc a u] a) (𝓝 (σ a)) := hF.cont a ⟨le_rfl, le_of_lt hu⟩
    rw [nhdsWithin_Icc_eq_nhdsGE hu] at hct
    exact hct (oB.mem_nhds (by rwa [h0]))
  obtain ⟨d, hd, -, hi⟩ := lx a ha
  obtain ⟨e, he, h3⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (h1.and h2)
  have he' : a < e := he
  have hm : a < min (min e u) (a + d) := lt_min (lt_min he' hu) (by linarith)
  have hs : ∀ r ∈ Icc a (min (min e u) (a + d)), r ∈ Icc a e := fun r hr => ⟨hr.1, hr.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  exact ⟨min (min e u) (a + d), hm, σ, hF.mono' le_rfl ((min_le_left _ _).trans (min_le_right _ _)), fun r hr => (h3 (hs r hr)).1,
    hi.mono (Icc_subset_Icc (by linarith) (min_le_right _ _)), fun r hr => (h3 (hs r hr)).2⟩

theorem cts_of {x : ℝ → ℂ} {A S : Set ℝ} (lx : ∀ t ∈ A, LocArc x t) (h : S ⊆ A) : ContinuousOn x S := fun r hr =>
  (lx r (h hr)).contAt.continuousWithinAt

/-- What is used about the rays of the outward field. -/
structure RayRule (K : ℝ) (w : Word) (z : ℕ → ℂ) (g : HField) : Prop where
  loc : ∀ (s : Side) i, ∀ t ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), LocArc (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) t
  same : ∀ s r i j, ∀ t ∈ Lv (dual K) (Side.θ s) (w.outerSteps K) (z i) (centeredOut (dual K) g),
    ∀ τ ∈ Lv (dual K) (Side.θ r) (w.outerSteps K) (z j) (centeredOut (dual K) g),
      Co (Xr (dual K) (Side.θ s) (w.outerSteps K) (z i) (centeredOut (dual K) g)) (Xr (dual K) (Side.θ r) (w.outerSteps K) (z j) (centeredOut (dual K) g)) t τ → s = r
  dir : ∀ s r i j, ∀ t ∈ Lv (dual K) (Side.θ s) (w.outerSteps K) (z i) (centeredOut (dual K) g),
    ∀ τ ∈ Lv (dual K) (Side.θ r) (w.outerSteps K) (z j) (centeredOut (dual K) g),
      ¬ Co (Xr (dual K) (Side.θ s) (w.outerSteps K) (z i) (centeredOut (dual K) g))
        (neg (Xr (dual K) (Side.θ r) (w.outerSteps K) (z j) (centeredOut (dual K) g))) t (-τ)

theorem diff_side {s r : Side} (h : s ≠ r) : differentAngles s.θ r.θ := by
  rintro ⟨n, hn⟩
  have h2 : ∀ m : ℤ, (1 : ℝ) = 2 * m → False := fun m hm => by
    have : (1 : ℤ) = 2 * m := by exact_mod_cast hm
    omega
  have hp := Real.pi_ne_zero
  cases s <;> cases r <;> simp only [Side.θ, Side.sign, fullTurn, ne_eq, not_true_eq_false] at h hn
  · exact h2 (-n) (by push_cast; field_simp at hn; linarith)
  · exact h2 n (by field_simp at hn; linarith)

theorem no_co (fz : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) (fw : N28_2Fin.Fine (around hWin w) (halfRay k φ b w h))
    (hd : ¬ (Passage.ray hWin z (halfRay k θ b z h) k θ).sharedAny (Passage.ray hWin w (halfRay k φ b w h) k φ)) {a c : ℝ} (ha : a ∈ Lv k θ b z h)
    (hc : c ∈ Lv k φ b w h) : ¬ Co (Xr k θ b z h) (Xr k φ b w h) a c ∧ ¬ Co (Xr k θ b z h) (neg (Xr k φ b w h)) a (-c) := by
  have oz := N43_2Fin.isOpen_alive fz
  have ow := N43_2Fin.isOpen_alive fw
  have lz := N43_2Fin.locArc_of_fine fz
  have lw := N43_2Fin.locArc_of_fine fw
  constructor <;> intro hco
  · obtain ⟨u, hu, σ, hF, h1, -, h3⟩ := co_arc oz ow lz ha hc hco
    have hu' : a < u := hu
    have ma : a ∈ Icc a u := ⟨le_rfl, hu'.le⟩
    have mu : u ∈ Icc a u := ⟨hu'.le, le_rfl⟩
    have hlt := hF.mono ma mu hu'
    have hI : Icc (σ a) (σ u) ⊆ Lv k φ b w h := fun q hq => by
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hu'.le hF.cont hq; exact h3 r hr
    exact no_share fz fw hd hu' hlt.ne h1 (by rw [uIcc_of_le hlt.le]; exact hI) (arc_of_fol hu' (cts_of lz h1) (cts_of lw hI) hF)
  · obtain ⟨u, hu, σ, hF, h1, -, h3⟩ := co_arc (B := {r | -r ∈ Lv k φ b w h}) oz (ow.preimage continuous_neg) lz ha (by simpa using hc) hco
    have hu' : a < u := hu
    have ma : a ∈ Icc a u := ⟨le_rfl, hu'.le⟩
    have mu : u ∈ Icc a u := ⟨hu'.le, le_rfl⟩
    have hlt := neg_lt_neg (hF.mono ma mu hu')
    have hI : Icc (-σ u) (-σ a) ⊆ Lv k φ b w h := fun q hq => by
      obtain ⟨r, hr, e⟩ := intermediate_value_Icc hu'.le hF.cont (show -q ∈ Icc (σ a) (σ u) from ⟨by linarith [hq.2], by linarith [hq.1]⟩)
      have := h3 r hr
      rw [e] at this; simpa using this
    refine no_share fz fw hd (p := -σ a) (q := -σ u) hu' hlt.ne' h1 (by rw [uIcc_of_ge hlt.le]; exact hI) ?_
    rw [arc_back (α := Xr k φ b w h), neg_neg, neg_neg]
    exact arc_of_fol hu' (cts_of lz h1) ((cts_of lw hI).comp continuousOn_neg fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩) hF

theorem no_co_neg (hk : flowing k) (fz : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) (fw : N28_2Fin.Fine (around hWin w) (halfRay k θ b w h))
    (hin : ∀ t ∈ Lv k θ b z h, Xr k θ b z h t ∈ H)
    (hd : (Passage.ray hWin z (halfRay k θ b z h) k θ).bankDeltas (Passage.ray hWin w (halfRay k θ b w h) k θ) (0 : Fld (hWin ⊓ hWin)) k θ θ)
    {a c : ℝ} (ha : a ∈ Lv k θ b z h) (hc : c ∈ Lv k θ b w h) : ¬ Co (Xr k θ b z h) (neg (Xr k θ b w h)) a (-c) := fun hco => by
  obtain ⟨u, hu, σ, hF, h1, h2, h3⟩ := co_arc (B := {r | -r ∈ Lv k θ b w h}) (N43_2Fin.isOpen_alive fz)
    ((N43_2Fin.isOpen_alive fw).preimage continuous_neg) (N43_2Fin.locArc_of_fine fz) ha (by simpa using hc) hco
  exact no_back hk fz fw hin hd hu h1 h3 hF.cont hF.mono hF.pos h2

/-- The almost sure facts about two rays. -/
structure PairFact (k θ φ : ℝ) (b : Steps) (z w : ℂ) (h : HField) : Prop where
  fz : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)
  fw : N28_2Fin.Fine (around hWin w) (halfRay k φ b w h)
  fw' : N28_2Fin.Fine (around hWin w) (halfRay k θ b w h)
  maps : ∀ t ∈ Lv k θ b z h, Xr k θ b z h t ∈ H
  delta : (Passage.ray hWin z (halfRay k θ b z h) k θ).bankDeltas (Passage.ray hWin w (halfRay k θ b w h) k θ) (0 : Fld (hWin ⊓ hWin)) k θ θ
  opp : differentAngles θ φ → ¬ (Passage.ray hWin z (halfRay k θ b z h) k θ).sharedAny (Passage.ray hWin w (halfRay k φ b w h) k φ)

theorem pair_fact (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hw : w ∈ H) : ∀ᵐ h ∂b.law, PairFact k θ φ b z w h := by
  have hP := N43_2Fin.isProb_law hk hb
  filter_upwards [N43_2Fin.ae_fine_half (θ := θ) hk hb hz, N43_2Fin.ae_fine_half (θ := φ) hk hb hw, N43_2Fin.ae_fine_half (θ := θ) hk hb hw,
    N50_2Fin.TailE.delta_ae (θ := θ) hk hb hz hw, N31_5Fin.n31_5 b.law hP k θ φ hk (.proper hWin b.mean)
      (.proper hWin b.mean) z w id id _ _ (N48_3Fin.ordinary hk hb hz) (N48_3Fin.ordinary hk hb hw)] with h h1 h2 h3 h5 h6
  exact ⟨h1, h2, h3, fun t ht => (N43_2Fin.path_of_fine h1).maps ht, h5, fun hd => h6.2 (sub_self _) hd⟩

/-- **The rule for the rays of a list.** -/
theorem ray_rule {K : ℝ} {w : Word} {z : ℕ → ℂ} (hK : narrow K) (hz : ∀ i, z i ∈ H) : ∀ᵐ g ∂w.field K, RayRule K w z g := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hall : ∀ᵐ h ∂(w.outerSteps K).law, ∀ s r : Side, ∀ i j, PairFact (dual K) s.θ r.θ (w.outerSteps K) (z i) (z j) h :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun r => ae_all_iff.2 fun i => ae_all_iff.2 fun j => pair_fact hk hb (hz i) (hz j)
  rw [← N56_9Fin.out_law] at hall
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hall] with g h1
  refine ⟨fun s i => N43_2Fin.locArc_of_fine (h1 s s i i).fz, fun s r i j t ht τ hτ hco => ?_, fun s r i j t ht τ hτ => ?_⟩
  · by_contra hsr
    exact (no_co (h1 s r i j).fz (h1 s r i j).fw ((h1 s r i j).opp (diff_side hsr)) ht hτ).1 hco
  · rcases eq_or_ne s r with rfl | hsr
    · exact no_co_neg hk (h1 s s i j).fz (h1 s s i j).fw (h1 s s i j).maps (h1 s s i j).delta ht hτ
    · exact (no_co (h1 s r i j).fz (h1 s r i j).fw ((h1 s r i j).opp (diff_side hsr)) ht hτ).2

end IGBlueprint.Lib.N68_2Fin
