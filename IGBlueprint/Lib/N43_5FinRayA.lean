import IGBlueprint.Lib.N43_5FinRgC
import IGBlueprint.Lib.N43_1FinTwin
import IGBlueprint.Lib.N39_2FinCut
import IGBlueprint.Lib.N31_7FinHeRay

/-!
# Node 43.5: the first arc determines its ray

`ray_of_path`: two rays from `z` with the same limit path differ by a whole number of turns. `turn_zero`: the gap at the landing point
fixes this number. `ae_ray`: hence, outside of a null set, the ray is a function of the first arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N43_3Fin.Rst (Run)

variable {z : ℂ} {γ γ' : Ray} {c : Curve} {x x' : ℝ}

/-- The past of a run up to a live time. -/
theorem past_run {φ E : ℝ → ℝ} (hc : Clk (Alive (around hWin z) γ) φ E)
    (hd : ∀ t ∈ Alive (around hWin z) γ, ∀ s ≤ t, s ∈ Alive (around hWin z) γ)
    (h : Continuous (whl z (N43_1Fin.pos hWin z γ) (realPt x) φ)) {v : unitInterval} (hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1) :
    N43_3Fin.whole z (N43_1Fin.pos hWin z γ) (realPt x) φ h '' Iic v = pt '' insert z (N43_1Fin.pos hWin z γ '' Iic (φ v)) := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    show whl _ _ _ _ _ ∈ _
    have hu' : (u : ℝ) ≤ v := hu
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0, whl_zero]; exact ⟨z, mem_insert _ _, rfl⟩
    · have h1 : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨h0, hu'.trans_lt hv.2⟩
      rw [whl_mid h1]
      exact ⟨_, mem_insert_of_mem _ ⟨_, hc.mono.monotoneOn h1 hv hu', rfl⟩, rfl⟩
  · rintro ⟨w, rfl | ⟨s, hs, rfl⟩, rfl⟩
    · exact ⟨0, v.2.1, whl_zero⟩
    · have hsA := hd _ (hc.maps hv) s hs
      obtain ⟨h1, h2⟩ := hc.back s hsA
      refine ⟨⟨E s, h1.1.le, h1.2.le⟩, ?_, ?_⟩
      · refine (hc.mono.le_iff_le h1 hv).1 ?_
        rw [h2]; exact hs
      · show whl _ _ _ _ (E s) = _
        rw [whl_mid h1, h2]

/-- The past of the ray is the past of one of its plane rays. -/
theorem past_plane (hw : N25_6Fin.Walks (around hWin z) γ) {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime (around hWin z) γ n) :
    insert z (N43_1Fin.pos hWin z γ '' Iic t) = (fun u => u + z) '' (γ n).trace t := by
  show _ = (fun u => u + z) '' insert 0 ((γ n).η '' Iic t)
  rw [image_insert_eq, zero_add, image_image]
  refine congrArg _ (image_congr fun s hs => ?_)
  show posAt _ _ s + z = _
  rw [(hw.read (n := n) (le_trans hs ht)).2]

theorem alive_down {t : ℝ} (ht : t ∈ Alive (around hWin z) γ) {s : ℝ} (hs : s ≤ t) : s ∈ Alive (around hWin z) γ := by
  obtain ⟨n, hn⟩ := ht; exact ⟨n, hs.trans hn⟩

/-- **Two runs of one curve have the same position at the same time.** -/
theorem run_match (h : Run z γ c x) (h' : Run z γ' c x') {t : ℝ} (ht : t ∈ Alive (around hWin z) γ) :
    t ∈ Alive (around hWin z) γ' ∧ N43_1Fin.pos hWin z γ t = N43_1Fin.pos hWin z γ' t := by
  obtain ⟨φ, E, hco, hc, hcu, hinj⟩ := h.walk
  obtain ⟨φ', E', hco', hc', hcu', hinj'⟩ := h'.walk
  have hP := path_of_fine h.fine
  obtain ⟨h1, h2⟩ := hc.back t ht
  obtain ⟨v, hv, himg⟩ := N24_5.exists_match (N24_5.matchCost_zero_of_eq (hcu.symm.trans hcu')) ⟨E t, h1.1.le, h1.2.le⟩
  have hv1 : whl z (N43_1Fin.pos hWin z γ) (realPt x) φ (E t) = whl z (N43_1Fin.pos hWin z γ') (realPt x') φ' v := hv.symm
  rw [whl_mid h1, h2] at hv1
  have hv0 : (0 : ℝ) < v := by
    refine lt_of_le_of_ne v.2.1 fun h0 => ?_
    rw [← h0, whl_zero] at hv1
    have h3 : N43_3Fin.whole z (N43_1Fin.pos hWin z γ) (realPt x) φ hco ⟨E t, h1.1.le, h1.2.le⟩ = N43_3Fin.whole z (N43_1Fin.pos hWin z γ) (realPt x) φ hco 0 := by
      show whl _ _ _ _ (E t) = whl _ _ _ _ 0
      rw [whl_mid h1, h2, whl_zero, hv1]
    have h4 := congrArg Subtype.val (hinj h3)
    exact h1.1.ne' h4
  have hvo : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hv0, lt_of_le_of_ne v.2.2 fun h0 => ?_⟩
    rw [h0, whl_one] at hv1
    exact real_half x' (hv1 ▸ ⟨_, hP.maps ht, rfl⟩)
  rw [past_run hc (fun _ a _ b => alive_down a b) hco (v := ⟨E t, h1.1.le, h1.2.le⟩) h1, past_run hc' (fun _ a _ b => alive_down a b) hco' hvo] at himg
  have himg' := (OnePoint.coe_injective (X := ℂ)).image_injective himg
  have e1 : φ (((⟨E t, h1.1.le, h1.2.le⟩ : unitInterval)) : ℝ) = t := h2
  rw [e1] at himg'
  obtain ⟨n, hn⟩ := ht
  have ht' := hc'.maps hvo
  obtain ⟨m, hm⟩ := ht'
  rw [past_plane h.fine.walks hn, past_plane h'.fine.walks hm] at himg'
  have h5 : t = φ' v := N26_1Fin.time_of_trace (h.fine.walks.geo n) (h'.fine.walks.geo m) hn hm ((add_left_injective z).image_injective himg')
  rw [whl_mid hvo, ← h5] at hv1
  exact ⟨⟨m, h5 ▸ hm⟩, OnePoint.coe_injective hv1⟩

/-- The exit times agree. -/
theorem end_le (h : Run z γ c x) (h' : Run z γ' c x') {p : Seed} (hg : Rg p (around hWin z) γ) (hg' : Rg p (around hWin z) γ') (n : ℕ) :
    Ray.endTime (around hWin z) γ' n ≤ Ray.endTime (around hWin z) γ n := by
  by_contra hlt
  push Not at hlt
  have h1 := run_match h h' (t := Ray.endTime (around hWin z) γ n) ⟨n, le_rfl⟩
  have h2 : (γ n).η (Ray.endTime (around hWin z) γ n) = (γ' n).η (Ray.endTime (around hWin z) γ n) := by
    rw [← (h.fine.walks.read le_rfl).2, ← (h'.fine.walks.read hlt.le).2]
    exact add_right_cancel h1.2
  exact (hg.adm n).1.1 (by
    show (γ n).η (Ray.endTime (around hWin z) γ n) ∈ _
    rw [h2]; exact (hg'.adm n).1.2.1 _ hlt)

/-- **The first arc determines its ray up to turns.** -/
theorem ray_of_path {p : Seed} (h : Run z γ c x) (h' : Run z γ' c x') (hg : Rg p (around hWin z) γ)
    (hg' : Rg p (around hWin z) γ') (hp : ∀ n, (γ n).passiveTo ((γ n).exitTime (exhauster (around hWin z) n)))
    (hp' : ∀ n, (γ' n).passiveTo ((γ' n).exitTime (exhauster (around hWin z) n))) : ∃ i : ℤ, γ' = γ.addIndex i := by
  have hT : ∀ n, Ray.endTime (around hWin z) γ n = Ray.endTime (around hWin z) γ' n := fun n =>
    le_antisymm (end_le h' h hg' hg n) (end_le h h' hg hg' n)
  have key : ∀ n, ∃ i : ℤ, γ' n = (γ n).addIndex i := fun n => by
    have hη : ∀ s ≤ Ray.endTime (around hWin z) γ n, (γ n).η s = (γ' n).η s := fun s hs => by
      rw [← (h.fine.walks.read hs).2, ← (h'.fine.walks.read (hs.trans (hT n).le)).2]
      exact add_right_cancel (run_match h h' ⟨n, hs⟩).2
    have a := hg.adm n
    have a' := hg'.adm n
    have hpre : (γ n).prefixTo ((γ n).exitTime (exhauster (around hWin z) n)) = (γ' n).prefixTo ((γ' n).exitTime (exhauster (around hWin z) n)) := by
      have e : (γ n).exitTime (exhauster (around hWin z) n) = (γ' n).exitTime (exhauster (around hWin z) n) := hT n
      rw [← e]
      exact N39_2Fin.prefix_congr hη
    obtain ⟨e, i, hi⟩ := N26_1Fin.past_unique a.good a'.good a.2.1.1 a'.2.1.1 (hp n) (hp' n) hpre
    refine ⟨i, ?_⟩
    have h1 := hi.absolute_eq le_rfl
    rw [← a'.fixed, ← e, ← h1]
    show ((γ n).absolute _).addIndex i = _
    rw [a.fixed]
  choose i hi using key
  have hstep : ∀ n, i (n + 1) = i n := fun n => by
    have h1 := (hg.cons n).2
    have h2 := (hg'.cons n).2
    rw [hi (n + 1), N25_1Fin.exitRay_addIndex, h1, hi n] at h2
    have h3 := congrFun (congrArg PlaneRay.U h2) 0
    have h4 : (γ n).U 0 + i (n + 1) * fullTurn = (γ n).U 0 + i n * fullTurn := h3
    have h5 : fullTurn ≠ 0 := by unfold fullTurn; positivity
    exact_mod_cast mul_right_cancel₀ h5 (add_left_cancel h4)
  refine ⟨i 0, funext fun n => ?_⟩
  have : ∀ n, i n = i 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
  rw [hi n, this n]; rfl

/-- **The landing gap fixes the number of turns.** -/
theorem turn_zero {k θ w d : ℝ} {e : Side} (hk : period k ≠ 0) (hf : N28_2Fin.Fine (around hWin z) γ) {i : ℤ}
    (h : (Passage.ray hWin z γ k θ).wallGap k x w e d) (h' : (Passage.ray hWin z (γ.addIndex i) k θ).wallGap k x w e d) : i = 0 := by
  obtain ⟨j, ⟨-, h1⟩, h2⟩ := h
  obtain ⟨j', ⟨-, h1'⟩, h2'⟩ := h'
  have e1 : j = j' := by
    have h3 : (j : ℝ) * period k = j' * period k := by
      rw [N43_1Fin.ray_offset] at h2'
      linarith
    exact_mod_cast mul_right_cancel₀ hk h3
  subst e1
  have hI : (Passage.ray hWin z (γ.addIndex i) k θ).I = Alive (around hWin z) γ := rfl
  have hI' : (Passage.ray hWin z γ k θ).I = Alive (around hWin z) γ := rfl
  have hpos : (Passage.ray hWin z (γ.addIndex i) k θ).pos = (Passage.ray hWin z γ k θ).pos := N43_1Fin.ray_pos _
  have hnb : (late (Alive (around hWin z) γ)).NeBot :=
    N43_2Fin.neBot_late (path_of_fine hf).ne (path_of_fine hf).op
  rw [hI, hpos] at h1'
  rw [hI'] at h1
  obtain ⟨u, h3, h4⟩ := (h1.and h1').exists
  have h5 := h4.2
  have h6 : (Passage.ray hWin z (γ.addIndex i) k θ).arg u = fun t => (Passage.ray hWin z γ k θ).arg u t + i * fullTurn := funext fun t => N43_1Fin.ray_arg i u t
  rw [h6] at h5
  have h7 := tendsto_nhds_unique h5 (h3.2.add_const _)
  have h8 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have h9 : (i : ℝ) * fullTurn = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 h9).resolve_right h8

/-- **Almost surely the ray is a function of the first arc.** -/
theorem ae_ray (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) {K : ℝ} {w : Word} (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H)
    (s : Side) : ∃ Ω₀ : Set HField, (∀ᵐ h ∂(w.unsigned K).law, h ∈ Ω₀) ∧ ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀,
      (inp K w z h).initial s = (inp K w z h').initial s → (inp K w z h).incoming s = (inp K w z h').incoming s := by
  have hk := dual_flowing hK
  have hb := steps_valid K w
  refine ⟨{h | ∃ x : ℝ, x ∉ w.breaks ∧ ((inp K w z h).initial s).finish = realPt x ∧ Run z ((inp K w z h).incoming s) ((inp K w z h).initial s) x ∧
      Rg (N28_4Fin.sd (dual K)) (around hWin z) ((inp K w z h).incoming s) ∧
      (Passage.ray hWin z ((inp K w z h).incoming s) (dual K) s.θ).wallGap (dual K) x ((w.unsigned K).value x) s.opp
        (s.opp.sign * (inp K w z h).contactGap s) ∧
      ∀ n, ((inp K w z h).incoming s n).passiveTo (((inp K w z h).incoming s n).exitTime (exhauster (around hWin z) n))}, ?_, ?_⟩
  · filter_upwards [vertexStep h25 K w z hK hw hz s, Rst.ae_run (θ := s.θ) hk.1 (by linarith [hk.2]) hb hz,
      N43_3Fin.ae_whole (θ := s.θ) hk.1 (by linarith [hk.2]) hb hz, N43_2Fin.ae_rg_half (θ := s.θ) hk.1 hb hz, gapStep h27 K w z hK hw hz s,
      N31_7Fin.ae_pas (h := id) hk.1 ⟨N43_1Fin.half_greenian.1, N43_1Fin.half_greenian.2.1, N43_1Fin.half_greenian.2.2.1, (mean_unsigned K w).1⟩ (version (θ := s.θ) hk.1 hb hz).2]
      with h h1 h2 ⟨g, hg⟩ h3 h4 h5
    obtain ⟨x, hx⟩ : ∃ x : ℝ, ((inp K w z h).initial s).finish = realPt x := by
      have hfin : ((inp K w z h).initial s).finish ∈ frontier half := by
        have h6 : (inp K w z h).initial s = Curve.ofRaw g := hg.eq
        rw [h6, N4_3Rep.finish_ofRaw]; exact hg.one
      rcases real_or_pole hfin with h6 | ⟨y, hy⟩
      · exact absurd (Or.inl h6) h1
      · exact ⟨y, hy⟩
    have hxb : x ∉ w.breaks := fun h6 => h1 (Or.inr (hx ▸ mem_image_of_mem _ h6))
    exact ⟨x, hxb, hx, h2 x hx, h3, (h4 x hxb hx).1, h5⟩
  · rintro h ⟨x, a1, a2, a3, a4, a5, a6⟩ h' ⟨x', b1, b2, b3, b4, b5, b6⟩ he
    have hxx : x = x' := by
      have : realPt x = realPt x' := by rw [← a2, ← b2, he]
      exact Complex.ofReal_injective (OnePoint.coe_injective this)
    subst hxx
    have hgap : (inp K w z h).contactGap s = (inp K w z h').contactGap s := by
      unfold ArmInput.contactGap ArmInput.land; rw [he]; rfl
    rw [he] at a3
    obtain ⟨i, hi⟩ := ray_of_path a3 b3 a4 b4 a6 b6
    rw [hgap] at a5
    have b5' := b5
    rw [hi] at b5'
    have h0 := turn_zero (N31_3Fin.period_pos hk.1).ne' a3.fine a5 b5'
    rw [hi, h0]
    refine funext fun n => ?_
    show _ = PlaneRay.addIndex _ 0
    unfold PlaneRay.addIndex; simp

end IGBlueprint.Lib.N43_5Fin
