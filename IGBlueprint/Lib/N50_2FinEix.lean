import IGBlueprint.Lib.N50_2FinEmr
import IGBlueprint.Lib.N34_5FinPinBk
import IGBlueprint.Lib.N62_2FinTl

/-!
# Node 50.2, `TailStep`: rays which go on together land with the same terminal index

`arg_loc`: along a common arc of two rays of one field and one angle the secant arguments agree (from 31.5). `idx_eq`: two such rays which land
at a real point have the same terminal index there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_2Fin (Lnd Pl)
open IGBlueprint.Lib.N43_2Fin (mem_late)
open IGBlueprint.Lib.N25_6Fin (Alive)

/-- Two passages which follow each other on an interval. -/
theorem along_loc {A B : Passage} (pA : IsPath A) (pB : IsPath B) {T : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hA : Icc a b ⊆ A.I)
    (hB : Icc (T a) (T b) ⊆ B.I) (c : ContinuousOn T (Icc a b)) (m : StrictMonoOn T (Icc a b)) (he : ∀ s ∈ Icc a b, A.pos s = B.pos (T s))
    (iA : InjOn A.pos (Icc a b)) (iB : InjOn B.pos (Icc (T a) (T b))) : A.along B a b (T a) (T b) := by
  have h2 : T a < T b := m (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have cA := pA.cont.mono hA
  have p : A.piece a b = B.piece (T a) (T b) :=
    N27_3Fin.piece_of_follow hab cA (pB.cont.mono hB) ⟨T, c, m, rfl, rfl, fun s hs => (he s hs).symm⟩
  refine ⟨hab, h2.ne, hA, by rwa [uIcc_of_lt h2], N31_8Fin.simple_arc (x := A.pos) hab cA iA, p, iA, ?_⟩
  rwa [uIcc_of_lt h2]

/-- **Equal arguments along a common arc.** -/
theorem arg_loc {A B : Passage} {k θ : ℝ} (hχ : 0 < chi k) (pA : IsPath A) (pB : IsPath B) (oA : IsOpen A.I) (oB : IsOpen B.I) (hO : A.offset = B.offset)
    {U : Window} (hb : A.bankDeltas B (0 : Fld U) k θ θ) {T : ℝ → ℝ} {t r : ℝ} (hr : 0 < r) (htA : t ∈ A.I) (htB : T t ∈ B.I)
    (hU : A.pos t ∈ points U) (c : ContinuousOn T (Ioo (t-r) (t+r))) (m : StrictMonoOn T (Ioo (t-r) (t+r)))
    (he : ∀ s ∈ Ioo (t-r) (t+r), A.pos s = B.pos (T s)) : ∀ᶠ s in 𝓝[>] t, A.arg t s = B.arg (T t) (T s) := by
  have ht : Ioo (t-r) (t+r) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have k₂ : ContinuousAt T t := c.continuousAt ht
  obtain ⟨d₁, hd₁, -, -, i₁, -⟩ := pA.arc t htA
  obtain ⟨d₂, hd₂, j₂, -, i₂, -⟩ := pB.arc (T t) htB
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht (oA.mem_nhds htA)) (inter_mem (Icc_mem_nhds (show t - d₁ < t by linarith)
    (show t < t + d₁ by linarith)) (k₂ (Icc_mem_nhds (show T t - d₂ < T t by linarith) (show T t < T t + d₂ by linarith)))))
  set a := t - ρ / 2 with ha
  set b := t + ρ / 2 with hb'
  have hat : a < t := by rw [ha]; linarith
  have htb : t < b := by rw [hb']; linarith
  have hI : ∀ s ∈ Icc a b, s ∈ ball t ρ := fun s hs => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hI' : Icc a b ⊆ Ioo (t-r) (t+r) := fun s hs => (hsub (hI s hs)).1.1
  have ma := left_mem_Icc.2 (hat.trans htb).le
  have mb := right_mem_Icc.2 (hat.trans htb).le
  have mt : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have n₂ := m.mono hI'
  have hs2 : Icc (T a) (T b) ⊆ Icc (T t - d₂) (T t + d₂) := Icc_subset_Icc (hsub (hI a ma)).2.2.1 (hsub (hI b mb)).2.2.2
  have hal := along_loc pA pB (hat.trans htb) (fun s hs => (hsub (hI s hs)).1.2) (hs2.trans j₂) (c.mono hI') n₂ (fun s hs => he s (hI' hs))
    (i₁.mono (Icc_subset_Icc (hsub (hI a ma)).2.1.1 (hsub (hI b mb)).2.1.2)) (i₂.mono hs2)
  obtain ⟨n, hn⟩ := hb _ _ _ _ hal
  have huv : T a < T b := n₂ ma mb (hat.trans htb)
  have h2 : T t ∈ uIoo (T a) (T b) := by rw [uIoo_of_lt huv]; exact ⟨n₂ ma mt hat, n₂ mt mb htb⟩
  obtain ⟨G, hG⟩ := N27_3Fin.exists_straight (pA.arc t htA)
  have h3 := hn _ ⟨hat, htb⟩ _ h2 (he t (hI' mt)) .left
  -- a small side in the window
  have hO' : IsOpen (points U) := U.isOpen
  have h0 : G.F.symm 0 ∈ points U := by rw [← hG.2.1, G.F.symm_apply_apply]; exact hU
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 (G.F.symm.continuous.continuousAt.preimage_mem_nhds (hO'.mem_nhds h0))
  have h4 := h3.2 G hG R hR (fun w hw => by
    have := hRs (show G.F w ∈ ball 0 R by rw [mem_ball_zero_iff]; exact hw.1)
    rwa [mem_preimage, G.F.symm_apply_apply] at this) 0 fun ψ _ => by simp
  rw [← h4] at h3
  have h5 := h3.1
  simp only [ite_eq_left huv] at h5
  have h6 : Tendsto (fun s => (s, T s)) (𝓝[>] t) (𝓝 (t, T t)) := (continuousAt_id.prodMk k₂).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [h6.eventually h5, Ioo_mem_nhdsGT htb] with s hs hsI
  have ms : s ∈ Icc a b := ⟨hat.le.trans hsI.1.le, hsI.2.le⟩
  have h7 := hs hsI.1 hsI.2
    (by rw [uIoo_of_lt huv]; exact ⟨n₂ ma ms (hat.trans hsI.1), n₂ ms mb hsI.2⟩) (he s (hI' ms))
  have h8 := n₂ mt ms hsI.1
  rw [min_eq_left h8.le, max_eq_right h8.le, hO] at h7
  unfold straightValue at h7
  have h9 : chi k * (A.arg t s - B.arg (T t) (T s)) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left hχ.ne')

/-- The matching as a function. -/
def ext {s t : ℝ} (e : Ici s ≃o Ici t) (r : ℝ) : ℝ := e ⟨max r s, mem_Ici.2 (le_max_right _ _)⟩

section Ext

variable {s t : ℝ} (e : Ici s ≃o Ici t)

theorem ext_eq {r : ℝ} (h : s ≤ r) : ext e r = e ⟨r, h⟩ := by
  have h1 : (⟨max r s, mem_Ici.2 (le_max_right _ _)⟩ : Ici s) = ⟨r, h⟩ := Subtype.ext (max_eq_left h)
  exact congrArg (fun u : Ici s => (e u : ℝ)) h1

theorem ext_cont : Continuous (ext e) :=
  continuous_subtype_val.comp (e.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))

theorem ext_mono : StrictMonoOn (ext e) (Ici s) := fun r hr r' hr' h => by
  rw [ext_eq e hr, ext_eq e hr']; exact e.strictMono h

theorem ext_ge {r : ℝ} : t ≤ ext e r := (e _).2

end Ext

variable {z w : ℂ} {γ δ : Ray} {x k θ : ℝ}

/-- **The same terminal index.** -/
theorem idx_eq (hχ : 0 < chi k) (ha : Lnd z γ x) (hb : Lnd w δ x) (pa : Pl z γ) (pb : Pl w δ) {S : Set ℂ} {s t : ℝ}
    (hM : Mrg (N43_1Fin.pos hWin z γ) (N43_1Fin.pos hWin w δ) (Alive (around hWin z) γ) (Alive (around hWin w) δ) S z w s t) {U : Window} (hU : points U = H)
    (hd : (Passage.ray hWin z γ k θ).bankDeltas (Passage.ray hWin w δ k θ) (0 : Fld U) k θ θ) {i j : ℤ}
    (hi : (Passage.ray hWin z γ k θ).terminalIndex x i) (hj : (Passage.ray hWin w δ k θ).terminalIndex x j) : i = j := by
  set A := Passage.ray hWin z γ k θ with hAd
  set B := Passage.ray hWin w δ k θ with hBd
  set X := N43_1Fin.pos hWin z γ
  set Y := N43_1Fin.pos hWin w δ
  set I := Alive (around hWin z) γ
  set J := Alive (around hWin w) δ
  have hAp : ∀ r ∈ I, A.pos r = X r := fun r hr => N43_1Fin.ray_pos_eq ha.fine hr
  have hBp : ∀ r ∈ J, B.pos r = Y r := fun r hr => N43_1Fin.ray_pos_eq hb.fine hr
  have hmax : ∀ {L : Set ℝ} {p r : ℝ}, p ∈ L → r ∈ L → max p r ∈ L := fun {L p r} hp hr => by
    rcases max_choice p r with e | e <;> rw [e] <;> assumption
  obtain ⟨a₀, ha₀, a1⟩ := ha.log_close
  obtain ⟨a₁, ha₁, -⟩ := ha.tail pa
  obtain ⟨a₂, ha₂, a3⟩ := (mem_late ha.path.ne).1 hi.2
  obtain ⟨b₀, hb₀, b1⟩ := hb.log_close
  obtain ⟨b₁, hb₁, b2⟩ := hb.tail pb
  obtain ⟨b₂, hb₂, b3⟩ := (mem_late hb.path.ne).1 hj.2
  obtain ⟨u, hu, u', hu', c1, c2, e₀, hsu, he₀, m₀⟩ := hM.far _ (hmax (hmax ha₀ ha₂) hM.hs) _ (hmax (hmax hb₀ hb₁) (hmax hb₂ hM.ht))
  have c3 : a₀ < u := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt c1
  have c4 : a₂ < u := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt c1
  have c5 : s < u := (le_max_right _ _).trans_lt c1
  have d3 : b₀ < u' := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt c2
  have d4 : b₁ < u' := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt c2
  have d5 : b₂ < u' := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt c2
  have hXY : X u = Y u' := by rw [← he₀]; exact (m₀ ⟨u, hsu⟩ le_rfl).symm
  obtain ⟨C1, C2⟩ := ha.arg_late (k := k) (θ := θ) a1 hu c3
  obtain ⟨D1, D2⟩ := hb.arg_late (k := k) (θ := θ) b1 hu' d3
  have pA : IsPath A := ha.fine.isPath
  have pB : IsPath B := hb.fine.isPath
  have oA : IsOpen A.I := ha.path.op
  have oB : IsOpen B.I := hb.path.op
  have hO : A.offset = B.offset := by rw [hAd, hBd, N31_5Fin.offset_ray, N31_5Fin.offset_ray]
  -- equal arguments at late common times
  have key : ∀ c ∈ I, ∀ c' ∈ J, ∃ T ∈ I, ∃ T' ∈ J, c < T ∧ c' < T' ∧ A.arg u T = B.arg u' T' := fun c hc c' hc' => by
    obtain ⟨T, hT, T', hT', l1, l2, e, hsT, heT, m⟩ := hM.far _ (hmax hc hu) _ (hmax hc' hu')
    have l3 : u < T := (le_max_right _ _).trans_lt l1
    have l4 : u' < T' := (le_max_right _ _).trans_lt l2
    refine ⟨T, hT, T', hT', (le_max_left _ _).trans_lt l1, (le_max_left _ _).trans_lt l2, ?_⟩
    have fT : ext e T = T' := (ext_eq e hsT).trans heT
    have fm : ∀ r, s ≤ r → r ≤ T → ext e r ≤ T' ∧ ext e r ∈ J ∧ Y (ext e r) = X r := fun r h1 h2 => by
      have h3 : ext e r ≤ T' := by rw [← fT]; exact (ext_mono e).monotoneOn (mem_Ici.2 h1) (mem_Ici.2 hsT) h2
      exact ⟨h3, alive_down hT' h3, by rw [ext_eq e h1]; exact m ⟨r, h1⟩ h2⟩
    have fu : ext e u = u' := by
      obtain ⟨-, g2, g3⟩ := fm u hsu l3.le
      exact b2 u' hu' d4 _ g2 (g3.trans hXY)
    have hIoc : Ioc u T ⊆ I ∩ Ioi u := fun r hr => ⟨alive_down hT hr.2, hr.1⟩
    have hmp : MapsTo (ext e) (Ioc u T) (J ∩ Ioi u') := fun r hr =>
      ⟨(fm r (hsu.trans hr.1.le) hr.2).2.1, by rw [← fu]; exact ext_mono e (mem_Ici.2 hsu) (mem_Ici.2 (hsu.trans hr.1.le)) hr.1⟩
    obtain ⟨n, hn⟩ := N29_7Fin.arg_const (S := Ioc u T) isPreconnected_Ioc (x := A.arg u) (y := fun r => B.arg u' (ext e r)) (z := fun r => X r - X u)
      (C1.mono hIoc) (D1.comp (ext_cont e).continuousOn hmp) (fun r hr => C2 r (hIoc hr)) fun r hr => by
        have := D2 _ (hmp hr)
        rwa [show N43_1Fin.pos hWin w δ (ext e r) = X r from (fm r (hsu.trans hr.1.le) hr.2).2.2, show N43_1Fin.pos hWin w δ u' = X u from hXY.symm] at this
    have hr0 : 0 < min (u - s) (T - u) := lt_min (by linarith) (by linarith)
    have hin : ∀ r ∈ Ioo (u - min (u - s) (T - u)) (u + min (u - s) (T - u)), s ≤ r ∧ r ≤ T := fun r hr =>
      ⟨by linarith [hr.1, min_le_left (u - s) (T - u)], by linarith [hr.2, min_le_right (u - s) (T - u)]⟩
    have hloc := arg_loc (T := ext e) hχ pA pB oA oB hO hd hr0 hu (by rw [fu]; exact hu') (by rw [hU, hAp u hu]; exact ha.path.maps hu)
      (ext_cont e).continuousOn ((ext_mono e).mono fun r hr => (hin r hr).1) fun r hr => by
        obtain ⟨g1, g2⟩ := hin r hr
        rw [hAp r (alive_down hT g2), hBp _ (fm r g1 g2).2.1]; exact (fm r g1 g2).2.2.symm
    obtain ⟨r, h1, h2⟩ := (hloc.and (Ioc_mem_nhdsGT l3)).exists
    have h3 := hn r h2
    rw [h1, fu] at h3
    have h4 : (n : ℝ) * (2 * π) = 0 := by linarith
    have h5 := hn T ⟨l3, le_rfl⟩
    rw [h4, add_zero, fT] at h5
    exact h5
  have L1 := (a3 ⟨hu, c4⟩).2
  have L2 := (b3 ⟨hu', d5⟩).2
  rw [hAp u hu] at L1
  rw [hBp u' hu', ← hXY] at L2
  have hEq : ((x : ℂ) - X u).arg + i * fullTurn = ((x : ℂ) - X u).arg + j * fullTurn := by
    by_contra hne
    obtain ⟨O, O', hO1, hO2, hx1, hx2, hdis⟩ := t2_separation hne
    obtain ⟨p, hp, q1⟩ := (mem_late ha.path.ne).1 (L1 (hO1.mem_nhds hx1))
    obtain ⟨p', hp', q2⟩ := (mem_late hb.path.ne).1 (L2 (hO2.mem_nhds hx2))
    obtain ⟨T, hT, T', hT', l1, l2, he⟩ := key p hp p' hp'
    refine disjoint_left.1 hdis (q1 ⟨hT, l1⟩) ?_
    rw [he]; exact q2 ⟨hT', l2⟩
  have h4 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  exact_mod_cast mul_right_cancel₀ h4.ne' (add_left_cancel hEq)

end IGBlueprint.Lib.N50_2Fin.TailE
