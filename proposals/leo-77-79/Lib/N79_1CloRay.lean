import IGBlueprint.Lib.N27_5Fam
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.S60ShoreData

/-!
# Node 79.1, `RayStep`, the deterministic part: a helper just before a given time

`reads_clock`: the clock of the curve of a ray up to its exit from a window. `loc_simple`: this curve is simple near each time.
`helper_before`: when the ray has confined helpers, then for a disc around the point at the time `σ` and any `κ < σ` a piece of the ray between
`κ` and `σ` is a piece of another ray, which starts in the disc, up to the exit from the disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N43_1Fin (Reads Trk ex clock_pos_of_ne exists_phr)
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc localArc_cont low_alive isClosed_earlier)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N25_1Fin (Rg)

attribute [-instance] curveTopology

variable {U W : Window} {z : ℂ} {γ : Ray} {k φ : ℝ} {c : Curve}

/-- The clock of the curve `c` of the passage `a` up to the time `T`. -/
structure Clk (a : Passage) (c : Curve) (T : ℝ) (θ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn θ (Iic T)
  mem : ∀ t ≤ T, θ t ∈ Ioc (0:ℝ) 1
  top : θ T = 1
  surj : ∀ σ ∈ Ioc (0:ℝ) 1, ∃ t ≤ T, θ t = σ
  run : ∀ t ≤ T, c.run (θ t) = pt (a.pos t)
  part : ∀ t w, t < w → w ≤ T → c.part (θ t) (θ w) = a.piece t w

theorem reads_clock (hF : Fine (around U z) γ) (h : Reads U z γ W c) : ∃ T ∈ Alive (around U z) γ,
    (∀ t < T, (Passage.ray U z γ k φ).pos t ∈ points W) ∧ (Passage.ray U z γ k φ).pos T ∉ points W ∧
      ∃ θ, Clk (Passage.ray U z γ k φ) c T θ := by
  obtain ⟨T, hT, h1, h2, H, rfl⟩ := h
  set a := Passage.ray U z γ k φ with ha
  have hpos : ∀ t ≤ T, a.pos t = posAt (around U z) γ t + z := fun t ht => hF.pos_eq (low_alive hT ht)
  have pa : IsPath a := hF.isPath
  have harc : ∀ t w, t < w → w ≤ T → arc (fun t => posAt (around U z) γ t + z) t w = a.piece t w := fun t w htw hw => by
    refine N6_3.ofFun_congr fun r hr => ?_
    show pt (posAt (around U z) γ (t + (w - t) * r) + z) = pt (a.pos (t + (w - t) * r))
    rw [hpos _ (by nlinarith [hr.1, hr.2])]
  -- two times with different points
  have hne : ∀ t w, t < w → w ≤ T → ∃ r ∈ Icc t w, a.pos r ≠ a.pos w := fun t w htw hw => by
    obtain ⟨d, hd, -, -, hi, -⟩ := pa.arc w (low_alive hT hw)
    have hlt : max t (w - d) < w := max_lt htw (by linarith)
    refine ⟨max t (w - d), ⟨le_max_left _ _, hlt.le⟩, fun e => hlt.ne (hi ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, by linarith⟩ e)⟩
  have hL : 0 < Curve.clock H.raw 1 := by
    obtain ⟨r, hr, h3⟩ := hne (T - 1) T (by linarith) le_rfl
    refine clock_pos_of_ne (x := Trk.ti T r) (y := Trk.ti T T) ?_
    rw [H.at_ti hr.2, H.at_ti le_rfl]
    intro e
    refine h3 ?_
    rw [hpos _ hr.2, hpos _ le_rfl]; exact OnePoint.coe_injective e
  have hrun : ∀ t ≤ T, H.crv.run (phr H.raw (Trk.ti T t)) = pt (a.pos t) := fun t ht => by
    rw [hpos t ht, ← H.at_ti ht]; exact run_phr hL _
  have hpart : ∀ t w, t < w → w ≤ T → H.crv.part (phr H.raw (Trk.ti T t)) (phr H.raw (Trk.ti T w)) = a.piece t w := fun t w htw hw => by
    rw [← harc t w htw hw, ← H.ofRaw_arc htw hw]
    unfold Trk.crv
    rw [part_ofRaw hL (Trk.ti_mem (htw.le.trans hw)) (Trk.ti_mem hw) (Trk.ti_le htw.le)]
    exact N17_2Chart.ofFun_eq fun _ => rfl
  have hmono : StrictMonoOn (fun t => phr H.raw (Trk.ti T t)) (Iic T) := fun t _ w hw htw => by
    refine lt_of_le_of_ne (monotone_phr _ (Trk.ti_le htw.le)) fun e => ?_
    obtain ⟨r, hr, h3⟩ := hne t w htw hw
    have e1 : phr H.raw (Trk.ti T r) = phr H.raw (Trk.ti T w) :=
      le_antisymm (monotone_phr _ (Trk.ti_le hr.2)) ((show phr H.raw (Trk.ti T w) = phr H.raw (Trk.ti T t) from Eq.symm e).le.trans (monotone_phr _ (Trk.ti_le hr.1)))
    have e2 := hrun r (hr.2.trans hw)
    rw [e1, hrun w hw] at e2
    exact h3 (OnePoint.coe_injective e2).symm
  have htop : phr H.raw (Trk.ti T T) = 1 := by
    have : Trk.ti T T = 1 := by unfold Trk.ti; rw [sub_self, Real.exp_zero]
    rw [this, phr_one hL]
  refine ⟨T, hT, fun t ht => ?_, ?_, fun t => phr H.raw (Trk.ti T t), hmono, fun t ht => ⟨?_, (phr_mem _ _).2⟩, htop, fun σ hσ => ?_, hrun, hpart⟩
  · rw [hpos t ht.le]; exact h1 t ht
  · rw [hpos T le_rfl]; exact h2
  · exact (phr_mem H.raw (Trk.ti T (t - 1))).1.trans_lt (hmono (show t - 1 ≤ T by linarith) ht (by linarith))
  · obtain ⟨x, hx, e⟩ := exists_phr hL (a := 0) (b := 1) (y := σ) zero_le_one (by rw [phr_zero hL, phr_one hL]; exact ⟨hσ.1.le, hσ.2⟩)
    have hx0 : 0 < x := by
      refine lt_of_le_of_ne hx.1 fun h => ?_
      rw [← h, phr_zero hL] at e; exact hσ.1.ne e
    obtain ⟨t, ht, rfl⟩ := Trk.exists_ti (T := T) hx hx0
    exact ⟨t, ht, e⟩

/-- A curve which is simple near each of its inner times. -/
def LocSimple (c : Curve) : Prop := ∀ q ∈ Ioo (0:ℝ) 1, ∃ d > 0, InjOn c.run (Icc (q - d) (q + d))

theorem Clk.loc {a : Passage} {T : ℝ} {θ : ℝ → ℝ} (h : Clk a c T θ) (pa : ∀ t ≤ T, a.localArc t) : LocSimple c := by
  intro q hq
  obtain ⟨t, ht, rfl⟩ := h.surj q ⟨hq.1, hq.2.le⟩
  have htT : t < T := lt_of_le_of_ne ht fun e => by rw [e, h.top] at hq; exact lt_irrefl _ hq.2
  obtain ⟨d, hd, -, -, hi, -⟩ := pa t ht
  set l := t - d with hl
  set u := min (t + d) T with hu
  have hut : t < u := lt_min (by linarith) htT
  have huT : u ≤ T := min_le_right _ _
  have h1 : θ l < θ t := h.mono (show l ≤ T by linarith) ht (by linarith)
  have h2 : θ t < θ u := h.mono ht huT hut
  refine ⟨min (θ t - θ l) (θ u - θ t), lt_min (by linarith) (by linarith), ?_⟩
  have key : ∀ x ∈ Icc (θ t - min (θ t - θ l) (θ u - θ t)) (θ t + min (θ t - θ l) (θ u - θ t)), ∃ s ∈ Icc (t - d) (t + d), s ≤ T ∧ θ s = x := by
    intro x hx
    have hx1 : θ l ≤ x := by linarith [hx.1, min_le_left (θ t - θ l) (θ u - θ t)]
    have hx2 : x ≤ θ u := by linarith [hx.2, min_le_right (θ t - θ l) (θ u - θ t)]
    obtain ⟨s, hs, rfl⟩ := h.surj x ⟨(h.mem l (by linarith)).1.trans_le hx1, hx2.trans (h.mem u huT).2⟩
    exact ⟨s, ⟨(h.mono.le_iff_le (show l ≤ T by linarith) hs).1 hx1, ((h.mono.le_iff_le hs huT).1 hx2).trans (min_le_left _ _)⟩, hs, rfl⟩
  intro x hx y hy e
  obtain ⟨s, hs, hsT, rfl⟩ := key x hx
  obtain ⟨r, hr, hrT, rfl⟩ := key y hy
  rw [h.run s hsT, h.run r hrT] at e
  rw [hi hs hr (OnePoint.coe_injective e)]

/-- **A helper just before a given time.** -/
theorem helper_before {ι : Type} {y : ι → ℂ} {g : ι → Ray} (hF : Fine (around U z) γ) (hG : ∀ i, Fine (around U (y i)) (g i))
    (hrg : ∀ i, Rg (.flow k 0 0) (around U (y i)) (g i)) (hc : Reads U z γ W c)
    (hH : ∀ r u v, r < u → u < v → (Passage.ray U z γ k φ).freshInterval r v → ∀ O ∈ 𝓝 ((Passage.ray U z γ k φ).pos r),
      ∃ i, (Passage.ray U z γ k φ).confinedHelper (Passage.ray U (y i) (g i) k φ) k r u v O)
    {c' : ℂ} {δ : ℝ} {σ κ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) (hin : c.run σ ∈ pt '' ball c' δ) (hκ : κ < σ) :
    ∃ i, y i ∈ ball c' δ ∧ ∀ S, Reads U (y i) (g i) (win (ball c' δ)) S → ∃ u v : ℝ, κ < u ∧ u < v ∧ v < σ ∧ (c.part u v).subarc S := by
  set a := Passage.ray U z γ k φ with ha
  have pa : IsPath a := hF.isPath
  obtain ⟨T, hT, -, -, θ, hθ⟩ := reads_clock (k := k) (φ := φ) hF hc
  rw [← ha] at hθ
  obtain ⟨t₀, ht₀, rfl⟩ := hθ.surj σ ⟨hσ.1, hσ.2.le⟩
  have hball : a.pos t₀ ∈ ball c' δ := by
    obtain ⟨w, hw, e⟩ := hin
    rw [hθ.run t₀ ht₀] at e
    exact OnePoint.coe_injective e ▸ hw
  have hI : t₀ ∈ a.I := low_alive hT ht₀
  obtain ⟨ε, hε, hball'⟩ := Metric.eventually_nhds_iff.1 ((localArc_cont (pa.arc t₀ hI)).eventually (isOpen_ball.mem_nhds hball))
  -- a time after `κ`
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s₁ < t₀, κ ≤ θ s₁ := by
    rcases le_or_gt κ 0 with h | h
    · exact ⟨t₀ - 1, by linarith, h.trans (hθ.mem _ (by linarith)).1.le⟩
    · obtain ⟨s, hs, rfl⟩ := hθ.surj κ ⟨h, (hκ.trans hσ.2).le⟩
      exact ⟨s, (hθ.mono.lt_iff_lt hs ht₀).1 hκ, le_rfl⟩
  obtain ⟨r, u, h1, h2, h3, h4⟩ := hF.exists_fresh (p := .flow k 0 0) (θ := φ) (j := 0) hI (max_lt hs₁ (show t₀ - ε / 2 < t₀ by linarith))
  have h5 : s₁ < r := (le_max_left _ _).trans_lt h1
  have h6 : t₀ - ε / 2 < r := (le_max_right _ _).trans_lt h1
  have hnear : ∀ x, r ≤ x → x ≤ u → a.pos x ∈ ball c' δ := fun x hx hx' => hball' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨i, s, hs, t, ht, w, hw, htw, he, ⟨hp, -⟩, hf, -⟩ := hH r ((r + u) / 2) u (by linarith) (by linarith) h4 (ball c' δ)
    (isOpen_ball.mem_nhds (hnear r le_rfl h2.le))
  set b := Passage.ray U (y i) (g i) k φ with hb
  have pb : IsPath b := (hG i).isPath
  have hsu : s < u := by linarith [hs.2]
  -- the helper stays in the disc
  have hbt : ∀ x ≤ t, b.pos x ∈ ball c' δ := fun x hx => he (subset_closure ⟨x, ⟨low_alive ht hx, hx⟩, rfl⟩)
  have hbw : ∀ x ∈ Icc t w, b.pos x ∈ ball c' δ := fun x hx => by
    have e1 : pt (b.pos x) ∈ (b.piece t w).trace := by
      rw [N28_2Fin.piece_arc, N43_1Fin.trace_arc htw.le (pb.contIcc ht hw)]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hsI : s ∈ a.I := low_alive hT (by linarith [hs.2] : s ≤ T)
    have huI : u ∈ a.I := low_alive hT (h3.le.trans ht₀)
    rw [← hp, N28_2Fin.piece_arc, N43_1Fin.trace_arc hsu.le (pa.contIcc hsI huI)] at e1
    obtain ⟨_, ⟨x', hx', rfl⟩, e2⟩ := e1
    exact OnePoint.coe_injective e2 ▸ hnear x' (hs.1.le.trans hx'.1) hx'.2
  have hyi : y i ∈ ball c' δ := by
    obtain ⟨n, hn⟩ := ht
    obtain ⟨H, -⟩ := N43_1Fin.trk_level (hrg i) (y i) (n := n) hn
    refine he (mem_closure_of_tendsto H.bot ?_)
    filter_upwards [Iic_mem_atBot t] with x hx
    exact ⟨x, ⟨low_alive ⟨n, hn⟩ hx, hx⟩, (hG i).pos_eq (low_alive ⟨n, hn⟩ hx)⟩
  refine ⟨i, hyi, fun S hS => ?_⟩
  obtain ⟨T', -, -, hT', θ', hθ'⟩ := reads_clock (k := k) (φ := φ) (hG i) hS
  rw [← hb] at hθ' hT'
  rw [show points (win (ball c' δ)) = ball c' δ from isOpen_ball.interior_eq] at hT'
  have hwT : w ≤ T' := by
    by_contra hlt
    rw [not_le] at hlt
    rcases le_total T' t with h | h
    · exact hT' (hbt T' h)
    · exact hT' (hbw T' ⟨h, hlt.le⟩)
  have hsT : s ≤ T := by linarith [hs.2]
  have huT : u ≤ T := h3.le.trans ht₀
  refine ⟨θ s, θ u, hs₁'.trans_lt (hθ.mono (show s₁ ≤ T by linarith) hsT (by linarith [hs.1])), hθ.mono hsT huT hsu, hθ.mono huT ht₀ h3, ?_⟩
  refine ⟨θ' t, Ioc_subset_Icc_self (hθ'.mem t (htw.le.trans hwT)), θ' w, ⟨(hθ'.mono (htw.le.trans hwT) hwT htw).le, (hθ'.mem w hwT).2⟩, ?_⟩
  rw [hθ'.part t w htw hwT, hθ.part s u hsu huT, hp]

end IGBlueprint.Lib.N79_1Clo
