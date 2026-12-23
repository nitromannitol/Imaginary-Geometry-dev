import IGBlueprint.Lib.N79_1RulPstMvlMov
import IGBlueprint.Lib.N79_1RulLauTwo

/-!
# `MoveLevel`: the field at a wall point on a line of the edge

`edge_turn`: where the line runs along a line of the edge, the field has the height of a flow line for the turn moved by one whole number `k`.
`seen_edge`: near such a point the line is also in the open strip, where the number is 0; so `k = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulPstMvl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulPstVal
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit real_mem half_mono)
open IGBlueprint.Lib.N79_1Rul.Ray (Rim Turns shift_arg)
open IGBlueprint.Lib.N79_1Rul.Lau (Hug Run Thin FieldAt off_near one_turn)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N26_2 (halfDisk_mono)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {A L : Curve} {h : Fld I.window} {e : Side} {r M c ε u v α β : ℝ} {W : ℂ} {f : ℂ → ℂ}
  {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {S : Set ℂ} {τ : ℝ → ℝ}

/-- A small half disc in the strip is read one to one in the window. -/
theorem look_inj (hI : I.marked) (h0 : 0 < r) (hc : ContinuousOn f (closure (halfDisk r))) (hi : InjOn f (closure (halfDisk r)))
    (hm : MapsTo f (halfDisk r) I.openStrip) : ∃ ρ ∈ Ioo 0 r, InjOn (fun w => look I (f w)) (halfDisk ρ) := by
  have h00 : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := real_mem h0 ⟨by linarith, h0.le⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.1 (hc _ h00) 1 one_pos
  have h1 : 0 < min δ r := lt_min hδ h0
  have hle : min δ r / 2 ≤ r := by linarith [min_le_right δ r]
  have him : ∀ z ∈ halfDisk (min δ r / 2), |(f z).im - (f ((0 : ℝ) : ℂ)).im| < 1 := fun z hz => by
    have h2 := hb (subset_closure (halfDisk_mono hle hz)) (by
      rw [Complex.ofReal_zero, dist_zero_right]; linarith [mem_ball_zero_iff.1 hz.2, min_le_left δ r])
    rw [dist_eq_norm] at h2
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt h2
  refine ⟨min δ r / 2, ⟨by linarith, by linarith [min_le_right δ r]⟩, fun x hx y hy hxy => ?_⟩
  refine hi (subset_closure (halfDisk_mono hle hx)) (subset_closure (halfDisk_mono hle hy)) ?_
  refine N79_1Pos.inj_near hI (S := f '' halfDisk (min δ r / 2)) (by rintro _ ⟨z, hz, rfl⟩; exact hm (halfDisk_mono hle hz)) ?_ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxy
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  have h1 := abs_lt.1 (him v hv); have h2 := abs_lt.1 (him w hw)
  have h3 := Real.pi_gt_three
  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The field along a line of the edge**, up to one whole number. -/
theorem edge_turn (hI : I.marked) (gr : Graph M A W) (hL : Hug I L c ε) (hF : FieldAt p I s L h) (hr : Run A L u v α β τ) :
    ∃ k : ℤ, ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Shore A (bare I A) e 1 r f → Fit I A e r f T a →
      (∃ s₀ ∈ Ioo u v, f ((0 : ℝ) : ℂ) = value (A.run s₀)) → Seen p I h r f (fun z => a z - k * fullTurn) (Rai.level p s e) := by
  obtain ⟨S, hS, -, hl⟩ := hF
  obtain ⟨k, hk⟩ := one_turn gr hr hS
  refine ⟨k, fun e r f T a b F ⟨s₀, hs₀, hf0⟩ => ?_⟩
  obtain ⟨ρ, c1, c2, c3⟩ := shore_clock b (line_cont gr) ((line_inj gr).mono Ioo_subset_Icc_self)
  obtain ⟨hr0, hfc, hfi, hfd, hfm, -, hfo⟩ := id b
  have z0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr0.le⟩
  have e0 : ρ 0 = s₀ := line_inj gr (Ioo_subset_Icc_self (c3 0 z0).1) (Ioo_subset_Icc_self (hr.pos hs₀)) ((c3 0 z0).2.symm.trans hf0)
  obtain ⟨δ, hδ, hnear⟩ := off_near hI hL hr hs₀
  rw [← hf0] at hnear
  obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.1 (hfc _ (real_mem hr0 z0)) δ hδ
  obtain ⟨η', hη', hball'⟩ := Metric.eventually_nhds_iff_ball.1
    ((c1.continuousAt (Icc_mem_nhds (by linarith) hr0)).eventually (e0 ▸ Ioo_mem_nhds hs₀.1 hs₀.2 : Ioo u v ∈ 𝓝 (ρ 0)))
  have hm : 0 < min (min η η') r := lt_min (lt_min hη hη') hr0
  obtain ⟨r', hr'⟩ : ∃ r', r' = min (min η η') r / 2 := ⟨_, rfl⟩
  have hr1 : 0 < r' := by rw [hr']; linarith
  have q1 : r' < η := by rw [hr']; linarith [min_le_left (min η η') r, min_le_left η η']
  have q2 : r' < η' := by rw [hr']; linarith [min_le_left (min η η') r, min_le_right η η']
  have hle : r' ≤ r := by rw [hr']; linarith [min_le_right (min η η') r]
  have hI' : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hle
  have hcl : closure (halfDisk r') ⊆ closure (halfDisk r) := closure_mono (half_mono hle)
  have F' := F.shrink hle
  have htime : ∀ x ∈ Icc (-r') r', ρ x ∈ Ioo u v := fun x hx => hball' x (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact (abs_le.2 hx).trans_lt q2)
  have hτA : ∀ x ∈ Icc (-r') r', ∀ t ∈ Ioo (0 : ℝ) 1, f (x : ℝ) = value (L.run t) →
      ∃ t' ∈ Ioo u v, t = τ t' ∧ f (x : ℝ) = value (A.run t') := fun x hx t ht e' => by
    have ht' := htime x hx
    have e1 := (c3 x (hI' hx)).2
    refine ⟨ρ x, ht', hL.inj ⟨ht.1.le, ht.2.le⟩ ⟨(hr.mem ht').1, (hr.mem ht').2.le⟩ ?_, e1⟩
    show value (L.run t) = value (L.run (τ (ρ x)))
    rw [← e', e1, hr.run _ ht']
  have hrim : Rim I L e 0 1 r' f := by
    refine ⟨hr1, hfc.mono hcl, hfi.mono hcl, hfd.mono (half_mono hle), fun z hz => ?_, fun x hx => ?_, fun x hx y hy hxy t ht t₁ ht₁ e1 e2 => ?_⟩
    · have h4 := hfm (half_mono hle hz)
      refine ⟨h4.1, hnear _ (hball (subset_closure (half_mono hle hz)) ?_) h4.1 fun x hx => h4.2 x (Ioo_subset_Icc_self (hr.pos hx))⟩
      rw [Complex.ofReal_zero, dist_zero_right]; exact (mem_ball_zero_iff.1 hz.2).trans q1
    · have ht' := htime x hx
      exact ⟨τ (ρ x), ⟨hr.a0.trans_lt (hr.maps _ ht').1, (hr.mem ht').2⟩, by rw [(c3 x (hI' hx)).2, hr.run _ ht']⟩
    · obtain ⟨x', hx', rfl, e1'⟩ := hτA x hx t ht e1
      obtain ⟨y', hy', rfl, e2'⟩ := hτA y hy t₁ ht₁ e2
      have h4 := hfo x (hI' hx) y (hI' hy) hxy x' (hr.pos hx') y' (hr.pos hy') e1' e2'
      cases e
      · exact hr.mono hx' hy' h4
      · exact hr.mono hy' hx' h4
  have hturns : Turns L e 0 1 r' f S (fun z w => T z w - k * fullTurn) (fun z => a z - k * fullTurn) := by
    refine ⟨⟨F'.1.1.sub continuousOn_const, fun z hz w hw hzw => ⟨shift_arg (F'.1.2 z hz w hw hzw).1 k, by
      simp only [(F'.1.2 z hz w hw hzw).2]⟩⟩, fun z hz => (F'.2.1 z hz).sub_const _, fun x hx y hy t ht t₁ ht₁ e1 e2 h12 => ?_⟩
    obtain ⟨x', hx', rfl, e1'⟩ := hτA x hx t ht e1
    obtain ⟨y', hy', rfl, e2'⟩ := hτA y hy t₁ ht₁ e2
    have h4 : x' < y' := (hr.mono.lt_iff_lt hx' hy').1 h12
    have h6 : logSecants univ (ext A) x' y' = T (x : ℝ) (y : ℝ) + e.select 0 π := F'.2.2 x hx y hy x' (hr.pos hx') y' (hr.pos hy') e1' e2' h4
    rw [← hk x' hx' y' hy' h4, h6]; ring
  exact Seen.large (hl e r' f _ _ hrim hturns) hle

/-- **The field at a wall point on a line of the edge.** -/
theorem seen_edge (hp : p.good) (hI : I.marked) (gr : Graph M A W) (hL : Hug I L c ε) (hF : FieldAt p I s L h) (hth : Thin L) (hr : Run A L u v α β τ)
    (hold : ∀ t ∈ Ioo (0 : ℝ) 1, ext A t ∈ I.openStrip → Hold p I s A h t 0) (b : Shore A (bare I A) e 1 r f) (F : Fit I A e r f T a)
    (h0 : ∃ s₀ ∈ Ioo u v, f ((0 : ℝ) : ℂ) = value (A.run s₀)) : Seen p I h r f a (Rai.level p s e) := by
  obtain ⟨k, hk⟩ := edge_turn (p := p) (s := s) (h := h) hI gr hL hF hr
  have key : k = 0 := by
    obtain ⟨s₀, hs₀, hf0⟩ := h0
    obtain ⟨ρ, c1, c2, c3⟩ := shore_clock b (line_cont gr) ((line_inj gr).mono Ioo_subset_Icc_self)
    obtain ⟨hr0, hfc, hfi, hfd, hfm, -, -⟩ := id b
    have z0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr0.le⟩
    have e0 : ρ 0 = s₀ := line_inj gr (Ioo_subset_Icc_self (c3 0 z0).1) (Ioo_subset_Icc_self (hr.pos hs₀)) ((c3 0 z0).2.symm.trans hf0)
    obtain ⟨η', hη', hball'⟩ := Metric.eventually_nhds_iff_ball.1
      ((c1.continuousAt (Icc_mem_nhds (by linarith) hr0)).eventually (e0 ▸ Ioo_mem_nhds hs₀.1 hs₀.2 : Ioo u v ∈ 𝓝 (ρ 0)))
    have hm : 0 < min η' r := lt_min hη' hr0
    obtain ⟨y, hy⟩ : ∃ y, y = min η' r / 2 := ⟨_, rfl⟩
    have y0 : 0 < y := by rw [hy]; linarith
    have q2 : y < η' := by rw [hy]; linarith [min_le_left η' r]
    have q3 : y < r := by rw [hy]; linarith [min_le_right η' r]
    have hyr : y ∈ Icc (-r) r := ⟨by linarith, q3.le⟩
    have t0 : ρ 0 ∈ Ioo u v := e0 ▸ hs₀
    have t1 : ρ y ∈ Ioo u v := hball' y (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos y0]; exact q2)
    have hne : ρ 0 ≠ ρ y := fun e' => (c2 z0 hyr y0).ne (by simp only [e'])
    -- a time in the open strip
    have hlt : min (ρ 0) (ρ y) < max (ρ 0) (ρ y) := min_lt_max.2 hne
    have tl : min (ρ 0) (ρ y) ∈ Ioo u v := ⟨lt_min t0.1 t1.1, (min_le_left _ _).trans_lt t0.2⟩
    have th : max (ρ 0) (ρ y) ∈ Ioo u v := ⟨t0.1.trans_le (le_max_left _ _), max_lt t0.2 t1.2⟩
    obtain ⟨q, hq, hq'⟩ := hth _ _ (hr.mem tl).1 (hr.mono tl th hlt) (hr.mem th).2.le
    obtain ⟨s', hs', rfl⟩ := hr.surj q ⟨(hr.maps _ tl).1.trans hq.1, hq.2.trans (hr.maps _ th).2⟩
    have l1 := (hr.mono.lt_iff_lt tl hs').1 hq.1
    have l2 := (hr.mono.lt_iff_lt hs' th).1 hq.2
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (c1.mono (by rw [uIcc_of_le y0.le]; exact Icc_subset_Icc z0.1 hyr.2)) (show s' ∈ uIcc (ρ 0) (ρ y) from ⟨l1.le, l2.le⟩)
    rw [uIcc_of_le y0.le] at hx
    have hxr : x ∈ Icc (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hst : f (x : ℝ) ∈ I.openStrip := by
      rw [(c3 x hxr).2, hr.run _ hs']
      exact hL.strip ⟨(hr.mem hs').1, (hr.mem hs').2.le⟩ hq'
    -- the chart around it
    have hax : |x| = x := abs_of_nonneg hx.1
    obtain ⟨r₁, h1⟩ : ∃ r₁, r₁ = r - x := ⟨_, rfl⟩
    have r0 : 0 < r₁ := by rw [h1]; linarith [hx.2]
    have hx1 : |x| + r₁ ≤ r := by rw [hax, h1]; linarith
    have b1 := shore_move (S' := bare I A) b r0 hx1 fun w hw => hfm (move_half hx1 hw)
    have F1 := fit_move F hx1
    have e1 : ((0 : ℝ) : ℂ) + (x : ℂ) = (x : ℂ) := by simp
    have K1 := seen_strip (p := p) (s := s) (h := h) hI gr b1 F1 fun t ht e' => hold t ht (by
      simp only [e1] at e'
      rw [Graph.ext_mid (Ioo_subset_Icc_self ht), ← e']; exact hst)
    have K2 := hk e r₁ _ _ _ b1 F1 ⟨ρ x, hs', by simp only [e1]; exact (c3 x hxr).2⟩
    obtain ⟨d1, d2, d3, d4, d5, -, -⟩ := id b1
    have hms : MapsTo (fun w => f (w + (x : ℂ))) (halfDisk r₁) I.openStrip := fun w hw => (d5 hw).1
    obtain ⟨r₂, hr₂, hi⟩ := look_inj hI d1 d2 d3 hms
    have hs := halfDisk_mono hr₂.2.le
    have h5 := seen_turn hI hr₂.1 (d4.mono hs) hi (hms.mono_left hs) ((fit_lift d4 d3 F1).1.mono hs) (K1.small hr₂.1) (K2.small hr₂.1)
    have h6 : chi p.q ≠ 0 := (N28_4Fin.chi_pos' (show flowing p.q from hp.1)).ne'
    have h7 : (k : ℝ) = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h6)).resolve_right Real.two_pi_pos.ne'
    exact_mod_cast h7
  have h1 := hk e r f T a b F h0
  rw [key] at h1
  simpa using h1

end IGBlueprint.Lib.N79_1RulPstMvl
