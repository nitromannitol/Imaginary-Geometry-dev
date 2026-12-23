import IGBlueprint.Lib.N72_6FinCelArg

/-!
# Node 72.6, the cells: the grounded turn, zero on the traced intervals

`turn_of`: every cell of a band has a grounded turn whose argument is zero on the traced intervals, with boundary values from above. The turn is continued below the line by
reflection. On a traced interval the side `s` is on the side `s` of zero and runs outward.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Gst Grd wk)
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H ar0_pos ar0_neg)
open IGBlueprint.Lib.N66_1Fin (Clk cell_clk sgn_tend sgn_sq)

variable {Z : BankPair} {X : Curve} {C : Chamber} {f : SphereMap}

/-- The turn below the line by reflection. -/
def refl (τ : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := if w ∈ closure H then τ z w else τ z (conj w)

theorem refl_grd {τ : ℂ → ℂ → ℝ} (h : Grd Z f τ) : Grd Z f (refl τ) := by
  refine ⟨⟨h.pair.1.congr fun q hq => ite_eq_left hq.2.1, fun z hz w hw hne => ?_⟩, fun s x hx t ht e z hz hne hr => ?_⟩
  · unfold refl; rw [ite_eq_left hw, ite_eq_left hz]; exact h.pair.2 z hz w hw hne
  · unfold refl; rw [ite_eq_left hz]; exact h.arg s x hx t ht e z hz hne hr

theorem quot_re (a a' b x : ℝ) : (((b : ℂ) - x) / ((a' : ℂ) - a)) = (((b - x) / (a' - a) : ℝ) : ℂ) := by push_cast; rfl

theorem side_pos {s : Side} {r v u : ℝ} (h : 0 < u / (s.sign * r - s.sign * v)) : (v < r → 0 < s.sign * u) ∧ (r < v → s.sign * u < 0) := by
  rw [← mul_sub] at h
  constructor <;> intro hr <;> cases s <;> simp only [Side.sign] at h ⊢
  · have := (div_pos_iff.1 h).resolve_left fun h => by linarith [h.2]
    linarith [this.1]
  · have := (div_pos_iff.1 h).resolve_right fun h => by linarith [h.2]
    linarith [this.1]
  · have := (div_pos_iff.1 h).resolve_right fun h => by linarith [h.2]
    linarith [this.1]
  · have := (div_pos_iff.1 h).resolve_left fun h => by linarith [h.2]
    linarith [this.1]

/-- **On a traced interval the side runs outward, and the secants there have no turn.** -/
theorem trace_out (G : Gst Z X C f) {τ : ℂ → ℂ → ℝ} (hτ : Grd Z f τ) {s : Side} {v : ℝ} (hv : 0 < v)
    (h : ∀ᶠ r in 𝓝 v, f (realPt (s.sign * r)) ∈ range realPt) :
    (∀ ε > 0, ∃ ρ > 0, ∀ z ∈ ball ((s.sign * v : ℝ) : ℂ) ρ ∩ closure H, ∀ w ∈ ball ((s.sign * v : ℝ) : ℂ) ρ ∩ closure H, z ≠ w → |τ z w| < ε) ∧
      ∀ t : ℝ, f (realPt (s.sign * v)) = realPt t → 0 < s.sign * t ∧ ∀ᶠ r in 𝓝[<] v, ∀ t' : ℝ, f (realPt (s.sign * r)) = realPt t' → 0 < s.sign * (t - t') := by
  set y : ℝ := s.sign * v
  have hF : ∀ {a t : ℝ}, f (realPt a) = realPt t → localCoord f a = t := fun {a t} e => by show value (f (realPt a)) = _; rw [e]; rfl
  have hreal : ∀ᶠ z : ℝ in 𝓝 y, (localCoord f z).im = 0 := by
    filter_upwards [(sgn_tend s v).eventually h] with z hz
    rw [sgn_sq] at hz
    obtain ⟨t, ht⟩ := hz
    rw [hF ht.symm, Complex.ofReal_im]
  obtain ⟨c, δ, hδ, n1, n2, n3⟩ := near_const G hτ.pair hreal
  obtain ⟨φ, Q⟩ := cell_clk (d := ⟨f, τ, ⟨fun _ => 0, ∅⟩⟩) G s
  obtain ⟨pW, zW, iW⟩ := G.path s
  have hrun : ∀ r > 0, wk Z s (φ r) = localCoord f ((s.sign * r : ℝ) : ℂ) := fun r hr => congrArg value (Q.run r hr)
  have hs0 : Continuous fun r : ℝ => s.sign * r := continuous_const.mul continuous_id
  have hball : ∀ᶠ r : ℝ in 𝓝 v, ((s.sign * r : ℝ) : ℂ) ∈ ball (y : ℂ) δ :=
    (Complex.continuous_ofReal.comp hs0).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hsne : ∀ {r : ℝ}, r ≠ v → y ≠ s.sign * r := fun {r} hr e => hr (by have := congrArg (fun x => s.sign * x) e; simp only [y, sgn_sq] at this; exact this.symm)
  obtain ⟨t₀, ht₀⟩ := h.self_of_nhds
  have hyt : localCoord f y = t₀ := hF ht₀.symm
  -- the direction
  have hdir : ∀ {r t' : ℝ}, r ≠ v → ((s.sign * r : ℝ) : ℂ) ∈ ball (y : ℂ) δ → f (realPt (s.sign * r)) = realPt t' →
      (v < r → 0 < s.sign * (t' - t₀)) ∧ (r < v → s.sign * (t' - t₀) < 0) := fun {r t'} hr hb e => by
    have h1 := n2 y (s.sign * r) (mem_ball_self hδ) hb (hsne hr)
    rw [hF e, hyt, quot_re, Complex.ofReal_re] at h1
    exact side_pos h1
  have hcF : ContinuousAt (fun r : ℝ => (localCoord f ((s.sign * r : ℝ) : ℂ)).re) v := by
    have h1 : Continuous fun r : ℝ => localCoord f ((s.sign * r : ℝ) : ℂ) := G.cont.comp_continuous (Complex.continuous_ofReal.comp hs0) fun r => real_H _
    exact (Complex.continuous_re.comp h1).continuousAt
  have hφ0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hφI : ∀ r > 0, φ r ∈ Ico (0 : ℝ) 1 := fun r hr => Ioo_subset_Ico_self (Q.mem r hr)
  have hW : wk Z s (φ v) = t₀ := (hrun v hv).trans hyt
  have ht0 : t₀ ≠ 0 := fun e => (Q.mem v hv).1.ne' (pW.inj (hφI v hv) hφ0 (by rw [hW, zW, e, Complex.ofReal_zero]))
  have hsign : 0 < s.sign * t₀ := by
    by_contra hn
    have hs1 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    have h1 : s.sign * t₀ < 0 := lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero hs1 ht0)
    have h2 : ∀ᶠ r in 𝓝 v, s.sign * (localCoord f ((s.sign * r : ℝ) : ℂ)).re < 0 := by
      refine (continuousAt_const.mul hcF).eventually (Iio_mem_nhds ?_)
      show s.sign * (localCoord f (y : ℂ)).re < 0
      rw [hyt]; exact h1
    obtain ⟨r, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := (((h.and h2).and hball).filter_mono (nhdsWithin_le_nhds (s := Ioi v)) |>.and self_mem_nhdsWithin).exists
    have h6 : v < r := h6
    obtain ⟨b, hb⟩ := h3
    have h7 := (hdir h6.ne' h5 hb.symm).1 h6
    rw [hF hb.symm, Complex.ofReal_re] at h4
    have h8 := runs_out pW zW iW (hφI v hv).1 (Q.mono hv (show 0 < r from hv.trans h6) h6) (hφI r (hv.trans h6)).2 hW ((hrun r (hv.trans h6)).trans (hF hb.symm))
    cases s <;> simp only [Side.sign] at h4 h7
    · linarith [h8.1 (by linarith)]
    · linarith [h8.2 (by linarith)]
  -- the constant
  have hc : c = 0 := by
    obtain ⟨r, ⟨h3, h5⟩, h6⟩ := ((h.and hball).filter_mono (nhdsWithin_le_nhds (s := Ioi v)) |>.and self_mem_nhdsWithin).exists
    have h6 : v < r := h6
    have hr : 0 < r := hv.trans h6
    obtain ⟨b, hb⟩ := h3
    have h7 := (hdir h6.ne' h5 hb.symm).1 h6
    have hlt := Q.mono hv (show 0 < r from hr) h6
    have eb : wk Z s (φ r) = b := (hrun r hr).trans (hF hb.symm)
    have k1 := br_real pW zW iW (hφI v hv).1 hlt (hφI r hr).2 hW
    have hyr := hsne h6.ne'
    have k2 := hτ.arg s y (by show 0 ≤ s.sign * (s.sign * v); rw [sgn_sq]; exact hv.le) (φ v) (hφI v hv) (hrun v hv) ((s.sign * r : ℝ) : ℂ) (real_H _)
      (fun e => hyr (Complex.ofReal_injective e).symm) (by rw [← hrun r hr]; exact pW.ne hlt (hφI r hr).2 (hφI v hv).1)
    rw [← hrun r hr, k1, eb, ← Complex.ofReal_sub, ← Complex.ofReal_sub] at k2
    have k3 : ar0 ((b - t₀ : ℝ) : ℂ) = ar0 ((s.sign * r - y : ℝ) : ℂ) := by
      have e : s.sign * r - y = s.sign * (r - v) := by show _ - s.sign * v = _; ring
      rw [e]
      cases s <;> simp only [Side.sign] at h7 ⊢
      · rw [ar0_neg (by linarith), ar0_neg (by linarith)]
      · rw [ar0_pos (by linarith), ar0_pos (by linarith)]
    rw [← n3 y (s.sign * r) (mem_ball_self hδ) h5 hyr (by rw [hF hb.symm, hyt, quot_re, Complex.ofReal_im])]
    linarith
  refine ⟨fun ε hε => ?_, fun t ht => ?_⟩
  · obtain ⟨ρ, hρ, -, h1⟩ := n1 ε hε
    exact ⟨ρ, hρ, fun z hz w hw hne => by have := h1 z hz w hw hne; rwa [hc, sub_zero] at this⟩
  · have e : t = t₀ := Complex.ofReal_injective (OnePoint.coe_injective (ht.symm.trans ht₀.symm))
    rw [e]
    refine ⟨hsign, ?_⟩
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h1 h2 t' h3
    have := (hdir (ne_of_lt h2) h1 h3).2 h2
    rw [← neg_sub, mul_neg]; linarith

/-- **The grounded turn of a cell.** -/
theorem turn_of (G : Gst Z X C f) : ∃ τ : ℂ → ℂ → ℝ, ∀ b : Steps, (⟨f, τ, b⟩ : RoundCell).grounded Z ∧
    ∀ (s : Side) (v : ℝ), 0 < v → (∀ᶠ r in 𝓝 v, f (realPt (s.sign * r)) ∈ range realPt) →
      (⟨f, τ, b⟩ : RoundCell).arg ((s.sign * v : ℝ) : ℂ) = 0 ∧ Tendsto (⟨f, τ, b⟩ : RoundCell).arg (𝓝[H] ((s.sign * v : ℝ) : ℂ)) (𝓝 0) ∧
      ∀ t : ℝ, f (realPt (s.sign * v)) = realPt t → 0 < s.sign * t ∧ ∀ᶠ r in 𝓝[<] v, ∀ t' : ℝ, f (realPt (s.sign * r)) = realPt t' → 0 < s.sign * (t - t') := by
  obtain ⟨τ, hτ⟩ := G.ground
  obtain ⟨Θ, t1, -, t3⟩ := N29_7Fin.turn_diag G.diff (G.inj.mono subset_closure) (N27_3Fin.pairLift_mono hτ.pair subset_closure)
  refine ⟨refl τ, fun b => ⟨G.grounded (refl_grd hτ) b, fun s v hv h => ?_⟩⟩
  obtain ⟨h1, h2⟩ := trace_out G hτ hv h
  set y : ℝ := s.sign * v
  refine ⟨?_, ?_, h2⟩
  · refine Tendsto.limUnder_eq (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨ρ, hρ, h3⟩ := h1 ε hε
    have hy : (y : ℂ) ∈ ball (y : ℂ) ρ ∩ closure H := ⟨mem_ball_self hρ, real_H y⟩
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (y : ℂ) hρ), self_mem_nhdsWithin] with w hw hne
    rw [Real.dist_eq, sub_zero]
    show |refl τ y w| < ε
    unfold refl
    split_ifs with hc
    · exact h3 _ hy w ⟨hw, hc⟩ (Ne.symm hne)
    · have h4 : w.im < 0 := not_le.1 fun h => hc (cl_iff.2 h)
      refine h3 _ hy _ ⟨?_, cl_iff.2 (by rw [Complex.conj_im]; linarith)⟩ fun e => hne ?_
      · rw [mem_ball, ← Complex.conj_ofReal, Complex.isometry_conj.dist_eq]; exact hw
      · have := congrArg conj e
        rw [Complex.conj_ofReal, Complex.conj_conj] at this; exact this.symm
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨ρ, hρ, h3⟩ := h1 (ε / 2) (by linarith)
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (y : ℂ) hρ), self_mem_nhdsWithin] with z hz hzH
    have h4 : ∀ᶠ w in 𝓝[≠] z, refl τ z w = Θ (z, w) ∧ |Θ (z, w)| < ε / 2 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz), nhdsWithin_le_nhds (isOpen_H.mem_nhds hzH), self_mem_nhdsWithin] with w hw hwH hne
      have e := t3 (z, w) ⟨hzH, hwH⟩ (Ne.symm hne)
      refine ⟨?_, ?_⟩
      · unfold refl; rw [ite_eq_left (subset_closure hwH)]; exact e
      · rw [← e]; exact h3 z ⟨hz, subset_closure hzH⟩ w ⟨hw, subset_closure hwH⟩ (Ne.symm hne)
    have h5 : Tendsto (fun w => Θ (z, w)) (𝓝[≠] z) (𝓝 (Θ (z, z))) := by
      have h6 : ContinuousAt Θ (z, z) := t1.continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hzH, hzH⟩)
      exact (h6.comp (f := fun w => (z, w)) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    have h7 : (⟨f, refl τ, b⟩ : RoundCell).arg z = Θ (z, z) := Tendsto.limUnder_eq (h5.congr' (h4.mono fun w hw => hw.1.symm))
    have h8 : |Θ (z, z)| ≤ ε / 2 := le_of_tendsto h5.abs (h4.mono fun w hw => hw.2.le)
    rw [Real.dist_eq, sub_zero, h7]; linarith

end IGBlueprint.Lib.N72_6Fin.Cel
