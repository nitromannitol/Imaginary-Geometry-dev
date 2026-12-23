import IGBlueprint.Lib.N65_4FinT4
import IGBlueprint.Lib.N63_6FinTpg
import IGBlueprint.Lib.N63_6FinTpj
import IGBlueprint.Lib.N69_2FinStp

/-!
# Node 69.2: the landing integer and the turns of a walk

`port_tip`: the slit chart seen from a corner is a chart `Tip` of 59.1, if the real points on the other side of the landing point are added to the closed set
(`wall`). `widen`: the same for each chart `Tip`. `port_read`: the heights of the field of the slit in this chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_1Fin (Tip ReadAt)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_7Fin (Slit)
open QuantumZipper (Hbar)

/-- The real points which are not on the side `σ` of `y`. -/
def wall (σ : Side) (y : ℝ) : Set ℂ := {z | z.im = 0 ∧ σ.sign * (z.re - y) ≤ 0}

theorem wall_closed (σ : Side) (y : ℝ) : IsClosed (wall σ y) :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le (continuous_const.mul (Complex.continuous_re.sub continuous_const)) continuous_const)

theorem widen {r : ℝ} {σ : Side} {T : Set ℂ} {y : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} (h : Tip r σ T y f θ) : Tip r σ (T ∪ wall σ y) y f θ where
  plate := h.plate
  closed := h.closed.union (wall_closed σ y)
  disj z hz := by
    rintro (h1 | h1)
    · exact h.disj z hz h1
    · have h2 : 0 < (f z).im := h.plate.up hz
      exact h2.ne' h1.1
  tip := h.tip
  mem := Or.inl h.mem
  bd s x hx := (h.bd s x hx).imp Or.inl id
  flat x hx h1 := h.flat x hx fun h2 => h1 (Or.inl h2)
  side := h.side
  free x hx := by
    rintro (h1 | h1)
    · exact h.free x hx h1
    · have h2 : (0 : ℝ) < σ.sign * x := hx
      have h3 := h.pos_pos h2
      have e : σ.sign * (σ.sign * x) = x := by cases σ <;> simp [Side.sign]
      unfold N59_1Fin.pos at h3
      rw [e] at h3
      exact absurd h1.2 (not_le.2 h3)

section Port

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ}

/-- **The slit chart seen from the corner `σ`.** -/
theorem port_tip (S : Slit A z x e p) (σ : Side) : Tip (x - σ.sign) σ (A.finiteTrace ∪ wall σ x) x (fun v => hf A (e σ + v)) fun v => A.hydroArg (e σ + v) := by
  have hN := N63_6Fin.slit_near S
  have hlt := S.mid.1.trans S.mid.2
  have hU : MapsTo (fun v : ℂ => (e σ : ℂ) + v) H H := fun v hv => by
    show 0 < ((e σ : ℂ) + v).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hv
  have hC : MapsTo (fun v : ℂ => (e σ : ℂ) + v) Hbar Hbar := fun v hv => by
    show 0 ≤ ((e σ : ℂ) + v).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hv
  have hc : Continuous fun v : ℂ => (e σ : ℂ) + v := by fun_prop
  have hd : DifferentiableOn ℂ (fun v : ℂ => (e σ : ℂ) + v) H := by fun_prop
  have hup : MapsTo (hf A) H H := fun v hv => (S.ext_sub_H (S.bij.mapsTo hv)).1
  have h0 : hf A (e σ) = x := by
    have h1 := (S.corner (e σ)).2 (by cases σ; exacts [Or.inl rfl, Or.inr rfl])
    rw [S.f_real] at h1; exact OnePoint.coe_injective h1
  have hin : ∀ t ∈ Icc (e .left) (e .right), hf A (t : ℝ) ∈ A.finiteTrace := fun t ht => by
    have h1 := S.inner_mem ht
    rwa [S.f_real] at h1
  have hout : ∀ v : ℝ, v ∈ σ.ray → (e σ + v : ℝ) ∉ Icc (e .left) (e .right) ∧ 0 < σ.sign * ((hf A ((e σ + v : ℝ) : ℂ)).re - x) := fun v hv => by
    cases σ
    · have hv : (0 : ℝ) < -1 * v := hv
      refine ⟨fun h => by linarith [h.1], ?_⟩
      have := (S.re_out (v := e .left + v)).1 (by linarith)
      show (0 : ℝ) < -1 * _; linarith
    · have hv : (0 : ℝ) < 1 * v := hv
      refine ⟨fun h => by linarith [h.2], ?_⟩
      have := (S.re_out (v := e .right + v)).2 (by linarith)
      show (0 : ℝ) < 1 * _; linarith
  have hcast : ∀ v : ℝ, (e σ : ℂ) + (v : ℂ) = ((e σ + v : ℝ) : ℂ) := fun v => by push_cast; rfl
  have hfree : ∀ v ∈ σ.ray, hf A ((e σ : ℂ) + (v : ℝ)) ∉ A.finiteTrace ∪ wall σ x := fun v hv => by
    obtain ⟨h1, h2⟩ := hout v hv
    rw [hcast]
    rintro (h3 | h3)
    · have h4 := (S.out_real h1).2
      have h5 := S.trace_real h3 (by rw [h4]; exact Complex.ofReal_im _)
      rw [h5, Complex.ofReal_re, sub_self, mul_zero] at h2; exact lt_irrefl _ h2
    · exact absurd h3.2 (not_le.2 h2)
  have hcl : ∀ v : ℝ, v ≠ 0 → v ∉ σ.ray → hf A ((e σ : ℂ) + (v : ℝ)) ∈ A.finiteTrace ∪ wall σ x := fun v hv hn => by
    rw [hcast]
    by_cases h1 : (e σ + v : ℝ) ∈ Icc (e .left) (e .right)
    · exact Or.inl (hin _ h1)
    · refine Or.inr ⟨by rw [(S.out_real h1).2]; exact Complex.ofReal_im _, ?_⟩
      cases σ
      · have hn' : ¬ (0 : ℝ) < -1 * v := hn
        have h2 : 0 < v := lt_of_le_of_ne (by linarith [not_lt.1 hn']) (Ne.symm hv)
        have h3 : e .right < e .left + v := not_le.1 fun h => h1 ⟨by linarith, h⟩
        have := S.re_out.2 h3
        show (-1 : ℝ) * _ ≤ 0; linarith
      · have hn' : ¬ (0 : ℝ) < 1 * v := hn
        have h2 : v < 0 := lt_of_le_of_ne (by linarith [not_lt.1 hn']) hv
        have h3 : e .right + v < e .left := not_le.1 fun h => h1 ⟨h, by linarith⟩
        have := S.re_out.1 h3
        show (1 : ℝ) * _ ≤ 0; linarith
  have hs : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
  refine ⟨⟨⟨?_, hN.diff.comp hd hU, ?_, hup.comp hU, ?_, ?_⟩, (N59_2Fin.isCompact_slit S.trace_sub).isClosed.union (wall_closed σ x), fun v hv => ?_, ?_,
    Or.inr ⟨Complex.ofReal_im _, by simp⟩, fun s v hv => ?_, fun v hv hn => ?_⟩, ?_, hfree⟩
  · exact hN.cont.comp hc.continuousOn hC
  · exact fun v hv w hw h => add_left_cancel (hN.inj (hU hv) (hU hw) h)
  · obtain ⟨C, hC0, hC1⟩ := hN.near
    have h1 : Tendsto (fun v : ℂ => ‖v‖ - (C + |e σ|)) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [mem_inf_of_right (mem_principal_self Hbar)] with v hv
    have h2 := hC1 _ (hC hv)
    have h3 : ‖v‖ ≤ ‖hf A (e σ + v)‖ + ‖hf A (e σ + v) - (e σ + v)‖ + ‖(e σ : ℂ)‖ := by
      have : v = hf A (e σ + v) - (hf A (e σ + v) - (e σ + v)) - e σ := by ring
      calc ‖v‖ = ‖hf A (e σ + v) - (hf A (e σ + v) - (e σ + v)) - e σ‖ := by rw [← this]
        _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  · have h1 := N6_4Fin.lift_comp (B := fun _ : ℂ => (0 : ℝ)) QuantumZipper.isOpen_H hN.diff hd hU (N63_6Fin.slit_lift S).1 ⟨continuousOn_const, fun v _ => by
      have : deriv (fun v : ℂ => (e σ : ℂ) + v) v = 1 := by rw [deriv_const_add]; exact deriv_id v
      rw [this]; exact ⟨one_ne_zero, by simp [cis]⟩⟩
    simp only [add_zero] at h1
    exact h1
  · rintro (h1 | h1)
    · exact (S.ext_sub_H (S.bij.mapsTo (hU hv))).2 h1
    · have h2 : 0 < (hf A (e σ + v)).im := hup (hU hv)
      exact h2.ne' h1.1
  · show hf A (e σ + 0) = x
    rw [add_zero, h0]
  · have hv0 : v ≠ 0 := by
      rintro rfl; exact absurd (show (0 : ℝ) < s.sign * 0 from hv) (by simp)
    by_cases h1 : v ∈ σ.ray
    · refine Or.inr ?_
      have h2 := hout v h1
      have h3 : s = σ := by
        have a1 : (0 : ℝ) < s.sign * v := hv
        have a2 : (0 : ℝ) < σ.sign * v := h1
        cases s <;> cases σ <;> simp only [Side.sign] at a1 a2 ⊢ <;> first | rfl | (exfalso; linarith)
      subst h3
      show (hf A ((e s : ℂ) + (v : ℝ))).im = 0 ∧ 0 < s.sign * ((hf A ((e s : ℂ) + (v : ℝ))).re - (x - s.sign))
      rw [hcast]
      refine ⟨by rw [(S.out_real h2.1).2]; exact Complex.ofReal_im _, ?_⟩
      nlinarith [h2.2]
    · exact Or.inl (hcl v hv0 h1)
  · have h1 : v ∈ σ.ray := by
      by_contra h1; exact hn (hcl v hv h1)
    have h2 := N63_6Fin.slit_out S (hout v h1).1
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (hc.tendsto (v : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
      rwa [hcast] at this
    · filter_upwards [self_mem_nhdsWithin] with w hw using hU hw
  · show 0 < σ.sign * (x - (x - σ.sign))
    rw [sub_sub_cancel, hs]; exact one_pos

end Port

/-- **The heights of the field of the slit, seen from the corner `σ`.** -/
theorem port_read {a : Arrival} {p : ℝ} (S : Slit a.stem a.z a.x a.port p) (σ : Side) {v ε : ℝ}
    (h : boundaryValue a.unzipped {t | σ.sign * (a.port σ - t) ∈ Ioo 0 ε} v) {w : ℝ} (hw : -(σ.sign * w) ∈ Ioo 0 ε) :
    ReadAt a.k a.angleField (fun v => hf a.stem (a.port σ + v)) (fun v => a.stem.hydroArg (a.port σ + v)) w v := by
  refine ⟨{t | -(σ.sign * t) ∈ Ioo 0 ε}, isOpen_Ioo.preimage (by fun_prop), hw, ?_⟩
  have h1 := N63_6Fin.bv_move (P := a.port σ) (J := {t | -(σ.sign * t) ∈ Ioo 0 ε}) (fun t ht => by
    show σ.sign * (a.port σ - (a.port σ + t)) ∈ Ioo 0 ε
    rwa [sub_add_cancel_left, mul_neg]) h
  have hA := (N63_6Fin.slit_lift S).1.1
  have hN := N63_6Fin.slit_near S
  have hup : MapsTo (hf a.stem) H H := fun v hv => (S.ext_sub_H (S.bij.mapsTo hv)).1
  have hU : MapsTo (fun v : ℂ => v + (a.port σ : ℂ)) H H := fun v hv => by
    show 0 < (v + (a.port σ : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hv
  have h2 := N42_1Fin.Conf.pullAdd_comp (a := fun z => -chi a.k * a.stem.hydroArg z) (b := fun _ => (0 : ℝ)) ⟨hN.diff, hN.inj, hup⟩
    ⟨by fun_prop, fun _ _ _ _ h => add_right_cancel h, hU⟩ (continuousOn_const.mul hA) continuousOn_const a.angleField
  have e : coordField hWin (fun v => hf a.stem (a.port σ + v)) (fun v => a.stem.hydroArg (a.port σ + v)) (chi a.k) a.angleField =
      moveField hWin (a.port σ : ℂ) 0 a.unzipped := by
    refine Eq.trans ?_ h2.symm
    exact N42_1Fin.pullAdd_congr (fun z _ => by simp only [Function.comp_apply]; rw [add_comm]) (fun z _ => by simp only [add_zero]; rw [add_comm z]) _
  rw [e]; exact h1

end IGBlueprint.Lib.N69_2Fin
