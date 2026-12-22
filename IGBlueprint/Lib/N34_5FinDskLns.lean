import IGBlueprint.Lib.N34_5FinDskRead
import IGBlueprint.Lib.N34_5FinPrjRec

/-!
# Node 34.5: the lens of a mark at a typical field

`det_facts`: what the identification of the disk of the chain with the lens says about the marked point: the two marks of the word and
the level. `facts`: the same at almost every field on the event that the mark is visited before the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5FinDsk
open IGBlueprint IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N28_4Fin (plaw sd)

variable {l : Lens} {e : Inward} {s θ : ℝ} {z u a : ℂ}

theorem det_facts (hv : l.valid) (hN : normalizedDisk (e.U s) s (e.f s)) (hi : e.identifies s z u l) (ha : a ∈ H)
    (hu : l.chartAt z (pt a) = pt u) (hθ : θ = (l.liftMap a).im + l.argument a + π / 2) :
    InjOn l.project H ∧ l.project a = u - z ∧ e.w s = e.v s + 2 * a.arg ∧ ‖deriv l.project a‖ * (2 * a.im) = Real.exp (-s) := by
  obtain ⟨h1, h2, h3, -⟩ := ident_coord hv hN hi ha hu hθ
  obtain ⟨-, hFb⟩ := coord_conf (S := D) (V := points (e.U s)) hN.1
  have hP : ∀ ζ ∈ H, l.project ζ = localCoord (e.f s) (cis θ * mob a ζ) + (u - z) := fun ζ hζ => by
    linear_combination -h1 ζ hζ
  have hmD : ∀ ζ ∈ H, cis θ * mob a ζ ∈ D := fun ζ hζ => mem_D.2 (rot_mem θ (mem_D.2 (norm_mob ha hζ)))
  refine ⟨fun ζ hζ ζ' hζ' he => ?_, ?_, marks_eq ha (by rw [h2, h3]) hi.1, ?_⟩
  · rw [hP ζ hζ, hP ζ' hζ'] at he
    have h3 := hFb.2.injOn (hmD ζ hζ) (hmD ζ' hζ') (add_right_cancel he)
    have h4 : mob a ζ = mob a ζ' := mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero)) h3
    rw [← bom_mob ha hζ, h4, bom_mob ha hζ']
  · rw [N34_5FinPrj.chartAt_pt hv z ha] at hu
    exact eq_sub_of_add_eq (OnePoint.coe_injective hu)
  · have hma : cis θ * mob a a = 0 := by simp [mob]
    have h0D : (0 : ℂ) ∈ D := mem_D.2 (by simp)
    have hDo : IsOpen D := Metric.isOpen_ball
    have hFd := (hFb.1.differentiableAt (hDo.mem_nhds h0D)).hasDerivAt
    rw [show deriv (localCoord (e.f s)) 0 = _ from hN.2.2] at hFd
    rw [← hma] at hFd
    have h4 := (hFd.comp a ((hasDeriv_mob ha (le_of_lt ha)).const_mul (cis θ))).add_const (u - z)
    have h5 : HasDerivAt l.project _ a := h4.congr_of_eventuallyEq (by
      filter_upwards [N1_1.isOpen_H.mem_nhds ha] with ξ hξ using hP ξ hξ)
    have h6 : a - (starRingEnd ℂ) a = ((2 * a.im : ℝ) : ℂ) * Complex.I := by rw [Complex.sub_conj]
    have h7 : 0 < a.im := ha
    have h8 : ‖a - (starRingEnd ℂ) a‖ = 2 * a.im := by
      rw [h6, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h5.deriv, norm_mul, norm_mul, norm_cis, one_mul, norm_div, norm_pow, h8, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    field_simp

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- What is known at a field with a chain. -/
theorem det_mark {Ls Rs : ℕ → Ray} {c : Contour} (hF : Fine k u q Ls Rs c e) (j : ℕ) (h : c.through (q j) < c.through u) :
    (lns k (Ls j) (Rs j) (q j) u).valid ∧ normalizedDisk (e.U (e.A (c.through (q j)))) (e.A (c.through (q j))) (e.f (e.A (c.through (q j)))) ∧
      e.identifies (e.A (c.through (q j))) (q j) u (lns k (Ls j) (Rs j) (q j) u) ∧
      ∃ a ∈ H, (lns k (Ls j) (Rs j) (q j) u).chartAt (q j) (pt a) = pt u := by
  obtain ⟨h1, h2, h3⟩ := hF.ident j h
  refine ⟨h1.1.1, hF.contour.2.2.2.2.2.1 _, h3, ?_⟩
  have h4 : pt u ∈ (lns k (Ls j) (Rs j) (q j) u).chartAt (q j) '' half := by
    rw [N34_5FinPrj.img_window h1.1.1]; exact mem_image_of_mem pt h2
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := h4
  exact ⟨a, ha, he⟩

variable {ee : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

/-- What is known at a typical field. -/
theorem facts (S : Setup k u q L R ee g) (j : ℕ) : ∀ᵐ h ∂lawAt k u q j,
    (len k u q L R j h).valid ∧ ∃ a ∈ H, (len k u q L R j h).chartAt (q j) (pt a) = pt u ∧ InjOn (len k u q L R j h).project H ∧
      (len k u q L R j h).project a = u - q j ∧
      (ee h).v (lev k q ee j h) + g j h * fullTurn = ((len k u q L R j h).liftMap a).im + (len k u q L R j h).argument a + π / 2 ∧
      (ee h).w (lev k q ee j h) = (ee h).v (lev k q ee j h) + 2 * a.arg ∧
      (ee h).w (lev k q ee j h) - (ee h).v (lev k q ee j h) ∈ Ioo 0 (2 * π) ∧
      (ee h).diskField (ordinaryInversion k) (lev k q ee j h) (fld k u L j h) =
        Psi k a (((len k u q L R j h).liftMap a).im + (len k u q L R j h).argument a + π / 2)
          ((len k u q L R j h).unsigned k (q j) (sec k L j h)) := by
  have hact := mem_act_ae S.toBase j
  have hle := law_ac (k := k) (u := u) (q := q) j
  filter_upwards [hle.ae_le S.fine, hle.ae_le S.turn, hact] with h hF hT hh
  obtain ⟨a, ha, hu, hθ⟩ := hT j hh
  obtain ⟨hv, hN, hi, -⟩ := det_mark hF j hh
  obtain ⟨h1, h2, h3, -⟩ := det_facts hv hN hi ha hu rfl
  exact ⟨hv, a, ha, hu, h1, h2, hθ, h3, hi.1, disk_eq hv hN hi ha hu rfl S.flow.1 _⟩

end IGBlueprint.Lib.N34_5FinDsk
