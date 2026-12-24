import IGBlueprint.Lib.N69_4FinSeeCov
import IGBlueprint.Lib.N69_1FinCll

/-!
# Node 69.4, `SeedStep`: the line of the plane in one chamber

`fld_out`: the outward field in a chart `Q` which is a lens after the exponential map is the field of the lens up to a constant.
`Ts`: the condition on the field of a lens. `cmp`: in a chamber near the target the points of the line of the plane are on the graph which is read from the field
of the chamber. The scale of the chart is arbitrary, since the graph commutes with all dilations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin IGBlueprint.Lib.N69_1Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK dil)
open IGBlueprint.Lib.N48_4Fin (sgn)
open IGBlueprint.Lib.N28_4Fin (sd)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {K r : ℝ} {p : Seed} {l : Lens} {u : ℂ}

theorem fld_out {k : ℝ} (hv : l.valid) (hi : InjOn l.project H) (pA : p.A = 0) (pb : p.b = 0) (pσ : p.σ = chi k) {Q : ℂ → ℂ} {A : ℂ → ℝ}
    (hL : Lift H Q A) (hc : ∀ z ∈ H, Q z = ctr u + Complex.exp (l.liftMap z)) {V : Window}
    (hV : ∀ z ∈ H, ctr u + Complex.exp (l.liftMap z) ∈ points V) {h : HField} {c c' : ℝ} {x : PlaneField}
    (hA : Agr r (ctr u) c V h x) : ∃ e, coordField hWin Q A (chi k) h = shift (l.field p 0 (shift x c')) e := by
  have h3 := (N34_5FinDsk.lift_conf hv).1
  have hp := proj_lift hv (ctr u)
  have hL' : Lift H (fun z => ctr u + Complex.exp (l.liftMap z)) A := by
    refine ⟨hL.1, fun z hz => ?_⟩
    have h1 := hL.2 z hz
    rwa [(Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) hc : _ =ᶠ[𝓝 z] _).deriv_eq] at h1
  obtain ⟨e₀, he⟩ := lift_const hL' hp
  obtain ⟨j, hj⟩ := hA
  have dG : DifferentiableOn ℂ l.project H := Complex.differentiable_exp.comp_differentiableOn h3
  set B : ℂ → ℝ := fun z => 0*p.σ - (p.A+p.σ)*(l.liftMap z).im - p.b*(l.liftMap z).re - p.σ*l.argument z with hB
  have cB : ContinuousOn B H := by
    have h1 := (lens_arg2 hv).1
    have h2 : ContinuousOn (fun z => (l.liftMap z).im) H := Complex.continuous_im.comp_continuousOn h3.continuousOn
    have h4 : ContinuousOn (fun z => (l.liftMap z).re) H := Complex.continuous_re.comp_continuousOn h3.continuousOn
    exact ((continuousOn_const.sub (continuousOn_const.mul h2)).sub (continuousOn_const.mul h4)).sub (continuousOn_const.mul h1)
  refine ⟨-chi k * e₀ + (c + j * r) - c', ?_⟩
  have h4 : coordField hWin Q A (chi k) h = pullAdd hWin (fun z => l.project z + ctr u) (fun z => B z + -chi k * e₀) h := by
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
    · rw [hc z hz, add_comm]; rfl
    · show -chi k * A z = B z + _
      rw [he z hz, hB]; simp only [pA, pb, pσ]; ring
  rw [h4, hj l.project (fun z => B z + -chi k * e₀) dG hi (fun z hz => by rw [add_comm]; exact hV z hz) (cB.add continuousOn_const)]
  have h5 : pullAdd hWin l.project (fun z => B z + -chi k * e₀) x = shift (pullAdd hWin l.project B x) (-chi k * e₀) := by
    exact pull_ang (U := ⊤) dG hi (fun _ _ => mem_univ _) cB x _
  have h6 : l.field p 0 (shift x c') = shift (pullAdd hWin l.project B x) c' := pull_shft (U := ⊤) dG hi (fun _ _ => mem_univ _) cB x c'
  rw [h5, h6, sh_sh, sh_sh]; congr 1; ring

theorem dilF_dilF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : HField) : dilF a (dilF b g) = dilF (a * b) g := by
  rw [dilF_eq ha, dilF_eq hb, dilF_eq (mul_pos ha hb), ExtWangWuLevel.dilField_dilField _ _ (mul_pos (inv_pos.2 ha) (inv_pos.2 hb))]
  exact dilField_congr _ _ (by rw [mul_inv]) g

theorem dilF_shift {a : ℝ} (ha : 0 < a) (g : HField) (c : ℝ) : dilF a (shift g c) = shift (dilF a g) c := by
  rw [dilF_eq ha, dilF_eq ha, ExtMillerWu.dil_shift]

/-- The condition on the signed field of a lens: the plane reads its line by `G`. -/
def Ts (K s : ℝ) (Gc G : HField → Curve) (E : Set HField) : Set HField := {h | ∀ f, sgn K f = h → shift f s ∈ E ∧ Gc f = G (shift f s)}

variable {b T T' θ : ℝ} {Z : BankPair} {X : Curve} {m : ℤ} {κ : Side → ℝ → ℝ} {C : Chamber} {t e : Side → ℝ}
  {x : WPField (sd (dual K)).r} {Gc G : HField → Curve} {E : Set HField} {v : Word} {k c s s' : ℝ} {V : Window} {i : ℕ} {n : ℤ} {F : SphereMap}
  {Q : ℂ → ℂ} {A : ℂ → ℝ} {h : HField}

/-- **The line of the plane in a chamber near the target.** -/
theorem cmp (hK : 4 < K) (hG : Eqv k v G E) (P : Pg K u (Ts K s Gc G E) Gc θ x) (M : Grm u Z X (trn n (lo K x)) (trn n (up K x)) m b T T' κ)
    (hC : Erl Z C T t e) (hf : Z.fits C F) (hpl : ∃ z ∈ H, F (pt z) = pt (planeList i)) (hL : Lift H Q A)
    (hQ : ∀ z ∈ H, coverOut u (F (pt z)) = pt (Q z)) (hfp : shift (coordField hWin Q A (chi (dual K)) h) s' ∈ E)
    (hV : ∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V) (hA : Agr (sd (dual K)).r (ctr u) c V h x.rep) :
    ∀ w ∈ H, ∀ r, Lc u F w = deck n (md K θ x r) → pt w ∈ (G (shift (coordField hWin Q A (chi (dual K)) h) s')).trace := by
  intro w hw r hs
  obtain ⟨j₀, hj₀, hd₀⟩ := M.lens hC hf
  have hback := comp_trn M.pr.la M.pr.lc (-n) hj₀.2.1
  have e0 : ∀ b : Passage, trn (-n) (trn n b) = b := fun b => by
    unfold trn; congr 1; funext t; show deck (-n) (deck n (b.pos t)) = _; rw [dkk, neg_add_cancel, dk0]
  rw [e0, e0] at hback
  obtain ⟨j, hj, hjs, hjd, hjK⟩ := P.lens _ hback
  have hdj : points (tl j n).dom = Lc u F '' H := by
    rw [tl_dom, hjd, image_image, ← hd₀]
    have : ∀ z, deck n (deck (-n) z) = z := fun z => by rw [dkk, add_neg_cancel, dk0]
    simp only [this, image_id']
  obtain ⟨ρ, hρ, hm'⟩ := M.mat hC hf (tl_inc P.gd.two.lo P.gd.two.up hj.1 (hjd ▸ hjK) n) hdj
  have hm : ∀ z ∈ H, Lc u F z = deck n (j.liftMap (ρ * z)) := fun z hz => by rw [hm' z hz, tl_lift]
  have hdi : ∀ {z w : ℂ}, deck n z = deck n w → z = w := fun h => by simpa [deck] using h
  have hLj := P.gd.lift hj
  have hMj := Gd.mp P.gd hj
  obtain ⟨z, hz, hz2⟩ := hpl
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz
  have hw' := dil_maps hρ hz
  have hn : ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hS : j.liftMap ((ρ : ℂ) * z) ∈ Sl u := by
    refine ⟨(-n, i), ?_⟩
    have h := hm z hz
    show deck (-n) (lg u (planeList i)) = _
    rw [show lg u (planeList i) = Lc u F z from by show _ = lg u (value (F (pt z))); rw [hz2]; rfl, h, dkk, neg_add_cancel, dk0]
  obtain ⟨⟨-, h2⟩, h3⟩ := P.pln j hj hjs _ hw' hS
  rw [hn] at h2 h3
  set σ := ρ * ‖z‖ with hσ
  have hσ0 : 0 < σ := mul_pos hρ hz0
  set f₀ := j.field (sd (dual K)) 0 (sectorField (sd (dual K)) x) with hf₀
  obtain ⟨g1, g2⟩ := h2 _ rfl
  -- the field
  have hv' := N29_7Fin.valid_dil hρ hj.1.1
  have hlm : ∀ z ∈ H, Lc u F z = deck n ((dil j ρ).liftMap z) := fun z hz => by rw [N29_7Fin.liftMap_dil]; exact hm z hz
  have hMi : InjOn (dil j ρ).project H := (Gd.mp P.gd (occupied_dil hρ hj)).inj
  obtain ⟨n', hsec⟩ := N40_4Fin.sector_shift (sd (dual K)) x
  obtain ⟨e', he⟩ := fld_out (p := sd (dual K)) (u := u) (V := V) (h := h) (c := c) (c' := n' * (sd (dual K)).r) (x := x.rep) hv' hMi
    (sd_A (N42_3Fin.hK_dual hK).1) rfl rfl hL (fun z hz => by
      obtain ⟨-, -, -, h4⟩ := M.chr hC.disk hf hz
      have h5 := hQ z hz
      have h6 : value (coverOut u (F (pt z))) = Q z := by rw [h5]; rfl
      rw [← h6, h4, hlm z hz, N29_5Fin.exp_deck]; rfl)
    (fun z hz => by rw [← N29_5Fin.exp_deck n, ← hlm z hz]; exact hV _ (M.ear hC hf hz)) hA
  rw [← hsec, dil_field hMj hρ, ← hf₀] at he
  replace he : coordField hWin Q A (chi (dual K)) h = shift (dilF ρ f₀) e' := he
  have hq : 0 < ρ / σ := div_pos hρ hσ0
  obtain ⟨g3, g4⟩ := hG.inv _ g1 _ hq
  have e1 : dilF (ρ / σ) (shift (dilF σ f₀) s) = shift (dilF ρ f₀) s := by
    rw [dilF_shift hq, dilF_dilF hq hσ0, div_mul_cancel₀ _ hσ0.ne']
  have e2 : shift (coordField hWin Q A (chi (dual K)) h) s' = shift (shift (dilF ρ f₀) s) (e' + s' - s) := by
    rw [he, sh_sh, sh_sh]; congr 1; ring
  rw [e1] at g3 g4
  have e3 : e' + s' - s = 0 := hG.typ _ _ g3 (e2 ▸ hfp)
  rw [e2, e3, sh0, g4]
  have ho : IsOpen (points j.dom) := j.dom.isOpen
  have h5 := all_times hLj ho P.mid.lk.cont (N9_8.isClosed_trace _) h3 (dil_maps hρ hw) (hdi ((hm w hw).symm.trans hs))
  rw [g2] at h5
  have hdc : Continuous (dilation (ρ / σ)⁻¹) := N17_2Rev.continuous_dilation (inv_pos.2 hq)
  rw [N54_1Fin.trace_map_on hdc.continuousOn]
  refine ⟨_, h5, ?_⟩
  show pt ((((ρ / σ)⁻¹ : ℝ) : ℂ) * ((σ : ℂ)⁻¹ * ((ρ : ℂ) * w))) = pt w
  congr 1
  have h7 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h8 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
  push_cast
  field_simp

end IGBlueprint.Lib.N69_4Fin
