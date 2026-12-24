import IGBlueprint.Lib.N69_4FinSeeCov
import IGBlueprint.Lib.N69_4FinSeePok
import IGBlueprint.Lib.N69_4FinSeeNr
import IGBlueprint.Lib.N69_2FinFld
import IGBlueprint.Lib.N69_2FinCop
import IGBlueprint.Lib.N69_4FinSeeCmp
import IGBlueprint.Lib.N69_1FinFld
import IGBlueprint.Lib.N65_1FinRef

/-!
# Node 69.4, `SeedStep`: the field of a pocket is a field in a chart of the copy

`pocket_field`: the field of a small pocket of the flat field is the outward field in the chart `Qp` from the pocket to the outward half-plane, up to the constant
of the angle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N65_1Fin (Agr)
open IGBlueprint.Lib.N69_1Fin (dilF dil_maps)
open IGBlueprint.Lib.N59_2Fin (hf)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {a : Arrival} {i : ℕ} {p : Pocket} {A : Curve} {k y r α : ℝ} {g g' : HField}

/-- From the pocket to the half-plane of the copy, at the scale `y`. -/
def sc (y : ℝ) (p : Pocket) (z : ℂ) : ℂ := (y : ℂ) * localCoord p.chart z

/-- From the pocket to the outward half-plane. -/
def Qp (a : Arrival) (i : ℕ) (y : ℝ) (p : Pocket) : ℂ → ℂ := (hf a.stem ∘ localCoord (Rm a i)) ∘ sc y p

/-- The argument of its derivative. -/
def Ap (a : Arrival) (i : ℕ) (y : ℝ) (p : Pocket) (z : ℂ) : ℝ := (a.stem.hydroArg (localCoord (Rm a i) (sc y p z)) + alp a i (sc y p z)) + p.arg z

theorem pok_conf (hp : p.ofChord A) : Conf (localCoord p.chart) := by
  obtain ⟨h1, h2, h3, -, -⟩ := N4_5J.pocket_facts hp
  exact ⟨h1, h3, h2⟩

theorem scale_conf (hy : 0 < y) : Conf fun z : ℂ => (y : ℂ) * z :=
  ⟨by fun_prop, fun z _ w _ h => mul_left_cancel₀ (show (y : ℂ) ≠ 0 by exact_mod_cast hy.ne') h, dil_maps hy⟩

theorem sc_conf (hy : 0 < y) (hp : p.ofChord A) : Conf (sc y p) := Conf_comp (scale_conf hy) (pok_conf hp)

theorem sc_lift (hy : 0 < y) (hp : p.ofChord A) : Lift H (sc y p) p.arg := by
  have h := hp.2.2.2.2.2.2.2.2.2.1
  refine ⟨h.1, fun z hz => ?_⟩
  have hd := ((pok_conf hp).hol z hz).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
  have e : deriv (sc y p) z = (y : ℂ) * deriv (localCoord p.chart) z := by unfold sc; rw [deriv_const_mul _ hd]
  obtain ⟨h1, h2⟩ := h.2 z hz
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [e]
  refine ⟨mul_ne_zero hy' h1, ?_⟩
  conv_lhs => rw [h2]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.ofReal_mul]; ring

theorem Qp_lift (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hy : 0 < y) (hp : p.ofChord A) : Lift H (Qp a i y p) (Ap a i y p) :=
  N6_4Fin.lift_comp QuantumZipper.isOpen_H (Conf_comp (hf_conf hz) (mob_conf (Rm_mob hg))).hol (sc_conf hy hp).hol (sc_conf hy hp).maps
    (slit_arg hz hg) (sc_lift hy hp)

/-- The outward field of a copy is the centered field in its chart. -/
theorem ofV_coord (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) :
    ofV a i = coordField hWin (hf a.stem ∘ localCoord (Rm a i)) (fun z => a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z) (chi a.k) a.h :=
  out_plain hz hg

theorem pocket_field (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hk : a.k = k) (hy : 0 < y) (hp : p.ofChord A)
    (hA : Agr (ball 0 r) (ofV a i) g') (hin : ∀ z ∈ H, sc y p z ∈ ball (0:ℂ) r) (α : ℝ) :
    p.inPocket k (dilField (inv_pos.2 hy) (shift g' (α * chi k))) = shift (coordField hWin (Qp a i y p) (Ap a i y p) (chi k) a.h) (α * chi k) := by
  have c1 := pok_conf hp
  have c2 := scale_conf hy
  have c3 := sc_conf hy hp
  have c4 := Conf_comp (hf_conf hz) (mob_conf (Rm_mob hg))
  have hpa := (N4_5J.pocket_facts hp).2.2.2.2
  have hac : ContinuousOn (fun z => -chi k * p.arg z) H := continuousOn_const.mul hpa
  rw [← dilF_eq hy, dilF_shift hy]
  unfold Pocket.inPocket
  rw [N40_3Fin.coord_shift (U := hWin) (V := hWin) c1.hol c1.inj c1.maps hpa]
  congr 1
  have h1 : coordField hWin (localCoord p.chart) p.arg (chi k) (dilF y g') = coordField hWin (sc y p) p.arg (chi k) g' := by
    have h2 := Conf.pullAdd_comp (a := fun _ => (0:ℝ)) (b := fun z => -chi k * p.arg z) c2 c1 continuousOn_const hac g'
    refine h2.trans ?_
    refine N42_1Fin.pullAdd_congr (fun _ _ => rfl) (fun z _ => zero_add _) _
  rw [h1, ← hA.coord isOpen_ball (chi k) (W := hWin) c3.hol c3.inj (fun z hz => ⟨c3.maps hz, hin z hz⟩) hpa, ofV_coord hz hg, hk]
  have h3 := Conf.pullAdd_comp (a := fun z => -chi k * (a.stem.hydroArg (localCoord (Rm a i) z) + alp a i z)) (b := fun z => -chi k * p.arg z) c4 c3
    (continuousOn_const.mul (beta_cont hz hg)) hac a.h
  refine h3.trans (N42_1Fin.pullAdd_congr (fun _ _ => rfl) (fun z _ => ?_) _)
  unfold Ap; ring

/-- The chart from the pocket to the outward half-plane through the logarithmic cover. -/
theorem Qp_eq {u : ℂ} {S : Curve} {l : ℝ} {Ψ : SphereMap} (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ)
    (hy : 0 < y) (hp : p.ofChord A) {z : ℂ} (hz' : z ∈ H) :
    coverOut u ((((chtV a i Ψ ∘ exchange) ∘ dilation y) ∘ p.chart) (pt z)) = pt (Qp a i y p z) := by
  have c3 := (sc_conf hy hp).maps hz'
  have h1 : p.chart (pt z) = pt (localCoord p.chart z) := by
    have h2 := hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨z, hz', rfl⟩
    obtain ⟨w, -, hw⟩ := h2
    show _ = pt (value (p.chart (pt z)))
    rw [← hw]; rfl
  show coverOut u (chtV a i Ψ (exchange (dilation y (p.chart (pt z))))) = _
  rw [h1]
  refine (cht_out hg hU (q := pt (sc y p z)) (subset_closure ⟨_, c3, rfl⟩)).trans ?_
  show a.stem.hydroChart (Rm a i (pt (sc y p z))) = _
  have h3 := (Rm_mob (a := a) (i := i) hg).at c3
  rw [h3.1]
  exact N59_2Fin.hydroChart_pt hz.hy (le_of_lt (show 0 < (localCoord (Rm a i) (sc y p z)).im from h3.2))

end IGBlueprint.Lib.N69_4Fin
