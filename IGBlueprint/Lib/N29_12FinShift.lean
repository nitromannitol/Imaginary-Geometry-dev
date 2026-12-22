import IGBlueprint.Lib.N29_12FinTrans

/-!
# Node 29.12: flow paths and constants

A constant added to the field is a change of angle: `Gd.shift`. `Fl.transfer`: a flow path of the
field of a background is, in a window where the field is that of a plane field up to a multiple
`j r`, a flow path of the plane field for the angle changed by `j r / σ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

section Shift

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {hk : flowing k} {hG : PlaneGraph (sd k)}
  {φ c : ℝ} {w : ℂ} {g : PlaneField}

theorem nf_shift (hk : flowing k) (r φ c : ℝ) (z : ℂ) (g : PlaneField) :
    nf r z ((φ + c / (sd k).σ) * (sd k).σ) (shift g (-c)) = nf r z (φ * (sd k).σ) g := by
  have hσ : (sd k).σ ≠ 0 := (chi_pos' hk).ne'
  unfold nf
  rw [move_shift (maps_top z), shift_move]
  congr 2
  field_simp; ring

theorem ray_shift (hk : flowing k) (φ c : ℝ) (z : ℂ) (g : PlaneField) :
    ray F (φ + c / (sd k).σ) z (shift g (-c)) = ray F φ z g := by
  unfold ray; rw [nf_shift hk]

theorem ln_shift (hk : flowing k) (φ c : ℝ) (z : ℂ) (g : PlaneField) :
    ln F (φ + c / (sd k).σ) z (shift g (-c)) = ln F φ z g := by
  unfold ln; rw [ray_shift hk]

theorem Gd.shift (h : Gd hk hG F φ w g) (c : ℝ) :
    Gd hk hG F (φ + c / (sd k).σ) w (shift g (-c)) := by
  refine ⟨fun i => ⟨?_, fun a b hab => ?_⟩, fun i j s t => ?_, fun i s => ?_⟩
  · rw [ray_shift hk]; exact (h.rd i).nice
  · rw [ray_shift hk, nf_shift hk]; exact (h.rd i).read a b hab
  · rw [ln_shift hk, ln_shift hk]; exact h.cr i j s t
  · simp only [ln_shift hk]; exact h.cov i s

end Shift

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q}
  {hG : PlaneGraph (sd p.q)} {φ : ℝ} {w : ℂ} {U N : Window} {h : Fld U} {H : PlaneField}

theorem field_shift {l : Sheet} {W U : Window} (hW : W ≤ U) (p : Seed) (f : Fld U) (c : ℝ) :
    l.field W p (shift f c) = shift (l.field W p f) c := by
  show restrictField W (shift f c) + _ = shift (restrictField W f + _) c
  rw [restrict_shift hW]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply]
  show shift (restrictField W f) c φ + _ = restrictField W f φ + _ + _
  rw [N25_2Pin.shift_apply]; ring

theorem field_restrict_eq {l : Sheet} {W N U : Window} (hW : W ≤ N) (hN : N ≤ U) (p : Seed)
    (f : Fld U) : l.field W p f = l.field W p (restrictField N f) := by
  show restrictField W f + _ = restrictField W (restrictField N f) + _
  rw [restrict_restrict hW hN]

/-- **A flow path in a window.** -/
theorem Fl.transfer (hN : N ≤ U) {j : ℤ}
    (he : restrictField N H = shift (restrictField N h) (j * p.r)) {u : ℝ → ℂ} {t : ℝ}
    (hu : Fl hk hG F φ w p h u t) (hx : Complex.exp (u t) ∈ points N) :
    Fl hk hG F (φ + (-j : ℤ) * p.r / p.σ) w p H u t := by
  obtain ⟨L, g, -, -, -, hL, hg, hf, hxL, hlog, -, -, -⟩ := id hu
  obtain ⟨L', hL', hxL', hEq⟩ := exists_lab (N := L.win ⊓ N) (l := L.sh) rfl
    (over_mono inf_le_left hL.over) (x := Complex.exp (u t)) ⟨hxL, hx⟩ (Complex.exp_ne_zero _)
  have h1 : L'.win ≤ L.win := hL'.le.trans inf_le_left
  have h2 : L'.win ≤ N := hL'.le.trans inf_le_right
  have hLU : L'.ok U := hL'.mono (inf_le_right.trans hN)
  have hlog' : L'.sh.log (Complex.exp (u t)) = u t := (hEq hxL').symm.trans hlog
  have hf' : Fits p.q p h L' g := by
    show fieldCongr _ (L'.sh.field L'.win p h) _
    rw [← field_eq hEq]; exact hf.restrict hL h1
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L'.win.isOpen _ hxL'
  obtain ⟨i, v, v', hv, -, hgm, hpast⟩ := hu.chart hLU hg hf' hxL' hlog' hε
  have hg' := hg.shift (-(j * p.r))
  have e1 : φ + -(j * p.r) / (sd p.q).σ = φ + (-j : ℤ) * p.r / p.σ := by
    show φ + -(j * p.r) / p.σ = _
    push_cast; ring
  have e2 := ln_shift (F := F) hk φ (-(j * p.r)) (rs i) g
  rw [e1, neg_neg] at e2 hg'
  refine ⟨L', _, i, v, v', hL'.mono le_top, hg', ?_, hxL', hlog', hv, ?_, ?_⟩
  · show fieldCongr _ (L'.sh.field L'.win p H) _
    rw [field_restrict_eq h2 le_top, he, field_shift h2, ← field_restrict_eq h2 hN,
      restrict_shift le_top]
    obtain ⟨n, hn⟩ := hf'
    exact ⟨n, by rw [hn, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]⟩
  · rw [e2]; exact fun q hq => hεL (hpast q hq)
  · rw [e2]; exact hgm

end IGBlueprint.Lib.N29_12Fin
