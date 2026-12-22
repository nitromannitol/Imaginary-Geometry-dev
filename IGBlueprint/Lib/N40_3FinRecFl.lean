import IGBlueprint.Lib.N40_3FinRecLaw
import IGBlueprint.Lib.N40_3FinRecRep

/-!
# Node 40.3: a hit gives a helper

`fl_of_hits`: if an arc of the path `exp ∘ u` in a labelled disc is represented with positive conditional probability, then
the path follows an ordinary flow line near some time of the arc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N27_5Fin (HitsK)
open IGBlueprint.Lib.N43_1Fin (Pair Basis Reads RepF)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w₀ : ℂ} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}

theorem move_const {W U : Window} {z : ℂ} (h1 : ∀ x ∈ points W, x + z ∈ points U) (y : Fld U) (c : ℝ) :
    moveField W z 0 (shift y c) = moveField W z c y := by
  refine N25_2.fld_ext fun ψ => ?_
  rw [move_shift h1, N25_2Pin.shift_apply, N28_2Fin.moveField_apply h1, N28_2Fin.moveField_apply h1]
  ring

/-- A shift of the field is a change of the angle in the conditional law. -/
theorem cl_shift (s : Seed) (z : ℂ) (c : ℝ) (W O : Window) (y : Fld O) : N27_5Fin.cl s z 0 W O (shift y c) = N27_5Fin.cl s z c W O y := by
  have hm : Measurable fun e : Curve => e.map (translate z) := N27_5Fin.measurable_tr z
  unfold N27_5Fin.cl
  rw [Kernel.map_apply _ hm, Kernel.map_apply _ hm, Kernel.comap_apply, Kernel.comap_apply, move_const around_maps]

/-- **A hit gives a helper.** -/
theorem fl_of_hits {ι : Type} {w : ι → Window × Window} (hw : Basis (points ⊤) w) {h : PlaneField}
    (H : OwnAll hk hG F φ w₀ w h) {u : ℝ → ℂ} {r v : ℝ} (hrv : r < v) {L : Lab} (hL : L.ok ⊤)
    (hc : ContinuousOn (fun t => Complex.exp (u t)) (Icc r v)) (hi : InjOn (fun t => Complex.exp (u t)) (Icc r v))
    (hlog : ∀ t ∈ Icc r v, L.sh.log (Complex.exp (u t)) = u t) {D : Set ℂ} (hDL : D ⊆ points L.win)
    (hD : ∀ t ∈ Icc r v, Complex.exp (u t) ∈ D)
    (hh : HitsK (sd p.q) 0 rs w (shift (L.sh.field L.win p h) (φ * (sd p.q).σ)) D D
      (arc (fun t => Complex.exp (u t)) r v)) :
    ∃ t ∈ Ioo r v, Fl (U := ⊤) hk hG F φ w₀ p h u t := by
  obtain ⟨j, l, hq, hcl, hn⟩ := hh
  have hwL : (w l).2 ≤ L.win := subset_closure.trans (hcl.trans hDL)
  obtain ⟨V, hLV, hae⟩ := H L hL j l (hcl.trans hDL) hq
  set y : Fld (w l).2 := restrictField (w l).2 (L.sh.field L.win p h) with hy
  have hsh : restrictField (w l).2 (shift (L.sh.field L.win p h) (φ * (sd p.q).σ)) = shift y (φ * (sd p.q).σ) :=
    N29_12Fin.restrict_shift hwL _ _
  rw [hsh, cl_shift] at hn
  obtain ⟨e, he, hO⟩ : ∃ e, RepF (pt '' D) (arc (fun t => Complex.exp (u t)) r v) e ∧
      Own hk hG F φ w₀ V (rs j) (w l) y e := by
    by_contra! hno
    exact hn (hae.mono fun e he h1 => hno e h1 he)
  obtain ⟨f, γ, g, hP, hg, hfy, hfg, T, hT, h1, h2, h3, rfl⟩ := hO
  have hw12 : ∀ x ∈ points (w l).1, x ∈ points (w l).2 := fun x hx => (hw.pair l).ins.2 (subset_closure hx)
  have hal : ∀ t < T, t ∈ N25_6Fin.Alive (around V (rs j)) γ := fun t ht => by
    obtain ⟨n, hn⟩ := hT; exact ⟨n, ht.le.trans hn⟩
  obtain ⟨s, hs, t, ht, hgm, -⟩ := fol_of_repF h3 hrv hc hi (fun t ht => by
    refine LocArc.shiftBy (hP.arc t (hal t ht)) (rs j) (Eventually.of_forall fun _ => rfl)) (by
      rintro _ ⟨t, ht, rfl⟩; exact hD t ht) he
  obtain ⟨T₁, T', htT, -, e, he⟩ := start_proper hP (hg.rd (j + 1)) (hwL.trans hLV) (hfy ▸ hfg) (hw12 _ hq) (hal t ht)
    fun q hq => hw12 _ (h1 q (hq.trans_lt ht))
  have hgm2 := hgm.trans (germ_of_iso e he ⟨t, htT.le⟩ htT)
  set x := Complex.exp (u s) with hx
  have hsI : s ∈ Icc r v := ⟨hs.1.le, hs.2.le⟩
  have hx1 : x ∈ points (w l).2 := by
    have h4 : _ = x := hgm.pos
    rw [← h4]; exact hw12 _ (h1 t ht)
  obtain ⟨L₂, hL₂, hxL, hEq⟩ := exists_lab (l := L.sh) rfl (over_mono hwL hL.over) hx1 (Complex.exp_ne_zero _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 L₂.win.isOpen x hxL
  obtain ⟨i, q, q', hqq, -, hgm3, him⟩ := hg.cov (j + 1) _ ε hε
  have hpos : ln F φ (sk w₀ (j + 1)) g (e ⟨t, htT.le⟩ : ℝ) = x := hgm2.pos
  rw [hpos] at him
  refine ⟨s, hs, L₂, g, i, q, q', hL₂.mono le_top, hg, ?_, hxL, ?_, hqq, fun a ha => hball (him ⟨a, ha, rfl⟩),
    hgm2.trans hgm3⟩
  · have h5 := fc_restrict hL₂.le hfg
    rw [hy, restrict_restrict hL₂.le hwL, restrict_restrict hL₂.le le_top,
      restrict_field (hL₂.le.trans hwL) hL.le hL.over, field_eq hEq] at h5
    exact h5
  · rw [← hEq hxL]; exact hlog s hsI

end IGBlueprint.Lib.N40_3Fin
