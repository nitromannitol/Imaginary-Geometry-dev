import IGBlueprint.Lib.N57_2FinRys
import IGBlueprint.Lib.N36_2FinReaCel
import IGBlueprint.Lib.N36_2FinReaUni
import IGBlueprint.Lib.N47_3FinNec

/-!
# Node 50.2, the stems of the banks: the rays in one fixed disk

`loc_codes`: in a fixed chart, for almost every field of the half-plane, the codes of the plane field at the image of the base point are images of starts of
the ray of the half-plane. `lens_codes`: the same for the outward field of a fixed disk of the plane, with the angles of the two sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_4Fin (ae_reads)
open IGBlueprint.Lib.N64_3Fin (Good ae_good Good.tr flow_of)
open IGBlueprint.Lib.N36_2Fin (Wp prj arl arl_spec prj_diff ang restrict_pull codeO_congr)
open IGBlueprint.Lib.N57_2Fin (Sm crv_prefix)

/-- **The codes in a fixed chart** are images of starts of the ray of the half-plane. -/
theorem loc_codes {k θ : ℝ} {b : Steps} {u v : ℂ} {V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} (hk : flowing k) (hb : b.valid) (hu : u ∈ H)
    (C : Conf hWin V F G A) (huv : F u = v) : ∀ᵐ g ∂b.law, ∀ h : PlaneField, g = pullAdd hWin F (fun ζ => -chi k * A ζ) h →
      ∀ i : Wp, v ∈ points (ratW _ i).1 → closure (points (ratW _ i).2) ⊆ points V → ∃ c : Curve, c.Prefix (halfPath k θ b u g) ∧ c.trace ⊆ half ∧
        c.map (atInfinity F) = codeO (sd k) v (θ * (sd k).σ) (ratW _ i).1 (ratW _ i).2 (restrictField (ratW _ i).2 h) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hw := ratW_basis (univ : Set ℂ)
  have hGv : G v = u := by rw [← huv]; exact C.inv.1 hu
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have f1 := ae_chart hk (version_of frozen28_3 hk) C hHG hHt hHc le_rfl hHm θ hw (subset_univ _) (q := fun _ => v) (e := fun _ => 0)
  have f2 := ae_reads (θ := θ) (v := G v) hk hb (hGv.symm ▸ hu) (C.pull_basis hw (subset_univ _)).pair
  have f1' : ∀ᵐ g ∂b.law, _ := f1
  filter_upwards [f1', f2, ae_good (θ := θ) hk hb hu] with g g1 g2 g3 h hh i hi hiV
  rw [hGv] at g2
  have hch : ChartOk k (θ * (Seed.flow k 0 0).σ) hWin V F G (fun _ => v) (fun _ => 0) (ratW (univ : Set ℂ)) g h :=
    g1 ⊤ h le_top fun O _ hO => by rw [hh]; exact restrict_pull C (subset_closure.trans hO) _ h
  have e2 := hch.eq 0 ⟨i, hiV⟩ hi
  have s1 : points (ratW (univ : Set ℂ) i).1 ⊆ points V := (subset_closure.trans (hw.pair i).ins.2).trans (subset_closure.trans hiV)
  have hul : u ∈ points (pullW G (ratW (univ : Set ℂ)) (points V) ⟨i, hiV⟩).1 := by
    show _ ∈ points (imW G _)
    rw [C.homeo.symm.points_imW s1]; exact ⟨v, hi, hGv⟩
  obtain ⟨S, hS, -, -, y, e3⟩ := g2 ⟨i, hiV⟩ hul
  rw [hGv] at e2
  obtain ⟨q₀, t₀⟩ := g3.tr hu
  obtain ⟨-, -, d3⟩ := t₀.run hS
  refine ⟨y.crv, crv_prefix hk hb hu g3 hS y, by rw [Trk.trace_crv]; exact image_mono d3, ?_⟩
  exact (congrArg (fun c : Curve => c.map (atInfinity F)) e3).symm.trans e2

variable {l : Lens} {z : ℂ}

/-- **The outward coordinates of a disk.** -/
theorem out_conf (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) : ∃ V : Window, points V = points (l.window z) ∧
    Conf hWin V (fun ζ => prj l z (-ζ⁻¹)) (Function.invFunOn (fun ζ => prj l z (-ζ⁻¹)) (points hWin)) (fun ζ => arl l (-ζ⁻¹) + -2 * ζ.arg) := by
  have hJ : MapsTo (fun z : ℂ => -z⁻¹) H H := fun z hz => N7_1F.mapsTo_J hz
  have hJd : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) H := (differentiableOn_id.inv fun z hz => N43_5Fin.ne_zero_of_H hz).neg
  have hJi : InjOn (fun z : ℂ => -z⁻¹) H := fun x _ y _ h => inv_injective (neg_injective h)
  have hJs : (fun z : ℂ => -z⁻¹) '' H = H := Subset.antisymm (image_subset_iff.2 hJ) fun w hw => ⟨-w⁻¹, hJ hw, by
    show -(-w⁻¹)⁻¹ = w; rw [inv_neg, inv_inv, neg_neg]⟩
  have hPd : DifferentiableOn ℂ (prj l z) H := (prj_diff hv).add_const z
  have hPi : InjOn (prj l z) H := fun x hx y hy h => hi hx hy (add_right_cancel h)
  obtain ⟨a1, a2⟩ := arl_spec hv z
  have hac : ContinuousOn (fun ζ : ℂ => arl l (-ζ⁻¹) + -2 * ζ.arg) H :=
    (a1.comp hJd.continuousOn hJ).add (continuousOn_const.mul N57_2Fin.arg_contH)
  obtain ⟨h1, h2⟩ := conf_of half_sc (hPd.comp hJd hJ) (hPi.comp hJi hJ) hac fun ζ hζ => by
    have hζ0 : ζ ≠ 0 := N43_5Fin.ne_zero_of_H hζ
    have d1 : HasDerivAt (fun z : ℂ => -z⁻¹) (ζ⁻¹ * ζ⁻¹) ζ := by
      have := (hasDerivAt_inv hζ0).neg
      rw [neg_neg, sq, mul_inv] at this; exact this
    have d2 : HasDerivAt (prj l z) (deriv (prj l z) (-ζ⁻¹)) (-ζ⁻¹) := ((hPd _ (hJ hζ)).differentiableAt (hWin.isOpen.mem_nhds (hJ hζ))).hasDerivAt
    have d3 := d2.comp ζ d1
    have e : deriv (prj l z ∘ fun z : ℂ => -z⁻¹) ζ = deriv (prj l z) (-ζ⁻¹) * (ζ⁻¹ * ζ⁻¹) := d3.deriv
    show ArgOf _ (deriv (prj l z ∘ fun z : ℂ => -z⁻¹) ζ)
    rw [e]
    have b1 := N27_1Fin.argOf_inv' (N25_6Fin.argOf_arg hζ0)
    have b2 := N27_2.arg_mul (a2 _ (hJ hζ)) (N27_2.arg_mul b1 b1)
    convert b2 using 1; ring
  refine ⟨_, ?_, h2⟩
  rw [h1, N34_5FinPrj.points_window, ← N34_5FinPrj.project_image hv, image_image]
  show (prj l z ∘ fun z : ℂ => -z⁻¹) '' H = _
  rw [image_comp, hJs]; rfl

/-- **The outward field of a disk** in the coordinates of `out_conf`. -/
theorem out_lens {k : ℝ} (hk : 0 < k) (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (h : PlaneField) :
    centeredOut k (-l.unsigned k z h) = pullAdd hWin (fun ζ => prj l z (-ζ⁻¹)) (fun ζ => -chi k * (arl l (-ζ⁻¹) + -2 * ζ.arg)) (shift h (-(π * chi k))) := by
  have hJ : MapsTo (fun z : ℂ => -z⁻¹) H H := fun z hz => N7_1F.mapsTo_J hz
  have hJd : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) H := (differentiableOn_id.inv fun z hz => N43_5Fin.ne_zero_of_H hz).neg
  have hJi : InjOn (fun z : ℂ => -z⁻¹) H := fun x _ y _ h => inv_injective (neg_injective h)
  have hPd : DifferentiableOn ℂ (prj l z) H := (prj_diff hv).add_const z
  have hPi : InjOn (prj l z) H := fun x hx y hy h => hi hx hy (add_right_cancel h)
  have a1 := (arl_spec hv z).1
  have hargc : ContinuousOn (fun ζ : ℂ => ζ.arg) H := N57_2Fin.arg_contH
  have ha1 : ContinuousOn (fun ζ : ℂ => -chi k * arl l ζ) H := continuousOn_const.mul a1
  have ha2 : ContinuousOn (fun ζ : ℂ => chi k * (2 * ζ.arg - π)) H := continuousOn_const.mul ((continuousOn_const.mul hargc).sub continuousOn_const)
  have hac : ContinuousOn (fun ζ : ℂ => arl l (-ζ⁻¹) + -2 * ζ.arg) H := (a1.comp hJd.continuousOn hJ).add (continuousOn_const.mul hargc)
  unfold centeredOut
  rw [neg_neg, N36_2Fin.uns_eq hk hv hi h, N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) hPd hPi (fun _ _ => mem_univ _)
    ha1 hJd hJi hJ ha2 h]
  have h1 := N21_2Fin.pullAdd_shift (U := ⊤) (V := hWin) (f := prj l z ∘ fun ζ : ℂ => -ζ⁻¹) (hPd.comp hJd hJ) (hPi.comp hJi hJ) (fun _ _ => mem_univ _)
    (g := fun ζ => -chi k * arl l (-ζ⁻¹) + chi k * (2 * ζ.arg - π)) (g' := fun ζ => -chi k * (arl l (-ζ⁻¹) + -2 * ζ.arg))
    ((ha1.comp hJd.continuousOn hJ).add ha2)
    (-(π * chi k)) (-(π * chi k)) (fun ζ _ => by show _ = _ - _; ring) h
  rw [sub_self, N21_2Fin.shift_zero] at h1
  exact h1.symm

theorem ang_opp (s : Side) {k : ℝ} (hk : 0 < k) : ∃ m : ℤ, (s.θ + π - π) * (sd k).σ + -(π * chi k) = ang s.opp * (sd k).σ + m * (sd k).r := by
  have e1 : (sd k).σ = chi k := rfl
  have e2 : (sd k).r = 2 * π * chi k := N25_6Fin.flow_r hk
  cases s
  · refine ⟨0, ?_⟩
    rw [e1, e2]; show (-(-1 : ℝ) * π / 2 + π - π) * chi k + _ = -π / 2 * chi k + _; push_cast; ring
  · refine ⟨-1, ?_⟩
    rw [e1, e2]; show (-(1 : ℝ) * π / 2 + π - π) * chi k + _ = π / 2 * chi k + _; push_cast; ring

/-- **The rays in a fixed disk of the plane.** -/
theorem lens_codes {K : ℝ} (hK : narrow K) (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) {q u : ℂ} (hq : q ∈ H) (hqu : prj l z q = u) :
    ∀ᵐ g ∂Word.bare.field K, ∀ h : PlaneField, -l.unsigned (dual K) z h = g → ∀ (s : Side) (i : Wp), u ∈ points (ratW _ i).1 →
      closure (points (ratW _ i).2) ⊆ points (l.window z) → ∃ c : Curve, c.Prefix (Sm K .bare q s g) ∧ c.trace ⊆ half ∧
        c.map (l.chartAt z ∘ exchange) =
          codeO (sd (dual K)) u (ang s.opp * (sd (dual K)).σ) (ratW _ i).1 (ratW _ i).2 (restrictField (ratW _ i).2 h) := by
  obtain ⟨hk, -⟩ := flow_of hK
  obtain ⟨V, hV, C⟩ := out_conf hv hi z
  obtain ⟨o1, o2⟩ := N47_2Fin.Pie.out_law K Word.bare
  have hval := N47_2Fin.outerSteps_valid K Word.bare
  have hq' : -q⁻¹ ∈ H := N7_1F.mapsTo_J hq
  have h1 : ∀ᵐ g ∂(Word.bare.outerSteps K).law, ∀ s : Side, _ := ae_all_iff.2 fun s : Side =>
    loc_codes (θ := s.θ + π - π) (v := u) hk hval hq' C (by show prj l z (-(-q⁻¹)⁻¹) = u; rw [inv_neg, inv_inv, neg_neg]; exact hqu)
  rw [← o2] at h1
  filter_upwards [ae_of_ae_map o1 h1] with g h2 h hh s i hui hiV
  obtain ⟨c, c1, c2, c3⟩ := h2 s (shift h (-(π * chi (dual K)))) (by rw [← hh]; exact out_lens hk.1 hv hi z h) i hui (hV ▸ hiV)
  refine ⟨c, c1, c2, ?_⟩
  have e1 : c.map (l.chartAt z ∘ exchange) = c.map (atInfinity fun ζ => prj l z (-ζ⁻¹)) := by
    refine N17_2Chart.map_congr c2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    show l.chartAt z (exchange (pt ζ)) = _
    rw [N6_3.exchange_pt (N43_5Fin.ne_zero_of_H hζ)]
    exact N34_5FinPrj.chartAt_pt hv z (N7_1F.mapsTo_J hζ)
  obtain ⟨m, hm⟩ := ang_opp s hk.1
  rw [e1, c3, N47_3Fin.codeO_shift le_top, hm, ← N47_3Fin.codeO_shift le_top]
  exact (codeO_congr (N29_12Fin.fc_restrict le_top ⟨m, rfl⟩)).symm

end IGBlueprint.Lib.N50_2Fin
