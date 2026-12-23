import IGBlueprint.Lib.N63_3FinHcv
import IGBlueprint.Lib.N63_3FinRay

/-!
# Node 63.3: the stem follows the rays of the list

`out_eq`: the field in the exchanged coordinates. `stem_cvd`: the stem of `u`, in the exchanged coordinates, follows the curves of the lens field with its angle.
`stem_fam`, `stem_host`: in a clean host the stem follows the rays of the list with its side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N63_6Fin (Facts)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N43_1Fin (Basis pullW codeO ChartOk Conf)
open IGBlueprint.Lib.N63_1Fin (Cvd Ji subarc_of_prefix sh_sh)
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N50_2Fin (Inp Every)
open IGBlueprint.Lib.N36_2Fin (ang)

variable {K k : ℝ} {u : ℂ} {s : Side}

/-- **The field in the exchanged coordinates.** -/
theorem out_eq (k : ℝ) (g : HField) : centeredOut k g = pullAdd hWin Ji (fun z => -chi k * (-2 * z.arg)) (shift (-g) (-π * chi k)) := by
  have e := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) N63_1Fin.Ji_diff N63_1Fin.Ji_inj N63_1Fin.Ji_map (g := fun z => chi k * (2 * z.arg - π))
    (g' := fun z => -chi k * (-2 * z.arg)) (continuousOn_const.mul ((continuousOn_const.mul N50_2Fin.cont_arg).sub continuousOn_const)) (-π * chi k) (-π * chi k)
    (fun z _ => by ring) (-g)
  rw [e, sub_self, N25_2Pin.shift_zero]; rfl

/-- A constant in the field is a change of the angle. -/
theorem code_shift {z : ℂ} {c d : ℝ} {W O : Window} {U : Window} (hO : O ≤ U) (h : Fld U) :
    codeO (.flow k 0 0) z c W O (restrictField O (shift h d)) = codeO (.flow k 0 0) z (c + d) W O (restrictField O h) := by
  unfold codeO
  have hW : ∀ v ∈ points (around O z), v + z ∈ points O := fun v hv => N25_1Fin.mem_around.1 hv
  rw [N43_1Fin.move_const hW, N43_1Fin.move_const hW (c := c + d), N29_12Fin.restrict_shift hO, sh_sh, add_comm d c]

/-- The angle of a code is given up to full turns. -/
theorem code_turn {z : ℂ} {c : ℝ} {W O : Window} (h : Fld O) (m : ℤ) :
    codeO (.flow k 0 0) z (c + m * (Seed.flow k 0 0).r) W O h = codeO (.flow k 0 0) z c W O h := by
  have hW : ∀ v ∈ points (around O z), v + z ∈ points O := fun v hv => N25_1Fin.mem_around.1 hv
  have e : codeO (.flow k 0 0) z (c + m * (Seed.flow k 0 0).r) W O h = codeO (.flow k 0 0) z c W O (shift h (m * (Seed.flow k 0 0).r)) := by
    unfold codeO
    rw [N43_1Fin.move_const hW, N43_1Fin.move_const hW (c := c), sh_sh, add_comm c]
  rw [e]
  exact (N36_2Fin.codeO_congr ⟨m, rfl⟩).symm

theorem opp_ang (e : Side) : ∃ m : ℤ, e.θ - π = e.opp.θ + m * (2 * π) := by
  cases e with
  | left => exact ⟨0, by simp [Side.opp, Side.θ, Side.sign]; ring⟩
  | right => exact ⟨-1, by simp [Side.opp, Side.θ, Side.sign]; ring⟩

theorem ang_eq (e : Side) : e.θ = ang e := by cases e <;> simp [Side.θ, ang, Side.select, Side.sign]

/-- **The stem follows the curves of the field.** -/
theorem stem_cvd (hK : narrow K) (hu : u ∈ H) (s : Side) (hSl : ∀ᵐ g ∂Word.bare.field K, (Au K u s g).stem.trace ⊆ closure half) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window}
    (hw : Basis (points hWin) w) : ∀ᵐ g ∂Word.bare.field K, Cvd (Au K u s g).stem exchange (cds (dual K) s.opp.θ q w (-g)) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hb := N47_2Fin.outerSteps_valid K .bare
  have hlaw := N56_9Fin.out_law K .bare
  have hz := N62_7Fin.seed_mem hu
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hA : Lift H Ji fun z => -2 * z.arg := ⟨continuousOn_const.mul N50_2Fin.cont_arg, fun z hz => N63_1Fin.arg_J hz⟩
  obtain ⟨hV, C⟩ := N43_1Fin.conf_of N43_1Fin.half_sc N63_1Fin.Ji_diff N63_1Fin.Ji_inj hA.1 fun z hz => hA.2 z hz
  have hVU : N43_1Fin.imW Ji hWin ≤ hWin := by
    show points _ ⊆ points hWin
    rw [hV]; rintro _ ⟨z, hz, rfl⟩; exact N63_1Fin.Ji_map hz
  set V := N43_1Fin.imW Ji hWin with hVd
  have hne : (points V).Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hVU hne
  have hB := C.pull_basis hw hVU
  have hHm : Harmonic (points hWin) (Word.bare.outerSteps K).mean := (N25_6Fin.mean_spec hb).1
  have f1 : ∀ᵐ h ∂(Word.bare.outerSteps K).law, _ :=
    N43_1Fin.ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc le_rfl hHm (ang s) hw hVU (q := q) (e := en)
  have f2 := ray_cvd hk hb hz s (C.pull_dense hq hVU hen) hB
  have hm := (N56_9Fin.meas_out (dual K)).aemeasurable (μ := Word.bare.field K)
  rw [← hlaw] at f1 f2
  filter_upwards [ae_of_ae_map hm f1, ae_of_ae_map hm f2, hSl] with g g1 g2 g3
  have hst : (Au K u s g).stem = halfPath (dual K) (ang s) (Word.bare.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) := by
    show halfPath _ (s.θ + π - π) _ _ _ = _
    rw [add_sub_cancel_right, ang_eq]; rfl
  rw [hst] at g3 ⊢
  have hch := g1 hWin (shift (-g) (-π * chi (dual K))) hVU fun O hO1 hO2 => by
    rw [out_eq]
    exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) C.fd C.bij.injOn (fun z hz => hVU (C.bij.mapsTo hz)) (continuousOn_const.mul C.acont) _
  have hmem : ∀ i : Ix (fun n => Function.invFunOn Ji (points hWin) (q (en n))) (pullW (Function.invFunOn Ji (points hWin)) w (points V)),
      q (en i.1.1) ∈ points (w i.1.2.1).1 := fun i => by
    have h4 := i.2
    have s1 : points (w i.1.2.1).1 ⊆ points V := (subset_closure.trans (hw.pair _).ins.2).trans (subset_closure.trans i.1.2.2)
    have h4' : Function.invFunOn Ji (points hWin) (q (en i.1.1)) ∈ points (N43_1Fin.imW (Function.invFunOn Ji (points hWin)) (w i.1.2.1).1) := h4
    rw [C.homeo.symm.points_imW s1] at h4'
    obtain ⟨v, hv, h5⟩ := h4'
    rwa [← C.gi (s1 hv) (hen.mem _) h5]
  have htr : ∀ i, (cds (dual K) (ang s) (fun n => Function.invFunOn Ji (points hWin) (q (en n)))
      (pullW (Function.invFunOn Ji (points hWin)) w (points V)) (centeredOut (dual K) g) i).trace ⊆ half := fun i =>
    (hch.tr i.1.1 i.1.2 (hmem i)).trans (image_mono (hB.pair i.1.2).sub)
  refine (Cvd.push g2 g3 continuousOn_id (mapsTo_id _) N17_2Rev.continuous_exchange.continuousOn fun i => (htr i).trans subset_closure).pre fun i =>
    ⟨⟨(en i.1.1, i.1.2.1), hmem i⟩, ?_⟩
  have e1 : (cds (dual K) (ang s) (fun n => Function.invFunOn Ji (points hWin) (q (en n)))
      (pullW (Function.invFunOn Ji (points hWin)) w (points V)) (centeredOut (dual K) g) i).map exchange =
        cds (dual K) s.opp.θ q w (-g) ⟨(en i.1.1, i.1.2.1), hmem i⟩ := by
    refine (N17_2Chart.map_congr (htr i) ?_).trans ((hch.eq i.1.1 i.1.2 (hmem i)).trans ?_)
    · rintro _ ⟨ζ, hζ, rfl⟩
      exact exc_pt hζ
    · have hO : (w i.1.2.1).2 ≤ hWin := subset_closure.trans (hw.pair _).sub
      obtain ⟨m, hm⟩ := opp_ang s
      refine (code_shift hO (-g)).trans ?_
      have e2 : ang s * (Seed.flow (dual K) 0 0).σ + -π * chi (dual K) = s.opp.θ * (Seed.flow (dual K) 0 0).σ + m * (Seed.flow (dual K) 0 0).r := by
        have e3 : (Seed.flow (dual K) 0 0).σ = chi (dual K) := rfl
        have e4 : (Seed.flow (dual K) 0 0).r = 2 * π * chi (dual K) := (N28_3.flow_r _ 0 0 hk.1).trans (by rw [add_zero]; rfl)
        rw [e3, e4, ← ang_eq]
        linear_combination chi (dual K) * hm
      rw [e2]
      exact code_turn _ m
  rw [e1]
  exact subarc_of_prefix ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩

/-- **The stem is a family of curves of the lens field.** -/
theorem stem_fam (R25 : R25.Repaired25_6) (hK : narrow K) (hu : u ∈ H) (s : Side) :
    Fam K s.opp.θ (fun G => (Au K u s (-G)).stem) (fun _ => exchange) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  obtain ⟨S, hS, -, -⟩ := N62_8Fin.rigidStep hk
  have hb := N47_2Fin.outerSteps_valid K .bare
  have hz := N62_7Fin.seed_mem hu
  have hSl : ∀ᵐ g ∂Word.bare.field K, (Au K u s g).stem.trace ⊆ closure half := by
    filter_upwards [lnd_ae R25 hK hu hS] with g h1
    exact fun x hx => (h1 s).facts.slit.trace_sub hx |>.1
  have hrun : AEMeasurable (fun g => (Au K u s g).stem) (Word.bare.field K) := by
    have h1 := N56_9Fin.aem_path (θ := s.θ + π - π) hk hb hz
    rw [← N56_9Fin.out_law K .bare] at h1
    exact h1.comp_aemeasurable (N56_9Fin.meas_out (dual K)).aemeasurable
  refine ⟨neg_aem hrun, fun p r h1 h2 h3 => ?_, ?_, fun {ι} _ {q} {w} hq hw => ?_⟩
  · have h4 : AEMeasurable (fun g => ((Au K u s g).stem).part (p : ℝ) (r : ℝ)) (Word.bare.field K) := (meas_cut p r).comp_aemeasurable hrun
    exact neg_aem (N42_1Fin.aemeasurable_mapCurve (F := fun _ => exchange) (ae_of_all _ fun _ => N17_2Rev.continuous_exchange.continuousOn)
      (fun _ _ => aemeasurable_const) h4 (hSl.mono fun g hg => (N30_1Subparts.trace_part_subset h1.le h2.le h3.le).trans hg))
  · refine neg_ae (P := fun g => Nic ((Au K u s g).stem) exchange) (hSl.mono fun g h1 => ⟨h1, N17_2Rev.continuous_exchange.continuousOn, fun x hx => N3_2.mapsTo_exchange hx⟩)
  · refine (neg_ae (stem_cvd hK hu s hSl hq hw)).mono fun G hG => ?_
    rwa [neg_neg] at hG

/-- **The stem in a clean host follows the rays of the list.** -/
theorem stem_host (R25 : R25.Repaired25_6) (I : Inp) (hu : u ∈ H) : Every fun d => ∀ s, Cvd (arr d u s).stem d.outC fun i => d.b.arm i s := by
  intro K z L R hK hR
  filter_upwards [ae_all_iff.2 fun s : Side => fam_host I hK (stem_fam R25 hK hu s) hR] with h H i j hc s
  have h1 := H s i j hc
  rw [neg_neg] at h1
  exact h1

end IGBlueprint.Lib.N63_3Fin
