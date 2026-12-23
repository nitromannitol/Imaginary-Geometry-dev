import IGBlueprint.Lib.N65_4FinJ1
import IGBlueprint.Lib.N65_4FinIDefs
import IGBlueprint.Lib.N65_3FinCvp

/-!
# Node 65.4, `PushStep`: the rays of the next level run along the listed rays

`root_cod`: at the root word the codes of the ray from any point are covered by the codes of the rays of a dense list. `push_cvd`: with the cut held fixed (`fibreStep`) the
list is the inverse image of the list of the original field, so the image of the code under `outChart` is covered by the listed rays of the original field.
`pushStep_of`: `PushStep` from 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Basis ratW ratW_basis RatIx codeO ae_chart ChartOk half_greenian Trk)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Phys ae_reads ae_phys trk_live trk_compact)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N63_1Fin (Cvd null_cvd)
open IGBlueprint.Lib.N64_3Fin (outChart outLift chartStep fibreStep Same root_ae const_valid centered_root)
open IGBlueprint.Lib.N65_3Fin (to_signed read_meas)

variable {K : ℝ} {w : Word} {u v : ℂ} {t : Side} {l : RatIx (points hWin)}

/-- The code of the ray from `v` up to its exit from the window `l`, read from a signed field. -/
def cod (K : ℝ) (t : Side) (v : ℂ) (l : RatIx (points hWin)) (g : HField) : Curve :=
  codeO (.flow (dual K) 0 0) v (t.θ * (Seed.flow (dual K) 0 0).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2
    (restrictField (ratW (points hWin) l).2 (centeredOut (dual K) g))

theorem cod_meas (hK : narrow K) (hl : v ∈ points (ratW (points hWin) l).1) : Measurable (cod K t v l) := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hp := (ratW_basis (points hWin)).pair l
  exact (N43_1Fin.measurable_codeO (N26_1Fin.flow_good _ hk) (N47_2Fin.Pie.planeVersion hk) hl hp.ins _).comp
    ((N2_3R.measurable_restrictField (subset_closure.trans hp.sub)).comp (N56_9Fin.meas_out (dual K)))

/-- From the law of the outward field to the field. -/
theorem out_ae (w : Word) {p : HField → Prop} (h : ∀ᵐ h ∂(w.outerSteps K).law, p h) : ∀ᵐ g ∂w.field K, p (centeredOut (dual K) g) := by
  rw [← N56_9Fin.out_law] at h
  exact ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h

/-- **The codes of a ray are covered by the codes of the rays of a dense list.** -/
theorem root_cod (hK : narrow K) (hw : w.branching K) (t : Side) (hv : v ∈ H) {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q)
    {ws : ι → Window × Window} (hws : Basis (points hWin) ws) : ∀ᵐ g ∂w.field K, ∀ l : RatIx (points hWin), v ∈ points (ratW (points hWin) l).1 →
      (cod K t v l g).trace ⊆ closure half ∧ Cvd (cod K t v l g) id (cds (dual K) t.θ q ws (centeredOut (dual K) g)) := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hqH : ∀ n, q n ∈ H := fun n => hq.1 (mem_range_self n)
  let z' : ℕ → ℂ := fun n => Nat.casesOn n v q
  have hz' : denseList hWin z' := by
    refine ⟨?_, hq.2.trans (closure_mono ?_)⟩
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact hv
      | succ n => exact hqH n
    · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
  filter_upwards [rayStep K w hK hw z' hz', out_ae w (ae_phys (θ := t.θ) hk hb hv),
    ae_all_iff.2 fun n => out_ae w (ae_reads (θ := t.θ) hk hb (hqH n) hws.pair)] with g h1 h2 h3 l hl
  have hGv : N64_3Fin.Good (dual K) t.θ (w.outerSteps K) v (centeredOut (dual K) g) := h1.good 0 t
  have hGq : ∀ n, N64_3Fin.Good (dual K) t.θ (w.outerSteps K) (q n) (centeredOut (dual K) g) := fun n => h1.good (n + 1) t
  have hP := N43_2Fin.path_of_fine h2.1
  obtain ⟨T, hT, -, -, x, e⟩ := h2.2 l hl
  have e' : cod K t v l g = x.crv := e
  rw [e']
  refine ⟨?_, ray_cvd hqH hGv hGq (fun i j => h1.keep (i + 1) (j + 1) t) (fun τ hτ => ?_) (fun n c hc => ?_) hT x⟩
  · rw [Trk.trace_crv]
    refine (image_mono (insert_subset hv ?_)).trans subset_closure
    rintro _ ⟨r, hr, rfl⟩; exact hP.maps (lv_down hT hr)
  · have hne : Xr (dual K) t.θ (w.outerSteps K) v (centeredOut (dual K) g) τ ≠ v := fun h => h2.1.ne_zero hτ (add_eq_right.1 h)
    obtain ⟨m, hm, τ', hτ', -, hg⟩ := h1.short 0 t τ hτ _ (isOpen_compl_singleton.mem_nhds hne)
    cases m with
    | zero => exact absurd rfl hm
    | succ n => exact ⟨n, τ', hτ', hg⟩
  · obtain ⟨c1, c2⟩ := trk_compact (trk_live (hGq n).1.1 hc)
    have hsub : insert (q n) (Xr (dual K) t.θ (w.outerSteps K) (q n) (centeredOut (dual K) g) '' Iic c) ⊆ points hWin := by
      refine insert_subset (hqH n) ?_
      rintro _ ⟨r, hr, rfl⟩; exact (N43_2Fin.path_of_fine (hGq n).1.1).maps (lv_down hc hr)
    obtain ⟨i, i1, -⟩ := hws.ex _ (points hWin) c1 c2 hWin.isOpen hsub subset_rfl
    have hi : q n ∈ points (ws i).1 := i1 (mem_insert _ _)
    obtain ⟨T', -, -, hT', x', e2⟩ := h3 n i hi
    exact ⟨⟨(n, i), hi⟩, T', (N64_3Fin.late_code i1 hT').le, x', e2⟩

/-- The coverage in the chart is a measurable event. -/
theorem push_null (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) (hv : v ∈ H) (hl : v ∈ points (ratW (points hWin) l).1)
    {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q) {ws : ι → Window × Window} (hws : Basis (points hWin) ws) : NullMeasurableSet {g | let d := fusedAt K w g u
      Cvd (cod K t v l (lowField d)) (outChart d) (cds (dual K) t.θ q ws (centeredOut (dual K) g))} (w.field K) := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hcode := N51_1Fin.code_meas h35 N51_1Fin.codeStep hK hw hu
  have hch : ∀ p ∈ closure half, AEMeasurable (fun g => outChart (fusedAt K w g u) p) (w.field K) := fun p hp => by
    have h1 : AEMeasurable (fun g => (Fusion.code (fusedAt K w g u)).2.2.2.2 p) (w.field K) :=
      (measurable_pi_apply p).comp_aemeasurable (measurable_snd.snd.snd.snd.comp_aemeasurable hcode)
    refine (N17_2Rev.continuous_exchange.measurable.comp_aemeasurable h1).congr (Eventually.of_forall fun g => ?_)
    exact congrArg exchange (ite_eq_left hp)
  have hck : ∀ᵐ g ∂w.field K, ContinuousOn (outChart (fusedAt K w g u)) (closure half) :=
    (N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => (chartStep _ hg.ck).2.2.2.1
  have hR := N57_2Fin.avg_ae h35 hK hw hu (R := fun _ h => (cod K t v l (rootSigned K 0 h)).trace ⊆ closure half) fun s =>
    (to_signed hK s (root_cod hK (N49_2Fin.word_ok hK).1 t hv hq hws)).mono fun h a => (a l hl).1
  refine null_cvd (read_meas h35 hK hw hu (F := fun _ => cod K t v l) fun _ => (cod_meas hK hl).aemeasurable) (fun x y h3 h4 h5 => ?_) fun i => ?_
  · have hp0 : Measurable fun c : Curve => c.part x y := by
      have h1 : Measurable fun c : Curve => (c, (x : ℝ), (y : ℝ)) := measurable_id.prodMk measurable_const
      exact CurveMeas.measurable_part.comp h1
    refine N42_1Fin.aemeasurable_mapCurve hck hch (read_meas h35 hK hw hu (F := fun _ g => (cod K t v l g).part x y) fun _ =>
      (hp0.comp (cod_meas hK hl)).aemeasurable) ?_
    filter_upwards [hR] with g h7
    rw [N15_1.trace_part _ h3.le h4.le h5.le]
    rintro _ ⟨r, hr, rfl⟩
    exact h7 ⟨r, ⟨h3.le.trans hr.1, hr.2.trans h5.le⟩, rfl⟩
  · exact ((N47_2Fin.Pie.measurable_cds (θ := t.θ) hk (N47_2Fin.Pie.planeVersion hk) hws i).comp (N56_9Fin.meas_out (dual K))).aemeasurable

/-- **The codes of the next level are covered by the listed rays of the original field**, in the chart of the fusion. -/
theorem push_cvd (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) (hv : v ∈ H) (hl : v ∈ points (ratW (points hWin) l).1)
    {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q) {ws : ι → Window × Window} (hws : Basis (points hWin) ws) : ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      Cvd (cod K t v l (lowField d)) (outChart d) (cds (dual K) t.θ q ws (centeredOut (dual K) g)) := by
  have hk := N47_2Fin.dual_flowing hK.1
  refine fibreStep h35 K w hK hw u hu (fun g => N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u))) _
    ((N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => hg.ck) (push_null h35 hK hw hu t hv hl hq hws) ?_
  intro g₀ hC₀
  obtain ⟨-, -, -, c4, c5, c6, c7, -, -⟩ := chartStep (fusedAt K w g₀ u) hC₀
  set s := Fusion.side (fusedAt K w g₀ u)
  set f := outChart (fusedAt K w g₀ u) with hf
  set α := outLift (fusedAt K w g₀ u)
  obtain ⟨hpt, V, hV, C⟩ := N43_1Fin.cell_chart (U := hWin) c5 c6 c7
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hne : (points V).Nonempty := ⟨_, C.bij.mapsTo N64_3Fin.I_H⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hV hne
  set b := StepConstant (s.rootHeight K + -(π * chi (dual K))) with hbd
  have hb : b.valid := const_valid _
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have f1 : ∀ᵐ g ∂b.law, _ := ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc le_rfl hHm t.θ hws hV (q := q) (e := en)
  filter_upwards [root_ae hk.1 s (-(π * chi (dual K))) f1,
    to_signed hK s (root_cod hK (N49_2Fin.word_ok hK).1 t hv (C.pull_dense hq hV hen) (C.pull_basis hws hV))] with U a1 a2 g hC hs hU
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨a3, a4⟩ := a2 l hl
  intro d
  have e1 : lowField d = rootSigned K 0 U := by show rootSigned K 0 (Fusion.unsigned d) = _; rw [hU]
  have e2 : outChart d = f := by rw [hf]; unfold outChart; rw [s5]
  obtain ⟨-, -, -, -, -, -, -, -, d9⟩ := chartStep d s2
  have hx : shift U (-(π * chi (dual K))) = coordField hWin (localCoord f) α (chi (dual K)) (centeredOut (dual K) g) := by
    rw [e2, ← s6, hU] at d9; exact d9
  have hch : ChartOk (dual K) (t.θ * (Seed.flow (dual K) 0 0).σ) hWin V (localCoord f) _ q en ws (shift U (-(π * chi (dual K)))) (centeredOut (dual K) g) :=
    a1 hWin (centeredOut (dual K) g) hV fun O hO1 hO2 => by
      rw [hx]
      exact N27_5FinHR.restrict_pull (subset_closure.trans hO2) C.fd C.bij.injOn (fun z hz => hV (C.bij.mapsTo hz)) (continuousOn_const.mul C.acont) _
  rw [e1, e2]
  have hcd := N47_2Fin.Pie.cds_chart (θ := t.θ) hpt C hws hV hen hch
  rw [centered_root] at a4
  refine (a4.push (φ := f) a3 continuousOn_id (mapsTo_id _) c4 fun i => (hcd i).1.trans subset_closure).pre fun i => ?_
  obtain ⟨p', hp'⟩ := (hcd i).2
  exact ⟨p', by rw [hp']; exact N63_1Fin.subarc_of_prefix ⟨1, ⟨zero_le_one, le_rfl⟩, N60_4Fin.part_all _⟩⟩

/-- **From the covered codes of a ray to its germs** (deterministic). -/
theorem cod_germ {b₁ : Steps} {g₁ : HField} {z : ℕ → ℂ} {γ : ℕ → Ray} {Ψ : SphereMap} {ι : Type} {R : ι → Curve} (hv : v ∈ H) (hz : ∀ i, z i ∈ H)
    (hP : Phys (dual K) t.θ b₁ v (centeredOut (dual K) g₁)) (hfz : ∀ i, N28_2Fin.Fine (around hWin (z i)) (γ i))
    (hR : ∀ p, ∃ i m, (R p).Prefix (Ray.geometry hWin (z i) (γ i) m)) (hcov : ∀ l, v ∈ points (ratW (points hWin) l).1 → Cvd (cod K t v l g₁) Ψ R)
    (hΨ : ContinuousOn Ψ half) (hi : InjOn Ψ half) (hm : MapsTo Ψ half half) {τ : ℝ} (hτ : τ ∈ Lv (dual K) t.θ b₁ v (centeredOut (dual K) g₁)) :
    ∃ i, ∃ τ' ∈ N25_6Fin.Alive (around hWin (z i)) (γ i),
      Germ (fun r => localCoord Ψ (Xr (dual K) t.θ b₁ v (centeredOut (dual K) g₁) r)) (N43_1Fin.pos hWin (z i) (γ i)) τ τ' := by
  -- a window which the ray leaves after the time `τ`
  obtain ⟨k1, k2⟩ := trk_compact (trk_live hP.1 hτ)
  obtain ⟨l, l1, -⟩ := (ratW_basis (points hWin)).ex _ (points hWin) k1 k2 hWin.isOpen (by
    refine insert_subset hv ?_
    rintro _ ⟨r, hr, rfl⟩; exact (N43_2Fin.path_of_fine hP.1).maps (lv_down hτ hr)) subset_rfl
  have hl : v ∈ points (ratW (points hWin) l).1 := l1 (mem_insert _ _)
  obtain ⟨T, hT, -, hT3, x, e⟩ := hP.2 l hl
  have h1 := hcov l hl
  rw [show cod K t v l g₁ = x.crv from e] at h1
  exact cvd_ray hz hP.1 hfz hR hT x h1 hΨ hi hm (N64_3Fin.late_code l1 hT3)

/-- **`PushStep`**, from 35.3. -/
theorem pushStep_of (h35 : Open35_3) : PushStep := by
  intro K w u hK hw hu z hz
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have h1 : ∀ᵐ g ∂w.field K, ∀ (s : Side) (j : ℕ) (l : RatIx (points hWin)), z j ∈ points (ratW (points hWin) l).1 →
      Cvd (cod K s (z j) l (lowField (fusedAt K w g u))) (outChart (fusedAt K w g u)) (cds (dual K) s.θ z (ratW (points hWin)) (centeredOut (dual K) g)) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hl : z j ∈ points (ratW (points hWin) l).1
    · exact (push_cvd h35 hK hw hu s (hzH j) hl hz (ratW_basis _)).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hl
  have h2 : ∀ᵐ g ∂w.field K, ∀ (s : Side) (j : ℕ), Phys (dual K) s.θ (((Fusion.side (fusedAt K w g u)).rootWord K).outerSteps K) (z j)
      (centeredOut (dual K) (lowField (fusedAt K w g u))) :=
    N57_2Fin.avg_ae h35 hK hw hu (R := fun s' h => ∀ (s : Side) (j : ℕ),
      Phys (dual K) s.θ ((s'.rootWord K).outerSteps K) (z j) (centeredOut (dual K) (rootSigned K 0 h))) fun s' =>
    to_signed hK s' (ae_all_iff.2 fun s => ae_all_iff.2 fun j => out_ae _ (ae_phys hk (N47_2Fin.outerSteps_valid K _) (hzH j)))
  have h3 := ae_all_iff.2 fun s : Side => out_ae w (N47_2Fin.Pie.rays_known hk hb hz s.θ)
  have h4 := ae_all_iff.2 fun s : Side => ae_all_iff.2 fun i => out_ae w (ae_phys (θ := s.θ) hk hb (hzH i))
  filter_upwards [h1, h2, h3, h4, N51_1Fin.Krn.tgt_ae h35 hK hw hu] with g a1 a2 a3 a4 a5
  obtain ⟨-, -, -, c4, c5, c6, -⟩ := chartStep (fusedAt K w g u) a5.ck
  intro d s j τ hτ
  exact cod_germ (K := K) (t := s) (v := z j) (b₁ := ((Fusion.side (fusedAt K w g u)).rootWord K).outerSteps K) (g₁ := lowField (fusedAt K w g u)) (z := z)
    (γ := fun i => halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) (Ψ := outChart (fusedAt K w g u))
    (R := cds (dual K) s.θ z (ratW (points hWin)) (centeredOut (dual K) g)) (hzH j) hzH (a2 s j) (fun i => (a4 s i).1) (fun p => ⟨p.1.1, (a3 s).1 p⟩)
    (a1 s j) (c4.mono subset_closure) c5.2.2.1.injOn (mapsTo_iff_image_subset.2 c6) hτ

end IGBlueprint.Lib.N65_4Fin
