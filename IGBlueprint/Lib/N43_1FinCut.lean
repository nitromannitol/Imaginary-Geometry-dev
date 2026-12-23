import IGBlueprint.Lib.N43_1FinFut

/-!
# Node 43.1: stretches of a chord in a chart

`chart_hits`: for a chord of a word without marks at the opening, read through a conformal chart `F` of
the half-plane, the images of its stretches are represented by the codes of the field in the image
domain, for a list of seeds and windows of that domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N24_3Fin (SC)

local notation "I" => unitInterval

theorem half_greenian : Greenian hWin ∧ hWin ≠ ⊤ ∧ IsConnected (points hWin) ∧ points hWin ≠ univ := by
  have hHG : Greenian hWin := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, N4_1.hWin_adm'⟩
  have h0 : (0 : ℂ) ∉ points hWin := fun h => lt_irrefl (0 : ℝ) h
  exact ⟨hHG, fun h => h0 (by rw [h]; exact mem_univ _), ⟨hHG.1, (convex_halfSpace_im_gt 0).isPreconnected⟩,
    fun h => h0 (by rw [h]; exact mem_univ _)⟩

theorem half_sc : SC (points hWin) :=
  sc_convex (convex_halfSpace_im_gt 0) half_greenian.1.1 half_greenian.2.2.2

theorem compact_stretch {c : Curve} {t t' : ℝ} {S : Set ℂ} (h : ∀ s ∈ Icc t t', c.run s ∈ pt '' S) (htt : t ≤ t') :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ S ∧ (c.part t t').trace ⊆ pt '' K := by
  have hcv : ∀ s ∈ Icc t t', value (c.run s) ∈ S ∧ c.run s = pt (value (c.run s)) := fun s hs => by
    obtain ⟨y, hy, h2⟩ := h s hs
    rw [← h2]; exact ⟨hy, rfl⟩
  refine ⟨(fun s => value (c.run s)) '' Icc t t', isCompact_Icc.image_of_continuousOn ?_, ?_, ?_⟩
  · rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run c).continuousOn (s := Icc t t')).congr fun y hy => (hcv y hy).2.symm
  · rintro _ ⟨y, hy, rfl⟩; exact (hcv y hy).1
  · rw [part_eq_partOf, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    have hu : t + (t' - t) * (u : ℝ) ∈ Icc t t' := ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    rw [← ex_coe, ex_partOf _ u.2, ← run_ex]
    exact ⟨_, ⟨_, hu, rfl⟩, (hcv _ hu).2.symm⟩

theorem chart_hits {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F)
    {u : Word} (hu : u.ready) (h0 : ∀ s, u.cum s 0 = 0) {D : ℝ} (hD : 0 < D)
    (hun : ∀ s, ∀ x ∈ u.sites s, |x| ≤ D / 2 → x = 0) {V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}
    (C : Conf hWin V F G A) (hV : V ≤ hWin) {q : ℕ → ℂ} (hq : denseList hWin q) {ι : Type} [Countable ι]
    {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ y ∂paired k u, ∀ h : HField, y.2 = pullAdd hWin F (fun v => -chi k * A v) h →
      ∀ t t', 0 < t → t < t' → t' < 1 → (∀ s ∈ Ioc 0 t', y.1.run s ∈ pt '' H) →
        ∀ O : Set ℂ, IsOpen O → F (value (y.1.run t)) ∈ O →
          Hits RepW (.flow k 0 0) 0 q w h O (points hWin) ((y.1.part t t').map (atInfinity F)) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨z, hz⟩ := hHG.1
    exact ⟨_, C.bij.mapsTo hz⟩
  obtain ⟨en, hen⟩ := exists_enum_dense hq hV hne
  have hHm : Harmonic (points hWin) (u.mean k) := (N4_1.mean_spec' k u).1
  have hlaw : (paired k u).map Prod.snd = gffLaw hWin (u.mean k) := N4_1.paired_snd' hk.1 hu.1
  have f1 := ae_chart hk hF C hHG hHt hHc le_rfl hHm 0 hw hV (q := q) (e := en)
  rw [← hlaw] at f1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable f1,
    clear_hits hk hS hF hu h0 hD hun (C.pull_dense hq hV hen) (C.pull_basis hw hV)] with y g1 g2
  intro h hh t t' ht htt ht1 hH O hO hrO
  have hch : ChartOk k (0 * (Seed.flow k 0 0).σ) hWin V F G q en w y.2 h := g1 hWin h hV fun O' _ hO' => by
    have hO'' : O' ≤ hWin := subset_closure.trans hO'
    rw [hh, ← N27_3Fin.pullAdd_self hO'']
    have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := F) (g := fun v => v)
      (a := fun v => -chi k * A v) (b := fun _ => 0) C.fd C.bij.injOn (fun v hv => hV (C.bij.mapsTo hv))
      (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _) (fun v hv => hO'' hv) continuousOn_const h
    exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) h)
  obtain ⟨K, hK, hKH, hKT⟩ := compact_stretch (fun s (hs : s ∈ Icc t t') => hH s ⟨ht.trans_le hs.1, hs.2⟩) htt.le
  have hO1 : IsOpen (points hWin ∩ F ⁻¹' O) := C.fd.continuousOn.isOpen_inter_preimage hWin.isOpen hO
  obtain ⟨z, hz, hz'⟩ := hH t ⟨ht, htt.le⟩
  have h1 := g2 t t' ht htt ht1 hH _ H hO1 QuantumZipper.isOpen_H subset_rfl
    ⟨z, ⟨hz, by rw [← hz'] at hrO; exact hrO⟩, hz'⟩ (hKT.trans (image_mono hKH))
  replace h1 : Hits RepW (.flow k 0 0) (0 * (Seed.flow k 0 0).σ) (fun n => G (q (en n))) (pullW G w (points V)) y.2
      (points hWin ∩ F ⁻¹' O) H (y.1.part t t') := by rw [zero_mul]; exact h1
  obtain ⟨j, l, a1, a2, a3⟩ := hch.push C hw hV hen hK hKH hKT h1
  rw [zero_mul] at a3
  refine ⟨j, l, a1, a2.trans ?_, a3.mono (image_mono ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hV (C.bij.mapsTo hx.2)
  · rintro _ ⟨x, hx, rfl⟩; exact hx.1.2

end IGBlueprint.Lib.N43_1Fin
