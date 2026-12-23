import IGBlueprint.Lib.N37_4FinTipOwn

/-!
# Node 37.4: a ray after a time `s` is read from the field, in the fibre of the past

`own_fibre`: for an index which fits to the past at the time `s`, the ray after `s` is read from the field in the chart of the index, almost surely for the
conditional law given the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (F)
open IGBlueprint.Lib.N27_1Fin (kcap Clear hat hat_up)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N27_3Fin (Hp Hp_sub f_punc phys_injOn)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)
open IGBlueprint.Lib.N28_2P3 (Hb nest_goal phys_diff)

variable {i : Chx} {ρ : ℝ} {e : PlaneRay} {V : Set ℂ}

theorem kc_pts {h a : ℝ} (hh : 0 < h) (ha : 0 < a) : points (kc h a).inside = kcap h a := N27_1Fin.points_win (N27_1Fin.kcap_region hh ha).op

theorem Chx.Ok.closure₀ (h : i.Ok) : closure (points i.N₀.outer.inside) ⊆ Hi := by
  have h4 : 0 < (i.a₄ : ℝ) := (h.h₁.trans h.h₂).trans (h.h₃.trans h.h₄)
  show closure (points (kc i.h i.a₄).inside) ⊆ Hi
  rw [kc_pts h.hh h4]
  exact cap_hi h.hh h4 h.h₅

theorem Chx.Ok.closure₁ (h : i.Ok) : closure (points i.N₁.outer.inside) ⊆ Hi := by
  have h3 : 0 < (i.a₃ : ℝ) := (h.h₁.trans h.h₂).trans h.h₃
  show closure (points (kc i.h i.a₃).inside) ⊆ Hi
  rw [kc_pts h.hh h3]
  exact cap_hi h.hh h3 (h.h₄.trans h.h₅)

theorem Chx.Ok.flat₀ (h : i.Ok) {x : ℝ} (hx : x ∈ i.N₀.outer.flat) : |x| < 1 := by
  have h1 : -(i.a₄ : ℝ) ≤ x ∧ x ≤ i.a₄ := hx
  exact abs_lt.2 ⟨by linarith [h1.1, h.h₅], by linarith [h1.2, h.h₅]⟩

theorem Chx.Ok.hb₀ (h : i.Ok) : Hb i.N₀.outer ⊆ Hi := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨Complex.ofReal_im x, by rw [Complex.ofReal_re]; exact h.flat₀ ⟨hx.1.le, hx.2.le⟩⟩

theorem Chx.g_up {z : ℂ} (hz : z ∈ H) : i.g z = i.m z := hat_up hz

/-- The inlay of the index. -/
theorem Chx.Ok.inlay (h : i.Ok) : ∃ β, Inlay i.N₀ (i.m '' H) (i.m Complex.I) i.g β :=
  cap_inlay h.chart h.valid₀ (h.closure₀.trans fun _ hz => hi_S0 hz)

theorem Fit.hp (hi : i.Ok) (hf : Fit ρ e V i) : i.m '' H ⊆ Hp (i.o ρ e) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨hi.chart.maps hz, fun h1 => hf.pole z (Or.inl hz) (by rw [Chx.g_up hz]; exact h1)⟩

theorem Fit.g_hp (hi : i.Ok) (hf : Fit ρ e V i) : MapsTo i.g H (Hp (i.o ρ e)) := fun z hz => by
  rw [Chx.g_up hz]; exact hf.hp hi ⟨z, hz, rfl⟩

theorem Fit.z_pos : 0 < (i.o ρ e).z.im := one_pos

theorem Chx.Ok.g_diff (h : i.Ok) : DifferentiableOn ℂ i.g H := h.chart.diff.congr fun _ hz => Chx.g_up hz

theorem Chx.Ok.g_inj (h : i.Ok) : InjOn i.g H := h.chart.inj.congr fun _ hz => (Chx.g_up hz).symm

theorem Fit.χ_diff (hi : i.Ok) (hf : Fit ρ e V i) (hK : N24_3Fin.Hull (e.trace i.s)) : DifferentiableOn ℂ (i.χ ρ e) H :=
  (phys_diff hK Fit.z_pos).comp hi.g_diff (hf.g_hp hi)

theorem Fit.χ_inj (hi : i.Ok) (hf : Fit ρ e V i) (hK : N24_3Fin.Hull (e.trace i.s)) : InjOn (i.χ ρ e) H :=
  (phys_injOn hK Fit.z_pos).comp hi.g_inj (hf.g_hp hi)

theorem Fit.ready (hf : Fit ρ e V i) : (i.o ρ e).word.ready := by
  obtain ⟨c, hc, hcl, -⟩ := hf.clr
  exact N27_3Fin.word_ready hf.val hc hcl

/-- The curve `c` read in the inlay of the index. -/
def Chx.seg (i : Chx) (c : Curve) : Curve := (launchOf .bare i.g fun _ => 0).segment i.N₀ c

/-- The ray after `s` in the inlay of the index. -/
def Chx.tl (i : Chx) (ρ : ℝ) (e : PlaneRay) (S : ℝ) : Curve := i.seg (N28_2P3.tail (i.o ρ e) e i.s S)

/-- The nest of the interior test for the index. -/
def Chx.NN (i : Chx) (N' : Nest) : Prop := N'.valid ∧ closure (points N'.outer.inside) ⊆ i.g '' Hb i.N₀.outer ∧
  MapsTo i.g (closure (points i.N₀.inner.inside)) (points N'.inner.inside ∪ Complex.ofReal '' Ioo N'.inner.l N'.inner.r) ∧
  MapsTo i.g (points i.N₀.middle.inside) (points N'.middle.inside)

theorem Chx.Ok.exists_nn (h : i.Ok) : ∃ N', i.NN N' := by
  obtain ⟨β, hI⟩ := h.inlay
  obtain ⟨N', h1, h2, h3, h4⟩ := nest_goal i.N₀ _ _ i.g β h.valid₀ (by rintro _ ⟨z, hz, rfl⟩; exact h.chart.maps hz) hI
  exact ⟨N', h1, h2, h3, h4⟩

theorem Fit.usable (hi : i.Ok) (hf : Fit ρ e V i) {N' : Nest} (hN : i.NN N') : (i.o ρ e).usable N' := ⟨hf.val, hN.1, fun h => by
  obtain ⟨z, hz, he⟩ := hN.2.1 h
  exact hf.pole z (hi.hb₀ hz) he⟩

theorem Fit.maps_nn (hi : i.Ok) (hf : Fit ρ e V i) {N' : Nest} (hN : i.NN N') :
    MapsTo (N27_1Fin.phys (e.trace i.s) (i.o ρ e)) (closure (points N'.outer.inside)) V := fun z hz => by
  obtain ⟨y, hy, rfl⟩ := hN.2.1 hz
  exact hf.maps y (hi.hb₀ hy)

/-- **The reading in a fibre.** -/
theorem own_fibre {U W : Window} {p : Seed} {κ : Measure (ExitPair U)} [IsProbabilityMeasure κ] {T : ℝ} (hk : flowing p.q) (hp : p.good)
    (hi : i.Ok) (hf : Fit p.ρ e (points W) i) (hWU : points W ⊆ points U) (hg : e.geometricTo T) (hτ : (i.s : ℝ) ≤ T) {N' : Nest} (hN : i.NN N')
    (hrec : ∀ᵐ x ∂κ, x.1.absolute i.s = e.absolute i.s ∧ Adm p W x.1 ∧ (i.s : ℝ) < x.1.exitTime W)
    (ht : (i.o p.ρ e).tested N' p.q (κ.map ((i.o p.ρ e).fromExit N' p i.s))) :
    ∀ᵐ x ∂κ, (i.seg (N28_2P3.tail (i.o p.ρ e) x.1 i.s (x.1.exitTime W))).finish ∈ i.N₀.inner.edge.trace ∧
      RdAt p i.N₀ (i.χ p.ρ e) x.2 (i.seg (N28_2P3.tail (i.o p.ρ e) x.1 i.s (x.1.exitTime W))) := by
  obtain ⟨β, hI⟩ := hi.inlay
  set o := i.o p.ρ e with ho
  have hK := N24_3Fin.hull_trace hg hτ
  have hready : o.word.ready := hf.ready
  have hleg : o.word.legal := N30_4FinOwG.op_legal hp hf.val
  have hu := hf.usable hi hN
  have hVH : i.m '' H ⊆ H := by rintro _ ⟨z, hz, rfl⟩; exact hi.chart.maps hz
  have hA := N37_3.idLaunch_valid hN.1 hready
  have hexp := N4_1.experiment_aemeasurable hN.1 hA hp.1
  have hpr : IsProbabilityMeasure (paired p.q o.word) := N4_1.isProbabilityMeasure_paired hp.1 hready.1
  have hpr' : IsFiniteMeasure (paired p.q (N37_3.idLaunch o.word).word) := by
    show IsFiniteMeasure (paired p.q o.word); infer_instance
  obtain ⟨r, hr, hcl, hkr⟩ := hf.clr
  have hflat : ∀ x ∈ i.N₀.outer.flat, |(i.g x).re| < r := fun x hx => by
    have h1 : (x : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hi.flat₀ hx
    have h2 : i.g x = i.k x := ite_eq_right (by simp)
    rw [h2]
    exact (Complex.abs_re_le_norm _).trans_lt (hkr _ h1)
  have hgood : ∀ᵐ w ∂paired p.q o.word, (w.1.Simple ∧ halfChord w.1) ∧
      rdr p.q i.N₀ ((launchOf o.word i.g β).localField i.N₀ p.q w.2) = (launchOf o.word i.g β).segment i.N₀ w.1 ∧
      (launchOf o.word i.g β).localField i.N₀ p.q w.2 ∈ Vn p.q i.N₀.middle.inside := by
    have h1 := N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ hleg
    rw [← N15_6.paired_fst hk.1 hready.1] at h1
    have h2 : ∀ᵐ w ∂paired p.q o.word, N5_3Fin.Good w.1 := ae_of_ae_map measurable_fst.aemeasurable h1
    exact h2.and (inlay_good hk hI hi.valid₀ hVH hready hcl hflat)
  have h1 : ∀ᵐ u ∂(N37_3.idLaunch o.word).experiment N' p.q, ∃ w : Curve × HField, ((w.1.Simple ∧ halfChord w.1) ∧
      rdr p.q i.N₀ ((launchOf o.word i.g β).localField i.N₀ p.q w.2) = (launchOf o.word i.g β).segment i.N₀ w.1 ∧
      (launchOf o.word i.g β).localField i.N₀ p.q w.2 ∈ Vn p.q i.N₀.middle.inside) ∧
      u = ((N37_3.idLaunch o.word).segment N' w.1, (N37_3.idLaunch o.word).localField N' p.q w.2) :=
    N27_3Fin.ae_map_ae hexp (hgood.mono fun w hw => ⟨w, hw, rfl⟩)
  have hF : AEMeasurable (o.fromExit (U := U) N' p i.s) κ := by
    by_contra hn
    have h1 := ht.1.2
    simp only [Measure.map_of_not_aemeasurable_of_ne_zero hn (IsProbabilityMeasure.ne_zero κ)] at h1
    exact N27_1Fin.experiment_no_atom hp.1 hN.1 hready _ h1
  have h2 : κ.map (o.fromExit (U := U) N' p i.s) ≪ (N37_3.idLaunch o.word).experiment N' p.q := ht.1.1
  filter_upwards [ae_of_ae_map hF (h2.ae_le h1), hrec] with x ⟨w, ⟨⟨hs, hc⟩, hL⟩, he⟩ ⟨hx1, hx2, hx3⟩
  rw [N37_3.segment_id hN.1 _ hc.1 hc.2.2, N37_3.localField_id hN.1] at he
  exact own_sample hp hg hτ rfl hu hi.valid₀ hready (hf.hp hi) hI (fun z _ => rfl) (hf.χ_diff hi hK) (hf.χ_inj hi hK)
    (fun z hz => hWU (hf.maps z (Or.inl hz))) (fun z hz => ⟨hWU (hf.maps_nn hi hN hz), hf.maps_nn hi hN hz⟩) hN.2.2.1 hN.2.2.2 hx1 hx2 hx3 hs hc hL he

end IGBlueprint.Lib.N37_4Fin
